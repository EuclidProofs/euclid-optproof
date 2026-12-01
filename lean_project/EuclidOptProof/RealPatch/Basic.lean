import Svm.Proof.Sym
import Svm.Proof.Steps
import Svm.Proof.Refine

/-!
# Layout-preserving patch certificates for deployed sBPF binaries

The synthetic kernels in `EuclidOptProof.Verified` compare two *whole* toy
programs.  Here the object is a real deployed binary (`spl_p_token-1.0.0.so`),
patched in place: a handful of instruction words change, nothing moves.

Each rewrite gets a *local* certificate stated over **any** pair of programs
`p` (reference) and `p'` (patched) whose instruction words at the relevant
pcs are the given literals.  The certificate says that from **every** machine
state at the rewrite's pc -- arbitrary registers, memory, call frames -- the
patched program reaches exactly the same machine state as the reference, in
strictly fewer instructions:

* `zext_mov32`   : 3 reference steps, 2 patched steps, identical `Machine`
                   (all 16 registers, pc, frames, memory);
* `ja_thread`    : `ja → ja` becomes one `ja`: 2 steps vs 1, identical `Machine`;
* `jmp_thread`   : conditional jump whose target is a `ja`: if taken, 2 steps
                   vs 1; if not taken, 1 step each; identical `Machine`;
* `ja_exit`      : `ja → exit` becomes `exit`: identical `exec` outcome except
                   that a top-level return reports a different (unobservable)
                   pc, see `ExitAgree`.

Because every certificate ends in the *same full machine state* (or an
identical return), and the patch never touches a word that control can enter
other than at the certified pc, the patched program's runs are the reference
runs with some instructions skipped.  `Svm.Machine.Steps.run` turns each
certificate into the metered statement "same continuation, more compute units
left".  The global composition over all sites is argued in `README.md`
(it needs syscall handlers whose behaviour depends on the compute meter only
through charging, which holds for Solana's syscalls but is not a hypothesis
`Svm.Refines` can express).
-/

namespace EuclidOptProof.RealPatch

open Svm
open Svm.Machine (Steps)

/-- Decoding a literal word at a pc. -/
theorem instrAt_of_word {p : Program} {pc : Nat} {w : U64} {i : Instr}
    (hv : p.version = .v0) (hw : p.text[pc]? = some w)
    (hd : decode .v0 (RawInstr.ofWord w) = some i) : p.instrAt pc = some i := by
  simp only [Program.instrAt, hw, Option.bind_some, hv, hd]

/-- A window certificate: from every machine at pc `a`, `p` takes `n` steps and
`p'` takes `n'` steps and both land in the identical machine state. -/
def WindowSim (p p' : Program) (a n n' : Nat) : Prop :=
  ∀ m : Machine, m.pc = a → ∃ M, Steps p n m M ∧ Steps p' n' m M

/-- Outcomes of the final `exit` agree on everything a caller can observe
(and more: the full register file, memory and remaining frames). -/
def ExitAgree : ExecResult → ExecResult → Prop
  | .exit a, .exit b => a.reg = b.reg ∧ a.mem = b.mem ∧ a.frames = b.frames
  | .next a, .next b => a = b
  | _, _ => False

theorem steps_one {p : Program} {m m₁ : Machine} {i : Instr}
    (hi : p.instrAt m.pc = some i) (he : exec p m i = .next m₁) : Steps p 1 m m₁ :=
  .next hi he (.refl _)

/-! ## `mov64 rX, rY; lsh64 rX, 32; rsh64 rX, 32` → `mov32 rX, rY; ja +1` -/

theorem shl32_shr32 (y : U64) : (y <<< 32) >>> 32 = zx32 (lo32 y) := by
  simp only [zx32, lo32]
  bv_decide

theorem steps_zero_of_eq {p : Program} {m m' : Machine} (h : m = m') : Steps p 0 m m' :=
  h ▸ .refl m

theorem zext_mov32 {p p' : Program} {a : Nat} {X Y : Reg}
    (hv' : p'.version = .v0)
    (r0 : p.instrAt a = some (.alu .w64 .mov X (.reg Y)))
    (r1 : p.instrAt (a + 1) = some (.alu .w64 .lsh X (.imm 32)))
    (r2 : p.instrAt (a + 2) = some (.alu .w64 .rsh X (.imm 32)))
    (o0 : p'.instrAt a = some (.alu .w32 .mov X (.reg Y)))
    (o1 : p'.instrAt (a + 1) = some (.ja 1))
    (hj : jumpTarget (a + 1) 1 = a + 3) :
    WindowSim p p' a 3 2 := by
  intro m hm
  have h32 : sx32 (32 : U32) % 64 = 32 := by decide
  obtain ⟨reg, pc, frames, mem⟩ := m
  simp only at hm
  subst hm
  refine ⟨⟨reg.set X (zx32 (lo32 (reg[Y.val]'Y.isLt))) X.isLt, pc + 3, frames, mem⟩, ?_, ?_⟩
  · refine .next r0 rfl ?_
    refine .next r1 rfl ?_
    refine .next r2 rfl ?_
    apply steps_zero_of_eq
    simp only [Machine.setReg, Machine.advance, Machine.setPc, Machine.getReg, Operand.sx,
      Vector.getElem_set_self, Vector.set_set, h32, shl32_shr32]
  · refine .next o0 (by simp only [exec, aluEval, hv', Operand.sx, Operand.isImm,
      SbpfVersion.explicitSignExtensionOfResults]; rfl) ?_
    refine .next o1 rfl ?_
    apply steps_zero_of_eq
    simp [Machine.setReg, Machine.advance, Machine.setPc, Machine.getReg, hj]

/-! ## Jump threading through an unconditional `ja` -/

/-- `ja off` to a `ja joff`: retargeting the first `ja` straight to the final
destination skips one instruction and reaches the identical machine. -/
theorem ja_thread {p p' : Program} {a t f : Nat} {off joff off' : U16}
    (r0 : p.instrAt a = some (.ja off)) (ht : jumpTarget a off = t)
    (r1 : p.instrAt t = some (.ja joff)) (hf : jumpTarget t joff = f)
    (o0 : p'.instrAt a = some (.ja off')) (hf' : jumpTarget a off' = f) :
    WindowSim p p' a 2 1 := by
  intro m hm
  refine ⟨m.setPc f, ?_, ?_⟩
  · refine .next (hm ▸ r0) rfl ?_
    refine .next (by simpa [Machine.setPc, hm, ht] using r1) rfl ?_
    have : ((m.setPc (jumpTarget m.pc off)).setPc
        (jumpTarget (m.setPc (jumpTarget m.pc off)).pc joff)) = m.setPc f := by
      simp only [Machine.setPc_pc, hm, ht, hf]; rfl
    exact this ▸ .refl _
  · refine .next (hm ▸ o0) rfl ?_
    have : m.setPc (jumpTarget m.pc off') = m.setPc f := by rw [hm, hf']
    exact this ▸ .refl _

/-- A conditional jump whose target is a `ja`: retargeting it to the `ja`'s
destination. Taken: 2 steps become 1. Not taken: 1 step each. Same machine. -/
theorem jmp_thread {p p' : Program} {a t f : Nat} {w : Width} {c : Cond} {d : Reg}
    {src : Operand} {off joff off' : U16}
    (r0 : p.instrAt a = some (.jmp w c d src off)) (ht : jumpTarget a off = t)
    (r1 : p.instrAt t = some (.ja joff)) (hf : jumpTarget t joff = f)
    (o0 : p'.instrAt a = some (.jmp w c d src off')) (hf' : jumpTarget a off' = f) :
    ∀ m : Machine, m.pc = a →
      ∃ M, Steps p' 1 m M ∧ (Steps p 2 m M ∨ Steps p 1 m M) := by
  intro m hm
  -- `exec` of a conditional jump only depends on the offset through the target.
  have ex : ∀ (q : Program) (o : U16), exec q m (.jmp w c d src o) =
      .next (if (match w with
                 | .w64 => c.eval (m.getReg d) (src.sx m)
                 | .w32 => c.eval32 (lo32 (m.getReg d)) (lo32 (src.sx m))) then
               m.setPc (jumpTarget m.pc o) else m.advance) := fun _ _ => rfl
  by_cases hc : (match w with
      | .w64 => c.eval (m.getReg d) (src.sx m)
      | .w32 => c.eval32 (lo32 (m.getReg d)) (lo32 (src.sx m))) = true
  · refine ⟨m.setPc f, ?_, Or.inl ?_⟩
    · refine .next (hm ▸ o0) (ex p' off') ?_
      simp only [hc, ↓reduceIte, hm, hf']
      exact .refl _
    · refine .next (hm ▸ r0) (ex p off) ?_
      simp only [hc, ↓reduceIte, hm, ht]
      refine .next (by simpa [Machine.setPc] using r1) rfl ?_
      have : (m.setPc t).setPc (jumpTarget (m.setPc t).pc joff) = m.setPc f := by
        simp only [Machine.setPc_pc, hf]; rfl
      exact this ▸ .refl _
  · refine ⟨m.advance, ?_, Or.inr ?_⟩
    · refine .next (hm ▸ o0) (ex p' off') ?_
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact .refl _
    · refine .next (hm ▸ r0) (ex p off) ?_
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact .refl _

/-! ## `ja` to `exit` → `exit` -/

/-- `exit` does not read the pc: returning from a nested frame restores the
caller's pc, and a top-level return only differs in the (unobservable) pc. -/
theorem exec_exit_setPc (p p' : Program) (m : Machine) (t : Nat) :
    ExitAgree (exec p (m.setPc t) .exit) (exec p' m .exit) := by
  cases h : m.frames with
  | nil => simp [exec, h, ExitAgree, Machine.setPc]
  | cons f rest => simp [exec, h, ExitAgree, Machine.setPc, Machine.setFrames, Machine.setReg]

theorem ja_exit {p p' : Program} {a t : Nat} {off : U16}
    (r0 : p.instrAt a = some (.ja off)) (ht : jumpTarget a off = t)
    (r1 : p.instrAt t = some .exit) (o0 : p'.instrAt a = some .exit) :
    ∀ m : Machine, m.pc = a →
      Steps p 1 m (m.setPc t) ∧ p.instrAt (m.setPc t).pc = some .exit ∧
      p'.instrAt m.pc = some .exit ∧ ExitAgree (exec p (m.setPc t) .exit) (exec p' m .exit) := by
  intro m hm
  refine ⟨?_, by simpa [Machine.setPc] using r1, hm ▸ o0, exec_exit_setPc p p' m t⟩
  refine .next (hm ▸ r0) rfl ?_
  have : m.setPc (jumpTarget m.pc off) = m.setPc t := by rw [hm, ht]
  exact this ▸ .refl _

end EuclidOptProof.RealPatch
