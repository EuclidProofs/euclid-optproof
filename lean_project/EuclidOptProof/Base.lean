import Svm.Proof.Refine
import Svm.Proof.Sym

/-!
# Euclid OptProof — Shared Refinement Verification Primitives

Built directly on top of `asymmetric-research/lean-svm`'s Firedancer-conformance
Solana sBPF semantics (`Svm.Spec.Sbpf`) and refinement logic (`Svm.Proof.Refine`).

Every generated kernel proof imports this module and establishes:
  `Refines AtEntry refProg optProg`
meaning that for EVERY 64-bit initial machine state satisfying `AtEntry`,
whenever the reference sBPF bytecode succeeds:
  1. the optimized sBPF bytecode succeeds with identical return register `r0`,
  2. identical Solana VM memory (`mem`), and
  3. strictly fewer or equal Compute Units consumed (`s₁.cu ≤ s₂.cu`).
-/

namespace EuclidOptProof

open Svm

/-- Construct a syscall-free sBPF program from its raw little-endian 64-bit instruction words. -/
def mkProgram (version : SbpfVersion) (text : Array U64) : Program :=
  { version := version
    text := text
    entryPc := 0
    textOff := 0
    isCalldest := fun _ => false
    isSyscall := fun _ => false
    vasAdjust := false }

@[sbpf] theorem mkProgram_version (v : SbpfVersion) (text : Array U64) :
    (mkProgram v text).version = v := rfl

/-- Standard Solana entry precondition: pc at 0, outermost stack frame. -/
def AtEntry (m : Machine) : Prop :=
  m.pc = 0 ∧ m.frames = []

/-- Helper discharging `NoSyscalls` for any `mkProgram`. -/
theorem mkProgram_noSyscalls (v : SbpfVersion) (text : Array U64) :
    (mkProgram v text).NoSyscalls := fun _ => rfl

/-- Close a register/value equality goal via `simp [sbpf]` followed by `bv_decide` when needed. -/
macro "sbpf_eq" : tactic =>
  `(tactic| (try simp [sbpf]; first | done | bv_decide))

/-- Close a memory preservation goal via `simp [sbpf]`. -/
macro "sbpf_mem" : tactic =>
  `(tactic| (try simp [sbpf]; first | done | rfl))

end EuclidOptProof
