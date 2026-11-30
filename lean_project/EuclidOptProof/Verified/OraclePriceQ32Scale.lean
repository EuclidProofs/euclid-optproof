import EuclidOptProof.Base

/-!
# Euclid OptProof Certificate: `oracle_price_q32_scale`

Anchor-compiled fixed-point price scaling (`((px * 16) + 0) / 4` with double-shift, redundant `mul 1`, cancelled XOR obfuscation, and temp register spill) folded into minimal shift + move.

- Kernel model: Pure register hot path (`AtEntry`)
- Reference CU bounds: min `11`, worst-case `11` (11 instrs, 88 bytes)
- Optimized CU bounds: exact `4` (4 instrs, 32 bytes)
- Verified worst-case CU savings: `7` CUs (63.6%)

Proved mechanically against `asymmetric-research/lean-svm` (`Svm.Proof.Refine`) with complete kernel verification.
-/

namespace EuclidOptProof.Verified.OraclePriceQ32Scale

open Svm
open EuclidOptProof

def refProg : Program := mkProgram .v0 #[0x12bf, 0x100000227, 0x1000000227, 0xff000002a7, 0xff000002a7, 0x207, 0x200000237, 0x200000237, 0x26bf, 0x60bf, 0x95]
def optProg : Program := mkProgram .v0 #[0x10bf, 0x400000067, 0x200000077, 0x95]

@[sbpf] theorem refProg_version : refProg.version = .v0 := rfl
@[sbpf] theorem optProg_version : optProg.version = .v0 := rfl

-- Reference bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem ref_0 : refProg.instrAt 0 = some (.alu .w64 .mov 2 (.reg 1)) := by decide
theorem ref_1 : refProg.instrAt 1 = some (.alu .w64 .mul 2 (.imm 1)) := by decide
theorem ref_2 : refProg.instrAt 2 = some (.alu .w64 .mul 2 (.imm 16)) := by decide
theorem ref_3 : refProg.instrAt 3 = some (.alu .w64 .xor 2 (.imm 255)) := by decide
theorem ref_4 : refProg.instrAt 4 = some (.alu .w64 .xor 2 (.imm 255)) := by decide
theorem ref_5 : refProg.instrAt 5 = some (.alu .w64 .add 2 (.imm 0)) := by decide
theorem ref_6 : refProg.instrAt 6 = some (.alu .w64 .div 2 (.imm 2)) := by decide
theorem ref_7 : refProg.instrAt 7 = some (.alu .w64 .div 2 (.imm 2)) := by decide
theorem ref_8 : refProg.instrAt 8 = some (.alu .w64 .mov 6 (.reg 2)) := by decide
theorem ref_9 : refProg.instrAt 9 = some (.alu .w64 .mov 0 (.reg 6)) := by decide
theorem ref_10 : refProg.instrAt 10 = some (.exit) := by decide

-- Optimized bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem opt_0 : optProg.instrAt 0 = some (.alu .w64 .mov 0 (.reg 1)) := by decide
theorem opt_1 : optProg.instrAt 1 = some (.alu .w64 .lsh 0 (.imm 4)) := by decide
theorem opt_2 : optProg.instrAt 2 = some (.alu .w64 .rsh 0 (.imm 2)) := by decide
theorem opt_3 : optProg.instrAt 3 = some (.exit) := by decide

/-- Exact symbolic execution, memory post-state, and CU bound of the optimized sBPF kernel. -/
theorem opt_exits (m : Machine) (h : AtEntry m) :
    ∃ m', ExitsIn optProg 4 m m' ∧ m'.getReg 0 = ((m.getReg 1 <<< (4 : U64)) >>> (2 : U64)) ∧ m'.mem = m.mem := by
  obtain ⟨hpc, hfr⟩ := h
  refine ⟨?m0, ?hx0, ?hr0, ?hm0⟩
  case hx0 =>
    sbpf_next opt_0
    sbpf_next opt_1
    sbpf_next opt_2
    sbpf_exit opt_3
  case hr0 => sbpf_eq
  case hm0 => sbpf_mem

/-- Exhaustive symbolic execution of the reference sBPF kernel across all branches, proving bit-exact `r0` & byte-for-byte memory equivalence and `opt_cu ≤ n_ref`. -/
theorem ref_exits (m : Machine) (h : AtEntry m) :
    ∃ n m', ExitsIn refProg n m m' ∧ 4 ≤ n ∧ m'.getReg 0 = ((m.getReg 1 <<< (4 : U64)) >>> (2 : U64)) ∧ m'.mem = m.mem := by
  obtain ⟨hpc, hfr⟩ := h
  refine ⟨11, ?m0, ?hx0, by omega, ?hr0, ?hm0⟩
  case hx0 =>
    sbpf_next ref_0
    sbpf_next ref_1
    sbpf_next ref_2
    sbpf_next ref_3
    sbpf_next ref_4
    sbpf_next ref_5
    sbpf_next ref_6
    sbpf_next ref_7
    sbpf_next ref_8
    sbpf_next ref_9
    sbpf_exit ref_10
  case hr0 => sbpf_eq
  case hm0 => sbpf_mem

/-- Main Euclid OptProof Refinement Theorem: `optProg` is a provably drop-in replacement
for `refProg` under Solana's Firedancer-conformance sBPF semantics. -/
theorem opt_refines : Refines AtEntry refProg optProg := by
  apply refines_of_exits (mkProgram_noSyscalls _ _)
  intro m hm
  obtain ⟨n₁, m₁, hx₁, hn, hr₁, hm₁⟩ := ref_exits m hm
  obtain ⟨m₂, hx₂, hr₂, hm₂⟩ := opt_exits m hm
  exact ⟨n₁, m₁, 4, m₂, hx₁, hx₂, hn, by rw [hr₁, hr₂], by rw [hm₁, hm₂]⟩

end EuclidOptProof.Verified.OraclePriceQ32Scale
