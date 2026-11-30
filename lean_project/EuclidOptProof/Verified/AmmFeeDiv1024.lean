import EuclidOptProof.Base

/-!
# Euclid OptProof Certificate: `amm_fee_div1024`

Branchy remainder-adjusted protocol fee division (fee = floor(notional / 1024) with redundant zero-input guard and scratch register spills) collapsed into straight-line shift.

- Kernel model: Pure register hot path (`AtEntry`)
- Reference CU bounds: min `3`, worst-case `9` (11 instrs, 88 bytes)
- Optimized CU bounds: exact `3` (3 instrs, 24 bytes)
- Verified worst-case CU savings: `6` CUs (66.7%)

Proved mechanically against `asymmetric-research/lean-svm` (`Svm.Proof.Refine`) with complete kernel verification.
-/

namespace EuclidOptProof.Verified.AmmFeeDiv1024

open Svm
open EuclidOptProof

def refProg : Program := mkProgram .v0 #[0x20155, 0xb7, 0x95, 0x12bf, 0x23bf, 0x40000000397, 0x10315, 0x321f, 0x40000000237, 0x20bf, 0x95]
def optProg : Program := mkProgram .v0 #[0x10bf, 0xa00000077, 0x95]

@[sbpf] theorem refProg_version : refProg.version = .v0 := rfl
@[sbpf] theorem optProg_version : optProg.version = .v0 := rfl

-- Reference bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem ref_0 : refProg.instrAt 0 = some (.jmp .w64 .ne 1 (.imm 0) 2) := by decide
theorem ref_1 : refProg.instrAt 1 = some (.alu .w64 .mov 0 (.imm 0)) := by decide
theorem ref_2 : refProg.instrAt 2 = some (.exit) := by decide
theorem ref_3 : refProg.instrAt 3 = some (.alu .w64 .mov 2 (.reg 1)) := by decide
theorem ref_4 : refProg.instrAt 4 = some (.alu .w64 .mov 3 (.reg 2)) := by decide
theorem ref_5 : refProg.instrAt 5 = some (.alu .w64 .mod 3 (.imm 1024)) := by decide
theorem ref_6 : refProg.instrAt 6 = some (.jmp .w64 .eq 3 (.imm 0) 1) := by decide
theorem ref_7 : refProg.instrAt 7 = some (.alu .w64 .sub 2 (.reg 3)) := by decide
theorem ref_8 : refProg.instrAt 8 = some (.alu .w64 .div 2 (.imm 1024)) := by decide
theorem ref_9 : refProg.instrAt 9 = some (.alu .w64 .mov 0 (.reg 2)) := by decide
theorem ref_10 : refProg.instrAt 10 = some (.exit) := by decide

-- Optimized bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem opt_0 : optProg.instrAt 0 = some (.alu .w64 .mov 0 (.reg 1)) := by decide
theorem opt_1 : optProg.instrAt 1 = some (.alu .w64 .rsh 0 (.imm 10)) := by decide
theorem opt_2 : optProg.instrAt 2 = some (.exit) := by decide

/-- Exact symbolic execution, memory post-state, and CU bound of the optimized sBPF kernel. -/
theorem opt_exits (m : Machine) (h : AtEntry m) :
    ∃ m', ExitsIn optProg 3 m m' ∧ m'.getReg 0 = (m.getReg 1 >>> (10 : U64)) ∧ m'.mem = m.mem := by
  obtain ⟨hpc, hfr⟩ := h
  refine ⟨?m0, ?hx0, ?hr0, ?hm0⟩
  case hx0 =>
    sbpf_next opt_0
    sbpf_next opt_1
    sbpf_exit opt_2
  case hr0 => sbpf_eq
  case hm0 => sbpf_mem

/-- Exhaustive symbolic execution of the reference sBPF kernel across all branches, proving bit-exact `r0` & byte-for-byte memory equivalence and `opt_cu ≤ n_ref`. -/
theorem ref_exits (m : Machine) (h : AtEntry m) :
    ∃ n m', ExitsIn refProg n m m' ∧ 3 ≤ n ∧ m'.getReg 0 = (m.getReg 1 >>> (10 : U64)) ∧ m'.mem = m.mem := by
  obtain ⟨hpc, hfr⟩ := h
  by_cases hb0 : m.getReg 1 = (0 : U64)
  · -- branch `hb0` holds
    try simp [sbpf] at hb0
    refine ⟨3, ?m0, ?hx0, by omega, ?hr0, ?hm0⟩
    case hx0 =>
      sbpf_next ref_0
      sbpf_next ref_1
      sbpf_exit ref_2
    case hr0 => sbpf_eq
    case hm0 => sbpf_mem
  · -- branch `¬ (hb0)` holds
    try simp [sbpf] at hb0
    by_cases hb1 : (m.getReg 1 % (1024 : U64)) = (0 : U64)
    · -- branch `hb1` holds
      try simp [sbpf] at hb1
      refine ⟨8, ?m1, ?hx1, by omega, ?hr1, ?hm1⟩
      case hx1 =>
        sbpf_next ref_0
        sbpf_next ref_3
        sbpf_next ref_4
        sbpf_next ref_5
        sbpf_next ref_6
        sbpf_next ref_8
        sbpf_next ref_9
        sbpf_exit ref_10
      case hr1 => sbpf_eq
      case hm1 => sbpf_mem
    · -- branch `¬ (hb1)` holds
      try simp [sbpf] at hb1
      refine ⟨9, ?m2, ?hx2, by omega, ?hr2, ?hm2⟩
      case hx2 =>
        sbpf_next ref_0
        sbpf_next ref_3
        sbpf_next ref_4
        sbpf_next ref_5
        sbpf_next ref_6
        sbpf_next ref_7
        sbpf_next ref_8
        sbpf_next ref_9
        sbpf_exit ref_10
      case hr2 => sbpf_eq
      case hm2 => sbpf_mem

/-- Main Euclid OptProof Refinement Theorem: `optProg` is a provably drop-in replacement
for `refProg` under Solana's Firedancer-conformance sBPF semantics. -/
theorem opt_refines : Refines AtEntry refProg optProg := by
  apply refines_of_exits (mkProgram_noSyscalls _ _)
  intro m hm
  obtain ⟨n₁, m₁, hx₁, hn, hr₁, hm₁⟩ := ref_exits m hm
  obtain ⟨m₂, hx₂, hr₂, hm₂⟩ := opt_exits m hm
  exact ⟨n₁, m₁, 3, m₂, hx₁, hx₂, hn, by rw [hr₁, hr₂], by rw [hm₁, hm₂]⟩

end EuclidOptProof.Verified.AmmFeeDiv1024
