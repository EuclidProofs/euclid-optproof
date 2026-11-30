import EuclidOptProof.Base

/-!
# Euclid OptProof Certificate: `vault_net_fee_deduct`

Multi-register Solana vault settlement kernel computing net lamport payout `(gross - floor(gross / 256)) + rebate` (`r1` = gross lamports, `r2` = maker rebate) with branchy remainder adjustment, dead telemetry writes, and scratch copy spills.

- Kernel model: Pure register hot path (`AtEntry`)
- Reference CU bounds: min `13`, worst-case `14` (14 instrs, 112 bytes)
- Optimized CU bounds: exact `6` (6 instrs, 48 bytes)
- Verified worst-case CU savings: `8` CUs (57.1%)

Proved mechanically against `asymmetric-research/lean-svm` (`Svm.Proof.Refine`) with complete kernel verification.
-/

namespace EuclidOptProof.Verified.VaultNetFeeDeduct

open Svm
open EuclidOptProof

def refProg : Program := mkProgram .v0 #[0x14bf, 0x13bf, 0x10000000397, 0x10315, 0x341f, 0x10000000437, 0x15bf, 0x547, 0x16bf, 0x461f, 0x260f, 0x607, 0x60bf, 0x95]
def optProg : Program := mkProgram .v0 #[0x14bf, 0x800000477, 0x10bf, 0x401f, 0x200f, 0x95]

@[sbpf] theorem refProg_version : refProg.version = .v0 := rfl
@[sbpf] theorem optProg_version : optProg.version = .v0 := rfl

-- Reference bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem ref_0 : refProg.instrAt 0 = some (.alu .w64 .mov 4 (.reg 1)) := by decide
theorem ref_1 : refProg.instrAt 1 = some (.alu .w64 .mov 3 (.reg 1)) := by decide
theorem ref_2 : refProg.instrAt 2 = some (.alu .w64 .mod 3 (.imm 256)) := by decide
theorem ref_3 : refProg.instrAt 3 = some (.jmp .w64 .eq 3 (.imm 0) 1) := by decide
theorem ref_4 : refProg.instrAt 4 = some (.alu .w64 .sub 4 (.reg 3)) := by decide
theorem ref_5 : refProg.instrAt 5 = some (.alu .w64 .div 4 (.imm 256)) := by decide
theorem ref_6 : refProg.instrAt 6 = some (.alu .w64 .mov 5 (.reg 1)) := by decide
theorem ref_7 : refProg.instrAt 7 = some (.alu .w64 .or 5 (.imm 0)) := by decide
theorem ref_8 : refProg.instrAt 8 = some (.alu .w64 .mov 6 (.reg 1)) := by decide
theorem ref_9 : refProg.instrAt 9 = some (.alu .w64 .sub 6 (.reg 4)) := by decide
theorem ref_10 : refProg.instrAt 10 = some (.alu .w64 .add 6 (.reg 2)) := by decide
theorem ref_11 : refProg.instrAt 11 = some (.alu .w64 .add 6 (.imm 0)) := by decide
theorem ref_12 : refProg.instrAt 12 = some (.alu .w64 .mov 0 (.reg 6)) := by decide
theorem ref_13 : refProg.instrAt 13 = some (.exit) := by decide

-- Optimized bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem opt_0 : optProg.instrAt 0 = some (.alu .w64 .mov 4 (.reg 1)) := by decide
theorem opt_1 : optProg.instrAt 1 = some (.alu .w64 .rsh 4 (.imm 8)) := by decide
theorem opt_2 : optProg.instrAt 2 = some (.alu .w64 .mov 0 (.reg 1)) := by decide
theorem opt_3 : optProg.instrAt 3 = some (.alu .w64 .sub 0 (.reg 4)) := by decide
theorem opt_4 : optProg.instrAt 4 = some (.alu .w64 .add 0 (.reg 2)) := by decide
theorem opt_5 : optProg.instrAt 5 = some (.exit) := by decide

/-- Exact symbolic execution, memory post-state, and CU bound of the optimized sBPF kernel. -/
theorem opt_exits (m : Machine) (h : AtEntry m) :
    ∃ m', ExitsIn optProg 6 m m' ∧ m'.getReg 0 = ((m.getReg 1 - (m.getReg 1 >>> (8 : U64))) + m.getReg 2) ∧ m'.mem = m.mem := by
  obtain ⟨hpc, hfr⟩ := h
  refine ⟨?m0, ?hx0, ?hr0, ?hm0⟩
  case hx0 =>
    sbpf_next opt_0
    sbpf_next opt_1
    sbpf_next opt_2
    sbpf_next opt_3
    sbpf_next opt_4
    sbpf_exit opt_5
  case hr0 => sbpf_eq
  case hm0 => sbpf_mem

/-- Exhaustive symbolic execution of the reference sBPF kernel across all branches, proving bit-exact `r0` & byte-for-byte memory equivalence and `opt_cu ≤ n_ref`. -/
theorem ref_exits (m : Machine) (h : AtEntry m) :
    ∃ n m', ExitsIn refProg n m m' ∧ 6 ≤ n ∧ m'.getReg 0 = ((m.getReg 1 - (m.getReg 1 >>> (8 : U64))) + m.getReg 2) ∧ m'.mem = m.mem := by
  obtain ⟨hpc, hfr⟩ := h
  by_cases hb0 : (m.getReg 1 % (256 : U64)) = (0 : U64)
  · -- branch `hb0` holds
    try simp [sbpf] at hb0
    refine ⟨13, ?m0, ?hx0, by omega, ?hr0, ?hm0⟩
    case hx0 =>
      sbpf_next ref_0
      sbpf_next ref_1
      sbpf_next ref_2
      sbpf_next ref_3
      sbpf_next ref_5
      sbpf_next ref_6
      sbpf_next ref_7
      sbpf_next ref_8
      sbpf_next ref_9
      sbpf_next ref_10
      sbpf_next ref_11
      sbpf_next ref_12
      sbpf_exit ref_13
    case hr0 => sbpf_eq
    case hm0 => sbpf_mem
  · -- branch `¬ (hb0)` holds
    try simp [sbpf] at hb0
    refine ⟨14, ?m1, ?hx1, by omega, ?hr1, ?hm1⟩
    case hx1 =>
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
      sbpf_next ref_10
      sbpf_next ref_11
      sbpf_next ref_12
      sbpf_exit ref_13
    case hr1 => sbpf_eq
    case hm1 => sbpf_mem

/-- Main Euclid OptProof Refinement Theorem: `optProg` is a provably drop-in replacement
for `refProg` under Solana's Firedancer-conformance sBPF semantics. -/
theorem opt_refines : Refines AtEntry refProg optProg := by
  apply refines_of_exits (mkProgram_noSyscalls _ _)
  intro m hm
  obtain ⟨n₁, m₁, hx₁, hn, hr₁, hm₁⟩ := ref_exits m hm
  obtain ⟨m₂, hx₂, hr₂, hm₂⟩ := opt_exits m hm
  exact ⟨n₁, m₁, 6, m₂, hx₁, hx₂, hn, by rw [hr₁, hr₂], by rw [hm₁, hm₂]⟩

end EuclidOptProof.Verified.VaultNetFeeDeduct
