import EuclidOptProof.Base

/-!
# Euclid OptProof Certificate: `ptoken_transfer_debit_credit`

Directly modeled on `spl_p_token-1.0.0.so`'s live PC 5183..5188 transfer debit/credit core (`sub64 src, amt; stxdw [r1+0], src; ldxdw dst, [r1+8]; add64 dst, amt; stxdw [r1+8], dst; mov64 r0, 0`) wrapped with LLVM-emitted dead intermediate stores, store-to-load/redundant reloads, and branchy zero-transfer checks — proving exact debit/credit accounting and byte-for-byte `m₂.mem = m₁.mem`.

- Kernel model: Solana writable account buffer (`AccountBufAt 32`, `r1 = 0x400000000`)
- Reference CU bounds: min `13`, worst-case `15` (15 instrs, 120 bytes)
- Optimized CU bounds: exact `9` (9 instrs, 72 bytes)
- Verified worst-case CU savings: `6` CUs (40.0%)

Proved mechanically against `asymmetric-research/lean-svm` (`Svm.Proof.Refine`) with complete kernel verification.
-/

namespace EuclidOptProof.Verified.PtokenTransferDebitCredit

open Svm
open EuclidOptProof

def refProg : Program := mkProgram .v0 #[0x101279, 0x1379, 0x317b, 0x1679, 0x10215, 0x261f, 0x617b, 0x101579, 0x81479, 0x8417b, 0x10515, 0x540f, 0x8417b, 0xb7, 0x95]
def optProg : Program := mkProgram .v0 #[0x101279, 0x1679, 0x261f, 0x617b, 0x81479, 0x240f, 0x8417b, 0xb7, 0x95]

@[sbpf] theorem refProg_version : refProg.version = .v0 := rfl
@[sbpf] theorem optProg_version : optProg.version = .v0 := rfl
@[sbpf] theorem refProg_vasAdjust : refProg.memCfg.vasAdjust = false := rfl
@[sbpf] theorem optProg_vasAdjust : optProg.memCfg.vasAdjust = false := rfl

-- Reference bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem ref_0 : refProg.instrAt 0 = some (.load .q 2 1 16) := by decide
theorem ref_1 : refProg.instrAt 1 = some (.load .q 3 1 0) := by decide
theorem ref_2 : refProg.instrAt 2 = some (.store .q 1 0 (.reg 3)) := by decide
theorem ref_3 : refProg.instrAt 3 = some (.load .q 6 1 0) := by decide
theorem ref_4 : refProg.instrAt 4 = some (.jmp .w64 .eq 2 (.imm 0) 1) := by decide
theorem ref_5 : refProg.instrAt 5 = some (.alu .w64 .sub 6 (.reg 2)) := by decide
theorem ref_6 : refProg.instrAt 6 = some (.store .q 1 0 (.reg 6)) := by decide
theorem ref_7 : refProg.instrAt 7 = some (.load .q 5 1 16) := by decide
theorem ref_8 : refProg.instrAt 8 = some (.load .q 4 1 8) := by decide
theorem ref_9 : refProg.instrAt 9 = some (.store .q 1 8 (.reg 4)) := by decide
theorem ref_10 : refProg.instrAt 10 = some (.jmp .w64 .eq 5 (.imm 0) 1) := by decide
theorem ref_11 : refProg.instrAt 11 = some (.alu .w64 .add 4 (.reg 5)) := by decide
theorem ref_12 : refProg.instrAt 12 = some (.store .q 1 8 (.reg 4)) := by decide
theorem ref_13 : refProg.instrAt 13 = some (.alu .w64 .mov 0 (.imm 0)) := by decide
theorem ref_14 : refProg.instrAt 14 = some (.exit) := by decide

-- Optimized bytecode decoding lemmas (verified by Lean kernel `decide`)
theorem opt_0 : optProg.instrAt 0 = some (.load .q 2 1 16) := by decide
theorem opt_1 : optProg.instrAt 1 = some (.load .q 6 1 0) := by decide
theorem opt_2 : optProg.instrAt 2 = some (.alu .w64 .sub 6 (.reg 2)) := by decide
theorem opt_3 : optProg.instrAt 3 = some (.store .q 1 0 (.reg 6)) := by decide
theorem opt_4 : optProg.instrAt 4 = some (.load .q 4 1 8) := by decide
theorem opt_5 : optProg.instrAt 5 = some (.alu .w64 .add 4 (.reg 2)) := by decide
theorem opt_6 : optProg.instrAt 6 = some (.store .q 1 8 (.reg 4)) := by decide
theorem opt_7 : optProg.instrAt 7 = some (.alu .w64 .mov 0 (.imm 0)) := by decide
theorem opt_8 : optProg.instrAt 8 = some (.exit) := by decide

/-- Exact symbolic execution, memory post-state, and CU bound of the optimized sBPF kernel. -/
theorem opt_exits (m : Machine) (h : AccountBufAt 32 m) :
    ∃ m', ExitsIn optProg 9 m m' ∧ m'.getReg 0 = (0 : U64) ∧ m'.mem = m.mem.setBytes (.input 0) (storeLE64 (storeLE64 (m.mem.bytes (.input 0)) 0 (loadLE64 (m.mem.bytes (.input 0)) 0 8 - loadLE64 (m.mem.bytes (.input 0)) 16 8) 8) 8 (loadLE64 (m.mem.bytes (.input 0)) 8 8 + loadLE64 (m.mem.bytes (.input 0)) 16 8) 8) := by
  obtain ⟨hpc, hfr, hr1, r0, hbuf⟩ := h
  refine ⟨?m0, ?hx0, ?hr0, ?hm0⟩
  case hx0 =>
    sbpf_mem_step opt_0 16 hbuf
    sbpf_mem_step opt_1 0 hbuf
    sbpf_next opt_2
    sbpf_mem_step opt_3 0 hbuf
    sbpf_mem_step opt_4 8 hbuf
    sbpf_next opt_5
    sbpf_mem_step opt_6 8 hbuf
    sbpf_next opt_7
    sbpf_exit opt_8
  case hr0 => sbpf_mem_eq hbuf
  case hm0 => sbpf_buf_eq hbuf

/-- Exhaustive symbolic execution of the reference sBPF kernel across all branches, proving bit-exact `r0` & byte-for-byte memory equivalence and `opt_cu ≤ n_ref`. -/
theorem ref_exits (m : Machine) (h : AccountBufAt 32 m) :
    ∃ n m', ExitsIn refProg n m m' ∧ 9 ≤ n ∧ m'.getReg 0 = (0 : U64) ∧ m'.mem = m.mem.setBytes (.input 0) (storeLE64 (storeLE64 (m.mem.bytes (.input 0)) 0 (loadLE64 (m.mem.bytes (.input 0)) 0 8 - loadLE64 (m.mem.bytes (.input 0)) 16 8) 8) 8 (loadLE64 (m.mem.bytes (.input 0)) 8 8 + loadLE64 (m.mem.bytes (.input 0)) 16 8) 8) := by
  obtain ⟨hpc, hfr, hr1, r0, hbuf⟩ := h
  by_cases hb0 : loadLE64 r0.data 16 8 = (0 : U64)
  · -- branch `hb0` holds
    try simp [sbpf] at hb0
    refine ⟨13, ?m0, ?hx0, by omega, ?hr0, ?hm0⟩
    case hx0 =>
      sbpf_mem_step ref_0 16 hbuf
      sbpf_mem_step ref_1 0 hbuf
      sbpf_mem_step ref_2 0 hbuf
      sbpf_mem_step ref_3 0 hbuf
      sbpf_next ref_4
      sbpf_mem_step ref_6 0 hbuf
      sbpf_mem_step ref_7 16 hbuf
      sbpf_mem_step ref_8 8 hbuf
      sbpf_mem_step ref_9 8 hbuf
      sbpf_next ref_10
      sbpf_mem_step ref_12 8 hbuf
      sbpf_next ref_13
      sbpf_exit ref_14
    case hr0 => sbpf_mem_eq hbuf
    case hm0 => sbpf_buf_eq hbuf
  · -- branch `¬ (hb0)` holds
    try simp [sbpf] at hb0
    refine ⟨15, ?m1, ?hx1, by omega, ?hr1, ?hm1⟩
    case hx1 =>
      sbpf_mem_step ref_0 16 hbuf
      sbpf_mem_step ref_1 0 hbuf
      sbpf_mem_step ref_2 0 hbuf
      sbpf_mem_step ref_3 0 hbuf
      sbpf_next ref_4
      sbpf_next ref_5
      sbpf_mem_step ref_6 0 hbuf
      sbpf_mem_step ref_7 16 hbuf
      sbpf_mem_step ref_8 8 hbuf
      sbpf_mem_step ref_9 8 hbuf
      sbpf_next ref_10
      sbpf_next ref_11
      sbpf_mem_step ref_12 8 hbuf
      sbpf_next ref_13
      sbpf_exit ref_14
    case hr1 => sbpf_mem_eq hbuf
    case hm1 => sbpf_buf_eq hbuf

/-- Main Euclid OptProof Refinement Theorem: `optProg` is a provably drop-in replacement
for `refProg` under Solana's Firedancer-conformance sBPF semantics. -/
theorem opt_refines : Refines (AccountBufAt 32) refProg optProg := by
  apply refines_of_exits (mkProgram_noSyscalls _ _)
  intro m hm
  obtain ⟨n₁, m₁, hx₁, hn, hr₁, hm₁⟩ := ref_exits m hm
  obtain ⟨m₂, hx₂, hr₂, hm₂⟩ := opt_exits m hm
  exact ⟨n₁, m₁, 9, m₂, hx₁, hx₂, hn, by rw [hr₁, hr₂], by rw [hm₁, hm₂]⟩

end EuclidOptProof.Verified.PtokenTransferDebitCredit
