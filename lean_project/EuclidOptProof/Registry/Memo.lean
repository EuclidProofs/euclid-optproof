import EuclidOptProof.Registry.MemoElf
import Svm.Spec.Runtime.ProgramLoad
import Svm.Proof.ProgramSyscalls

/-!
# SPL Memo: the deployed binary can only ever call `abort` and `sol_log_`

Binary SHA-256: `f520eaf096361abbb9639ea4dc3e5388a87b9330e121f476607b87c46ef67954` (bytes in `MemoElf.lean`).

Stated for the program that `lean-svm`'s loader produces from the exact bytes
deployed on mainnet (`MemoElf.lean`), under both the empty feature set and the
set with every feature gate active.

`syscalls_only_log_or_abort` covers every execution: any input, any register
and memory contents, any program counter (so code reached through `callx`
is included), any compute budget.  In particular the program can never
perform a cross-program invocation (`sol_invoke_signed_*`), so it cannot ask
another program to act with the signatures it was given.

The checks of the concrete image are discharged by `native_decide`
(as in `lean-svm`'s own p-token example): they trust Lean's compiler in
addition to its kernel.
-/

namespace EuclidOptProof.Registry.Memo
open Svm

/-- The program account as it exists on chain: the ELF, owned by loader v2. -/
def account : Account := { data := elf, lamports := 1, owner := Pubkey.bpfLoader, executable := true }

/-- The two syscalls Memo may reach. -/
def allowed (k : U32) : Bool := k == symbolKey "abort" || k == symbolKey "sol_log_"

/-- The loader accepts the deployed bytes and the result passes verification. -/
theorem loads_none : (readyProgram .none account).isSome = true := by native_decide
theorem loads_all : (readyProgram .all account).isSome = true := by native_decide

/-- Every direct call in the relocated text is an internal call, `abort` or `sol_log_`. -/
theorem calls_none : ((readyProgram .none account).all fun r => r.program.callsOnly allowed) = true := by
  native_decide
theorem calls_all : ((readyProgram .all account).all fun r => r.program.callsOnly allowed) = true := by
  native_decide

/-- **No execution of the deployed Memo program ever requests a syscall other
than `abort` or `sol_log_`.**  `f` is either extreme of the feature set. -/
theorem syscalls_only_log_or_abort {f : FeatureSet} (hf : f = .none ∨ f = .all)
    {r : ReadyProgram} (loaded : readyProgram f account = some r)
    {s after : VmState} {k : U32} (ran : step r.program s = .syscall k after) :
    k = symbolKey "abort" ∨ k = symbolKey "sol_log_" := by
  have checked : r.program.callsOnly allowed = true := by
    rcases hf with rfl | rfl
    · have := calls_none; rw [loaded] at this; exact this
    · have := calls_all; rw [loaded] at this; exact this
  have ok := Program.callsOnly_step checked ran
  simpa [allowed] using ok

/-- In particular: never a cross-program invocation. -/
theorem never_invokes {f : FeatureSet} (hf : f = .none ∨ f = .all)
    {r : ReadyProgram} (loaded : readyProgram f account = some r)
    {s after : VmState} {k : U32} (ran : step r.program s = .syscall k after) :
    k ≠ symbolKey "sol_invoke_signed_rust" ∧ k ≠ symbolKey "sol_invoke_signed_c" := by
  have keys : symbolKey "abort" ≠ symbolKey "sol_invoke_signed_rust" ∧
      symbolKey "abort" ≠ symbolKey "sol_invoke_signed_c" ∧
      symbolKey "sol_log_" ≠ symbolKey "sol_invoke_signed_rust" ∧
      symbolKey "sol_log_" ≠ symbolKey "sol_invoke_signed_c" := by native_decide
  rcases syscalls_only_log_or_abort hf loaded ran with rfl | rfl
  · exact ⟨keys.1, keys.2.1⟩
  · exact ⟨keys.2.2.1, keys.2.2.2⟩

end EuclidOptProof.Registry.Memo
