module

public import EthLib.Execution.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.Evm.Call.Delegation
public import EthLib.Execution.Proofs.Evm.Call.Rebuild
public import EthLib.Execution.Proofs.Evm.Call.StaticMessage

/-!
# Proofs: the accounts without ECDSA authority

An account whose code is neither empty nor an indicator of EIP-7702 has no ECDSA authority.

ECRECOVER of EIP-8151 returns nothing for it, and the default code of EIP-8141 never runs for it.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork Hash32)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State (EMPTY_ACCOUNT EMPTY_CODE_HASH TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The accounts without ECDSA authority -/

/-- The code at `address` is neither empty nor an indicator of EIP-7702.

The sender check of EIP-3607 refuses such an account, and so do EIP-7702 and EIP-8151. -/
def EcdsaRetired (state : TransactionState) (address : Address) : Prop :=
  ∃ code, state.getCode (state.getAccount address).codeHash = .ok code ∧ code.size ≠ 0 ∧
    isValidDelegation code = false

/-- The code hash of an account without ECDSA authority is not the hash of the empty code.

So the default code of EIP-8141 never runs for it. -/
theorem EcdsaRetired.codeHash_ne {state : TransactionState} {address : Address}
    (h : EcdsaRetired state address) : (state.getAccount address).codeHash ≠ EMPTY_CODE_HASH := by
  obtain ⟨code, hc, hsize, -⟩ := h
  intro he
  rw [he] at hc
  simp only [TransactionState.getCode, ↓reduceIte, Except.ok.injEq] at hc
  subst hc
  exact hsize rfl

/-- An account whose code is an indicator of EIP-7851 has no ECDSA authority. -/
theorem ecdsaRetired_of_isEcdsaDisabledDelegation {state : TransactionState} {address : Address}
    {code : ByteArray} (hcode : state.getCode (state.getAccount address).codeHash = .ok code)
    (hd : isEcdsaDisabledDelegation code = true) : EcdsaRetired state address := by
  refine ⟨code, hcode, ?_, isValidDelegation_eq_false_of_isEcdsaDisabledDelegation hd⟩
  rw [size_of_isEcdsaDisabledDelegation hd]
  decide

/-- No contract is deployed at an account without ECDSA authority. -/
theorem EcdsaRetired.accountDeployable {state : TransactionState} {address : Address}
    (h : EcdsaRetired state address) : state.accountDeployable address = false := by
  unfold TransactionState.accountDeployable
  simp [h.codeHash_ne]

/-- An account without ECDSA authority is not empty. -/
theorem EcdsaRetired.accountExistsAndIsEmpty {state : TransactionState} {address : Address}
    (h : EcdsaRetired state address) : state.accountExistsAndIsEmpty address = false := by
  cases he : state.accountExistsAndIsEmpty address
  · rfl
  · have hsome := (accountExistsAndIsEmpty_iff_eq_some state address).mp he
    exfalso
    apply h.codeHash_ne
    simp [TransactionState.getAccount, hsome, EMPTY_ACCOUNT]

/-- From Hegotá, ECRECOVER returns nothing for a signer without ECDSA authority.

The check of the code of the signer leaves an empty output, or halts the frame with none. -/
theorem output_checkSignerCode_of_ecdsaRetired {signer : Address} {evm after : Evm fork Meter}
    (retired : EcdsaRetired evm.state signer) (h : checkSignerCode signer evm = .ok after) :
    after.output = .empty := by
  obtain ⟨code, hcode, hsize, hv⟩ := retired
  unfold checkSignerCode at h
  dsimp only at h
  split at h
  · cases h
    rfl
  · next paid hpaid =>
      obtain ⟨c, hc, h⟩ := Base.bind_ok_iff.mp h
      -- The charge and the access keep the state, so the code read is that of the start.
      have hs : paid.state = evm.state := by
        obtain ⟨_, -, hp⟩ := Base.bind_ok_iff.mp hpaid
        cases hp
        show (accessAddress evm signer).2.state = evm.state
        unfold accessAddress
        split <;> rfl
      -- A read of an account changes no account and no code.
      have hr : accountCode (recordAccountRead paid signer) signer =
          (evm.state.getCode (evm.state.getAccount signer).codeHash).mapError .state := by
        rw [← hs]
        rfl
      rw [hr, hcode] at hc
      cases hc
      have hne : code.isEmpty = false := beq_eq_false_iff_ne.mpr hsize
      simp only [hne, hv, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
      cases h
      rfl

end EthLib.Execution.Evm
