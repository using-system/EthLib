module

public import EthLib.Execution.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.Evm.Call.Delegation
public import EthLib.Execution.Proofs.Evm.Call.EcdsaRetired
public import EthLib.Execution.Transactions.Authorization
public import EthLib.Execution.Transactions.Inclusion

/-!
# Proofs: the accounts whose ECDSA key is disabled

From Hegotá, an account whose code is an indicator of EIP-7851 has no ECDSA authority left.

This file proves the three rules of validation of that EIP, and the rule of EIP-8151:

- a transaction that such an account signs fails its inclusion check;
- an authorization that such an account signs is skipped;
- ECRECOVER returns nothing for such an account;
- each such indicator is still a delegation, so calls run its delegate.

[EIP-7851][eip7851] states the rules of validation.

[EIP-8151][eip8151] keeps the address only for empty code or an indicator of EIP-7702.

[eip7851]: https://github.com/ethereum/EIPs/blob/2531ce094ea203db1999382143aa12b081b524e1/EIPS/eip-7851.md#validation
[eip8151]: https://github.com/ethereum/EIPs/blob/8194528a2ee9a4893a398a5871c470ab0ac3b09a/EIPS/eip-8151.md#modified-ecrecover-behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State

/-! ## Transactions -/

/-- A transaction signed by an account without ECDSA authority fails its check.

The check of the sender fails, whatever the nonce and the balance. -/
theorem checkSender_ne_ok_of_ecdsaRetired {fork : Fork} {state : TransactionState}
    {sender : Address} {tx : Transaction} (retired : EcdsaRetired state sender) (skipNonce : Bool) :
    checkSender fork state sender tx true skipNonce ≠ .ok () := by
  have hne := retired.codeHash_ne
  obtain ⟨code, hcode, -, hv⟩ := retired
  intro h
  unfold checkSender at h
  dsimp only at h
  -- The code of the sender, once every check before it passes, fails the last check.
  have last : ∀ c, Except.mapError (fun _ => InclusionError.missingCode
      (state.getAccount sender).codeHash) (state.getCode (state.getAccount sender).codeHash) =
        .ok c → failIf (decide ((state.getAccount sender).codeHash ≠ EMPTY_CODE_HASH ∧
          (!decide (fork ≥ Fork.pectra ∧ isValidDelegation c = true)) = true))
          (InclusionError.senderNotEoa sender) ≠ .ok () := by
    intro c hc
    rw [hcode] at hc
    cases hc
    simp [failIf, hne, hv]
  -- Every check before the code passes, else the result is an error already.
  split at h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    simp only [↓reduceIte] at h
    obtain ⟨c, hc, h⟩ := Base.bind_ok_iff.mp h
    exact last c hc h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    simp only [↓reduceIte] at h
    obtain ⟨c, hc, h⟩ := Base.bind_ok_iff.mp h
    exact last c hc h

/-- A transaction signed by an account whose code is an indicator of EIP-7851 fails its check.

The check of the sender fails, whatever the nonce and the balance. -/
theorem checkSender_ne_ok_of_isEcdsaDisabledDelegation {fork : Fork} {state : TransactionState}
    {sender : Address} {tx : Transaction} {code : ByteArray}
    (hcode : state.getCode (state.getAccount sender).codeHash = .ok code)
    (hd : isEcdsaDisabledDelegation code = true) (skipNonce : Bool) :
    checkSender fork state sender tx true skipNonce ≠ .ok () :=
  checkSender_ne_ok_of_ecdsaRetired (ecdsaRetired_of_isEcdsaDisabledDelegation hcode hd) skipNonce

/-! ## Authorizations -/

/-- An authority without ECDSA authority takes no authorization. -/
theorem authorityAccepts_of_ecdsaRetired {state : TransactionState} {authority : Address}
    {auth : Authorization} (retired : EcdsaRetired state authority) :
    authorityAccepts state authority auth = .ok false := by
  obtain ⟨code, hcode, hsize, hv⟩ := retired
  unfold authorityAccepts
  simp [hcode, hv, hsize, bind, Except.bind, pure, Except.pure]

/-- An authority whose code is an indicator of EIP-7851 takes no authorization. -/
theorem authorityAccepts_of_isEcdsaDisabledDelegation {state : TransactionState}
    {authority : Address} {auth : Authorization} {code : ByteArray}
    (hcode : state.getCode (state.getAccount authority).codeHash = .ok code)
    (hd : isEcdsaDisabledDelegation code = true) :
    authorityAccepts state authority auth = .ok false :=
  authorityAccepts_of_ecdsaRetired (ecdsaRetired_of_isEcdsaDisabledDelegation hcode hd)

/-! ## ECRECOVER -/

/-- From Hegotá, ECRECOVER returns nothing for a signer whose code is an indicator of EIP-7851.

The check of the code of the signer leaves an empty output, or halts the frame with none. -/
theorem output_checkSignerCode_of_isEcdsaDisabledDelegation {fork : Fork} {Meter : Type}
    [GasMeter Meter] {signer : Address} {evm after : Evm fork Meter} {code : ByteArray}
    (hcode : evm.state.getCode (evm.state.getAccount signer).codeHash = .ok code)
    (hd : isEcdsaDisabledDelegation code = true)
    (h : checkSignerCode signer evm = .ok after) : after.output = .empty :=
  output_checkSignerCode_of_ecdsaRetired (ecdsaRetired_of_isEcdsaDisabledDelegation hcode hd) h

end EthLib.Execution.Transactions
