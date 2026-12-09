module

public import EthLib.Execution.Proofs.Evm.Call.EcdsaRetiredKept
public import EthLib.Execution.Proofs.Transactions.EcdsaDisabled
public import EthLib.Execution.Proofs.Transactions.FrameMarks
public import EthLib.Execution.Proofs.Transactions.Rebuild
public import EthLib.Execution.Proofs.Transactions.StorageInvariant

/-!
# Proofs: every transaction keeps an account without ECDSA authority

From Hegotá, a transaction or a frame transaction of EIP-8141 keeps such a code at such an account.

The account refuses every authorization of EIP-7702, and a creation never goes to it.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork} {address : Address}

/-! ## The steps around the message -/

/-- A change of one account that keeps its code hash keeps every code hash and pending code hash.
-/
private theorem codeHash_pendingCode_modifyState {tx tx' : TransactionState} {other : Address}
    {f : Account → Except StateError Account}
    (hf : ∀ account account', f account = .ok account' → account'.codeHash = account.codeHash)
    (h : tx.modifyState fork other f = .ok tx') :
    (tx'.getAccount address).codeHash = (tx.getAccount address).codeHash ∧
      tx'.pendingCode = tx.pendingCode := by
  obtain ⟨account, hacc, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  refine ⟨?_, TransactionState.pendingCode_modifyState h⟩
  by_cases ho : address = other
  · subst ho
    rw [hself, hf _ _ hacc]
  · rw [hother address ho]

variable {Meter : Type} [GasMeter Meter]

/-- An authorization keeps the invariant, the code hash at `address` and the pending code hashes.

The account at `address` refuses it, and its indicator has another hash than that account.

The state must have no pending code hash at `address`, as before the message. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.applyAuthorization {chainId : Nat}
    {done done' : Delegations Meter} {auth : Authorization}
    (h : Transactions.applyAuthorization fork chainId done auth = .ok done')
    (hne : keccak256 (delegationCode auth) ≠ (done.state.getAccount address).codeHash)
    (hpend : done.state.pendingCode[address]? = none) (good : RetiredInvariant address done.state) :
    RetiredInvariant address done'.state ∧
      (done'.state.getAccount address).codeHash = (done.state.getAccount address).codeHash ∧
      done'.state.pendingCode = done.state.pendingCode := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨haccept, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact ⟨good, rfl, rfl⟩
  · exact ⟨good.of_readsMore (.recordAccountRead _ _), rfl, rfl⟩
  · -- The account at `address` refuses every authorization.
    have hw : authority ≠ address := by
      rintro rfl
      rw [authorityAccepts_of_ecdsaRetired good.retired] at haccept
      cases haccept
    obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    obtain ⟨coded, hcode, hdelegate⟩ := bind_ok_iff.mp hdelegate
    obtain ⟨bumped, hnonce, hdelegate⟩ := bind_ok_iff.mp hdelegate
    cases hdelegate
    have g0 : RetiredInvariant address (done.state.recordAccountRead authority) :=
      good.of_readsMore (.recordAccountRead _ _)
    obtain ⟨-, hother⟩ := TransactionState.getAccount_setCode hcode
    have hacc1 : (coded.getAccount address).codeHash =
        ((done.state.recordAccountRead authority).getAccount address).codeHash := by
      simp only [TransactionState.getAccount, hother address (Ne.symm hw)]
    -- The indicator has another hash than the code at `address`, and nothing is pending there.
    have g1 : RetiredInvariant address coded := g0.setCode hcode hw (.inr ⟨hne, fun _ hp => by
      rw [show (done.state.recordAccountRead authority).pendingCode = done.state.pendingCode
        from rfl, hpend] at hp
      cases hp⟩)
    obtain ⟨hacc2, hpend2⟩ := codeHash_pendingCode_modifyState (address := address)
      (fun _ _ hc => by cases hc; rfl) hnonce
    exact ⟨g1.incrementNonce hnonce, hacc2.trans hacc1,
      hpend2.trans ((TransactionState.pendingCode_setCode hcode).trans rfl)⟩

/-- Authorizations that succeed keep the invariant.

No indicator that they set may have the hash of the code at `address`. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.foldlM_applyAuthorization {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      (∀ auth ∈ auths,
        keccak256 (delegationCode auth) ≠ (start.state.getAccount address).codeHash) →
      start.state.pendingCode[address]? = none →
      auths.foldlM (Transactions.applyAuthorization fork chainId) start = .ok done →
      RetiredInvariant address start.state → RetiredInvariant address done.state := by
  intro auths
  induction auths with
  | nil =>
    intro start done _ _ h good
    cases h
    exact good
  | cons auth rest ih =>
    intro start done hne hpend h good
    obtain ⟨next, hnext, h⟩ := bind_ok_iff.mp h
    obtain ⟨g, hacc, hp⟩ := good.applyAuthorization hnext (hne auth List.mem_cons_self) hpend
    exact ih (fun a ha => by rw [hacc]; exact hne a (.tail _ ha)) (by rw [hp]; exact hpend) h g

/-- The first frame of a message keeps the invariant, and a creation goes to another address.

No indicator that an authorization sets may have the hash of the code at `address`. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.prepareFirstFrame {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : Transactions.prepareFirstFrame (Meter := Meter) chainId message state substate auths
      paid = .ok first)
    (hne : ∀ auth ∈ auths, keccak256 (delegationCode auth) ≠ (state.getAccount address).codeHash)
    (hpend : state.pendingCode[address]? = none) (good : RetiredInvariant address state) :
    RetiredInvariant address first.state ∧
      (message.target = none → message.currentTarget ≠ address) := by
  cases htarget : message.target with
  | none =>
    obtain ⟨hdep, _, -, rfl⟩ := prepareFirstFrame_create_eq_ok htarget h
    refine ⟨good.of_readsMore (.recordAccountRead _ _), fun _ hat => ?_⟩
    -- A creation needs an address where a contract may be deployed, by EIP-684.
    rw [hat, show (state.recordAccountRead address).accountDeployable address =
      state.accountDeployable address from rfl, good.retired.accountDeployable] at hdep
    cases hdep
  | some target =>
    obtain ⟨done, hdone, read0, _, c, hread, -, -, hframe⟩ :=
      prepareFirstFrame_call_eq_ok htarget h
    have hauth : RetiredInvariant address done.state :=
      good.foldlM_applyAuthorization hne hpend hdone
    -- After the authorizations, the first frame only records reads.
    have base : RetiredInvariant address read0 := by
      rw [hread]
      split
      · exact hauth.of_readsMore (.recordAccountRead _ _)
      · exact hauth
    have base' : RetiredInvariant address (read0.recordAccountRead target) :=
      base.of_readsMore (.recordAccountRead _ _)
    refine ⟨?_, nofun⟩
    rcases hframe with ⟨-, rfl⟩ | ⟨delegate, _, _, -, -, -, rfl⟩
    · exact base'
    · exact base'.of_readsMore (.recordAccountRead _ _)

/-- From London, the message of a transaction or of a system call keeps the invariant.

No indicator that its authorizations set may have the hash of the code at `address`.

The state must have no pending code hash at `address`, as at the start of a transaction. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.processMessageCall [LawfulGasMeter Meter]
    (hfork : .london ≤ fork) (apart : IndicatorsNotEmpty) {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : Transactions.processMessageCall (Meter := Meter) chainId message state substate auths
      paid = .ok output)
    (hne : ∀ auth ∈ auths, keccak256 (delegationCode auth) ≠ (state.getAccount address).codeHash)
    (hpend : state.pendingCode[address]? = none) (good : RetiredInvariant address state) :
    RetiredInvariant address output.state := by
  rw [processMessageCall_unfold] at h
  cases hprep : Transactions.prepareFirstFrame (Meter := Meter) chainId message state substate
    auths paid with
  | error p =>
    rw [hprep] at h
    obtain ⟨e, read⟩ := p
    dsimp only at h
    split at h
    · cases h
    -- A halt before the first frame keeps the state, with the reads of the preparation.
    · cases h
      exact good.of_same rfl (fun _ => rfl) rfl rfl
  | ok first =>
    rw [hprep] at h
    dsimp only at h
    obtain ⟨good1, hcreate⟩ := good.prepareFirstFrame hprep hne hpend
    have hcur := (substate_prepareFirstFrame hprep).2.2.2
    cases htarget : message.target with
    | none =>
      rw [htarget] at h
      dsimp only at h
      obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
      cases h
      have g := (good1.processCreateMessage hfork apart hrun
        (by rw [hcur]; exact hcreate htarget)).1
      rw [state_ofFrame]
      split
      · exact g
      · exact g.writePendingCode
    | some target =>
      rw [htarget] at h
      dsimp only at h
      obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
      cases h
      have g := (good1.processMessage hfork apart hrun).1
      rw [state_ofFrame]
      split
      · exact g
      · exact g.writePendingCode

/-- The purchase of gas keeps the invariant, the code hash at `address` and the pending hashes. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.buyGas {env : BlockEnvironment fork}
    {state bought : TransactionState} {sender : Address} {tx : Transaction}
    (h : Transactions.buyGas env state sender tx = .ok bought)
    (good : RetiredInvariant address state) :
    RetiredInvariant address bought ∧
      (bought.getAccount address).codeHash = (state.getAccount address).codeHash ∧
      bought.pendingCode = state.pendingCode := by
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  have hf : ∀ {f : Account → Except StateError Account}, (∀ account account',
      f account = .ok account' → account'.codeHash = account.codeHash) →
      mid.modifyState fork sender f = .ok bought →
      RetiredInvariant address mid → RetiredInvariant address bought ∧
        (bought.getAccount address).codeHash = (mid.getAccount address).codeHash ∧
        bought.pendingCode = mid.pendingCode := fun hf h g =>
    ⟨g.modifyState hf h, codeHash_pendingCode_modifyState hf h⟩
  obtain ⟨a1, p1⟩ := codeHash_pendingCode_modifyState (address := address)
    (fun _ _ hc => by cases hc; rfl) h1
  obtain ⟨g2, a2, p2⟩ := hf (fun _ _ hd => by
    split at hd
    · cases hd
      rfl
    · cases hd) h2 (good.incrementNonce h1)
  exact ⟨g2, a2.trans a1, p2.trans p1⟩

/-- The settlement of gas keeps the invariant.

Before Paris, it may delete an empty beneficiary, and the account at `address` is not empty. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.settleGas {env : BlockEnvironment fork}
    {state settled : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter gasUsed : Nat}
    (h : Transactions.settleGas env state sender tx gasLeft refundCounter = .ok (settled, gasUsed))
    (good : RetiredInvariant address state) : RetiredInvariant address settled := by
  have credit : ∀ {s s' : TransactionState} {other : Address} {amount : Nat},
      creditEther fork s other amount = .ok s' → RetiredInvariant address s →
        RetiredInvariant address s' := by
    intro s s' other amount hc g
    unfold creditEther at hc
    split at hc
    · exact g.createEther hc
    · cases hc
  unfold Transactions.settleGas at h
  obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨paid, h2, h⟩ := bind_ok_iff.mp h
  cases h
  have g1 := credit h1 good
  unfold payBeneficiary at h2
  split at h2
  · cases h2
    split
    · rename_i hempty
      have hne : env.coinbase ≠ address := by
        rintro rfl
        rw [g1.retired.accountExistsAndIsEmpty] at hempty
        cases hempty
      exact g1.destroyAccount hne
    · exact g1
  · exact credit h2 g1

/-- An account without ECDSA authority has a code hash that no indicator of the list has.

The list must be apart from the codes of the state, and these codes must have their hashes. -/
theorem keccak256_delegationCode_ne_of_ecdsaRetired {auths : List Authorization}
    {state : TransactionState} (apart : IndicatorsApart auths state)
    (codes : ∀ codeHash code, state.getCode codeHash = .ok code → keccak256 code = codeHash)
    (retired : EcdsaRetired state address) :
    ∀ auth ∈ auths, keccak256 (delegationCode auth) ≠ (state.getAccount address).codeHash := by
  intro auth hmem heq
  obtain ⟨code, hc, hsize, hv⟩ := retired
  rw [← heq] at hc
  rcases apart auth hmem code hc with hd | hd
  · -- The code would be that indicator, which is empty or an indicator of EIP-7702.
    subst hd
    by_cases ha : auth.address = NULL_ADDRESS
    · simp only [delegationCode, ha, ↓reduceIte] at hsize
      exact hsize rfl
    · simp only [delegationCode, ha, ↓reduceIte, isValidDelegation_delegationIndicator] at hv
      cases hv
  · exact hd (codes _ _ hc)

/-! ## The transaction -/

/-- From Hegotá, a run of a transaction with any lawful gas meter keeps the invariant on its block.

No indicator that it lists may collide with a code of the block state. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.runTransaction [LawfulGasMeter Meter]
    (hfork : .hegota ≤ fork) (indicators : IndicatorsNotEmpty) {env : BlockEnvironment fork}
    {block : BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : Transactions.runTransaction Meter env block included tx = .ok out)
    (apart : IndicatorsApart tx.authorizations (.ofBlock block))
    (good : RetiredInvariant address (.ofBlock block)) :
    RetiredInvariant address (.ofBlock out.block) := by
  obtain ⟨target, bought, message, output, settled, -, hbought, -, houtput, hsettle,
    hdelete, same⟩ := runTransaction_deletes_created (Nat.le_trans (by decide) hfork) h
  obtain ⟨good1, hacc1, hpend1⟩ := good.buyGas hbought
  have good2 := good1.processMessageCall (Nat.le_trans (by decide) hfork) indicators houtput
    (fun auth hmem => by
      rw [hacc1]
      exact keccak256_delegationCode_ne_of_ecdsaRetired apart good.codes good.retired auth hmem)
    (by rw [hpend1]; simp [TransactionState.ofBlock])
  have good3 := good2.settleGas hsettle
  -- From Cancun, the deletions change only accounts that the transaction created.
  have hout := same address (by rw [Std.ExtTreeSet.mem_toList]; exact good3.fresh)
  have hcode : ∀ codeHash, out.state.getCode codeHash = settled.getCode codeHash :=
    getCode_deleteAccounts hdelete
  -- The state joins the block, with no pending code hash and no created account.
  have hacc : (TransactionState.ofBlock out.block).getAccount address =
      settled.getAccount address := by
    simp only [TransactionState.getAccount, TransactionOutput.block]
    rw [← hout.1]
    exact congrArg (fun o => Option.getD o EMPTY_ACCOUNT)
      (TransactionState.getAccountOptional_incorporateTxIntoBlock out.state address)
  have hcode' : ∀ codeHash, (TransactionState.ofBlock out.block).getCode codeHash =
      settled.getCode codeHash := fun codeHash =>
    (TransactionState.getCode_incorporateTxIntoBlock out.state codeHash).trans (hcode codeHash)
  obtain ⟨codes, ⟨code, hc, hr⟩, -, -⟩ := good3
  refine ⟨fun hh c hc' => codes hh c (by rw [← hcode']; exact hc'), ⟨code, ?_, hr⟩,
    fun _ hp => by simp [TransactionState.ofBlock] at hp, by simp [TransactionState.ofBlock]⟩
  rw [hacc, hcode']
  exact hc

/-- From Hegotá, a transaction keeps the invariant on its block.

No indicator that it lists may collide with a code of the block state. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.processTransaction (hfork : .hegota ≤ fork)
    (indicators : IndicatorsNotEmpty) {env : BlockEnvironment fork} {block : BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : Transactions.processTransaction env block included tx = .ok out)
    (apart : IndicatorsApart tx.authorizations (.ofBlock block))
    (good : RetiredInvariant address (.ofBlock block)) :
    RetiredInvariant address (.ofBlock out.block) := by
  rw [processTransaction_of_glamsterdam (Nat.le_trans (by decide) hfork)] at h
  exact good.runTransaction hfork indicators h apart

/-! ## A frame transaction -/

/-- From London, each step of a frame transaction keeps the invariant and the block.

Its checks and claims only read, and its approval raises nonces, sets a balance and writes slots.

Each frame runs a call, and a call that succeeds writes its pending code hashes.

A rollback restores an earlier state. -/
theorem frameSteps_retiredInvariant (hfork : .london ≤ fork) (apart : IndicatorsNotEmpty)
    (parent : BlockState) {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles
      (fun s => RetiredInvariant address s ∧ s.parent = parent) where
  read _ valid := ⟨valid.1.of_readsMore (.recordAccountRead _ _), valid.2⟩
  clearTransient valid := ⟨valid.1.of_same rfl (fun _ => rfl) rfl rfl, valid.2⟩
  withReads valid _ := ⟨valid.1.of_same rfl (fun _ => rfl) rfl rfl, valid.2⟩
  claim valid h := by
    have hr := proveClaim_readsMore h
    refine ⟨valid.1.of_readsMore hr, ?_⟩
    rw [hr.rest]
    exact valid.2
  approve _ valid h := by
    have r := rel_of_approved
      (P := fun a b => (RetiredInvariant address a → RetiredInvariant address b) ∧
        b.parent = a.parent)
      (fun _ => ⟨fun g => g, rfl⟩)
      (fun hab hbc => ⟨fun g => hbc.1 (hab.1 g), hbc.2.trans hab.2⟩)
      (fun h => ⟨fun g => g.incrementNonce h, TransactionState.parent_modifyState h⟩)
      (fun h => ⟨fun g => g.setAccountBalance h, TransactionState.parent_modifyState h⟩)
      (fun h => ⟨fun g => g.setStorage h, TransactionState.parent_setStorage h⟩) h
    exact ⟨r.1 valid.1, r.2.trans valid.2⟩
  call valid hprep hrun := by
    -- The first frame only records reads.
    have kfirst := framePrepare_rel
      (R := fun a b => (RetiredInvariant address a → RetiredInvariant address b) ∧
        b.parent = a.parent)
      (fun _ => ⟨fun g => g, rfl⟩)
      (fun hab hbc => ⟨fun g => hbc.1 (hab.1 g), hbc.2.trans hab.2⟩)
      (fun _ _ => ⟨fun g => g.of_readsMore (.recordAccountRead _ _), rfl⟩) hprep
    obtain ⟨g, hp, -⟩ := (kfirst.1 valid.1).processMessage hfork apart hrun
    exact ⟨g, hp.trans (kfirst.2.trans valid.2)⟩
  writePending _ _ _ _ valid :=
    ⟨valid.1.writePendingCode, (TransactionState.writePendingCode_fields fork _).1.trans valid.2⟩
  restore vrun vpoint _ :=
    ⟨vpoint.1.restoreTxState (vrun.2.trans vpoint.2.symm) vrun.1.fresh, vrun.2⟩

/-- From Hegotá, a frame transaction keeps the invariant.

Its frames mark for deletion only accounts that it created, and it did not create the account.
-/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.processFrameTransaction
    (hfork : .hegota ≤ fork) (apart : IndicatorsNotEmpty) {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees} {baseFee blobBaseFee : Nat}
    {state : TransactionState}    {precompiles : Address → Option Address} {out : FrameTxOutput}
    (h : Transactions.processFrameTransaction fork blockEnv validation env fees baseFee
      blobBaseFee state precompiles = .ok out)
    (good : RetiredInvariant address state) : RetiredInvariant address out.state := by
  have hl : Fork.london ≤ fork := Nat.le_trans (by decide) hfork
  have hd : Fork.dencun ≤ fork := Nat.le_trans (by decide) hfork
  unfold Transactions.processFrameTransaction at h
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  have grun := (frameSteps_retiredInvariant (address := address) hl apart state.parent).runFrames
    _ _ _ run hrun (FrameSteps.loopHas_start ⟨good, rfl⟩)
  -- The frames mark only accounts that the transaction created, which the account is not.
  have created := (markSteps_created hd).runFrames hd _ _ _ run hrun
    (loopMarks_start (fun _ h => nomatch h))
  have unmarked : address ∉ run.journal.marked := fun mem => grun.1.fresh (created address mem)
  split at h
  · -- The payer gets the rest of the escrow, then the coinbase gets the tip.
    obtain ⟨paid, hpaid, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, htipped, h⟩ := bind_ok_iff.mp h
    obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
    cases h
    have gtipped := (grun.1.createEther (mapError_ok_iff.mp hpaid)).createEther
      (mapError_ok_iff.mp htipped)
    -- Then the marked accounts are deleted, which leaves the account.
    have hdel := mapError_ok_iff.mp hdeleted
    have same := sameOutside_deleteMarkedAccounts hdel address (by simpa using unmarked)
    have hfields := parent_createdAccounts_deleteMarkedAccounts hdel
    have hpend : deleted.pendingCode = tipped.pendingCode :=
      deleteMarkedAccounts_rel (R := fun a b => b.pendingCode = a.pendingCode) (fun _ => rfl)
        (fun hab hbc => hbc.trans hab)
        (fun _ _ _ h => (TransactionState.pendingCode_modifyState h).trans rfl)
        (fun _ _ _ _ => rfl) hdel
    exact gtipped.of_same (by simp only [TransactionState.getAccount, same.1])
      (getCode_deleteMarkedAccounts hdel) (by rw [hpend]) hfields.2
  · cases h

end EthLib.Execution.Transactions
