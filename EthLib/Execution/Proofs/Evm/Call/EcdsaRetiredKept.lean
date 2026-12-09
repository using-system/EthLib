module

public import EthLib.Execution.Proofs.Evm.Call.CodeRules
public import EthLib.Execution.Proofs.Evm.Call.EcdsaRetired
public import EthLib.Execution.Proofs.Evm.Call.Parent
public import EthLib.Execution.Proofs.Evm.Instructions.SetSelfDelegate
public import EthLib.Execution.Proofs.State.CodeAvailability

/-!
# Proofs: every message keeps an account without ECDSA authority

An account whose code is neither empty nor an indicator of EIP-7702 has no ECDSA authority.

From London, every call and every creation keeps such a code at such an account.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork Hash32 U256)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State (Account EMPTY_ACCOUNT EMPTY_CODE_HASH StateError TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The invariant of a run -/

/-- What a run keeps for an account without ECDSA authority at `address`.

Its codes have their hashes, and the account keeps its authority lost. -/
structure RetiredInvariant (address : Address) (state : TransactionState) : Prop where
  /-- Each code that the state returns has the hash under which the state returns it. -/
  codes : ∀ codeHash code, state.getCode codeHash = .ok code → keccak256 code = codeHash
  /-- The account has no ECDSA authority. -/
  retired : EcdsaRetired state address
  /-- A pending code hash of the account names a code that leaves it without ECDSA authority. -/
  pending : ∀ codeHash, state.pendingCode[address]? = some codeHash →
    ∃ code, state.getCode codeHash = .ok code ∧ code.size ≠ 0 ∧ isValidDelegation code = false
  /-- The transaction did not create the account. -/
  fresh : address ∉ state.createdAccounts

variable {address : Address}

/-- A code under a hash other than the hash of the empty code is not empty. -/
theorem size_ne_zero_of_keccak256_ne {code : ByteArray} {codeHash : Hash32}
    (hk : keccak256 code = codeHash) (hne : codeHash ≠ EMPTY_CODE_HASH) : code.size ≠ 0 := by
  intro hz
  apply hne
  rw [← hk, ByteArray.size_eq_zero_iff.mp hz]
  rfl

/-- A code that does not start with 0xef is no indicator of EIP-7702. -/
theorem isValidDelegation_eq_false_of_getElem? {code : ByteArray} (hef : code[0]? ≠ some 0xef) :
    isValidDelegation code = false := by
  cases hv : isValidDelegation code
  · rfl
  · exact absurd (getElem?_zero_of_isValidDelegation hv) hef

namespace RetiredInvariant

/-- A state with the same codes keeps the invariant.

It must keep the code hash and the pending code hash of the account.

It must not count the account as created either. -/
theorem of_same {tx tx' : TransactionState} (good : RetiredInvariant address tx)
    (hacc : (tx'.getAccount address).codeHash = (tx.getAccount address).codeHash)
    (hcode : ∀ codeHash, tx'.getCode codeHash = tx.getCode codeHash)
    (hpend : tx'.pendingCode[address]? = tx.pendingCode[address]?)
    (hcreated : tx'.createdAccounts = tx.createdAccounts) : RetiredInvariant address tx' := by
  obtain ⟨codes, ⟨code, hc, hr⟩, pending, fresh⟩ := good
  refine ⟨fun h c hc' => codes h c (by rw [← hcode]; exact hc'), ⟨code, ?_, hr⟩,
    fun h hp => ?_, by rw [hcreated]; exact fresh⟩
  · rw [hacc, hcode]
    exact hc
  · obtain ⟨c, hc', hr'⟩ := pending h (by rw [← hpend]; exact hp)
    exact ⟨c, by rw [hcode]; exact hc', hr'⟩

/-- A state that only adds reads keeps the invariant. -/
theorem of_readsMore {tx tx' : TransactionState} (h : tx.ReadsMore tx')
    (good : RetiredInvariant address tx) : RetiredInvariant address tx' := by
  have e := h.rest
  refine good.of_same ?_ ?_ ?_ ?_
  · rw [e]
    rfl
  · intro codeHash
    rw [e]
    rfl
  · rw [e]
    rfl
  · rw [e]
    rfl

/-- A change of one account that keeps its code hash keeps the invariant.

It deletes an account only when it leaves it empty, and the account at `address` is not empty. -/
theorem modifyState {tx tx' : TransactionState} {other : Address}
    {f : Account → Except StateError Account}
    (hf : ∀ account account', f account = .ok account' → account'.codeHash = account.codeHash)
    (h : tx.modifyState fork other f = .ok tx') (good : RetiredInvariant address tx) :
    RetiredInvariant address tx' := by
  obtain ⟨account, hacc, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  refine good.of_same ?_ (fun _ => by rw [TransactionState.getCode_modifyState h])
    (by rw [TransactionState.pendingCode_modifyState h])
    (TransactionState.createdAccounts_modifyState h)
  by_cases ho : address = other
  · subst ho
    rw [hself, hf _ _ hacc]
  · rw [hother address ho]

/-- A move of ether keeps the invariant. -/
theorem moveEther {tx tx' : TransactionState} {sender recipient : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') (good : RetiredInvariant address tx) :
    RetiredInvariant address tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (good.modifyState (fun _ _ hd => by rw [Account.debit_frame hd]) h1).modifyState
    (fun _ _ hc => by rw [Account.credit_frame hc]) h2

/-- New ether keeps the invariant. -/
theorem createEther {tx tx' : TransactionState} {other : Address} {amount : U256}
    (h : tx.createEther fork other amount = .ok tx') (good : RetiredInvariant address tx) :
    RetiredInvariant address tx' :=
  good.modifyState (fun _ _ hc => by rw [Account.credit_frame hc]) h

/-- A new balance keeps the invariant. -/
theorem setAccountBalance {tx tx' : TransactionState} {other : Address} {amount : U256}
    (h : tx.setAccountBalance fork other amount = .ok tx') (good : RetiredInvariant address tx) :
    RetiredInvariant address tx' :=
  good.modifyState (fun _ _ hc => by cases hc; rfl) h

/-- A rise of a nonce keeps the invariant. -/
theorem incrementNonce {tx tx' : TransactionState} {other : Address}
    (h : tx.incrementNonce fork other = .ok tx') (good : RetiredInvariant address tx) :
    RetiredInvariant address tx' :=
  good.modifyState (fun _ _ hc => by cases hc; rfl) h

/-- A write of storage keeps the invariant. -/
theorem setStorage {tx tx' : TransactionState} {other : Address} {key : Bytes32} {value : U256}
    (h : tx.setStorage other key value = .ok tx') (good : RetiredInvariant address tx) :
    RetiredInvariant address tx' := by
  have hfields : tx'.pendingCode = tx.pendingCode ∧ tx'.createdAccounts = tx.createdAccounts := by
    unfold TransactionState.setStorage at h
    split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl⟩
  exact good.of_same (by simp only [TransactionState.getAccount,
      TransactionState.getAccountOptional_setStorage h])
    (TransactionState.getCode_setStorage h) (by rw [hfields.1]) hfields.2

/-- The deletion of another account keeps the invariant. -/
theorem destroyAccount {tx : TransactionState} {other : Address} (hne : other ≠ address)
    (good : RetiredInvariant address tx) : RetiredInvariant address (tx.destroyAccount other) :=
  good.of_same (by simp only [TransactionState.getAccount, TransactionState.destroyAccount,
      TransactionState.getAccountOptional_setAccount_of_ne _ _ (Ne.symm hne),
      TransactionState.getAccountOptional_destroyStorage])
    (fun _ => rfl) rfl rfl

/-- A rollback to a snapshot of the same block keeps the invariant of the snapshot.

The rollback keeps the created accounts of the state it leaves, which must not hold the account.
-/
theorem restoreTxState {tx snapshot : TransactionState} (hparent : tx.parent = snapshot.parent)
    (good : RetiredInvariant address snapshot) (fresh : address ∉ tx.createdAccounts) :
    RetiredInvariant address (tx.restoreTxState snapshot) := by
  obtain ⟨codes, retired, pending, -⟩ := good
  have g : RetiredInvariant address { snapshot with createdAccounts := tx.createdAccounts } :=
    ⟨codes, retired, pending, fresh⟩
  exact g.of_same (by simp only [TransactionState.getAccount,
      TransactionState.getAccountOptional_restoreTxState hparent]; rfl)
    (fun h => (TransactionState.getCode_restoreTxState hparent h).trans rfl) rfl rfl

/-- A store of a code keeps the invariant.

The code must be no indicator of EIP-7702, or have another hash than each code the account reads.
-/
theorem storeCode {tx : TransactionState} {code : ByteArray}
    (hcode : isValidDelegation code = false ∨ (keccak256 code ≠ (tx.getAccount address).codeHash ∧
      ∀ codeHash, tx.pendingCode[address]? = some codeHash → keccak256 code ≠ codeHash))
    (good : RetiredInvariant address tx) : RetiredInvariant address (tx.storeCode code) := by
  obtain ⟨codes, ⟨old, hold, hreg⟩, pending, fresh⟩ := good
  have hfields : (tx.storeCode code).accountWrites = tx.accountWrites ∧
      (tx.storeCode code).parent = tx.parent ∧ (tx.storeCode code).pendingCode = tx.pendingCode ∧
      (tx.storeCode code).createdAccounts = tx.createdAccounts := by
    dsimp only [TransactionState.storeCode]
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hacc : (tx.storeCode code).getAccount address = tx.getAccount address := by
    simp only [TransactionState.getAccount, TransactionState.getAccountOptional, hfields.1,
      hfields.2.1]
  -- Each read at a hash other than that of the code stays.
  --
  -- At the hash of the code, the state returns the code, unless it is the empty hash.
  have read : ∀ codeHash c, (tx.storeCode code).getCode codeHash = .ok c →
      tx.getCode codeHash = .ok c ∨ (c = code ∧ keccak256 code = codeHash) := by
    intro codeHash c hc
    by_cases hk : codeHash = keccak256 code
    · by_cases he : keccak256 code = EMPTY_CODE_HASH
      · left
        rw [hk, he] at hc ⊢
        simp only [TransactionState.getCode, ↓reduceIte] at hc ⊢
        exact hc
      · right
        rw [hk, TransactionState.getCode_storeCode_self tx he, Except.ok.injEq] at hc
        exact ⟨hc.symm, hk.symm⟩
    · left
      rw [← TransactionState.getCode_storeCode_of_ne tx hk]
      exact hc
  -- A hash that the account reads, with such a code, keeps such a code.
  have keep : ∀ codeHash c, tx.getCode codeHash = .ok c → c.size ≠ 0 ∧
      isValidDelegation c = false →
      (codeHash = (tx.getAccount address).codeHash ∨ tx.pendingCode[address]? = some codeHash) →
      ∃ c', (tx.storeCode code).getCode codeHash = .ok c' ∧ c'.size ≠ 0 ∧
        isValidDelegation c' = false := by
    intro codeHash c hc hr hread
    have hne' : codeHash ≠ EMPTY_CODE_HASH := by
      intro he
      rw [he] at hc
      simp only [TransactionState.getCode, ↓reduceIte, Except.ok.injEq] at hc
      subst hc
      exact hr.1 rfl
    by_cases hk : codeHash = keccak256 code
    · refine ⟨code, by rw [hk]; exact TransactionState.getCode_storeCode_self tx (hk ▸ hne'), ?_⟩
      rcases hcode with hv | ⟨h1, h2⟩
      · exact ⟨size_ne_zero_of_keccak256_ne hk.symm hne', hv⟩
      · rcases hread with hr' | hr'
        · exact absurd (hk.symm.trans hr') h1
        · exact absurd hk.symm (h2 _ hr')
    · exact ⟨c, by rw [TransactionState.getCode_storeCode_of_ne tx hk]; exact hc, hr⟩
  refine ⟨fun codeHash c hc => ?_, ?_, fun codeHash hp => ?_, by rw [hfields.2.2.2]; exact fresh⟩
  · rcases read codeHash c hc with hc' | ⟨rfl, hk⟩
    · exact codes _ _ hc'
    · exact hk
  · show ∃ c, (tx.storeCode code).getCode ((tx.storeCode code).getAccount address).codeHash =
      .ok c ∧ c.size ≠ 0 ∧ isValidDelegation c = false
    rw [hacc]
    exact keep _ old hold hreg (.inl rfl)
  · rw [hfields.2.2.1] at hp
    obtain ⟨c, hc, hr⟩ := pending codeHash hp
    exact keep _ c hc hr (.inr hp)

/-- New code at another address keeps the invariant.

The code must be no indicator of EIP-7702, or have another hash than each code the account reads.
-/
theorem setCode {tx tx' : TransactionState} {other : Address} {code : ByteArray}
    (h : tx.setCode fork other code = .ok tx') (hne : other ≠ address)
    (hcode : isValidDelegation code = false ∨ (keccak256 code ≠ (tx.getAccount address).codeHash ∧
      ∀ codeHash, tx.pendingCode[address]? = some codeHash → keccak256 code ≠ codeHash))
    (good : RetiredInvariant address tx) : RetiredInvariant address tx' := by
  unfold TransactionState.setCode at h
  have stored := good.storeCode hcode
  obtain ⟨account, -, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  exact stored.of_same (by rw [hother address (Ne.symm hne)])
    (fun _ => by rw [TransactionState.getCode_modifyState h])
    (by rw [TransactionState.pendingCode_modifyState h])
    (TransactionState.createdAccounts_modifyState h)

/-- An adoption of code keeps every code. -/
private theorem getCode_adoptCode (tx : TransactionState) (other : Address) (codeHash : Hash32) :
    (tx.adoptCode other codeHash).getCode = tx.getCode := by
  obtain ⟨hp, -, hc, -⟩ := TransactionState.adoptCode_fields tx other codeHash
  funext h
  unfold TransactionState.getCode
  rw [hp, hc]

/-- An adoption at the account of a hash with such a code keeps it without ECDSA authority. -/
private theorem ecdsaRetired_adoptCode {tx : TransactionState} {other : Address}
    {codeHash : Hash32} (retired : EcdsaRetired tx address)
    (regular : other = address → ∃ code, tx.getCode codeHash = .ok code ∧ code.size ≠ 0 ∧
      isValidDelegation code = false) :
    EcdsaRetired (tx.adoptCode other codeHash) address := by
  by_cases heq : other = address
  · subst heq
    obtain ⟨code, hc, hr⟩ := regular rfl
    refine ⟨code, ?_, hr⟩
    -- The account exists, since its code hash is not the empty one.
    cases hacc : tx.getAccountOptional other with
    | none =>
      exfalso
      apply retired.codeHash_ne
      simp [TransactionState.getAccount, hacc, EMPTY_ACCOUNT]
    | some account =>
      rw [getCode_adoptCode]
      simp only [TransactionState.getAccount, TransactionState.getAccountOptional_adoptCode_self,
        hacc, Option.map_some, Option.getD_some]
      exact hc
  · obtain ⟨code, hc, hr⟩ := retired
    refine ⟨code, ?_, hr⟩
    rw [getCode_adoptCode]
    simp only [TransactionState.getAccount,
      TransactionState.getAccountOptional_adoptCode_of_ne tx codeHash (Ne.symm heq)]
    exact hc

/-- The write of the pending code hashes keeps the invariant. -/
theorem writePendingCode {tx : TransactionState} (good : RetiredInvariant address tx) :
    RetiredInvariant address (tx.writePendingCode fork) := by
  obtain ⟨codes, retired, pending, fresh⟩ := good
  -- Through the writes, the codes and the created accounts stay.
  --
  -- The pending code hashes stay until the last step clears them.
  have := TransactionState.writePendingCode_induction
    (P := fun t => t.getCode = tx.getCode ∧ (t.pendingCode = tx.pendingCode ∨ t.pendingCode = ∅) ∧
      EcdsaRetired t address ∧ t.createdAccounts = tx.createdAccounts) fork (tx := tx)
    ⟨rfl, .inl rfl, retired, rfl⟩
    (fun t other codeHash hp ⟨hcode, hpend, hret, hcr⟩ => by
      refine ⟨by rw [getCode_adoptCode, hcode], ?_, ecdsaRetired_adoptCode hret fun heq => ?_, ?_⟩
      · rw [(TransactionState.adoptCode_fields t other codeHash).2.2.2.2.2.2.2.2]
        exact hpend
      · subst heq
        obtain ⟨code, hc, hr⟩ := pending codeHash hp
        exact ⟨code, by rw [hcode]; exact hc, hr⟩
      · rw [(TransactionState.adoptCode_fields t other codeHash).2.2.2.1]
        exact hcr)
    (fun t ⟨hcode, _, hret, hcr⟩ => ⟨hcode, .inr rfl, hret, hcr⟩)
  obtain ⟨hcode, hpend, hret, hcr⟩ := this
  refine ⟨fun h c hc => codes h c (by rw [← hcode]; exact hc), hret, fun h hp => ?_,
    by rw [hcr]; exact fresh⟩
  rcases hpend with hpend | hpend
  · rw [hpend] at hp
    obtain ⟨c, hc, hr⟩ := pending h hp
    exact ⟨c, by rw [hcode]; exact hc, hr⟩
  · rw [hpend] at hp
    simp at hp

/-- The preparation of a creation at another address keeps the invariant. -/
theorem prepareCreation {tx tx' : TransactionState} {target : Address}
    (h : Evm.prepareCreation fork tx target = .ok tx') (hne : target ≠ address)
    (good : RetiredInvariant address tx) : RetiredInvariant address tx' := by
  have wipe : RetiredInvariant address ((tx.destroyStorage target).markAccountCreated target) := by
    obtain ⟨codes, retired, pending, fresh⟩ := good
    have g : RetiredInvariant address
        { tx with createdAccounts := tx.createdAccounts.insert target } :=
      ⟨codes, retired, pending, fun hmem => fresh (by
        rcases Std.ExtTreeSet.mem_insert.mp hmem with he | he
        · exact absurd (by simpa using he) hne
        · exact he)⟩
    exact g.of_same rfl (fun _ => rfl) rfl rfl
  unfold Evm.prepareCreation at h
  split at h
  · exact wipe.incrementNonce (Base.mapError_ok_iff.mp h)
  · cases h
    exact wipe

/-- A successful move of the balance of a destroyed account keeps the invariant. -/
theorem selfdestructTransfer {tx tx' : TransactionState} {originator beneficiary : Address}
    (h : Evm.selfdestructTransfer fork tx originator beneficiary = .ok tx')
    (good : RetiredInvariant address tx) : RetiredInvariant address tx' := by
  unfold Evm.selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · exact (good.moveEther h1).setAccountBalance h
    · cases h
      exact good.moveEther h1
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    exact (good.createEther h1).setAccountBalance h

/-- The record of a pending code hash keeps the invariant.

At the account, the hash must name a code that leaves the account without ECDSA authority. -/
theorem setPendingCode {tx : TransactionState} {other : Address} {codeHash : Hash32}
    (good : RetiredInvariant address tx)
    (regular : other = address → ∃ code, tx.getCode codeHash = .ok code ∧ code.size ≠ 0 ∧
      isValidDelegation code = false) :
    RetiredInvariant address (tx.setPendingCode other codeHash) := by
  obtain ⟨codes, retired, pending, fresh⟩ := good
  refine ⟨codes, retired, fun h hp => ?_, fresh⟩
  by_cases heq : other = address
  · subst heq
    simp only [TransactionState.setPendingCode, Std.ExtTreeMap.getElem?_insert_self,
      Option.some.injEq] at hp
    subst hp
    exact regular rfl
  · simp only [TransactionState.setPendingCode, Std.ExtTreeMap.getElem?_insert] at hp
    rw [ite_eq_right_of_eq_false _ _ (by simpa using heq)] at hp
    exact pending h hp

/-- The record of an indicator of EIP-7851 keeps the invariant.

That indicator is neither empty nor an indicator of EIP-7702.

No indicator of EIP-7851 may have the hash of the empty code. -/
theorem selfDelegateState (apart : Transactions.IndicatorsNotEmpty) {tx : TransactionState}
    (authority delegate : Address) (good : RetiredInvariant address tx) :
    RetiredInvariant address (Evm.selfDelegateState tx authority delegate) := by
  have hd := isEcdsaDisabledDelegation_ecdsaDisabledIndicator delegate
  have hv := isValidDelegation_eq_false_of_isEcdsaDisabledDelegation hd
  have stored := good.storeCode (.inl hv)
  refine stored.setPendingCode fun _ => ⟨ecdsaDisabledIndicator delegate,
    TransactionState.getCode_storeCode_self tx (apart delegate), ?_, hv⟩
  rw [size_of_isEcdsaDisabledDelegation hd]
  decide

end RetiredInvariant

/-! ## Every step and every message -/

/-- Each write of a step keeps the invariant, in every frame, at every account.

SETSELFDELEGATE records an indicator of EIP-7851, which leaves an account without ECDSA authority.

No indicator of EIP-7851 may have the hash of the empty code. -/
theorem stepRules_retiredInvariant (apart : Transactions.IndicatorsNotEmpty) :
    StepRules fork (fun a b : Evm fork Meter =>
      RetiredInvariant address a.state → RetiredInvariant address b.state) where
  trans hab hbc g := hbc (hab g)
  static h g := g.of_readsMore h.tracker
  sstore _ _ _ _ h _ g := g.setStorage h
  tstore _ _ _ _ g := g.of_same rfl (fun _ => rfl) rfl rfl
  log _ hs _ _ _ g := hs ▸ g
  selfdestruct _ _ h g := by
    obtain ⟨-, st, hst, rfl⟩ := finishSelfdestruct_eq_ok h
    exact g.selfdestructTransfer hst
  incrementNonce _ _ _ h g := g.incrementNonce h
  selfDelegate _ evm delegate _ _ _ g := g.selfDelegateState apart _ delegate
  incorporate h g := by
    rw [state_incorporateChild]
    exact h g

/-- A frame keeps the invariant, its block and its message, when it starts from the invariant. -/
abbrev RetiredFrame (address : Address) (a b : Evm fork Meter) : Prop :=
  RetiredInvariant address a.state →
    RetiredInvariant address b.state ∧ b.state.parent = a.state.parent ∧ b.message = a.message

/-- A call keeps the invariant and the block, and ends with its message, from the invariant. -/
abbrev RetiredCall (address : Address) (message : Message fork) (state : TransactionState)
    (_ : Substate) (_ : Meter) (ended : Evm fork Meter) : Prop :=
  RetiredInvariant address state →
    RetiredInvariant address ended.state ∧ ended.state.parent = state.parent ∧
      ended.message = message

/-- A creation at another address keeps the invariant and the block, from the invariant. -/
abbrev RetiredCreate (address : Address) (message : Message fork) (state : TransactionState)
    (_ : Substate) (_ : Meter) (ended : Evm fork Meter) : Prop :=
  message.currentTarget ≠ address → RetiredInvariant address state →
    RetiredInvariant address ended.state ∧ ended.state.parent = state.parent

/-- Each step from a frame with the invariant keeps it, with the block and the message.

A creation that the step sends goes to an address where a contract may be deployed.

An account without ECDSA authority is no such address, so the creation goes elsewhere. -/
theorem retiredFrame_step (apart : Transactions.IndicatorsNotEmpty) {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : step fork evm = .ok result) :
    StepResult.Keeps (RetiredFrame address) (ChildRelByKind (RetiredCall address)
      (RetiredCreate address)) evm result := by
  have r := ((stepRules_retiredInvariant (address := address) apart).and stepRules_parent).and
    stepRules_messageCode |>.step_of_approve (fun _ ha =>
      ⟨⟨fun g => rel_approveStep
          (P := fun a b => RetiredInvariant address a → RetiredInvariant address b)
          (fun _ g => g) (fun hab hbc g => hbc (hab g)) (fun h g => g.incrementNonce h)
          (fun h g => g.setAccountBalance h) (fun h g => g.setStorage h) ha g,
        parent_approveStep ha⟩, (approveStep_eq_ok ha).2.1, (approveStep_eq_ok ha).2.2.1⟩) h
  cases result with
  | next after => exact fun g => ⟨r.1.1 g, r.1.2, r.2.1⟩
  | child caller message resume =>
    refine ⟨fun g => ⟨r.1.1.1 g, r.1.1.2, r.1.2.1⟩, fun child after hres hc g => ?_⟩
    have same := sameContext_of_step_eq_child h hres
    have gcaller : RetiredInvariant address caller.state := r.1.1.1 g
    have hs : after.state = child.state := same.state.trans (state_incorporateChild caller child)
    have hm : after.message = caller.message :=
      same.message.trans (message_incorporateChild caller child)
    have kept : RetiredInvariant address child.state ∧
        child.state.parent = caller.state.parent := by
      cases htarget : message.target with
      | some _ =>
        unfold ChildRelByKind at hc
        rw [htarget] at hc
        have hc' : ChildRel (RetiredCall address) caller message child := hc
        obtain ⟨gc, hp, -⟩ := hc' gcaller
        exact ⟨gc, hp⟩
      | none =>
        unfold ChildRelByKind at hc
        rw [htarget] at hc
        have hc' : ChildRel (RetiredCreate address) caller message child := hc
        refine hc' (fun hat => ?_) gcaller
        -- The creation goes to an address where a contract may be deployed.
        have hd := step_eq_child_deployable h htarget
        rw [hat, g.retired.accountDeployable] at hd
        cases hd
    refine ⟨hs ▸ kept.1, ?_, hm.trans r.1.2.1⟩
    rw [hs, kept.2, r.1.1.2]

/-- The state that a message enters keeps the invariant. -/
theorem RetiredInvariant.entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate)
    (good : RetiredInvariant address state) : RetiredInvariant address entry := by
  -- Before Paris, a touch gives an account only to an address with none.
  have start : RetiredInvariant address (startState fork message state) := by
    unfold startState
    split
    · refine good.of_same ?_ (TransactionState.getCode_touchAccount state _) ?_ ?_
      · by_cases hw : address = message.currentTarget
        · rw [hw, TransactionState.getAccount_touchAccount_self]
        · rw [TransactionState.getAccount_touchAccount hw]
      · unfold TransactionState.touchAccount
        split <;> rfl
      · unfold TransactionState.touchAccount
        split <;> rfl
    · exact good
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact start.moveEther moved

/-- A call keeps the invariant after its rollback, with its block and its message.

Its frame must keep them from the state that the call enters. -/
theorem retiredCall_rollbackOnError {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter}
    (hentry : Entered fork message state substate entry entrySubstate)
    (hrun : RetiredInvariant address (startFrame message entry entrySubstate meter).state →
      RetiredFrame address (startFrame message entry entrySubstate meter) ended) :
    RetiredCall address message state substate meter (rollbackOnError state ended) := by
  intro good
  have gentry : RetiredInvariant address entry := good.entered hentry
  obtain ⟨gended, hpar, hmsg⟩ := hrun gentry gentry
  have hpar' : ended.state.parent = state.parent := hpar.trans (parent_entered hentry)
  refine ⟨?_, (parent_rollbackOnError state ended).trans hpar',
    (message_rollbackOnError state ended).trans hmsg⟩
  unfold rollbackOnError
  split
  · exact good.restoreTxState hpar' gended.fresh
  · exact gended

/-- From London, a creation at another address keeps the invariant after its deposit.

A deposited code does not start with 0xef, by EIP-3541, so it is no indicator of EIP-7702. -/
theorem retiredCreate_depositCode (hfork : .london ≤ fork) {message : Message fork}
    {state prepared : TransactionState} {substate : Substate} {meter : Meter}
    {evm after : Evm fork Meter}
    (hp : prepareCreation fork state message.currentTarget = .ok prepared)
    (hm : RetiredCall address message prepared substate meter evm)
    (hd : depositCode fork state evm = .ok after) :
    RetiredCreate address message state substate meter after := by
  intro hne good
  obtain ⟨gevm, hpar, hmsg⟩ := hm (good.prepareCreation hp hne)
  have hpar' : evm.state.parent = state.parent := hpar.trans (parent_prepareCreation hp)
  refine ⟨?_, (parent_depositCode hd).trans hpar'⟩
  rcases depositCode_cases_rules hd with hs | hs | ⟨rules, hs⟩
  · rw [hs]
    exact good.restoreTxState hpar' gevm.fresh
  · rw [hs]
    exact gevm
  · rw [hmsg] at hs
    exact gevm.setCode hs hne (.inl (isValidDelegation_eq_false_of_getElem? (rules.2 hfork)))

variable [LawfulGasMeter Meter]

/-- From London, every call and every creation at another address keeps the invariant.

That holds whether or not the message ends with an error.

The proof is by strong induction on the gas of the message, for calls and creations together. -/
theorem processMessage_retiredInvariant_induction (hfork : .london ≤ fork)
    (apart : Transactions.IndicatorsNotEmpty) (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        RetiredCall address message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        RetiredCreate address message state substate meter ended.val) :=
  processMessage_rel_byKind (fork := fork) (Meter := Meter)
    (R := RetiredFrame address) (Inv := fun evm => RetiredInvariant address evm.state)
    (Mcall := RetiredCall address) (Mcreate := RetiredCreate address)
    (fun _ g => ⟨g, rfl, rfl⟩)
    (fun hab hbc g => by
      obtain ⟨gb, pb, mb⟩ := hab g
      obtain ⟨gc, pc, mc⟩ := hbc gb
      exact ⟨gc, pc.trans pb, mc.trans mb⟩)
    (fun ha r => (r ha).1)
    (fun evm error _ g => ⟨g.of_readsMore (staticStep_exceptionalHalt evm error).tracker, rfl, rfl⟩)
    (fun _ h => retiredFrame_step apart h)
    (fun _ _ g => ⟨g, rfl, rfl⟩)
    (fun h _ g => ⟨g.of_readsMore (staticStep_runPrecompile h).tracker,
      (staticStep_runPrecompile h).parent, (staticStep_runPrecompile h).message⟩)
    (fun hentry hrun => retiredCall_rollbackOnError hentry hrun)
    (fun hp hm hd => retiredCreate_depositCode hfork hp hm hd)
    n

/-- From London, a call keeps the invariant and the block, and ends with its own message.

That holds whether or not the call ends with an error. -/
theorem RetiredInvariant.processMessage (hfork : .london ≤ fork)
    (apart : Transactions.IndicatorsNotEmpty) {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : Evm.processMessage fork message state substate meter held = .ok ended)
    (good : RetiredInvariant address state) :
    RetiredInvariant address ended.val.state ∧ ended.val.state.parent = state.parent ∧
      ended.val.message = message :=
  (processMessage_retiredInvariant_induction hfork apart message.gas).1 message state substate
    meter held rfl ended h good

/-- From London, a creation at another address keeps the invariant and the block.

That holds whether or not the creation ends with an error. -/
theorem RetiredInvariant.processCreateMessage (hfork : .london ≤ fork)
    (apart : Transactions.IndicatorsNotEmpty) {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : Evm.processCreateMessage fork message state substate meter held = .ok ended)
    (hne : message.currentTarget ≠ address) (good : RetiredInvariant address state) :
    RetiredInvariant address ended.val.state ∧ ended.val.state.parent = state.parent :=
  (processMessage_retiredInvariant_induction hfork apart message.gas).2 message state substate
    meter held rfl ended h hne good

end EthLib.Execution.Evm
