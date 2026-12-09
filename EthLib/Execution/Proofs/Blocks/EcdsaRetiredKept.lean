module

public import EthLib.Execution.Proofs.Blocks.BodyFollow
public import EthLib.Execution.Proofs.Blocks.Reaches
public import EthLib.Execution.Proofs.Transactions.EcdsaRetiredKept

/-!
# Proofs: an account without ECDSA authority keeps it lost in every state that a chain reaches

From Hegotá, every block that passes its transition keeps such a code at such an account.

So every chain of such blocks keeps the account without ECDSA authority.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

variable {fork : Fork} {address : Address}

/-! ## The steps of a block outside its messages -/

/-- A fresh state of a block keeps the invariant for an account without ECDSA authority.

Its codes must have their hashes. -/
theorem retiredInvariant_ofBlock {block : BlockState}
    (codes : ∀ codeHash code, (TransactionState.ofBlock block).getCode codeHash = .ok code →
      Cryptography.Hash.Keccak.keccak256 code = codeHash)
    (retired : EcdsaRetired (.ofBlock block) address) :
    RetiredInvariant address (.ofBlock block) :=
  ⟨codes, retired, fun _ hp => by simp [TransactionState.ofBlock] at hp,
    by simp [TransactionState.ofBlock]⟩

/-- A state that joins its block keeps the invariant on the block. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.incorporate {tx : TransactionState}
    (good : RetiredInvariant address tx) :
    RetiredInvariant address (.ofBlock tx.incorporateTxIntoBlock.parent) := by
  have hacc : (TransactionState.ofBlock tx.incorporateTxIntoBlock.parent).getAccount address =
      tx.getAccount address := by
    simp only [TransactionState.getAccount]
    exact congrArg (fun o => Option.getD o EMPTY_ACCOUNT)
      (TransactionState.getAccountOptional_incorporateTxIntoBlock tx address)
  have hcode : ∀ codeHash,
      (TransactionState.ofBlock tx.incorporateTxIntoBlock.parent).getCode codeHash =
        tx.getCode codeHash := TransactionState.getCode_incorporateTxIntoBlock tx
  obtain ⟨codes, ⟨code, hc, hr⟩, -, -⟩ := good
  refine retiredInvariant_ofBlock (fun hh c hc' => codes hh c (by rw [← hcode]; exact hc'))
    ⟨code, ?_, hr⟩
  rw [hacc, hcode]
  exact hc

/-- A state that joins a body keeps the invariant on the body. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.join {body body' : BodyState}
    {tx : TransactionState}
    (good : RetiredInvariant address tx) (hj : body.join tx = .ok body') :
    RetiredInvariant address (.ofBlock body'.block) := by
  unfold BodyState.join at hj
  obtain ⟨builder, -, hj⟩ := bind_ok_iff.mp hj
  cases hj
  exact good.incorporate

/-- A body that a state joins has the block of that state. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.ofBlock_join {body body' : BodyState}
    {tx : TransactionState}
    (good : RetiredInvariant address (.ofBlock tx.incorporateTxIntoBlock.parent))
    (hj : body.join tx = .ok body') : RetiredInvariant address (.ofBlock body'.block) := by
  unfold BodyState.join at hj
  obtain ⟨builder, -, hj⟩ := bind_ok_iff.mp hj
  cases hj
  exact good

/-- A step on a block, run as a transaction of its own, keeps the invariant. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.onBlock {block block' : BlockState}
    {step : TransactionState → Except StateError TransactionState}
    (keeps : ∀ tx tx', step tx = .ok tx' → RetiredInvariant address tx →
      RetiredInvariant address tx')
    (h : onBlock block step = .ok block') (good : RetiredInvariant address (.ofBlock block)) :
    RetiredInvariant address (.ofBlock block') := by
  obtain ⟨tx, htx, rfl⟩ := onBlock_eq_ok h
  exact (keeps _ _ htx good).incorporate

/-- New ether at each of a list of addresses keeps the invariant. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.foldlM_createEther {β : Type}
    (f : β → Address) (g : β → U256)
    {l : List β} {tx tx' : TransactionState}
    (h : l.foldlM (fun tx b => tx.createEther fork (f b) (g b)) tx = .ok tx')
    (good : RetiredInvariant address tx) : RetiredInvariant address tx' :=
  foldlM_ok_rel (fun a b => RetiredInvariant address a → RetiredInvariant address b)
    (fun _ g => g) (fun hab hbc g => hbc (hab g)) (fun _ _ _ hc g => g.createEther hc) h good

/-- From Hegotá, a system call keeps the invariant. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.systemCall (hfork : .hegota ≤ fork)
    (apart : IndicatorsNotEmpty) {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (h : Blocks.systemCall env block target data = .ok out)
    (good : RetiredInvariant address (.ofBlock block)) : RetiredInvariant address out.state := by
  have hl : Fork.london ≤ fork := Nat.le_trans (by decide) hfork
  -- A system call starts from the block, with no pending code hash.
  have hpend : (TransactionState.ofBlock block).pendingCode[address]? = none := by
    simp [TransactionState.ofBlock]
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact good.processMessageCall hl apart hcall nofun hpend
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact good.processMessageCall hl apart hcall nofun hpend

/-! ## A block -/

/-- From Hegotá, the body of a block keeps the invariant.

No indicator of EIP-7702 that a transaction lists may collide with a code it finds. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.applyBody (hfork : .hegota ≤ fork)
    (indicators : IndicatorsNotEmpty)
    {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
    {start : BlockState} {output : BlockOutput fork}
    (h : Blocks.applyBody config env block start = .ok output)
    (apart : TransactionsMeet env block start
      fun before tx => IndicatorsApart tx.authorizations (.ofBlock before))
    (good : RetiredInvariant address (.ofBlock start)) :
    RetiredInvariant address (.ofBlock output.block) := by
  have hParis : Fork.paris ≤ fork := Nat.le_trans (by decide) hfork
  let P : BlockState → Prop := fun b => RetiredInvariant address (.ofBlock b)
  obtain ⟨state, body, txs, withdrawn, requested, hState, hBody, hTxs, hW, hNotW, hRequests,
    hRewards, -⟩ := applyBody_eq_ok h
  rw [daoTransfer_of_paris_le hParis] at hState
  cases hState
  obtain ⟨bumped, mid, hBump, hFirst, hNoFirst, hSecond, hNoSecond⟩ :=
    startSystemCalls_eq_ok hBody
  -- The system calls at the start.
  have h1 : P body.block := by
    -- The nonces of EIP-8253 keep every code hash.
    have hbumped : P bumped.block := by
      rcases bumpBody_eq_ok hBump with rfl | ⟨tx, htx, hJoin⟩
      · exact good
      · exact (bumpNonces_induction (P := RetiredInvariant address) good
          (fun _ _ _ hp hm => hp.modifyState (fun _ _ hf => by cases hf; rfl) hm) htx).join hJoin
    have hmid : P mid.block := by
      by_cases hDencun : .dencun ≤ fork
      · obtain ⟨out, hOut, hJoin⟩ := hFirst hDencun
        exact (hbumped.systemCall hfork indicators hOut).join hJoin
      · rw [hNoFirst hDencun]
        exact hbumped
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hSecond hPectra
      exact (hmid.systemCall hfork indicators hOut).join hJoin
    · rw [hNoSecond hPectra]
      exact hmid
  -- The transactions.
  have h2 : P txs.body.block := by
    rw [applyTransactions_unfold] at hTxs
    refine foldlM_ok_invariant_of_visits (fun before : BodyOutput fork => P before.body.block)
      (fun before item after visits hb hstep => ?_) h1 hTxs
    obtain ⟨tx, index⟩ := item
    rcases applyBodyTransaction_cases hstep with ⟨-, hstep⟩ | ⟨frame, rfl, -, hstep⟩
    · obtain ⟨included, out, -, hRun, -, -, hJoin⟩ := applyTransaction_eq_ok hstep
      exact (hb.processTransaction hfork indicators hRun
        (apart body hBody before (tx, index) visits)).ofBlock_join hJoin
    · -- A frame transaction runs from the state that its checks read.
      obtain ⟨included, out, hi, ho, hJoin, -⟩ := applyFrameTransaction_eq_ok hstep
      exact ((hb.of_readsMore (checkFrameInclusion_readsMore hi)).processFrameTransaction hfork
        indicators ho).join hJoin
  -- The withdrawals.
  have h3 : P withdrawn.block := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨tx, hTx, hJoin⟩ := hW hShapella
      exact (h2.foldlM_createEther _ _ hTx).join hJoin
    · rw [hNotW hShapella]
      exact h2
  -- The requests.
  have h4 : P requested.block := by
    obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok hRequests
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, read, -, hRead, hResult⟩ := hPectra hp
      obtain ⟨rfl, -⟩ := Prod.mk.inj hResult
      refine foldlM_ok_invariant (fun st : BodyState × List ByteArray => P st.1.block)
        (fun st contract st' hs hstep => ?_) h3 hRead
      obtain ⟨out, hOut, hJoin, -⟩ := readRequest_eq_ok hstep
      exact (hs.systemCall hfork indicators (checkedSystemCall_ok hOut).2.1).join hJoin
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (hNoPectra hp)
      exact h3
  -- From Paris, the rewards pay nothing.
  refine Evm.RetiredInvariant.onBlock (fun _ _ hp g => ?_) hRewards h4
  unfold payRewards at hp
  simp only [hParis, ↓reduceIte, Except.ok.injEq] at hp
  subst hp
  exact g

/-- The fresh state of a block with no writes returns the codes of its state. -/
private theorem getCode_ofBlock_state (S : State) (codeHash : Hash32) :
    (TransactionState.ofBlock ⟨S, ∅, ∅, ∅, ∅⟩).getCode codeHash = S.getCode codeHash := by
  simp only [TransactionState.getCode, TransactionState.ofBlock, Std.ExtTreeMap.getElem?_empty]
  split
  · rename_i empty
    rw [empty]
    unfold State.getCode
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rfl

/-- The state after a block keeps the invariant of its block state. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.applyChanges {block : BlockState}
    (good : RetiredInvariant address (.ofBlock block)) :
    RetiredInvariant address (.ofBlock ⟨block.applyChanges, ∅, ∅, ∅, ∅⟩) := by
  have hcode : ∀ codeHash, (TransactionState.ofBlock ⟨block.applyChanges, ∅, ∅, ∅, ∅⟩).getCode
      codeHash = (TransactionState.ofBlock block).getCode codeHash := fun codeHash =>
    (getCode_ofBlock_state _ codeHash).trans (BlockState.getCode_applyChanges block codeHash)
  obtain ⟨codes, ⟨code, hc, hr⟩, -, -⟩ := good
  refine retiredInvariant_ofBlock (fun hh c hc' => codes hh c (by rw [← hcode]; exact hc'))
    ⟨code, ?_, hr⟩
  rw [BlockState.getAccount_applyChanges, hcode]
  exact hc

/-- From Hegotá, a block that passes its transition keeps the invariant.

No indicator of EIP-7702 that a transaction lists may collide with a code that it finds. -/
theorem _root_.EthLib.Execution.Evm.RetiredInvariant.stateTransition (hfork : .hegota ≤ fork)
    (indicators : IndicatorsNotEmpty) {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State}
    (h : Blocks.stateTransition chain block checkSeal = .ok post)
    (apart : IndicatorsApartIn chain block)
    (good : RetiredInvariant address (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩)) :
    RetiredInvariant address (.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩) := by
  obtain ⟨-, -, hashes, output, _, hhashes, hbody, -, -, rfl⟩ := stateTransition_eq_ok h
  exact (good.applyBody hfork indicators hbody (apart hfork hashes hhashes)).applyChanges

/-! ## Every state that a chain reaches -/

/-- From Hegotá, an account without ECDSA authority stays so in every state that a chain reaches.

Each block runs at Hegotá or later.

No indicator of EIP-7702 that a block lists may collide with a code that it finds.

The codes of the state where the chain starts must have their hashes. -/
theorem BlockChain.Reaches.ecdsaRetired (indicators : IndicatorsNotEmpty)
    {allowed : BlockChain → (fork : Fork) → Block fork Transaction → Prop}
    (hforks : ∀ chain fork block, allowed chain fork block → .hegota ≤ fork)
    (apart : ∀ chain fork block, allowed chain fork block → IndicatorsApartIn chain block)
    {chain chain' : BlockChain} (reaches : chain.Reaches allowed chain')
    (codes : ∀ codeHash code,
      (TransactionState.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩).getCode codeHash = .ok code →
        Cryptography.Hash.Keccak.keccak256 code = codeHash)
    (retired : EcdsaRetired (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) address) :
    EcdsaRetired (.ofBlock ⟨chain'.state, ∅, ∅, ∅, ∅⟩) address :=
  (reaches.invariant
    (P := fun state => RetiredInvariant address (.ofBlock ⟨state, ∅, ∅, ∅, ∅⟩))
    (fun hallowed transition g => g.stateTransition (hforks _ _ _ hallowed) indicators transition
      (apart _ _ _ hallowed))
    (retiredInvariant_ofBlock codes retired)).retired

end EthLib.Execution.Blocks
