module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv

@[expose] public section

/-!
# Token matching `TokDebt` for `dobrevProtocolF`: definitions, initial configuration, deaths
(hub #3381 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*, TCS 472 (2013) 28–45: Alg. 4 l. 20 and R4 (p. 35), Alg. 5 l. 4 (p. 36), R1 (p. 32), Alg. 6–7 (p. 37).
Protocol `TokensProtocolFaithful.dobrevProtocolF` (accepted #3354). Contract approved by the
coordinator on #3381 (11 Dec 2026, notes 20247-20248).

In the world where Bh is the storeroom `nb h x` (`x ≤ 1`), with `P = nb h (1 - x)` the other
storeroom, `BadInv` says: no live agent knows `x` safe nor holds `grab2`, `grab3` or an R4 frame
(`flags`); centre tokens lie only at H and P (`centres`); empty-handed live agents whose token is
not on their cautious-step link are at most the centre tokens (`count`); claimers of the token at
P (Verify after its `vSr` put, or `grab1` on top) carry nothing (`hand`) and are at most the
tokens at P (`matchP`). `LedgerPreC`/`LedgerPresFC` are the frame contract with `AgOK` (inside
`execF`) in place of `AgOKB`; they imply the posted `LedgerPresF` (`ledgerPresF_of_C`).

| source | Lean name | status |
|---|---|---|
| definitions | `depFr`, `badFr`, `csTop`, `claimInd`, `FlagsBad`, `memOf`, `debtors`, `claimers`, `centreTokens`, `BadInv`, `TokDebt`, `LedgerRes`, `LedgerPre(C)`, `LedgerPresF(C)` | DEFINED |
| `LedgerPre → LedgerPreC` | `ledgerPreC_of_pre` | PROVED |
| `LedgerPresFC → LedgerPresF` | `ledgerPresF_of_C` | PROVED |
| primary storeroom index at most 1 | `primP_le` | PROVED |
| Alg. 1 (p. 32), initial configuration | `tokDebt_initial` (helpers `claimInd_mem0`, `memOf_initial`) | PROVED |
| deaths | `tokDebt_death` (helper `destroy_facts`) | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv


/-- Verify frames after the `vSr` put (Alg. 4 l. 11-27): the agent's token lies at its
primary storeroom. -/
def depFr : Fr → Bool
  | .vLoop | .vOther | .vH13 | .vFwd _ | .vBack _ => true
  | _ => false

/-- Frames that never occur on a live stack when Bh is a storeroom. -/
def badFr : Fr → Bool
  | .grab2 | .grab3 | .r4go _ | .r4take | .r4grab _ | .r4wake _ | .r4fin => true
  | _ => false

/-- The agent's token is out on a link of its cautious step (R1). -/
def csTop (m : Mem) : Bool :=
  match m.stk with
  | .cs1 _ _ :: _ | .cs2 _ _ :: _ => true
  | _ => false

/-- The agent claims the token at the primary storeroom: a Verify agent after its `vSr` put,
or a Grab-Token agent heading to (or standing at) the storeroom in `grab1`. -/
def claimInd (m : Mem) : ℕ :=
  if m.stk.any depFr = true ∨ m.stk.head? = some Fr.grab1 then 1 else 0

/-- Memory facts in the world where Bh is the storeroom `nb h x`. -/
def FlagsBad (x : ℕ) (m : Mem) : Prop :=
  (if x = 0 then m.sr1 else m.sr2) = false ∧ ∀ f ∈ m.stk, badFr f = false

variable {w : GraphInst} {k : ℕ}

/-- The memory of agent `i` at a step boundary, decoded from its protocol state (`none` when the
state does not decode to a `Mem`; `memOf_initial` shows it is `some mem0` initially). `debtors`
and `claimers` below read every live agent's memory through it, as do the step proofs of
`TokensFTokDebtStep`. -/
noncomputable def memOf (c : Configuration w k) (i : Fin k) : Option Mem :=
  Encodable.decode (α := Mem) (c.agents.state i)

/-- Live empty-handed agents whose token is not on a link of their own cautious step. -/
noncomputable def debtors (c : Configuration w k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => c.agents.status i ≠ .dead ∧ c.resources.carry i = 0 ∧
    ∀ m, memOf c i = some m → csTop m = false

/-- Live agents claiming the primary-storeroom token. -/
noncomputable def claimers (c : Configuration w k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => c.agents.status i ≠ .dead ∧
    ∃ m, memOf c i = some m ∧ claimInd m = 1

/-- Tokens at node centres. -/
noncomputable def centreTokens (c : Configuration w k) : ℕ :=
  ∑ z : Fin w.n, c.resources.places (z, none)

/-- **The ledger in the world `b = nb h x`** (`P = nb h (1 - x)` the other storeroom). -/
structure BadInv (w : GraphInst) (b : Fin w.n) (x : ℕ) (c : Configuration w k) : Prop where
  flags : ∀ i m, c.agents.status i ≠ .dead → memOf c i = some m → FlagsBad x m
  centres : ∀ z : Fin w.n, z ≠ w.h → z ≠ nb w w.h (1 - x) → c.resources.places (z, none) = 0
  count : (debtors c).card ≤ centreTokens c
  hand : ∀ i ∈ claimers c, c.resources.carry i = 0
  matchP : (claimers c).card ≤ c.resources.places (nb w w.h (1 - x), none)

/-- **TokDebt**: in every world where Bh is a storeroom, the ledger holds. -/
def TokDebt (w : GraphInst) (b : Fin w.n) (c : Configuration w k) : Prop :=
  ∀ x, x ≤ 1 → nb w w.h x = b → BadInv w b x c

/-- One frame (or `execF`) result against the start memory `m` of the step, at node `z` with
view `v`, in the world `x`. -/
def LedgerRes (w : GraphInst) (x : ℕ) (z : Fin w.n) (v : NView) (m : Mem) : Res → Prop
  | .ctl m' => FlagsBad x m' ∧ claimInd m' ≤ claimInd m ∧ csTop m' = false
  | .fin _ m' => FlagsBad x m' ∧ claimInd m' ≤ claimInd m ∧
      (v.carried = 0 → csTop m' = csTop m)
  | .act o _ _ m' => FlagsBad x m' ∧
      match o with
      | none => (v.carried = 0 → csTop m' = csTop m) ∧
          (claimInd m' ≤ claimInd m ∨
            (claimInd m = 0 ∧ z = w.h ∧ tok v none = 0 ∧ v.carried = 0 ∧ csTop m = false))
      | some (true, none) => (z = w.h ∨ z = nb w w.h (1 - x)) ∧ csTop m' = false ∧
          claimInd m' ≤ claimInd m + (if z = nb w w.h (1 - x) then 1 else 0)
      | some (false, none) => csTop m = false ∧ claimInd m' = 0 ∧
          (z = nb w w.h (1 - x) → claimInd m = 1)
      | some (true, some _) => csTop m' = true ∧ claimInd m' = 0
      | some (false, some _) => claimInd m' = 0

/-- Hypotheses of a frame lemma in the world `x`. -/
def LedgerPre (w : GraphInst) (b : Fin w.n) (x : ℕ) (z : Fin w.n) (e : Option ℕ) (m : Mem)
    (v : NView) : Prop :=
  x ≤ 1 ∧ nb w w.h x = b ∧ AgOKB w b z e m ∧ FlagsBad x m ∧
    v.degree = w.G.degree z ∧ v.entry = e ∧ v.carried ≤ 1 ∧
    (claimInd m = 1 → v.carried = 0) ∧
    (z = nb w w.h (1 - x) → claimInd m = 1 → 0 < tok v none)

/-- One frame `f` keeps the ledger contract (split by the groups `grp*` of #3364). -/
def LedgerPresF (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) : Prop :=
  ∀ (x : ℕ) (z : Fin w.n) (e : Option ℕ) (m : Mem) (rest : List Fr) (v : NView),
    LedgerPre w b x z e m v → TokensProtocolTraceSound.TraceBack w b z m.trace →
    m.stk = f :: rest → LedgerRes w x z v m (step1F N Δ v { m with stk := rest } f)


/-- `LedgerPre` with `AgOK` in place of `AgOKB`: inside one run of `execF` the `abort` flag may be
set between `cs0` and its consumer (`TokensFMovesInv`, `AbortCtx`). -/
def LedgerPreC (w : GraphInst) (b : Fin w.n) (x : ℕ) (z : Fin w.n) (e : Option ℕ) (m : Mem)
    (v : NView) : Prop :=
  x ≤ 1 ∧ nb w w.h x = b ∧ AgOK w b z e m ∧ FlagsBad x m ∧
    v.degree = w.G.degree z ∧ v.entry = e ∧ v.carried ≤ 1 ∧
    (claimInd m = 1 → v.carried = 0) ∧
    (z = nb w w.h (1 - x) → claimInd m = 1 → 0 < tok v none)

/-- `LedgerPresF` under the weaker hypothesis `LedgerPreC` (so a stronger statement). -/
def LedgerPresFC (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) : Prop :=
  ∀ (x : ℕ) (z : Fin w.n) (e : Option ℕ) (m : Mem) (rest : List Fr) (v : NView),
    LedgerPreC w b x z e m v → TokensProtocolTraceSound.TraceBack w b z m.trace →
    m.stk = f :: rest → LedgerRes w x z v m (step1F N Δ v { m with stk := rest } f)

/-- `LedgerPre` implies `LedgerPreC`: the only differing conjunct is `AgOKB w b z e m`
(`= AgOK w b z e m ∧ m.abort = false`), which is projected to `AgOK w b z e m` (`h.2.2.1.1`);
every other conjunct is kept unchanged. Used by `ledgerPresF_of_C` below and by
`TokensFTokDebtExec`, which starts `ledgerC_execF` from a step-boundary `LedgerPre`. -/
theorem ledgerPreC_of_pre {w : GraphInst} {b : Fin w.n} {x : ℕ} {z : Fin w.n} {e : Option ℕ}
    {m : Mem} {v : NView} (h : LedgerPre w b x z e m v) : LedgerPreC w b x z e m v :=
  ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.2⟩

/-- `LedgerPresFC` implies `LedgerPresF`: a frame that keeps the ledger under the weaker
hypothesis `LedgerPreC` also keeps it under `LedgerPre`, through `ledgerPreC_of_pre`. The frame
siblings (`TokensFTokDebt{Ini,Main,Explore,Beta,Verify,Grab,R4}`) prove `LedgerPresFC` for their
frames and derive the posted `LedgerPresF` through it. -/
theorem ledgerPresF_of_C {w : GraphInst} {b : Fin w.n} {N Δ : ℕ} {f : Fr}
    (h : LedgerPresFC w b N Δ f) : LedgerPresF w b N Δ f :=
  fun x z e m rest v hp ht hs => h x z e m rest v (ledgerPreC_of_pre hp) ht hs

/-- `primP m` is `0` or `1` (it is `if m.sr1 then 0 else 1`), the index of the primary storeroom
among the nodes `nb h 0` and `nb h 1`. Used by
`TokensProtocolFTokDebt.dobrevF_verify_token_safe`, where `1 - (1 - primP m) = primP m`. -/
theorem primP_le (m : Mem) : primP m ≤ 1 := by unfold primP; split <;> omega

/-- The initial memory claims nothing: `claimInd mem0 = 0` (the absence of bad frames in `mem0`
is checked inside `tokDebt_initial`). -/
theorem claimInd_mem0 : claimInd mem0 = 0 := by decide

/-- Every agent of the initial configuration decodes to `mem0`. -/
theorem memOf_initial (w : GraphInst) (k : ℕ) (j : Fin k) :
    memOf (initial w k (dobrevProtocolF w)) j = some mem0 := by
  have hs : (initial w k (dobrevProtocolF w)).agents.state j = Encodable.encode mem0 := rfl
  unfold memOf
  rw [hs, Encodable.encodek]

/-- A death changes only the dying agent: it is dead, its hand is emptied, nothing else moves. -/
theorem destroy_facts {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n) (i : Fin k)
    (p : Fin w.D) (black : w.G.nbr (c.agents.pos i) p = b) :
    (destroy c b i p).resources.places = c.resources.places ∧
    (destroy c b i p).agents.status i = .dead ∧
    ∀ j, j ≠ i → (destroy c b i p).agents.status j = c.agents.status j ∧
      (destroy c b i p).agents.state j = c.agents.state j ∧
      (destroy c b i p).resources.carry j = c.resources.carry j := by
  have hb : (net w.G).nbr (c.agents.pos i) p = b := black
  simp only [destroy, delivered, arriveStep, hb, ↓reduceIte]
  refine ⟨by simp, by simp, fun j hj => by simp [Function.update_of_ne hj]⟩

/-- **Initial configuration** (Alg. 1, p. 32): no agent knows a storeroom, every stack is
`[ini0]`, no centre token, every hand full. -/
theorem tokDebt_initial (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (k : ℕ) :
    TokDebt w b (initial w k (dobrevProtocolF w)) := by
  classical
  intro x _ _
  have hdeb : (debtors (initial w k (dobrevProtocolF w))).card = 0 := by
    simp [debtors, initial]
  have hcl : claimers (initial w k (dobrevProtocolF w)) = ∅ := by
    simp [claimers, memOf_initial, claimInd_mem0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j m _ hm
    rw [memOf_initial] at hm
    cases hm
    refine ⟨?_, ?_⟩
    · split <;> rfl
    · intro f hf
      simp [mem0] at hf
      subst hf
      rfl
  · intro z _ _
    rfl
  · rw [hdeb]; exact Nat.zero_le _
  · intro j hj
    rw [hcl] at hj
    simp at hj
  · rw [hcl]; exact Nat.zero_le _

/-- **A death** (an arrival at Bh) only removes an agent: its tokens stay where they are. -/
theorem tokDebt_death (w : GraphInst) (b : Fin w.n) {c d : Configuration w k} {i : Fin k}
    (hs : Step b (dobrevProtocolF w) c d i true) (h : TokDebt w b c) : TokDebt w b d := by
  classical
  cases hs with
  | death _ p tail transit fifo black =>
  obtain ⟨hpl, hdead, hj⟩ := destroy_facts c b i p black
  have hmem : ∀ j, j ≠ i → memOf (destroy c b i p) j = memOf c j := fun j hji => by
    unfold memOf; rw [(hj j hji).2.1]
  have hdeb : debtors (destroy c b i p) ⊆ debtors c := by
    intro j hjm
    simp only [debtors, Finset.mem_filter, Finset.mem_univ, true_and] at hjm ⊢
    have hji : j ≠ i := by rintro rfl; exact hjm.1 hdead
    obtain ⟨h1, -, h3⟩ := hj j hji
    rw [h1, h3, hmem j hji] at hjm
    exact hjm
  have hcl : claimers (destroy c b i p) ⊆ claimers c := by
    intro j hjm
    simp only [claimers, Finset.mem_filter, Finset.mem_univ, true_and] at hjm ⊢
    have hji : j ≠ i := by rintro rfl; exact hjm.1 hdead
    obtain ⟨h1, -, -⟩ := hj j hji
    rw [h1, hmem j hji] at hjm
    exact hjm
  intro x hx hxb
  have H := h x hx hxb
  have hcent : centreTokens (destroy c b i p) = centreTokens c := by
    unfold centreTokens; rw [hpl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j m hjd hm
    have hji : j ≠ i := by rintro rfl; exact hjd hdead
    rw [hmem j hji] at hm
    exact H.flags j m (by rw [← (hj j hji).1]; exact hjd) hm
  · intro z h1 h2
    rw [hpl]
    exact H.centres z h1 h2
  · rw [hcent]
    exact (Finset.card_le_card hdeb).trans H.count
  · intro j hjc
    have hji : j ≠ i := by
      have h' := hjc
      simp only [claimers, Finset.mem_filter, Finset.mem_univ, true_and] at h'
      rintro rfl
      exact h'.1 hdead
    rw [(hj j hji).2.2]
    exact H.hand j (hcl hjc)
  · rw [hpl]
    exact (Finset.card_le_card hcl).trans H.matchP

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
