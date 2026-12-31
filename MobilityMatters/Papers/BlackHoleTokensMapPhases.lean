module

public import MobilityMatters.Papers.BlackHoleMapLogMoves

@[expose] public section

/-!
# The phases of the constant-token `O(n log n)` protocol (hub task 452, piece 1)

[Flocchini2012PingPong] §4 (PDF pp. 19-23; Theorems 3 and 4, p. 22), on [Dobrev2006Searching] §5
(PDF pp. 21-25; Lemma 5.2, p. 22; Algorithm 3, p. 23; Algorithm 4, p. 24).
The phases of Dobrev's protocol (`Papers/BlackHoleMapLogMoves.lean`: `PD`, `nextPD`, `PhInv`)
with the two changes of the approved design of hub task 452 (notes of 3-4 Dec 2026):

* **(B1)** after the event `e = (i, j)` the next phase starts at the walker's marker node
  `nextS P e = R[markPos R Pt j]` (the node entered by the last new step of the other route `R`
  before `j`, or its start), not at `R[j]`; the routes are tours from that node, and `y' = R[j+1]`
  stays in the walker's part (no route has to start `s', y'`, but see the repair);
* **(B2)** a **chain** event (its agent is the agent of the previous event) gives the walker the
  part `{y'}` only, the rest to the other agent.

**Repair** (hub tasks 6922 and 6933; our own program, not the printed one): the walker's next route
enters `y'` before any other node of its part (last conjunct of `NextOKT.big`).  Without it a chain
event can give the walker another node than the `y'` it is already going to, and both agents can
die (run with 6 nodes in the note of hub task 6922).  `exists_nextOKT_first` proves that such a
phase exists: a simple path in the explored set to a neighbour of `y'`, then `y'`, then the rest.

A normal event halves `|U| - 1`; a chain event comes from a balanced phase and halves too; only
an event after a chain phase may fail to halve.  Hence `2 ^ ((k + c) / 2) * (|U| - 1) ≤ n - 2`
(`c = 1` on a chain phase) and at most `2 log₂ n + 2` events.

| source | Lean | status |
|---|---|---|
| marker position, next start (B1) | `markPos`, `nextS`, `markPos_le`, `markPos_new`, `markPos_gap`, `nextS_mem` | defined, PROVED |
| next phase (B1/B2) | `NextOKT`, `nextPDT`, `nextT`, `nextT_spec` | defined, PROVED |
| a tour that enters `y'` first (our repair) | `exists_simple`, `tour_extend_after`, `exists_tour_first`, `firstNew_of` | PROVED |
| the repaired phase exists | `exists_nextOKT_first`, `tokenSplitAt` | PROVED (hypotheses: `NoLoops G`, `TwoConnected G`, `h ∈ E`, `Conn G h E`, `s, u ∈ E`, `y ∉ E`, `Adj G u y`) |
| phase invariant, halving | `PhOKT`, `PhInvT`, `phInvT_nil`, `phInvT_snoc` | defined, PROVED |
| event count `≤ 2 log₂ n + 2` | `length_le_log` | PROVED |

Hypotheses: `nextT_spec`, `phInvT_nil`, `phInvT_snoc` assume `NoLoops G` and `TwoConnected G`;
`nextT_spec` also a well-formed phase and a new step, `phInvT_nil` also `b ≠ h`, `phInvT_snoc` also
`PhInvT` of the history, two unexplored nodes and a valid event; `length_le_log` only `PhInvT`.
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapPhases

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleMapLogMoves
open MobilityMatters.Papers.ConnectedPartition (Good)
open MobilityMatters.Papers.BlackHoleRingTwoAgents (oth)

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

section Defs

variable (G : PortGraph V D) (h : V)

open Classical in
/-- The **marker position** before the step `j` of the route `r` of the part `Pt`: the position
entered by the last new step before `j` (`t + 1` for the largest new step `t < j`), or `0`. -/
noncomputable def markPos (r : List V) (Pt : Finset V) (j : ℕ) : ℕ :=
  (((List.range j).filter (fun t => decide (IsNew h r Pt t))).getLast?.map (· + 1)).getD 0

/-- **The start of the next phase** after the event `e = (i, j)`: the walker's marker node on
the other route (B1). -/
noncomputable def nextS (P : PD V) (e : Fin 2 × ℕ) : V :=
  (P.route (oth e.1)).getD (markPos h (P.route (oth e.1)) (P.part (oth e.1)) e.2) h

/-- A phase is **well formed**, without the balance of the parts (`PDOK` without `half`). -/
structure PDOKw (P : PD V) : Prop where
  hE : h ∈ P.E
  cover : ∀ x, x ∈ P.E ∨ x ∈ P.U
  dEU : Disjoint P.E P.U
  d01 : Disjoint (P.part 0) (P.part 1)
  conn : Conn G h P.E
  hs : P.s ∈ P.E
  good : ∀ i, Good (sg G) P.E (P.part i)
  route : ∀ i, RouteOK G h P.E (P.part i) P.s (P.route i)

/-- What the next phase must satisfy (B1/B2): explored set `E'`, unexplored set `U'`, start
`s'`, the walker `o` keeps `y'`; a chain phase gives `o` the part `{y'}`, a normal one is
balanced.  **Our repair** (hub tasks 6922, 6933): the first new step of the route of `o` enters
`y'`, the node the walker may already be going to. -/
structure NextOKT (E' U' : Finset V) (s' y' : V) (o : Fin 2) (chain : Bool) (Q : PD V) :
    Prop where
  hE : Q.E = E'
  hs : Q.s = s'
  hy : Q.y = y'
  hU : Q.U = U'
  big : 2 ≤ U'.card → PDOKw G h Q ∧ y' ∈ Q.part o ∧
    (chain = true → Q.part o = {y'}) ∧
    (chain = false → ∀ i, 2 * (Q.part i).card ≤ U'.card + 1) ∧
    ∀ j, IsNew h (Q.route o) (Q.part o) j → (∀ t < j, ¬ IsNew h (Q.route o) (Q.part o) t) →
      (Q.route o).getD (j + 1) h = y'

open Classical in
/-- **The next phase** after the event `e`, normal or chain. -/
noncomputable def nextPDT (P : PD V) (e : Fin 2 × ℕ) (chain : Bool) : PD V :=
  if hq : ∃ Q, NextOKT G h (nextE P e) (nextU P e) (nextS h P e)
      ((P.route (oth e.1)).getD (e.2 + 1) h) (oth e.1) chain Q then Classical.choose hq
  else ⟨nextE P e, fun _ => ∅, h, h, fun _ => []⟩

/-- A phase with the agent of its last event and whether it is a chain phase. -/
structure PhT (V : Type*) where
  /-- the phase -/
  ph : PD V
  /-- the agent of the event that started it (`none` for the first phase) -/
  last : Option (Fin 2)
  /-- it was started by a chain event (B2) -/
  chain : Bool

/-- The first phase: Dobrev's `pd0`. -/
noncomputable def pdT0 : PhT V := ⟨pd0 G h, none, false⟩

/-- The phase after the event `e`: a chain phase when `e` has the agent of the last event. -/
noncomputable def nextT (P : PhT V) (e : Fin 2 × ℕ) : PhT V :=
  ⟨nextPDT G h P.ph e (decide (P.last = some e.1)), some e.1, decide (P.last = some e.1)⟩

/-- **The phase of a history.** -/
noncomputable def pdT (H : List (Fin 2 × ℕ)) : PhT V := H.foldl (nextT G h) (pdT0 G h)

/-- The phase after the first `k` events of a history. -/
noncomputable def PkT (HG : List (Fin 2 × ℕ)) (k : ℕ) : PhT V := pdT G h (HG.take k)

variable (b : V)

/-- The facts about the phase after `k` events. -/
structure PhOKT (P : PhT V) (k : ℕ) : Prop where
  bU : b ∈ P.ph.U
  halving : 2 ^ ((k + if P.chain then 1 else 0) / 2) * (P.ph.U.card - 1) ≤ Fintype.card V - 2
  ok : 2 ≤ P.ph.U.card → PDOKw G h P.ph
  half : 2 ≤ P.ph.U.card → P.chain = false → ∀ i, 2 * (P.ph.part i).card ≤ P.ph.U.card + 1
  chainPart : 2 ≤ P.ph.U.card → P.chain = true →
    ∃ o, P.last = some (oth o) ∧ P.ph.part o = {P.ph.y}
  first : k = 0 → P.last = none ∧ P.chain = false
  sy : 1 ≤ k → P.ph.y ∈ P.ph.U ∧ ∃ i, P.last = some i ∧
    (2 ≤ P.ph.U.card → P.ph.y ∈ P.ph.part (oth i))

/-- **The invariant of the phases** of a history. -/
def PhInvT (HG : List (Fin 2 × ℕ)) : Prop :=
  ∀ k ≤ HG.length, PhOKT G h b (PkT G h HG k) k ∧
    (k < HG.length → 2 ≤ (PkT G h HG k).ph.U.card ∧ EvOK h b (PkT G h HG k).ph (evAt HG k))

end Defs

section Spec

variable {G : PortGraph V D} {h b : V}

open Classical in
lemma tokenMarkSucc (r : List V) (Pt : Finset V) (j : ℕ) :
    markPos h r Pt (j + 1) = if IsNew h r Pt j then j + 1 else markPos h r Pt j := by
  classical
  by_cases hn : IsNew h r Pt j <;>
    simp [markPos, List.range_succ, List.filter_append, hn]

/-- The marker position is at most the step. -/
lemma markPos_le (r : List V) (Pt : Finset V) (j : ℕ) : markPos h r Pt j ≤ j := by
  induction j with
  | zero => simp [markPos]
  | succ j ih =>
    rw [tokenMarkSucc]
    split <;> omega

/-- A positive marker position is entered by a new step. -/
lemma markPos_new {r : List V} {Pt : Finset V} {j : ℕ} (hpos : 0 < markPos h r Pt j) :
    IsNew h r Pt (markPos h r Pt j - 1) := by
  induction j with
  | zero => simp [markPos] at hpos
  | succ j ih =>
    by_cases hn : IsNew h r Pt j
    · have hm : markPos h r Pt (j + 1) = j + 1 := by
        rw [tokenMarkSucc, if_pos hn]
      rw [hm]
      simpa using hn
    · have hm : markPos h r Pt (j + 1) = markPos h r Pt j := by
        rw [tokenMarkSucc, if_neg hn]
      rw [hm] at hpos ⊢
      exact ih hpos

/-- No new step lies between the marker position and `j`. -/
lemma markPos_gap {r : List V} {Pt : Finset V} {j t : ℕ} (h1 : markPos h r Pt j ≤ t)
    (h2 : t < j) : ¬ IsNew h r Pt t := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hn : IsNew h r Pt j
    · have hm : markPos h r Pt (j + 1) = j + 1 := by
        rw [tokenMarkSucc, if_pos hn]
      rw [hm] at h1
      omega
    · have hm : markPos h r Pt (j + 1) = markPos h r Pt j := by
        rw [tokenMarkSucc, if_neg hn]
      rw [hm] at h1
      by_cases ht : t = j
      · simpa [ht] using hn
      · exact ih h1 (by omega)

lemma pdT_snoc (H : List (Fin 2 × ℕ)) (e : Fin 2 × ℕ) :
    pdT G h (H ++ [e]) = nextT G h (pdT G h H) e := by
  simp [pdT, List.foldl_append]

lemma tokenConfMem {P : PD V} {e : Fin 2 × ℕ} {x : V} :
    x ∈ confSet P e ↔
      x ∈ (P.route (oth e.1)).take (e.2 + 1) ∧ x ∈ P.part (oth e.1) := by
  simp only [confSet, Finset.mem_inter, List.mem_toFinset]

lemma tokenPrefixMem {P : PD V} (hP : PDOKw G h P) {e : Fin 2 × ℕ} (t : ℕ)
    (ht : t ≤ e.2) (hj : e.2 + 1 < (P.route (oth e.1)).length) :
    (P.route (oth e.1)).getD t h ∈ nextE P e := by
  have hl : t < (P.route (oth e.1)).length := by omega
  apply Finset.mem_union.mpr
  rcases (hP.route (oth e.1)).sub t hl with hE | hpart
  · exact Or.inl (Finset.mem_union.mpr (Or.inl hE))
  · exact Or.inr (tokenConfMem.mpr ⟨(mem_take_getD (h := h)).mpr ⟨t, ht, hl, rfl⟩, hpart⟩)

/-- The next start lies in the next explored set. -/
lemma nextS_mem {P : PD V} (hP : PDOKw G h P) {e : Fin 2 × ℕ}
    (he : IsNew h (P.route (oth e.1)) (P.part (oth e.1)) e.2) : nextS h P e ∈ nextE P e := by
  unfold nextS
  exact tokenPrefixMem hP _ (markPos_le _ _ _) he.1

lemma tokenOtherNe (o : Fin 2) : oth o ≠ o := by
  first
  | exact MobilityMatters.Papers.BlackHoleRingTwoAgents.oth_ne o
  | exact (MobilityMatters.Papers.BlackHoleRingTwoAgents.oth_ne o).symm
  | exact MobilityMatters.Papers.BlackHoleRingTwoAgents.oth_ne
  | exact Ne.symm MobilityMatters.Papers.BlackHoleRingTwoAgents.oth_ne

lemma tokenIndices (i o : Fin 2) : i = o ∨ i = oth o := by
  by_cases hio : i = o
  · exact Or.inl hio
  right
  by_contra hix
  have h₁ : i.val ≠ o.val := fun hv => hio (Fin.ext hv)
  have h₂ : i.val ≠ (oth o).val := fun hv => hix (Fin.ext hv)
  have h₃ : (oth o).val ≠ o.val := fun hv => tokenOtherNe o (Fin.ext hv)
  have h₄ := i.isLt
  have h₅ := o.isLt
  have h₆ := (oth o).isLt
  omega

lemma tokenPartsDisjoint {P : PD V} (hP : PDOKw G h P) (o : Fin 2) :
    Disjoint (P.part o) (P.part (oth o)) := by
  have h01 : oth (0 : Fin 2) = 1 := by
    rcases tokenIndices 1 0 with he | he
    · exact ((by decide : (1 : Fin 2) ≠ 0) he).elim
    · exact he.symm
  rcases tokenIndices o 0 with ho | ho
  · subst o
    simpa only [h01] using hP.d01
  · rw [ho, MobilityMatters.Papers.BlackHoleRingTwoAgents.oth_oth, h01]
    exact hP.d01.symm

lemma tokenNextCompl {P : PD V} (hP : PDOKw G h P) (e : Fin 2 × ℕ) :
    (nextE P e)ᶜ = nextU P e := by
  ext x
  have hu : x ∈ P.U ↔ x ∈ P.part e.1 ∨ x ∈ P.part (oth e.1) := by
    rw [U_oth P e.1, Finset.mem_union]
  simp only [Finset.mem_compl, nextE, nextU, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · intro hx
    refine ⟨?_, fun hc => hx (Or.inr hc)⟩
    rcases hP.cover x with hE | hU
    · exact (hx (Or.inl (Or.inl hE))).elim
    rcases hu.mp hU with hPa | hPb
    · exact (hx (Or.inl (Or.inr hPa))).elim
    · exact hPb
  · rintro ⟨hx, hnc⟩ (hEx | hConf)
    · rcases hEx with hE | hPa
      · exact Finset.disjoint_left.mp hP.dEU hE (hu.mpr (Or.inr hx))
      · exact Finset.disjoint_left.mp (tokenPartsDisjoint hP e.1) hPa hx
    · exact hnc hConf

lemma tokenConnNext (hNo : NoLoops G) {P : PD V} (hP : PDOKw G h P) (e : Fin 2 × ℕ)
    (hj : e.2 + 1 < (P.route (oth e.1)).length) : Conn G h (nextE P e) := by
  have hbase := conn_union hNo hP.conn (hP.good e.1)
  have hsub : P.E ∪ P.part e.1 ⊆ nextE P e := by
    intro x hx
    exact Finset.mem_union.mpr (Or.inl hx)
  have hreach : ∀ t ≤ e.2,
      Rch G (nextE P e) h ((P.route (oth e.1)).getD t h) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [(hP.route (oth e.1)).first]
      apply (hP.conn _ hP.hs).mono
      intro x hx
      exact hsub (Finset.mem_union.mpr (Or.inl hx))
    | succ t ih =>
      intro ht
      have hlt : t + 1 < (P.route (oth e.1)).length := by omega
      exact (ih (by omega)).trans
        (Rch.single ((hP.route (oth e.1)).adj t hlt) (tokenPrefixMem hP (t + 1) ht hj))
  intro x hx
  change x ∈ (P.E ∪ P.part e.1) ∪ confSet P e at hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact (hbase x hx).mono hsub
  · obtain ⟨t, ht, _, rfl⟩ := (mem_take_getD (h := h)).mp (tokenConfMem.mp hx).1
    exact hreach t ht

lemma tokenNewMem {P : PD V} {e : Fin 2 × ℕ}
    (he : IsNew h (P.route (oth e.1)) (P.part (oth e.1)) e.2) :
    (P.route (oth e.1)).getD (e.2 + 1) h ∈ nextU P e := by
  exact Finset.mem_sdiff.mpr ⟨he.2.1, fun hx => he.2.2 (tokenConfMem.mp hx).1⟩

/-! ### The repair: a route that enters the walker's target first -/

omit [Fintype V] in
/-- A path without repetition from `s` to `u` inside `X`. -/
lemma exists_simple {X : Finset V} {s u : V} (hs : s ∈ X) (hr : Rch G X s u) :
    ∃ m : List V, m.Nodup ∧ m.head? = some s ∧ m.getLast? = some u ∧ m.IsChain (Adj G) ∧
      ∀ x ∈ m, x ∈ X := by
  induction hr with
  | refl => exact ⟨[s], by simp, rfl, rfl, List.isChain_singleton _, by simpa using hs⟩
  | @tail c d _ hcd ih =>
    obtain ⟨m, hn, hh, hl, hc, hX⟩ := ih
    by_cases hd : d ∈ m
    · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hd
      have hp : m₁ ++ [d] <+: m₁ ++ d :: m₂ := ⟨m₂, by simp⟩
      refine ⟨m₁ ++ [d], hn.sublist hp.sublist, ?_, by simp, hc.prefix hp,
        fun x hx => hX x (hp.subset hx)⟩
      rcases m₁ with _ | ⟨a, m₁⟩ <;> simpa using hh
    · refine ⟨m ++ [d], ?_, ?_, by simp, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hn, by simp, ?_⟩
        intro a ha x hx
        rw [List.mem_singleton.mp hx]
        rintro rfl
        exact hd ha
      · rcases m with _ | ⟨a, m⟩
        · simp at hh
        · simpa using hh
      · rw [List.isChain_append]
        refine ⟨hc, List.isChain_singleton _, ?_⟩
        intro x hx y hy
        rw [hl] at hx
        simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
        subst hx hy
        exact hcd.1
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hX x hx
        · rw [List.mem_singleton.mp hx]; exact hcd.2

/-- A tour that begins with `m ++ [y]` and meets every node from `y` on grows to a tour of a larger
connected set with the same beginning. -/
lemma tour_extend_after {X : Finset V} {s y : V} (hc : ∀ x ∈ X, Rch G X s x) (m : List V) :
    ∀ k (T : Finset V), T ⊆ X → s ∈ T → (X \ T).card = k → ∀ l, Tour G T s (m ++ y :: l) →
      (∀ x ∈ T, x ∈ y :: l) → ∃ l', Tour G X s (m ++ y :: l') := by
  intro k
  induction k with
  | zero =>
    intro T hTX _ hk l hr _
    have : X ⊆ T := by
      intro x hx; by_contra hxT
      have : x ∈ X \ T := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
      rw [Finset.card_eq_zero.mp hk] at this; simp at this
    rw [Finset.Subset.antisymm hTX this] at hr
    exact ⟨l, hr⟩
  | succ k ih =>
    intro T hTX hsT hk l hr hall
    obtain ⟨x, hx⟩ : (X \ T).Nonempty := by rw [← Finset.card_pos, hk]; omega
    obtain ⟨hxX, hxT⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨c, d, ⟨hcd, hdX⟩, hcT, hdT⟩ :=
      ConnectedPartition.exists_cross (P := (· ∈ T)) (hc x hxX) hsT hxT
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (hall c hcT)
    obtain ⟨l', hl'⟩ : ∃ l', l₁ ++ c :: d :: c :: l₂ = y :: l' := by
      rcases l₁ with _ | ⟨a, l₁⟩
      · simp only [List.nil_append, List.cons.injEq] at hl
        exact ⟨d :: c :: l₂, by simp [hl.1]⟩
      · simp only [List.cons_append, List.cons.injEq] at hl
        exact ⟨l₁ ++ c :: d :: c :: l₂, by simp [hl.1]⟩
    rw [hl] at hr hall
    have hT' : Tour G (insert d T) s (m ++ y :: l') := by
      rw [← hl']
      have e1 : m ++ (l₁ ++ c :: l₂) = (m ++ l₁) ++ c :: l₂ := by simp
      have e2 : m ++ (l₁ ++ c :: d :: c :: l₂) = (m ++ l₁) ++ c :: d :: c :: l₂ := by simp
      rw [e1] at hr
      rw [e2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := hr.head; simp only [List.head?_append, List.head?_cons] at this ⊢; exact this
      · have := hr.last
        simp only [List.getLast?_append, List.getLast?_cons, Option.getD_some] at this ⊢
        exact this
      · have := hr.chain
        rw [List.isChain_split] at this
        rw [List.isChain_append_cons_cons, List.isChain_cons_cons]
        exact ⟨this.1, hcd, adj_symm hcd, this.2⟩
      · intro z hz
        by_cases hzd : z = d
        · subst hzd; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (hr.sub z ?_)
          simp only [List.mem_append, List.mem_cons] at hz ⊢
          tauto
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp
        · have := hr.cover z hz
          simp only [List.mem_append, List.mem_cons] at this ⊢
          tauto
      · have := hr.len
        rw [Finset.card_insert_of_notMem hdT]
        simp only [List.length_append, List.length_cons] at this ⊢
        omega
    refine ih (insert d T) (Finset.insert_subset hdX hTX) (Finset.mem_insert_of_mem hsT)
      ?_ l' hT' ?_
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hdX, hdT⟩), hk]
      rfl
    · intro z hz
      rw [← hl']
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp
      · have := hall z hz
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto

/-- **A tour that enters `y` before any other node outside `E`.** -/
lemma exists_tour_first {E Pt : Finset V} {s u y : V} (hs : s ∈ E)
    (hu : Rch G E s u) (hy : y ∈ Pt) (hyE : y ∉ E) (ha : Adj G u y)
    (hc : ∀ x ∈ E ∪ Pt, Rch G (E ∪ Pt) s x) :
    ∃ m l, Tour G (E ∪ Pt) s (m ++ y :: l) ∧ m ≠ [] ∧ ∀ x ∈ m, x ∈ E := by
  obtain ⟨m, hn, hh, hl, hch, hE⟩ := exists_simple hs hu
  have hne : m ≠ [] := by rintro rfl; simp at hh
  have hym : y ∉ m := fun hm => hyE (hE y hm)
  have hT : Tour G (insert y m.toFinset) s (m ++ y :: m.reverse) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append, hh]; rfl
    · rw [List.getLast?_append, List.getLast?_cons, List.getLast?_reverse, hh]; rfl
    · rw [List.isChain_append]
      refine ⟨hch, ?_, ?_⟩
      · rw [List.isChain_cons]
        refine ⟨?_, ?_⟩
        · intro z hz
          rw [List.head?_reverse, hl] at hz
          simp only [Option.mem_def, Option.some.injEq] at hz
          subst hz
          exact adj_symm ha
        · rw [List.isChain_reverse]
          exact hch.imp (fun _ _ hh => adj_symm hh)
      · intro x hx z hz
        rw [hl] at hx
        simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hz
        subst hx hz
        exact ha
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.mem_reverse, Finset.mem_insert,
        List.mem_toFinset] at hx ⊢
      tauto
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.mem_reverse, Finset.mem_insert,
        List.mem_toFinset] at hx ⊢
      tauto
    · rw [Finset.card_insert_of_notMem (by simpa using hym), List.toFinset_card_of_nodup hn]
      simp only [List.length_append, List.length_cons, List.length_reverse]
      omega
  obtain ⟨l', hl'⟩ := tour_extend_after hc m _ (insert y m.toFinset) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_union_right _ hy
      · exact Finset.mem_union_left _ (hE x (List.mem_toFinset.mp hx)))
    (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_of_mem_head? hh))) rfl _ hT (by
      intro x hx
      simp only [List.mem_cons, List.mem_reverse, Finset.mem_insert, List.mem_toFinset] at hx ⊢
      exact hx)
  exact ⟨m, l', hl', hne, hE⟩

omit [Fintype V] [DecidableEq V] in
/-- The first new step of such a route enters `y`. -/
lemma firstNew_of {E Pt : Finset V} {y : V} {m l : List V} (hd : Disjoint E Pt) (hne : m ≠ [])
    (hy : y ∈ Pt) (hm : ∀ x ∈ m, x ∈ E) {j : ℕ} (hj : IsNew h (m ++ y :: l) Pt j)
    (hmin : ∀ t < j, ¬ IsNew h (m ++ y :: l) Pt t) : (m ++ y :: l).getD (j + 1) h = y := by
  have hpos : 0 < m.length := List.length_pos_iff.mpr hne
  have hget : ∀ t < m.length, (m ++ y :: l).getD t h ∈ E := by
    intro t ht
    rw [List.getD_append _ _ _ _ ht, List.getD_eq_getElem _ _ ht]
    exact hm _ (List.getElem_mem _)
  have hgy : (m ++ y :: l).getD m.length h = y := by
    simp [List.getD_eq_getElem?_getD]
  have hnew : IsNew h (m ++ y :: l) Pt (m.length - 1) := by
    have he : m.length - 1 + 1 = m.length := by omega
    refine ⟨by simp; omega, ?_, ?_⟩
    · rw [he, hgy]; exact hy
    · rw [he, hgy, List.take_left']
      · exact fun hx => Finset.disjoint_left.mp hd (hm y hx) hy
      · rfl
  have h1 : m.length ≤ j + 1 := by
    by_contra hlt
    exact Finset.disjoint_left.mp hd (hget (j + 1) (by omega)) hj.2.1
  have h2 : j ≤ m.length - 1 := by
    by_contra hlt
    exact hmin (m.length - 1) (by omega) hnew
  have : j + 1 = m.length := by omega
  rw [this, hgy]

/-- The next phase from a split `A`, `B` of the unexplored set: the route of `o` enters `y`, a
neighbour of the explored node `u`, as its first new node. -/
lemma tokenNextFromParts (hNo : NoLoops G) {E A B : Finset V} {s u y : V}
    {o : Fin 2} {chain : Bool} (hh : h ∈ E) (hc : Conn G h E) (hs : s ∈ E)
    (hAB : A ∪ B = Eᶜ) (hd : Disjoint A B) (hy : y ∈ A)
    (hu : u ∈ E) (ha : Adj G u y)
    (hgA : Good (sg G) E A) (hgB : Good (sg G) E B)
    (hchain : chain = true → A = {y})
    (hhalf : chain = false → 2 * A.card ≤ Eᶜ.card + 1 ∧ 2 * B.card ≤ Eᶜ.card + 1) :
    ∃ Q, NextOKT G h E (Eᶜ) s y o chain Q := by
  let parts : Fin 2 → Finset V := fun i => if i = o then A else B
  have hpartsA : parts o = A := by simp [parts]
  have hpartsB : parts (oth o) = B := by simp [parts, tokenOtherNe o]
  have hgood : ∀ i, Good (sg G) E (parts i) := by
    intro i
    rcases tokenIndices i o with rfl | rfl
    · simpa only [hpartsA] using hgA
    · simpa only [hpartsB] using hgB
  have hroute : ∀ i, ∃ r, RouteOK G h E (parts i) s r := by
    intro i
    have hs' : s ∈ E ∪ parts i := Finset.mem_union.mpr (Or.inl hs)
    have hh' : h ∈ E ∪ parts i := Finset.mem_union.mpr (Or.inl hh)
    obtain ⟨r, hr⟩ := exists_tour hs' (conn_from (conn_union hNo hc (hgood i)) hh' hs')
    exact ⟨r, routeOK_of_tour hr⟩
  have hdA : Disjoint E A := by
    apply Finset.disjoint_left.mpr
    intro x hx hxA
    have hxc : x ∈ Eᶜ := by
      rw [← hAB]
      exact Finset.mem_union_left _ hxA
    exact Finset.mem_compl.mp hxc hx
  obtain ⟨m, l, hT, hne, hm⟩ := exists_tour_first hs (conn_from hc hh hs u hu) hy
    (fun hyE => Finset.disjoint_left.mp hdA hyE hy) ha
    (conn_from (conn_union hNo hc hgA) (Finset.mem_union_left _ hh)
      (Finset.mem_union_left _ hs))
  let routes : Fin 2 → List V := fun i =>
    if i = o then m ++ y :: l else Classical.choose (hroute i)
  have hroutesA : routes o = m ++ y :: l := by simp [routes]
  have hrok : ∀ i, RouteOK G h E (parts i) s (routes i) := by
    intro i
    by_cases hi : i = o
    · rw [hi, hpartsA, hroutesA]
      exact routeOK_of_tour hT
    · have hr : routes i = Classical.choose (hroute i) := by simp [routes, hi]
      rw [hr]
      exact Classical.choose_spec (hroute i)
  let Q : PD V := ⟨E, parts, s, y, routes⟩
  have hu : Q.U = Eᶜ := by
    rw [U_oth Q o]
    change parts o ∪ parts (oth o) = Eᶜ
    rw [hpartsA, hpartsB, hAB]
  refine ⟨Q, ⟨rfl, rfl, rfl, hu, ?_⟩⟩
  intro _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hh, ?_, ?_, ?_, hc, hs, hgood, hrok⟩
    · intro x
      rw [hu]
      by_cases hx : x ∈ E
      · exact Or.inl hx
      · exact Or.inr (Finset.mem_compl.mpr hx)
    · rw [hu]
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      exact Finset.mem_compl.mp hx' hx
    · change Disjoint (parts 0) (parts 1)
      have ho : o = 0 ∨ o = 1 := by
        have hl := o.isLt
        by_cases hz : o.val = 0
        · exact Or.inl (Fin.ext hz)
        · right
          apply Fin.ext
          change o.val = 1
          omega
      rcases ho with rfl | rfl
      · simpa [parts, show (1 : Fin 2) ≠ 0 by decide] using hd
      · simpa [parts, show (0 : Fin 2) ≠ 1 by decide] using hd.symm
  · change y ∈ parts o
    simpa only [hpartsA] using hy
  · intro ht
    change parts o = {y}
    simpa only [hpartsA] using hchain ht
  · intro hf i
    change 2 * (parts i).card ≤ Eᶜ.card + 1
    rcases tokenIndices i o with rfl | rfl
    · simpa only [hpartsA] using (hhalf hf).1
    · simpa only [hpartsB] using (hhalf hf).2
  · intro j hj hmin
    change IsNew h (routes o) (parts o) j at hj
    change ∀ t < j, ¬ IsNew h (routes o) (parts o) t at hmin
    change (routes o).getD (j + 1) h = y
    rw [hroutesA, hpartsA] at hj hmin
    rw [hroutesA]
    exact firstNew_of hdA hne hy hm hj hmin

/-- **The repaired phase exists**: at an edge from an explored node `u` to an unexplored node
`y`, some phase satisfies `NextOKT`, so the route of `o` enters `y` as its first new node. -/
theorem exists_nextOKT_first (hNo : NoLoops G) (hTwo : TwoConnected G) {E : Finset V}
    (hh : h ∈ E) (hc : Conn G h E) {s u y : V} (hs : s ∈ E) (hu : u ∈ E)
    (hy : y ∉ E) (ha : Adj G u y) (o : Fin 2) (chain : Bool) :
    ∃ Q, NextOKT G h E (Eᶜ) s y o chain Q := by
  by_cases hbig : 2 ≤ Eᶜ.card
  · let m : ℕ := if chain then 1 else Eᶜ.card / 2
    have hm₁ : 1 ≤ m := by
      dsimp only [m]
      split <;> omega
    have hm₂ : m ≤ Eᶜ.card := by
      dsimp only [m]
      split <;> omega
    obtain ⟨A, hA, hcard, hyA, hgoodA, hgoodB⟩ :=
      MobilityMatters.Papers.ConnectedPartition.exists_partition
        (avoidReach_of hNo hTwo hh) hu hy ((sg_adj hNo).mpr (adj_symm ha)) m hm₁ hm₂
    have hAB : A ∪ (Eᶜ \ A) = Eᶜ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hx | hx)
        · exact hA hx
        · exact hx.1
      · intro hx
        by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · exact Or.inr ⟨hx, hxA⟩
    have hd : Disjoint A (Eᶜ \ A) := by
      apply Finset.disjoint_left.mpr
      intro x hxA hx
      exact (Finset.mem_sdiff.mp hx).2 hxA
    have hsum : Eᶜ.card = A.card + (Eᶜ \ A).card :=
      (congrArg Finset.card hAB.symm).trans (Finset.card_union_of_disjoint hd)
    refine tokenNextFromParts hNo hh hc hs hAB hd hyA hu ha hgoodA hgoodB ?_ ?_
    · intro ht
      have hOne : A.card = 1 := by simpa [m, ht] using hcard
      obtain ⟨a, heq⟩ := Finset.card_eq_one.mp hOne
      have hya : y = a := by simpa [heq] using hyA
      simpa only [hya] using heq
    · intro hf
      have hHalf : A.card = Eᶜ.card / 2 := by simpa [m, hf] using hcard
      constructor <;> omega
  · let Q : PD V := ⟨E, fun i => if i = o then Eᶜ else ∅, s, y, fun _ => []⟩
    have hQU : Q.U = Eᶜ := by
      rw [U_oth Q o]
      change (if o = o then Eᶜ else ∅) ∪ (if oth o = o then Eᶜ else ∅) = Eᶜ
      simp [tokenOtherNe o]
    exact ⟨Q, ⟨rfl, rfl, rfl, hQU, fun hm => (hbig hm).elim⟩⟩

/-- The next phase at an edge from the explored to the unexplored set. -/
lemma tokenSplitAt (hNo : NoLoops G) (hTwo : TwoConnected G) {E : Finset V}
    (hh : h ∈ E) (hc : Conn G h E) {s u y : V} (hs : s ∈ E) (hu : u ∈ E)
    (hy : y ∉ E) (ha : Adj G u y) (o : Fin 2) (chain : Bool) :
    ∃ Q, NextOKT G h E (Eᶜ) s y o chain Q :=
  exists_nextOKT_first hNo hTwo hh hc hs hu hy ha o chain

lemma tokenForgetHalf {P : PD V} (hP : PDOK G h P) : PDOKw G h P :=
  ⟨hP.hE, hP.cover, hP.dEU, hP.d01, hP.conn, hP.hs, hP.good, hP.route⟩

lemma tokenTakeAppend {α : Type*} (xs ys : List α) {k : ℕ}
    (hk : k ≤ xs.length) : (xs ++ ys).take k = xs.take k := by
  induction xs generalizing k with
  | nil =>
    have hk₀ : k = 0 := by simpa using hk
    subst k
    rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k ≤ xs.length := by simpa using hk
      change x :: (xs ++ ys).take k = x :: xs.take k
      exact congrArg (List.cons x) (ih hk')

lemma tokenHalvingStep {k cap u v : ℕ} {c d : Bool}
    (hbound : 2 ^ ((k + if c then 1 else 0) / 2) * (u - 1) ≤ cap)
    (hdown : v ≤ u)
    (hhalf : c = false → 2 * (v - 1) ≤ u - 1)
    (hstop : c = true → d = true → v ≤ 1) :
    2 ^ ((k + 1 + if d then 1 else 0) / 2) * (v - 1) ≤ cap := by
  cases c with
  | false =>
    have hm : (k + 1 + (if d then 1 else 0)) / 2 ≤ k / 2 + 1 := by
      cases d <;> simp <;> omega
    have hp : (2 : ℕ) ^ ((k + 1 + if d then 1 else 0) / 2) ≤ 2 ^ (k / 2 + 1) :=
      Nat.pow_le_pow_right (by decide) hm
    calc
      _ ≤ 2 ^ (k / 2 + 1) * (v - 1) := Nat.mul_le_mul_right _ hp
      _ = 2 ^ (k / 2) * (2 * (v - 1)) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ 2 ^ (k / 2) * (u - 1) := Nat.mul_le_mul_left _ (hhalf rfl)
      _ ≤ cap := by simpa using hbound
  | true =>
    cases d with
    | false =>
      have hb' : 2 ^ ((k + 1) / 2) * (u - 1) ≤ cap := by simpa using hbound
      have hv : v - 1 ≤ u - 1 := by omega
      simpa using (Nat.mul_le_mul_left (2 ^ ((k + 1) / 2)) hv).trans hb'
    | true =>
      have hv : v - 1 = 0 := by
        have hle := hstop rfl rfl
        omega
      simp [hv]

variable (hG : NoLoops G) (h2 : TwoConnected G)
include hG h2

/-- **The next phase exists** and is the chosen one. -/
lemma nextT_spec {P : PhT V} (hP : PDOKw G h P.ph) {e : Fin 2 × ℕ}
    (he : IsNew h (P.ph.route (oth e.1)) (P.ph.part (oth e.1)) e.2) :
    NextOKT G h (nextE P.ph e) (nextU P.ph e) (nextS h P.ph e)
      ((P.ph.route (oth e.1)).getD (e.2 + 1) h) (oth e.1) (decide (P.last = some e.1))
      (nextT G h P e).ph := by
  classical
  have hcU := tokenNextCompl hP e
  have hh : h ∈ nextE P.ph e :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hP.hE)))
  have hex : ∃ Q, NextOKT G h (nextE P.ph e) (nextU P.ph e) (nextS h P.ph e)
      ((P.ph.route (oth e.1)).getD (e.2 + 1) h) (oth e.1) (decide (P.last = some e.1)) Q := by
    rw [← hcU]
    refine tokenSplitAt hG h2 hh (tokenConnNext hG hP e he.1) (nextS_mem hP he)
      (tokenPrefixMem hP e.2 le_rfl he.1) ?_ ((hP.route (oth e.1)).adj e.2 he.1) _ _
    apply Finset.mem_compl.mp
    rw [hcU]
    exact tokenNewMem he
  simpa only [nextT, nextPDT, dif_pos hex] using Classical.choose_spec hex

/-- The invariant holds for the empty history. -/
lemma phInvT_nil (hb : b ≠ h) : PhInvT G h b [] := by
  intro k hk
  have hk₀ : k = 0 := by simpa using hk
  subst k
  have hbase : PhOK G h b (pd0 G h) 0 :=
    (phInv_nil hG h2 hb 0 (by simp)).1
  refine ⟨?_, by simp⟩
  change PhOKT G h b (pdT0 G h) 0
  refine ⟨hbase.bU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [pdT0] using hbase.halving
  · intro hbig
    exact tokenForgetHalf (hbase.ok hbig)
  · intro hbig _ i
    exact (hbase.ok hbig).half i
  · intro _ hc
    simp [pdT0] at hc
  · intro _
    exact ⟨rfl, rfl⟩
  · intro hk
    omega

/-- **A valid event preserves the invariant of the phases.** -/
lemma phInvT_snoc {HG : List (Fin 2 × ℕ)} (hI : PhInvT G h b HG) {e : Fin 2 × ℕ}
    (hbig : 2 ≤ (pdT G h HG).ph.U.card) (he : EvOK h b (pdT G h HG).ph e) :
    PhInvT G h b (HG ++ [e]) := by
  let P := pdT G h HG
  let Q := nextT G h P e
  have hOld : PhOKT G h b P HG.length := by
    simpa [PkT, P] using (hI HG.length le_rfl).1
  have hQ : NextOKT G h (nextE P.ph e) (nextU P.ph e) (nextS h P.ph e)
      ((P.ph.route (oth e.1)).getD (e.2 + 1) h) (oth e.1) Q.chain Q.ph :=
    nextT_spec hG h2 (hOld.ok hbig) he.new
  have hQbig (hm : 2 ≤ Q.ph.U.card) :=
    hQ.big (show 2 ≤ (nextU P.ph e).card by simpa only [hQ.hU] using hm)
  have hbU : b ∈ nextU P.ph e := by
    refine Finset.mem_sdiff.mpr ⟨he.bpart, ?_⟩
    intro hbConf
    obtain ⟨t, ht, _, htb⟩ := (mem_take_getD (h := h)).mp (tokenConfMem.mp hbConf).1
    exact he.safe t ht htb
  have hcard : (nextU P.ph e).card ≤ (P.ph.part (oth e.1)).card := by
    apply Finset.card_le_card
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  have hdown : (nextU P.ph e).card ≤ P.ph.U.card := by
    refine hcard.trans (Finset.card_le_card ?_)
    rw [U_oth P.ph (oth e.1)]
    intro x hx
    exact Finset.mem_union.mpr (Or.inl hx)
  have hsmall (hc : P.chain = true) (hd : Q.chain = true) :
      (nextU P.ph e).card ≤ 1 := by
    obtain ⟨o, ho, hsingle⟩ := hOld.chainPart hbig hc
    change decide (P.last = some e.1) = true at hd
    have hl : P.last = some e.1 := of_decide_eq_true hd
    have heo : oth o = e.1 := Option.some.inj (ho.symm.trans hl)
    have hwalker : oth e.1 = o := by
      rw [← heo, MobilityMatters.Papers.BlackHoleRingTwoAgents.oth_oth]
    calc
      _ ≤ (P.ph.part (oth e.1)).card := hcard
      _ = 1 := by rw [hwalker, hsingle, Finset.card_singleton]
  have hQInv : PhOKT G h b Q (HG.length + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hQ.hU] using hbU
    · rw [hQ.hU]
      refine tokenHalvingStep (c := P.chain) (d := Q.chain) hOld.halving hdown ?_ hsmall
      intro hc
      have hh := hOld.half hbig hc (oth e.1)
      omega
    · exact fun hm => (hQbig hm).1
    · intro hm hc i
      rw [hQ.hU]
      exact (hQbig hm).2.2.2.1 hc i
    · intro hm hc
      refine ⟨oth e.1, ?_, ?_⟩
      · change some e.1 = some (oth (oth e.1))
        rw [MobilityMatters.Papers.BlackHoleRingTwoAgents.oth_oth]
      · rw [hQ.hy]
        exact (hQbig hm).2.2.1 hc
    · intro hk
      omega
    · intro _
      refine ⟨?_, e.1, rfl, ?_⟩
      · rw [hQ.hy, hQ.hU]
        exact tokenNewMem he.new
      · intro hm
        rw [hQ.hy]
        exact (hQbig hm).2.1
  have hlen : (HG ++ [e]).length = HG.length + 1 := by simp
  intro k hk
  by_cases hle : k ≤ HG.length
  · have hPk : PkT G h (HG ++ [e]) k = PkT G h HG k := by
      unfold PkT
      rw [tokenTakeAppend HG [e] hle]
    rw [hPk]
    refine ⟨(hI k hle).1, ?_⟩
    intro _
    by_cases hlt : k < HG.length
    · simpa only [evAt_append [e] hlt] using (hI k hle).2 hlt
    · have heq : k = HG.length := by omega
      subst k
      simpa [PkT, evAt_snoc] using And.intro hbig he
  · have heq : k = HG.length + 1 := by omega
    subst k
    have hPk : PkT G h (HG ++ [e]) (HG.length + 1) = Q := by
      change pdT G h ((HG ++ [e]).take (HG.length + 1)) =
        nextT G h (pdT G h HG) e
      have htake : (HG ++ [e]).take (HG ++ [e]).length = HG ++ [e] := by
        generalize HG ++ [e] = H
        induction H with
        | nil => rfl
        | cons a H ih => exact congrArg (List.cons a) ih
      rw [← hlen, htake, pdT_snoc]
    rw [hPk]
    refine ⟨hQInv, ?_⟩
    intro hk'
    omega

omit hG h2 in
/-- **At most `2 log₂ n + 2` events.** -/
lemma length_le_log {HG : List (Fin 2 × ℕ)} (hI : PhInvT G h b HG) :
    HG.length ≤ 2 * Nat.log2 (Fintype.card V) + 2 := by
  by_cases hnil : HG.length = 0
  · omega
  let k := HG.length - 1
  have hklen : HG.length = k + 1 := by
    dsimp only [k]
    omega
  have hlt : k < HG.length := by omega
  obtain ⟨hP, hEv⟩ := hI k (Nat.le_of_lt hlt)
  have hcard := (hEv hlt).1
  let a := (k + if (PkT G h HG k).chain then 1 else 0) / 2
  have ha : k / 2 ≤ a := by
    dsimp only [a]
    split <;> omega
  have hp : (2 : ℕ) ^ (k / 2) ≤ Fintype.card V := by
    calc
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
      _ ≤ 2 ^ a * ((PkT G h HG k).ph.U.card - 1) := by
        have hm : 1 ≤ (PkT G h HG k).ph.U.card - 1 := by omega
        simpa using Nat.mul_le_mul_left (2 ^ a) hm
      _ ≤ Fintype.card V - 2 := hP.halving
      _ ≤ Fintype.card V := Nat.sub_le _ _
  have hn : 0 < Fintype.card V := by
    have hp₀ : 0 < (2 : ℕ) ^ (k / 2) := Nat.pow_pos (by decide)
    exact lt_of_lt_of_le hp₀ hp
  have hlog : k / 2 ≤ Nat.log2 (Fintype.card V) := by
    first
    | exact (Nat.le_log2 hn).mpr hp
    | exact (Nat.le_log2 (Nat.ne_of_gt hn)).mpr hp
    | exact Nat.le_log2 hp
    | exact Nat.le_log2_of_pow_le hp
    | simpa using Nat.log2_le_log2 hp
    | simpa only [Nat.log2_two_pow] using Nat.log2_le_log2 hp
    | exact?
  omega

end Spec

end MobilityMatters.Papers.BlackHoleTokensMapPhases
