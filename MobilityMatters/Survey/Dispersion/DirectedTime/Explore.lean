module

public import MobilityMatters.Survey.Dispersion.DirectedTime.Program
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# Many searches at once: the exploration part of a stage (hub task #7297)

`Program.lean` holds the program (OURS, not the algorithm of [Italiano2022Directed] §5).  Here: in rounds
`1 … N` of a stage every group follows the ranked search of `Search.lean`.  The ghost `S q` is the state
of the search named `q`; a search whose group has stopped, or has no robots left, keeps its state.

| statement | Lean name | status |
|---|---|---|
| after settling, every occupied node has exactly one settled robot | `nz_NF` | PROVED |
| round `0` starts at most one search for each node with two robots | `root_round` | PROVED |
| every round makes one step of every search whose group acts | `EX_mvR` | PROVED |
| the state after the `N` rounds | `explore` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.DirectedTime

open MobilityMatters.Assemble.DirectedAgents

section
variable {k n : ℕ} {G : DiGraph n} {lab : Fin k → ℕ}

/-! ## Normal form -/

/-- The clock is common, and a node has at most one settled robot. -/
structure RF (x : Cf k n) (j τ : ℕ) : Prop where
  uniq : ∀ i i', (x i).2.IsS → (x i').2.IsS → (x i).1 = (x i').1 → i = i'
  clk : ∀ i j' τ' r t m mx al, (x i).2 = .U j' τ' r t m mx al → j' = j ∧ τ' = τ

/-- In addition every occupied node has a settled robot. -/
structure NF (y : Cf k n) (j τ : ℕ) : Prop extends RF y j τ where
  res : ∀ i, ∃ i' mk r g, (y i').1 = (y i).1 ∧ (y i').2 = .S mk r g

theorem nz_cases (x : Cf k n) (i : Fin k) : (nz lab x i).2 = (x i).2 ∨
    ((nz lab x i).2 = .S 0 0 (NR.fresh 0) ∧ (∀ i', (x i').1 = (x i).1 → ¬ (x i').2.IsS) ∧
      ∀ i', (x i').1 = (x i).1 → lab i ≤ lab i') := by
  show nrm _ _ = _ ∨ (nrm _ _ = _ ∧ _)
  unfold nrm
  split_ifs with h
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun i' hi' hs => h (Or.inl ⟨_, ⟨i', hi', rfl⟩, hs⟩), fun i' hi' => ?_⟩
    by_contra hlt
    exact h (Or.inr ⟨_, ⟨i', hi', rfl⟩, not_le.1 hlt⟩)

theorem nz_S {x : Cf k n} {i : Fin k} (h : (x i).2.IsS) : nz lab x i = x i := by
  rcases nz_cases (lab := lab) x i with h1 | ⟨-, h1, -⟩
  · exact Prod.ext rfl h1
  · exact absurd h (h1 i rfl)

theorem nz_U {x : Cf k n} {i : Fin k} {j τ r t m mx al}
    (h : (nz lab x i).2 = .U j τ r t m mx al) : (x i).2 = .U j τ r t m mx al := by
  rcases nz_cases (lab := lab) x i with h1 | ⟨h1, -, -⟩
  · rw [← h1]; exact h
  · rw [h1] at h; cases h

theorem nz_NF (hl : Function.Injective lab) {x : Cf k n} {j τ : ℕ} (h : RF x j τ) :
    NF (nz lab x) j τ := by
  classical
  have key : ∀ i, (nz lab x i).2.IsS → (x i).2.IsS ∨ ((∀ i', (x i').1 = (x i).1 → ¬ (x i').2.IsS) ∧
      ∀ i', (x i').1 = (x i).1 → lab i ≤ lab i') := by
    intro i hi
    rcases nz_cases (lab := lab) x i with h1 | ⟨-, h1, h2⟩
    · rw [h1] at hi; exact Or.inl hi
    · exact Or.inr ⟨h1, h2⟩
  refine ⟨⟨fun i i' hi hi' hp => ?_, fun i j' τ' r t m mx al hi => h.clk i _ _ _ _ _ _ _ (nz_U hi)⟩,
    fun i => ?_⟩
  · have hp' : (x i).1 = (x i').1 := hp
    rcases key i hi with h1 | ⟨h1, h2⟩ <;> rcases key i' hi' with h3 | ⟨h3, h4⟩
    · exact h.uniq i i' h1 h3 hp'
    · exact absurd h1 (h3 i hp')
    · exact absurd h3 (h1 i' hp'.symm)
    · exact hl (le_antisymm (h2 i' hp'.symm) (h4 i hp'))
  · by_cases hs : ∃ i', (x i').1 = (x i).1 ∧ (x i').2.IsS
    · obtain ⟨i', h1, h2⟩ := hs
      have h3 := nz_S (lab := lab) h2
      obtain ⟨mk, r, g, h2⟩ := h2
      exact ⟨i', mk, r, g, h1, by rw [h3]; exact h2⟩
    · obtain ⟨i', h1, h2⟩ := Finset.exists_min_image
        (Finset.univ.filter fun i' => (x i').1 = (x i).1) lab ⟨i, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      refine ⟨i', 0, 0, NR.fresh 0, h1, ?_⟩
      show nrm _ _ = _
      unfold nrm
      rw [ite_eq_right]
      rintro (⟨_, ⟨a, ha, rfl⟩, hq⟩ | ⟨_, ⟨a, ha, rfl⟩, hq⟩)
      · exact hs ⟨a, ha.trans h1, hq⟩
      · exact absurd (h2 a (ha.trans h1)) (not_le.2 hq)

/-! ## The rule read on a configuration in normal form -/

variable {y : Cf k n} {j τ : ℕ}

theorem pick_res (h : NF y j τ) {i₀ : Fin k} {mk r : ℕ} {g : NR} (h0 : (y i₀).2 = .S mk r g)
    {v : Fin n} (hv : (y i₀).1 = v) : pick (ResP (PP lab y v)) = some (lab i₀, mk, r, g) := by
  refine pick_eq ⟨i₀, hv, by rw [h0]⟩ ?_
  rintro ⟨l, mk', r', g'⟩ ⟨i', hi', he⟩
  have h1 := congrArg Prod.fst he
  have h2 : St.S mk' r' g' = (y i').2 := congrArg Prod.snd he
  have : i' = i₀ := h.uniq _ _ ⟨_, _, _, h2.symm⟩ ⟨_, _, _, h0⟩ (hi'.trans hv.symm)
  subst this
  rw [h0] at h2
  injection h2 with e1 e2 e3
  subst e1 e2 e3
  have h1' : l = lab i' := h1
  rw [h1']

theorem pick_clk (h : NF y j τ) {i : Fin k} (hi : ¬ (y i).2.IsS) {v : Fin n} (hv : (y i).1 = v) :
    pick (ClkP (PP lab y v)) = some (j, τ) := by
  have hall : ∀ c, ClkP (PP lab y v) c → c = (j, τ) := by
    rintro ⟨a, b⟩ ⟨l, r, t, m, mx, al, i', -, he⟩
    have h2 : St.U a b r t m mx al = (y i').2 := congrArg Prod.snd he
    obtain ⟨h3, h4⟩ := h.clk _ _ _ _ _ _ _ _ h2.symm
    rw [h3, h4]
  rcases (y i).2.isS_or with hs | ⟨a, b, r, t, m, mx, al, hs⟩
  · exact absurd hs hi
  · have hc : ClkP (PP lab y v) (a, b) := ⟨lab i, r, t, m, mx, al, i, hv, by rw [hs]⟩
    rw [hall _ hc] at hc
    exact pick_eq hc hall

theorem alP_iff {v : Fin n} {a : ℕ × ℕ × ℕ} : AlP (PP lab y v) a ↔
    ∃ i j' τ' mx, (y i).1 = v ∧ (y i).2 = .U j' τ' a.1 a.2.1 a.2.2 mx true := by
  constructor
  · rintro ⟨l, j', τ', mx, i, hi, he⟩
    exact ⟨i, j', τ', mx, hi, (congrArg Prod.snd he).symm⟩
  · rintro ⟨i, j', τ', mx, hi, he⟩
    exact ⟨lab i, j', τ', mx, i, hi, by rw [he]⟩

theorem mvR_S (h : NF y j τ) {i i₁ : Fin k} {mk r : ℕ} {g : NR} (hi : (y i).2 = .S mk r g)
    (h1 : (y i₁).1 = (y i).1) (hU : ¬ (y i₁).2.IsS) : mvR G lab y i =
      ((y i).1, actS (G.deg (y i).1) (PP lab y (y i).1) (lab i) j τ mk r g) := by
  unfold mvR
  rw [hi]
  simp only [act, pick_clk (lab := lab) h hU h1]
  rfl

theorem mvR_S' {i : Fin k} (hi : (y i).2.IsS)
    (h1 : ∀ i₁, (y i₁).1 = (y i).1 → (y i₁).2.IsS) : mvR G lab y i = y i := by
  have hc : pick (ClkP (PP lab y (y i).1)) = none := by
    refine pick_none ?_
    rintro c ⟨l, r, t, m, mx, al, i', hi', he⟩
    have h2 : St.U c.1 c.2 r t m mx al = (y i').2 := congrArg Prod.snd he
    have h3 := h1 i' hi'
    rw [← h2] at h3
    exact St.not_isS_U h3
  obtain ⟨mk, r, g, hs⟩ := hi
  unfold mvR
  rw [hs]
  simp only [act, hc]
  exact Prod.ext rfl hs.symm

theorem mvR_U (h : NF y j τ) {i i₀ : Fin k} {r t m mx : ℕ} {al : Bool} {mk r₀ : ℕ} {g : NR}
    (hi : (y i).2 = .U j τ r t m mx al) (h1 : (y i₀).1 = (y i).1) (h0 : (y i₀).2 = .S mk r₀ g) :
    mvR G lab y i =
      (moveBy G (y i).1 (actU (G.deg (y i).1) (PP lab y (y i).1) j τ r t m mx al (lab i₀) mk r₀ g).2,
        (actU (G.deg (y i).1) (PP lab y (y i).1) j τ r t m mx al (lab i₀) mk r₀ g).1) := by
  unfold mvR
  rw [hi]
  simp only [act, pick_res (lab := lab) h h0 h1]

theorem actS_isS (d : ℕ) (P : Set (ℕ × St)) (l j τ mk r : ℕ) (g : NR) :
    (actS d P l j τ mk r g).IsS := by
  cases hq : pick (Mv mk j r P) <;> simp only [actS, hq] <;> split_ifs <;> exact ⟨_, _, _, rfl⟩

theorem actU_U (d : ℕ) (P : Set (ℕ × St)) (j τ r t m mx : ℕ) (al : Bool) (l₀ mk r₀ : ℕ) (g : NR) :
    ∃ r' t' m' mx' al', (actU d P j τ r t m mx al l₀ mk r₀ g).1 =
      .U (tick j τ).1 (tick j τ).2 r' t' m' mx' al' := by
  have hN := NN_pos j
  have h1 : τ ≤ NN j → tick j τ = (j, τ + 1) := fun h => by
    unfold tick; rw [ite_eq_left (by omega)]
  unfold actU
  split_ifs with a1 a2 a3 a4
  · rw [h1 (by omega)]; subst a1; exact ⟨_, _, _, _, _, rfl⟩
  · rw [h1 a2]; exact ⟨_, _, _, _, _, rfl⟩
  · rw [h1 a2]; exact ⟨_, _, _, _, _, rfl⟩
  · rw [h1 a2]; exact ⟨_, _, _, _, _, rfl⟩
  all_goals exact ⟨_, _, _, _, _, rfl⟩

/-- Settled robots stay settled and do not move. -/
theorem mvR_settled (h : NF y j τ) {i : Fin k} (hi : (y i).2.IsS) :
    (mvR G lab y i).1 = (y i).1 ∧ (mvR G lab y i).2.IsS := by
  by_cases h1 : ∀ i₁, (y i₁).1 = (y i).1 → (y i₁).2.IsS
  · rw [mvR_S' hi h1]; exact ⟨rfl, hi⟩
  · push Not at h1
    obtain ⟨i₁, h1, h2⟩ := h1
    obtain ⟨mk, r, g, hs⟩ := hi
    rw [mvR_S h hs h1 h2]
    exact ⟨rfl, actS_isS _ _ _ _ _ _ _ _⟩

/-- Unsettled robots stay unsettled, and their clocks tick. -/
theorem mvR_unsettled (h : NF y j τ) {i : Fin k} (hi : ¬ (y i).2.IsS) :
    ∃ r t m mx al, (mvR G lab y i).2 = .U (tick j τ).1 (tick j τ).2 r t m mx al := by
  rcases (y i).2.isS_or with hs | ⟨a, b, r, t, m, mx, al, hs⟩
  · exact absurd hs hi
  · obtain ⟨rfl, rfl⟩ := h.clk _ _ _ _ _ _ _ _ hs
    obtain ⟨i₀, mk, r₀, g, h1, h0⟩ := h.res i
    rw [mvR_U h hs h1 h0]
    exact actU_U _ _ _ _ _ _ _ _ _ _ _ _ _

theorem mvR_isS (h : NF y j τ) {i : Fin k} (hi : (mvR G lab y i).2.IsS) : (y i).2.IsS := by
  by_contra hs
  obtain ⟨r, t, m, mx, al, h1⟩ := mvR_unsettled (G := G) (lab := lab) h hs
  rw [h1] at hi
  exact St.not_isS_U hi

theorem mvR_RF (h : NF y j τ) : RF (mvR G lab y) (tick j τ).1 (tick j τ).2 := by
  refine ⟨fun i i' hi hi' hp => ?_, fun i j' τ' r t m mx al hi => ?_⟩
  · have h1 := mvR_isS h hi
    have h2 := mvR_isS h hi'
    rw [(mvR_settled h h1).1, (mvR_settled h h2).1] at hp
    exact h.uniq i i' h1 h2 hp
  · have h1 : ¬ (y i).2.IsS := fun hs => by
      have := (mvR_settled (G := G) (lab := lab) h hs).2
      rw [hi] at this; exact St.not_isS_U this
    obtain ⟨r', t', m', mx', al', h2⟩ := mvR_unsettled (G := G) (lab := lab) h h1
    rw [hi] at h2
    injection h2 with e1 e2
    exact ⟨e1, e2⟩

/-! ## One step of one search, read at its node -/

theorem stepS_own {S : SS n} (hy : S.y ∈ S.V) (hs : ¬ (arrS S).Stuck G) :
    (stepS G S).V = S.V ∧
    (stepS G S).reg S.y = (gst (G.deg S.y) (S.reg S.y) S.t S.m).1 ∧
    (stepS G S).t = (gst (G.deg S.y) (S.reg S.y) S.t S.m).2.1 ∧
    (stepS G S).m = (gst (G.deg S.y) (S.reg S.y) S.t S.m).2.2.1 ∧
    (stepS G S).y = moveBy G S.y (gst (G.deg S.y) (S.reg S.y) S.t S.m).2.2.2 := by
  classical
  have hr : (arrS S).reg S.y = (S.reg S.y).arr S.m := by simp [arrS]
  by_cases ht : S.AtTop
  · have ht' : (S.reg S.y).pop = false ∧ (S.reg S.y).rk = S.t := ht.2
    by_cases hc : ((S.reg S.y).arr S.m).cur < G.deg S.y
    · have h1 : stepS G S = launchS G (arrS S) := by simp [stepS, hy, ht, hr, hc]
      have h2 : gst (G.deg S.y) (S.reg S.y) S.t S.m = (((S.reg S.y).arr S.m).launch, S.t, S.t,
          some ((S.reg S.y).arr S.m).cur) := by
        unfold gst; rw [ite_eq_left ht', ite_eq_left hc]
      have h3 : (arrS S).y = S.y := rfl
      rw [h1, h2]
      refine ⟨rfl, ?_, rfl, rfl, ?_⟩
      · simp [launchS, h3, hr]
      · show hd G (arrS S).y ((arrS S).reg (arrS S).y).cur = _
        rw [h3, hr]; rfl
    · by_cases hl : ((S.reg S.y).arr S.m).lo < S.t
      · have h1 : stepS G S = popS G (arrS S) := by simp [stepS, hy, ht, hr, hc, hl]
        have h2 : gst (G.deg S.y) (S.reg S.y) S.t S.m = (((S.reg S.y).arr S.m).popd, S.t - 1,
            S.t - 1, some ((S.reg S.y).arr S.m).lop) := by
          unfold gst; rw [ite_eq_left ht', ite_eq_right hc, ite_eq_left hl]
        have h3 : (arrS S).y = S.y := rfl
        rw [h1, h2]
        refine ⟨rfl, ?_, rfl, rfl, ?_⟩
        · simp [popS, h3, hr]
        · show hd G (arrS S).y ((arrS S).reg (arrS S).y).lop = _
          rw [h3, hr]; rfl
      · refine absurd ⟨atTop_arr ht, ?_, ?_, le_rfl⟩ hs
        · show G.deg S.y ≤ ((arrS S).reg S.y).cur
          rw [hr]; exact not_lt.1 hc
        · show S.t ≤ ((arrS S).reg S.y).lo
          rw [hr]; exact not_lt.1 hl
  · have h1 : stepS G S = walkS G S := by simp [stepS, hy, ht]
    have h2 : gst (G.deg S.y) (S.reg S.y) S.t S.m = (S.reg S.y, S.t,
        if (S.reg S.y).pop then S.m else min S.m (S.reg S.y).rk, some (S.reg S.y).nxt) := by
      unfold gst; rw [ite_eq_right fun h => ht ⟨hy, h⟩]
    rw [h1, h2]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem stepS_new {S : SS n} (hy : S.y ∉ S.V) : stepS G S = claimS S := by
  classical
  simp [stepS, hy]

/-- A step changes only the register of the node of the group, and claims only that node. -/
theorem stepS_frame (S : SS n) : (∀ v ∈ S.V, v ∈ (stepS G S).V) ∧
    (∀ v ∈ (stepS G S).V, v = S.y ∨ v ∈ S.V) ∧ ∀ v, v ≠ S.y → (stepS G S).reg v = S.reg v := by
  classical
  by_cases hy : S.y ∈ S.V
  · have hV : (stepS G S).V = S.V := by
      simp only [stepS, hy, not_true_eq_false, ite_false]
      split_ifs <;> rfl
    refine ⟨fun v hv => by rw [hV]; exact hv, fun v hv => by rw [hV] at hv; exact Or.inr hv,
      fun v hv => ?_⟩
    simp only [stepS, hy, not_true_eq_false, ite_false]
    have h3 : (arrS S).y = S.y := rfl
    split_ifs
    · simp [launchS, arrS, Function.update_of_ne hv]
    · simp [popS, arrS, Function.update_of_ne hv]
    · rfl
    · rfl
  · rw [stepS_new hy]
    refine ⟨fun v hv => Finset.mem_insert_of_mem hv, fun v hv => Finset.mem_insert.1 hv,
      fun v hv => ?_⟩
    simp [claimS, Function.update_of_ne hv]

theorem Good.mono {S : SS n} {C C' a : ℕ} (hC : C ≤ C') (h : Good G C S a) : Good G C' S a := by
  obtain ⟨s, e, pi, h1, h2⟩ := h
  exact ⟨s, e, pi, h1, h2.trans (Nat.mul_le_mul_left _ hC)⟩

/-! ## The invariant of the exploration -/

variable (G) in
/-- **The invariant**: `Q` the names of the searches of stage `j`, `S q` the state of the search `q`, and
`a` the number of steps made by every search whose group still searches. -/
structure EX (j : ℕ) (Q : Finset ℕ) (S : ℕ → SS n) (a : ℕ) (x : Cf k n) : Prop where
  inv : ∀ q ∈ Q, ∃ s e pi, Inv G (S q) s e pi
  mark : ∀ i r g, (x i).2 = .S (j + 1) r g → r ∈ Q ∧ (x i).1 ∈ (S r).V ∧ (S r).reg (x i).1 = g
  own : ∀ q ∈ Q, ∀ v ∈ (S q).V, ∃ i, (x i).1 = v ∧ (x i).2 = .S (j + 1) q ((S q).reg v)
  al : ∀ i j' τ' r t m mx, (x i).2 = .U j' τ' r t m mx true → r ∈ Q ∧ (x i).1 = (S r).y ∧
    t = (S r).t ∧ m = (S r).m ∧ Good G ((S r).V.card + 1) (S r) a
  dd : ∀ i j' τ' r t m mx, (x i).2 = .U j' τ' r t m mx false → r ∈ Q ∧ (x i).1 = (S r).y ∧
    ∃ i' r' g, (x i').1 = (x i).1 ∧ (x i').2 = .S (j + 1) r' g ∧ r' ≠ r
  le : ∀ i mk r g, (x i).2 = .S mk r g → mk ≤ j + 1

theorem EX_nz {Q : Finset ℕ} {S : ℕ → SS n} {a : ℕ} {x : Cf k n} (h : EX G j Q S a x) :
    EX G j Q S a (nz lab x) := by
  refine ⟨h.inv, fun i r g hi => ?_, fun q hq v hv => ?_, fun i j' τ' r t m mx hi => ?_,
    fun i j' τ' r t m mx hi => ?_, fun i mk r g hi => ?_⟩
  · rcases nz_cases (lab := lab) x i with h1 | ⟨h1, -⟩
    · rw [h1] at hi; exact h.mark i r g hi
    · rw [h1] at hi; injection hi with e; omega
  · obtain ⟨i, h1, h2⟩ := h.own q hq v hv
    refine ⟨i, h1, ?_⟩
    rw [nz_S ⟨_, _, _, h2⟩]; exact h2
  · exact h.al i j' τ' r t m mx (nz_U hi)
  · obtain ⟨h1, h2, i', r', g, h3, h4, h5⟩ := h.dd i j' τ' r t m mx (nz_U hi)
    exact ⟨h1, h2, i', r', g, h3, by rw [nz_S ⟨_, _, _, h4⟩]; exact h4, h5⟩
  · rcases nz_cases (lab := lab) x i with h1 | ⟨h1, -⟩
    · rw [h1] at hi; exact h.le i mk r g hi
    · rw [h1] at hi; injection hi with e; omega

/-- While a robot is unsettled no search is stuck: it would have claimed all `n ≥ k` nodes. -/
theorem not_stuck (hsc : G.StronglyConnected) (hkn : k ≤ n) (_hy : NF y j τ) {Q : Finset ℕ}
    {S : ℕ → SS n} {a : ℕ} (h : EX G j Q S a y) {i : Fin k} (hi : ¬ (y i).2.IsS) {q : ℕ}
    (hq : q ∈ Q) : ¬ (arrS (S q)).Stuck G := by
  classical
  intro hs
  obtain ⟨s, e, pi, hI⟩ := h.inv q hq
  have ht : (S q).AtTop := by
    obtain ⟨h1, h2, h3⟩ := hs.1
    have hr : (arrS (S q)).reg (S q).y = ((S q).reg (S q).y).arr (S q).m := by simp [arrS]
    have h2' : ((arrS (S q)).reg (S q).y).pop = false := h2
    have h3' : ((arrS (S q)).reg (S q).y).rk = (S q).t := h3
    rw [hr] at h2' h3'
    obtain ⟨a1, -, -, a4, -⟩ := arr_same ((S q).reg (S q).y) (S q).m
    exact ⟨h1, by rw [← a4]; exact h2', by rw [← a1]; exact h3'⟩
  have hall := all_claimed_of_stuck hsc (inv_arr hI ht) hs
  have hex : ∀ v, ∃ i, (y i).1 = v ∧ (y i).2.IsS := fun v => by
    obtain ⟨i, h1, h2⟩ := h.own q hq v (hall v)
    exact ⟨i, h1, _, _, _, h2⟩
  choose f hf1 hf2 using hex
  have hinj : Function.Injective f := fun v v' hv => by rw [← hf1 v, ← hf1 v', hv]
  have hsub : Finset.univ.image f ⊆ Finset.univ.erase i := by
    intro x hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_erase.2 ⟨fun he => hi (he ▸ hf2 v), Finset.mem_univ _⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _)] at h1
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have := i.pos
  omega

/-- The group of the search `q` acts in this round. -/
def Ac (y : Cf k n) (j : ℕ) (S : ℕ → SS n) (q : ℕ) : Prop :=
  ∃ i j' τ' mx, (y i).2 = .U j' τ' q (S q).t (S q).m mx true ∧ (y i).1 = (S q).y ∧
    ∃ i₀ mk r₀ g, (y i₀).1 = (S q).y ∧ (y i₀).2 = .S mk r₀ g ∧ (mk = j + 1 → r₀ = q) ∧
      (mk ≠ j + 1 → ∀ i' a b r t m mx', (y i').1 = (S q).y → (y i').2 = .U a b r t m mx' true → q ≤ r)

section step
variable {Q : Finset ℕ} {S : ℕ → SS n} {a : ℕ}

/-- Two settled robots on one node have the same state. -/
theorem res_eq (hy : NF y j τ) {i i' : Fin k} {mk r mk' r' : ℕ} {g g' : NR}
    (h1 : (y i).2 = .S mk r g) (h2 : (y i').2 = .S mk' r' g') (hp : (y i).1 = (y i').1) :
    i = i' ∧ mk = mk' ∧ r = r' ∧ g = g' := by
  have := hy.uniq i i' ⟨_, _, _, h1⟩ ⟨_, _, _, h2⟩ hp
  subst this
  rw [h1] at h2
  injection h2 with e1 e2 e3
  exact ⟨rfl, e1, e2, e3⟩

theorem mover_of_Ac (hy : NF y j τ) (h : EX G j Q S a y) {q : ℕ} (hA : Ac y j S q) {i₀ : Fin k}
    {mk r₀ : ℕ} {g : NR} (h0 : (y i₀).2 = .S mk r₀ g) (hp : (y i₀).1 = (S q).y) :
    pick (Mv mk j r₀ (PP lab y (S q).y)) = some (q, (S q).t, (S q).m) := by
  obtain ⟨i, j', τ', mx, h1, h2, i₁, mk', r', g', h3, h4, h5, h6⟩ := hA
  obtain ⟨rfl, rfl, rfl, rfl⟩ := res_eq hy h4 h0 (h3.trans hp.symm)
  have hal : AlP (PP lab y (S q).y) (q, (S q).t, (S q).m) := alP_iff.2 ⟨i, j', τ', mx, h2, h1⟩
  refine pick_eq ⟨hal, fun h => (h5 h).symm, fun h b hb => ?_⟩ ?_
  · obtain ⟨i', a', b', mx', h7, h8⟩ := alP_iff.1 hb
    exact h6 h i' _ _ _ _ _ _ h7 h8
  · rintro ⟨q', t', m'⟩ ⟨hb, c1, c2⟩
    obtain ⟨i', a', b', mx', h7, h8⟩ := alP_iff.1 hb
    have hq : q' = q := by
      by_cases hm : mk' = j + 1
      · exact (c1 hm).trans (h5 hm)
      · exact le_antisymm (c2 hm _ hal) (h6 hm i' _ _ _ _ _ _ h7 h8)
    subst hq
    obtain ⟨-, -, e1, e2, -⟩ := h.al _ _ _ _ _ _ _ h8
    have e1' : t' = _ := e1
    have e2' : m' = _ := e2
    rw [e1', e2']

theorem Ac_of_mover (_hy : NF y j τ) (h : EX G j Q S a y) {i₀ : Fin k} {mk r₀ : ℕ} {g : NR}
    (h0 : (y i₀).2 = .S mk r₀ g) {b : ℕ × ℕ × ℕ}
    (hb : pick (Mv mk j r₀ (PP lab y (y i₀).1)) = some b) :
    Ac y j S b.1 ∧ (S b.1).y = (y i₀).1 ∧ b = (b.1, (S b.1).t, (S b.1).m) := by
  obtain ⟨h1, h2, h3⟩ := pick_spec hb
  obtain ⟨i, j', τ', mx, h4, h5⟩ := alP_iff.1 h1
  obtain ⟨-, e0, e1, e2, -⟩ := h.al _ _ _ _ _ _ _ h5
  have e3 : (S b.1).y = (y i₀).1 := e0.symm.trans h4
  refine ⟨⟨i, j', τ', mx, by rw [← e1, ← e2]; exact h5, e0, i₀, mk, r₀, g, e3.symm, h0,
    fun hm => (h2 hm).symm, fun hm i' a' b' r t m mx' h6 h7 => ?_⟩, e3, ?_⟩
  · exact h3 hm (r, t, m) (alP_iff.2 ⟨i', a', b', mx', h6.trans e3, h7⟩)
  · rw [← e1, ← e2]

/-- On a node not claimed in this stage, with a group that still searches, some group acts. -/
theorem exists_Ac (h : EX G j Q S a y) {i₀ : Fin k} {mk r₀ : ℕ} {g : NR}
    (h0 : (y i₀).2 = .S mk r₀ g) (hm : mk ≠ j + 1) {i : Fin k} {a' b' r t m mx : ℕ}
    (hi : (y i).2 = .U a' b' r t m mx true) (hp : (y i).1 = (y i₀).1) :
    ∃ q, Ac y j S q ∧ (S q).y = (y i₀).1 := by
  classical
  let A : Set ℕ := {q | ∃ i a' b' t m mx, (y i).2 = .U a' b' q t m mx true ∧ (y i).1 = (y i₀).1}
  have hne : ∃ q, q ∈ A := ⟨r, i, a', b', t, m, mx, hi, hp⟩
  obtain ⟨i', a1, b1, t1, m1, mx1, h1, h2⟩ := Nat.find_spec hne
  obtain ⟨-, e0, e1, e2, -⟩ := h.al _ _ _ _ _ _ _ h1
  refine ⟨Nat.find hne, ⟨i', a1, b1, mx1, by rw [← e1, ← e2]; exact h1, e0, i₀, mk, r₀, g,
    h2.symm.trans e0, h0, fun h => absurd h hm, fun _ i2 a2 b2 r2 t2 m2 mx2 h3 h4 => ?_⟩,
    e0.symm.trans h2⟩
  exact Nat.find_min' hne ⟨i2, a2, b2, t2, m2, mx2, h4, h3.trans (e0.symm.trans h2)⟩

/-- A claimed node is acted on only by its own search. -/
theorem Ac_claimed (hy : NF y j τ) {q : ℕ} (hA : Ac y j S q) {i₀ : Fin k} {r₀ : ℕ} {g : NR}
    (h0 : (y i₀).2 = .S (j + 1) r₀ g) (hp : (y i₀).1 = (S q).y) : r₀ = q := by
  obtain ⟨-, -, -, -, -, -, i₁, mk', r', g', h3, h4, h5, -⟩ := hA
  obtain ⟨-, rfl, rfl, -⟩ := res_eq hy h4 h0 (h3.trans hp.symm)
  exact h5 rfl

theorem Ac_mem (h : EX G j Q S a y) {q : ℕ} (hA : Ac y j S q) :
    q ∈ Q ∧ Good G ((S q).V.card + 1) (S q) a ∧ ∃ i, ¬ (y i).2.IsS := by
  obtain ⟨i, j', τ', mx, h1, -⟩ := hA
  obtain ⟨e0, -, -, -, e1⟩ := h.al _ _ _ _ _ _ _ h1
  exact ⟨e0, e1, i, by rw [h1]; exact St.not_isS_U⟩

/-- The settled robot of the node on which the search `q` acts. -/
theorem res_step (hy : NF y j τ) (h : EX G j Q S a y) (h1τ : τ ≠ 0) (hτ : τ ≤ NN j) {q : ℕ}
    (hA : Ac y j S q) (hs : ¬ (arrS (S q)).Stuck G) {i₀ : Fin k} (h0 : (y i₀).2.IsS)
    (hp : (y i₀).1 = (S q).y) :
    mvR G lab y i₀ = ((S q).y, .S (j + 1) q ((stepS G (S q)).reg (S q).y)) ∧
      (S q).y ∈ (stepS G (S q)).V := by
  obtain ⟨mk, r₀, g, h0⟩ := h0
  have hmv := mover_of_Ac (lab := lab) hy h hA h0 hp
  obtain ⟨hq, -, -⟩ := Ac_mem h hA
  obtain ⟨i, j', τ', mx, h1, h2, -⟩ := id hA
  rw [mvR_S hy h0 (h2.trans hp.symm) (by rw [h1]; exact St.not_isS_U), hp]
  simp only [actS, hmv, ite_eq_right h1τ, ite_eq_left hτ]
  by_cases hm : mk = j + 1
  · subst hm
    have hr := Ac_claimed hy hA h0 hp
    subst hr
    obtain ⟨-, m1, m2⟩ := h.mark _ _ _ h0
    rw [hp] at m1 m2
    obtain ⟨s1, s2, -⟩ := stepS_own m1 hs
    rw [ite_eq_left rfl, s2, m2, s1]
    exact ⟨rfl, m1⟩
  · have hn : (S q).y ∉ (S q).V := fun hv => by
      obtain ⟨i', e1, e2⟩ := h.own q hq _ hv
      exact hm (res_eq hy h0 e2 (hp.trans e1.symm)).2.1
    rw [ite_eq_right hm, stepS_new hn]
    exact ⟨by simp [claimS], Finset.mem_insert_self _ _⟩

/-- A settled robot on a node where no group acts. -/
theorem res_stay (hy : NF y j τ) (h : EX G j Q S a y) (h1τ : τ ≠ 0) (hτ : τ ≤ NN j) {i₀ : Fin k}
    (h0 : (y i₀).2.IsS) (hn : ∀ q, Ac y j S q → (S q).y ≠ (y i₀).1) : mvR G lab y i₀ = y i₀ := by
  by_cases h1 : ∀ i₁, (y i₁).1 = (y i₀).1 → (y i₁).2.IsS
  · exact mvR_S' h0 h1
  · push Not at h1
    obtain ⟨i₁, h1, h2⟩ := h1
    obtain ⟨mk, r₀, g, h0⟩ := h0
    rw [mvR_S hy h0 h1 h2]
    cases hq : pick (Mv mk j r₀ (PP lab y (y i₀).1)) with
    | none =>
      simp only [actS, hq, ite_eq_right h1τ, ite_eq_left hτ]
      exact Prod.ext rfl h0.symm
    | some b =>
      obtain ⟨e1, e2, -⟩ := Ac_of_mover hy h h0 hq
      exact absurd e2 (hn _ e1)

/-- A robot of a group that acts. -/
theorem rob_step (hy : NF y j τ) (h : EX G j Q S a y) (h1τ : τ ≠ 0) (hτ : τ ≤ NN j) {i : Fin k}
    {r t m mx : ℕ} (hi : (y i).2 = .U j τ r t m mx true) (hA : Ac y j S r)
    (hs : ¬ (arrS (S r)).Stuck G) :
    mvR G lab y i = ((stepS G (S r)).y,
      .U j (τ + 1) r (stepS G (S r)).t (stepS G (S r)).m mx true) := by
  obtain ⟨hq, hv, rfl, rfl, -⟩ := h.al _ _ _ _ _ _ _ hi
  obtain ⟨i₀, mk, r₀, g, h1, h0⟩ := hy.res i
  have hp := h1.trans hv
  have hmv := mover_of_Ac (lab := lab) hy h hA h0 hp
  rw [mvR_U hy hi h1 h0, hv]
  simp only [actU, hmv, ite_eq_right h1τ, ite_eq_left hτ, true_and, ite_true]
  by_cases hm : mk = j + 1
  · subst hm
    have hr := Ac_claimed hy hA h0 hp
    subst hr
    obtain ⟨-, m1, m2⟩ := h.mark _ _ _ h0
    rw [hp] at m1 m2
    obtain ⟨-, -, s3, s4, s5⟩ := stepS_own m1 hs
    rw [ite_eq_left rfl, s3, s4, s5, m2]
  · have hn : (S r).y ∉ (S r).V := fun hv => by
      obtain ⟨i', e1, e2⟩ := h.own r hq _ hv
      exact hm (res_eq hy h0 e2 (hp.trans e1.symm)).2.1
    rw [ite_eq_right hm, stepS_new hn]
    rfl

/-- A robot of a group that does not act stops. -/
theorem rob_stop (hy : NF y j τ) (h : EX G j Q S a y) (h1τ : τ ≠ 0) (hτ : τ ≤ NN j) {i : Fin k}
    {r t m mx : ℕ} {al : Bool} (hi : (y i).2 = .U j τ r t m mx al)
    (hA : al = true → ¬ Ac y j S r) :
    mvR G lab y i = ((y i).1, .U j (τ + 1) r t m mx false) := by
  obtain ⟨i₀, mk, r₀, g, h1, h0⟩ := hy.res i
  rw [mvR_U hy hi h1 h0]
  have hn : ¬ (al = true ∧ pick (Mv mk j r₀ (PP lab y (y i).1)) = some (r, t, m)) := by
    rintro ⟨hal, hq⟩
    rw [← h1] at hq
    exact hA hal (Ac_of_mover hy h h0 hq).1
  simp only [actU, ite_eq_right h1τ, ite_eq_left hτ, ite_eq_right hn]
  rfl

/-- **One round of the exploration** makes one step of every search whose group acts. -/
theorem EX_mvR (hsc : G.StronglyConnected) (hkn : k ≤ n) (hy : NF y j τ) (h : EX G j Q S a y)
    (h1τ : τ ≠ 0) (hτ : τ ≤ NN j) : ∃ S', EX G j Q S' (a + 1) (mvR G lab y) := by
  classical
  let S' : ℕ → SS n := fun q => if Ac y j S q then stepS G (S q) else S q
  have hS1 : ∀ q, Ac y j S q → S' q = stepS G (S q) := fun q hq => ite_eq_left hq
  have hS2 : ∀ q, ¬ Ac y j S q → S' q = S q := fun q hq => ite_eq_right hq
  have hst : ∀ q, Ac y j S q → ¬ (arrS (S q)).Stuck G := fun q hA => by
    obtain ⟨h1, -, i, h2⟩ := Ac_mem h hA
    exact not_stuck hsc hkn hy h h2 h1
  -- a robot whose group does not act, and the search that holds its node afterwards
  have hstop : ∀ i r t m mx, (y i).2 = .U j τ r t m mx true → ¬ Ac y j S r →
      ∃ i' r' g, (mvR G lab y i').1 = (y i).1 ∧ (mvR G lab y i').2 = .S (j + 1) r' g ∧ r' ≠ r := by
    intro i r t m mx hi hA
    obtain ⟨hq, hv, e1, e2, -⟩ := h.al _ _ _ _ _ _ _ hi
    obtain ⟨i₀, mk, r₀, g, h1, h0⟩ := hy.res i
    by_cases hex : ∃ q, Ac y j S q ∧ (S q).y = (y i₀).1
    · obtain ⟨q, hq1, hq2⟩ := hex
      have := (res_step (lab := lab) hy h h1τ hτ hq1 (hst q hq1) ⟨_, _, _, h0⟩ hq2.symm).1
      exact ⟨i₀, q, _, by rw [this]; exact hq2.trans h1, by rw [this],
        fun he => hA (he ▸ hq1)⟩
    · have hm : mk = j + 1 := by
        by_contra hm
        exact hex (exists_Ac h h0 hm hi h1.symm)
      subst hm
      have h3 := res_stay (lab := lab) hy h h1τ hτ ⟨_, _, _, h0⟩ fun q hq1 hq2 => hex ⟨q, hq1, hq2⟩
      refine ⟨i₀, r₀, g, by rw [h3]; exact h1, by rw [h3]; exact h0, fun he => hA ?_⟩
      subst he
      exact ⟨i, j, τ, mx, by rw [← e1, ← e2]; exact hi, hv, i₀, _, _, g, h1.trans hv, h0,
        fun _ => rfl, fun h => absurd rfl h⟩
  refine ⟨S', ⟨fun q hq => ?_, fun i r g hi => ?_, fun q hq v hv => ?_,
    fun i j' τ' r t m mx hi => ?_, fun i j' τ' r t m mx hi => ?_, fun i mk r g hi => ?_⟩⟩
  · by_cases hA : Ac y j S q
    · rw [hS1 q hA]; exact inv_step (h.inv q hq) (hst q hA)
    · rw [hS2 q hA]; exact h.inv q hq
  · have hsi : (y i).2.IsS := mvR_isS hy ⟨_, _, _, hi⟩
    by_cases hex : ∃ q, Ac y j S q ∧ (S q).y = (y i).1
    · obtain ⟨q, hq1, hq2⟩ := hex
      obtain ⟨h1, h2⟩ := res_step (lab := lab) hy h h1τ hτ hq1 (hst q hq1) hsi hq2.symm
      rw [h1] at hi ⊢
      injection hi with _ e1 e2
      subst e1 e2
      rw [hS1 q hq1]
      exact ⟨(Ac_mem h hq1).1, h2, rfl⟩
    · have h3 := res_stay (lab := lab) hy h h1τ hτ hsi fun q hq1 hq2 => hex ⟨q, hq1, hq2⟩
      rw [h3] at hi ⊢
      obtain ⟨h4, h5, h6⟩ := h.mark i r g hi
      refine ⟨h4, ?_⟩
      by_cases hA : Ac y j S r
      · rw [hS1 r hA]
        have hne : (y i).1 ≠ (S r).y := fun he => hex ⟨r, hA, he.symm⟩
        obtain ⟨f1, -, f3⟩ := stepS_frame (G := G) (S r)
        exact ⟨f1 _ h5, by rw [f3 _ hne]; exact h6⟩
      · rw [hS2 r hA]; exact ⟨h5, h6⟩
  · have hold : v ∈ (S q).V → (Ac y j S q → v ≠ (S q).y) →
        ∃ i, (mvR G lab y i).1 = v ∧ (mvR G lab y i).2 = .S (j + 1) q ((S q).reg v) := by
      intro hv hne
      obtain ⟨i, h1, h2⟩ := h.own q hq v hv
      have h3 := res_stay (lab := lab) hy h h1τ hτ ⟨_, _, _, h2⟩ fun q' hq1 hq2 => by
        have := Ac_claimed hy hq1 h2 hq2.symm
        subst this
        exact hne hq1 (h1.symm.trans hq2.symm)
      exact ⟨i, by rw [h3]; exact h1, by rw [h3]; exact h2⟩
    by_cases hA : Ac y j S q
    · rw [hS1 q hA] at hv ⊢
      obtain ⟨-, f2, f3⟩ := stepS_frame (G := G) (S q)
      by_cases hvy : v = (S q).y
      · subst hvy
        obtain ⟨-, -, -, -, -, -, i₀, mk, r₀, g, h3, h4, -⟩ := id hA
        have h5 := (res_step (lab := lab) hy h h1τ hτ hA (hst q hA) ⟨_, _, _, h4⟩ h3).1
        exact ⟨i₀, by rw [h5], by rw [h5]⟩
      · rw [f3 v hvy]
        exact hold ((f2 v hv).resolve_left hvy) fun _ => hvy
    · rw [hS2 q hA] at hv ⊢
      exact hold hv fun h => absurd h hA
  · have hsi : ¬ (y i).2.IsS := fun hs => by
      have := (mvR_settled (G := G) (lab := lab) hy hs).2
      rw [hi] at this; exact St.not_isS_U this
    rcases (y i).2.isS_or with hs | ⟨a1, b1, r1, t1, m1, mx1, al1, hs⟩
    · exact absurd hs hsi
    obtain ⟨rfl, rfl⟩ := hy.clk _ _ _ _ _ _ _ _ hs
    by_cases hA : al1 = true ∧ Ac y a1 S r1
    · obtain ⟨rfl, hA⟩ := hA
      have h1 := rob_step (lab := lab) hy h h1τ hτ hs hA (hst r1 hA)
      rw [h1] at hi ⊢
      injection hi with _ _ e1 e2 e3
      subst e1 e2 e3
      obtain ⟨g1, g2, -⟩ := Ac_mem h hA
      rw [hS1 r1 hA]
      refine ⟨g1, rfl, rfl, rfl, ?_⟩
      have hc := Finset.card_le_card (stepS_frame (G := G) (S r1)).1
      exact steps_step (g2.mono (by omega)) (hst r1 hA) (Nat.lt_succ_self _)
    · have h1 := rob_stop (G := G) (lab := lab) hy h h1τ hτ hs fun h1 h2 => hA ⟨h1, h2⟩
      rw [h1] at hi
      injection hi with _ _ _ _ _ _ e
      cases e
  · have hsi : ¬ (y i).2.IsS := fun hs => by
      have := (mvR_settled (G := G) (lab := lab) hy hs).2
      rw [hi] at this; exact St.not_isS_U this
    rcases (y i).2.isS_or with hs | ⟨a1, b1, r1, t1, m1, mx1, al1, hs⟩
    · exact absurd hs hsi
    obtain ⟨rfl, rfl⟩ := hy.clk _ _ _ _ _ _ _ _ hs
    by_cases hA : al1 = true ∧ Ac y a1 S r1
    · obtain ⟨rfl, hA⟩ := hA
      have h1 := rob_step (lab := lab) hy h h1τ hτ hs hA (hst r1 hA)
      rw [h1] at hi
      injection hi with _ _ _ _ _ _ e
      cases e
    · have h1 := rob_stop (G := G) (lab := lab) hy h h1τ hτ hs fun h1 h2 => hA ⟨h1, h2⟩
      rw [h1] at hi ⊢
      injection hi with _ _ e1
      subst e1
      cases al1 with
      | true =>
        have hA' : ¬ Ac y a1 S r1 := fun h2 => hA ⟨rfl, h2⟩
        obtain ⟨g1, g2, -⟩ := h.al _ _ _ _ _ _ _ hs
        rw [hS2 r1 hA']
        exact ⟨g1, g2, hstop i r1 t1 m1 mx1 hs hA'⟩
      | false =>
        obtain ⟨g1, g2, i', r', g, g3, g4, g5⟩ := h.dd _ _ _ _ _ _ _ hs
        have hA' : ¬ Ac y a1 S r1 := fun h2 => g5 (Ac_claimed hy h2 g4 (g3.trans g2))
        rw [hS2 r1 hA']
        refine ⟨g1, g2, i', r', ?_⟩
        by_cases hex : ∃ q, Ac y a1 S q ∧ (S q).y = (y i').1
        · obtain ⟨q, hq1, hq2⟩ := hex
          have h5 := (res_step (lab := lab) hy h h1τ hτ hq1 (hst q hq1) ⟨_, _, _, g4⟩ hq2.symm).1
          have h6 := Ac_claimed hy hq1 g4 hq2.symm
          subst h6
          exact ⟨_, by rw [h5]; exact hq2.trans g3, by rw [h5], g5⟩
        · have h5 := res_stay (lab := lab) hy h h1τ hτ ⟨_, _, _, g4⟩
            fun q hq1 hq2 => hex ⟨q, hq1, hq2⟩
          exact ⟨g, by rw [h5]; exact g3, by rw [h5]; exact g4, g5⟩
  · have hsi : (y i).2.IsS := mvR_isS hy ⟨_, _, _, hi⟩
    by_cases hex : ∃ q, Ac y j S q ∧ (S q).y = (y i).1
    · obtain ⟨q, hq1, hq2⟩ := hex
      have h1 := (res_step (lab := lab) hy h h1τ hτ hq1 (hst q hq1) hsi hq2.symm).1
      rw [h1] at hi
      injection hi with e
      omega
    · have h3 := res_stay (lab := lab) hy h h1τ hτ hsi fun q hq1 hq2 => hex ⟨q, hq1, hq2⟩
      rw [h3] at hi
      exact h.le i mk r g hi

end step

/-! ## The first round of a stage -/

open Classical in
/-- The nodes with two robots or more. -/
noncomputable def multi (x : Cf k n) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ i i', i ≠ i' ∧ (x i).1 = v ∧ (x i').1 = v

/-- **Round `0`** starts at most one search for each node with two robots. -/
theorem root_round (hl : Function.Injective lab) (hy : NF y j 0) (v₀ : Fin n)
    (hle : ∀ i mk r g, (y i).2 = .S mk r g → mk ≤ j) :
    ∃ Q S, EX G j Q S 0 (mvR G lab y) ∧ Q.card ≤ (multi y).card := by
  classical
  let A : Finset (Fin k) := Finset.univ.filter fun i =>
    (y i).2.IsS ∧ ∃ i₁, (y i₁).1 = (y i).1 ∧ ¬ (y i₁).2.IsS
  let S : ℕ → SS n := fun q => initS (if h : ∃ i, lab i = q then (y h.choose).1 else v₀)
  have hS : ∀ i, S (lab i) = initS (y i).1 := by
    intro i
    have hex : ∃ i', lab i' = lab i := ⟨i, rfl⟩
    show initS (if h : ∃ i', lab i' = lab i then (y h.choose).1 else v₀) = _
    rw [dite_eq_left hex, hl hex.choose_spec]
  have hA : ∀ i, i ∈ A ↔ (y i).2.IsS ∧ ∃ i₁, (y i₁).1 = (y i).1 ∧ ¬ (y i₁).2.IsS := fun i => by
    simp [A]
  have hroot : ∀ i ∈ A, mvR G lab y i = ((y i).1, .S (j + 1) (lab i) (NR.fresh 0)) := by
    intro i hi
    obtain ⟨⟨mk, r, g, h1⟩, i₁, h2, h3⟩ := (hA i).1 hi
    rw [mvR_S hy h1 h2 h3]
    simp [actS]
  have hstay : ∀ i, (y i).2.IsS → i ∉ A → mvR G lab y i = y i := by
    intro i h1 h2
    refine mvR_S' h1 fun i₁ h3 => ?_
    by_contra h4
    exact h2 ((hA i).2 ⟨h1, i₁, h3, h4⟩)
  have hrob : ∀ i, ¬ (y i).2.IsS → ∃ i₀ ∈ A, (y i₀).1 = (y i).1 ∧
      mvR G lab y i = ((y i).1, .U j 1 (lab i₀) 0 0 0 true) := by
    intro i hi
    obtain ⟨i₀, mk, r₀, g, h1, h0⟩ := hy.res i
    rcases (y i).2.isS_or with hs | ⟨a, b, r, t, m, mx, al, hs⟩
    · exact absurd hs hi
    obtain ⟨rfl, rfl⟩ := hy.clk _ _ _ _ _ _ _ _ hs
    refine ⟨i₀, (hA i₀).2 ⟨⟨_, _, _, h0⟩, i, h1.symm, hi⟩, h1, ?_⟩
    rw [mvR_U hy hs h1 h0]
    simp only [actU, ite_true]
    rfl
  have hQ : ∀ i ∈ A, lab i ∈ A.image lab := fun i hi => Finset.mem_image_of_mem _ hi
  refine ⟨A.image lab, S, ⟨fun q hq => ?_, fun i r g hi => ?_, fun q hq v hv => ?_,
    fun i j' τ' r t m mx hi => ?_, fun i j' τ' r t m mx hi => ?_, fun i mk r g hi => ?_⟩, ?_⟩
  · exact ⟨_, _, _, inv_init _⟩
  · have hsi := mvR_isS hy ⟨_, _, _, hi⟩
    by_cases h1 : i ∈ A
    · rw [hroot i h1] at hi ⊢
      injection hi with _ e1 e2
      subst e1 e2
      rw [hS]
      exact ⟨hQ i h1, Finset.mem_singleton_self _, rfl⟩
    · rw [hstay i hsi h1] at hi
      have := hle _ _ _ _ hi
      omega
  · obtain ⟨i, h1, rfl⟩ := Finset.mem_image.1 hq
    rw [hS] at hv ⊢
    have hv' : v = (y i).1 := Finset.mem_singleton.1 hv
    exact ⟨i, by rw [hroot i h1]; exact hv'.symm, by rw [hroot i h1]; rfl⟩
  · have hsi : ¬ (y i).2.IsS := fun hs => by
      have := (mvR_settled (G := G) (lab := lab) hy hs).2
      rw [hi] at this; exact St.not_isS_U this
    obtain ⟨i₀, h1, h2, h3⟩ := hrob i hsi
    rw [h3] at hi ⊢
    injection hi with _ _ e1 e2 e3
    subst e1 e2 e3
    rw [hS]
    exact ⟨hQ i₀ h1, h2.symm, rfl, rfl, good_init _ _⟩
  · have hsi : ¬ (y i).2.IsS := fun hs => by
      have := (mvR_settled (G := G) (lab := lab) hy hs).2
      rw [hi] at this; exact St.not_isS_U this
    obtain ⟨i₀, h1, h2, h3⟩ := hrob i hsi
    rw [h3] at hi
    injection hi with _ _ _ _ _ _ e
    cases e
  · have hsi := mvR_isS hy ⟨_, _, _, hi⟩
    by_cases h1 : i ∈ A
    · rw [hroot i h1] at hi
      injection hi with e; omega
    · rw [hstay i hsi h1] at hi
      have := hle _ _ _ _ hi
      omega
  · refine Finset.card_image_le.trans (Finset.card_le_card_of_injOn (fun i => (y i).1) ?_ ?_)
    · intro i hi
      obtain ⟨h1, i₁, h2, h3⟩ := (hA i).1 hi
      simp only [multi, Finset.coe_filter, Finset.mem_univ, true_and]
      exact ⟨i, i₁, fun he => h3 (he ▸ h1), rfl, h2⟩
    · intro i hi i' hi' he
      exact hy.uniq i i' ((hA i).1 hi).1 ((hA i').1 hi').1 he

/-! ## The whole exploration -/

theorem tick_lt {j τ : ℕ} (h : τ < 4 * NN j) : tick j τ = (j, τ + 1) := ite_eq_left h

theorem explore (hl : Function.Injective lab) (hsc : G.StronglyConnected) (hkn : k ≤ n)
    {Q : Finset ℕ} {S : ℕ → SS n} {x : Cf k n} (hx : RF x j 1) (h : EX G j Q S 0 x) :
    ∀ s ≤ NN j, ∃ S', EX G j Q S' s ((nx G lab)^[s] x) ∧ RF ((nx G lab)^[s] x) j (1 + s)
  | 0, _ => ⟨S, h, hx⟩
  | s + 1, hs => by
    obtain ⟨S', h1, h2⟩ := explore hl hsc hkn hx h s (by omega)
    have h3 := nz_NF (lab := lab) hl h2
    obtain ⟨S'', h4⟩ := EX_mvR (lab := lab) hsc hkn h3 (EX_nz h1) (by omega) (by omega)
    have h5 := mvR_RF (G := G) (lab := lab) h3
    rw [tick_lt (by omega)] at h5
    refine ⟨S'', ?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact h4
    · rw [Function.iterate_succ_apply']; exact h5

end

end MobilityMatters.Survey.Dispersion.DirectedTime

#print axioms MobilityMatters.Survey.Dispersion.DirectedTime.explore
#print axioms MobilityMatters.Survey.Dispersion.DirectedTime.root_round
