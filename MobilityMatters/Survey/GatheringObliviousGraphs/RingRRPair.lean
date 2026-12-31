module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRFull

@[expose] public section

/-!
# GATHERRING on rings under round robin, part 3c-i: two holes of one node (task T1) (12 Nov 2026)

[Navarra2025Oblivious] task T1 with `n − 2` occupied nodes that are not consecutive: two holes of
one node each, the inner one `d` and the outer one (offsets: the islands `[l, d − 1]`,
`[d + 1, r]`, `r − l + 2 = n`; `TO`).

* Move `m1`, case (ii) (`pairZ`, `PairRule`): a robot next to exactly one empty node steps toward
  its occupied neighbour — the ends of the islands of at least two nodes step inward.  One island
  has at least three nodes (unless both have two, on the 6-ring); nobody steps onto its outer end
  (`pair_land_ne_l`, `pair_land_ne_r`), so it empties within `k` rounds.  The first end to empty
  leaves holes of two nodes and one node: the shape of task T4 (`exit_l`, `exit_r`, and, around
  the outer hole, `exit_dl`, `exit_dr`) (`pair_exit`).
* Move `m1`, case (i), on the 6-ring with two islands of two nodes (`twoZ`, `AllTwoRule`): every
  robot steps into its hole; after one round the configuration has two holes of one node with
  islands of one and three nodes, or one hole of one node (part 3b′) (`two2_step`).
* Together (`twoOnes_exit`): from two holes of one node, the shape of task T4 within `3k + 1`
  rounds.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRPair

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRContract
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRIsland
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRSplit
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRFull

/-- Two holes of one node, on offsets. -/
structure TO {k : ℕ} (D : Fin k → ℤ) (l r d : ℤ) : Prop where
  hl : l < d
  hr : d < r
  mem : ∀ j, l ≤ D j ∧ D j ≤ r ∧ D j ≠ d
  cover : ∀ x, l ≤ x → x ≤ r → x ≠ d → ∃ j, D j = x

theorem twoOnes_iff {n k : ℕ} (c : Fin k → ZMod n) : TwoOnes c ↔
    ∃ (b₀ : ZMod n) (D : Fin k → ℤ) (l r d : ℤ), (∀ j, c j = b₀ + (D j : ZMod n)) ∧
      TO D l r d ∧ r - l + 2 = (n : ℤ) :=
  ⟨fun ⟨b₀, D, l, r, d, h1, h2, h3, h4, h5, h6⟩ => ⟨b₀, D, l, r, d, h1, ⟨h2, h3, h5, h6⟩, h4⟩,
   fun ⟨b₀, D, l, r, d, h1, ⟨h2, h3, h5, h6⟩, h4⟩ => ⟨b₀, D, l, r, d, h1, h2, h3, h4, h5, h6⟩⟩

/-- **Move `m1`, case (ii)**, on offsets. -/
def pairZ (l r d x : ℤ) : ℤ :=
  if x = l ∧ l + 1 < d then 1 else if x = d - 1 ∧ l + 1 < d then -1
  else if x = d + 1 ∧ d + 1 < r then 1 else if x = r ∧ d + 1 < r then -1 else 0

/-- **The rule answers as GATHERRING with two holes of one node** (not both islands of two). -/
def PairRule {n : ℕ} (mv : (ZMod n → ℕ) → Move) : Prop :=
  ∀ (k : ℕ) (c : Fin k → ZMod n) (b₀ : ZMod n) (D : Fin k → ℤ) (l r d : ℤ),
    (∀ j, c j = b₀ + (D j : ZMod n)) → TO D l r d → r - l + 2 = (n : ℤ) →
    ¬ (d = l + 2 ∧ r = d + 2) →
    ∀ j o, c j + sign o * (mv (view .none c (c j) o)).delta =
      b₀ + ((D j + pairZ l r d (D j) : ℤ) : ZMod n)

/-- **Move `m1`, case (i)**, on the 6-ring with islands `[l, l + 1]`, `[l + 3, l + 4]`: into the
hole. -/
def twoZ (l x : ℤ) : ℤ := if x = l ∨ x = l + 3 then -1 else 1

def AllTwoRule {n : ℕ} (mv : (ZMod n → ℕ) → Move) : Prop :=
  n = 6 → ∀ (k : ℕ) (c : Fin k → ZMod n) (b₀ : ZMod n) (D : Fin k → ℤ) (l : ℤ),
    (∀ j, c j = b₀ + (D j : ZMod n)) → TO D l (l + 4) (l + 2) →
    ∀ j o, c j + sign o * (mv (view .none c (c j) o)).delta =
      b₀ + ((D j + twoZ l (D j) : ℤ) : ZMod n)

theorem pair_land_ne_l (l r d x : ℤ) (hx : l ≤ x ∧ x ≤ r ∧ x ≠ d) (h3 : l + 3 ≤ d) :
    x + pairZ l r d x ≠ l := by unfold pairZ; split_ifs <;> omega

theorem pair_land_ne_r (l r d x : ℤ) (hx : l ≤ x ∧ x ≤ r ∧ x ≠ d) (h3 : d + 3 ≤ r) :
    x + pairZ l r d x ≠ r := by unfold pairZ; split_ifs <;> omega

theorem pair_range (l r d x : ℤ) (hx : l ≤ x ∧ x ≤ r ∧ x ≠ d) (hl : l < d) (hr : d < r) :
    l ≤ x + pairZ l r d x ∧ x + pairZ l r d x ≤ r ∧ x + pairZ l r d x ≠ d := by
  unfold pairZ; split_ifs <;> omega

/-! ## The four exits -/

section exits

variable {k : ℕ} (D : Fin k → ℤ) (l r d : ℤ) (h : TO D l r d) (j : Fin k)

include h in
theorem exit_l (hj : D j = l) (h2 : l + 1 < d) (halone : ∀ i, i ≠ j → D i ≠ l) :
    SH (fun i => Function.update D j (l + 1) i - d) (d - l - 1) (r - d) := by
  have := h.hl; have := h.hr
  refine ⟨by omega, by omega, fun i => ?_, fun x hx => ?_⟩
  · unfold InShape
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne hi]; have := h.mem i; have := halone i hi; omega
  · unfold InShape at hx
    obtain ⟨i, hi⟩ := h.cover (x + d) (by omega) (by omega) (by omega)
    by_cases hij : i = j
    · subst hij; exact ⟨i, by simp only [Function.update_self]; omega⟩
    · exact ⟨i, by simp only [Function.update_of_ne hij]; omega⟩

include h in
theorem exit_r (hj : D j = r) (h2 : d + 1 < r) (halone : ∀ i, i ≠ j → D i ≠ r) :
    SH (fun i => Function.update D j (r - 1) i - d) (d - l) (r - d - 1) := by
  have := h.hl; have := h.hr
  refine ⟨by omega, by omega, fun i => ?_, fun x hx => ?_⟩
  · unfold InShape
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne hi]; have := h.mem i; have := halone i hi; omega
  · unfold InShape at hx
    obtain ⟨i, hi⟩ := h.cover (x + d) (by omega) (by omega) (by omega)
    by_cases hij : i = j
    · subst hij; exact ⟨i, by simp only [Function.update_self]; omega⟩
    · exact ⟨i, by simp only [Function.update_of_ne hij]; omega⟩

/-- Offsets around the outer hole `r + 1`. -/
def wrapZ (l r d x : ℤ) : ℤ := if d < x then x - (r + 1) else x - (r + 1) + (r - l + 2)

include h in
theorem exit_dl (hj : D j = d - 1) (h2 : l + 1 < d) (halone : ∀ i, i ≠ j → D i ≠ d - 1) :
    SH (fun i => wrapZ l r d (Function.update D j (d - 2) i)) (r - d) (d - l - 1) := by
  have := h.hl; have := h.hr
  refine ⟨by omega, by omega, fun i => ?_, fun x hx => ?_⟩
  · unfold InShape wrapZ
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; split_ifs <;> omega
    · simp only [Function.update_of_ne hi]; have := h.mem i; have := halone i hi
      split_ifs <;> omega
  · unfold InShape at hx
    rcases hx with hx | hx
    · obtain ⟨i, hi⟩ := h.cover (x + r + 1) (by omega) (by omega) (by omega)
      have hij : i ≠ j := fun hij => by subst hij; omega
      exact ⟨i, by simp only [Function.update_of_ne hij]; unfold wrapZ; split_ifs <;> omega⟩
    · by_cases hx' : x = d - l - 1
      · exact ⟨j, by simp only [Function.update_self]; unfold wrapZ; split_ifs <;> omega⟩
      · obtain ⟨i, hi⟩ := h.cover (x + l - 1) (by omega) (by omega) (by omega)
        have hij : i ≠ j := fun hij => by subst hij; omega
        exact ⟨i, by simp only [Function.update_of_ne hij]; unfold wrapZ; split_ifs <;> omega⟩

include h in
theorem exit_dr (hj : D j = d + 1) (h2 : d + 1 < r) (halone : ∀ i, i ≠ j → D i ≠ d + 1) :
    SH (fun i => wrapZ l r d (Function.update D j (d + 2) i)) (r - d - 1) (d - l) := by
  have := h.hl; have := h.hr
  refine ⟨by omega, by omega, fun i => ?_, fun x hx => ?_⟩
  · unfold InShape wrapZ
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; split_ifs <;> omega
    · simp only [Function.update_of_ne hi]; have := h.mem i; have := halone i hi
      split_ifs <;> omega
  · unfold InShape at hx
    rcases hx with hx | hx
    · by_cases hx' : x = d + 1 - r
      · exact ⟨j, by simp only [Function.update_self]; unfold wrapZ; split_ifs <;> omega⟩
      · obtain ⟨i, hi⟩ := h.cover (x + r + 1) (by omega) (by omega) (by omega)
        have hij : i ≠ j := fun hij => by subst hij; omega
        exact ⟨i, by simp only [Function.update_of_ne hij]; unfold wrapZ; split_ifs <;> omega⟩
    · obtain ⟨i, hi⟩ := h.cover (x + l - 1) (by omega) (by omega) (by omega)
      have hij : i ≠ j := fun hij => by subst hij; omega
      exact ⟨i, by simp only [Function.update_of_ne hij]; unfold wrapZ; split_ifs <;> omega⟩

end exits

theorem wrap_pos {n : ℕ} (b₀ : ZMod n) (l r d x : ℤ) (hn : r - l + 2 = (n : ℤ)) :
    b₀ + (x : ZMod n) = (b₀ + ((r + 1 : ℤ) : ZMod n)) + (wrapZ l r d x : ZMod n) := by
  unfold wrapZ
  split_ifs
  · push_cast; ring
  · rw [hn]; push_cast; rw [ZMod.natCast_self]; ring

/-! ## One round, and the exit -/

section exec

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active)
  (hP : PairRule (alg.move w.n))

include hm hP in
theorem pair_step (t : ℕ) (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (l r d : ℤ)
    (hD : ∀ j, e.pos t j = b₀ + (D j : ZMod w.n)) (hT : TO D l r d) (hn : r - l + 2 = (w.n : ℤ))
    (h22 : ¬ (d = l + 2 ∧ r = d + 2)) (j : Fin alg.robots) (hj : e.active t = {j}) :
    ((∃ g a b, Inv (e.pos (t + 1)) g a b) ∨
      ∃ D', (∀ i, e.pos (t + 1) i = b₀ + (D' i : ZMod w.n)) ∧ TO D' l r d) ∧
      e.pos (t + 1) j = b₀ + ((D j + pairZ l r d (D j) : ℤ) : ZMod w.n) := by
  have hmove : e.pos (t + 1) j = b₀ + ((D j + pairZ l r d (D j) : ℤ) : ZMod w.n) := by
    have := e.step_active t j (by rw [hj]; rfl)
    unfold dest at this; rw [hm] at this; rw [this]
    exact hP _ (e.pos t) b₀ D l r d hD hT hn h22 j (e.orient t j)
  refine ⟨?_, hmove⟩
  have hnew : ∀ x : ℤ, x = D j + pairZ l r d (D j) → ∀ i, e.pos (t + 1) i =
      b₀ + (Function.update D j x i : ZMod w.n) := by
    intro x hx i
    by_cases hi : i = j
    · subst hi; rw [hmove, hx]; simp
    · rw [e.step_idle t i (by rw [hj]; exact hi), Function.update_of_ne hi]; exact hD i
  have hmj := hT.mem j
  have hl := hT.hl; have hr := hT.hr
  have hcases : (D j = l ∧ l + 1 < d ∧ pairZ l r d (D j) = 1) ∨
      (D j = d - 1 ∧ l + 1 < d ∧ pairZ l r d (D j) = -1) ∨
      (D j = d + 1 ∧ d + 1 < r ∧ pairZ l r d (D j) = 1) ∨
      (D j = r ∧ d + 1 < r ∧ pairZ l r d (D j) = -1) ∨ pairZ l r d (D j) = 0 := by
    unfold pairZ; split_ifs <;> omega
  by_cases hstay : pairZ l r d (D j) = 0 ∨ ∃ i, i ≠ j ∧ D i = D j
  · right
    refine ⟨_, hnew _ rfl, hT.hl, hT.hr, fun i => ?_, fun x h1 h2 hx => ?_⟩
    · by_cases hi : i = j
      · subst hi; simp only [Function.update_self]; exact pair_range l r d _ hmj hl hr
      · simp only [Function.update_of_ne hi]; exact hT.mem i
    · obtain ⟨i, hi⟩ := hT.cover x h1 h2 hx
      by_cases hij : i = j
      · subst hij
        rcases hstay with h0 | ⟨i₀, hi₀, hd₀⟩
        · exact ⟨i, by simp only [Function.update_self]; rw [h0]; omega⟩
        · exact ⟨i₀, by simp only [Function.update_of_ne hi₀]; omega⟩
      · exact ⟨i, by simp only [Function.update_of_ne hij]; exact hi⟩
  · push Not at hstay
    obtain ⟨hne0, halone⟩ := hstay
    left
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h0
    · refine ⟨b₀ + ((d : ℤ) : ZMod w.n), d - l - 1, r - d, _, fun i => ?_,
        exit_l D l r d hT j h1 h2 (fun i hi => by rw [← h1]; exact halone i hi), by omega⟩
      rw [hnew (l + 1) (by omega) i]; push_cast; ring
    · refine ⟨b₀ + ((r + 1 : ℤ) : ZMod w.n), r - d, d - l - 1, _, fun i => ?_,
        exit_dl D l r d hT j h1 h2 (fun i hi => by rw [← h1]; exact halone i hi), by omega⟩
      rw [hnew (d - 2) (by omega) i]; exact wrap_pos b₀ l r d _ hn
    · refine ⟨b₀ + ((r + 1 : ℤ) : ZMod w.n), r - d - 1, d - l, _, fun i => ?_,
        exit_dr D l r d hT j h1 h2 (fun i hi => by rw [← h1]; exact halone i hi), by omega⟩
      rw [hnew (d + 2) (by omega) i]; exact wrap_pos b₀ l r d _ hn
    · refine ⟨b₀ + ((d : ℤ) : ZMod w.n), d - l, r - d - 1, _, fun i => ?_,
        exit_r D l r d hT j h1 h2 (fun i hi => by rw [← h1]; exact halone i hi), by omega⟩
      rw [hnew (r - 1) (by omega) i]; push_cast; ring
    · exact absurd h0 hne0

include hm hRR hP in
/-- **Two holes of one node, not both islands of two, `n ≥ 6`: the shape of task T4 within `k`
rounds.**  (On the 5-ring the islands have one and two nodes, and the two robots' nodes of the
island of two swap: the start `0, 0, 1, 3` of `RingRRFive`.) -/
theorem pair_exit (t1 : ℕ) (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (l r d : ℤ)
    (hD : ∀ j, e.pos t1 j = b₀ + (D j : ZMod w.n)) (hT : TO D l r d) (hn : r - l + 2 = (w.n : ℤ))
    (h22 : ¬ (d = l + 2 ∧ r = d + 2)) (h6 : 6 ≤ w.n) :
    ∃ t, t1 ≤ t ∧ t ≤ t1 + alg.robots ∧ ∃ g a b, Inv (e.pos t) g a b := by
  obtain ⟨π, hπ⟩ := hRR
  obtain ⟨j0, -⟩ := hT.cover l le_rfl (by have := hT.hl; have := hT.hr; omega)
    (by have := hT.hl; omega)
  have hk : 0 < alg.robots := Fin.pos j0
  have hact : ∀ t, e.active t = {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩} := fun t => hπ t _ rfl
  let Q : ℕ → Prop := fun t => (∃ t', t1 ≤ t' ∧ t' ≤ t ∧ ∃ g a b, Inv (e.pos t') g a b) ∨
    ∃ D', (∀ i, e.pos t i = b₀ + (D' i : ZMod w.n)) ∧ TO D' l r d
  have hQ : ∀ t, t1 ≤ t → Q t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inr ⟨D, hD, hT⟩
    | succ t ht ih =>
      rcases ih with ⟨t', a1, a2, a3⟩ | ⟨D', hD', hT'⟩
      · exact Or.inl ⟨t', a1, by omega, a3⟩
      · rcases (pair_step e hm hP t b₀ D' l r d hD' hT' hn h22 _ (hact t)).1 with hx | hx
        · exact Or.inl ⟨t + 1, by omega, le_rfl, hx⟩
        · exact Or.inr hx
  by_cases hdone : ∃ t', t1 ≤ t' ∧ t' ≤ t1 + alg.robots ∧ ∃ g a b, Inv (e.pos t') g a b
  · exact hdone
  · exfalso
    push Not at hdone
    have hin : ∀ t, t1 ≤ t → t ≤ t1 + alg.robots →
        ∃ D', (∀ i, e.pos t i = b₀ + (D' i : ZMod w.n)) ∧ TO D' l r d := fun t a1 a2 => by
      rcases hQ t a1 with ⟨t', b1, b2, ⟨g, a, b, b3⟩⟩ | h
      · exact absurd b3 (hdone t' b1 (by omega) g a b)
      · exact h
    have hl := hT.hl; have hr := hT.hr
    -- the end of an island of at least three nodes
    obtain ⟨E, hE, hland⟩ : ∃ E : ℤ, (E = l ∨ E = r) ∧
        ∀ x, l ≤ x ∧ x ≤ r ∧ x ≠ d → x + pairZ l r d x ≠ E := by
      by_cases h3 : l + 3 ≤ d
      · exact ⟨l, Or.inl rfl, fun x hx => pair_land_ne_l l r d x hx h3⟩
      · have : (6 : ℤ) ≤ w.n := by exact_mod_cast h6
        exact ⟨r, Or.inr rfl, fun x hx => pair_land_ne_r l r d x hx (by omega)⟩
    have hempty := empties e ⟨π, hπ⟩ hk t1 (b₀ + ((E : ℤ) : ZMod w.n)) (by
      intro t a1 a2 j hj heq
      obtain ⟨D', hD', hT'⟩ := hin t a1 (by omega)
      have hj' : e.active t = {j} := by
        rw [hact t] at hj ⊢; rw [Set.mem_singleton_iff] at hj; rw [hj]
      have hmv := (pair_step e hm hP t b₀ D' l r d hD' hT' hn h22 j hj').2
      rw [hmv] at heq
      have hrg := pair_range l r d _ (hT'.mem j) hl hr
      exact hland _ (hT'.mem j)
        (off_unique b₀ _ _ (-l) r (by omega) (by have := hrg.1; omega) hrg.2.1 (by omega)
          (by omega) heq))
    obtain ⟨D', hD', hT'⟩ := hin (t1 + alg.robots) (by omega) le_rfl
    obtain ⟨j, hj⟩ := hT'.cover E (by omega) (by omega) (by omega)
    exact hempty j (by rw [hD' j, hj])

end exec

#print axioms pair_exit

/-! ## The 6-ring with two islands of two nodes -/

theorem shift6 {n : ℕ} (hn : (n : ℤ) = 6) (b₀ : ZMod n) (x y : ℤ)
    (h : y = x ∨ y = x + 6 ∨ y = x - 6) : b₀ + (x : ZMod n) = b₀ + (y : ZMod n) := by
  have h0 : ((6 : ℤ) : ZMod n) = 0 := by
    rw [← hn]; simp
  rcases h with rfl | rfl | rfl
  · rfl
  · push_cast at h0 ⊢; rw [h0, add_zero]
  · push_cast at h0 ⊢; rw [h0, sub_zero]

theorem twoOnesN_TO {n k : ℕ} {c : Fin k → ZMod n} (h : TwoOnesN c) :
    ∃ (b₀ : ZMod n) (D : Fin k → ℤ) (l r d : ℤ), (∀ j, c j = b₀ + (D j : ZMod n)) ∧
      TO D l r d ∧ r - l + 2 = (n : ℤ) ∧ ¬ (d = l + 2 ∧ r = d + 2) :=
  let ⟨b₀, D, l, r, d, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨b₀, D, l, r, d, h1, ⟨h2, h3, h5, h6⟩, h4, h7⟩

section exec22

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active)

include hm in
/-- **The first move on the 6-ring with two islands of two nodes**: two holes of one node with
islands of one and three nodes, or one hole of one node. -/
theorem two2_step (h6 : w.n = 6) (hA : AllTwoRule (alg.move w.n)) (t : ℕ) (b₀ : ZMod w.n)
    (D : Fin alg.robots → ℤ) (l : ℤ) (hD : ∀ j, e.pos t j = b₀ + (D j : ZMod w.n))
    (hT : TO D l (l + 4) (l + 2)) (j : Fin alg.robots) (hj : e.active t = {j}) :
    TwoOnesN (e.pos (t + 1)) ∨ ∃ (b₁ : ZMod w.n) (D' : Fin alg.robots → ℤ) (l' : ℤ),
      (∀ i, e.pos (t + 1) i = b₁ + (D' i : ZMod w.n)) ∧ IslI D' l' (l' + 4) := by
  have hn6 : (w.n : ℤ) = 6 := by rw [h6]; rfl
  set v := D j + twoZ l (D j) with hv
  have hmove : e.pos (t + 1) j = b₀ + (v : ZMod w.n) := by
    have := e.step_active t j (by rw [hj]; rfl)
    unfold dest at this; rw [hm] at this; rw [this]
    exact hA h6 _ (e.pos t) b₀ D l hD hT j (e.orient t j)
  have hnew : ∀ i, e.pos (t + 1) i = b₀ + (Function.update D j v i : ZMod w.n) := by
    intro i
    by_cases hi : i = j
    · rw [hi, hmove, Function.update_self]
    · rw [e.step_idle t i (by rw [hj]; exact hi), Function.update_of_ne hi]; exact hD i
  have hpos : ∀ N : ℤ → ℤ, (∀ x, N x = x ∨ N x = x + 6 ∨ N x = x - 6) →
      ∀ i, e.pos (t + 1) i = b₀ + ((N (Function.update D j v i) : ℤ) : ZMod w.n) :=
    fun N hN i => by rw [hnew i]; exact shift6 hn6 b₀ _ _ (hN _)
  have hmem0 : ∀ i, D i = l ∨ D i = l + 1 ∨ D i = l + 3 ∨ D i = l + 4 := fun i => by
    have := hT.mem i; omega
  have hcov0 : ∀ y, (y = l ∨ y = l + 1 ∨ y = l + 3 ∨ y = l + 4) → ∃ i, D i = y :=
    fun y hy => hT.cover y (by omega) (by omega) (by omega)
  have hvj : Function.update D j v j = v := Function.update_self _ _ _
  have hvi : ∀ i, i ≠ j → Function.update D j v i = D i := fun i hi => Function.update_of_ne hi _ _
  have hvval : (D j = l ∧ v = l - 1) ∨ (D j = l + 1 ∧ v = l + 2) ∨ (D j = l + 3 ∧ v = l + 2) ∨
      (D j = l + 4 ∧ v = l + 5) := by
    rw [hv]; unfold twoZ; rcases hmem0 j with h | h | h | h <;> rw [h] <;> split_ifs <;> omega
  by_cases halone : ∀ i, i ≠ j → D i ≠ D j
  · left
    rcases hvval with ⟨h, hv'⟩ | ⟨h, hv'⟩ | ⟨h, hv'⟩ | ⟨h, hv'⟩
    · let N : ℤ → ℤ := fun x => if x = l - 1 then l + 5 else x
      refine ⟨b₀, fun i => N (Function.update D j v i), l + 1, l + 5, l + 2,
        hpos N (fun x => by simp only [N]; split_ifs <;> omega), by omega, by omega, by omega,
        fun i => ?_, fun x h1 h2 hx => ?_, by omega⟩
      · by_cases hi : i = j
        · rw [hi]; simp only [N]; rw [hvj, hv']; split_ifs <;> omega
        · simp only [N, hvi i hi]; have := hmem0 i; have := halone i hi; split_ifs <;> omega
      · by_cases hx5 : x = l + 5
        · exact ⟨j, by simp only [N]; rw [hvj, hv']; split_ifs <;> omega⟩
        · obtain ⟨i, hi⟩ := hcov0 x (by omega)
          have hij : i ≠ j := fun hij => by rw [hij, h] at hi; omega
          exact ⟨i, by simp only [N, hvi i hij, hi]; split_ifs <;> omega⟩
    · refine ⟨b₀, Function.update D j v, l, l + 4, l + 1, hnew, by omega, by omega, by omega,
        fun i => ?_, fun x h1 h2 hx => ?_, by omega⟩
      · by_cases hi : i = j
        · rw [hi, hvj, hv']; omega
        · rw [hvi i hi]; have := hmem0 i; have := halone i hi; omega
      · by_cases hx2 : x = l + 2
        · exact ⟨j, by rw [hvj, hv', hx2]⟩
        · obtain ⟨i, hi⟩ := hcov0 x (by omega)
          have hij : i ≠ j := fun hij => by rw [hij, h] at hi; omega
          exact ⟨i, by rw [hvi i hij, hi]⟩
    · refine ⟨b₀, Function.update D j v, l, l + 4, l + 3, hnew, by omega, by omega, by omega,
        fun i => ?_, fun x h1 h2 hx => ?_, by omega⟩
      · by_cases hi : i = j
        · rw [hi, hvj, hv']; omega
        · rw [hvi i hi]; have := hmem0 i; have := halone i hi; omega
      · by_cases hx2 : x = l + 2
        · exact ⟨j, by rw [hvj, hv', hx2]⟩
        · obtain ⟨i, hi⟩ := hcov0 x (by omega)
          have hij : i ≠ j := fun hij => by rw [hij, h] at hi; omega
          exact ⟨i, by rw [hvi i hij, hi]⟩
    · let N : ℤ → ℤ := fun x => if x = l + 5 then l - 1 else x
      refine ⟨b₀, fun i => N (Function.update D j v i), l - 1, l + 3, l + 2,
        hpos N (fun x => by simp only [N]; split_ifs <;> omega), by omega, by omega, by omega,
        fun i => ?_, fun x h1 h2 hx => ?_, by omega⟩
      · by_cases hi : i = j
        · rw [hi]; simp only [N]; rw [hvj, hv']; split_ifs <;> omega
        · simp only [N, hvi i hi]; have := hmem0 i; have := halone i hi; split_ifs <;> omega
      · by_cases hx5 : x = l - 1
        · exact ⟨j, by simp only [N]; rw [hvj, hv']; split_ifs <;> omega⟩
        · obtain ⟨i, hi⟩ := hcov0 x (by omega)
          have hij : i ≠ j := fun hij => by rw [hij, h] at hi; omega
          exact ⟨i, by simp only [N, hvi i hij, hi]; split_ifs <;> omega⟩
  · right
    push Not at halone
    obtain ⟨i₀, hi₀, hd₀⟩ := halone
    rcases hvval with ⟨h, hv'⟩ | ⟨h, hv'⟩ | ⟨h, hv'⟩ | ⟨h, hv'⟩
    · let N : ℤ → ℤ := fun x => if x ≤ l + 1 then x + 6 else x
      refine ⟨b₀, fun i => N (Function.update D j v i), l + 3,
        hpos N (fun x => by simp only [N]; split_ifs <;> omega), ⟨fun i => ?_, fun x h1 h2 => ?_⟩⟩
      · by_cases hi : i = j
        · rw [hi]; simp only [N]; rw [hvj, hv']; split_ifs <;> omega
        · simp only [N, hvi i hi]; have := hmem0 i; split_ifs <;> omega
      · by_cases hx5 : x = l + 5
        · exact ⟨j, by simp only [N]; rw [hvj, hv']; split_ifs <;> omega⟩
        · by_cases hx6 : x = l + 6
          · exact ⟨i₀, by simp only [N, hvi i₀ hi₀, hd₀, h]; split_ifs <;> omega⟩
          · obtain ⟨i, hi⟩ := hcov0 (if x ≤ l + 4 then x else x - 6) (by split_ifs <;> omega)
            have hij : i ≠ j := fun hij => by rw [hij, h] at hi; split_ifs at hi <;> omega
            exact ⟨i, by simp only [N, hvi i hij, hi]; split_ifs <;> omega⟩
    · refine ⟨b₀, Function.update D j v, l, hnew, ⟨fun i => ?_, fun x h1 h2 => ?_⟩⟩
      · by_cases hi : i = j
        · rw [hi, hvj, hv']; omega
        · rw [hvi i hi]; have := hmem0 i; omega
      · by_cases hx2 : x = l + 2
        · exact ⟨j, by rw [hvj, hv', hx2]⟩
        · by_cases hx1 : x = l + 1
          · exact ⟨i₀, by rw [hvi i₀ hi₀, hd₀, h, hx1]⟩
          · obtain ⟨i, hi⟩ := hcov0 x (by omega)
            have hij : i ≠ j := fun hij => by rw [hij, h] at hi; omega
            exact ⟨i, by rw [hvi i hij, hi]⟩
    · refine ⟨b₀, Function.update D j v, l, hnew, ⟨fun i => ?_, fun x h1 h2 => ?_⟩⟩
      · by_cases hi : i = j
        · rw [hi, hvj, hv']; omega
        · rw [hvi i hi]; have := hmem0 i; omega
      · by_cases hx2 : x = l + 2
        · exact ⟨j, by rw [hvj, hv', hx2]⟩
        · by_cases hx3 : x = l + 3
          · exact ⟨i₀, by rw [hvi i₀ hi₀, hd₀, h, hx3]⟩
          · obtain ⟨i, hi⟩ := hcov0 x (by omega)
            have hij : i ≠ j := fun hij => by rw [hij, h] at hi; omega
            exact ⟨i, by rw [hvi i hij, hi]⟩
    · let N : ℤ → ℤ := fun x => if x ≤ l + 1 then x + 6 else x
      refine ⟨b₀, fun i => N (Function.update D j v i), l + 3,
        hpos N (fun x => by simp only [N]; split_ifs <;> omega), ⟨fun i => ?_, fun x h1 h2 => ?_⟩⟩
      · by_cases hi : i = j
        · rw [hi]; simp only [N]; rw [hvj, hv']; split_ifs <;> omega
        · simp only [N, hvi i hi]; have := hmem0 i; split_ifs <;> omega
      · by_cases hx5 : x = l + 5
        · exact ⟨j, by simp only [N]; rw [hvj, hv']; split_ifs <;> omega⟩
        · by_cases hx4 : x = l + 4
          · exact ⟨i₀, by simp only [N, hvi i₀ hi₀, hd₀, h]; split_ifs <;> omega⟩
          · obtain ⟨i, hi⟩ := hcov0 (if x ≤ l + 4 then x else x - 6) (by split_ifs <;> omega)
            have hij : i ≠ j := fun hij => by rw [hij, h] at hi; split_ifs at hi <;> omega
            exact ⟨i, by simp only [N, hvi i hij, hi]; split_ifs <;> omega⟩

include hm hRR in
/-- **Two holes of one node, `n ≥ 6`: the shape of task T4 within `3k + 1` rounds.** -/
theorem twoOnes_exit (h6 : 6 ≤ w.n) (hP : PairRule (alg.move w.n))
    (hA : AllTwoRule (alg.move w.n)) (hS : Hole6Rule (alg.move w.n)) (t1 : ℕ) (b₀ : ZMod w.n)
    (D : Fin alg.robots → ℤ) (l r d : ℤ) (hD : ∀ j, e.pos t1 j = b₀ + (D j : ZMod w.n))
    (hT : TO D l r d) (hn : r - l + 2 = (w.n : ℤ)) :
    ∃ t, t1 ≤ t ∧ t ≤ t1 + 3 * alg.robots + 1 ∧ ∃ g a b, Inv (e.pos t) g a b := by
  by_cases h22 : d = l + 2 ∧ r = d + 2
  · obtain ⟨rfl, rfl⟩ := h22
    have h6' : w.n = 6 := by omega
    obtain ⟨π, hπ⟩ := hRR
    obtain ⟨j0, -⟩ := hT.cover l le_rfl (by omega) (by omega)
    have hk : 0 < alg.robots := Fin.pos j0
    have hj : e.active t1 = {π ⟨t1 % alg.robots, Nat.mod_lt _ hk⟩} := hπ t1 _ rfl
    rcases two2_step e hm h6' hA t1 b₀ D l hD (by simpa [show l + 2 + 2 = l + 4 by ring] using hT)
        _ hj with hN | ⟨b₁, D', l', hD', hIs'⟩
    · obtain ⟨b₂, D₂, l₂, r₂, d₂, h1, h2, h3, h4⟩ := twoOnesN_TO hN
      obtain ⟨t, a1, a2, a3⟩ := pair_exit e hm ⟨π, hπ⟩ hP (t1 + 1) b₂ D₂ l₂ r₂ d₂ h1 h2 h3 h4 h6
      exact ⟨t, by omega, by omega, a3⟩
    · obtain ⟨t', a1, a2, a3⟩ := six_exit e hm ⟨π, hπ⟩ hS h6' (t1 + 1) b₁ D' l' hD' hIs'
      obtain ⟨b₂, D₂, l₂, r₂, d₂, h1, h2, h3, h4⟩ := twoOnesN_TO a3
      obtain ⟨t, b1, b2, b3⟩ := pair_exit e hm ⟨π, hπ⟩ hP t' b₂ D₂ l₂ r₂ d₂ h1 h2 h3 h4 h6
      exact ⟨t, by omega, by omega, b3⟩
  · obtain ⟨t, a1, a2, a3⟩ := pair_exit e hm hRR hP t1 b₀ D l r d hD hT hn h22 h6
    exact ⟨t, a1, by omega, a3⟩

end exec22

#print axioms twoOnes_exit

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRPair
