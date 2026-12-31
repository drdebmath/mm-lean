module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRContract

@[expose] public section

/-!
# GATHERRING on rings under round robin, part 3a: one island (task T3) (12 Nov 2026)

[Navarra2025Oblivious] task T3: the robots occupy one island of `m ≥ 4` consecutive nodes, and
the hole has at least `5` nodes.  Move `m3`: a robot with an empty neighbour steps onto it — the
two ends of the island step out; every other robot stays (`outZ`, `IslandRule`).

With integer offsets from a base node `b₀`, the occupied nodes are exactly `[l, r]` (`IslI`).

* One round (`island_step_*`, `t3_step`): an end robot that was **alone** leaves a hole of size
  `1` behind it — the shape of task T4 (`RingRRContract.Inv`, with `a = 1` or `b = 1`); an end
  robot on a tower extends the island by one node; any other activated robot stays.
* The number of occupied nodes (`occCount`, canonical: the card of the image) never drops, and it
  rises within every `k` rounds unless the configuration has left task T3
  (`t3_window`): the robots on the left end at the start of the window are activated in it, and
  until something has moved the left end is where they are.
* So within `k (n − 4)` rounds the configuration is in the shape of task T4, or one island with a
  hole of exactly `4` nodes (task T2) (`t3_exit`).

As in parts 1 and 2, the rule is any rule with the source's answers at these configurations.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRIsland

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRGather
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRContract

/-! ## 1. One island, on offsets -/

/-- Every offset in `[l, r]`, every node of `[l, r]` occupied. -/
structure IslI {k : ℕ} (D : Fin k → ℤ) (l r : ℤ) : Prop where
  mem : ∀ j, l ≤ D j ∧ D j ≤ r
  cover : ∀ d, l ≤ d → d ≤ r → ∃ j, D j = d

/-- **Move `m3`**, on offsets: the ends step out. -/
def outZ (l r d : ℤ) : ℤ := if d = l then -1 else if d = r then 1 else 0

/-- **The rule answers as GATHERRING at the configurations of task T3.** -/
def IslandRule {n : ℕ} (mv : (ZMod n → ℕ) → Move) : Prop :=
  ∀ (k : ℕ) (c : Fin k → ZMod n) (b₀ : ZMod n) (D : Fin k → ℤ) (l r : ℤ),
    (∀ j, c j = b₀ + (D j : ZMod n)) → IslI D l r → l + 3 ≤ r → r - l + 6 ≤ (n : ℤ) →
    ∀ j o, c j + sign o * (mv (view .none c (c j) o)).delta =
      b₀ + ((D j + outZ l r (D j) : ℤ) : ZMod n)

/-- The configuration has the shape of task T3 around `b₀`: one island `[l, r]` of at least four
nodes, a hole of at least five. -/
def T3 {n k : ℕ} (c : Fin k → ZMod n) (b₀ : ZMod n) (l r : ℤ) : Prop :=
  ∃ D : Fin k → ℤ, (∀ j, c j = b₀ + (D j : ZMod n)) ∧ IslI D l r ∧ l + 3 ≤ r ∧
    r - l + 6 ≤ (n : ℤ)

/-- One island with a hole of exactly four nodes (task T2). -/
def T2h4 {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ (b₀ : ZMod n) (D : Fin k → ℤ) (l r : ℤ), (∀ j, c j = b₀ + (D j : ZMod n)) ∧ IslI D l r ∧
    r - l + 5 = (n : ℤ)

/-- Task T3 is over: the shape of task T4, or one island with a hole of four nodes. -/
def T3Exit {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  (∃ g a b, Inv c g a b) ∨ T2h4 c

theorem update_offsets {n k : ℕ} (c : Fin k → ZMod n) (b₀ : ZMod n) (D : Fin k → ℤ)
    (hD : ∀ i, c i = b₀ + (D i : ZMod n)) (j : Fin k) (x : ℤ) :
    ∀ i, Function.update c j (b₀ + (x : ZMod n)) i = b₀ + (Function.update D j x i : ZMod n) := by
  intro i
  by_cases hi : i = j
  · subst hi; simp
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact hD i

/-! ## 2. One move -/

theorem island_step_left_alone {k : ℕ} (D : Fin k → ℤ) (l r : ℤ) (h : IslI D l r) (hlr : l < r)
    (j : Fin k) (hj : D j = l) (halone : ∀ i, i ≠ j → D i ≠ l) :
    SH (fun i => Function.update D j (l - 1) i - l) 1 (r - l) := by
  refine ⟨le_rfl, by omega, fun i => ?_, fun d hd => ?_⟩
  · by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; left; omega
    · simp only [Function.update_of_ne hi]
      have := h.mem i; have := halone i hi
      right; omega
  · unfold InShape at hd
    rcases hd with hd | hd
    · exact ⟨j, by simp only [Function.update_self]; omega⟩
    · obtain ⟨i, hi⟩ := h.cover (l + d) (by omega) (by omega)
      have hij : i ≠ j := fun hij => by rw [hij, hj] at hi; omega
      exact ⟨i, by simp only [Function.update_of_ne hij]; omega⟩

theorem island_step_right_alone {k : ℕ} (D : Fin k → ℤ) (l r : ℤ) (h : IslI D l r) (hlr : l < r)
    (j : Fin k) (hj : D j = r) (halone : ∀ i, i ≠ j → D i ≠ r) :
    SH (fun i => Function.update D j (r + 1) i - r) (r - l) 1 := by
  refine ⟨by omega, le_rfl, fun i => ?_, fun d hd => ?_⟩
  · by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; right; omega
    · simp only [Function.update_of_ne hi]
      have := h.mem i; have := halone i hi
      left; omega
  · unfold InShape at hd
    rcases hd with hd | hd
    · obtain ⟨i, hi⟩ := h.cover (r + d) (by omega) (by omega)
      have hij : i ≠ j := fun hij => by rw [hij, hj] at hi; omega
      exact ⟨i, by simp only [Function.update_of_ne hij]; omega⟩
    · exact ⟨j, by simp only [Function.update_self]; omega⟩

theorem island_step_left_tower {k : ℕ} (D : Fin k → ℤ) (l r : ℤ) (h : IslI D l r)
    (j : Fin k) (hj : D j = l) (i₀ : Fin k) (hi₀ : i₀ ≠ j) (hli : D i₀ = l) :
    IslI (Function.update D j (l - 1)) (l - 1) r := by
  refine ⟨fun i => ?_, fun d h1 h2 => ?_⟩
  · by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; have := h.mem i; omega
    · simp only [Function.update_of_ne hi]; have := h.mem i; omega
  · by_cases hd : d = l - 1
    · exact ⟨j, by simp [hd]⟩
    · by_cases hd' : d = l
      · exact ⟨i₀, by simp only [Function.update_of_ne hi₀]; omega⟩
      · obtain ⟨i, hi⟩ := h.cover d (by omega) h2
        have hij : i ≠ j := fun hij => by rw [hij, hj] at hi; omega
        exact ⟨i, by simp only [Function.update_of_ne hij]; exact hi⟩

theorem island_step_right_tower {k : ℕ} (D : Fin k → ℤ) (l r : ℤ) (h : IslI D l r)
    (j : Fin k) (hj : D j = r) (i₀ : Fin k) (hi₀ : i₀ ≠ j) (hri : D i₀ = r) :
    IslI (Function.update D j (r + 1)) l (r + 1) := by
  refine ⟨fun i => ?_, fun d h1 h2 => ?_⟩
  · by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; have := h.mem i; omega
    · simp only [Function.update_of_ne hi]; have := h.mem i; omega
  · by_cases hd : d = r + 1
    · exact ⟨j, by simp [hd]⟩
    · by_cases hd' : d = r
      · exact ⟨i₀, by simp only [Function.update_of_ne hi₀]; omega⟩
      · obtain ⟨i, hi⟩ := h.cover d h1 (by omega)
        have hij : i ≠ j := fun hij => by rw [hij, hj] at hi; omega
        exact ⟨i, by simp only [Function.update_of_ne hij]; exact hi⟩

/-! ## 3. The number of occupied nodes -/

/-- The number of occupied nodes. -/
noncomputable def occCount {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) : ℕ :=
  (Finset.univ.image c).card

/-- **The number of occupied nodes of an island `[l, r]` shorter than the ring is `r − l + 1`.** -/
theorem occCount_island {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (b₀ : ZMod n) (D : Fin k → ℤ)
    (l r : ℤ) (hD : ∀ j, c j = b₀ + (D j : ZMod n)) (h : IslI D l r) (hlr : l ≤ r)
    (hn : r - l < (n : ℤ)) : (occCount c : ℤ) = r - l + 1 := by
  have himg : Finset.univ.image c = (Finset.Icc l r).image (fun d : ℤ => b₀ + (d : ZMod n)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨D j, h.mem j, (hD j).symm⟩
    · rintro ⟨d, ⟨h1, h2⟩, rfl⟩
      obtain ⟨j, hj⟩ := h.cover d h1 h2
      exact ⟨j, by rw [hD j, hj]⟩
  unfold occCount
  rw [himg, Finset.card_image_of_injOn, Int.card_Icc]
  · omega
  · intro d hd d' hd' heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hd hd'
    exact off_unique b₀ d d' (-l) r (by omega) (by omega) hd.2 (by omega) hd'.2 heq

theorem island_lt {n : ℕ} (l r : ℤ) (h : r - l + 6 ≤ (n : ℤ)) : r - l < (n : ℤ) := by omega

/-! ## 4. One round in an execution -/

section exec

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active)
  (hI : IslandRule (alg.move w.n))

instance : NeZero w.n := ⟨by have := w.three_le; omega⟩

include hm hI in
/-- **One round of task T3**: the configuration leaves task T3, or it is still one island with no
fewer nodes, and if no more, nothing moved. -/
theorem t3_step (t : ℕ) (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (l r : ℤ)
    (hD : ∀ j, e.pos t j = b₀ + (D j : ZMod w.n)) (hIs : IslI D l r) (hlr : l + 3 ≤ r)
    (hn : r - l + 6 ≤ (w.n : ℤ)) (j : Fin alg.robots) (hj : e.active t = {j}) :
    T3Exit (e.pos (t + 1)) ∨
      (∃ l' r', T3 (e.pos (t + 1)) b₀ l' r' ∧ r' - l' = r - l + 1) ∨
        (e.pos (t + 1) = e.pos t) := by
  have hmove : e.pos (t + 1) j = b₀ + ((D j + outZ l r (D j) : ℤ) : ZMod w.n) := by
    have := e.step_active t j (by rw [hj]; rfl)
    unfold dest at this; rw [hm] at this; rw [this]
    exact hI _ (e.pos t) b₀ D l r hD hIs hlr hn j (e.orient t j)
  have hidle : ∀ i, i ≠ j → e.pos (t + 1) i = e.pos t i := fun i hi =>
    e.step_idle t i (by rw [hj]; exact hi)
  have hnew : ∀ x : ℤ, e.pos (t + 1) j = b₀ + (x : ZMod w.n) →
      ∀ i, e.pos (t + 1) i = b₀ + (Function.update D j x i : ZMod w.n) := fun x hx i => by
    by_cases hi : i = j
    · subst hi; rw [hx]; simp
    · rw [hidle i hi, Function.update_of_ne hi]; exact hD i
  have hmj := hIs.mem j
  by_cases hL : D j = l
  · have hx : e.pos (t + 1) j = b₀ + ((l - 1 : ℤ) : ZMod w.n) := by
      rw [hmove, hL]; unfold outZ; rw [if_pos rfl, show l + -1 = l - 1 by ring]
    by_cases halone : ∀ i, i ≠ j → D i ≠ l
    · left; left
      refine ⟨b₀ + (l : ZMod w.n), 1, r - l, _, fun i => ?_,
        island_step_left_alone D l r hIs (by omega) j hL halone, by omega⟩
      rw [hnew (l - 1) hx i]; push_cast; ring
    · push Not at halone
      obtain ⟨i₀, hi₀, hli⟩ := halone
      have hIs' := island_step_left_tower D l r hIs j hL i₀ hi₀ hli
      by_cases h5 : r - (l - 1) + 6 ≤ (w.n : ℤ)
      · right; left
        exact ⟨l - 1, r, ⟨_, hnew (l - 1) hx, hIs', by omega, h5⟩, by omega⟩
      · left; right
        exact ⟨b₀, _, l - 1, r, hnew (l - 1) hx, hIs', by omega⟩
  · by_cases hR : D j = r
    · have hx : e.pos (t + 1) j = b₀ + ((r + 1 : ℤ) : ZMod w.n) := by
        rw [hmove, hR]; unfold outZ; rw [if_neg (by omega), if_pos rfl]
      by_cases halone : ∀ i, i ≠ j → D i ≠ r
      · left; left
        refine ⟨b₀ + (r : ZMod w.n), r - l, 1, _, fun i => ?_,
          island_step_right_alone D l r hIs (by omega) j hR halone, by omega⟩
        rw [hnew (r + 1) hx i]; push_cast; ring
      · push Not at halone
        obtain ⟨i₀, hi₀, hri⟩ := halone
        have hIs' := island_step_right_tower D l r hIs j hR i₀ hi₀ hri
        by_cases h5 : r + 1 - l + 6 ≤ (w.n : ℤ)
        · right; left
          exact ⟨l, r + 1, ⟨_, hnew (r + 1) hx, hIs', by omega, h5⟩, by omega⟩
        · left; right
          exact ⟨b₀, _, l, r + 1, hnew (r + 1) hx, hIs', by omega⟩
    · right; right
      funext i
      by_cases hi : i = j
      · subst hi; rw [hmove, hD i]; unfold outZ; rw [if_neg hL, if_neg hR]; simp
      · exact hidle i hi

include hm hRR hI in
/-- **One window of task T3**: within `k` rounds the configuration leaves task T3, or it is one
island with more nodes. -/
theorem t3_window (t1 : ℕ) (b₀ : ZMod w.n) (l r : ℤ) (h3 : T3 (e.pos t1) b₀ l r) :
    (∃ t, t1 ≤ t ∧ t ≤ t1 + alg.robots ∧ T3Exit (e.pos t)) ∨
      ∃ b₁ l' r', T3 (e.pos (t1 + alg.robots)) b₁ l' r' ∧ r - l < r' - l' := by
  obtain ⟨π, hπ⟩ := hRR
  obtain ⟨D, hD, hIs, hlr, hn⟩ := h3
  obtain ⟨j0, hj0⟩ := hIs.cover l le_rfl (by omega)
  have hk : 0 < alg.robots := Fin.pos j0
  have hact : ∀ t, e.active t = {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩} := fun t => hπ t _ rfl
  obtain ⟨τ, h1, h2, hjτ, -⟩ := rr_window ⟨π, hπ⟩ hk t1 j0
  -- along the window: still task T3 with no fewer nodes, and if no more, nothing moved yet
  let P : ℕ → Prop := fun t => (∃ t', t1 ≤ t' ∧ t' ≤ t ∧ T3Exit (e.pos t')) ∨
    (∃ b₁ D' l' r', (∀ j, e.pos t j = b₁ + (D' j : ZMod w.n)) ∧ IslI D' l' r' ∧ l' + 3 ≤ r' ∧
      r' - l' + 6 ≤ (w.n : ℤ) ∧ r - l < r' - l') ∨ e.pos t = e.pos t1
  have hP : ∀ t, t1 ≤ t → P t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inr (Or.inr rfl)
    | succ t ht ih =>
      rcases ih with ⟨t', a1, a2, a3⟩ | ⟨b₁, D', l', r', hD', hIs', hlr', hn', hgt⟩ | hsame
      · exact Or.inl ⟨t', a1, by omega, a3⟩
      · rcases t3_step e hm hI t b₁ D' l' r' hD' hIs' hlr' hn' _ (hact t) with
          hx | ⟨l'', r'', ⟨D'', hD'', hIs'', hlr'', hn''⟩, hsz⟩ | hst
        · exact Or.inl ⟨t + 1, by omega, le_rfl, hx⟩
        · exact Or.inr (Or.inl ⟨b₁, D'', l'', r'', hD'', hIs'', hlr'', hn'', by omega⟩)
        · exact Or.inr (Or.inl ⟨b₁, D', l', r', fun j => by rw [hst]; exact hD' j, hIs', hlr',
            hn', hgt⟩)
      · rcases t3_step e hm hI t b₀ D l r (by rw [hsame]; exact hD) hIs hlr hn _ (hact t) with
          hx | ⟨l'', r'', ⟨D'', hD'', hIs'', hlr'', hn''⟩, hsz⟩ | hst
        · exact Or.inl ⟨t + 1, by omega, le_rfl, hx⟩
        · exact Or.inr (Or.inl ⟨b₀, D'', l'', r'', hD'', hIs'', hlr'', hn'', by omega⟩)
        · exact Or.inr (Or.inr (hst.trans hsame))
  -- `G t`: task T3 is over by round `t`, or the island has grown
  let G : ℕ → Prop := fun t => (∃ t', t1 ≤ t' ∧ t' ≤ t ∧ T3Exit (e.pos t')) ∨
    (∃ b₁ D' l' r', (∀ j, e.pos t j = b₁ + (D' j : ZMod w.n)) ∧ IslI D' l' r' ∧ l' + 3 ≤ r' ∧
      r' - l' + 6 ≤ (w.n : ℤ) ∧ r - l < r' - l')
  have hGs : ∀ t, t1 ≤ t → G t → G (t + 1) := by
    intro t ht hg
    rcases hg with ⟨t', a1, a2, a3⟩ | ⟨b₁, D', l', r', hD', hIs', hlr', hn', hgt⟩
    · exact Or.inl ⟨t', a1, by omega, a3⟩
    · rcases t3_step e hm hI t b₁ D' l' r' hD' hIs' hlr' hn' _ (hact t) with
        hx | ⟨l'', r'', ⟨D'', hD'', hIs'', hlr'', hn''⟩, hsz⟩ | hst
      · exact Or.inl ⟨t + 1, by omega, le_rfl, hx⟩
      · exact Or.inr ⟨b₁, D'', l'', r'', hD'', hIs'', hlr'', hn'', by omega⟩
      · exact Or.inr ⟨b₁, D', l', r', fun j => by rw [hst]; exact hD' j, hIs', hlr', hn', hgt⟩
  -- the activation of `j0` cannot leave everything in place
  have hτ1 : G (τ + 1) := by
    rcases hP τ h1 with ⟨t', a1, a2, a3⟩ | hgrow | hsame
    · exact Or.inl ⟨t', a1, by omega, a3⟩
    · exact hGs τ h1 (Or.inr hgrow)
    · have hjτ' : e.active τ = {j0} := by
        rw [hact τ] at hjτ ⊢; rw [Set.mem_singleton_iff] at hjτ; rw [← hjτ]
      have hD' : ∀ j, e.pos τ j = b₀ + (D j : ZMod w.n) := by rw [hsame]; exact hD
      rcases t3_step e hm hI τ b₀ D l r hD' hIs hlr hn j0 hjτ' with
        hx | ⟨l'', r'', ⟨D'', hD'', hIs'', hlr'', hn''⟩, hsz⟩ | hst
      · exact Or.inl ⟨τ + 1, by omega, le_rfl, hx⟩
      · exact Or.inr ⟨b₀, D'', l'', r'', hD'', hIs'', hlr'', hn'', by omega⟩
      · exfalso
        have hmove : e.pos (τ + 1) j0 = b₀ + ((l - 1 : ℤ) : ZMod w.n) := by
          have := e.step_active τ j0 (by rw [hjτ']; rfl)
          unfold dest at this; rw [hm] at this; rw [this]
          rw [hI _ (e.pos τ) b₀ D l r hD' hIs hlr hn j0 (e.orient τ j0), hj0]
          unfold outZ; rw [if_pos rfl, show l + -1 = l - 1 by ring]
        have := congrFun hst j0
        rw [hmove, hD', hj0] at this
        have h' := off_unique b₀ (l - 1) l (-(l - 1)) r (by omega) (by omega) (by omega)
          (by omega) (by omega) this
        omega
  have hGend : ∀ t, τ + 1 ≤ t → G t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hτ1
    | succ t ht ih => exact hGs t (by omega) ih
  rcases hGend (t1 + alg.robots) (by omega) with ⟨t', a1, a2, a3⟩ |
      ⟨b₁, D', l', r', hD', hIs', hlr', hn', hgt⟩
  · exact Or.inl ⟨t', a1, a2, a3⟩
  · exact Or.inr ⟨b₁, l', r', ⟨D', hD', hIs', hlr', hn'⟩, hgt⟩

include hm hRR hI in
/-- **Task T3 ends**: from the shape of task T3 at round `t1`, within `k (n − 4)` rounds the
configuration has the shape of task T4 or is one island with a hole of four nodes. -/
theorem t3_exit : ∀ (Φ : ℕ) (t1 : ℕ) (b₀ : ZMod w.n) (l r : ℤ), T3 (e.pos t1) b₀ l r →
    (w.n : ℤ) - 6 - (r - l) ≤ Φ →
    ∃ t, t1 ≤ t ∧ t ≤ t1 + alg.robots * (Φ + 1) ∧ T3Exit (e.pos t) := by
  intro Φ
  induction Φ with
  | zero =>
    intro t1 b₀ l r h3 hΦ
    rcases t3_window e hm hRR hI t1 b₀ l r h3 with ⟨t, a1, a2, a3⟩ | ⟨b₁, l', r', ⟨D', -, -, -, hn'⟩, hgt⟩
    · exact ⟨t, a1, by omega, a3⟩
    · omega
  | succ Φ ih =>
    intro t1 b₀ l r h3 hΦ
    rcases t3_window e hm hRR hI t1 b₀ l r h3 with ⟨t, a1, a2, a3⟩ | ⟨b₁, l', r', h3', hgt⟩
    · exact ⟨t, a1, by rw [Nat.mul_succ]; omega, a3⟩
    · obtain ⟨t, a1, a2, a3⟩ := ih (t1 + alg.robots) b₁ l' r' h3' (by push_cast at hΦ; omega)
      exact ⟨t, by omega, by rw [Nat.mul_succ]; omega, a3⟩

end exec

#print axioms t3_exit

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRIsland
