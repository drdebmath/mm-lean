module

public import MobilityMatters.Assemble.GraphRobots.RingRandomized
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section
/-!
# At most three probabilistic robots fail on every ring of at least 9 nodes

Lemma file of `ring-randomized-ssync`, shared by `Rows/RingRandomizedSsyncLower.lean` and
`Rows/RingRandomizedSsync/Part2.lean` (hub task #6391); moved unchanged from the former, whose module
docstring has the declared deviations and the outline of the proof.

| Source | Lean | Status |
|---|---|---|
| [Devismes2013Probabilistic] RR-6838, Corollary 2, p. 15, for each ring of `n ≥ 9` nodes and `1 ≤ k ≤ 3` robots | `RingRandomizedSsyncLower.three_robots_fail` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.Rows.RingRandomizedSsyncLower

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.RingRandomized

/-! ## Coins -/

/-- The bits of one activation have the law `bitLaw`. -/
theorem coins_eval (k : ℕ) (j : ℕ × Fin k) {E : Set Bits} (hE : MeasurableSet E) :
    coins k ((fun ω : Coins k => ω j) ⁻¹' E) = bitLaw E :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ × Fin k => bitLaw) j).measure_preimage
    hE.nullMeasurableSet

/-- Events of different activations are independent. -/
theorem coins_inter (k : ℕ) (s : Finset (ℕ × Fin k)) (E : ℕ × Fin k → Set Bits)
    (hE : ∀ j, MeasurableSet (E j)) :
    coins k (⋂ j ∈ s, (fun ω : Coins k => ω j) ⁻¹' E j) = ∏ j ∈ s, bitLaw (E j) := by
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ × Fin k => bitLaw)
    (X := fun _ => id) (fun _ => measurable_id)
  have h := hind.measure_inter_preimage_eq_mul s (sets := E) (fun j _ => hE j)
  refine h.trans (Finset.prod_congr rfl fun j _ => ?_)
  exact coins_eval k j (hE j)

/-- An event of positive probability occurs in infinitely many even rounds, almost surely. -/
theorem ae_recurs (k : ℕ) (i : Fin k) {E : Set Bits} (hE : MeasurableSet E) (h0 : bitLaw E ≠ 0) :
    ∀ᵐ ω ∂(coins k), ∀ T : ℕ, ∃ t ≥ T, ω (2 * t, i) ∈ E := by
  rw [ae_all_iff]
  intro T
  rw [ae_iff]
  have hq : bitLaw Eᶜ < 1 :=
    lt_of_le_of_ne prob_le_one (fun h => h0 ((prob_compl_eq_one_iff hE).mp h))
  have hbound : ∀ m : ℕ,
      coins k {ω | ¬ ∃ t ≥ T, ω (2 * t, i) ∈ E} ≤ (bitLaw Eᶜ) ^ m := by
    intro m
    let s : Finset (ℕ × Fin k) := (Finset.range m).image fun d => (2 * (T + d), i)
    have hcard : s.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        simp only [Prod.mk.injEq] at h; omega), Finset.card_range]
    calc coins k {ω | ¬ ∃ t ≥ T, ω (2 * t, i) ∈ E}
        ≤ coins k (⋂ j ∈ s, (fun ω : Coins k => ω j) ⁻¹' Eᶜ) := by
          apply measure_mono
          intro ω hω
          simp only [Set.mem_iInter]
          intro j hj
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hj
          exact fun hmem => hω ⟨T + d, by omega, hmem⟩
      _ = (bitLaw Eᶜ) ^ m := by
          rw [coins_inter k s (fun _ => Eᶜ) (fun _ => hE.compl), Finset.prod_const, hcard]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) hbound)
    bot_le

/-- A set of outer measure 1 meets a measurable set of positive measure in an almost sure event. -/
theorem exists_good {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S A : Set Ω} {G : Ω → Prop} (hS : μ S = 1) (hA : MeasurableSet A) (h0 : μ A ≠ 0)
    (hG : ∀ᵐ ω ∂μ, G ω) : ∃ ω, ω ∈ S ∧ ω ∈ A ∧ G ω := by
  by_contra hne
  have hsub : S ⊆ Aᶜ ∪ {ω | ¬ G ω} := by
    intro ω hω
    by_cases hg : G ω
    · exact Or.inl fun ha => hne ⟨ω, hω, ha, hg⟩
    · exact Or.inr hg
  have h1 : (1 : ℝ≥0∞) ≤ μ Aᶜ := by
    calc (1 : ℝ≥0∞) = μ S := hS.symm
      _ ≤ μ (Aᶜ ∪ {ω | ¬ G ω}) := measure_mono hsub
      _ ≤ μ Aᶜ + μ {ω | ¬ G ω} := measure_union_le _ _
      _ = μ Aᶜ := by rw [ae_iff.mp hG, add_zero]
  exact h0 ((prob_compl_eq_one_iff hA).mp (le_antisymm prob_le_one h1))

/-! ## Steps of positive probability -/

/-- The bits for which robot `i`, activated in `c` with orientation `o`, does `s`. -/
def ev (p : RandRingProgram) (n : ℕ) (c : Placement n p.robots) (o : Bool) (i : Fin p.robots)
    (s : RingStep) : Set Bits :=
  {b | p.compute n (view c o i) b = s}

/-- An outcome is a measurable event. -/
theorem measurableSet_ev (p : RandRingProgram) (n : ℕ) (c : Placement n p.robots) (o : Bool)
    (i : Fin p.robots) (s : RingStep) : MeasurableSet (ev p n c o i s) :=
  p.measurableSet_compute n _ s

/-- One activated robot takes `c` to `d` with positive probability. -/
def Step (p : RandRingProgram) (n : ℕ) (c d : Placement n p.robots) : Prop :=
  ∃ i o s, bitLaw (ev p n c o i s) ≠ 0 ∧ d = Function.update c i (moveBy n o (c i) s)

/-- A **terminal** configuration: every robot moves with probability 0. -/
def Terminal (p : RandRingProgram) (n : ℕ) (c : Placement n p.robots) : Prop :=
  ∀ i o s, s ≠ .stay → bitLaw (ev p n c o i s) = 0

/-- `m` steps of positive probability lead from `c` to a terminal configuration. -/
def Reach (p : RandRingProgram) (n : ℕ) : ℕ → Placement n p.robots → Prop
  | 0, c => Terminal p n c
  | m + 1, c => ∃ d, Step p n c d ∧ Reach p n m d

/-- Almost surely, no outcome of probability 0 ever occurs. -/
theorem ae_possible (p : RandRingProgram) (n : ℕ) [NeZero n] :
    ∀ᵐ ω ∂(coins p.robots), ∀ s c o i t, ω (t, i) ∈ ev p n c o i s →
      bitLaw (ev p n c o i s) ≠ 0 := by
  have h : ∀ s, ∀ᵐ ω ∂(coins p.robots), ∀ c o i, ∀ t : ℕ, ω (t, i) ∈ ev p n c o i s →
      bitLaw (ev p n c o i s) ≠ 0 := by
    intro s
    simp only [ae_all_iff]
    intro c o i t
    by_cases h0 : bitLaw (ev p n c o i s) = 0
    · have hz := (coins_eval p.robots (t, i) (measurableSet_ev p n c o i s)).trans h0
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with ω hω hmem
      exact absurd hmem hω
    · exact Eventually.of_forall fun _ _ => h0
  filter_upwards [h .stay, h .forward, h .backward] with ω h1 h2 h3 s
  cases s
  · exact h1
  · exact h2
  · exact h3

/-- Almost surely, every outcome of positive probability occurs in infinitely many even rounds. -/
theorem ae_recurs_all (p : RandRingProgram) (n : ℕ) [NeZero n] :
    ∀ᵐ ω ∂(coins p.robots), ∀ s c o i, bitLaw (ev p n c o i s) ≠ 0 →
      ∀ T : ℕ, ∃ t ≥ T, ω (2 * t, i) ∈ ev p n c o i s := by
  have h : ∀ s, ∀ᵐ ω ∂(coins p.robots), ∀ c o i, bitLaw (ev p n c o i s) ≠ 0 →
      ∀ T : ℕ, ∃ t ≥ T, ω (2 * t, i) ∈ ev p n c o i s := by
    intro s
    rw [ae_all_iff]; intro c
    rw [ae_all_iff]; intro o
    rw [ae_all_iff]; intro i
    by_cases h0 : bitLaw (ev p n c o i s) = 0
    · exact Eventually.of_forall fun _ hne => absurd h0 hne
    · filter_upwards [ae_recurs p.robots i (measurableSet_ev p n c o i s) h0] with ω hω _
      exact hω
  filter_upwards [h .stay, h .forward, h .backward] with ω h1 h2 h3 s
  cases s
  · exact h1
  · exact h2
  · exact h3

/-- A round that activates one robot changes the position of this robot only. -/
theorem round_single (p : RandRingProgram) (n : ℕ) (i : Fin p.robots) (o : Fin p.robots → Bool)
    (b : Fin p.robots → Bits) (c : Placement n p.robots) :
    RingRandomized.round p n {i} o b c =
      Function.update c i (moveBy n (o i) (c i) (p.compute n (view c (o i) i) (b i))) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [RingRandomized.round]
  · simp [RingRandomized.round, h]

/-- A robot that does not stay changes its node. -/
theorem moveBy_ne {n : ℕ} (hn : 1 < n) (o : Bool) (x : ZMod n) {s : RingStep} (hs : s ≠ .stay) :
    moveBy n o x s ≠ x := by
  have : Fact (1 < n) := ⟨hn⟩
  have hone : (1 : ZMod n) ≠ 0 := one_ne_zero
  cases s <;> cases o <;> simp_all [moveBy, ringSign]

/-- The probability-1 condition of `Solves` for one start. -/
def SolvesFrom (p : RandRingProgram) (n : ℕ) (c₀ : Placement n p.robots) : Prop :=
  ∀ σ : Strategy n p.robots,
    coins p.robots {ω | IsSSync (sched p n σ c₀ ω) → Explores (pos p n σ c₀ ω)} = 1

/-- **Some sequence of steps ends**: from a start that is solved, steps of positive probability lead
to a terminal configuration. -/
theorem exists_reach (p : RandRingProgram) {n : ℕ} (hn : 1 < n) (hk : 0 < p.robots)
    (c₀ : Placement n p.robots) (hsol : SolvesFrom p n c₀) : ∃ m, Reach p n m c₀ := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hmover : ∀ c : Placement n p.robots, ∃ x : Fin p.robots × Bool,
      ¬ Terminal p n c → ∃ s, s ≠ .stay ∧ bitLaw (ev p n c x.2 x.1 s) ≠ 0 := by
    intro c
    by_cases h : Terminal p n c
    · exact ⟨(⟨0, hk⟩, true), fun h' => absurd h h'⟩
    · unfold Terminal at h
      push Not at h
      obtain ⟨i, o, s, hs, h0⟩ := h
      exact ⟨(i, o), fun _ => ⟨s, hs, h0⟩⟩
  choose mv hmv using hmover
  let who : ℕ → Placement n p.robots → Fin p.robots := fun t c =>
    if t % 2 = 0 then (mv c).1 else ⟨(t / 2) % p.robots, Nat.mod_lt _ hk⟩
  let σ : Strategy n p.robots := ⟨fun t c _ => {who t c}, fun _ c _ _ => (mv c).2⟩
  obtain ⟨ω, hω, -, hposs, hrec⟩ := exists_good (hsol σ) MeasurableSet.univ (by simp)
    ((ae_possible p n).and (ae_recurs_all p n))
  have hfair : IsSSync (sched p n σ c₀ ω) := by
    refine ⟨fun t => Set.singleton_nonempty _, fun a t => ⟨2 * (p.robots * t + a) + 1, ?_, ?_⟩⟩
    · have : t ≤ p.robots * t := Nat.le_mul_of_pos_left t hk
      omega
    · show a = who (2 * (p.robots * t + a) + 1) _
      have h1 : (2 * (p.robots * t + (a : ℕ)) + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * (p.robots * t + (a : ℕ)) + 1) / 2 = p.robots * t + a := by omega
      refine Eq.trans ?_ (ite_eq_right h1).symm
      apply Fin.ext
      show (a : ℕ) = (2 * (p.robots * t + (a : ℕ)) + 1) / 2 % p.robots
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  obtain ⟨-, T, hT⟩ := hω hfair
  have hnext : ∀ t, pos p n σ c₀ ω (t + 1) =
      Function.update (pos p n σ c₀ ω t) (who t (pos p n σ c₀ ω t))
        (moveBy n (mv (pos p n σ c₀ ω t)).2 (pos p n σ c₀ ω t (who t (pos p n σ c₀ ω t)))
          (p.compute n (view (pos p n σ c₀ ω t) (mv (pos p n σ c₀ ω t)).2
            (who t (pos p n σ c₀ ω t))) (ω (t, who t (pos p n σ c₀ ω t))))) := by
    intro t
    exact round_single p n _ _ _ _
  have hstep : ∀ t, Step p n (pos p n σ c₀ ω t) (pos p n σ c₀ ω (t + 1)) := fun t =>
    ⟨_, _, _, hposs _ _ _ _ t rfl, hnext t⟩
  have hterm : Terminal p n (pos p n σ c₀ ω T) := by
    by_contra hnt
    obtain ⟨s, hs, h0⟩ := hmv _ hnt
    obtain ⟨t, ht, hmem⟩ := hrec s _ _ _ h0 T
    have hc : pos p n σ c₀ ω (2 * t) = pos p n σ c₀ ω T := hT _ (by omega)
    have h1 := hnext (2 * t)
    rw [hT (2 * t + 1) (by omega), hc] at h1
    have hw : who (2 * t) (pos p n σ c₀ ω T) = (mv (pos p n σ c₀ ω T)).1 := by
      simp [who]
    rw [hw] at h1
    have h2 := congrFun h1 (mv (pos p n σ c₀ ω T)).1
    rw [Function.update_self] at h2
    have h3 : p.compute n (view (pos p n σ c₀ ω T) (mv (pos p n σ c₀ ω T)).2
        (mv (pos p n σ c₀ ω T)).1) (ω (2 * t, (mv (pos p n σ c₀ ω T)).1)) = s := hmem
    rw [h3] at h2
    exact moveBy_ne hn _ _ hs h2.symm
  have hback : ∀ d ≤ T, Reach p n d (pos p n σ c₀ ω (T - d)) := by
    intro d
    induction d with
    | zero => intro _; exact hterm
    | succ d ih =>
      intro hd
      refine ⟨_, hstep (T - (d + 1)), ?_⟩
      rw [show T - (d + 1) + 1 = T - d by omega]
      exact ih (by omega)
  have h := hback T le_rfl
  rw [Nat.sub_self] at h
  exact ⟨T, h⟩

/-- **Every sequence that ends visits all nodes**: the adversary follows it with positive
probability, and in a terminal configuration it activates everybody. -/
theorem path_visits (p : RandRingProgram) {n : ℕ} [NeZero n] (hk : 0 < p.robots)
    (f : ℕ → Placement n p.robots) (hsol : SolvesFrom p n (f 0)) (m : ℕ)
    (hstep : ∀ t < m, Step p n (f t) (f (t + 1))) (hterm : Terminal p n (f m)) (v : ZMod n) :
    ∃ t ≤ m, ∃ i, f t i = v := by
  classical
  have hex : ∀ t, ∃ (i : Fin p.robots) (o : Bool) (s : RingStep), t < m →
      bitLaw (ev p n (f t) o i s) ≠ 0 ∧
        f (t + 1) = Function.update (f t) i (moveBy n o (f t i) s) := by
    intro t
    by_cases ht : t < m
    · obtain ⟨i, o, s, h⟩ := hstep t ht
      exact ⟨i, o, s, fun _ => h⟩
    · exact ⟨⟨0, hk⟩, true, .stay, fun h => absurd h ht⟩
  choose i o s his using hex
  let σ : Strategy n p.robots :=
    ⟨fun t _ _ => if t < m then {i t} else Set.univ, fun t _ _ _ => o t⟩
  let E : ℕ × Fin p.robots → Set Bits := fun j => ev p n (f j.1) (o j.1) (i j.1) (s j.1)
  let J : Finset (ℕ × Fin p.robots) := (Finset.range m).image fun t => (t, i t)
  have hE : ∀ j, MeasurableSet (E j) := fun j => measurableSet_ev p n _ _ _ _
  have hA0 : coins p.robots (⋂ j ∈ J, (fun ω : Coins p.robots => ω j) ⁻¹' E j) ≠ 0 := by
    rw [coins_inter p.robots J E hE, Finset.prod_ne_zero_iff]
    intro j hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    exact (his t (Finset.mem_range.mp ht)).1
  have hAm : MeasurableSet (⋂ j ∈ J, (fun ω : Coins p.robots => ω j) ⁻¹' E j) :=
    Finset.measurableSet_biInter J fun j _ => (hE j).preimage (measurable_pi_apply j)
  obtain ⟨ω, hω, hA, hposs⟩ := exists_good (hsol σ) hAm hA0 (ae_possible p n)
  have hAt : ∀ t < m, p.compute n (view (f t) (o t) (i t)) (ω (t, i t)) = s t := by
    intro t ht
    simp only [Set.mem_iInter] at hA
    exact hA (t, i t) (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩)
  have hfair : IsSSync (sched p n σ (f 0) ω) := by
    refine ⟨fun t => ?_, fun a t => ⟨t + m, by omega, ?_⟩⟩
    · show (if t < m then ({i t} : Set (Fin p.robots)) else Set.univ).Nonempty
      split_ifs
      · exact Set.singleton_nonempty _
      · exact ⟨⟨0, hk⟩, Set.mem_univ _⟩
    · show a ∈ (if t + m < m then ({i (t + m)} : Set (Fin p.robots)) else Set.univ)
      rw [ite_eq_right (by omega)]
      exact Set.mem_univ a
  have hrun : ∀ t ≤ m, pos p n σ (f 0) ω t = f t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hs : sched p n σ (f 0) ω t = {i t} := ite_eq_left (show t < m by omega)
      rw [pos_succ, hs, ih (by omega), round_single]
      show Function.update (f t) (i t) (moveBy n (o t) (f t (i t))
        (p.compute n (view (f t) (o t) (i t)) (ω (t, i t)))) = f (t + 1)
      rw [hAt t (by omega)]
      exact (his t (by omega)).2.symm
  have hrest : ∀ d, pos p n σ (f 0) ω (m + d) = f m := by
    intro d
    induction d with
    | zero => exact hrun m le_rfl
    | succ d ih =>
      rw [← add_assoc, pos_succ, ih]
      funext j
      have hstay : ∀ b : Bool, p.compute n (view (f m) b j) (ω (m + d, j)) = .stay := by
        intro b
        by_contra hne
        exact hposs _ (f m) b j (m + d) rfl (hterm j b _ hne)
      simp only [RingRandomized.round, hstay, moveBy, ite_self]
  obtain ⟨t, j, hj⟩ := (hω hfair).1 v
  rcases le_total t m with ht | ht
  · exact ⟨t, ht, j, by rw [← hrun t ht]; exact hj⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact ⟨m, le_rfl, j, by rw [← hrest d]; exact hj⟩

/-! ## Indistinguishable configurations -/

/-- `c'` is `c` after a rotation or reflection of the ring and a renaming of the robots
(the paper's "undistinguable", p. 6). -/
def Sim {n k : ℕ} (c c' : Placement n k) : Prop :=
  ∃ (e : Bool) (a : ZMod n) (π : Equiv.Perm (Fin k)), ∀ i, c' i = ringSign n e * c (π i) + a

/-- An orientation is its own inverse. -/
theorem sign_sq (n : ℕ) (e : Bool) : ringSign n e * ringSign n e = 1 := by
  cases e <;> simp [ringSign]

/-- The product of two orientations. -/
theorem sign_beq (n : ℕ) (e o : Bool) : ringSign n (e == o) = ringSign n e * ringSign n o := by
  cases e <;> cases o <;> simp [ringSign]

/-- Indistinguishability is symmetric. -/
theorem Sim.symm {n k : ℕ} {c c' : Placement n k} (h : Sim c c') : Sim c' c := by
  obtain ⟨e, a, π, h⟩ := h
  refine ⟨e, -(ringSign n e * a), π.symm, fun i => ?_⟩
  rw [h, Equiv.apply_symm_apply]
  linear_combination (-c i) * sign_sq n e

/-- Corresponding robots have the same view, in corresponding orientations. -/
theorem view_sim {n k : ℕ} {c c' : Placement n k} {e : Bool} {a : ZMod n}
    {π : Equiv.Perm (Fin k)} (h : ∀ i, c' i = ringSign n e * c (π i) + a) (o : Bool) (i : Fin k) :
    view c' o i = view c (e == o) (π i) := by
  funext x
  unfold view ringCount
  refine Finset.card_equiv π fun j => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, sign_beq]
  have hs := sign_sq n e
  constructor
  · intro hx
    linear_combination ringSign n e * hx + (c (π i) - c (π j)) * hs
  · intro hx
    linear_combination ringSign n e * hx + ringSign n o * x * hs

/-- Terminal configurations are preserved. -/
theorem Terminal.sim {p : RandRingProgram} {n : ℕ} {c c' : Placement n p.robots}
    (h : Sim c c') (ht : Terminal p n c) : Terminal p n c' := by
  obtain ⟨e, a, π, h⟩ := h
  intro i o s hs
  unfold ev
  rw [view_sim h o i]
  exact ht (π i) (e == o) s hs

/-- Steps are preserved. -/
theorem Step.sim {p : RandRingProgram} {n : ℕ} {c c' d : Placement n p.robots}
    (h : Sim c c') (hst : Step p n c d) : ∃ d', Step p n c' d' ∧ Sim d d' := by
  obtain ⟨e, a, π, h⟩ := h
  obtain ⟨i, o, s, h0, rfl⟩ := hst
  have hee : (e == (e == o)) = o := by cases e <;> cases o <;> rfl
  refine ⟨_, ⟨π.symm i, (e == o), s, ?_, rfl⟩, e, a, π, fun j => ?_⟩
  · unfold ev
    rw [view_sim h, hee, Equiv.apply_symm_apply]
    exact h0
  · by_cases hj : j = π.symm i
    · subst hj
      rw [Function.update_self, Equiv.apply_symm_apply, Function.update_self, h,
        Equiv.apply_symm_apply]
      cases s <;> simp only [moveBy, sign_beq] <;> ring
    · have hj' : π j ≠ i := fun hx => hj (by rw [← hx, Equiv.symm_apply_apply])
      rw [Function.update_of_ne hj, Function.update_of_ne hj', h]

/-- Sequences of steps to a terminal configuration are preserved. -/
theorem Reach.sim {p : RandRingProgram} {n : ℕ} : ∀ {m : ℕ} {c c' : Placement n p.robots},
    Sim c c' → Reach p n m c → Reach p n m c'
  | 0, _, _, h, hr => Terminal.sim h hr
  | _ + 1, _, _, h, ⟨_, hst, hr⟩ => by
    obtain ⟨d', hst', hd⟩ := hst.sim h
    exact ⟨d', hst', Reach.sim hd hr⟩

/-- The configuration with robots 0 and 1 on node 0 and robot 2 on node `d`. -/
def canon (n k d : ℕ) : Placement n k := fun i => if i.val = 2 then (d : ZMod n) else 0

/-- **At most `⌊n/2⌋ + 1` classes**: a configuration of at most three robots with a tower is, up to
symmetry, a tower with the third robot at a distance `d ≤ n / 2`. -/
theorem tower_canon {n k : ℕ} [NeZero n] (hk : k ≤ 3) (c : Placement n k)
    (hc : ¬ Function.Injective c) : ∃ d < n / 2 + 1, Sim (canon n k d) c := by
  -- three robots, the first two on one node
  have key : ∀ c : Placement n 3, c 0 = c 1 → ∃ d < n / 2 + 1, ∃ e : Bool,
      ∀ i, c i = ringSign n e * canon n 3 d i + c 0 := by
    intro c h01
    have hcast : (((c 2 - c 0).valMinAbs : ℤ) : ZMod n) = c 2 - c 0 := ZMod.coe_valMinAbs _
    refine ⟨(c 2 - c 0).valMinAbs.natAbs,
      Nat.lt_succ_of_le (ZMod.natAbs_valMinAbs_le _), ?_⟩
    rcases Int.natAbs_eq (c 2 - c 0).valMinAbs with h | h
    · refine ⟨true, fun i => ?_⟩
      have h2 : (((c 2 - c 0).valMinAbs.natAbs : ℕ) : ZMod n) = c 2 - c 0 := by
        have h' := congrArg (fun z : ℤ => (z : ZMod n)) h
        simp only [Int.cast_natCast, hcast] at h'
        exact h'.symm
      fin_cases i
      · simp [canon]
      · simp [canon, h01]
      · simp [canon, ringSign, h2]
    · refine ⟨false, fun i => ?_⟩
      have h2 : (((c 2 - c 0).valMinAbs.natAbs : ℕ) : ZMod n) = -(c 2 - c 0) := by
        have h' := congrArg (fun z : ℤ => (z : ZMod n)) h
        simp only [Int.cast_neg, Int.cast_natCast, hcast] at h'
        linear_combination h'
      fin_cases i
      · simp [canon]
      · simp [canon, h01]
      · simp [canon, ringSign, h2]
  have perm : ∀ (c : Placement n 3) (π : Equiv.Perm (Fin 3)), (∀ i, π (π i) = i) →
      c (π 0) = c (π 1) → ∃ d < n / 2 + 1, Sim (canon n 3 d) c := by
    intro c π hπ h
    obtain ⟨d, hd, e, he⟩ := key (fun i => c (π i)) h
    refine ⟨d, hd, e, c (π 0), π, fun i => ?_⟩
    have := he (π i)
    simpa only [hπ] using this
  unfold Function.Injective at hc
  push Not at hc
  obtain ⟨x, y, hxy, hne⟩ := hc
  interval_cases k
  · exact x.elim0
  · exact absurd (Subsingleton.elim x y) hne
  · refine ⟨0, by omega, true, c 0, 1, fun i => ?_⟩
    have h01 : c 0 = c 1 := by
      fin_cases x <;> fin_cases y <;> simp_all
    fin_cases i <;> simp [canon, h01]
  · have h : c 0 = c 1 ∨ c 0 = c 2 ∨ c 1 = c 2 := by
      fin_cases x <;> fin_cases y <;> simp_all
    rcases h with h | h | h
    · exact perm c 1 (fun _ => rfl) h
    · exact perm c (Equiv.swap 1 2) (by decide) h
    · exact perm c (Equiv.swap 0 2) (by decide) h.symm

/-! ## The count -/

/-- A sequence of `m` steps visits at most `k + m` nodes. -/
theorem path_card (p : RandRingProgram) (n : ℕ) (f : ℕ → Placement n p.robots) (m : ℕ)
    (hstep : ∀ t < m, Step p n (f t) (f (t + 1))) :
    ∃ S : Finset (ZMod n), S.card ≤ p.robots + m ∧ ∀ t ≤ m, ∀ i, f t i ∈ S := by
  classical
  induction m with
  | zero =>
    refine ⟨Finset.univ.image (f 0), ?_, fun t ht i => ?_⟩
    · simpa using (Finset.card_image_le (s := Finset.univ) (f := f 0))
    · obtain rfl : t = 0 := by omega
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  | succ m ih =>
    obtain ⟨S, hS, hmem⟩ := ih fun t ht => hstep t (by omega)
    obtain ⟨i, o, s, -, hu⟩ := hstep m (by omega)
    refine ⟨insert (moveBy n o (f m i) s) S, ?_, fun t ht j => ?_⟩
    · have := Finset.card_insert_le (moveBy n o (f m i) s) S
      omega
    · rcases Nat.lt_or_ge m t with h | h
      · obtain rfl : t = m + 1 := by omega
        rw [hu]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact Finset.mem_insert_self _ _
        · rw [Function.update_of_ne hj]
          exact Finset.mem_insert_of_mem (hmem m le_rfl j)
      · exact Finset.mem_insert_of_mem (hmem t h j)

/-- A `Reach` as a sequence of configurations. -/
theorem Reach.path {p : RandRingProgram} {n : ℕ} : ∀ {m : ℕ} {c : Placement n p.robots},
    Reach p n m c → ∃ f : ℕ → Placement n p.robots, f 0 = c ∧
      (∀ t < m, Step p n (f t) (f (t + 1))) ∧ Terminal p n (f m)
  | 0, c, h => ⟨fun _ => c, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _), h⟩
  | m + 1, c, ⟨d, hst, hr⟩ => by
    obtain ⟨f, h0, hs, ht⟩ := hr.path
    refine ⟨fun t => Nat.casesOn t c f, rfl, fun t htm => ?_, ht⟩
    cases t with
    | zero => show Step p n c (f 0); rw [h0]; exact hst
    | succ t => exact hs t (by omega)

/-- Steps in front of a `Reach`. -/
theorem Reach.prepend {p : RandRingProgram} {n : ℕ} (f : ℕ → Placement n p.robots) (r : ℕ) :
    ∀ a : ℕ, (∀ t < a, Step p n (f t) (f (t + 1))) → Reach p n r (f a) → Reach p n (r + a) (f 0)
  | 0, _, h => h
  | a + 1, hs, h =>
    have h' : Reach p n (r + 1) (f a) := ⟨_, hs a (by omega), h⟩
    have := Reach.prepend f (r + 1) a (fun t ht => hs t (by omega)) h'
    by rwa [show r + (a + 1) = r + 1 + a by omega]

/-- **At most three probabilistic robots explore no ring of `n ≥ 9` nodes** with probability 1
([Devismes2013Probabilistic] RR-6838, Theorem 1, Lemma 5 and Corollary 2, pp. 10-15). -/
theorem three_robots_fail (p : RandRingProgram) (hk : 0 < p.robots) (hk3 : p.robots ≤ 3)
    (w : ObliviousRingInstance) (hw : 9 ≤ w.n) : ¬ Solves p w := by
  classical
  intro hsol
  have : NeZero w.n := ⟨by omega⟩
  -- a shortest sequence from a start without towers to a terminal configuration
  have hex : ∃ m, ∃ c : Placement w.n p.robots, Function.Injective c ∧ Reach p w.n m c := by
    let c₀ : Placement w.n p.robots := fun i => ((i : ℕ) : ZMod w.n)
    have hc₀ : Function.Injective c₀ := by
      intro a b hab
      have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hab
      have ha := a.isLt
      have hb := b.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      exact Fin.ext h
    obtain ⟨m, hm⟩ := exists_reach p (by omega) hk c₀ (hsol c₀ hc₀)
    exact ⟨m, c₀, hc₀, hm⟩
  let m := Nat.find hex
  obtain ⟨c, hc, hr⟩ := Nat.find_spec hex
  have hmin : ∀ r < m, ∀ c : Placement w.n p.robots, Function.Injective c → ¬ Reach p w.n r c :=
    fun r hrm c hc h => Nat.find_min hex hrm ⟨c, hc, h⟩
  obtain ⟨f, hf0, hstep, hterm⟩ := hr.path
  change ∀ t < m, _ at hstep
  change Terminal p w.n (f m) at hterm
  have hf0inj : Function.Injective (f 0) := by rw [hf0]; exact hc
  have hsuffix : ∀ d ≤ m, Reach p w.n d (f (m - d)) := by
    intro d
    induction d with
    | zero => intro _; exact hterm
    | succ d ih =>
      intro hd
      refine ⟨_, hstep (m - (d + 1)) (by omega), ?_⟩
      rw [show m - (d + 1) + 1 = m - d by omega]
      exact ih (by omega)
  -- after the start every configuration has a tower
  have htower : ∀ t, ∃ d, 1 ≤ t → t ≤ m → d < w.n / 2 + 1 ∧ Sim (canon w.n p.robots d) (f t) := by
    intro t
    by_cases ht : 1 ≤ t ∧ t ≤ m
    · have hni : ¬ Function.Injective (f t) := by
        intro hi
        have h := hsuffix (m - t) (by omega)
        rw [show m - (m - t) = t by omega] at h
        exact hmin (m - t) (by omega) _ hi h
      obtain ⟨d, hd, hs⟩ := tower_canon hk3 (f t) hni
      exact ⟨d, fun _ _ => ⟨hd, hs⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose D hD using htower
  -- and no two of them are alike
  have hne : ∀ a b, 1 ≤ a → a < b → b ≤ m → D a ≠ D b := by
    intro a b ha hab hb heq
    have h := hsuffix (m - b) (by omega)
    rw [show m - (m - b) = b by omega] at h
    have h1 := h.sim (hD b (by omega) hb).2.symm
    rw [← heq] at h1
    have h2 := h1.sim (hD a ha (by omega)).2
    exact hmin (m - b + a) (by omega) _ hf0inj
      (Reach.prepend f (m - b) a (fun t ht => hstep t (by omega)) h2)
  have hm : m ≤ w.n / 2 + 1 := by
    have h := Finset.card_le_card_of_injOn (s := Finset.Icc 1 m) (t := Finset.range (w.n / 2 + 1)) D
      (fun t ht => by
        have ht' := Finset.mem_Icc.mp ht
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hD t ht'.1 ht'.2).1))
      (fun a ha b hb hab => by
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        rcases lt_trichotomy a b with h | h | h
        · exact absurd hab (hne a b ha'.1 h hb'.2)
        · exact h
        · exact absurd hab.symm (hne b a hb'.1 h ha'.2))
    simpa using h
  -- so too few nodes are visited
  obtain ⟨S, hS, hmem⟩ := path_card p w.n f m hstep
  have huniv : (Finset.univ : Finset (ZMod w.n)) ⊆ S := by
    intro v _
    obtain ⟨t, ht, i, hi⟩ := path_visits p hk f (hsol _ hf0inj) m hstep hterm v
    rw [← hi]
    exact hmem t ht i
  have hcard := Finset.card_le_card huniv
  rw [Finset.card_univ, ZMod.card] at hcard
  omega

end MobilityMatters.Survey.ObliviousExploration.Rows.RingRandomizedSsyncLower
