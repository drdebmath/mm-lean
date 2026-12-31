module

public import MobilityMatters.Formalization.Claims.SymmetricRendezvousSearch.Locations
public import MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsTours
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-!
# Symmetric rendezvous search on `n` locations: the model (hub task #7287)

Hand-written model of `symmetric-rendezvous-search/locations`, the strategies built from independent
rounds, and the formula for their expected meeting time.  Source: [Cembrano2026Asymptotics],
Section 1.1 (pp. 2-3).  The paper of Anderson and Weber (1990) was not available; its strategy and
its claim are taken from the pages of [Cembrano2026Asymptotics] that report them.

**Reading.**  There are `n = m + 1 ≥ 2` locations and `n` is known, so an algorithm gives one
strategy for each `n`.  Each player labels the locations privately, with its own start (its home) as
label `0`; the two labellings are related by a uniform bijection `π` with `π 0 ≠ 0`, because the
players start apart (p. 2, footnote 1).  In each synchronous step a player visits any location.  A
player sees nothing before the meeting, so a mixed strategy is a probability measure on the
sequences `X_0 = 0, X_1, X_2, …` of private labels (p. 2); memory is not bounded.  Both players use
the same strategy with independent private randomness (`law.prod law`).  The meeting time is
`T = inf {t ≥ 1 | X_t = π (Y_t)}` and the measure is its **expectation**, a Lebesgue integral in
`[0, ∞]`; an algorithm solves an instance when the expectation is finite.  In the model, `time` is
the expectation rounded up and `cost` its real value (read them together with `timeBounded`).

**What is not measured.**  `bits = 0`: the memory is not bounded in this variant and not charged.

| Source | Lean | Status |
|---|---|---|
| Section 1.1, pp. 2-3: strategy, `T_n(σ)`, `E[T_n(σ)]`, `R_n` | `Strategy`, `meetTime`, `expectedTime`, `optimalTime` | DEFINED |
| the survey's model and its assumptions | `model_locations`, `model_locations_assumptions` | DEFINED / PROVED |
| the Anderson-Weber strategy with waiting probability `ω`, p. 3 | `andersonWeber` | DEFINED |
| the constants `c` and `θ`, equation (1), p. 3 | `awCoeff`, `awWait` | DEFINED |
| an algorithm that fails | `stayHome_expectedTime` | PROVED |
| the four rows | `LocationsRows.lean` | see there |
-/

namespace MobilityMatters.Survey.SymmetricRendezvousSearch.Locations

open MeasureTheory MobilityMatters.Formalization
open scoped ENNReal BigOperators

/-! ### The model -/

/-- The locations in the private labels of a player: `0` is its home, the others are `1, …, m`. -/
abbrev Label (m : ℕ) : Type := Fin (m + 1)

/-- The locations a player visits at the times `0, 1, 2, …`, in its private labels. -/
abbrev Route (m : ℕ) : Type := ℕ → Label m

/-- **A mixed strategy** for `n = m + 1` locations (p. 2): a probability measure on the routes that
start at home. -/
structure Strategy (m : ℕ) where
  /-- the law of the route -/
  law : Measure (Route m)
  /-- it is a probability measure -/
  prob : IsProbabilityMeasure law
  /-- at time `0` the player is at home -/
  home : ∀ᵐ x ∂law, x 0 = 0

attribute [instance] Strategy.prob

/-- The bijections between the two private labellings: the homes are distinct (p. 2). -/
abbrev Relabelling (m : ℕ) : Type := {π : Equiv.Perm (Label m) // π 0 ≠ 0}

/-- **The meeting time** `inf {t ≥ 1 | X_t = π (Y_t)}` (p. 2); `∞` without a meeting. -/
noncomputable def meetTime {m : ℕ} (π : Equiv.Perm (Label m)) (x y : Route m) : ℝ≥0∞ :=
  ⨅ t : ℕ, ⨅ _ : 1 ≤ t ∧ x t = π (y t), (t : ℝ≥0∞)

/-- The expected meeting time when the labellings are related by `π`. -/
noncomputable def expectedTimeAt {m : ℕ} (π : Equiv.Perm (Label m)) (σ : Strategy m) : ℝ≥0∞ :=
  ∫⁻ p, meetTime π p.1 p.2 ∂(σ.law.prod σ.law)

/-- **The expected meeting time** `E[T_n(σ)]`, over the uniform relabelling and the independent
private randomness of the two players. -/
noncomputable def expectedTime {m : ℕ} (σ : Strategy m) : ℝ≥0∞ :=
  (∑ π : Relabelling m, expectedTimeAt π.1 σ) / (Fintype.card (Relabelling m) : ℝ≥0∞)

/-- The least expected meeting time `R_n`, for `n = m + 1` (p. 2). -/
noncomputable def optimalTime (m : ℕ) : ℝ≥0∞ := ⨅ σ : Strategy m, expectedTime σ

/-- An instance: the number of locations other than the home of a player, at least one. -/
structure LocationsWorld where
  /-- `n - 1` -/
  others : ℕ
  /-- there are at least two locations -/
  pos : 0 < others

/-- **The model of `symmetric-rendezvous-search/locations`**.  The number of locations is known, so
an algorithm gives a strategy for every `n`. -/
noncomputable def model_locations : Model where
  assumptions := [("domain", "locations"), ("memory", "full")]
  World := LocationsWorld
  Algo := (m : ℕ) → Strategy m
  goal a w := expectedTime (a w.others) < ∞
  Solves a w := expectedTime (a w.others) < ∞
  team _ := 2
  size w := w.others + 1
  edges w := (w.others + 1) * w.others / 2
  degree w := w.others
  agents _ := 2
  colours _ := 0
  bits _ _ := 0
  time a w := ⌈(expectedTime (a w.others)).toReal⌉₊
  cost a w := (expectedTime (a w.others)).toReal
  timeBounded a w := expectedTime (a w.others) < ∞

theorem model_locations_assumptions : model_locations.assumptions = Claims.symmetric_rendezvous_search.assumptions_locations := rfl

/-! ### Strategies given by their steps -/

/-- The route that starts at home and then makes the steps `x`. -/
def prependHome {m : ℕ} (x : ℕ → Label m) : Route m
  | 0 => 0
  | t + 1 => x t

theorem measurable_prependHome {m : ℕ} : Measurable (prependHome (m := m)) := by
  refine measurable_pi_iff.mpr fun t => ?_
  cases t with
  | zero => exact measurable_const
  | succ t => exact measurable_pi_apply t

/-- The strategy whose steps after time `0` have the law `ν`. -/
noncomputable def ofSteps {m : ℕ} (ν : Measure (ℕ → Label m)) [IsProbabilityMeasure ν] :
    Strategy m where
  law := ν.map prependHome
  prob := inferInstance
  home := by
    rw [ae_map_iff measurable_prependHome.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    exact Filter.Eventually.of_forall fun x => rfl

/-- No meeting during the first `t` steps. -/
def Miss {m : ℕ} (π : Equiv.Perm (Label m)) (t : ℕ) : Set ((ℕ → Label m) × (ℕ → Label m)) :=
  {p | ∀ s < t, p.1 s ≠ π (p.2 s)}

theorem measurableSet_miss {m : ℕ} (π : Equiv.Perm (Label m)) (t : ℕ) :
    MeasurableSet (Miss π t) := by
  have : Miss π t = ⋂ s, ⋂ _ : s < t,
      (fun p : (ℕ → Label m) × (ℕ → Label m) => (p.1 s, p.2 s)) ⁻¹' {q | q.1 ≠ π q.2} := by
    ext p; simp [Miss]
  rw [this]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_
  exact (((measurable_pi_apply s).comp measurable_fst).prodMk
    ((measurable_pi_apply s).comp measurable_snd)) (MeasurableSet.of_discrete)

/-- The probability of no meeting during the first `t` steps. -/
noncomputable def missProb {m : ℕ} (π : Equiv.Perm (Label m)) (ν : Measure (ℕ → Label m))
    (t : ℕ) : ℝ≥0∞ := (ν.prod ν) (Miss π t)

/-- The meeting time counts the times `t` with no meeting in the first `t` steps. -/
theorem meetTime_eq_tsum {m : ℕ} (π : Equiv.Perm (Label m)) (x y : ℕ → Label m) :
    meetTime π (prependHome x) (prependHome y) =
      ∑' t, (Miss π t).indicator (fun _ => (1 : ℝ≥0∞)) (x, y) := by
  classical
  by_cases h : ∃ t, x t = π (y t)
  · have hs := Nat.find_spec h
    have hmem : ∀ t, (x, y) ∈ Miss π t ↔ t < Nat.find h + 1 := by
      intro t
      constructor
      · intro ht
        by_contra hc
        exact ht (Nat.find h) (by omega) hs
      · intro ht s hs'
        exact Nat.find_min h (by omega)
    have h1 : meetTime π (prependHome x) (prependHome y) = ((Nat.find h + 1 : ℕ) : ℝ≥0∞) := by
      refine le_antisymm (iInf₂_le (Nat.find h + 1) ⟨by omega, hs⟩) (le_iInf₂ fun t ht => ?_)
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      exact Nat.cast_le.mpr (Nat.succ_le_succ (Nat.find_min' h ht.2))
    rw [h1, tsum_eq_sum (s := Finset.range (Nat.find h + 1))]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
      · simp
      · intro t ht
        exact Set.indicator_of_mem ((hmem t).mpr (Finset.mem_range.mp ht)) _
    · intro t ht
      exact Set.indicator_of_notMem (fun hc => ht (Finset.mem_range.mpr ((hmem t).mp hc))) _
  · push Not at h
    have h1 : meetTime π (prependHome x) (prependHome y) = ∞ := by
      unfold meetTime
      simp only [iInf_eq_top]
      rintro t ⟨ht, he⟩
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      exact absurd he (h t')
    have h2 : (fun t => (Miss π t).indicator (fun _ => (1 : ℝ≥0∞)) (x, y)) = fun _ => 1 := by
      funext t
      exact Set.indicator_of_mem (show (x, y) ∈ Miss π t from fun s _ => h s) _
    rw [h1, h2, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

/-- **The expected meeting time is the sum of the survival probabilities.** -/
theorem expectedTimeAt_ofSteps {m : ℕ} (π : Equiv.Perm (Label m)) (ν : Measure (ℕ → Label m))
    [IsProbabilityMeasure ν] : expectedTimeAt π (ofSteps ν) = ∑' t, missProb π ν t := by
  have hmeas : Measurable fun p : (ℕ → Label m) × (ℕ → Label m) =>
      ∑' t, (Miss π t).indicator (fun _ => (1 : ℝ≥0∞)) p :=
    Measurable.tsum fun t => measurable_const.indicator (measurableSet_miss π t)
  -- the meeting time of two routes, as a sum
  let shift : Route m → (ℕ → Label m) := fun x t => x (t + 1)
  have hshift : Measurable shift := measurable_pi_iff.mpr fun t => measurable_pi_apply (t + 1)
  have hroute : ∀ p : Route m × Route m, meetTime π p.1 p.2 =
      ∑' t, (Miss π t).indicator (fun _ => (1 : ℝ≥0∞)) (shift p.1, shift p.2) := by
    intro p
    rw [← meetTime_eq_tsum]
    unfold meetTime
    refine iInf_congr fun t => ?_
    cases t with
    | zero => simp
    | succ t => rfl
  unfold expectedTimeAt
  simp only [ofSteps]
  rw [Measure.map_prod_map ν ν measurable_prependHome measurable_prependHome, lintegral_map _
    (measurable_prependHome.prodMap measurable_prependHome)]
  · simp only [Prod.map_apply', meetTime_eq_tsum]
    rw [lintegral_tsum fun t =>
      (measurable_const.indicator (measurableSet_miss π t)).aemeasurable]
    refine tsum_congr fun t => ?_
    rw [lintegral_indicator (measurableSet_miss π t)]
    simp [missProb]
  · have : (fun p : Route m × Route m => meetTime π p.1 p.2) =
        (fun p => ∑' t, (Miss π t).indicator (fun _ => (1 : ℝ≥0∞)) p) ∘
          Prod.map shift shift := by
      funext p; exact hroute p
    rw [this]
    exact hmeas.comp (hshift.prodMap hshift)

/-- A bound for every relabelling bounds the average. -/
theorem expectedTime_le {m : ℕ} {σ : Strategy m} {B : ℝ≥0∞}
    (h : ∀ π : Relabelling m, expectedTimeAt π.1 σ ≤ B) : expectedTime σ ≤ B := by
  refine ENNReal.div_le_of_le_mul ?_
  refine (Finset.sum_le_sum fun π _ => h π).trans ?_
  simp [mul_comm]

theorem card_relabelling_ne_zero {m : ℕ} (hm : 0 < m) : Fintype.card (Relabelling m) ≠ 0 := by
  have : Nonempty (Relabelling m) := by
    refine ⟨⟨Equiv.swap 0 (Fin.last m), ?_⟩⟩
    rw [Equiv.swap_apply_left]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  exact Fintype.card_ne_zero

theorem le_expectedTime {m : ℕ} (hm : 0 < m) {σ : Strategy m} {B : ℝ≥0∞}
    (h : ∀ π : Relabelling m, B ≤ expectedTimeAt π.1 σ) : B ≤ expectedTime σ := by
  unfold expectedTime
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast card_relabelling_ne_zero hm))
    (Or.inl (ENNReal.natCast_ne_top _))]
  refine le_trans ?_ (Finset.sum_le_sum fun π _ => h π)
  simp [mul_comm]

/-! ### The finite randomness of a round -/

/-- What a player draws for a round: an opening of the finite type `U` and an order of type `T`. -/
structure Choice (U T : Type) where
  /-- the role or opening -/
  opening : U
  /-- the random order of the tours -/
  order : T

namespace Choice

variable {U T : Type}

instance : MeasurableSpace (Choice U T) := ⊤
instance : DiscreteMeasurableSpace (Choice U T) := ⟨fun _ => trivial⟩

instance [Countable U] [Countable T] : Countable (Choice U T) :=
  Function.Injective.countable (f := fun a : Choice U T => (a.opening, a.order))
    (by rintro ⟨a, b⟩ ⟨c, d⟩ h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl)

end Choice

section ChoiceLaw

variable {U T : Type} [Fintype U] [Fintype T]

/-- The law of a round: the opening `u` with probability `w u`, and independently a uniform order. -/
noncomputable def choiceLaw (w : U → ℝ) : Measure (Choice U T) :=
  ∑ u, ∑ τ : T, ENNReal.ofReal (w u / Fintype.card T) • Measure.dirac (⟨u, τ⟩ : Choice U T)

theorem lintegral_choiceLaw {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) {g : Choice U T → ℝ}
    (hg : ∀ a, 0 ≤ g a) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂(choiceLaw w) =
      ENNReal.ofReal (∑ u, w u * 𝔼 τ : T, g ⟨u, τ⟩) := by
  unfold choiceLaw
  rw [lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg fun u _ =>
    mul_nonneg (hw u) (Finset.expect_nonneg fun τ _ => hg _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [lintegral_finsetSum_measure, Fintype.expect_eq_sum_div_card, Finset.sum_div,
    Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun τ _ =>
      mul_nonneg (hw u) (div_nonneg (hg _) (by positivity))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    ← ENNReal.ofReal_mul (div_nonneg (hw u) (by positivity))]
  congr 1; ring

theorem choiceLaw_apply {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Set (Choice U T)) :
    choiceLaw w S = ENNReal.ofReal (∑ u, w u * 𝔼 τ : T, ind ((⟨u, τ⟩ : Choice U T) ∈ S)) := by
  rw [← lintegral_choiceLaw hw (g := fun a => ind (a ∈ S)) fun a => ind_nonneg _,
    ← lintegral_indicator_one (MeasurableSet.of_discrete (s := S))]
  refine lintegral_congr fun a => ?_
  by_cases h : a ∈ S
  · rw [Set.indicator_of_mem h, ind_true h]; simp
  · rw [Set.indicator_of_notMem h, ind_false h]; simp

theorem isProbabilityMeasure_choiceLaw [Nonempty T] {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    (h1 : ∑ u, w u = 1) : IsProbabilityMeasure (choiceLaw (T := T) w) := by
  refine ⟨?_⟩
  rw [choiceLaw_apply hw]
  simp [ind_true, h1]

/-- The probability of an event of two independent draws, as a finite average. -/
theorem choiceLaw_prod_apply [Nonempty T] {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (h1 : ∑ u, w u = 1)
    (P : Choice U T → Choice U T → Prop) :
    ((choiceLaw w).prod (choiceLaw w)) {q : Choice U T × Choice U T | P q.1 q.2} =
      ENNReal.ofReal (∑ u, ∑ u', w u * w u' * 𝔼 τ : T, 𝔼 τ' : T, ind (P ⟨u, τ⟩ ⟨u', τ'⟩)) := by
  have := isProbabilityMeasure_choiceLaw (T := T) hw h1
  rw [Measure.prod_apply (MeasurableSet.of_discrete)]
  have e1 : ∀ a : Choice U T, choiceLaw w (Prod.mk a ⁻¹' {q | P q.1 q.2}) =
      ENNReal.ofReal (∑ u', w u' * 𝔼 τ' : T, ind (P a ⟨u', τ'⟩)) := by
    intro a
    rw [choiceLaw_apply hw]; rfl
  simp_rw [e1]
  rw [lintegral_choiceLaw hw fun a => Finset.sum_nonneg fun u _ =>
    mul_nonneg (hw u) (Finset.expect_nonneg fun τ _ => ind_nonneg _)]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.expect_sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [← Finset.mul_expect, mul_assoc]

end ChoiceLaw

/-! ### A round followed by a continuation -/

/-- Two draws of a round do not meet during its first `t` steps. -/
def RoundMiss {Ω : Type} {m : ℕ} (π : Equiv.Perm (Label m)) (B : Ω → ℕ → Label m) (t : ℕ) (a b : Ω) : Prop :=
  ∀ s < t, B a s ≠ π (B b s)

section Glue

variable {Ω : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable Ω] {m : ℕ}

/-- The first `L` steps are `B ω`, the later ones follow the continuation. -/
def glue (L : ℕ) (B : Ω → ℕ → Label m) (p : Ω × (ℕ → Label m)) : ℕ → Label m :=
  fun t => if t < L then B p.1 t else p.2 (t - L)

omit [Countable Ω] in
theorem measurable_glue (L : ℕ) (B : Ω → ℕ → Label m) : Measurable (glue L B) := by
  refine measurable_pi_iff.mpr fun t => ?_
  by_cases h : t < L
  · simp only [glue, h, ite_true]
    exact (Measurable.of_discrete (f := fun ω => B ω t)).comp measurable_fst
  · simp only [glue, h, ite_false]
    exact (measurable_pi_apply (t - L)).comp measurable_snd

/-- The law of `L` steps drawn from `ρ` and an independent continuation. -/
noncomputable def glueLaw (L : ℕ) (B : Ω → ℕ → Label m) (ρ : Measure Ω)
    (ν : Measure (ℕ → Label m)) : Measure (ℕ → Label m) := (ρ.prod ν).map (glue L B)

omit [DiscreteMeasurableSpace Ω] [Countable Ω] in
theorem isProbabilityMeasure_glueLaw (L : ℕ) (B : Ω → ℕ → Label m) (ρ : Measure Ω)
    (ν : Measure (ℕ → Label m)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (glueLaw L B ρ ν) := by
  unfold glueLaw; infer_instance

omit [DiscreteMeasurableSpace Ω] [Countable Ω] in
/-- Two pairs drawn independently: the first components and the second components are independent. -/
theorem prod_rearrange (ρ : Measure Ω) (ν : Measure (ℕ → Label m)) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] {S : Set (Ω × Ω)} (hS : MeasurableSet S)
    {R : Set ((ℕ → Label m) × (ℕ → Label m))} (hR : MeasurableSet R) :
    ((ρ.prod ν).prod (ρ.prod ν)) {q | (q.1.1, q.2.1) ∈ S ∧ (q.1.2, q.2.2) ∈ R} =
      (ρ.prod ρ) S * (ν.prod ν) R := by
  have hm : MeasurableSet {q : (Ω × (ℕ → Label m)) × (Ω × (ℕ → Label m)) |
      (q.1.1, q.2.1) ∈ S ∧ (q.1.2, q.2.2) ∈ R} := by
    refine MeasurableSet.inter ?_ ?_
    · exact ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)) hS
    · exact ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) hR
  rw [Measure.prod_apply hm]
  have e : ∀ a : Ω × (ℕ → Label m), (ρ.prod ν) (Prod.mk a ⁻¹'
      {q : (Ω × (ℕ → Label m)) × (Ω × (ℕ → Label m)) |
        (q.1.1, q.2.1) ∈ S ∧ (q.1.2, q.2.2) ∈ R}) =
      ρ (Prod.mk a.1 ⁻¹' S) * ν (Prod.mk a.2 ⁻¹' R) := by
    intro a
    rw [← Measure.prod_prod]
    rfl
  simp_rw [e]
  rw [lintegral_prod_mul (measurable_measure_prodMk_left hS).aemeasurable
    (measurable_measure_prodMk_left hR).aemeasurable, ← Measure.prod_apply hS,
    ← Measure.prod_apply hR]

theorem missProb_glueLaw_le (π : Equiv.Perm (Label m)) (L : ℕ) (B : Ω → ℕ → Label m)
    (ρ : Measure Ω) (ν : Measure (ℕ → Label m)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {t : ℕ} (ht : t ≤ L) :
    missProb π (glueLaw L B ρ ν) t = (ρ.prod ρ) {q | RoundMiss π B t q.1 q.2} := by
  have hg := measurable_glue L B
  unfold missProb glueLaw
  rw [Measure.map_prod_map _ _ hg hg, Measure.map_apply (hg.prodMap hg) (measurableSet_miss π t)]
  have h := prod_rearrange ρ ν (S := {q | RoundMiss π B t q.1 q.2}) (MeasurableSet.of_discrete)
    (R := Set.univ) MeasurableSet.univ
  rw [measure_univ, mul_one] at h
  rw [← h]
  congr 1
  ext q
  simp only [Set.mem_preimage, Miss, Set.mem_ofPred_eq, RoundMiss, Set.mem_univ, and_true,
    Prod.map_fst, Prod.map_snd]
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  simp [glue, show s < L by omega]

theorem missProb_glueLaw_add (π : Equiv.Perm (Label m)) (L : ℕ) (B : Ω → ℕ → Label m)
    (ρ : Measure Ω) (ν : Measure (ℕ → Label m)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (k : ℕ) :
    missProb π (glueLaw L B ρ ν) (L + k) =
      (ρ.prod ρ) {q | RoundMiss π B L q.1 q.2} * missProb π ν k := by
  have hg := measurable_glue L B
  unfold missProb glueLaw
  rw [Measure.map_prod_map _ _ hg hg,
    Measure.map_apply (hg.prodMap hg) (measurableSet_miss π (L + k)),
    ← prod_rearrange ρ ν (S := {q | RoundMiss π B L q.1 q.2}) (MeasurableSet.of_discrete)
      (measurableSet_miss π k)]
  congr 1
  ext q
  simp only [Set.mem_preimage, Miss, Set.mem_ofPred_eq, RoundMiss, Prod.map_fst, Prod.map_snd]
  constructor
  · intro h
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have := h s (by omega)
      simpa [glue, hs] using this
    · have := h (L + s) (by omega)
      simpa [glue] using this
  · rintro ⟨h1, h2⟩ s hs
    by_cases hL : s < L
    · simpa [glue, hL] using h1 s hL
    · simpa [glue, hL] using h2 (s - L) (by omega)

/-- **The expected time of a round followed by a continuation.** -/
theorem tsum_missProb_glueLaw (π : Equiv.Perm (Label m)) (L : ℕ) (B : Ω → ℕ → Label m)
    (ρ : Measure Ω) (ν : Measure (ℕ → Label m)) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] :
    ∑' t, missProb π (glueLaw L B ρ ν) t =
      ∑ t ∈ Finset.range L, (ρ.prod ρ) {q | RoundMiss π B t q.1 q.2} +
        (ρ.prod ρ) {q | RoundMiss π B L q.1 q.2} * ∑' t, missProb π ν t := by
  rw [← Summable.sum_add_tsum_nat_add' (k := L) ENNReal.summable]
  congr 1
  · exact Finset.sum_congr rfl fun t ht =>
      missProb_glueLaw_le π L B ρ ν (Finset.mem_range.mp ht).le
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [add_comm k L, missProb_glueLaw_add]

/-! ### Independent rounds -/

/-- The steps of independent rounds of `L` steps. -/
def unroll (L : ℕ) (B : Ω → ℕ → Label m) (ω : ℕ → Ω) : ℕ → Label m :=
  fun t => B (ω (t / L)) (t % L)

omit [Countable Ω] in
theorem measurable_unroll (L : ℕ) (B : Ω → ℕ → Label m) : Measurable (unroll L B) :=
  measurable_pi_iff.mpr fun t =>
    (Measurable.of_discrete (f := fun a => B a (t % L))).comp (measurable_pi_apply (t / L))

/-- The law of independent rounds of `L` steps, each drawn from `ρ`. -/
noncomputable def repeatLaw (L : ℕ) (B : Ω → ℕ → Label m) (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] : Measure (ℕ → Label m) :=
  (Measure.infinitePi fun _ : ℕ => ρ).map (unroll L B)

instance isProbabilityMeasure_repeatLaw (L : ℕ) (B : Ω → ℕ → Label m) (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (repeatLaw L B ρ) := by
  unfold repeatLaw; infer_instance

/-- The sequence with first term `p.1` and then `p.2`. -/
def consSeq (p : Ω × (ℕ → Ω)) : ℕ → Ω
  | 0 => p.1
  | k + 1 => p.2 k

omit [DiscreteMeasurableSpace Ω] [Countable Ω] in
theorem measurable_consSeq : Measurable (consSeq (Ω := Ω)) := by
  refine measurable_pi_iff.mpr fun k => ?_
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

omit [DiscreteMeasurableSpace Ω] [Countable Ω] in
/-- The first of a sequence of independent draws is independent of the others. -/
theorem map_consSeq (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
    (ρ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map consSeq =
      Measure.infinitePi fun _ : ℕ => ρ := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  let n := s.sup id
  let t' : ℕ → Set Ω := fun i => if i ∈ s then t i else Set.univ
  have ht' : ∀ i, MeasurableSet (t' i) := by
    intro i
    by_cases h : i ∈ s
    · simpa [t', h] using ht i
    · simp [t', h]
  have hs : s ⊆ Finset.range (n + 1) := Finset.subset_range_sup_succ s
  have h1 : Set.pi (s : Set ℕ) t = Set.pi (Finset.range (n + 1) : Set ℕ) t' := by
    ext x
    simp only [Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h i _
      by_cases hi : i ∈ s
      · simpa [t', hi] using h i hi
      · simp [t', hi]
    · intro h i hi
      simpa [t', hi] using h i (hs hi)
  have h2 : ∏ i ∈ s, ρ (t i) = ∏ i ∈ Finset.range (n + 1), ρ (t' i) := by
    rw [← Finset.prod_subset hs (f := fun i => ρ (t' i))]
    · exact Finset.prod_congr rfl fun i hi => by simp [t', hi]
    · intro i _ hi
      simp [t', hi]
  have hmeas : MeasurableSet (Set.pi (Finset.range (n + 1) : Set ℕ) t') :=
    MeasurableSet.pi (Set.to_countable _) fun i _ => ht' i
  rw [h1, h2, Measure.map_apply measurable_consSeq hmeas, Finset.prod_range_succ']
  have h3 : consSeq ⁻¹' (Set.pi (Finset.range (n + 1) : Set ℕ) t') =
      t' 0 ×ˢ (Set.pi (Finset.range n : Set ℕ) fun i => t' (i + 1)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_prod]
    constructor
    · intro h
      exact ⟨h 0 (by omega), fun i hi => h (i + 1) (by omega)⟩
    · rintro ⟨h, h'⟩ i hi
      cases i with
      | zero => exact h
      | succ i => exact h' i (by omega)
  rw [h3, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht' (i + 1), mul_comm]

omit [Countable Ω] in
/-- Independent rounds are one round followed by independent rounds. -/
theorem repeatLaw_eq_glueLaw {L : ℕ} (hL : 0 < L) (B : Ω → ℕ → Label m) (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] : repeatLaw L B ρ = glueLaw L B ρ (repeatLaw L B ρ) := by
  have h1 : (ρ.prod (repeatLaw L B ρ)) =
      (ρ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map (Prod.map id (unroll L B)) := by
    unfold repeatLaw
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_unroll L B), Measure.map_id]
  unfold glueLaw
  rw [h1, Measure.map_map (measurable_glue L B) (measurable_id.prodMap (measurable_unroll L B))]
  conv_lhs => rw [repeatLaw, ← map_consSeq ρ,
    Measure.map_map (measurable_unroll L B) measurable_consSeq]
  congr 1
  funext p t
  simp only [Function.comp, unroll, glue, Prod.map_fst, Prod.map_snd, id]
  by_cases h : t < L
  · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, consSeq]
  · have e1 : t / L = (t - L) / L + 1 := Nat.div_eq_sub_div hL (by omega)
    have e2 : t % L = (t - L) % L := Nat.mod_eq_sub_mod (by omega)
    rw [e1, e2]
    simp [h, consSeq]

/-- **The expected time of independent rounds**, from above: `A + b M ≤ M` gives the bound `M`. -/
theorem tsum_missProb_repeatLaw_le (π : Equiv.Perm (Label m)) {L : ℕ} (hL : 0 < L)
    (B : Ω → ℕ → Label m) (ρ : Measure Ω) [IsProbabilityMeasure ρ] {p : ℕ → ℝ}
    (hp : ∀ t, 0 ≤ p t)
    (h : ∀ t, (ρ.prod ρ) {q | RoundMiss π B t q.1 q.2} = ENNReal.ofReal (p t)) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∑ t ∈ Finset.range L, p t + p L * M ≤ M) :
    ∑' t, missProb π (repeatLaw L B ρ) t ≤ ENNReal.ofReal M := by
  have h1 : ∀ t ≤ L, missProb π (repeatLaw L B ρ) t = ENNReal.ofReal (p t) := by
    intro t ht
    rw [repeatLaw_eq_glueLaw hL, missProb_glueLaw_le π L B ρ _ ht, h]
  have h2 : ∀ k, missProb π (repeatLaw L B ρ) (L + k) =
      ENNReal.ofReal (p L) * missProb π (repeatLaw L B ρ) k := by
    intro k
    conv_lhs => rw [repeatLaw_eq_glueLaw hL, missProb_glueLaw_add, h]
  have h3 : ∀ k, ∑ t ∈ Finset.range (k * L), missProb π (repeatLaw L B ρ) t ≤
      ENNReal.ofReal M := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) * L = L + k * L by ring, Finset.sum_range_add]
      simp_rw [h2]
      rw [← Finset.mul_sum, Finset.sum_congr rfl fun t ht => h1 t (Finset.mem_range.mp ht).le,
        ← ENNReal.ofReal_sum_of_nonneg fun t _ => hp t]
      refine (add_le_add le_rfl (mul_le_mul_right ih _)).trans ?_
      rw [← ENNReal.ofReal_mul (hp L), ← ENNReal.ofReal_add
        (Finset.sum_nonneg fun t _ => hp t) (mul_nonneg (hp L) hM0)]
      exact ENNReal.ofReal_le_ofReal hM
  refine ENNReal.tsum_le_of_sum_range_le fun n => le_trans ?_ (h3 n)
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_mul_of_pos_right n hL))

/-- The expected time of independent rounds satisfies `X = A + b X`. -/
theorem tsum_missProb_repeatLaw_eq (π : Equiv.Perm (Label m)) {L : ℕ} (hL : 0 < L)
    (B : Ω → ℕ → Label m) (ρ : Measure Ω) [IsProbabilityMeasure ρ] {p : ℕ → ℝ}
    (hp : ∀ t, 0 ≤ p t)
    (h : ∀ t, (ρ.prod ρ) {q | RoundMiss π B t q.1 q.2} = ENNReal.ofReal (p t)) :
    ∑' t, missProb π (repeatLaw L B ρ) t = ENNReal.ofReal (∑ t ∈ Finset.range L, p t) +
      ENNReal.ofReal (p L) * ∑' t, missProb π (repeatLaw L B ρ) t := by
  conv_lhs => rw [repeatLaw_eq_glueLaw hL, tsum_missProb_glueLaw]
  simp_rw [h]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hp t]

/-- The expected time of an opening and a continuation with a known bound. -/
theorem tsum_missProb_glueLaw_le (π : Equiv.Perm (Label m)) (L : ℕ) (B : Ω → ℕ → Label m)
    (ρ : Measure Ω) (ν : Measure (ℕ → Label m)) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t)
    (h : ∀ t, (ρ.prod ρ) {q | RoundMiss π B t q.1 q.2} = ENNReal.ofReal (p t)) {W M : ℝ}
    (hW0 : 0 ≤ W) (hW : ∑' t, missProb π ν t ≤ ENNReal.ofReal W)
    (hM : ∑ t ∈ Finset.range L, p t + p L * W ≤ M) :
    ∑' t, missProb π (glueLaw L B ρ ν) t ≤ ENNReal.ofReal M := by
  rw [tsum_missProb_glueLaw]
  simp_rw [h]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hp t]
  refine (add_le_add le_rfl (mul_le_mul_right hW _)).trans ?_
  rw [← ENNReal.ofReal_mul (hp L), ← ENNReal.ofReal_add
    (Finset.sum_nonneg fun t _ => hp t) (mul_nonneg (hp L) hW0)]
  exact ENNReal.ofReal_le_ofReal hM

end Glue

/-! ### The Anderson-Weber strategy -/

/-- The role of a player in a round. -/
inductive Role where
  /-- wait at home for the whole round -/
  | wait
  /-- tour all the other locations -/
  | tour
  deriving DecidableEq

instance : Fintype Role := ⟨{.wait, .tour}, fun u => by cases u <;> decide⟩

/-- The location visited at position `i` of the tour with order `e` (the home when `i ≥ m`). -/
def visit {m : ℕ} (e : Equiv.Perm (Fin m)) (i : ℕ) : Label m :=
  if h : i < m then (e ⟨i, h⟩).succ else 0

/-- The steps of a round of the Anderson-Weber strategy (p. 3). -/
def awRound {m : ℕ} (a : Choice Role (Equiv.Perm (Fin m))) (s : ℕ) : Label m :=
  match a.opening with
  | .wait => 0
  | .tour => visit a.order s

/-- The probabilities of the two roles. -/
def roleWeight (ω : ℝ) : Role → ℝ
  | .wait => ω
  | .tour => 1 - ω

theorem roleWeight_nonneg (ω : unitInterval) (u : Role) : 0 ≤ roleWeight ω u := by
  cases u
  · exact ω.2.1
  · exact sub_nonneg.mpr ω.2.2

theorem sum_role (f : Role → ℝ) : ∑ u, f u = f .wait + f .tour := by
  rw [show (Finset.univ : Finset Role) = {.wait, .tour} from rfl,
    Finset.sum_pair (by decide)]

theorem roleWeight_sum (ω : ℝ) : ∑ u, roleWeight ω u = 1 := by
  rw [sum_role]; simp [roleWeight]

/-- The law of the role and of the order of one round. -/
noncomputable def awChoice (m : ℕ) (ω : unitInterval) :
    Measure (Choice Role (Equiv.Perm (Fin m))) := choiceLaw (roleWeight ω)

instance (m : ℕ) (ω : unitInterval) : IsProbabilityMeasure (awChoice m ω) :=
  isProbabilityMeasure_choiceLaw (roleWeight_nonneg ω) (roleWeight_sum ω)

/-- The steps of the Anderson-Weber strategy: independent rounds of `n - 1` steps. -/
noncomputable def awSteps (m : ℕ) (ω : unitInterval) : Measure (ℕ → Label m) :=
  repeatLaw m awRound (awChoice m ω)

instance (m : ℕ) (ω : unitInterval) : IsProbabilityMeasure (awSteps m ω) := by
  unfold awSteps; infer_instance

/-- **The Anderson-Weber strategy** with waiting probability `ω` (p. 3): in each round of `n - 1`
steps the player waits at home with probability `ω`, and otherwise tours the other locations in a
uniform random order, independently of the other rounds. -/
noncomputable def andersonWeber (ω : unitInterval) (m : ℕ) : Strategy m := ofSteps (awSteps m ω)

/-- The coefficient `c = (e⁻¹ + √((1 - e⁻¹)(3 - e⁻¹))) / 2 ≈ 0.82888` of equation (1), p. 3. -/
noncomputable def awCoeff : ℝ :=
  (Real.exp (-1) + Real.sqrt ((1 - Real.exp (-1)) * (3 - Real.exp (-1)))) / 2

theorem exp_neg_one_bounds : 0.3678 < Real.exp (-1) ∧ Real.exp (-1) < 0.3679 := by
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h2 := Real.exp_one_gt_d9
  have h3 := Real.exp_one_lt_d9
  have h4 := Real.exp_pos (-1)
  constructor <;> nlinarith

theorem awCoeff_sq : awCoeff ^ 2 = Real.exp (-1) * awCoeff - Real.exp (-1) + 3 / 4 := by
  obtain ⟨h1, h2⟩ := exp_neg_one_bounds
  have h := Real.sq_sqrt (show 0 ≤ (1 - Real.exp (-1)) * (3 - Real.exp (-1)) by nlinarith)
  unfold awCoeff
  nlinarith

theorem awCoeff_bounds : 0.8288 < awCoeff ∧ awCoeff < 0.829 := by
  obtain ⟨h1, h2⟩ := exp_neg_one_bounds
  have h3 := awCoeff_sq
  have h4 : 0 ≤ Real.sqrt ((1 - Real.exp (-1)) * (3 - Real.exp (-1))) := Real.sqrt_nonneg _
  have h5 : Real.exp (-1) / 2 ≤ awCoeff := by unfold awCoeff; linarith
  constructor
  · by_contra h
    push Not at h
    nlinarith
  · by_contra h
    push Not at h
    nlinarith

/-- The waiting probability `θ = (c - 1/2) / (c + 1/2) ≈ 0.2475` of equation (1), p. 3. -/
noncomputable def awWaitR : ℝ := (awCoeff - 1 / 2) / (awCoeff + 1 / 2)

theorem awWaitR_mul : awWaitR * (awCoeff + 1 / 2) = awCoeff - 1 / 2 :=
  div_mul_cancel₀ _ (by have := awCoeff_bounds.1; linarith)

theorem awWaitR_bounds : 0.247 < awWaitR ∧ awWaitR < 0.248 := by
  obtain ⟨h1, h2⟩ := awCoeff_bounds
  have h := awWaitR_mul
  constructor
  · by_contra hc; push Not at hc; nlinarith
  · by_contra hc; push Not at hc; nlinarith

/-- `θ` as a probability. -/
noncomputable def awWait : unitInterval :=
  ⟨awWaitR, by have := awWaitR_bounds.1; linarith, by have := awWaitR_bounds.2; linarith⟩

/-! ### An algorithm that fails -/

/-- The strategy that never leaves home. -/
noncomputable def stayHome (m : ℕ) : Strategy m := ofSteps (Measure.dirac fun _ => 0)

/-- Two players who stay at home never meet: the expected time is infinite. -/
theorem stayHome_expectedTime {m : ℕ} (hm : 0 < m) : expectedTime (stayHome m) = ∞ := by
  refine top_le_iff.mp (le_expectedTime hm fun π => ?_)
  unfold stayHome
  rw [expectedTimeAt_ofSteps]
  have : (fun t => missProb π.1 (Measure.dirac fun _ => (0 : Label m)) t) = fun _ => 1 := by
    funext t
    unfold missProb
    rw [Measure.dirac_prod_dirac, Measure.dirac_apply' _ (measurableSet_miss π.1 t)]
    exact Set.indicator_of_mem (show _ ∈ Miss π.1 t from fun s _ => fun h => π.2 h.symm) _
  rw [this, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

end MobilityMatters.Survey.SymmetricRendezvousSearch.Locations
