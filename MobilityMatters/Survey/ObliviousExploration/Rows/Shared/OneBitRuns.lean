module

public import MobilityMatters.Assemble.GraphRobots.RingRandomized
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
/-!
# One-bit programs of the randomized ring engine: a potential argument

Lemma file shared by the rows of `ring-randomized-ssync` for `4 < n ≤ 8`
(`Rows/RingRandomizedSsync.lean`, hub task #6093, where this section was written) and for `n > 8`
(`Rows/RingRandomizedSsyncUpper.lean`, hub task #6390).  No survey row is stated here.

| Source | Lean | Status |
|---|---|---|
| (no paper) if a potential of the configuration does not increase on average in any round, and drops on average in every round of a class `E`, then almost surely only finitely many rounds are in `E`, against every adaptive SSYNC strategy | `ae_eventually_not` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RowsRingRandomizedSsync

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.RingRandomized

/-! ## A round-by-round potential argument for one-bit programs -/

/-- The first bit of every activation of round `t`. -/
def bitsAt {k : ℕ} (ω : Coins k) (t : ℕ) : Fin k → Bool := fun i => ω (t, i) 0

/-- The first bit of an activation is measurable. -/
theorem measurable_firstBit : Measurable (fun b : Bits => b 0) := measurable_pi_apply 0

/-- Each face of the coin has probability one half. -/
theorem fairCoin_singleton (b : Bool) : fairCoin {b} = 2⁻¹ := by
  have e1 : ∀ h, unitInterval.toNNReal ⟨(2⁻¹ : ℝ), h⟩ = 2⁻¹ := by
    intro h; ext; simp
  have e2 : ∀ h, unitInterval.toNNReal (unitInterval.symm ⟨(2⁻¹ : ℝ), h⟩) = 2⁻¹ := by
    intro h; ext; simp; norm_num
  unfold fairCoin
  rw [bernoulliMeasure_apply _ (MeasurableSet.singleton b)]
  cases b <;> simp [e1, e2]

/-- The first bit of one activation is fair. -/
theorem coins_bit (k : ℕ) (j : ℕ × Fin k) (b : Bool) :
    coins k ((fun ω : Coins k => ω j 0) ⁻¹' {b}) = 2⁻¹ := by
  have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ × Fin k => bitLaw) j).measure_preimage
    ((measurable_firstBit (MeasurableSet.singleton b)).nullMeasurableSet)
  have h2 := (measurePreserving_eval_infinitePi (fun _ : ℕ => fairCoin) 0).measure_preimage
    ((MeasurableSet.singleton b).nullMeasurableSet)
  exact h1.trans (h2.trans (fairCoin_singleton b))

/-- The first bits of different activations are independent. -/
theorem indep_bits (k : ℕ) :
    iIndepFun (fun (j : ℕ × Fin k) (ω : Coins k) => ω j 0) (coins k) :=
  iIndepFun_infinitePi (P := fun _ : ℕ × Fin k => bitLaw)
    (X := fun _ b => b 0) (fun _ => measurable_firstBit)

/-- The first bits of the `k` robots in round `t` take each value with probability `2⁻ᵏ`. -/
theorem coins_round (k t : ℕ) (g : Fin k → Bool) :
    coins k {ω | bitsAt ω t = g} = (2⁻¹ : ℝ≥0∞) ^ k := by
  have hinj : Function.Injective (fun i : Fin k => (t, i)) := fun a b h => (Prod.mk.inj h).2
  have h := ((indep_bits k).precomp hinj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun i => {g i}) (fun _ _ => MeasurableSet.singleton _)
  have hs : {ω : Coins k | bitsAt ω t = g} =
      ⋂ i ∈ (Finset.univ : Finset (Fin k)), (fun ω : Coins k => ω (t, i) 0) ⁻¹' {g i} := by
    ext ω
    simp [bitsAt, funext_iff]
  rw [hs]
  refine h.trans ?_
  rw [Finset.prod_congr rfl (fun i _ => coins_bit k (t, i) (g i))]
  simp

/-- The past of round `t` is independent of its bits, for a function of the bits before `t`. -/
theorem lintegral_past (k t : ℕ) (H : Coins k → ℝ≥0∞) (g : Fin k → Bool)
    (hH : ∀ ω ω' : Coins k, (∀ s < t, bitsAt ω s = bitsAt ω' s) → H ω = H ω') :
    Measurable H ∧ ∫⁻ ω, H ω * Set.indicator {ω | bitsAt ω t = g} 1 ω ∂(coins k) =
      (∫⁻ ω, H ω ∂(coins k)) * (2⁻¹ : ℝ≥0∞) ^ k := by
  classical
  let S : Finset (ℕ × Fin k) := Finset.range t ×ˢ Finset.univ
  let U : Finset (ℕ × Fin k) := {t} ×ˢ Finset.univ
  have hd : Disjoint S U := by
    rw [Finset.disjoint_left]
    rintro ⟨s, i⟩ h1 h2
    simp only [S, U, Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at h1 h2
    omega
  have hm : ∀ j : ℕ × Fin k, Measurable (fun ω : Coins k => ω j 0) := fun j =>
    measurable_firstBit.comp (measurable_pi_apply j)
  have hind := (indep_bits k).indepFun_finset S U hd hm
  let ext : (S → Bool) → Coins k := fun u j _ => if h : j ∈ S then u ⟨j, h⟩ else false
  let F : (S → Bool) → ℝ≥0∞ := fun u => H (ext u)
  let G : (U → Bool) → ℝ≥0∞ := fun u =>
    if ∀ i : Fin k, u ⟨(t, i), by simp [U]⟩ = g i then 1 else 0
  have hF : H = F ∘ (fun ω (j : S) => ω j 0) := by
    funext ω
    refine hH _ _ (fun s hs => funext fun i => ?_)
    have : (s, i) ∈ S := by simp [S, hs]
    simp [bitsAt, ext, this]
  have hG : Set.indicator {ω : Coins k | bitsAt ω t = g} (1 : Coins k → ℝ≥0∞) =
      G ∘ (fun ω (j : U) => ω j 0) := by
    funext ω
    simp only [Set.indicator, Set.mem_ofPred_eq, Function.comp, G, bitsAt, funext_iff, Pi.one_apply]
  have mF : Measurable F := measurable_of_finite F
  have mG : Measurable G := measurable_of_finite G
  have mS : Measurable (fun ω : Coins k => fun j : S => ω j 0) := Measurable.of_eval fun j => hm j.1
  have mU : Measurable (fun ω : Coins k => fun j : U => ω j 0) := Measurable.of_eval fun j => hm j.1
  have hHm : Measurable H := by rw [hF]; exact mF.comp mS
  refine ⟨hHm, ?_⟩
  have key := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (mF.comp mS) (mG.comp mU)
    (hind.comp mF mG)
  have hset : MeasurableSet {ω : Coins k | bitsAt ω t = g} := by
    have : {ω : Coins k | bitsAt ω t = g} = ⋂ i, (fun ω : Coins k => ω (t, i) 0) ⁻¹' {g i} := by
      ext ω; simp [bitsAt, funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun i => hm _ (MeasurableSet.singleton _)
  rw [← hF, ← hG] at key
  refine key.trans ?_
  rw [lintegral_indicator_one hset, coins_round]

/-- The next configuration when the first bits of the round are `g`. -/
noncomputable def next (p : RandRingProgram) (n : ℕ) (σ : Strategy n p.robots) (t : ℕ)
    (x : Placement n p.robots × List (Placement n p.robots)) (g : Fin p.robots → Bool) :
    Placement n p.robots :=
  RingRandomized.round p n (σ.act t x.1 x.2) (σ.orient t x.1 x.2) (fun i _ => g i) x.1

/-- A program that reads one bit per activation. -/
def OneBit (p : RandRingProgram) : Prop :=
  ∀ n v (b b' : Bits), b 0 = b' 0 → p.compute n v b = p.compute n v b'

/-- One round of a one-bit program, in terms of the first bits of the round. -/
theorem trace_succ_next {p : RandRingProgram} (hp : OneBit p) (n : ℕ) (σ : Strategy n p.robots)
    (c₀ : Placement n p.robots) (ω : Coins p.robots) (t : ℕ) :
    trace p n σ c₀ ω (t + 1) = (next p n σ t (trace p n σ c₀ ω t) (bitsAt ω t),
      (trace p n σ c₀ ω t).1 :: (trace p n σ c₀ ω t).2) := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [trace, next, RingRandomized.round]
  split_ifs
  · rw [hp n _ (ω (t, i)) (fun _ => bitsAt ω t i) rfl]
  · rfl

/-- The run up to round `t` depends only on the first bits of the rounds before `t`. -/
theorem trace_congr {p : RandRingProgram} (hp : OneBit p) (n : ℕ) (σ : Strategy n p.robots)
    (c₀ : Placement n p.robots) (ω ω' : Coins p.robots) (t : ℕ)
    (h : ∀ s < t, bitsAt ω s = bitsAt ω' s) : trace p n σ c₀ ω t = trace p n σ c₀ ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trace_succ_next hp, trace_succ_next hp, ih (fun s hs => h s (by omega)), h t (by omega)]

/-- **Finitely many costly rounds.** -/
theorem ae_eventually_not {p : RandRingProgram} (hp : OneBit p) (n : ℕ)
    (σ : Strategy n p.robots) (c₀ : Placement n p.robots) (W : Placement n p.robots → ℕ)
    (E : ℕ → Placement n p.robots × List (Placement n p.robots) → Prop)
    (hW : ∀ ω t, (E t (trace p n σ c₀ ω t) →
        ∑ g, W (next p n σ t (trace p n σ c₀ ω t) g) + 1 ≤ 2 ^ p.robots * W (pos p n σ c₀ ω t)) ∧
      ∑ g, W (next p n σ t (trace p n σ c₀ ω t) g) ≤ 2 ^ p.robots * W (pos p n σ c₀ ω t)) :
    ∀ᵐ ω ∂(coins p.robots), ∀ᶠ t in atTop, ¬ E t (trace p n σ c₀ ω t) := by
  classical
  let I : ℕ → ℝ≥0∞ := fun t => ∫⁻ ω, (W (pos p n σ c₀ ω t) : ℝ≥0∞) ∂(coins p.robots)
  let B : ℕ → Set (Coins p.robots) := fun t => {ω | E t (trace p n σ c₀ ω t)}
  let q : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ p.robots
  have hq : q * (2 : ℝ≥0∞) ^ p.robots = 1 := by
    simp only [q]
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  have hdep : ∀ (t : ℕ) (f : Placement n p.robots × List (Placement n p.robots) → ℝ≥0∞) (g : Fin p.robots → Bool),
      Measurable (fun ω => f (trace p n σ c₀ ω t)) ∧
      ∫⁻ ω, f (trace p n σ c₀ ω t) * Set.indicator {ω | bitsAt ω t = g} 1 ω ∂(coins p.robots) =
        (∫⁻ ω, f (trace p n σ c₀ ω t) ∂(coins p.robots)) * q := fun t f g =>
    lintegral_past p.robots t _ g fun ω ω' h => by rw [trace_congr hp n σ c₀ ω ω' t h]
  have hBm : ∀ t, MeasurableSet (B t) := by
    intro t
    have h := (hdep t (fun x => if E t x then 1 else 0) (fun _ => false)).1
    have : B t = (fun ω => if E t (trace p n σ c₀ ω t) then (1 : ℝ≥0∞) else 0) ⁻¹' {1} := by
      ext ω; simp [B]
    rw [this]
    exact h (MeasurableSet.singleton _)
  have hstep : ∀ t, I (t + 1) + q * coins p.robots (B t) ≤ I t := by
    intro t
    have h1 : I (t + 1) = ∑ g : Fin p.robots → Bool,
        (∫⁻ ω, (W (next p n σ t (trace p n σ c₀ ω t) g) : ℝ≥0∞) ∂(coins p.robots)) * q := by
      have : ∀ ω, (W (pos p n σ c₀ ω (t + 1)) : ℝ≥0∞) = ∑ g : Fin p.robots → Bool,
          (W (next p n σ t (trace p n σ c₀ ω t) g) : ℝ≥0∞) *
            Set.indicator {ω | bitsAt ω t = g} 1 ω := by
        intro ω
        rw [Finset.sum_eq_single (bitsAt ω t)]
        · simp [pos, trace_succ_next hp]
        · intro g _ hg
          simp [Set.indicator, Ne.symm hg]
        · simp
      simp only [I]
      rw [lintegral_congr this, lintegral_finsetSum']
      · exact Finset.sum_congr rfl fun g _ =>
          (hdep t (fun x => (W (next p n σ t x g) : ℝ≥0∞)) g).2
      · intro g _
        refine ((hdep t (fun x => (W (next p n σ t x g) : ℝ≥0∞)) g).1.mul ?_).aemeasurable
        have : MeasurableSet {ω : Coins p.robots | bitsAt ω t = g} := by
          have : {ω : Coins p.robots | bitsAt ω t = g} =
              ⋂ i, (fun ω : Coins p.robots => ω (t, i) 0) ⁻¹' {g i} := by
            ext ω; simp [bitsAt, funext_iff]
          rw [this]
          exact MeasurableSet.iInter fun i =>
            (measurable_firstBit.comp (measurable_pi_apply _)) (MeasurableSet.singleton _)
        exact measurable_one.indicator this
    rw [h1, ← Finset.sum_mul, mul_comm _ q, ← mul_add,
      ← lintegral_finsetSum _ (fun g _ => (hdep t (fun x => (W (next p n σ t x g) : ℝ≥0∞)) g).1),
      ← lintegral_indicator_one (hBm t),
      ← lintegral_add_left (Finset.measurable_sum _
        (fun g _ => (hdep t (fun x => (W (next p n σ t x g) : ℝ≥0∞)) g).1))]
    calc q * _ ≤ q * ∫⁻ ω, (2 : ℝ≥0∞) ^ p.robots * (W (pos p n σ c₀ ω t) : ℝ≥0∞) ∂(coins p.robots) := by
          gcongr with ω
          by_cases h : E t (trace p n σ c₀ ω t)
          · have := (hW ω t).1 h
            have hm : ω ∈ B t := h
            simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact_mod_cast this
          · have := (hW ω t).2
            have hm : ω ∉ B t := h
            simp only [Set.indicator_of_notMem hm, add_zero]
            exact_mod_cast this
      _ = I t := by
          rw [lintegral_const_mul' _ _ (by simp), ← mul_assoc, hq, one_mul]
  have hsum : ∀ T, I T + ∑ t ∈ Finset.range T, q * coins p.robots (B t) ≤ I 0 := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, add_comm (∑ t ∈ Finset.range T, _), ← add_assoc]
      exact (add_le_add_left (hstep T) _).trans ih
  have hI0 : I 0 ≠ ⊤ := by simp [I, pos_zero]
  have hts : ∑' t, coins p.robots (B t) ≠ ⊤ := by
    intro htop
    have h : ∑' t, q * coins p.robots (B t) ≤ I 0 :=
      ENNReal.tsum_le_of_sum_range_le fun T => le_add_self.trans (hsum T)
    rw [ENNReal.tsum_mul_left, htop, ENNReal.mul_top (by simp [q])] at h
    exact hI0 (top_le_iff.mp h)
  exact ae_eventually_notMem hts

end MobilityMatters.Survey.ObliviousExploration.RowsRingRandomizedSsync
