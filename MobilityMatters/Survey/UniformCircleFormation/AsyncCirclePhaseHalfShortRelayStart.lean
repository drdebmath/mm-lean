module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortDepart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortRelayGeometry

@[expose] public section

/-!
# Set up the singleton relay after departure

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_relay_start` | PROVED |
| Half-disk p. 36: the turning robot moves into its open half-plane inside SED/3 | `hrst_side`, `hrst_cross_ne` | PROVED |

Proof. `halfShort_depart` gives the first time `u > t` at which a robot has moved: only the
turning robot `i` has moved, along its pending chord, and every other robot is fixed with a
trivial pending trajectory. At `t` the configuration is a `HalfShortLine` with one point on the
negative ray, so the negative anchor `c - R v` is the only robot with a negative coefficient. Since
`n ≥ 5` and positions are injective, a robot other than `i` and the two anchors exists; its
coefficient is positive and strictly below `R`. The robot `j ≠ i` of minimum positive coefficient
`a` is therefore not an anchor, and the minimum is strict by injectivity. The nominal destination
`q` is on SEC/3 at angle `π/3` from the positive ray, so `cross v (q - c) ≠ 0` (`hst_theta_axis`
would give angle `0` or `π`). The pending end and the new position of `i` lie on the chord from
the initial position to `q` and differ from the initial position, so with `side = cross v (q - c)`
they lie strictly on the turning side (affine linearity of `cross`) and inside SED/3 (convexity).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A point of the chord from an axis point inside SED/3 to `q` on SEC/3, other than the axis
point, lies in SED/3 strictly on the side of `q`. -/
theorem hrst_side {c v xi q p : P} {R b : ℝ} (hxi : xi = c + b • v) (hxd : dist xi c ≤ R / 3)
    (hq : dist q c = R / 3) (hcq : cross v (q - c) ≠ 0) (hp : p ∈ segment ℝ xi q)
    (hne : p ≠ xi) :
    dist p c ≤ R / 3 ∧ 0 < cross v (q - c) * cross v (p - c) := by
  refine ⟨Metric.mem_closedBall.1 ((convex_closedBall c (R / 3)).segment_subset
    (Metric.mem_closedBall.2 hxd) (Metric.mem_closedBall.2 hq.le) hp), ?_⟩
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hp
  have h0 : cross v (xi - c) = 0 := by rw [hxi]; exact hst_cross_axis c v b
  rw [hsr_cross_comb v xi q c hab, h0]
  rcases eq_or_lt_of_le hβ with hβ0 | hβ0
  · subst hβ0
    have : α = 1 := by linarith
    rw [this, zero_smul, one_smul, add_zero] at hne
    exact absurd rfl hne
  have : cross v (q - c) * (α * 0 + β * cross v (q - c)) =
      β * (cross v (q - c) * cross v (q - c)) := by ring
  rw [this]
  exact mul_pos hβ0 (mul_self_pos.2 hcq)

/-- The turning destination is off the principal line. -/
theorem hrst_cross_ne {S : Finset P} {v q : P} (hv : ‖v‖ = 1) (hR : 0 < radius S) {b : ℝ}
    (hb : b ≠ 0) (hq : q ∈ turnPts S (center S + b • v) (Real.pi / 3)) :
    cross v (q - center S) ≠ 0 := by
  intro h0
  have hl := hs_on_line (center S) v q hv h0
  generalize dot v (q - center S) = d at hl
  obtain ⟨hon, hth⟩ := hq
  subst hl
  unfold OnSEC3 at hon
  have hd : d ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero, dist_self] at hon
    linarith
  rw [hst_theta_axis hv hb hd] at hth
  split_ifs at hth <;> linarith [Real.pi_pos]

theorem halfShort_relay_start {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    {t : ℕ} {v : P} {i : Fin n} {q : P} (hturn : HalfShortTurn r t v 1 i q) :
    ∃ s j a side, t ≤ s ∧
      HalfShortRelayGeometry (r.posAt t) v i j (center (cfgAt r t)) (radius (cfgAt r t)) a ∧
      HalfShortRelayAt r s (r.posAt t) v i j (center (cfgAt r t)) (radius (cfgAt r t)) a side := by
  classical
  have L := hturn.line
  have hv := L.unit_axis
  have hR := L.radius_pos
  have hmem : ∀ k, r.posAt t k ∈ cfgAt r t := fun k => hsr_mem_cfg.2 ⟨k, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin n → ℝ,
      ∀ k, r.posAt t k = center (cfgAt r t) + f k • v := by
    refine ⟨fun k => dot v (r.posAt t k - center (cfgAt r t)), fun k => ?_⟩
    obtain ⟨b, hb⟩ := L.on_line _ (hmem k)
    have : dot v (r.posAt t k - center (cfgAt r t)) = b := by
      rw [hb]; exact hst_dot_axis _ _ hv b
    beta_reduce
    rw [this]; exact hb
  have hfinj : ∀ k l, f k = f l → k = l := fun k l h => hI t (by rw [hf k, hf l, h])
  have hcoef : ∀ k (b : ℝ), r.posAt t k = center (cfgAt r t) + b • v → f k = b :=
    fun k b h => hsr_coef hv ((hf k).symm.trans h)
  -- anchors
  obtain ⟨kl, hkl⟩ := hsr_mem_cfg.1 L.left_mem
  obtain ⟨kr, hkr⟩ := hsr_mem_cfg.1 L.right_mem
  have hfl : f kl = -radius (cfgAt r t) := hcoef kl _ (by rw [hkl, hsr_left])
  have hfr : f kr = radius (cfgAt r t) := hcoef kr _ hkr
  -- the initial mover
  obtain ⟨-, ai, hai, hxi⟩ := (hst_pos_ray hv).1 hturn.closest.1
  have hfi : f i = ai := hcoef i ai hxi
  have hfi3 : f i ≤ radius (cfgAt r t) / 3 := by
    have h := hturn.inside
    unfold InSED3 at h
    rw [hf i, hs_dist_line _ _ _ hv] at h
    exact (le_abs_self _).trans h
  -- the negative ray holds only the negative anchor
  have hLneg : center (cfgAt r t) - radius (cfgAt r t) • v ∈ rayPts (cfgAt r t) v (-1) := by
    unfold rayPts
    rw [Finset.mem_filter]
    refine ⟨L.left_mem, ?_, ?_⟩
    · rw [hsr_left]
      exact hst_cross_axis _ _ _
    · rw [hsr_left, hst_dot_axis _ _ hv]
      linarith
  have hneg : ∀ k, f k < 0 → f k = -radius (cfgAt r t) := by
    intro k hk
    have hkm : r.posAt t k ∈ rayPts (cfgAt r t) v (-1) := by
      unfold rayPts
      rw [Finset.mem_filter]
      refine ⟨hmem k, ?_, ?_⟩
      · rw [hf k]
        exact hst_cross_axis _ _ _
      · rw [hf k, hst_dot_axis _ _ hv]
        linarith
    have := Finset.card_le_one.1 (le_of_eq L.short_card) _ hkm _ hLneg
    exact hcoef k _ (by rw [this, hsr_left])
  have hnz : ∀ k, f k ≠ 0 := by
    intro k h
    apply L.not_central
    unfold IsCentral
    have : r.posAt t k = center (cfgAt r t) := by rw [hf k, h, zero_smul, add_zero]
    rw [← this]
    exact hmem k
  have hle : ∀ k, f k ≤ radius (cfgAt r t) := by
    intro k
    have h := (isSED_center ⟨_, hmem i⟩).1 _ (hmem k)
    rw [hf k, hs_dist_line _ _ _ hv] at h
    exact (le_abs_self _).trans h
  -- a remaining positive robot strictly inside the positive anchor
  obtain ⟨k0, hk0i, hk0l, hk0r⟩ : ∃ k0, k0 ≠ i ∧ k0 ≠ kl ∧ k0 ≠ kr := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, kl, kr} := by
      intro k _
      by_cases h1 : k = i
      · simp [h1]
      by_cases h2 : k = kl
      · simp [h2]
      simp [hcon k h1 h2]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h3 := Finset.card_le_three (a := i) (b := kl) (c := kr)
    omega
  have hk0pos : 0 < f k0 := by
    rcases lt_trichotomy (f k0) 0 with h | h | h
    · exact absurd (hfinj _ _ ((hneg k0 h).trans hfl.symm)) hk0l
    · exact absurd h (hnz k0)
    · exact h
  have hk0R : f k0 < radius (cfgAt r t) :=
    lt_of_le_of_ne (hle k0) (fun h => hk0r (hfinj _ _ (h.trans hfr.symm)))
  -- the closest remaining positive robot
  let T := Finset.univ.filter (fun k => k ≠ i ∧ 0 < f k)
  have hk0T : k0 ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0i, hk0pos⟩
  obtain ⟨j, hjT, hjmin⟩ := Finset.exists_min_image T f ⟨k0, hk0T⟩
  obtain ⟨-, hji, hfj⟩ := Finset.mem_filter.1 hjT
  have hjR : f j < radius (cfgAt r t) := lt_of_le_of_lt (hjmin k0 hk0T) hk0R
  -- departure
  obtain ⟨u, htu, -, hoth, hseg, hne, hpi⟩ := halfShort_depart hn hT r hI hF hturn
  have hcq : cross v (q - center (cfgAt r t)) ≠ 0 := by
    have hq := hturn.nominal
    rw [hxi] at hq
    exact hrst_cross_ne hv hR (ne_of_gt hai) hq
  have hqd : dist q (center (cfgAt r t)) = radius (cfgAt r t) / 3 := hturn.nominal.1
  have hside : ∀ p, p ∈ segment ℝ (r.posAt t i) q → p ≠ r.posAt t i →
      dist p (center (cfgAt r t)) ≤ radius (cfgAt r t) / 3 ∧
        0 < cross v (q - center (cfgAt r t)) * cross v (p - center (cfgAt r t)) :=
    fun p hp hpne => hrst_side (hf i) hturn.inside hqd hcq hp hpne
  have hsegu : r.posAt u i ∈ segment ℝ (r.posAt t i) q :=
    (convex_segment (r.posAt t i) q).segment_subset (left_mem_segment ℝ _ _) hturn.pending hseg
  obtain ⟨hud, hus⟩ := hside _ hsegu hne
  obtain ⟨hpd, hps⟩ := hside _ hturn.pending hturn.pending_ne
  refine ⟨u, j, f j, cross v (q - center (cfgAt r t)), htu.le, ?_, ?_⟩
  · refine ⟨hv, hR, fun h => hji h.symm, hfj, ⟨kl, ?_, ?_, hkl⟩, ⟨kr, ?_, ?_, hkr⟩, ?_⟩
    · intro h; rw [h] at hfl; linarith
    · intro h; rw [h] at hfl; linarith
    · intro h; rw [h] at hfr; linarith
    · intro h; rw [h] at hfr; linarith
    · intro k hki hkj
      rcases lt_trichotomy (f k) 0 with h | h | h
      · left
        rw [hf k, hneg k h, hsr_left]
      · exact absurd h (hnz k)
      · right
        refine ⟨f k, lt_of_le_of_ne (hjmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hki, h⟩))
          (fun h' => hkj (hfinj _ _ h').symm), hle k, hf k⟩
  · refine ⟨⟨hud, Or.inl hus⟩, ?_, ?_, ?_, ?_, fun k hki hkj => hoth k hki⟩
    · rw [hpi]
      exact ⟨hpd, Or.inl hps⟩
    · intro h
      rw [h, hsr_left, hst_cross_axis, mul_zero] at hus
      exact absurd hus (lt_irrefl _)
    · rw [(hoth j hji).1, hf j]
      exact left_mem_segment _ _ _
    · rw [(hoth j hji).2]
      exact left_mem_segment _ _ _

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
