module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Shared.DupSaTwoBalls
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a unit-disc robot sees some robot above it (sees_above, plane geometry)

Piece of hub task #3407 (`entrants_s2`, case S2 of Lemma 3.1, pp. 87-88).

Pure plane geometry. Prove sees_above: centres pairwise at distance ≥ 2, some robot strictly above robot d ⇒ d sees (SeesFatBoundary: a segment between the boundary circles missing every other closed unit disc) some robot e strictly above it. Hint: from p = top point of d, any disc meeting a segment that stays in {y > c d 1 + 1} (except at p) has its centre strictly above d (discs of robots not above d lie in {y ≤ c d 1 + 1} and touch that line only at their own top, ≠ p); then take a robot above d that is extremal for a suitable measure (e.g. first disc hit when rotating a ray from p), care with tangency points of touching discs. A degenerate counterexample is a finding: prove it, post it, give_up blocked.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1 (piece) | `sees_above` | PROVED (hub task #3441) |
| two unit discs at distance `≥ 2` share at most the midpoint | `sa_two_balls` | PROVED |
| a disc containing the top point of `d` is centred two units above `d` | `sa_top` | PROVED |

Proof (hub task #3441): `p` the top point of `d`, `e0` a robot above `d`.  The target `y0` is a
point of the disc of `e0` strictly above the line `y = p 1`, on a horizontal chord, chosen (the
chord is infinite) so that the ray `p → y0` passes through no midpoint of two centres, i.e. no
tangency point of two touching discs.  `z` is the first point of `[p, y0]` in a disc of a robot
`≠ d` (a minimum over a compact set); it lies in exactly one such disc, of a robot `e`, which is
above `d` (discs of the other robots lie in `{y ≤ p 1}` and contain `p` only when centred at
`c d + (0, 2)`).  The intermediate value theorem gives the boundary point `q` of `e` on `[p, z]`.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SeesAbove

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

theorem sa_dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_dsq x y

theorem sa_le1 {x y : P} (h : dist x y ≤ 1) : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_le1 h

theorem sa_ge2 {x y : P} (h : 2 ≤ dist x y) : 4 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_ge2 h

theorem sa_of_le1 {x y : P} (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1) : dist x y ≤ 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_of_le1 h

/-- Two closed unit discs with centres at distance `≥ 2` share at most the midpoint. -/
theorem sa_two_balls {z a b : P} (ha : dist z a ≤ 1) (hb : dist z b ≤ 1) (hab : 2 ≤ dist a b) :
    z 0 = (a 0 + b 0) / 2 ∧ z 1 = (a 1 + b 1) / 2 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_two_balls ha hb hab

/-- A unit disc at distance `≥ 2` from robot `d` containing the top point of `d` is centred
two units above `d`. -/
theorem sa_top {p cd cl : P} (hp0 : p 0 = cd 0) (hp1 : p 1 = cd 1 + 1) (h : dist p cl ≤ 1)
    (hs : 2 ≤ dist cd cl) : cl 0 = cd 0 ∧ cl 1 = cd 1 + 2 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_top hp0 hp1 h hs

/-- **A robot sees some robot above it** (plane geometry, unit discs, boundary sight): if the
centres are pairwise at distance at least `2` and some robot is strictly above robot `d`, then
`d` sees (`SeesFatBoundary`) some robot strictly above it. -/
theorem sees_above {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (d : Fin k) (h : ∃ e, c d 1 < c e 1) :
    ∃ e, e ≠ d ∧ c d 1 < c e 1 ∧ SeesFatBoundary c d e := by
  classical
  obtain ⟨e0, he0⟩ := h
  have he0d : e0 ≠ d := by rintro rfl; exact lt_irrefl _ he0
  set δ := min (c e0 1 - c d 1) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδe : δ ≤ c e0 1 - c d 1 := min_le_left _ _
  set p : P := !₂[c d 0, c d 1 + 1] with hpdef
  have hp0 : p 0 = c d 0 := by simp [p]
  have hp1 : p 1 = c d 1 + 1 := by simp [p]
  set Y : ℝ := c e0 1 + 1 - δ / 2 with hYdef
  have hY : p 1 < Y := by rw [hp1]; linarith
  let bad : Fin k × Fin k → ℝ := fun ab =>
    ((c ab.1 0 + c ab.2 0) / 2 - p 0) * (Y - p 1) / ((c ab.1 1 + c ab.2 1) / 2 - p 1)
      - c e0 0 + p 0
  obtain ⟨s, hs, hsbad⟩ := (Set.Icc_infinite (show (0 : ℝ) < δ / 2 by linarith)).exists_notMem_finset
    (Finset.univ.image bad)
  set y0 : P := !₂[c e0 0 + s, Y] with hy0def
  have hy00 : y0 0 = c e0 0 + s := by simp [y0]
  have hy01 : y0 1 = Y := by simp [y0]
  have hy0b : dist y0 (c e0) ≤ 1 := by
    apply sa_of_le1
    rw [hy00, hy01, hYdef]
    nlinarith [hs.1, hs.2]
  set L : ℝ → P := fun t => p + t • (y0 - p) with hLdef
  have hLi : ∀ t i, L t i = p i + t * (y0 i - p i) := by intro t i; simp [L]
  have hLc : Continuous L := by fun_prop
  set S : Set ℝ := Set.Icc 0 1 ∩ ⋃ l : Fin k, ⋃ (_ : l ≠ d), {t | dist (L t) (c l) ≤ 1} with hSdef
  have hUcl : IsClosed (⋃ l : Fin k, ⋃ (_ : l ≠ d), {t | dist (L t) (c l) ≤ 1}) :=
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ =>
      isClosed_le (hLc.dist continuous_const) continuous_const
  have hSc : IsCompact S := isCompact_Icc.inter_right hUcl
  have hmemS : ∀ t, t ∈ S ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ l, l ≠ d ∧ dist (L t) (c l) ≤ 1 := by
    intro t; simp [S]
  have hL1 : L 1 = y0 := by simp [L]
  have hSn : S.Nonempty := ⟨1, (hmemS 1).2 ⟨⟨zero_le_one, le_rfl⟩, e0, he0d, by rw [hL1]; exact hy0b⟩⟩
  obtain ⟨τ, hτS, hτmin⟩ := hSc.exists_isMinOn hSn continuous_id.continuousOn
  obtain ⟨hτI, e, hed, hze⟩ := (hmemS τ).1 hτS
  set z := L τ with hzdef
  -- the first point: any earlier point of the ray in a disc is `z`
  have hA : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ l, l ≠ d → dist (L (σ * τ)) (c l) ≤ 1 → σ * τ = τ := by
    intro σ hσ l hl hb
    have hst : σ * τ ≤ τ := by nlinarith [hσ.1, hσ.2, hτI.1]
    have hmem : σ * τ ∈ S := (hmemS _).2 ⟨⟨mul_nonneg hσ.1 hτI.1, le_trans hst hτI.2⟩, l, hl, hb⟩
    have h' : τ ≤ σ * τ := hτmin hmem
    linarith
  have hsep' : ∀ a b, a ≠ b → 4 ≤ (c a 0 - c b 0) ^ 2 + (c a 1 - c b 1) ^ 2 :=
    fun a b hab => sa_ge2 (hsep a b hab)
  -- no other disc contains `z`
  have hB : ∀ l, l ≠ d → l ≠ e → ¬ dist z (c l) ≤ 1 := by
    intro l hld hle hzl
    rcases eq_or_lt_of_le hτI.1 with h0 | hpos
    · have hzp : z = p := by rw [hzdef, ← h0]; simp [L]
      rw [hzp] at hze hzl
      obtain ⟨a0, a1⟩ := sa_top hp0 hp1 hze (hsep d e (Ne.symm hed))
      obtain ⟨b0, b1⟩ := sa_top hp0 hp1 hzl (hsep d l (Ne.symm hld))
      have := hsep' e l (Ne.symm hle)
      rw [a0, a1, b0, b1] at this
      norm_num at this
    · obtain ⟨m0, m1⟩ := sa_two_balls hze hzl (hsep e l (Ne.symm hle))
      have hz0 : z 0 = p 0 + τ * (c e0 0 + s - p 0) := by rw [hzdef, hLi, hy00]
      have hz1 : z 1 = p 1 + τ * (Y - p 1) := by rw [hzdef, hLi, hy01]
      apply hsbad
      rw [Finset.mem_image]
      refine ⟨(e, l), Finset.mem_univ _, ?_⟩
      show ((c e 0 + c l 0) / 2 - p 0) * (Y - p 1) / ((c e 1 + c l 1) / 2 - p 1)
        - c e0 0 + p 0 = s
      rw [← m0, ← m1, hz0, hz1]
      have hne : τ * (Y - p 1) ≠ 0 := (mul_pos hpos (by linarith)).ne'
      have hne2 : Y - p 1 ≠ 0 := by linarith
      field_simp
      ring
  -- `e` is above `d`
  have hC : c d 1 < c e 1 := by
    rcases eq_or_lt_of_le hτI.1 with h0 | hpos
    · have hzp : z = p := by rw [hzdef, ← h0]; simp [L]
      rw [hzp] at hze
      obtain ⟨-, a1⟩ := sa_top hp0 hp1 hze (hsep d e (Ne.symm hed))
      linarith
    · have hz1 : z 1 = p 1 + τ * (Y - p 1) := by rw [hzdef, hLi, hy01]
      have h1 := sa_le1 hze
      have hgt : p 1 < z 1 := by rw [hz1]; nlinarith
      by_contra hn
      rw [not_lt] at hn
      nlinarith [sq_nonneg (z 0 - c e 0)]
  -- the sphere point on `[p, z]`
  have hpd : dist p (c d) = 1 := by
    have h2 := sa_dsq p (c d)
    rw [hp0, hp1] at h2
    have h3 : dist p (c d) ^ 2 = 1 := by rw [h2]; ring
    nlinarith [dist_nonneg (x := p) (y := c d)]
  have hpe : 1 ≤ dist p (c e) := by
    have := hsep d e (Ne.symm hed)
    have := dist_triangle (c d) p (c e)
    rw [dist_comm (c d) p, hpd] at this
    linarith
  have hfc : Continuous fun θ : ℝ => dist (p + θ • (z - p)) (c e) :=
    (by fun_prop : Continuous fun θ : ℝ => p + θ • (z - p)).dist continuous_const
  have hf0 : dist (p + (0 : ℝ) • (z - p)) (c e) = dist p (c e) := by simp
  have hf1 : dist (p + (1 : ℝ) • (z - p)) (c e) = dist z (c e) := by simp
  obtain ⟨θ0, hθ0, hθ0e⟩ := intermediate_value_Icc' zero_le_one hfc.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (dist (p + (1 : ℝ) • (z - p)) (c e))
      (dist (p + (0 : ℝ) • (z - p)) (c e)) by rw [hf0, hf1]; exact ⟨hze, hpe⟩)
  have hzp' : z - p = τ • (y0 - p) := by rw [hzdef]; simp [L]
  refine ⟨e, hed, hC, p, Metric.mem_sphere.2 hpd, p + θ0 • (z - p), Metric.mem_sphere.2 hθ0e,
    fun l hld hle => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, hwb⟩
  have hq : p + θ0 • (z - p) ∈ segment ℝ p z := by
    rw [segment_eq_image']; exact ⟨θ0, hθ0, rfl⟩
  have hw' : w ∈ segment ℝ p z :=
    (convex_segment p z).segment_subset (left_mem_segment ℝ p z) hq hw
  rw [segment_eq_image'] at hw'
  obtain ⟨σ, hσ, rfl⟩ := hw'
  have hwL : p + σ • (z - p) = L (σ * τ) := by
    rw [hzp', smul_smul]
  rw [Metric.mem_closedBall] at hwb
  simp only at hwb
  rw [hwL] at hwb
  have heq := hA σ hσ l hld hwb
  have hzl : dist (L τ) (c l) ≤ 1 := by
    have h2 : L (σ * τ) = L τ := by rw [heq]
    rw [← h2]; exact hwb
  exact hB l hld hle hzl

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SeesAbove
