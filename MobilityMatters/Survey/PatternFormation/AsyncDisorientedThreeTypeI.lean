module

public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedThreeDefs
public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedThreeGeom
public import MobilityMatters.Survey.PatternFormation.Shared.SnapshotEqTriple
public import MobilityMatters.Survey.PatternFormation.Shared.ThreeTypeCommon
public import MobilityMatters.Survey.PatternFormation.Shared.TwosimCommon

@[expose] public section

/-!
# Pattern formation without agreement: three robots, patterns of types I and IV (split of hub task 1744)

`F` has a strictly longest side (`0 < aF`, `bF < cF`, collinear `F` included; type I) or a
double point `{A, B, B}` (`aF = 0`; type IV).  The rule is `ruleI`
(`AsyncDisorientedThreeDefs.lean`); design in the hub task 1744 notes (lane 2, 3 Dec 2026,
approved by the coordinator 4 Dec 2026).

| Statement | Lean name | Status |
| --- | --- | --- |
| [Cicerone2019Asynchronous] Thm 2, types I and IV: nonempty target sets with a certificate | `certI` | PROVED |

Suggested certificate.  `κ = kap F ∈ (0, 1/2]` (`1/2` for type IV); sides `a ≤ b ≤ c` of the
configuration.  `Good c`: `c` injective and not equilateral, or (type IV) exactly two robots at
one point.  `measure`: `0` if similar to `F` (or a double point), `1` in `K` (`KShape`),
`2` in `E2` or `E3`, `3` in `E1`.  Facts to prove (helper lemmas in this file):
* `KShape κ x p q ↔ c - b ≥ κ a` for injective triangles; the shapes are covered by `K`, `E1`,
  `E2`, `E3` and the equilateral one, with exactly one mover outside the equilateral case; the
  non-movers get `{own}` (`threeT_snapshot`, `rule_symm`).
* `Kpq = {z | InKpq κ z p q}` is convex (sublevel set of `z ↦ dist z q + κ dist z p` and of its
  mirror); `z ∈ Kpq \ {p, q}` makes `pq` strictly longest; `Cand F p q` is finite, nonempty for
  `p ≠ q` and inside `Kpq` (type I: `κ ≤ (cF - bF)/aF`; type IV: `Cand F p q = {p, q}`).  With
  `nearest_persist`: along an L-move the mover keeps its chosen target, the base robots stay.
* `E1`: moving perpendicular to `pq` away from it, `|dist z p - dist z q|` does not increase,
  the legs grow, height `< 2|pq|` until arrival; arrival is in `E2`.
* `E2`: on the line through `x` parallel to `pq`, `dist t p - dist t q` is strictly increasing in
  the direction `q - p`, tends to `±|pq|`, so `e2Targets` has one point per allowed side (two
  only for an isosceles `x`, the adversary's choice); after the first step only one side is
  allowed; arrival has `c - b = κ a` (in `K`).
* `E3`: `ray_path` with `ℓ = |pq|/(1+κ)`; arrival has `c - b = κ a` (in `K`).
* `start`: `leader_not_equilateral`.  Nonemptiness: `Cand` nonempty, `e2Targets` nonempty
  (intermediate value theorem), `ray_path`.

Proof as written (hub task 2862).  `Good` is `GoodI` (injective and not equilateral, or for
type IV two robots at one point and the third elsewhere); `measure` is `measI` (`0` when every
robot stays, `1` in `K`, `3` when some robot is in `E1`, `2` otherwise).  The `E2` target is
explicit (`tI_V`, no intermediate value theorem).  The candidates are characterised by their
distances to `p`, `q` (`cand_iffI`: `{|tp|, |tq|} = {r aF, r bF}` with `r = |pq|/cF`, by SSS with
the reflection in the line `pq`; `cand_iffIV`: `Cand F p q = {p, q}`).  A good configuration in
which nobody moves is in `K` with the robot opposite the longest side on a candidate
(`final_tri`): outside `K` the robot opposite the unique shortest side (`E1`/`E2`) or the apex
over a longer base (`E3`) moves (`moves_of`).
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule.Three

open MobilityMatters.Plane

/-! ## Helper lemmas (hub task 2862, session 1): `K` region, `E1`, `E2`, `E3` moves -/

/-- The distance to a point is convex along a convex combination. -/
theorem tI_dist_comb_le (x y q : P) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    dist (a • x + b • y) q ≤ a * dist x q + b * dist y q := by
  have e : a • (x - q) + b • (y - q) = a • x + b • y - (a + b) • q := by
    rw [add_smul]; simp only [smul_sub]; abel
  rw [hab, one_smul] at e
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← e]
  calc ‖a • (x - q) + b • (y - q)‖ ≤ ‖a • (x - q)‖ + ‖b • (y - q)‖ := norm_add_le _ _
    _ = a * ‖x - q‖ + b * ‖y - q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- `Kpq` is convex. -/
theorem inKpq_convex {κ : ℝ} (hκ : 0 ≤ κ) (p q : P) : Convex ℝ {z | InKpq κ z p q} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have dq := tI_dist_comb_le x y q a b ha hb hab
  have dp := tI_dist_comb_le x y p a b ha hb hab
  have k1 := mul_le_mul_of_nonneg_left dp hκ
  have k2 := mul_le_mul_of_nonneg_left dq hκ
  have a1 := mul_le_mul_of_nonneg_left hx1 ha
  have a2 := mul_le_mul_of_nonneg_left hx2 ha
  have b1 := mul_le_mul_of_nonneg_left hy1 hb
  have b2 := mul_le_mul_of_nonneg_left hy2 hb
  refine ⟨?_, ?_⟩
  · have : a * dist p q + b * dist p q = dist p q := by rw [← add_mul, hab, one_mul]
    nlinarith only [dq, k1, a1, b1, this]
  · have : a * dist p q + b * dist p q = dist p q := by rw [← add_mul, hab, one_mul]
    nlinarith only [dp, k2, a2, b2, this]

/-- A point of `Kpq` other than `p` is strictly nearer to `q` than `p` is. -/
theorem tI_lens_q {κ : ℝ} (hκ : 0 < κ) {z p q : P} (h : InKpq κ z p q) (hzp : z ≠ p) :
    dist z q < dist p q := by
  have := mul_pos hκ (dist_pos.mpr hzp)
  linarith [h.1]

/-- A point of `Kpq` other than `q` is strictly nearer to `p` than `q` is. -/
theorem tI_lens_p {κ : ℝ} (hκ : 0 < κ) {z p q : P} (h : InKpq κ z p q) (hzq : z ≠ q) :
    dist z p < dist p q := by
  have := mul_pos hκ (dist_pos.mpr hzq)
  linarith [h.2]

/-- `x` is not in `Kpq` when `pq` is not longer than `xp` (and `x ≠ q`). -/
theorem tI_not_inKpq_of_le {κ : ℝ} (hκ : 0 < κ) {x p q : P} (hxq : x ≠ q)
    (h : dist p q ≤ dist x p) : ¬ InKpq κ x p q := by
  intro hk
  have := mul_pos hκ (dist_pos.mpr hxq)
  linarith [hk.2]

/-- `x` is not in `Kpq` when `pq` is not longer than `xq` (and `x ≠ p`). -/
theorem tI_not_inKpq_of_le' {κ : ℝ} (hκ : 0 < κ) {x p q : P} (hxp : x ≠ p)
    (h : dist p q ≤ dist x q) : ¬ InKpq κ x p q := by
  intro hk
  have := mul_pos hκ (dist_pos.mpr hxp)
  linarith [hk.1]

/-- `Kpq` is symmetric in `p`, `q`. -/
theorem tI_inKpq_swap (κ : ℝ) (x p q : P) : InKpq κ x p q ↔ InKpq κ x q p := by
  simp only [InKpq, dist_comm q p]
  exact and_comm

/-- The foot of the perpendicular: `x - foot` is orthogonal to `q - p`. -/
theorem tI_foot_inner (x p q : P) (hpq : p ≠ q) :
    inner ℝ (x - foot x p q) (q - p) = 0 := by
  have hn : ‖q - p‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]; exact fun h => hpq h.symm
  unfold foot
  rw [show x - (p + (inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2) • (q - p)) =
      (x - p) - (inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2) • (q - p) by abel,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- `foot - p` is a multiple of `q - p`. -/
theorem tI_foot_sub (x p q : P) (y : P) (hy : y = p ∨ y = q) :
    ∃ c : ℝ, foot x p q - y = c • (q - p) := by
  rcases hy with h | h <;> rw [h]
  · exact ⟨_, by unfold foot; abel⟩
  · refine ⟨inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2 - 1, ?_⟩
    unfold foot
    rw [sub_smul, one_smul]; abel

/-- Pythagoras along the perpendicular through `x`. -/
theorem tI_perp_sq (x p q : P) (hpq : p ≠ q) (s : ℝ) (y : P) (hy : y = p ∨ y = q) :
    dist (foot x p q + s • (x - foot x p q)) y ^ 2 =
      dist (foot x p q) y ^ 2 + s ^ 2 * height x p q ^ 2 := by
  obtain ⟨c, hc⟩ := tI_foot_sub x p q y hy
  have hi := tI_foot_inner x p q hpq
  have h0 : inner ℝ (foot x p q - y) (x - foot x p q) = 0 := by
    rw [hc, real_inner_smul_left, real_inner_comm, hi, mul_zero]
  rw [dist_eq_norm, dist_eq_norm, height, dist_eq_norm,
    show foot x p q + s • (x - foot x p q) - y = (foot x p q - y) + s • (x - foot x p q) by abel,
    norm_add_sq_real, real_inner_smul_right, h0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The foot does not move along the perpendicular. -/
theorem tI_foot_perp (x p q : P) (hpq : p ≠ q) (s : ℝ) :
    foot (foot x p q + s • (x - foot x p q)) p q = foot x p q := by
  have hi := tI_foot_inner x p q hpq
  have he : inner ℝ (foot x p q + s • (x - foot x p q) - p) (q - p) =
      inner ℝ (x - p) (q - p) := by
    rw [show foot x p q + s • (x - foot x p q) - p =
        (x - p) + (s - 1) • (x - foot x p q) by rw [sub_smul, one_smul]; abel,
      inner_add_left, real_inner_smul_left, hi, mul_zero, add_zero]
  conv_lhs => rw [foot, he]
  rfl

/-- The height along the perpendicular. -/
theorem tI_height_perp (x p q : P) (hpq : p ≠ q) {s : ℝ} (hs : 0 ≤ s) :
    height (foot x p q + s • (x - foot x p q)) p q = s * height x p q := by
  rw [height, tI_foot_perp x p q hpq, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hs, height, dist_eq_norm]

/-- For nonnegative `b`, the order is determined by the squares: if `a ^ 2 ≤ b ^ 2` then `a ≤ b`. Only `hb : 0 ≤ b` is needed; the hypothesis `_ha : 0 ≤ a` is redundant and unused by the proof. -/
theorem tI_sq_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hba
  push Not at hba
  have hp := mul_pos (sub_pos.mpr hba) (show 0 < a + b by linarith)
  nlinarith only [h, hp]

/-- `|A - B| ≤ |X - Y|` when `A² - B² = X² - Y²` and `A ≥ X`, `B ≥ Y` (all nonnegative). -/
theorem tI_abs_diff_le {A B X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hA : X ≤ A) (hB : Y ≤ B)
    (hsq : A ^ 2 - B ^ 2 = X ^ 2 - Y ^ 2) : |A - B| ≤ |X - Y| := by
  have hAB : 0 ≤ A + B := by linarith
  have hXY : 0 ≤ X + Y := by linarith
  have e : |A - B| * (A + B) = |X - Y| * (X + Y) := by
    rw [← abs_of_nonneg hAB, ← abs_mul, ← abs_of_nonneg hXY, ← abs_mul]
    congr 1
    linear_combination hsq
  rcases eq_or_lt_of_le hAB with h0 | h0
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    rw [hA0, hB0, sub_self, abs_zero]
    exact abs_nonneg _
  · have hle : |X - Y| * (X + Y) ≤ |X - Y| * (A + B) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact le_of_mul_le_mul_right (e ▸ hle) h0

/-- **The `E1` move.**  Moving perpendicular to `pq`, away from it, up to height `2|pq|`: the
target does not change, the height grows (strictly below `2|pq|` before arrival), both legs grow
and `|dist z p - dist z q|` does not increase. -/
theorem tI_e1_path (x p q : P) (hpq : p ≠ q) (hh : 0 < height x p q)
    (hlow : height x p q < 2 * dist p q) :
    height (e1Target x p q) p q = 2 * dist p q ∧
    ∀ z ∈ segment ℝ x (e1Target x p q),
      e1Target z p q = e1Target x p q ∧ height x p q ≤ height z p q ∧
      (z ≠ e1Target x p q → height z p q < 2 * dist p q) ∧
      dist x p ≤ dist z p ∧ dist x q ≤ dist z q ∧
      |dist z p - dist z q| ≤ |dist x p - dist x q| := by
  set f := foot x p q with hf
  set h := height x p q with hhdef
  set k := 2 * dist p q / h with hk
  have hk1 : 1 < k := by rw [hk, lt_div_iff₀ hh]; linarith
  have hk0 : 0 ≤ k := by linarith
  have hg : e1Target x p q = f + k • (x - f) := rfl
  have hx1 : f + (1 : ℝ) • (x - f) = x := by rw [one_smul]; abel
  refine ⟨?_, ?_⟩
  · rw [hg, tI_height_perp x p q hpq hk0, hk]
    field_simp
    rfl
  intro z hz
  rw [segment_eq_image] at hz
  obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hz
  simp only
  set s := 1 - a + a * k with hs
  have hs1 : 1 ≤ s := by rw [hs]; nlinarith
  have hsk : s ≤ k := by rw [hs]; nlinarith
  have hz : (1 - a) • x + a • e1Target x p q = f + s • (x - f) := by
    rw [hg, hs]; module
  rw [hz]
  have hs0 : 0 ≤ s := by linarith
  have hhz := tI_height_perp x p q hpq hs0
  have hfz := tI_foot_perp x p q hpq s
  have sqz (y : P) (hy : y = p ∨ y = q) := tI_perp_sq x p q hpq s y hy
  have sqx (y : P) (hy : y = p ∨ y = q) := tI_perp_sq x p q hpq 1 y hy
  rw [hx1] at sqx
  have hmono (y : P) (hy : y = p ∨ y = q) : dist x y ≤ dist (f + s • (x - f)) y := by
    apply tI_sq_le dist_nonneg dist_nonneg
    rw [sqz y hy, sqx y hy]
    have : 1 ≤ s ^ 2 := by nlinarith
    have : 0 ≤ h ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨?_, ?_, ?_, hmono p (Or.inl rfl), hmono q (Or.inr rfl), ?_⟩
  · show foot _ p q + (2 * dist p q / height _ p q) • (_ - foot _ p q) = f + k • (x - f)
    rw [hfz, hhz, add_sub_cancel_left, smul_smul, hk, ← hhdef]
    congr 2
    field_simp
  · rw [hhz]; nlinarith
  · intro hne
    rw [hhz]
    have hsk' : s < k := by
      rcases eq_or_lt_of_le hsk with he | he
      · exact absurd (by rw [hg, he]) hne
      · exact he
    calc s * h < k * h := mul_lt_mul_of_pos_right hsk' hh
      _ = 2 * dist p q := by rw [hk]; field_simp
  · apply tI_abs_diff_le dist_nonneg dist_nonneg (hmono p (Or.inl rfl)) (hmono q (Or.inr rfl))
    rw [sqz p (Or.inl rfl), sqz q (Or.inr rfl), sqx p (Or.inl rfl), sqx q (Or.inr rfl)]
    ring

/-- The auxiliary increasing function of the `E2` analysis. -/
noncomputable def tI_H (h L u : ℝ) : ℝ := u ^ 2 + 4 * h ^ 2 * u ^ 2 / (L ^ 2 - u ^ 2)

/-- `tI_H h L ·` is strictly increasing on `u` between `0` and `L`: from `0 ≤ u1`, `u1 < u2` and `u2 < L` it concludes `tI_H h L u1 < tI_H h L u2`. The bound `u2 < L` keeps both denominators `L ^ 2 - u ^ 2` positive. -/
theorem tI_H_strict {h L u1 u2 : ℝ} (h1 : 0 ≤ u1) (h12 : u1 < u2) (h2 : u2 < L) :
    tI_H h L u1 < tI_H h L u2 := by
  have hsq : u1 ^ 2 < u2 ^ 2 := by nlinarith
  have hd1 : 0 < L ^ 2 - u2 ^ 2 := by nlinarith
  have hd2 : L ^ 2 - u2 ^ 2 ≤ L ^ 2 - u1 ^ 2 := by linarith
  have : 4 * h ^ 2 * u1 ^ 2 / (L ^ 2 - u1 ^ 2) ≤ 4 * h ^ 2 * u2 ^ 2 / (L ^ 2 - u2 ^ 2) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq.le (by positivity)) hd1 hd2
  unfold tI_H
  linarith

/-- The purely algebraic identity relating the two squared distances `A ^ 2` and `B ^ 2`, given by `hA` and `hB`, to the difference `A - B`. It rewrites `4 * v ^ 2 * (L ^ 2 - (A - B) ^ 2)` as `(A - B) ^ 2 * (4 * h ^ 2 + L ^ 2 - (A - B) ^ 2)`; no sign or size hypotheses on `h`, `L`, `v`, `A` or `B` are needed. -/
theorem tI_hyp_identity {h L v A B : ℝ} (hA : A ^ 2 = h ^ 2 + (v + L / 2) ^ 2)
    (hB : B ^ 2 = h ^ 2 + (v - L / 2) ^ 2) :
    4 * v ^ 2 * (L ^ 2 - (A - B) ^ 2) = (A - B) ^ 2 * (4 * h ^ 2 + L ^ 2 - (A - B) ^ 2) := by
  linear_combination (2 * (A - B) ^ 2 - (4 * v * L + (A ^ 2 - h ^ 2 - (v + L / 2) ^ 2) -
      (B ^ 2 - h ^ 2 - (v - L / 2) ^ 2))) * hA +
    (2 * (A - B) ^ 2 + (4 * v * L + (A ^ 2 - h ^ 2 - (v + L / 2) ^ 2) -
      (B ^ 2 - h ^ 2 - (v - L / 2) ^ 2))) * hB

/-- If `A` and `B` are the distances from a point at height `h` and lateral offset `v` to the endpoints of a base of length `L` (recorded by `hA` and `hB`), and `0 < h`, `0 < L`, `0 ≤ v`, `0 ≤ A` and `0 ≤ B`, then `0 ≤ A - B`, `A - B < L`, and `tI_H h L (A - B) = 4 * v ^ 2`. -/
theorem tI_H_eq_four_sq {h L v A B : ℝ} (hh : 0 < h) (hL : 0 < L) (hv : 0 ≤ v)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : A ^ 2 = h ^ 2 + (v + L / 2) ^ 2) (hB : B ^ 2 = h ^ 2 + (v - L / 2) ^ 2) :
    0 ≤ A - B ∧ A - B < L ∧ tI_H h L (A - B) = 4 * v ^ 2 := by
  have hAB : B ≤ A := tI_sq_le hB0 hA0 (by nlinarith)
  have hlt : A - B < L := by
    by_contra hc
    push Not at hc
    have h1 : B ^ 2 + 2 * B * L + L ^ 2 ≤ A ^ 2 := by nlinarith
    have h2 : B ≤ v - L / 2 := by nlinarith
    have h3 : B ^ 2 ≤ (v - L / 2) ^ 2 := by nlinarith
    nlinarith
  refine ⟨by linarith, hlt, ?_⟩
  have hden : 0 < L ^ 2 - (A - B) ^ 2 := by nlinarith
  have hid := tI_hyp_identity hA hB
  have h4 : 4 * v ^ 2 = (A - B) ^ 2 * (4 * h ^ 2 + L ^ 2 - (A - B) ^ 2) / (L ^ 2 - (A - B) ^ 2) := by
    rw [eq_div_iff hden.ne']; linarith
  rw [h4]
  unfold tI_H
  field_simp
  ring

/-- The parameter of the `E2` target. -/
noncomputable def tI_V (h L d : ℝ) : ℝ := Real.sqrt (tI_H h L d / 4)

/-- The parameter `tI_V h L d`, defined as `Real.sqrt (tI_H h L d / 4)`, is positive when `0 < d < L`, and satisfies `tI_H h L d = 4 * tI_V h L d ^ 2`. -/
theorem tI_V_spec {h L d : ℝ} (hd : 0 < d) (hdL : d < L) :
    0 < tI_V h L d ∧ tI_H h L d = 4 * tI_V h L d ^ 2 := by
  have hden : 0 < L ^ 2 - d ^ 2 := by nlinarith
  have hpos : 0 < tI_H h L d := by
    unfold tI_H
    have : 0 ≤ 4 * h ^ 2 * d ^ 2 / (L ^ 2 - d ^ 2) := div_nonneg (by positivity) hden.le
    nlinarith
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩
  rw [tI_V, Real.sq_sqrt (by linarith)]
  ring

/-- On the side `v ≥ 0`: `A - B = d` exactly at `v = V`, and `A - B < d` exactly for `v < V`. -/
theorem tI_side_pos {h L d v A B : ℝ} (hh : 0 < h) (hL : 0 < L) (hd : 0 < d) (hdL : d < L)
    (hv : 0 ≤ v) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : A ^ 2 = h ^ 2 + (v + L / 2) ^ 2) (hB : B ^ 2 = h ^ 2 + (v - L / 2) ^ 2) :
    (A - B = d ↔ v = tI_V h L d) ∧ (A - B < d ↔ v < tI_V h L d) := by
  obtain ⟨φ0, φL, hH⟩ := tI_H_eq_four_sq hh hL hv hA0 hB0 hA hB
  obtain ⟨hV, hHV⟩ := tI_V_spec (h := h) hd hdL
  set V := tI_V h L d
  have lt_of (hφ : A - B < d) : v < V := by
    have := tI_H_strict (h := h) φ0 hφ hdL
    rw [hH, hHV] at this
    nlinarith
  have gt_of (hφ : d < A - B) : V < v := by
    have := tI_H_strict (h := h) hd.le hφ φL
    rw [hH, hHV] at this
    nlinarith
  refine ⟨⟨fun he => ?_, fun he => ?_⟩, ⟨lt_of, fun hlt => ?_⟩⟩
  · rw [he] at hH
    have : v ^ 2 = V ^ 2 := by linarith
    nlinarith
  · rcases lt_trichotomy (A - B) d with h1 | h1 | h1
    · exact absurd (lt_of h1) (by rw [he]; exact lt_irrefl _)
    · exact h1
    · exact absurd (gt_of h1) (by rw [he]; exact lt_irrefl _)
  · by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hc with h1 | h1
    · rw [h1, hH] at hHV
      have : v ^ 2 = V ^ 2 := by linarith
      nlinarith
    · exact absurd (gt_of h1) (not_lt.mpr hlt.le)

/-- `B ≤ A` exactly when `0 ≤ v`. -/
theorem tI_side_sign {h L v A B : ℝ} (hL : 0 < L) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : A ^ 2 = h ^ 2 + (v + L / 2) ^ 2) (hB : B ^ 2 = h ^ 2 + (v - L / 2) ^ 2) :
    (B ≤ A ↔ 0 ≤ v) ∧ (A ≤ B ↔ v ≤ 0) := by
  have e : A ^ 2 - B ^ 2 = 2 * v * L := by rw [hA, hB]; ring
  constructor
  · constructor
    · intro hle; by_contra hc; push Not at hc; nlinarith
    · intro hv; exact tI_sq_le hB0 hA0 (by nlinarith)
  · constructor
    · intro hle; by_contra hc; push Not at hc; nlinarith
    · intro hv; exact tI_sq_le hA0 hB0 (by nlinarith)

/-- The parameter of the foot of `x` on the line `pq`. -/
noncomputable def tI_pc (x p q : P) : ℝ := inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2

/-- Distances along the parallel to `pq` through `x`. -/
theorem tI_par_sq (x p q : P) (hpq : p ≠ q) (s : ℝ) :
    dist (x + s • (q - p)) p ^ 2 = height x p q ^ 2 + ((tI_pc x p q + s) * dist p q) ^ 2 ∧
    dist (x + s • (q - p)) q ^ 2 =
      height x p q ^ 2 + ((tI_pc x p q + s - 1) * dist p q) ^ 2 := by
  have hi := tI_foot_inner x p q hpq
  have hf : foot x p q = p + tI_pc x p q • (q - p) := rfl
  have hn : ‖q - p‖ = dist p q := by rw [dist_comm, dist_eq_norm]
  have key (c' : ℝ) (y : P) (hy : x + s • (q - p) - y = (x - foot x p q) + c' • (q - p)) :
      dist (x + s • (q - p)) y ^ 2 = height x p q ^ 2 + (c' * dist p q) ^ 2 := by
    rw [dist_eq_norm, hy, norm_add_sq_real, real_inner_smul_right, hi, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, height, dist_eq_norm, hn]
    ring
  constructor
  · apply key; rw [hf, add_smul]; abel
  · apply key; rw [hf, sub_smul, add_smul, one_smul]; abel

/-- The foot moves with `x` along the parallel to `pq`. -/
theorem tI_foot_par (x p q : P) (hpq : p ≠ q) (s : ℝ) :
    foot (x + s • (q - p)) p q = foot x p q + s • (q - p) := by
  have hn : ‖q - p‖ ^ 2 ≠ 0 := by
    have : q - p ≠ 0 := sub_ne_zero.mpr (fun h => hpq h.symm)
    positivity
  unfold foot
  rw [show x + s • (q - p) - p = (x - p) + s • (q - p) by abel, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, add_div, mul_div_cancel_right₀ _ hn,
    add_smul]
  abel

/-- The height does not change along the parallel to `pq`. -/
theorem tI_height_par (x p q : P) (hpq : p ≠ q) (s : ℝ) :
    height (x + s • (q - p)) p q = height x p q := by
  rw [height, height, tI_foot_par x p q hpq, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

/-- The legs are at least the height. -/
theorem tI_height_le (x p q : P) (hpq : p ≠ q) :
    height x p q ≤ dist x p ∧ height x p q ≤ dist x q := by
  have h := tI_par_sq x p q hpq 0
  simp only [zero_smul, add_zero] at h
  have h0 : 0 ≤ height x p q := dist_nonneg
  exact ⟨tI_sq_le h0 dist_nonneg (by rw [h.1]; nlinarith [sq_nonneg ((tI_pc x p q + 0) * dist p q)]),
    tI_sq_le h0 dist_nonneg (by rw [h.2]; nlinarith [sq_nonneg ((tI_pc x p q + 0 - 1) * dist p q)])⟩

/-- **The `E2` move.**  For `x` off the line `pq` with `|xp - xq| < κ|pq|` (`0 < κ < 1`), the
`E2` targets are nonempty, each has `||gp| - |gq|| = κ|pq|` and the height of `x`, and from every
point `z` strictly between `x` and a target `g` the only target is `g`, with
`|zp - zq| < κ|pq|` and the same height. -/
theorem tI_e2_path {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (x p q : P) (hpq : p ≠ q)
    (hh : 0 < height x p q) (hx : |dist x p - dist x q| < κ * dist p q) :
    (e2Targets κ x p q).Nonempty ∧
    ∀ g ∈ e2Targets κ x p q, |dist g p - dist g q| = κ * dist p q ∧
      height g p q = height x p q ∧
      ∀ z ∈ segment ℝ x g, z ≠ x → z ≠ g →
        e2Targets κ z p q = {g} ∧ |dist z p - dist z q| < κ * dist p q ∧
        height z p q = height x p q := by
  set L := dist p q with hLdef
  have hL : 0 < L := dist_pos.mpr hpq
  set h := height x p q with hhdef
  set c := tI_pc x p q with hcdef
  set d := κ * L with hddef
  have hd : 0 < d := mul_pos hκ0 hL
  have hdL : d < L := by rw [hddef]; nlinarith
  set V := tI_V h L d with hVdef
  obtain ⟨hV, -⟩ := tI_V_spec (h := h) hd hdL
  set pt : ℝ → P := fun s => x + s • (q - p) with hpt
  set vv : ℝ → ℝ := fun s => (c + s - 1 / 2) * L with hvv
  have hA (s : ℝ) : dist (pt s) p ^ 2 = h ^ 2 + (vv s + L / 2) ^ 2 := by
    simp only [hpt, hvv]; rw [(tI_par_sq x p q hpq s).1]; ring
  have hB (s : ℝ) : dist (pt s) q ^ 2 = h ^ 2 + (vv s - L / 2) ^ 2 := by
    simp only [hpt, hvv]; rw [(tI_par_sq x p q hpq s).2]; ring
  have pos (s : ℝ) (hs : 0 ≤ vv s) :=
    tI_side_pos hh hL hd hdL hs dist_nonneg dist_nonneg (hA s) (hB s)
  have neg (s : ℝ) (hs : vv s ≤ 0) :=
    tI_side_pos (A := dist (pt s) q) (B := dist (pt s) p) hh hL hd hdL (neg_nonneg.mpr hs)
      dist_nonneg dist_nonneg (by rw [hB s]; ring) (by rw [hA s]; ring)
  have sgn (s : ℝ) := tI_side_sign hL dist_nonneg dist_nonneg (hA s) (hB s)
  have hpt0 : pt 0 = x := by simp [hpt]
  have hshift (s s' : ℝ) : pt s + s' • (q - p) = pt (s + s') := by
    simp only [hpt, add_smul]; abel
  have hinj (s s' : ℝ) (he : vv s = vv s') : pt s = pt s' := by
    have : s = s' := by
      simp only [hvv] at he
      have := mul_right_cancel₀ hL.ne' he
      linarith
    rw [this]
  have hvlin (a s : ℝ) : vv (a * s) = (1 - a) * vv 0 + a * vv s := by simp only [hvv]; ring
  have hseg (a s : ℝ) : (1 - a) • x + a • pt s = pt (a * s) := by
    simp only [hpt, mul_smul]; module
  -- the start lies strictly between `-V` and `V`
  have hx' : |dist (pt 0) p - dist (pt 0) q| < d := by rw [hpt0]; exact hx
  have hstart : -V < vv 0 ∧ vv 0 < V := by
    rcases le_total 0 (vv 0) with h0 | h0
    · have hge := (sgn 0).1.mpr h0
      rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hx'
      exact ⟨by linarith, (pos 0 h0).2.mp hx'⟩
    · have hle := (sgn 0).2.mpr h0
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hx'
      have := (neg 0 h0).2.mp hx'
      exact ⟨by linarith, by linarith⟩
  -- membership in the target set from a point of the line
  have hmemE (s0 : ℝ) (t : P) : t ∈ e2Targets κ (pt s0) p q ↔ ∃ s, t = pt (s0 + s) ∧
      ((dist (pt s0) q ≤ dist (pt s0) p ∧ dist (pt (s0 + s)) p - dist (pt (s0 + s)) q = d) ∨
        (dist (pt s0) p ≤ dist (pt s0) q ∧
          dist (pt (s0 + s)) q - dist (pt (s0 + s)) p = d)) := by
    change (∃ s : ℝ, t = pt s0 + s • (q - p) ∧ _) ↔ _
    simp only [hshift]
    constructor
    · rintro ⟨s, rfl, hs⟩; exact ⟨s, rfl, hs⟩
    · rintro ⟨s, rfl, hs⟩; exact ⟨s, rfl, hs⟩
  rw [← hpt0]
  refine ⟨?_, ?_⟩
  · rcases le_total 0 (vv 0) with h0 | h0
    · refine ⟨pt (0 + (V / L + 1 / 2 - c)), (hmemE 0 _).mpr ⟨_, rfl, Or.inl ⟨(sgn 0).1.mpr h0, ?_⟩⟩⟩
      have hv : vv (0 + (V / L + 1 / 2 - c)) = V := by
        simp only [hvv]; field_simp; ring
      exact (pos _ (by rw [hv]; exact hV.le)).1.mpr hv
    · refine ⟨pt (0 + (-V / L + 1 / 2 - c)), (hmemE 0 _).mpr ⟨_, rfl, Or.inr ⟨(sgn 0).2.mpr h0, ?_⟩⟩⟩
      have hv : vv (0 + (-V / L + 1 / 2 - c)) = -V := by
        simp only [hvv]; field_simp; ring
      exact (neg _ (by rw [hv]; linarith)).1.mpr (by rw [hv]; ring)
  intro g hg
  obtain ⟨s, rfl, hcase⟩ := (hmemE 0 g).mp hg
  simp only [zero_add] at hcase ⊢
  -- the parameter of the target
  have hvs : (0 ≤ vv 0 ∧ vv s = V ∧ dist (pt s) p - dist (pt s) q = d) ∨
      (vv 0 ≤ 0 ∧ vv s = -V ∧ dist (pt s) q - dist (pt s) p = d) := by
    rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hs0 : 0 ≤ vv s := (sgn s).1.mp (by linarith)
      exact Or.inl ⟨(sgn 0).1.mp h0, (pos s hs0).1.mp h1, h1⟩
    · have hs0 : vv s ≤ 0 := (sgn s).2.mp (by linarith)
      have := (neg s hs0).1.mp h1
      exact Or.inr ⟨(sgn 0).2.mp h0, by linarith, h1⟩
  have hheight (s' : ℝ) : height (pt s') p q = h := tI_height_par x p q hpq s'
  refine ⟨?_, hheight s, ?_⟩
  · rcases hvs with ⟨-, -, h1⟩ | ⟨-, -, h1⟩
    · rw [h1, abs_of_pos hd]
    · rw [abs_sub_comm, h1, abs_of_pos hd]
  intro z hz hzx hzg
  rw [segment_eq_image] at hz
  obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hz
  simp only [hpt0, hseg] at hzx hzg ⊢
  have ha0' : a ≠ 0 := by
    rintro rfl; apply hzx; simp [hpt0]
  have ha1' : a ≠ 1 := by
    rintro rfl; apply hzg; simp
  have ha0'' : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha0')
  have ha1'' : a < 1 := lt_of_le_of_ne ha1 ha1'
  refine ⟨?_, ?_, hheight _⟩
  · ext t
    rw [hmemE, Set.mem_singleton_iff]
    rcases hvs with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩
    · have hz0 : 0 < vv (a * s) := by rw [hvlin, h1]; nlinarith
      constructor
      · rintro ⟨s', rfl, (⟨-, h2⟩ | ⟨h2, -⟩)⟩
        · have hs0 : 0 ≤ vv (a * s + s') := (sgn _).1.mp (by linarith)
          exact hinj _ _ (((pos _ hs0).1.mp h2).trans h1.symm)
        · exact absurd ((sgn _).2.mp h2) (not_le.mpr hz0)
      · rintro rfl
        refine ⟨s - a * s, by ring_nf, Or.inl ⟨(sgn _).1.mpr hz0.le, ?_⟩⟩
        rw [show a * s + (s - a * s) = s by ring]
        exact (pos s (by rw [h1]; exact hV.le)).1.mpr h1
    · have hz0 : vv (a * s) < 0 := by rw [hvlin, h1]; nlinarith
      constructor
      · rintro ⟨s', rfl, (⟨h2, -⟩ | ⟨-, h2⟩)⟩
        · exact absurd ((sgn _).1.mp h2) (not_le.mpr hz0)
        · have hs0 : vv (a * s + s') ≤ 0 := (sgn _).2.mp (by linarith)
          have := (neg _ hs0).1.mp h2
          exact hinj _ _ (by rw [h1]; linarith)
      · rintro rfl
        refine ⟨s - a * s, by ring_nf, Or.inr ⟨(sgn _).2.mpr hz0.le, ?_⟩⟩
        rw [show a * s + (s - a * s) = s by ring]
        exact (neg s (by rw [h1]; linarith)).1.mpr (by rw [h1]; ring)
  · rcases hvs with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩
    · have hz0 : 0 ≤ vv (a * s) := by rw [hvlin, h1]; nlinarith
      have hzV : vv (a * s) < V := by rw [hvlin, h1]; nlinarith [hstart.2]
      rw [abs_of_nonneg (sub_nonneg.mpr ((sgn _).1.mpr hz0))]
      exact (pos _ hz0).2.mpr hzV
    · have hz0 : vv (a * s) ≤ 0 := by rw [hvlin, h1]; nlinarith
      have hzV : -vv (a * s) < V := by rw [hvlin, h1]; nlinarith [hstart.1]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((sgn _).2.mpr hz0))]
      exact (neg _ hz0).2.mpr hzV

/-- **The `K` move stays in `Kpq`.**  On the segment between two points of `Kpq` other than
`p`, `q`, every point is in `Kpq` and is neither `p` nor `q`. -/
theorem tI_K_segment {κ : ℝ} (hκ : 0 < κ) {x g p q : P} (hx : InKpq κ x p q)
    (hg : InKpq κ g p q) (hxp : x ≠ p) (hxq : x ≠ q) (hgp : g ≠ p) (hgq : g ≠ q)
    {z : P} (hz : z ∈ segment ℝ x g) : InKpq κ z p q ∧ z ≠ p ∧ z ≠ q := by
  have hconv := inKpq_convex hκ.le p q
  refine ⟨hconv.segment_subset hx hg hz, ?_, ?_⟩
  · rintro rfl
    obtain ⟨a, b, ha, hb, hab, he⟩ := hz
    have h1 := tI_dist_comb_le x g q a b ha hb hab
    rw [he] at h1
    have h2 := tI_lens_q hκ hx hxp
    have h3 := tI_lens_q hκ hg hgp
    have : a * dist x q + b * dist g q < dist z q := by
      rcases eq_or_lt_of_le ha with h | h
      · rw [← h] at hab ⊢; rw [zero_add] at hab; rw [hab]; linarith
      · have k1 := mul_lt_mul_of_pos_left h2 h
        have k2 := mul_le_mul_of_nonneg_left h3.le hb
        have k3 : a * dist z q + b * dist z q = dist z q := by rw [← add_mul, hab, one_mul]
        linarith
    linarith
  · rintro rfl
    obtain ⟨a, b, ha, hb, hab, he⟩ := hz
    have h1 := tI_dist_comb_le x g p a b ha hb hab
    rw [he] at h1
    have h2 := tI_lens_p hκ hx hxq
    have h3 := tI_lens_p hκ hg hgq
    have : a * dist x p + b * dist g p < dist p z := by
      rcases eq_or_lt_of_le ha with h | h
      · rw [← h] at hab ⊢; rw [zero_add] at hab; rw [hab]; linarith
      · have k1 := mul_lt_mul_of_pos_left h2 h
        have k2 := mul_le_mul_of_nonneg_left h3.le hb
        have k3 : a * dist p z + b * dist p z = dist p z := by rw [← add_mul, hab, one_mul]
        linarith
    rw [dist_comm p z] at this
    linarith

/-- **The `E3` move.**  The apex of an isosceles triangle with legs shorter than the base `pq`,
outside `Kpq`, moves along the axis to legs `|pq|/(1+κ)`: one target `g`, and every point of the
segment before `g` is again an isosceles apex with legs shorter than `pq`, outside `Kpq`, with
the same target. -/
theorem tI_e3_path {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (x p q : P) (hpq : p ≠ q)
    (hx : dist x p = dist x q) (hlt : dist x p < dist p q) (hK : ¬ InKpq κ x p q) :
    ∃ g, rayTargets (dist p q / (1 + κ)) x p q = {g} ∧ dist g p = dist p q / (1 + κ) ∧
      dist g q = dist p q / (1 + κ) ∧
      ∀ z ∈ segment ℝ x g, z ≠ g → dist z p = dist z q ∧ dist z p < dist p q ∧
        ¬ InKpq κ z p q ∧ rayTargets (dist p q / (1 + κ)) z p q = {g} := by
  have hL : 0 < dist p q := dist_pos.mpr hpq
  have h1κ : 0 < 1 + κ := by linarith
  set ℓ := dist p q / (1 + κ) with hℓ
  have hxℓ : ℓ < dist x p := by
    rw [hℓ, div_lt_iff₀ h1κ]
    by_contra hc
    push Not at hc
    exact hK ⟨by rw [← hx]; linarith, by rw [← hx]; linarith⟩
  have hℓ2 : dist p q / 2 < ℓ := by
    rw [hℓ, div_lt_div_iff₀ (by norm_num) h1κ]; nlinarith
  have hxm : x ≠ midpoint ℝ p q := by
    rintro rfl
    rw [dist_comm, dist_left_midpoint p q] at hxℓ
    have : ‖(2 : ℝ)‖⁻¹ * dist p q = dist p q / 2 := by
      rw [Real.norm_of_nonneg (by norm_num)]; ring
    linarith
  obtain ⟨g, hgT, hgp, hgq, hpath⟩ := ray_path ℓ x p q hpq hx hxm hℓ2
  refine ⟨g, hgT, hgp, hgq, ?_⟩
  intro z hz hzg
  obtain ⟨he, -, hT, hmin, hmax, -, hne⟩ := hpath z hz
  rw [min_eq_right hxℓ.le] at hmin
  rw [max_eq_left hxℓ.le] at hmax
  have hzℓ : ℓ < dist z p := lt_of_le_of_ne hmin (Ne.symm (hne hzg))
  refine ⟨he, lt_of_le_of_lt hmax hlt, ?_, hT⟩
  rintro ⟨h1, -⟩
  have : dist p q < (1 + κ) * dist z p := by
    rw [hℓ, div_lt_iff₀ h1κ] at hzℓ; linarith
  rw [← he] at h1
  linarith

/-! ## Helper lemmas (hub task 2862, session 2): patterns, candidates, the certificate -/

/-- Given distinct source points `u ≠ v` and distinct target points `p ≠ q`, there is a similarity `σ` (an `IsSimilarity`) sending `u ↦ p` and `v ↦ q`. -/
private theorem twoSim {u v p q : P} (huv : u ≠ v) (hpq : p ≠ q) :
    ∃ σ : P → P, MobilityMatters.Specs.IsSimilarity σ ∧ σ u = p ∧ σ v = q :=
  twoSim_common huv hpq

/-- The reflection in the line `pq` (coordinates). -/
noncomputable def rk (p q z : P) : ℝ :=
  -(2 * ((z.ofLp 0 - p.ofLp 0) * (-(q.ofLp 1 - p.ofLp 1)) +
      (z.ofLp 1 - p.ofLp 1) * (q.ofLp 0 - p.ofLp 0))) /
    ((q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2)

/-- The reflection of `z` in the line `pq`, computed in coordinates from the scalar `rk p q z` along the perpendicular direction. It fixes `p` and `q` (see `refl_p` and `refl_q`) and preserves distances (see `refl_dist`). -/
noncomputable def refl (p q z : P) : P :=
  !₂[z.ofLp 0 + rk p q z * (-(q.ofLp 1 - p.ofLp 1)), z.ofLp 1 + rk p q z * (q.ofLp 0 - p.ofLp 0)]

/-- For distinct `p` and `q`, the squared coordinate displacement `(q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2` is strictly positive; this is the denominator used by `rk` and `refl`. -/
private theorem pq_W {p q : P} (hpq : p ≠ q) :
    0 < (q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2 := by
  have := dsq q p
  have : 0 < dist q p := dist_pos.mpr (Ne.symm hpq)
  nlinarith

/-- Reflection in the line `pq` is an isometry when `p ≠ q`: `dist (refl p q a) (refl p q b) = dist a b` for all `a` and `b`. -/
private theorem refl_dist {p q : P} (hpq : p ≠ q) (a b : P) :
    dist (refl p q a) (refl p q b) = dist a b := by
  have hW := pq_W hpq
  apply dist_eq_of_sq dist_nonneg dist_nonneg
  rw [dsq, dsq]
  simp only [refl, rk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- Reflection in the line `pq` fixes its first endpoint: `refl p q p = p`. No hypothesis on `p` or `q` is needed, since both coordinate differences `z - p` in the numerator of `rk p q z` are zero at `z = p`. -/
private theorem refl_p (p q : P) : refl p q p = p := by
  apply pt_ext <;> simp only [refl, rk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> ring

/-- Reflection in the line `pq` fixes its second endpoint: `refl p q q = q`. No hypothesis on `p` or `q` is needed, since the two products in the numerator of `rk p q q` cancel. -/
private theorem refl_q (p q : P) : refl p q q = q := by
  apply pt_ext <;> simp only [refl, rk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> ring

/-- The real-coordinate dichotomy behind `two_circle`. The hypothesis `hW` says the denominator `a ^ 2 + b ^ 2` is positive, `h1` says `e` is orthogonal to `(a, b)` (`e0 * a + e1 * b = 0`), and `h2` says that adding `e` to `(d0, d1)` does not change its squared length. Either `e` is zero, or `e` is the displayed scalar multiple of `(-b, a)`, with the scalar determined by `d0` and `d1`. -/
private theorem two_circle_real {a b e0 e1 d0 d1 : ℝ} (hW : 0 < a ^ 2 + b ^ 2)
    (h1 : e0 * a + e1 * b = 0) (h2 : e0 ^ 2 + e1 ^ 2 + 2 * (e0 * d0 + e1 * d1) = 0) :
    (e0 = 0 ∧ e1 = 0) ∨
      (e0 = -(2 * (d0 * (-b) + d1 * a)) / (a ^ 2 + b ^ 2) * (-b) ∧
        e1 = -(2 * (d0 * (-b) + d1 * a)) / (a ^ 2 + b ^ 2) * a) := by
  set W := a ^ 2 + b ^ 2 with hWdef
  set l := (e1 * a - e0 * b) / W with hl
  have he0 : e0 = l * (-b) := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hW.ne']
    linear_combination a * h1
  have he1 : e1 = l * a := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hW.ne']
    linear_combination b * h1
  have hk : l * (l * W + 2 * (d0 * (-b) + d1 * a)) = 0 := by
    rw [he0, he1] at h2
    rw [hWdef]
    linear_combination h2
  rcases mul_eq_zero.mp hk with h | h
  · left
    rw [he0, he1, h]
    exact ⟨by ring, by ring⟩
  · right
    have hl' : l = -(2 * (d0 * (-b) + d1 * a)) / W := by
      rw [eq_div_iff hW.ne']; linarith
    rw [he0, he1, hl']
    exact ⟨rfl, rfl⟩

/-- Two points at the same distances from `p ≠ q` are equal or mirror images in the line `pq`. -/
private theorem two_circle {p q y t : P} (hpq : p ≠ q) (hp : dist y p = dist t p)
    (hq : dist y q = dist t q) : y = t ∨ y = refl p q t := by
  have hp2 := congrArg (· ^ 2) hp
  have hq2 := congrArg (· ^ 2) hq
  simp only [dsq] at hp2 hq2
  have h1 : (y.ofLp 0 - t.ofLp 0) * (q.ofLp 0 - p.ofLp 0) +
      (y.ofLp 1 - t.ofLp 1) * (q.ofLp 1 - p.ofLp 1) = 0 := by
    linear_combination (hp2 - hq2) / 2
  have h2 : (y.ofLp 0 - t.ofLp 0) ^ 2 + (y.ofLp 1 - t.ofLp 1) ^ 2 +
      2 * ((y.ofLp 0 - t.ofLp 0) * (t.ofLp 0 - p.ofLp 0) +
        (y.ofLp 1 - t.ofLp 1) * (t.ofLp 1 - p.ofLp 1)) = 0 := by
    linear_combination hp2
  rcases two_circle_real (pq_W hpq) h1 h2 with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · left
    exact pt_ext (by linarith) (by linarith)
  · right
    apply pt_ext
    · simp only [refl, rk, WithLp.ofLp_toLp, Matrix.cons_val_zero]
      linarith
    · simp only [refl, rk, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith

/-- A similarity with prescribed images of `u`, `v`, `w` (SSS). -/
private theorem sim_of_dists {u v w p q t : P} (huv : u ≠ v) (hpq : p ≠ q)
    (h1 : dist t p * dist u v = dist w u * dist p q)
    (h2 : dist t q * dist u v = dist w v * dist p q) :
    ∃ σ : P → P, MobilityMatters.Specs.IsSimilarity σ ∧ σ u = p ∧ σ v = q ∧ σ w = t := by
  obtain ⟨σ, ⟨r, hr, hσ⟩, hu, hv⟩ := twoSim huv hpq
  have hrr : r * dist u v = dist p q := by rw [← hσ, hu, hv]
  have hduv : 0 < dist u v := dist_pos.mpr huv
  have e1 : dist t p = dist (σ w) p := by
    have := hσ w u
    rw [hu] at this
    rw [this]
    apply mul_right_cancel₀ hduv.ne'
    rw [h1, ← hrr]; ring
  have e2 : dist t q = dist (σ w) q := by
    have := hσ w v
    rw [hv] at this
    rw [this]
    apply mul_right_cancel₀ hduv.ne'
    rw [h2, ← hrr]; ring
  rcases two_circle hpq e1 e2 with h | h
  · exact ⟨σ, ⟨r, hr, hσ⟩, hu, hv, h.symm⟩
  · refine ⟨fun z => refl p q (σ z), ⟨r, hr, fun a b => ?_⟩, ?_, ?_, ?_⟩
    · simp only
      rw [refl_dist hpq, hσ]
    · simp only [hu]; exact refl_p p q
    · simp only [hv]; exact refl_q p q
    · simp only; exact h.symm

/-- Two triples with the same multiset are permutations of each other. -/
private theorem perm_cases {x y z x' y' z' : P} (h : ({x, y, z} : Multiset P) = {x', y', z'}) :
    (x = x' ∧ y = y' ∧ z = z') ∨ (x = x' ∧ y = z' ∧ z = y') ∨ (x = y' ∧ y = x' ∧ z = z') ∨
    (x = y' ∧ y = z' ∧ z = x') ∨ (x = z' ∧ y = x' ∧ z = y') ∨ (x = z' ∧ y = y' ∧ z = x') := by
  have hx : x ∈ ({x', y', z'} : Multiset P) := by rw [← h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with hx | hx | hx <;> rw [hx] at h ⊢
  · rcases pair_cases (cancel_head h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨rfl, h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl ⟨rfl, h2.symm, h1.symm⟩)
  · rw [swap12 x' y' z'] at h
    rcases pair_cases (cancel_head h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h1.symm, h2.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2.symm, h1.symm⟩)))
  · rw [← rot3 z' x' y'] at h
    rcases pair_cases (cancel_head h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1.symm, h2.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h2.symm, h1.symm⟩))))

/-- An exhaustive trichotomy for ordering three real numbers `a`, `b` and `c`. Each outer disjunct names which of `a`, `b`, `c` is the maximum `max (max a b) c`; the inner disjunction names which is the minimum `min (min a b) c`, and in each case identifies the remaining middle value as `a + b + c - min (min a b) c - max (max a b) c`. Ties can make more than one disjunct hold. -/
private theorem sort3 (a b c : ℝ) :
    (max (max a b) c = a ∧ ((min (min a b) c = b ∧ a + b + c - min (min a b) c - max (max a b) c = c) ∨
      (min (min a b) c = c ∧ a + b + c - min (min a b) c - max (max a b) c = b))) ∨
    (max (max a b) c = b ∧ ((min (min a b) c = a ∧ a + b + c - min (min a b) c - max (max a b) c = c) ∨
      (min (min a b) c = c ∧ a + b + c - min (min a b) c - max (max a b) c = a))) ∨
    (max (max a b) c = c ∧ ((min (min a b) c = a ∧ a + b + c - min (min a b) c - max (max a b) c = b) ∨
      (min (min a b) c = b ∧ a + b + c - min (min a b) c - max (max a b) c = a))) := by
  simp only [min_def, max_def]
  split_ifs <;>
  first
  | exact Or.inl ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
  | exact Or.inl ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
  | exact Or.inr (Or.inl ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩)
  | exact Or.inr (Or.inl ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩)
  | exact Or.inr (Or.inr ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩)
  | exact Or.inr (Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩)

/-- The pattern with its sides sorted: `uv` longest (`cF`), `wu` shortest (`aF`), `wv` middle. -/
private theorem sides (F : Multiset P) (hF : F.card = 3) :
    ∃ u v w : P, F = {u, v, w} ∧ dist u v = cF F ∧ dist w u = aF F ∧ dist w v = bF F ∧
      aF F ≤ bF F ∧ bF F ≤ cF F := by
  have hFe := F_eq F hF
  have hs := sort3 (fd01 F) (fd02 F) (fd12 F)
  have ea : aF F = min (min (fd01 F) (fd02 F)) (fd12 F) := rfl
  have ec : cF F = max (max (fd01 F) (fd02 F)) (fd12 F) := rfl
  have eb : bF F = fd01 F + fd02 F + fd12 F - aF F - cF F := rfl
  rw [← ea, ← ec, ← eb] at hs
  obtain ⟨a1, a2, a3⟩ := aF_le F
  obtain ⟨c1, c2, c3⟩ := le_cF F
  have d01 : fd01 F = dist (fpt F 0) (fpt F 1) := rfl
  have d02 : fd02 F = dist (fpt F 0) (fpt F 2) := rfl
  have d12 : fd12 F = dist (fpt F 1) (fpt F 2) := rfl
  rcases hs with ⟨hM, ⟨hm, hb⟩ | ⟨hm, hb⟩⟩ | ⟨hM, ⟨hm, hb⟩ | ⟨hm, hb⟩⟩ |
      ⟨hM, ⟨hm, hb⟩ | ⟨hm, hb⟩⟩
  · refine ⟨fpt F 0, fpt F 1, fpt F 2, hFe, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← d01, hM]
    · rw [dist_comm, ← d02, hm]
    · rw [dist_comm, ← d12, hb]
    · linarith
    · linarith
  · refine ⟨fpt F 1, fpt F 0, fpt F 2, hFe.trans (swap12 _ _ _), ?_, ?_, ?_, ?_, ?_⟩
    · rw [dist_comm, ← d01, hM]
    · rw [dist_comm, ← d12, hm]
    · rw [dist_comm, ← d02, hb]
    · linarith
    · linarith
  · refine ⟨fpt F 0, fpt F 2, fpt F 1, hFe.trans (swap23 _ _ _), ?_, ?_, ?_, ?_, ?_⟩
    · rw [← d02, hM]
    · rw [dist_comm, ← d01, hm]
    · rw [← d12, hb]
    · linarith
    · linarith
  · refine ⟨fpt F 2, fpt F 0, fpt F 1, hFe.trans ((rot3 _ _ _).trans (rot3 _ _ _)),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [dist_comm, ← d02, hM]
    · rw [← d12, hm]
    · rw [dist_comm, ← d01, hb]
    · linarith
    · linarith
  · refine ⟨fpt F 1, fpt F 2, fpt F 0, hFe.trans (rot3 _ _ _), ?_, ?_, ?_, ?_, ?_⟩
    · rw [← d12, hM]
    · rw [← d01, hm]
    · rw [← d02, hb]
    · linarith
    · linarith
  · refine ⟨fpt F 2, fpt F 1, fpt F 0,
      hFe.trans (((rot3 _ _ _).trans (rot3 _ _ _)).trans (swap23 _ _ _)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [dist_comm, ← d12, hM]
    · rw [← d02, hm]
    · rw [← d01, hb]
    · linarith
    · linarith

/-- Types I and IV. -/
private theorem type_cases (F : Multiset P) (hF : F.card = 3) (hI : ¬ IsTypeII F) :
    (0 < aF F ∧ bF F < cF F) ∨ aF F = 0 := by
  obtain ⟨u, v, w, -, -, hwu, -, -, hbc⟩ := sides F hF
  rcases eq_or_lt_of_le (show 0 ≤ aF F by rw [← hwu]; exact dist_nonneg) with h | h
  · exact Or.inr h.symm
  · left
    refine ⟨h, lt_of_le_of_ne hbc fun he => hI ⟨h, he⟩⟩

/-- For a three-point pattern `F` that is not of type II (`hI`), the constant `kap F` lies in `(0, 1/2]`. Type I gives `0 < aF F` and `bF F < cF F`, so the capped ratio `(cF F - bF F) / aF F` is positive; type IV (`aF F = 0`) gives `kap F = 1/2` by definition. -/
private theorem kap_pos (F : Multiset P) (hF : F.card = 3) (hI : ¬ IsTypeII F) :
    0 < kap F ∧ kap F ≤ 1 / 2 := by
  unfold kap
  rcases type_cases F hF hI with ⟨ha, hb⟩ | h
  · rw [ite_eq_left ha]
    exact ⟨lt_min (by norm_num) (div_pos (by linarith) ha), min_le_left _ _⟩
  · rw [ite_eq_right (by rw [h]; exact lt_irrefl 0)]
    norm_num

/-- When the shortest side is positive (`ha : 0 < aF F`, the type-I case), `kap F` does not exceed the relative gap `(cF F - bF F) / aF F` between the longest and middle sides; equivalently `kap F * aF F ≤ cF F - bF F`. The cap `1/2` in the definition of `kap` is not needed for this bound. -/
private theorem kap_I (F : Multiset P) (ha : 0 < aF F) :
    kap F * aF F ≤ cF F - bF F := by
  unfold kap
  rw [ite_eq_left ha]
  exact (le_div_iff₀ ha).mp (min_le_right _ _)

/-- In the type-IV case `aF F = 0` (a double point), the `if` in the definition of `kap` takes its `else` branch, so `kap F = 1 / 2`. -/
private theorem kap_IV (F : Multiset P) (ha : aF F = 0) : kap F = 1 / 2 := by
  unfold kap
  rw [ite_eq_right (by rw [ha]; exact lt_irrefl 0)]

/-- A pattern of type IV is a double point `{A, B, B}`. -/
private theorem fshapeIV (F : Multiset P) (hF : F.card = 3)
    (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p) (ha : aF F = 0) :
    ∃ A B : P, F = {A, B, B} ∧ A ≠ B := by
  obtain ⟨u, v, w, hFe, -, hwu, -⟩ := sides F hF
  rw [ha] at hwu
  have hw : w = u := dist_eq_zero.mp hwu
  rw [hw] at hFe
  refine ⟨v, u, hFe.trans (swap12 _ _ _), fun hvu => hnp ⟨u, ?_⟩⟩
  rw [Multiset.eq_replicate]
  refine ⟨hF, fun b hb => ?_⟩
  rw [hFe] at hb
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
  rcases hb with h | h | h
  · exact h
  · rw [h, hvu]
  · exact h

/-- **The candidates** of a type-I pattern on the base `pq`. -/
private theorem cand_iffI (F : Multiset P) (hF : F.card = 3) (ha : 0 < aF F) (hb : bF F < cF F)
    {p q : P} (hpq : p ≠ q) (t : P) :
    t ∈ Cand F p q ↔
      (dist t p = dist p q / cF F * aF F ∧ dist t q = dist p q / cF F * bF F) ∨
      (dist t p = dist p q / cF F * bF F ∧ dist t q = dist p q / cF F * aF F) := by
  obtain ⟨u, v, w, hFe, huv, hwu, hwv, hab, hbc⟩ := sides F hF
  have hc : 0 < cF F := by linarith
  have hpq0 : 0 < dist p q := dist_pos.mpr hpq
  constructor
  · rintro ⟨⟨σ, ⟨r, hr, hσ⟩, hS⟩, htp, htq⟩
    rw [snapshot_tuple, hFe] at hS
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hS
    have hS' : ({p, q, t} : Multiset P) = {σ u, σ v, σ w} := by
      simpa only [Multiset.insert_eq_cons] using hS
    have hvu : dist v u = cF F := by rw [dist_comm]; exact huv
    have huw : dist u w = aF F := by rw [dist_comm]; exact hwu
    have hvw : dist v w = bF F := by rw [dist_comm]; exact hwv
    have hAB : r * aF F ≤ r * bF F := mul_le_mul_of_nonneg_left hab hr.le
    have hBC : r * bF F < r * cF F := mul_lt_mul_of_pos_left hb hr
    rw [dist_comm t p] at htp
    rw [dist_comm t q] at htq
    have key : dist p q = r * cF F ∧ ((dist p t = r * aF F ∧ dist q t = r * bF F) ∨
        (dist p t = r * bF F ∧ dist q t = r * aF F)) := by
      rcases perm_cases hS' with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
          ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
        rw [e1, e2, e3] at htp htq ⊢ <;>
        simp only [hσ, huv, hvu, hwu, huw, hwv, hvw] at htp htq ⊢ <;>
        first
        | exact ⟨trivial, Or.inl ⟨trivial, trivial⟩⟩
        | exact ⟨trivial, Or.inr ⟨trivial, trivial⟩⟩
        | (exfalso; linarith)
    obtain ⟨hpqr, hk⟩ := key
    have hr' : r = dist p q / cF F := by rw [hpqr]; field_simp
    rw [dist_comm t p, dist_comm t q, ← hr']
    exact hk
  · have huv' : u ≠ v := by intro h; rw [h, dist_self] at huv; linarith
    have hle1 : dist p q / cF F * aF F ≤ dist p q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc]; nlinarith
    have hle2 : dist p q / cF F * bF F ≤ dist p q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc]; nlinarith
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨σ, hσ, hu, hv, hw⟩ := sim_of_dists (w := w) (t := t) huv' hpq
        (by rw [h1, huv, hwu]; field_simp) (by rw [h2, huv, hwv]; field_simp)
      refine ⟨⟨σ, hσ, ?_⟩, by rw [h1]; exact hle1, by rw [h2]; exact hle2⟩
      rw [snapshot_tuple, hFe]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hu, hv, hw]
    · obtain ⟨σ, hσ, hu, hv, hw⟩ := sim_of_dists (w := w) (t := t) huv' (Ne.symm hpq)
        (by rw [h2, huv, hwu, dist_comm q p]; field_simp)
        (by rw [h1, huv, hwv, dist_comm q p]; field_simp)
      refine ⟨⟨σ, hσ, ?_⟩, by rw [h1]; exact hle2, by rw [h2]; exact hle1⟩
      rw [snapshot_tuple, hFe]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hu, hv, hw]
      exact Multiset.cons_swap _ _ _

/-- **The candidates** of a type-IV pattern on the base `pq`: `p` and `q`. -/
private theorem cand_iffIV (F : Multiset P) (hF : F.card = 3)
    (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p) (ha : aF F = 0)
    {p q : P} (hpq : p ≠ q) (t : P) : t ∈ Cand F p q ↔ t = p ∨ t = q := by
  obtain ⟨A, B, hFe, hAB⟩ := fshapeIV F hF hnp ha
  constructor
  · rintro ⟨⟨σ, -, hS⟩, -, -⟩
    by_contra hne
    push Not at hne
    have hnd : ({p, q, t} : Multiset P).Nodup := by
      simp [Multiset.insert_eq_cons, hpq, Ne.symm hne.1, Ne.symm hne.2]
    rw [← snapshot_tuple, hS, hFe] at hnd
    simp [Multiset.insert_eq_cons] at hnd
  · have hle : dist p q ≤ dist p q := le_rfl
    rintro (rfl | rfl)
    · obtain ⟨σ, hσ, hB, hA⟩ := twoSim (Ne.symm hAB) hpq
      refine ⟨⟨σ, hσ, ?_⟩, by rw [dist_self]; exact dist_nonneg, by rw [dist_comm]⟩
      rw [snapshot_tuple, hFe]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hA, hB]
      exact Multiset.cons_swap _ _ _
    · obtain ⟨σ, hσ, hA, hB⟩ := twoSim hAB hpq
      refine ⟨⟨σ, hσ, ?_⟩, by rw [dist_comm], by rw [dist_self]; exact dist_nonneg⟩
      rw [snapshot_tuple, hFe]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hA, hB]

/-- The candidate set `Cand F p q` on the base `pq` is closed, for a three-point pattern `F` that is not of type II (`hI`) and not a triple point (`hnp`), when `p ≠ q` (`hpq`). In type I, `Cand F p q` is the union of two sets of points with prescribed distances to `p` and `q` (`cand_iffI`); in type IV it is `{p} ∪ {q}` (`cand_iffIV`). -/
private theorem cand_closed (F : Multiset P) (hF : F.card = 3)
    (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p) (hI : ¬ IsTypeII F) {p q : P} (hpq : p ≠ q) :
    IsClosed (Cand F p q) := by
  rcases type_cases F hF hI with ⟨ha, hb⟩ | ha
  · have he : Cand F p q =
        {t | dist t p = dist p q / cF F * aF F ∧ dist t q = dist p q / cF F * bF F} ∪
          {t | dist t p = dist p q / cF F * bF F ∧ dist t q = dist p q / cF F * aF F} := by
      ext t; exact cand_iffI F hF ha hb hpq t
    rw [he]
    exact ((isClosed_eq (continuous_id.dist continuous_const) continuous_const).inter
      (isClosed_eq (continuous_id.dist continuous_const) continuous_const)).union
      ((isClosed_eq (continuous_id.dist continuous_const) continuous_const).inter
      (isClosed_eq (continuous_id.dist continuous_const) continuous_const))
  · have he : Cand F p q = {p} ∪ {q} := by
      ext t
      rw [cand_iffIV F hF hnp ha hpq t]
      simp only [Set.mem_union, Set.mem_singleton_iff]
    rw [he]
    exact isClosed_singleton.union isClosed_singleton

/-- The candidate set `Cand F p q` is nonempty for a three-point pattern `F` that is not of type II (`hI`) and not a triple point (`hnp`), when `p ≠ q` (`hpq`). In type I, a similarity sending the longest side of `F` to `pq` sends the third point of `F` to a candidate; in type IV, `p` itself is a candidate (`cand_iffIV`). -/
private theorem cand_nonempty (F : Multiset P) (hF : F.card = 3) {p q : P} (hpq : p ≠ q)
    (hI : ¬ IsTypeII F) (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p) :
    (Cand F p q).Nonempty := by
  rcases type_cases F hF hI with ⟨ha, hb⟩ | ha
  · obtain ⟨u, v, w, hFe, huv, hwu, hwv, hab, hbc⟩ := sides F hF
    have huv' : u ≠ v := by intro h; rw [h, dist_self] at huv; linarith
    obtain ⟨σ, ⟨r, hr, hσ⟩, hu, hv⟩ := twoSim huv' hpq
    have hrr : r * cF F = dist p q := by rw [← huv, ← hσ, hu, hv]
    refine ⟨σ w, ⟨σ, ⟨r, hr, hσ⟩, ?_⟩, ?_, ?_⟩
    · rw [snapshot_tuple, hFe]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hu, hv]
    · have e : dist (σ w) p = r * aF F := by rw [← hu, hσ, hwu]
      rw [e, ← hrr]
      exact mul_le_mul_of_nonneg_left (by linarith) hr.le
    · have e : dist (σ w) q = r * bF F := by rw [← hv, hσ, hwv]
      rw [e, ← hrr]
      exact mul_le_mul_of_nonneg_left hbc hr.le
  · exact ⟨p, (cand_iffIV F hF hnp ha hpq p).mpr (Or.inl rfl)⟩

/-- The set `nearest (Cand F p q) x` of candidates nearest to `x` is nonempty. `Cand F p q` is closed (`cand_closed`), lies in the closed ball of radius `dist p q` around `p`, and is nonempty (`cand_nonempty`), so distance from `x` attains a minimum on it. This needs `F` to have three points, not be a triple point (`hnp`) nor of type II (`hI`), and `p ≠ q` (`hpq`). -/
private theorem nearest_nonempty (F : Multiset P) (hF : F.card = 3)
    (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p) (hI : ¬ IsTypeII F)
    {p q : P} (hpq : p ≠ q) (x : P) : (nearest (Cand F p q) x).Nonempty := by
  have hsub : Cand F p q ⊆ Metric.closedBall p (dist p q) := fun t ht => by
    rw [Metric.mem_closedBall]; exact ht.2.1
  have hcomp : IsCompact (Cand F p q) :=
    (isCompact_closedBall p _).of_isClosed_subset (cand_closed F hF hnp hI hpq) hsub
  obtain ⟨t, ht, hmin⟩ := hcomp.exists_isMinOn (cand_nonempty F hF hpq hI hnp)
    (continuous_const.dist continuous_id).continuousOn
  exact ⟨t, ht, fun t' ht' => by simpa using hmin ht'⟩

/-- The candidates lie in `Kpq`; for type I they differ from `p` and `q`. -/
private theorem cand_inK (F : Multiset P) (hF : F.card = 3)
    (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p) (hI : ¬ IsTypeII F)
    {p q t : P} (hpq : p ≠ q) (ht : t ∈ Cand F p q) :
    InKpq (kap F) t p q ∧ ((0 < aF F ∧ t ≠ p ∧ t ≠ q ∧ dist t p ≠ dist p q) ∨
      (aF F = 0 ∧ (t = p ∨ t = q))) := by
  obtain ⟨hk0, hk1⟩ := kap_pos F hF hI
  have hpq0 : 0 < dist p q := dist_pos.mpr hpq
  rcases type_cases F hF hI with ⟨ha, hb⟩ | ha
  · obtain ⟨u, v, w, -, -, -, -, hab, hbc⟩ := sides F hF
    have hc : 0 < cF F := by linarith
    have hkI := kap_I F ha
    set r := dist p q / cF F with hr
    have hr0 : 0 < r := div_pos hpq0 hc
    have hrc : r * cF F = dist p q := by rw [hr]; field_simp
    have hA : 0 < r * aF F := mul_pos hr0 ha
    have hAB : r * aF F ≤ r * bF F := mul_le_mul_of_nonneg_left hab hr0.le
    have hBC : r * bF F < r * cF F := mul_lt_mul_of_pos_left hb hr0
    have hK : kap F * (r * aF F) ≤ r * cF F - r * bF F := by
      have := mul_le_mul_of_nonneg_left hkI hr0.le
      nlinarith
    have hK2 : 0 ≤ (1 - kap F) * (r * bF F - r * aF F) :=
      mul_nonneg (by linarith) (by linarith)
    have hm1 : kap F * (r * bF F) - kap F * (r * aF F) = kap F * (r * bF F - r * aF F) := by ring
    rcases (cand_iffI F hF ha hb hpq t).mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [← hr] at h1 h2
    · refine ⟨⟨?_, ?_⟩, Or.inl ⟨ha, ?_, ?_, ?_⟩⟩
      · rw [h1, h2]; nlinarith
      · rw [h1, h2]; nlinarith
      · rintro rfl; rw [dist_self] at h1; linarith
      · rintro rfl; rw [dist_self] at h2; linarith
      · rw [h1]; linarith
    · refine ⟨⟨?_, ?_⟩, Or.inl ⟨ha, ?_, ?_, ?_⟩⟩
      · rw [h1, h2]; nlinarith
      · rw [h1, h2]; nlinarith
      · rintro rfl; rw [dist_self] at h1; linarith
      · rintro rfl; rw [dist_self] at h2; linarith
      · rw [h1]; linarith
  · have hk := kap_IV F ha
    rcases (cand_iffIV F hF hnp ha hpq t).mp ht with rfl | rfl
    · refine ⟨⟨?_, ?_⟩, Or.inr ⟨ha, Or.inl rfl⟩⟩
      · rw [dist_self, mul_zero, add_zero]
      · rw [dist_self, zero_add, hk]; linarith
    · refine ⟨⟨?_, ?_⟩, Or.inr ⟨ha, Or.inr rfl⟩⟩
      · rw [dist_self, zero_add, hk, dist_comm]; linarith
      · rw [dist_self, mul_zero, add_zero, dist_comm]

/-- The degenerate case of the rule: if `x = p`, `x = q` or `p = q`, then `Rule F x p q = {x}`, the first branch of the definition of `Rule`. The robot stays put. -/
private theorem rule_dist (F : Multiset P) {x p q : P} (h : x = p ∨ x = q ∨ p = q) :
    Rule F x p q = {x} := by
  unfold Rule; rw [ite_eq_left h]

/-- When `x` is distinct from both `p` and `q` and `p ≠ q` (`hd`), the pattern is not of type II (`hI`), and `x` lies in the `K` region over `pq`, namely `InKpq (kap F) x p q`, then `Rule F x p q` is `nearest (Cand F p q) x`: the robot heads to a nearest candidate final position on the base `pq`. -/
private theorem rule_K (F : Multiset P) (hI : ¬ IsTypeII F) {x p q : P}
    (hd : ¬ (x = p ∨ x = q ∨ p = q)) (h : InKpq (kap F) x p q) :
    Rule F x p q = nearest (Cand F p q) x := by
  unfold Rule ruleI; rw [ite_eq_right hd, ite_eq_right hI, ite_eq_left h]

/-- When `x` is distinct from both `p` and `q` and `p ≠ q` (`hd`), the pattern is not of type II (`hI`), `x` is outside the `K` region over `pq` (`hk`), and `E1 (kap F) x p q` holds, then `Rule F x p q = {e1Target x p q}`: the robot moves perpendicular to `pq` to height `2 * dist p q`. -/
private theorem rule_E1 (F : Multiset P) (hI : ¬ IsTypeII F) {x p q : P}
    (hd : ¬ (x = p ∨ x = q ∨ p = q)) (hk : ¬ InKpq (kap F) x p q) (h : E1 (kap F) x p q) :
    Rule F x p q = {e1Target x p q} := by
  unfold Rule ruleI; rw [ite_eq_right hd, ite_eq_right hI, ite_eq_right hk, ite_eq_left h]

/-- When `x` is distinct from both `p` and `q` and `p ≠ q` (`hd`), the pattern is not of type II (`hI`), `x` is outside the `K` region over `pq` (`hk`) and outside `E1` (`h1`), and `E2 (kap F) x p q` holds, then `Rule F x p q = e2Targets (kap F) x p q`: the robot moves parallel to `pq` until the difference of its distances to `p` and `q` is `kap F * dist p q`. -/
private theorem rule_E2 (F : Multiset P) (hI : ¬ IsTypeII F) {x p q : P}
    (hd : ¬ (x = p ∨ x = q ∨ p = q)) (hk : ¬ InKpq (kap F) x p q) (h1 : ¬ E1 (kap F) x p q)
    (h : E2 (kap F) x p q) : Rule F x p q = e2Targets (kap F) x p q := by
  unfold Rule ruleI
  rw [ite_eq_right hd, ite_eq_right hI, ite_eq_right hk, ite_eq_right h1, ite_eq_left h]

/-- When `x` is distinct from both `p` and `q` and `p ≠ q` (`hd`), the pattern is not of type II (`hI`), `x` is outside the `K` region over `pq` (`hk`), and outside `E1` (`h1`) and `E2` (`h2`), while `E3 (kap F) x p q` holds (`h`: `x` is the apex of an isosceles triangle with `dist x p = dist x q < dist p q` and the shape is not in `K`), then `Rule F x p q` is `rayTargets (dist p q / (1 + kap F)) x p q`: the robot moves along the ray from the midpoint of `pq` through `x` to the point at distance `dist p q / (1 + kap F)` from `p` and `q`. -/
private theorem rule_E3 (F : Multiset P) (hI : ¬ IsTypeII F) {x p q : P}
    (hd : ¬ (x = p ∨ x = q ∨ p = q)) (hk : ¬ InKpq (kap F) x p q) (h1 : ¬ E1 (kap F) x p q)
    (h2 : ¬ E2 (kap F) x p q) (h : E3 (kap F) x p q) :
    Rule F x p q = rayTargets (dist p q / (1 + kap F)) x p q := by
  unfold Rule ruleI
  rw [ite_eq_right hd, ite_eq_right hI, ite_eq_right hk, ite_eq_right h1, ite_eq_right h2,
    ite_eq_left h]

/-- When `x` is outside the `K` region over `pq` (`hk`) and outside `E1` (`h1`), `E2` (`h2`) and `E3` (`h3`), and the pattern is not of type II (`hI`), then `Rule F x p q = {x}`: the robot stays put. This covers the degenerate cases `x = p`, `x = q` or `p = q` (via `rule_dist`) as well as the final `else` branch of `ruleI`, and needs no distinctness hypothesis. -/
private theorem rule_other (F : Multiset P) (hI : ¬ IsTypeII F) {x p q : P}
    (hk : ¬ InKpq (kap F) x p q) (h1 : ¬ E1 (kap F) x p q) (h2 : ¬ E2 (kap F) x p q)
    (h3 : ¬ E3 (kap F) x p q) : Rule F x p q = {x} := by
  by_cases hd : x = p ∨ x = q ∨ p = q
  · exact rule_dist F hd
  · unfold Rule ruleI
    rw [ite_eq_right hd, ite_eq_right hI, ite_eq_right hk, ite_eq_right h1, ite_eq_right h2,
      ite_eq_right h3]

/-- With `pq` a shortest side, the shape is in `K` iff `||xp| - |xq|| ≥ κ|pq|`. -/
private theorem kshape_short {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {x p q : P} (hpq : p ≠ q)
    (h1 : dist p q ≤ dist x p) (h2 : dist p q ≤ dist x q) :
    KShape κ x p q ↔ κ * dist p q ≤ |dist x p - dist x q| := by
  have hpq0 : 0 < dist p q := dist_pos.mpr hpq
  have hxp := mul_pos hκ0 (lt_of_lt_of_le hpq0 h1)
  have m1 : 0 ≤ dist x q - dist p q - κ * dist x q + κ * dist p q := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - κ by linarith) (show 0 ≤ dist x q - dist p q by linarith)]
  have m2 : 0 ≤ dist x p - dist p q - κ * dist x p + κ * dist p q := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - κ by linarith) (show 0 ≤ dist x p - dist p q by linarith)]
  unfold KShape InKpq
  rw [dist_comm p x, dist_comm q x, dist_comm q p]
  constructor
  · rintro (⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩)
    · linarith
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl (by linarith))
  · intro h
    rcases le_abs.mp h with h | h
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)

/-- With `0 < κ` (`hκ0`), `κ ≤ 1` (`hκ1`), `p ≠ q` (`hpq`), and `pq` strictly shorter than both legs (`h1 : dist p q < dist x p`, `h2 : dist p q < dist x q`), if the shape is not in `K` (`hK : ¬ KShape κ x p q`) then the leg lengths differ by strictly less than `κ * dist p q`. This is the contrapositive of `kshape_short`, which says that for `pq` a shortest side the shape is in `K` iff `κ * dist p q ≤ |dist x p - dist x q|`. -/
private theorem abs_lt_of {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {x p q : P} (hpq : p ≠ q)
    (h1 : dist p q < dist x p) (h2 : dist p q < dist x q) (hK : ¬ KShape κ x p q) :
    |dist x p - dist x q| < κ * dist p q :=
  not_le.mp fun h => hK ((kshape_short hκ0 hκ1 hpq h1.le h2.le).mpr h)

/-- An isosceles shape with legs shorter than the base `pq` is in `K` iff `x ∈ Kpq`. -/
private theorem kshape_iso {κ : ℝ} (hκ0 : 0 ≤ κ) {x p q : P} (h1 : dist x p = dist x q)
    (h2 : dist x p < dist p q) : KShape κ x p q ↔ InKpq κ x p q := by
  have a := mul_nonneg hκ0 (dist_nonneg (x := p) (y := x))
  have b := mul_nonneg hκ0 (dist_nonneg (x := q) (y := x))
  unfold KShape
  constructor
  · rintro (h | ⟨a1, -⟩ | ⟨a1, -⟩)
    · exact h
    · exfalso; linarith
    · exfalso; rw [dist_comm q p] at a1; linarith
  · exact fun h => Or.inl h

/-- `KShape` is symmetric in the two base endpoints: swapping `p` and `q` does not change whether the triangle `x p q` lies in `K`. The disjunction defining `KShape` is permuted by `tI_inKpq_swap`. -/
private theorem kshape_swap (κ : ℝ) (x p q : P) : KShape κ x p q ↔ KShape κ x q p := by
  have h1 := tI_inKpq_swap κ x p q
  have h2 := tI_inKpq_swap κ p x q
  have h3 := tI_inKpq_swap κ q x p
  unfold KShape
  tauto

/-- `KShape` is invariant under cyclic rotation of the vertices: `KShape κ x p q ↔ KShape κ p x q`. The three disjuncts defining `KShape` are permuted by `tI_inKpq_swap`. -/
private theorem kshape_rot (κ : ℝ) (x p q : P) : KShape κ x p q ↔ KShape κ p x q := by
  have h1 := tI_inKpq_swap κ x p q
  have h2 := tI_inKpq_swap κ p x q
  have h3 := tI_inKpq_swap κ q x p
  unfold KShape
  tauto

/-- The collinear case of the `K` criterion. With `L > 0` (`hL`), `κ ≤ 1` (`hκ1`) and height `H = 0` (`hH`), let `A` and `B` be nonnegative (`hA0`, `hB0`) with `A ^ 2 = H ^ 2 + (c * L) ^ 2` and `B ^ 2 = H ^ 2 + ((c - 1) * L) ^ 2` (`hA`, `hB`), i.e. the distances from a point whose foot is at signed distance `c * L` along a base of length `L` to the two endpoints. If both exceed `L` (`h1`, `h2`), then `κ * L ≤ |A - B|`: collinear points far enough from both endpoints differ in distance by at least `κ * L`. -/
private theorem collinear_gap {A B H c L κ : ℝ} (hL : 0 < L) (hκ1 : κ ≤ 1) (hH : H = 0)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : A ^ 2 = H ^ 2 + (c * L) ^ 2)
    (hB : B ^ 2 = H ^ 2 + ((c - 1) * L) ^ 2) (h1 : L < A) (h2 : L < B) :
    κ * L ≤ |A - B| := by
  have e : (c - 1) * L = c * L - L := by ring
  rw [hH, e] at hB
  rw [hH] at hA
  have hA' : |A| = |c * L| := (sq_eq_sq_iff_abs_eq_abs A (c * L)).mp (by rw [hA]; ring)
  have hB' : |B| = |c * L - L| := (sq_eq_sq_iff_abs_eq_abs B (c * L - L)).mp (by rw [hB]; ring)
  rw [abs_of_nonneg hA0] at hA'
  rw [abs_of_nonneg hB0] at hB'
  have hκL : κ * L ≤ L := by nlinarith
  rcases le_or_gt 0 (c * L) with h3 | h3 <;> rcases le_or_gt 0 (c * L - L) with h4 | h4
  · rw [abs_of_nonneg h3] at hA'; rw [abs_of_nonneg h4] at hB'
    exact le_abs.mpr (Or.inl (by linarith))
  · rw [abs_of_nonneg h3] at hA'; rw [abs_of_neg h4] at hB'
    exfalso; linarith
  · exfalso; linarith
  · rw [abs_of_neg h3] at hA'; rw [abs_of_neg h4] at hB'
    exact le_abs.mpr (Or.inr (by linarith))

/-- Outside `K` with `pq` the unique shortest side, `x` is off the line `pq`. -/
private theorem height_pos {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {x p q : P} (hpq : p ≠ q)
    (h1 : dist p q < dist x p) (h2 : dist p q < dist x q) (hK : ¬ KShape κ x p q) :
    0 < height x p q := by
  rcases eq_or_lt_of_le (show 0 ≤ height x p q from dist_nonneg) with h | h
  · exfalso
    apply hK
    rw [kshape_short hκ0 hκ1 hpq h1.le h2.le]
    have hs := tI_par_sq x p q hpq 0
    simp only [zero_smul, add_zero] at hs
    exact collinear_gap (dist_pos.mpr hpq) hκ1 h.symm dist_nonneg dist_nonneg hs.1 hs.2 h1 h2
  · exact h

/-- A point whose distances to `p` and `q` differ by strictly less than `κ * dist p q` is not one of its own `E2` targets: every point of `e2Targets κ x p q` has `|dist t p - dist t q| = κ * dist p q`, so `x` itself cannot lie in `e2Targets κ x p q` under the hypothesis `h`. -/
private theorem notin_e2 {κ : ℝ} {x p q : P} (h : |dist x p - dist x q| < κ * dist p q) :
    x ∉ e2Targets κ x p q := by
  rintro ⟨s, -, ⟨-, h1⟩ | ⟨-, h1⟩⟩
  · have := le_abs_self (dist x p - dist x q); linarith
  · have := neg_abs_le (dist x p - dist x q); linarith

/-- The `E3` arrival distance `ℓ = L / (1 + κ)` splits `L` as `ℓ + κ * ℓ = L`, provided `1 + κ > 0` (`h`). Used when a point at distance `ℓ` from both `p` and `q` lies in `InKpq` for the parameter `κ`. -/
private theorem ell_id (L κ : ℝ) (h : 0 < 1 + κ) : L / (1 + κ) + κ * (L / (1 + κ)) = L := by
  rw [show L / (1 + κ) + κ * (L / (1 + κ)) = L / (1 + κ) * (1 + κ) by ring]
  exact div_mul_cancel₀ _ h.ne'

/-- If `x` itself is a nearest point of `A` to `x` (`h : x ∈ nearest A x`), then `nearest A x = {x}`: every other nearest point `t` satisfies `dist x t ≤ dist x x = 0`, hence `t = x`. -/
private theorem self_nearest {A : Set P} {x : P} (h : x ∈ nearest A x) : nearest A x = {x} := by
  ext t
  simp only [Set.mem_singleton_iff]
  constructor
  · intro ht
    have := ht.2 x h.1
    rw [dist_self] at this
    exact (dist_le_zero.mp this).symm
  · rintro rfl; exact h

/-- A point strictly between `x` and a nearest point `g` of `A` (`hz : z ∈ segment ℝ x g`, `hzg : z ≠ g`) is not in `A` unless it is `g`: if `z = y ∈ A` with `y ≠ g` (`hy`, `hyg`), then `dist x z < dist x g` by additivity of distance along the segment, contradicting `hg : g ∈ nearest A x`. -/
private theorem seg_avoid {A : Set P} {x g z y : P} (hg : g ∈ nearest A x)
    (hz : z ∈ segment ℝ x g) (hzg : z ≠ g) (hy : y ∈ A) (hyg : y ≠ g) : z ≠ y := by
  rintro rfl
  have h1 := dist_add_dist_of_mem_segment hz
  have h2 := hg.2 z hy
  have h3 : 0 < dist z g := dist_pos.mpr hzg
  linarith

/-- If `x` is a mover, i.e. `x ∉ Rule F x p q` (`hm`), and the pattern is not of type II (`hI`), then `x`, `p`, `q` are pairwise distinct, and exactly one branch of the rule applies, in priority order: `InKpq (kap F) x p q`; or outside `K` and `E1 (kap F) x p q`; or outside `K` and `E1` and `E2 (kap F) x p q`; or outside `K`, `E1` and `E2` and `E3 (kap F) x p q`. The final `else` branch of `ruleI` would give `Rule F x p q = {x}`, contradicting `hm`. -/
private theorem mover_cases (F : Multiset P) (hI : ¬ IsTypeII F) {x p q : P}
    (hm : x ∉ Rule F x p q) :
    ¬ (x = p ∨ x = q ∨ p = q) ∧ (InKpq (kap F) x p q ∨
      (¬ InKpq (kap F) x p q ∧ E1 (kap F) x p q) ∨
      (¬ InKpq (kap F) x p q ∧ ¬ E1 (kap F) x p q ∧ E2 (kap F) x p q) ∨
      (¬ InKpq (kap F) x p q ∧ ¬ E1 (kap F) x p q ∧ ¬ E2 (kap F) x p q ∧
        E3 (kap F) x p q)) := by
  by_cases hd : x = p ∨ x = q ∨ p = q
  · exact (hm (by rw [rule_dist F hd]; rfl)).elim
  refine ⟨hd, ?_⟩
  by_cases hk : InKpq (kap F) x p q
  · exact Or.inl hk
  by_cases h1 : E1 (kap F) x p q
  · exact Or.inr (Or.inl ⟨hk, h1⟩)
  by_cases h2 : E2 (kap F) x p q
  · exact Or.inr (Or.inr (Or.inl ⟨hk, h1, h2⟩))
  by_cases h3 : E3 (kap F) x p q
  · exact Or.inr (Or.inr (Or.inr ⟨hk, h1, h2, h3⟩))
  exact (hm (by rw [rule_other F hI hk h1 h2 h3]; rfl)).elim

/-- While one robot is a mover, the two others stay. -/
private theorem others_of (F : Multiset P) (hI : ¬ IsTypeII F) (hκ : 0 < kap F) {x p q : P}
    (hxp : x ≠ p) (hxq : x ≠ q)
    (h : InKpq (kap F) x p q ∨ (¬ KShape (kap F) x p q ∧
      ((dist p q < dist x p ∧ dist p q < dist x q) ∨
        (dist x p = dist x q ∧ dist x p < dist p q)))) :
    Rule F p x q = {p} ∧ Rule F q x p = {q} := by
  have hpx : 0 ≤ kap F * dist p x := mul_nonneg hκ.le dist_nonneg
  have hqx : 0 ≤ kap F * dist q x := mul_nonneg hκ.le dist_nonneg
  rcases h with hk | ⟨hK, hs⟩
  · have l1 := tI_lens_q hκ hk hxp
    have l2 := tI_lens_p hκ hk hxq
    have kp : KShape (kap F) p x q := Or.inr (Or.inl hk)
    have kq : KShape (kap F) q x p := Or.inr (Or.inl ((tI_inKpq_swap _ x p q).mp hk))
    exact ⟨rule_other F hI (fun a => by linarith [a.1]) (fun a => a.1 kp) (fun a => a.1 kp)
        (fun a => a.1 kp),
      rule_other F hI (fun a => by linarith [a.1, dist_comm q p]) (fun a => a.1 kq)
        (fun a => a.1 kq) (fun a => a.1 kq)⟩
  · have n1 : ¬ InKpq (kap F) p x q := fun a => hK (Or.inr (Or.inl a))
    have n2 : ¬ InKpq (kap F) q x p := fun a => hK (Or.inr (Or.inr a))
    rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · exact ⟨rule_other F hI n1 (fun a => by linarith [a.2.2.1]) (fun a => by linarith [a.2.2.1])
          (fun a => by linarith [a.2.1, dist_comm p x]),
        rule_other F hI n2 (fun a => by linarith [a.2.2.1, dist_comm q p])
          (fun a => by linarith [a.2.2.1, dist_comm q p])
          (fun a => by linarith [a.2.1, dist_comm q x, dist_comm q p])⟩
    · exact ⟨rule_other F hI n1 (fun a => by linarith [a.2.1, dist_comm p x])
          (fun a => by linarith [a.2.1, dist_comm p x])
          (fun a => by linarith [a.2.1, dist_comm p x]),
        rule_other F hI n2 (fun a => by linarith [a.2.1, dist_comm q x])
          (fun a => by linarith [a.2.1, dist_comm q x])
          (fun a => by linarith [a.2.1, dist_comm q x, dist_comm q p])⟩

/-- A robot that lies in its own target set has no other target. -/
private theorem self_single (F : Multiset P) (hF : F.card = 3) (hI : ¬ IsTypeII F)
    {x p q : P} (hx : x ∈ Rule F x p q) : Rule F x p q = {x} := by
  obtain ⟨hk0, hk1⟩ := kap_pos F hF hI
  by_cases hd : x = p ∨ x = q ∨ p = q
  · exact rule_dist F hd
  have hpq : p ≠ q := fun h => hd (Or.inr (Or.inr h))
  by_cases hk : InKpq (kap F) x p q
  · rw [rule_K F hI hd hk] at hx ⊢; exact self_nearest hx
  by_cases h1 : E1 (kap F) x p q
  · rw [rule_E1 F hI hd hk h1] at hx ⊢
    rw [Set.singleton_eq_singleton_iff]; exact (Set.mem_singleton_iff.mp hx).symm
  by_cases h2 : E2 (kap F) x p q
  · rw [rule_E2 F hI hd hk h1 h2] at hx
    exact (notin_e2 (abs_lt_of hk0 (by linarith) hpq h2.2.1 h2.2.2.1 h2.1) hx).elim
  by_cases h3 : E3 (kap F) x p q
  · rw [rule_E3 F hI hd hk h1 h2 h3] at hx ⊢
    obtain ⟨g, hg, -⟩ := tI_e3_path hk0 hk1 x p q hpq h3.2.1 h3.2.2 hk
    rw [hg] at hx ⊢
    rw [Set.mem_singleton_iff.mp hx]
  · exact rule_other F hI hk h1 h2 h3

/-- For a pattern `F` of three points (`hF`), not a triple point (`hnp`) and not of type II (`hI`), the target set `Rule F x p q` is nonempty for all `x p q`. In the degenerate cases it is `{x}`; in the `K` case it is `nearest (Cand F p q) x` (`nearest_nonempty`); in the `E1` and `E3` cases it is a singleton target; in the `E2` case a target exists by `tI_e2_path`; otherwise it is `{x}` again. -/
private theorem rule_nonempty (F : Multiset P) (hF : F.card = 3)
    (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p) (hI : ¬ IsTypeII F) (x p q : P) :
    (Rule F x p q).Nonempty := by
  obtain ⟨hk0, hk1⟩ := kap_pos F hF hI
  by_cases hd : x = p ∨ x = q ∨ p = q
  · rw [rule_dist F hd]; exact ⟨x, rfl⟩
  have hpq : p ≠ q := fun h => hd (Or.inr (Or.inr h))
  have hpq0 : 0 < dist p q := dist_pos.mpr hpq
  by_cases hk : InKpq (kap F) x p q
  · rw [rule_K F hI hd hk]; exact nearest_nonempty F hF hnp hI hpq x
  by_cases h1 : E1 (kap F) x p q
  · rw [rule_E1 F hI hd hk h1]; exact ⟨_, rfl⟩
  by_cases h2 : E2 (kap F) x p q
  · rw [rule_E2 F hI hd hk h1 h2]
    exact (tI_e2_path hk0 (by linarith) x p q hpq (by linarith [h2.2.2.2])
      (abs_lt_of hk0 (by linarith) hpq h2.2.1 h2.2.2.1 h2.1)).1
  by_cases h3 : E3 (kap F) x p q
  · rw [rule_E3 F hI hd hk h1 h2 h3]
    obtain ⟨g, hg, -⟩ := tI_e3_path hk0 hk1 x p q hpq h3.2.1 h3.2.2 hk
    rw [hg]; exact ⟨g, rfl⟩
  · rw [rule_other F hI hk h1 h2 h3]; exact ⟨x, rfl⟩

/-- A mover outside `K`: `pq` the unique shortest side, or `x` the apex over a longer base. -/
private theorem moves_of (F : Multiset P) (hF : F.card = 3) (hI : ¬ IsTypeII F) {y a b : P}
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) (hK : ¬ KShape (kap F) y a b)
    (hs : (dist a b < dist y a ∧ dist a b < dist y b) ∨
      (dist y a = dist y b ∧ dist y a < dist a b)) :
    Rule F y a b ≠ {y} := by
  obtain ⟨hk0, hk1⟩ := kap_pos F hF hI
  have hd : ¬ (y = a ∨ y = b ∨ a = b) := by tauto
  have hk : ¬ InKpq (kap F) y a b := fun h => hK (Or.inl h)
  intro hst
  have hy : y ∈ Rule F y a b := by rw [hst]; rfl
  rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · by_cases h1 : E1 (kap F) y a b
    · rw [rule_E1 F hI hd hk h1] at hy
      have hh := height_pos hk0 (by linarith) hab s1 s2 hK
      have := (tI_e1_path y a b hab hh h1.2.2.2).1
      rw [← Set.mem_singleton_iff.mp hy] at this
      linarith [h1.2.2.2]
    · have h2 : E2 (kap F) y a b := ⟨hK, s1, s2, not_lt.mp fun h => h1 ⟨hK, s1, s2, h⟩⟩
      rw [rule_E2 F hI hd hk h1 h2] at hy
      exact notin_e2 (abs_lt_of hk0 (by linarith) hab s1 s2 hK) hy
  · have h1 : ¬ E1 (kap F) y a b := fun h => by linarith [h.2.1]
    have h2 : ¬ E2 (kap F) y a b := fun h => by linarith [h.2.1]
    have h3 : E3 (kap F) y a b := ⟨hK, s1, s2⟩
    rw [rule_E3 F hI hd hk h1 h2 h3] at hy
    obtain ⟨g, hg, hga, hgb, -⟩ := tI_e3_path hk0 hk1 y a b hab s1 s2 hk
    rw [hg, Set.mem_singleton_iff] at hy
    apply hk
    rw [hy]
    unfold InKpq
    rw [hga, hgb]
    have := ell_id (dist a b) (kap F) (by linarith)
    exact ⟨this.le, this.le⟩

/-- **Interrupted move**: the mover keeps its target, the others stay. -/
private theorem keep_tri (F : Multiset P) (hF : F.card = 3)
    (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p) (hI : ¬ IsTypeII F) {x p q g z : P}
    (hm : x ∉ Rule F x p q) (hg : g ∈ Rule F x p q)
    (hz : z ∈ segment ℝ x g) (hzx : z ≠ x) (hzg : z ≠ g) :
    Rule F z p q = {g} ∧ Rule F p z q = {p} ∧ Rule F q z p = {q} := by
  obtain ⟨hk0, hk1⟩ := kap_pos F hF hI
  obtain ⟨hd, hcase⟩ := mover_cases F hI hm
  have hxp : x ≠ p := fun h => hd (Or.inl h)
  have hxq : x ≠ q := fun h => hd (Or.inr (Or.inl h))
  have hpq : p ≠ q := fun h => hd (Or.inr (Or.inr h))
  have hpq0 : 0 < dist p q := dist_pos.mpr hpq
  rcases hcase with hk | ⟨hk, h1⟩ | ⟨hk, h1, h2⟩ | ⟨hk, h1, h2, h3⟩
  · rw [rule_K F hI hd hk] at hg
    obtain ⟨hgK, htype⟩ := cand_inK F hF hnp hI hpq hg.1
    have hzK : InKpq (kap F) z p q := (inKpq_convex hk0.le p q).segment_subset hk hgK hz
    have hzpq : z ≠ p ∧ z ≠ q := by
      rcases htype with ⟨-, hgp, hgq, -⟩ | ⟨ha, -⟩
      · obtain ⟨-, h1, h2⟩ := tI_K_segment hk0 hk hgK hxp hxq hgp hgq hz
        exact ⟨h1, h2⟩
      · have hpC : p ∈ Cand F p q := (cand_iffIV F hF hnp ha hpq p).mpr (Or.inl rfl)
        have hqC : q ∈ Cand F p q := (cand_iffIV F hF hnp ha hpq q).mpr (Or.inr rfl)
        constructor
        · by_cases hgp : p = g
          · rw [hgp]; exact hzg
          · exact seg_avoid hg hz hzg hpC hgp
        · by_cases hgq : q = g
          · rw [hgq]; exact hzg
          · exact seg_avoid hg hz hzg hqC hgq
    have hzd : ¬ (z = p ∨ z = q ∨ p = q) := by
      rintro (h | h | h)
      · exact hzpq.1 h
      · exact hzpq.2 h
      · exact hpq h
    refine ⟨?_, others_of F hI hk0 hzpq.1 hzpq.2 (Or.inl hzK)⟩
    rw [rule_K F hI hzd hzK]
    exact nearest_persist _ x g z hg hz hzx
  · rw [rule_E1 F hI hd hk h1, Set.mem_singleton_iff] at hg
    subst hg
    have hh := height_pos hk0 (by linarith) hpq h1.2.1 h1.2.2.1 h1.1
    obtain ⟨-, hpath⟩ := tI_e1_path x p q hpq hh h1.2.2.2
    obtain ⟨he, -, hlow, hzp, hzq, habs⟩ := hpath z hz
    have hzp' : dist p q < dist z p := lt_of_lt_of_le h1.2.1 hzp
    have hzq' : dist p q < dist z q := lt_of_lt_of_le h1.2.2.1 hzq
    have hxabs := abs_lt_of hk0 (by linarith) hpq h1.2.1 h1.2.2.1 h1.1
    have hzK : ¬ KShape (kap F) z p q := fun h =>
      absurd ((kshape_short hk0 (by linarith) hpq hzp'.le hzq'.le).mp h)
        (not_le.mpr (lt_of_le_of_lt habs hxabs))
    have hz1 : E1 (kap F) z p q := ⟨hzK, hzp', hzq', hlow hzg⟩
    have hzk : ¬ InKpq (kap F) z p q := fun h => hzK (Or.inl h)
    have hzd : ¬ (z = p ∨ z = q ∨ p = q) := by
      rintro (h | h | h)
      · rw [h, dist_self] at hzp'; linarith
      · rw [h, dist_self] at hzq'; linarith
      · exact hpq h
    exact ⟨by rw [rule_E1 F hI hzd hzk hz1, he],
      others_of F hI hk0 (fun h => hzd (Or.inl h)) (fun h => hzd (Or.inr (Or.inl h)))
        (Or.inr ⟨hzK, Or.inl ⟨hzp', hzq'⟩⟩)⟩
  · rw [rule_E2 F hI hd hk h1 h2] at hg
    have hxabs := abs_lt_of hk0 (by linarith) hpq h2.2.1 h2.2.2.1 h2.1
    obtain ⟨-, hpath⟩ := tI_e2_path hk0 (by linarith) x p q hpq (by linarith [h2.2.2.2]) hxabs
    obtain ⟨-, -, hpz⟩ := hpath g hg
    obtain ⟨he, habs, hhz⟩ := hpz z hz hzx hzg
    have hl := tI_height_le z p q hpq
    have hzp' : dist p q < dist z p := by linarith [h2.2.2.2, hl.1]
    have hzq' : dist p q < dist z q := by linarith [h2.2.2.2, hl.2]
    have hzK : ¬ KShape (kap F) z p q := fun h =>
      absurd ((kshape_short hk0 (by linarith) hpq hzp'.le hzq'.le).mp h) (not_le.mpr habs)
    have hz1 : ¬ E1 (kap F) z p q := fun h => by linarith [h.2.2.2, h2.2.2.2]
    have hz2 : E2 (kap F) z p q := ⟨hzK, hzp', hzq', by rw [hhz]; exact h2.2.2.2⟩
    have hzk : ¬ InKpq (kap F) z p q := fun h => hzK (Or.inl h)
    have hzd : ¬ (z = p ∨ z = q ∨ p = q) := by
      rintro (h | h | h)
      · rw [h, dist_self] at hzp'; linarith
      · rw [h, dist_self] at hzq'; linarith
      · exact hpq h
    exact ⟨by rw [rule_E2 F hI hzd hzk hz1 hz2, he],
      others_of F hI hk0 (fun h => hzd (Or.inl h)) (fun h => hzd (Or.inr (Or.inl h)))
        (Or.inr ⟨hzK, Or.inl ⟨hzp', hzq'⟩⟩)⟩
  · rw [rule_E3 F hI hd hk h1 h2 h3] at hg
    obtain ⟨g0, hg0, -, -, hpath⟩ := tI_e3_path hk0 hk1 x p q hpq h3.2.1 h3.2.2 hk
    rw [hg0, Set.mem_singleton_iff] at hg
    subst hg
    obtain ⟨he, hlt, hzk, hray⟩ := hpath z hz hzg
    have hzK : ¬ KShape (kap F) z p q := fun h => hzk ((kshape_iso hk0.le he hlt).mp h)
    have hz1 : ¬ E1 (kap F) z p q := fun h => by linarith [h.2.1]
    have hz2 : ¬ E2 (kap F) z p q := fun h => by linarith [h.2.1]
    have hz3 : E3 (kap F) z p q := ⟨hzK, he, hlt⟩
    have hzd : ¬ (z = p ∨ z = q ∨ p = q) := by
      rintro (h | h | h)
      · rw [h, dist_self] at he; linarith
      · rw [h, dist_self] at he; linarith [dist_comm q p]
      · exact hpq h
    exact ⟨by rw [rule_E3 F hI hzd hzk hz1 hz2 hz3, hray],
      others_of F hI hk0 (fun h => hzd (Or.inl h)) (fun h => hzd (Or.inr (Or.inl h)))
        (Or.inr ⟨hzK, Or.inr ⟨he, hlt⟩⟩)⟩

/-- **Arrival**: what the configuration looks like after the mover reaches its target. -/
private theorem arrive (F : Multiset P) (hF : F.card = 3)
    (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p) (hI : ¬ IsTypeII F) {x p q g : P}
    (hm : x ∉ Rule F x p q) (hg : g ∈ Rule F x p q) :
    ((Rule F g p q = {g} ∧ Rule F p g q = {p} ∧ Rule F q g p = {q}) ∧
        ((g ≠ p ∧ g ≠ q ∧ p ≠ q ∧ ¬ (dist g p = dist g q ∧ dist g p = dist p q)) ∨
          (aF F = 0 ∧ p ≠ q ∧ (g = p ∨ g = q)))) ∨
      (¬ KShape (kap F) x p q ∧ E1 (kap F) x p q ∧ E2 (kap F) g p q ∧ p ≠ q) ∨
      (¬ KShape (kap F) x p q ∧ KShape (kap F) g p q ∧ g ≠ p ∧ g ≠ q ∧ p ≠ q ∧
        ¬ (dist g p = dist g q ∧ dist g p = dist p q)) := by
  obtain ⟨hk0, hk1⟩ := kap_pos F hF hI
  obtain ⟨hd, hcase⟩ := mover_cases F hI hm
  have hpq : p ≠ q := fun h => hd (Or.inr (Or.inr h))
  have hpq0 : 0 < dist p q := dist_pos.mpr hpq
  rcases hcase with hk | ⟨hk, h1⟩ | ⟨hk, h1, h2⟩ | ⟨hk, h1, h2, h3⟩
  · left
    rw [rule_K F hI hd hk] at hg
    obtain ⟨hgK, htype⟩ := cand_inK F hF hnp hI hpq hg.1
    rcases htype with ⟨-, hgp, hgq, hne⟩ | ⟨ha, hgpq⟩
    · have hgd : ¬ (g = p ∨ g = q ∨ p = q) := by tauto
      refine ⟨⟨?_, others_of F hI hk0 hgp hgq (Or.inl hgK)⟩,
        Or.inl ⟨hgp, hgq, hpq, fun h => hne h.2⟩⟩
      rw [rule_K F hI hgd hgK]
      exact self_nearest ⟨hg.1, fun t' _ => by rw [dist_self]; exact dist_nonneg⟩
    · refine ⟨?_, Or.inr ⟨ha, hpq, hgpq⟩⟩
      rcases hgpq with h | h <;> rw [h]
      · exact ⟨rule_dist F (Or.inl rfl), rule_dist F (Or.inl rfl),
          rule_dist F (Or.inr (Or.inr rfl))⟩
      · exact ⟨rule_dist F (Or.inr (Or.inl rfl)), rule_dist F (Or.inr (Or.inr rfl)),
          rule_dist F (Or.inl rfl)⟩
  · right; left
    have hK : ¬ KShape (kap F) x p q := h1.1
    rw [rule_E1 F hI hd hk h1, Set.mem_singleton_iff] at hg
    subst hg
    have hh := height_pos hk0 (by linarith) hpq h1.2.1 h1.2.2.1 h1.1
    obtain ⟨hgh, hpath⟩ := tI_e1_path x p q hpq hh h1.2.2.2
    obtain ⟨-, -, -, hzp, hzq, habs⟩ := hpath _ (right_mem_segment ℝ x (e1Target x p q))
    have hzp' : dist p q < dist (e1Target x p q) p := lt_of_lt_of_le h1.2.1 hzp
    have hzq' : dist p q < dist (e1Target x p q) q := lt_of_lt_of_le h1.2.2.1 hzq
    have hxabs := abs_lt_of hk0 (by linarith) hpq h1.2.1 h1.2.2.1 h1.1
    have hzK : ¬ KShape (kap F) (e1Target x p q) p q := fun h =>
      absurd ((kshape_short hk0 (by linarith) hpq hzp'.le hzq'.le).mp h)
        (not_le.mpr (lt_of_le_of_lt habs hxabs))
    exact ⟨hK, h1, ⟨hzK, hzp', hzq', hgh.ge⟩, hpq⟩
  · right; right
    rw [rule_E2 F hI hd hk h1 h2] at hg
    have hxabs := abs_lt_of hk0 (by linarith) hpq h2.2.1 h2.2.2.1 h2.1
    obtain ⟨-, hpath⟩ := tI_e2_path hk0 (by linarith) x p q hpq (by linarith [h2.2.2.2]) hxabs
    obtain ⟨habs, hhg, -⟩ := hpath g hg
    have hl := tI_height_le g p q hpq
    have hgp' : dist p q < dist g p := by linarith [h2.2.2.2, hl.1]
    have hgq' : dist p q < dist g q := by linarith [h2.2.2.2, hl.2]
    refine ⟨h2.1, (kshape_short hk0 (by linarith) hpq hgp'.le hgq'.le).mpr habs.ge, ?_, ?_,
      hpq, fun h => by linarith [h.2]⟩
    · rintro rfl; rw [dist_self] at hgp'; linarith
    · rintro rfl; rw [dist_self] at hgq'; linarith
  · right; right
    rw [rule_E3 F hI hd hk h1 h2 h3] at hg
    obtain ⟨g0, hg0, hgp, hgq, -⟩ := tI_e3_path hk0 hk1 x p q hpq h3.2.1 h3.2.2 hk
    rw [hg0, Set.mem_singleton_iff] at hg
    subst hg
    have hℓ := ell_id (dist p q) (kap F) (by linarith)
    have hℓ0 : 0 < dist p q / (1 + kap F) := div_pos hpq0 (by linarith)
    have hℓ1 : dist p q / (1 + kap F) < dist p q := div_lt_self hpq0 (by linarith)
    refine ⟨h3.1, Or.inl ⟨by rw [hgp, hgq]; exact hℓ.le, by rw [hgp, hgq]; exact hℓ.le⟩,
      ?_, ?_, hpq, fun h => by linarith [h.2]⟩
    · intro h; rw [h, dist_self] at hgp; linarith
    · intro h; rw [h, dist_self] at hgq; linarith

/-- For real numbers `d1`, `d2` and `d3`, exactly one of the seven exhaustive cases holds: one of them is strictly smaller than the other two, two are equal and strictly smaller than the third, or all three are equal. -/
private theorem tri_cases (d1 d2 d3 : ℝ) :
    (d1 < d2 ∧ d1 < d3) ∨ (d2 < d1 ∧ d2 < d3) ∨ (d3 < d1 ∧ d3 < d2) ∨ (d2 = d3 ∧ d2 < d1) ∨
      (d1 = d3 ∧ d1 < d2) ∨ (d1 = d2 ∧ d1 < d3) ∨ (d1 = d2 ∧ d2 = d3) := by
  rcases lt_trichotomy d1 d2 with h12 | h12 | h12 <;>
  rcases lt_trichotomy d1 d3 with h13 | h13 | h13 <;>
  rcases lt_trichotomy d2 d3 with h23 | h23 | h23 <;>
  first
  | exact Or.inl ⟨h12, h13⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩)))))

/-- **Final shapes**: three distinct robots, not equilateral, that all stay form `F`. -/
private theorem final_tri (F : Multiset P) (hF : F.card = 3) (hI : ¬ IsTypeII F) {x p q : P}
    (hxp : x ≠ p) (hxq : x ≠ q) (hpq : p ≠ q)
    (sx : Rule F x p q = {x}) (sp : Rule F p x q = {p}) (sq : Rule F q x p = {q})
    (heq : ¬ (dist x p = dist x q ∧ dist x p = dist p q)) :
    ∃ σ : P → P, MobilityMatters.Specs.IsSimilarity σ ∧ ({x, p, q} : Multiset P) = F.map σ := by
  have hdx : ¬ (x = p ∨ x = q ∨ p = q) := by tauto
  have hdp : ¬ (p = x ∨ p = q ∨ x = q) := by
    rintro (h | h | h)
    · exact hxp h.symm
    · exact hpq h
    · exact hxq h
  have hdq : ¬ (q = x ∨ q = p ∨ x = p) := by
    rintro (h | h | h)
    · exact hxq h.symm
    · exact hpq h.symm
    · exact hxp h
  by_cases k1 : InKpq (kap F) x p q
  · rw [rule_K F hI hdx k1] at sx
    have hx : x ∈ nearest (Cand F p q) x := by rw [sx]; rfl
    obtain ⟨σ, hσ, hS⟩ := hx.1.1
    rw [snapshot_tuple] at hS
    exact ⟨σ, hσ, (rot3 x p q).trans hS⟩
  by_cases k2 : InKpq (kap F) p x q
  · rw [rule_K F hI hdp k2] at sp
    have hp : p ∈ nearest (Cand F x q) p := by rw [sp]; rfl
    obtain ⟨σ, hσ, hS⟩ := hp.1.1
    rw [snapshot_tuple] at hS
    exact ⟨σ, hσ, (swap23 x p q).trans hS⟩
  by_cases k3 : InKpq (kap F) q x p
  · rw [rule_K F hI hdq k3] at sq
    have hq : q ∈ nearest (Cand F x p) q := by rw [sq]; rfl
    obtain ⟨σ, hσ, hS⟩ := hq.1.1
    rw [snapshot_tuple] at hS
    exact ⟨σ, hσ, hS⟩
  have hK : ¬ KShape (kap F) x p q := by
    rintro (h | h | h)
    · exact k1 h
    · exact k2 h
    · exact k3 h
  exfalso
  have hKp : ¬ KShape (kap F) p x q := fun h => hK ((kshape_rot _ x p q).mpr h)
  have hKq : ¬ KShape (kap F) q x p := fun h =>
    hK ((kshape_swap _ x p q).mpr ((kshape_rot _ x q p).mpr h))
  have c1 := dist_comm p x
  have c2 := dist_comm q x
  have c3 := dist_comm q p
  rcases tri_cases (dist p q) (dist x q) (dist x p) with h | h | h | h | h | h | h
  · exact moves_of F hF hI hxp hxq hpq hK (Or.inl ⟨h.2, h.1⟩) sx
  · exact moves_of F hF hI (Ne.symm hxp) hpq hxq hKp
      (Or.inl ⟨by linarith, by linarith⟩) sp
  · exact moves_of F hF hI (Ne.symm hxq) (Ne.symm hpq) hxp hKq
      (Or.inl ⟨by linarith, by linarith⟩) sq
  · exact moves_of F hF hI hxp hxq hpq hK (Or.inr ⟨by linarith, by linarith⟩) sx
  · exact moves_of F hF hI (Ne.symm hxp) hpq hxq hKp
      (Or.inr ⟨by linarith, by linarith⟩) sp
  · exact moves_of F hF hI (Ne.symm hxq) (Ne.symm hpq) hxp hKq
      (Or.inr ⟨by linarith, by linarith⟩) sq
  · exact heq ⟨by linarith, by linarith⟩

/-- The squared norm of the difference `u - v` expands, for points `u` and `v` in `P`, as `||u|| ^ 2 + ||v|| ^ 2 - 2 * inner ℝ u v`. -/
private theorem tI_norm_sub_sq (u v : P) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * inner ℝ u v := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_comm v u]
  ring

/-- The signed parameter `tI_pp x p q` along the segment from `p` to `q` giving the orthogonal projection of `x`: `(dist x p ^ 2 + dist p q ^ 2 - dist x q ^ 2) / (2 * dist p q ^ 2)`. Thus `foot x p q = p + tI_pp x p q • (q - p)` when `p ≠ q`. -/
noncomputable def tI_pp (x p q : P) : ℝ :=
  (dist x p ^ 2 + dist p q ^ 2 - dist x q ^ 2) / (2 * dist p q ^ 2)

/-- For `p ≠ q` (`hpq`), the foot of the perpendicular from `x` to the line through `p` and `q` is `p + tI_pp x p q • (q - p)`, i.e. `p` advanced by the fraction `tI_pp x p q` of the vector `q - p`. -/
private theorem tI_foot_eq (x p q : P) (hpq : p ≠ q) :
    foot x p q = p + tI_pp x p q • (q - p) :=
  foot_eq_projection x p q hpq

/-- The foot of the perpendicular from `x` to the line through `p` and `q` does not depend on the order of the endpoints: `foot x p q = foot x q p`. -/
private theorem tI_foot_swap (x p q : P) : foot x p q = foot x q p :=
  foot_swap x p q

/-- The height of `x` above the line through `p` and `q`, namely `dist x (foot x p q)`, does not depend on the order of the endpoints: `height x p q = height x q p`. -/
private theorem height_swap (x p q : P) : height x p q = height x q p := by
  simp only [height, tI_foot_swap x p q]

/-- When `x` does not lie in its own target set, the two other robots stay. -/
private theorem others_mover (F : Multiset P) (hF : F.card = 3) (hI : ¬ IsTypeII F)
    {x p q : P} (hm : x ∉ Rule F x p q) : Rule F p x q = {p} ∧ Rule F q x p = {q} := by
  obtain ⟨hk0, -⟩ := kap_pos F hF hI
  obtain ⟨hd, hcase⟩ := mover_cases F hI hm
  have hxp : x ≠ p := fun h => hd (Or.inl h)
  have hxq : x ≠ q := fun h => hd (Or.inr (Or.inl h))
  rcases hcase with hk | ⟨-, h1⟩ | ⟨-, -, h2⟩ | ⟨-, -, -, h3⟩
  · exact others_of F hI hk0 hxp hxq (Or.inl hk)
  · exact others_of F hI hk0 hxp hxq (Or.inr ⟨h1.1, Or.inl ⟨h1.2.1, h1.2.2.1⟩⟩)
  · exact others_of F hI hk0 hxp hxq (Or.inr ⟨h2.1, Or.inl ⟨h2.2.1, h2.2.2.1⟩⟩)
  · exact others_of F hI hk0 hxp hxq (Or.inr ⟨h3.1, Or.inr ⟨h3.2.1, h3.2.2⟩⟩)

/-- Three pairwise distinct indices `m`, `j` and `k` of `Fin 3` exhaust the six permutations of `0`, `1` and `2`, in the order given. -/
private theorem perm6 : ∀ m j k : Fin 3, m ≠ j → m ≠ k → j ≠ k →
    (m = 0 ∧ j = 1 ∧ k = 2) ∨ (m = 0 ∧ j = 2 ∧ k = 1) ∨ (m = 1 ∧ j = 0 ∧ k = 2) ∨
    (m = 1 ∧ j = 2 ∧ k = 0) ∨ (m = 2 ∧ j = 0 ∧ k = 1) ∨ (m = 2 ∧ j = 1 ∧ k = 0) := by decide

/-- Two orderings of the pairwise distinct indices `m`, `j`, `k` and `i`, `i'`, `i''` of `Fin 3` are related by one of the six permutations of the three positions, matching the first ordering to the second. -/
private theorem perm_rel : ∀ m j k i i' i'' : Fin 3, m ≠ j → m ≠ k → j ≠ k →
    i ≠ i' → i ≠ i'' → i' ≠ i'' →
    (m = i ∧ j = i' ∧ k = i'') ∨ (m = i ∧ k = i' ∧ j = i'') ∨ (j = i ∧ m = i' ∧ k = i'') ∨
    (j = i ∧ k = i' ∧ m = i'') ∨ (k = i ∧ m = i' ∧ j = i'') ∨ (k = i ∧ j = i' ∧ m = i'') := by
  decide

/-- For pairwise distinct indices `m`, `j` and `k` of `Fin 3` (`hmj`, `hmk`, `hjk`), `KShape κ (c m) (c j) (c k)` holds exactly when `KShape κ (c 0) (c 1) (c 2)` does: the `K`-shape property does not depend on which ordering of the three robots is used. -/
private theorem kshape_perm (κ : ℝ) (c : Config 3) {m j k : Fin 3} (hmj : m ≠ j) (hmk : m ≠ k)
    (hjk : j ≠ k) : KShape κ (c m) (c j) (c k) ↔ KShape κ (c 0) (c 1) (c 2) := by
  rcases perm6 m j k hmj hmk hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Iff.rfl
  · exact (kshape_swap κ (c 0) (c 1) (c 2)).symm
  · exact (kshape_rot κ (c 0) (c 1) (c 2)).symm
  · exact (kshape_swap κ (c 1) (c 2) (c 0)).trans (kshape_rot κ (c 0) (c 1) (c 2)).symm
  · exact (kshape_rot κ (c 2) (c 0) (c 1)).trans (kshape_swap κ (c 0) (c 1) (c 2)).symm
  · exact (kshape_swap κ (c 2) (c 1) (c 0)).trans
      ((kshape_rot κ (c 2) (c 0) (c 1)).trans (kshape_swap κ (c 0) (c 1) (c 2)).symm)

/-- Good configurations: injective and not equilateral, or (type IV) a double point. -/
def GoodI (F : Multiset P) (c : Config 3) : Prop :=
  (Function.Injective c ∧ ¬ ∀ i j : Fin 3, i ≠ j → dist (c i) (c j) = dist (c 0) (c 1)) ∨
    (aF F = 0 ∧ ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ c i = c j ∧ c i ≠ c k)

open Classical in
/-- `0` when every robot stays, `1` in `K`, `3` in `E1`, `2` otherwise (`E2`, `E3`). -/
noncomputable def measI (F : Multiset P) (c : Config 3) : ℕ :=
  if ∀ i, threeT F (strongSnapshot c) (c i) = {c i} then 0
  else if KShape (kap F) (c 0) (c 1) (c 2) then 1
  else if ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ E1 (kap F) (c i) (c j) (c k) then 3 else 2

private theorem meas_le_one (F : Multiset P) (c : Config 3)
    (h : KShape (kap F) (c 0) (c 1) (c 2)) : measI F c ≤ 1 := by
  unfold measI
  split_ifs <;> omega

private theorem meas_le_two (F : Multiset P) (c : Config 3)
    (h : ¬ ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ E1 (kap F) (c i) (c j) (c k)) :
    measI F c ≤ 2 := by
  unfold measI
  split_ifs <;> omega

private theorem meas_ge_one (F : Multiset P) (c : Config 3)
    (h : ¬ ∀ i, threeT F (strongSnapshot c) (c i) = {c i}) : 1 ≤ measI F c := by
  unfold measI
  split_ifs <;> omega

private theorem meas_ge_two (F : Multiset P) (c : Config 3)
    (h : ¬ ∀ i, threeT F (strongSnapshot c) (c i) = {c i})
    (hK : ¬ KShape (kap F) (c 0) (c 1) (c 2)) : 2 ≤ measI F c := by
  unfold measI
  split_ifs <;> omega

private theorem meas_three (F : Multiset P) (c : Config 3)
    (h : ¬ ∀ i, threeT F (strongSnapshot c) (c i) = {c i})
    (hK : ¬ KShape (kap F) (c 0) (c 1) (c 2))
    (hE : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ E1 (kap F) (c i) (c j) (c k)) :
    measI F c = 3 := by
  unfold measI
  split_ifs; rfl

private theorem double_stay (F : Multiset P) (c : Config 3) {i j : Fin 3} (hij : i ≠ j)
    (he : c i = c j) : ∀ l, threeT F (strongSnapshot c) (c l) = {c l} := by
  intro l
  obtain ⟨a, b, hla, hlb, hab, hcov⟩ := others3 l
  rw [threeT_snapshot F c l a b hla hlb hab]
  apply rule_dist
  rcases hcov i with rfl | rfl | rfl <;> rcases hcov j with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | exact Or.inl he | exact Or.inl he.symm
    | exact Or.inr (Or.inl he) | exact Or.inr (Or.inl he.symm)
    | exact Or.inr (Or.inr he) | exact Or.inr (Or.inr he.symm)

private theorem stayI (F : Multiset P) (hF : F.card = 3) (hI : ¬ IsTypeII F) (c : Config 3)
    (i : Fin 3) (h : c i ∈ threeT F (strongSnapshot c) (c i)) :
    threeT F (strongSnapshot c) (c i) = {c i} := by
  obtain ⟨j, k, hij, hik, hjk, -⟩ := others3 i
  rw [threeT_snapshot F c i j k hij hik hjk] at h ⊢
  exact self_single F hF hI h

private theorem finalI (F : Multiset P) (hF : F.card = 3)
    (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p) (hI : ¬ IsTypeII F) (c : Config 3)
    (hG : GoodI F c) (hs : ∀ i, threeT F (strongSnapshot c) (c i) = {c i}) :
    MobilityMatters.Specs.SimilarTo c F := by
  rcases hG with ⟨hinj, hne⟩ | ⟨ha, i, j, k, hij, hik, hjk, he, hne⟩
  · have s0 := hs 0
    have s1 := hs 1
    have s2 := hs 2
    rw [threeT_snapshot F c 0 1 2 (by decide) (by decide) (by decide)] at s0
    rw [threeT_snapshot F c 1 0 2 (by decide) (by decide) (by decide)] at s1
    rw [threeT_snapshot F c 2 0 1 (by decide) (by decide) (by decide)] at s2
    have h01 : c 0 ≠ c 1 := fun h => absurd (hinj h) (by decide)
    have h02 : c 0 ≠ c 2 := fun h => absurd (hinj h) (by decide)
    have h12 : c 1 ≠ c 2 := fun h => absurd (hinj h) (by decide)
    have hfin : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    obtain ⟨σ, hσ, hm⟩ := final_tri F hF hI h01 h02 h12 s0 s1 s2 (fun ⟨e1, e2⟩ => hne (by
      intro i j hij
      rcases hfin i with rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hij
        | rfl | exact e1.symm | exact e2.symm
        | (rw [dist_comm] <;> first | exact e1.symm | exact e2.symm)))
    exact ⟨σ, hσ, by
      rw [snapshot_triple c 0 1 2 (by decide) (by decide) (by decide)]; exact hm⟩
  · obtain ⟨A, B, hFe, hAB⟩ := fshapeIV F hF hnp ha
    obtain ⟨σ, hσ, hA, hB⟩ := twoSim hAB (show c k ≠ c i from Ne.symm hne)
    refine ⟨σ, hσ, ?_⟩
    rw [snapshot_triple c k i j (Ne.symm hik) (Ne.symm hjk) hij, ← he, hFe]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hA, hB]

private theorem singleI (F : Multiset P) (hF : F.card = 3) (hI : ¬ IsTypeII F) (c : Config 3)
    (m : Fin 3) (hm : c m ∉ threeT F (strongSnapshot c) (c m)) (j : Fin 3) (hjm : j ≠ m) :
    threeT F (strongSnapshot c) (c j) = {c j} := by
  obtain ⟨k, hmk, hjk, -⟩ := third3 m j (Ne.symm hjm)
  rw [threeT_snapshot F c m j k (Ne.symm hjm) hmk hjk] at hm
  rw [threeT_snapshot F c j m k hjm hjk hmk]
  exact (others_mover F hF hI hm).1

private theorem keepI (F : Multiset P) (hF : F.card = 3)
    (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p) (hI : ¬ IsTypeII F) (c : Config 3) (m : Fin 3)
    (hm : c m ∉ threeT F (strongSnapshot c) (c m)) (g : P)
    (hg : g ∈ threeT F (strongSnapshot c) (c m)) (z : P) (hz : z ∈ segment ℝ (c m) g)
    (hzm : z ≠ c m) (hzg : z ≠ g) :
    threeT F (strongSnapshot (Function.update c m z)) z = {g} ∧
      ∀ j, j ≠ m → threeT F (strongSnapshot (Function.update c m z)) (c j) = {c j} := by
  obtain ⟨j, k, hmj, hmk, hjk, hcov⟩ := others3 m
  rw [threeT_snapshot F c m j k hmj hmk hjk] at hm hg
  obtain ⟨k1, k2, k3⟩ := keep_tri F hF hnp hI hm hg hz hzm hzg
  have em : Function.update c m z m = z := Function.update_self m z c
  have ej : Function.update c m z j = c j := Function.update_of_ne (Ne.symm hmj) z c
  have ek : Function.update c m z k = c k := Function.update_of_ne (Ne.symm hmk) z c
  refine ⟨?_, fun i hi => ?_⟩
  · have := threeT_snapshot F (Function.update c m z) m j k hmj hmk hjk
    rw [em, ej, ek] at this
    rw [this, k1]
  · rcases hcov i with h | h | h
    · exact absurd h hi
    · rw [h]
      have := threeT_snapshot F (Function.update c m z) j m k (Ne.symm hmj) hjk hmk
      rw [em, ej, ek] at this
      rw [this, k2]
    · rw [h]
      have := threeT_snapshot F (Function.update c m z) k m j (Ne.symm hmk) (Ne.symm hjk) hmj
      rw [em, ej, ek] at this
      rw [this, k3]

private theorem nextI (F : Multiset P) (hF : F.card = 3)
    (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p) (hI : ¬ IsTypeII F) (c : Config 3) (m : Fin 3)
    (hm : c m ∉ threeT F (strongSnapshot c) (c m)) (g : P)
    (hg : g ∈ threeT F (strongSnapshot c) (c m)) :
    GoodI F (Function.update c m g) ∧ measI F (Function.update c m g) < measI F c := by
  obtain ⟨j, k, hmj, hmk, hjk, hcov⟩ := others3 m
  have hm' := hm
  have hg' := hg
  rw [threeT_snapshot F c m j k hmj hmk hjk] at hm' hg'
  have em : Function.update c m g m = g := Function.update_self m g c
  have ej : Function.update c m g j = c j := Function.update_of_ne (Ne.symm hmj) g c
  have ek : Function.update c m g k = c k := Function.update_of_ne (Ne.symm hmk) g c
  have h0 : ¬ ∀ i, threeT F (strongSnapshot c) (c i) = {c i} := fun h =>
    hm (by rw [h m]; exact Set.mem_singleton _)
  have goodOf : g ≠ c j → g ≠ c k → c j ≠ c k →
      ¬ (dist g (c j) = dist g (c k) ∧ dist g (c j) = dist (c j) (c k)) →
      GoodI F (Function.update c m g) := by
    intro h1 h2 h3 hne
    refine Or.inl ⟨inj3 _ hcov (by rw [em, ej]; exact h1) (by rw [em, ek]; exact h2)
      (by rw [ej, ek]; exact h3), fun hE => hne ?_⟩
    have e1 := hE m j hmj
    have e2 := hE m k hmk
    have e3 := hE j k hjk
    rw [em, ej] at e1
    rw [em, ek] at e2
    rw [ej, ek] at e3
    exact ⟨by rw [e1, e2], by rw [e1, e3]⟩
  rcases arrive F hF hnp hI hm' hg' with ⟨⟨a1, a2, a3⟩, hshape⟩ | ⟨hK, h1, h2E, hpq⟩ |
      ⟨hK, hKg, hgp, hgq, hpq, hne⟩
  · have hall : ∀ i, threeT F (strongSnapshot (Function.update c m g))
        (Function.update c m g i) = {Function.update c m g i} := by
      intro i
      rcases hcov i with h | h | h <;> rw [h]
      · rw [threeT_snapshot F _ m j k hmj hmk hjk, em, ej, ek]; exact a1
      · rw [threeT_snapshot F _ j m k (Ne.symm hmj) hjk hmk, em, ej, ek]; exact a2
      · rw [threeT_snapshot F _ k m j (Ne.symm hmk) (Ne.symm hjk) hmj, em, ej, ek]; exact a3
    have hlt : measI F (Function.update c m g) < measI F c := by
      have := meas_ge_one F c h0
      unfold measI at this ⊢
      rw [ite_eq_left hall]
      omega
    refine ⟨?_, hlt⟩
    rcases hshape with ⟨hgp, hgq, hpq, hne⟩ | ⟨ha, hpq, h | h⟩
    · exact goodOf hgp hgq hpq hne
    · exact Or.inr ⟨ha, m, j, k, hmj, hmk, hjk, by rw [em, ej]; exact h,
        by rw [em, ek, h]; exact hpq⟩
    · exact Or.inr ⟨ha, m, k, j, hmk, hmj, Ne.symm hjk, by rw [em, ek]; exact h,
        by rw [em, ej, h]; exact Ne.symm hpq⟩
  · have hgp : g ≠ c j := by
      intro h; have := h2E.2.1; rw [h, dist_self] at this; linarith [dist_nonneg (x := c j) (y := c k)]
    have hgq : g ≠ c k := by
      intro h; have := h2E.2.2.1; rw [h, dist_self] at this; linarith [dist_nonneg (x := c j) (y := c k)]
    refine ⟨goodOf hgp hgq hpq fun h => by linarith [h.2, h2E.2.1], ?_⟩
    have h3 : measI F c = 3 := meas_three F c h0
      (fun h => hK ((kshape_perm _ c hmj hmk hjk).mpr h)) ⟨m, j, k, hmj, hmk, hjk, h1⟩
    have h2 : measI F (Function.update c m g) ≤ 2 := by
      apply meas_le_two
      rintro ⟨i, i', i'', h01, h02, h12, hE⟩
      rcases perm_rel m j k i i' i'' hmj hmk hjk h01 h02 h12 with ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ <;>
        rw [em, ej, ek] at hE <;>
        first
        | linarith [hE.2.2.2, h2E.2.2.2, height_swap g (c j) (c k), dist_comm (c k) (c j)]
        | linarith [hE.2.1, h2E.2.1, h2E.2.2.1, dist_comm (c j) g, dist_comm (c k) g,
            dist_comm (c k) (c j)]
        | linarith [hE.2.2.1, h2E.2.1, h2E.2.2.1, dist_comm (c j) g, dist_comm (c k) g,
            dist_comm (c k) (c j)]
    omega
  · refine ⟨goodOf hgp hgq hpq hne, ?_⟩
    have h2 := meas_ge_two F c h0 (fun h => hK ((kshape_perm _ c hmj hmk hjk).mpr h))
    have h1 : measI F (Function.update c m g) ≤ 1 := by
      apply meas_le_one
      apply (kshape_perm _ _ hmj hmk hjk).mp
      rw [em, ej, ek]; exact hKg
    omega

/-- **Types I and IV**: patterns of three points with a strictly longest side (collinear ones
included) or with a double point.  The target sets are nonempty and have a certificate. -/
theorem certI (F : Multiset P) (hF : F.card = 3) (hnp : ¬ ∃ p : P, F = Multiset.replicate 3 p)
    (hI : ¬ IsTypeII F) :
    (∀ S x, (threeT F S x).Nonempty) ∧ Nonempty (ThreeCert F) := by
  refine ⟨fun S x => ?_, ⟨{
    Good := GoodI F
    measure := measI F
    start := fun c hc hL => Or.inl ⟨hc, fun hE => leader_not_equilateral c hc hL
      ⟨(hE 0 2 (by decide)).symm, (hE 1 2 (by decide)).symm⟩⟩
    stay := fun c _ i h => stayI F hF hI c i h
    final := fun c hG hs => finalI F hF hnp hI c hG hs
    single := fun c _ m hm j hj => singleI F hF hI c m hm j hj
    keep := fun c _ m hm g hg z hz h1 h2 => keepI F hF hnp hI c m hm g hg z hz h1 h2
    next := fun c _ m hm g hg => nextI F hF hnp hI c m hm g hg }⟩⟩
  by_cases h : ∃ p q : P, S = {x, p, q}
  · obtain ⟨p, q, hS⟩ := h
    obtain ⟨t, ht⟩ := rule_nonempty F hF hnp hI x p q
    exact ⟨t, Or.inl ⟨p, q, hS, ht⟩⟩
  · exact ⟨x, Or.inr ⟨h, rfl⟩⟩

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule.Three
