module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced

@[expose] public section

/-!
# Two hidden robots that hop at the same time: case H of the rule "centre first"

Hub task 7028; case H of `SteeringForced.lean` (task 7008).  Source of the survey row: [Pramanick2026Mutual],
publisher PDF, pp. 470-486; Theorem 1, p. 486; mobility faults at arbitrary times, pp. 472, 474.  **The
rule is our own, not the printed algorithm**, and nothing here speaks for or against Theorem 1.  No
survey row is booked.

**The question.**  In a level of the rule the stuck robot `c` is balanced.  A robot `z` that does not see
`c` hops perpendicular to its line to a block robot, its dominator, which may be the wrong one.  Can the
adversary stop two such robots at opposite points when they were not opposite before?

**Answer.**
* *The implication as it stands is false*: `LevelStep s s'` does not give `HiddenSafe s s'`
  (`not_hiddenSafe`, nine robots).  `HiddenHop` asks only that the chosen robot dominates the robot that
  hides `c`; so `z` may choose robot 5 while `w` chooses robot 2.  All length clauses hold in this example,
  so a length condition alone does not repair it.
* *The bounded rule is safe* (`hiddenSafe_of_bounded`), for every number of robots, any number of hidden
  robots that hop, nested block robots, old Looks and hops stopped anywhere.  `BoundedHops` adds to
  `LevelStep` what step 4 of the rule says in words: the dominator dominates **every seen block robot**
  (`DominatorHop.best`), seen robots have finished or have not moved (`HiddenRule.wait`, `.stay`), and the
  hop is short (`ShortHidden`).  Hence `noSteering_of_bounded`, without the hypothesis `HiddenSafe`.

## The conditions, and who can check them

`BoundedHops pos a t τ`: a level begins at time `a`, now it is time `t`, and robot `i` looked at time
`τ i`.  The clauses `wait`, `stay`, `best` and the lengths speak only of robots that `z` sees at its Look,
in the positions of that Look; a robot that `z` does not see may have moved or not.  That a colour tells
`z` which seen robots have finished, are hidden, or show `block` is part of the rule in words, not of this
file.  Two clauses are *not* visible to `z` and are taken over from `HiddenHop`, so from `LevelStep`:
the robot that hides `c` from `z` keeps its place, and it is the dominator or dominated by it
(`DominatorHop.near`).  If that robot is a block robot this follows from the other clauses.  If it is itself
hidden (nested robots) and hops, `LevelStep` fails: **that a program can guarantee this clause is part of
`RealisesStmt` and stays open.**

The lengths, with `h` the hop: `h ≤ min² / (128 max)` over the seen distances; `h ≤ 1/128` of every positive
altitude at `z`; `h ≤ min² / (128 max)` times the sine of every positive acute angle at `z` between a block
robot and a seen robot.

## The proof

Take `c` as origin; `z` and `w = σ z` are opposite at time `t`, with hops `u`, `v`, and `S = z + w ≠ 0` at time
`a`, so `u + v = -S`, and `S` lies on the line of the pair.  Let `b`, `d` be the dominators.
1. The order on a ray is the order on the opposite ray (`Sym.order`); so a robot that sees `c` was exactly
   opposite to its partner (`Sym.gap_seen`), and partners of block robots are block robots.
2. *`z` sees `-d` and `w` sees `-b`* (`Sym.both_seen`).  Then `|b + d| ≤ |S|`, and with `n` the vector to the robot
   that hides `c`: `|b - z|² ≤ 2 |v| |n_z|` and `|d - w|² ≤ 2 |u| |n_w|`.  The product contradicts
   `128 |u| |n_z| ≤ |b - z|²` and `128 |v| |n_w| ≤ |d - w|²`.
3. *`w` does not see `-b`* (`Sym.not_seen`).  A robot `e` stands between.  At the Look of `z` its partner is
   within some `η` of the segment from `-w` to `b`, so `z` sees a robot at an angle of order `|S| + η` to `b`, and
   the last length clause gives `|S| ≤ η/100` and `|u| ≤ η/100` (`Sym.thin_core`).
   If `e` sees `c`, it has finished on the line `w`, `-b`, by `NoNewBlock` along this line, and `η = 0`.  If `e` is
   hidden and its pair was exact, `η ≤ |S|/128` by the altitude clause at the earlier Look of the partner
   (`Sym.altitude_core`).  Both are impossible.  Otherwise the pair of `e` is displaced and has a longer hop.
4. So the displaced pair with the longest hop gives a contradiction (`Sym.gap_zero`).

## What was tested

`ownscratch/lane6/7028`; exact positions, limits in floating point; evidence only.  Random grid starts: 3,471
displaced pairs, none met, but the two dominators never differed.  Directed thin triples: 2,075 pairs, 1,834
with different dominators, 0 met; 1,834 met without the altitude and the angle clause, 0 with one of them.
When the partner of `e` hopped before the Look of `z` and is covered from `z`, 37 of 107 pairs met without the
altitude clause; with both clauses the search produced no admissible sample of this kind.

## Status

| source | Lean name | status |
|---|---|---|
| #7028, the implication as it stands | `not_hiddenSafe`, `levelStep_not_enough` | PROVED (refutation; 9 robots) |
| step 4 of the rule, own | `Block`, `ShortHidden`, `DominatorHop`, `HiddenRule`, `BoundedHops` | DEFINED |
| #7028, case H for bounded hops | `hiddenSafe_of_bounded` | PROVED (hypotheses: `LevelStep` at every time of the level up to `t`, `BoundedHops`) |
| own, a run is never steered | `noSteering_of_bounded` | PROVED (hypotheses: two robots, `Levels`, `BoundedLevels`; not `HiddenSafe`) |
| own, these hypotheses can hold while two hidden, not opposite robots hop | `witness_bounded` | PROVED (positions, not a run of a program) |
| own, a program gives `Levels` and `BoundedLevels` | none; compare `RealisesStmt` | NOT STATED here |
| own, final visibility, colours, epochs | none; compare `SpreadStmt` | NOT STATED here |
| p. 486 Theorem 1, the survey row | none | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenPair

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced

noncomputable section

variable {k : ℕ}

/-! ## Vectors -/

theorem inner_eq_dotc (u v : P) : inner ℝ u v = dotc u v := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, dotc]; ring

theorem dotc_self (u : P) : dotc u u = ‖u‖ ^ 2 := by rw [norm_sq_coord]; simp only [dotc]; ring

/-- The hop `u` against the displacement `κ • n` of a pair, when the other robot hops perpendicular to
its dominator (`m` is the vector to it, `n` the vector to the robot that hides the centre). -/
theorem hop_lower {u v S n m : P} {κ : ℝ} (hS : S = κ • n) (huv : u + v = -S) (hv : dotc v m = 0)
    (hd : ‖m‖ ^ 2 ≤ dotc n m) (hm : 0 < ‖m‖) : ‖S‖ * ‖m‖ ≤ ‖u‖ * ‖n‖ := by
  have h1 : dotc u m = -(κ * dotc n m) := by
    have : u = -S - v := by rw [← huv]; abel
    rw [this, hS]
    have : dotc (-(κ • n) - v) m = -(κ * dotc n m) - dotc v m := by simp [dotc]; ring
    rw [this, hv, sub_zero]
  have h2 : |κ| * ‖m‖ ^ 2 ≤ ‖u‖ * ‖m‖ := by
    refine le_trans ?_ (abs_dotc_le u m)
    rw [h1, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (hd.trans (le_abs_self _)) (abs_nonneg _)
  have h3 : |κ| * ‖m‖ ≤ ‖u‖ := le_of_mul_le_mul_right (by nlinarith) hm
  rw [hS, norm_smul, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg n)]

/-- The same hop from the other side: if the partner `m'` of the other dominator is within `‖S‖` of the
own dominator `m`, then the *other* hop `v` is long. -/
theorem hop_lower' {u v S n m m' : P} {κ : ℝ} (hS : S = κ • n) (hS0 : 0 < ‖S‖) (huv : u + v = -S)
    (hu : dotc u m = 0) (hv : dotc v (m' + S) = 0) (hd : ‖m‖ ^ 2 ≤ dotc n m)
    (hmm : ‖m - m'‖ ≤ ‖S‖) : ‖m‖ ^ 2 ≤ 2 * (‖v‖ * ‖n‖) := by
  have e1 : dotc v m = -(κ * dotc n m) := by
    have : v = -S - u := by rw [← huv]; abel
    rw [this, hS]
    have : dotc (-(κ • n) - u) m = -(κ * dotc n m) - dotc u m := by simp [dotc]; ring
    rw [this, hu, sub_zero]
  have e2 : dotc v m = dotc v (m - m') - dotc v S := by
    have : dotc v m = dotc v (m - m') - dotc v S + dotc v (m' + S) := by simp [dotc]; ring
    rw [this, hv, add_zero]
  have h1 : |κ| * ‖m‖ ^ 2 ≤ 2 * (‖v‖ * ‖S‖) := by
    calc |κ| * ‖m‖ ^ 2 ≤ |κ| * |dotc n m| :=
          mul_le_mul_of_nonneg_left (hd.trans (le_abs_self _)) (abs_nonneg _)
      _ = |dotc v m| := by rw [e1, abs_neg, abs_mul]
      _ ≤ |dotc v (m - m')| + |dotc v S| := by rw [e2]; exact abs_sub _ _
      _ ≤ ‖v‖ * ‖S‖ + ‖v‖ * ‖S‖ := add_le_add ((abs_dotc_le _ _).trans
          (mul_le_mul_of_nonneg_left hmm (norm_nonneg _))) (abs_dotc_le _ _)
      _ = _ := by ring
  have hκ : 0 < |κ| := by
    rw [hS, norm_smul, Real.norm_eq_abs] at hS0
    exact pos_of_mul_pos_left hS0 (norm_nonneg _)
  rw [hS, norm_smul, Real.norm_eq_abs] at h1
  exact le_of_mul_le_mul_left (by linarith) hκ

/-- Two dominators that would contradict each other are close. -/
theorem dominators_close {m m' S : P} (h1 : m' = m ∨ 0 < dotc (m' - m) m)
    (h2 : m' = m ∨ 0 < dotc (m - m') (m' + S)) : ‖m - m'‖ ≤ ‖S‖ := by
  by_cases h : m' = m
  · rw [h, sub_self, norm_zero]; exact norm_nonneg _
  have h1 := h1.resolve_left h
  have h2 := h2.resolve_left h
  have e : dotc (m' - m) m + dotc (m - m') (m' + S) = -dotc (m - m') (m - m') + dotc (m - m') S := by
    simp [dotc]; ring
  rw [dotc_self] at e
  have h3 := (abs_le.1 (abs_dotc_le (m - m') S)).2
  have h4 : 0 < ‖m - m'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h))
  exact le_of_mul_le_mul_left (by nlinarith) h4

/-- `m = b - z`, `S = z - y`, and `f = F - z` with `F` within `η` of the point `y + r (b - y)`. -/
theorem thin_err {m S f : P} {r η : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (hF : ‖f + S - r • (m + S)‖ ≤ η) : ‖f - r • m‖ ≤ ‖S‖ + η ∧ ‖f - r • m‖ ≤ (1 - r) * ‖S‖ + η := by
  have e : f - r • m = (f + S - r • (m + S)) - (1 - r) • S := by module
  have h : ‖f - r • m‖ ≤ (1 - r) * ‖S‖ + η := by
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 r1)]; linarith
  exact ⟨h.trans (by nlinarith [norm_nonneg S]), h⟩

theorem thin_wedge {m f : P} {r E : ℝ} (h : ‖f - r • m‖ ≤ E) : |wedge m f| ≤ ‖m‖ * E := by
  have : wedge m f = wedge m (f - r • m) := by simp [wedge]; ring
  rw [this]
  exact (abs_wedge_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem thin_dot {m f : P} {r E : ℝ} (hm : 0 < ‖m‖) (hf : 0 < ‖f‖) (r0 : 0 ≤ r)
    (h : ‖f - r • m‖ ≤ E) (hE : 4 * E ≤ ‖f‖) : 0 < dotc m f := by
  have e : dotc m f = r * ‖m‖ ^ 2 + dotc m (f - r • m) := by rw [← dotc_self]; simp [dotc]; ring
  have h1 := (abs_le.1 ((abs_dotc_le m (f - r • m)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)))).1
  have h2 : ‖f‖ ≤ E + r * ‖m‖ := by
    have : f = (f - r • m) + r • m := by abel
    calc ‖f‖ = ‖(f - r • m) + r • m‖ := by rw [← this]
      _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg r0]; linarith)
  have h3 : 0 < r * ‖m‖ - E := by linarith
  rw [e]
  nlinarith [mul_pos hm h3]

theorem thin_ne {m S f : P} {r η ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1) (r1 : r ≤ 1)
    (h : ‖f - r • m‖ ≤ (1 - r) * ‖S‖ + η) (hS : 50 * ‖S‖ ≤ ‖m‖) (hη : 4 * η ≤ ‖f - m‖)
    (h0 : 0 < ‖f - m‖) : m ≠ ρ • f := by
  intro e
  have e1 : f = (1 / ρ) • m := by rw [e, smul_smul, one_div_mul_cancel hρ0.ne', one_smul]
  have hμ : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hρ0]; linarith
  set μ := 1 / ρ
  have a1 : f - r • m = (μ - r) • m := by rw [e1]; module
  have a2 : f - m = (μ - 1) • m := by rw [e1]; module
  rw [a1, norm_smul, Real.norm_of_nonneg (by linarith)] at h
  rw [a2, norm_smul, Real.norm_of_nonneg (by linarith)] at hη h0
  have := mul_le_mul_of_nonneg_left hS (sub_nonneg.2 r1)
  have := mul_nonneg (sub_nonneg.2 r1) (norm_nonneg S)
  nlinarith

/-! ## Rays -/

theorem sbtw_ray {o a b c Z : P} {α β γ : ℝ} (hZ : Z ≠ 0) (ha : a - o = α • Z) (hb : b - o = β • Z)
    (hc : c - o = γ • Z) (h1 : α < β) (h2 : β < γ) : Sbtw ℝ a b c := by
  refine sbtw_iff_opp.2 ⟨fun e => ?_, (γ - β) / (β - α), div_pos (by linarith) (by linarith), ?_⟩
  · have : (β - α) • Z = 0 := by rw [sub_smul, ← ha, ← hb, e, sub_self]
    exact (smul_ne_zero (by linarith) hZ) this
  · have e1 : c - b = (γ - β) • Z := by rw [sub_smul, ← hb, ← hc]; abel
    have e2 : a - b = -((β - α) • Z) := by rw [sub_smul, ← hb, ← ha]; abel
    rw [e1, e2, smul_neg, neg_neg, smul_smul, div_mul_cancel₀ _ (by linarith)]

/-- A point strictly between `c` and `a` in vectors from `c`. -/
theorem ray_of_sbtw {c b a : P} (h : Sbtw ℝ c b a) :
    a - c ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ b - c = r • (a - c) := by
  obtain ⟨h0, t, ht, e⟩ := sbtw_iff_opp.1 h
  refine ⟨sub_ne_zero.2 h.left_ne_right.symm, 1 / (1 + t), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · have : a - c = (1 + t) • (b - c) := by
      have : a - c = (a - b) + (b - c) := by abel
      rw [this, e]; module
    rw [this, smul_smul, one_div_mul_cancel (by positivity), one_smul]

theorem sees_of_no_sbtw {q : Config k} (hq : Function.Injective q) {i j : Fin k}
    (h : ∀ l, ¬ Sbtw ℝ (q i) (q l) (q j)) : SeesOpaque q i j := by
  intro l h1 h2 hm
  exact h l ⟨mem_segment_iff_wbtw.1 (openSegment_subset_segment _ _ _ hm), hq.ne h1, hq.ne h2⟩

/-- Two seen robots in the same direction are the same. -/
theorem seen_dir {q : Config k} (hq : Function.Injective q) {z b f : Fin k} (hb : SeesOpaque q z b)
    (hf : SeesOpaque q z f) (hbz : b ≠ z) (h0 : wedge (q b - q z) (q f - q z) = 0)
    (h1 : 0 < dotc (q b - q z) (q f - q z)) : b = f := by
  by_contra hne
  set m := q b - q z with hm
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 (sub_ne_zero.2 (hq.ne hbz))
  have hmm : 0 < dotc m m := by rw [dotc_self]; positivity
  have e : q f - q z = (dotc m (q f - q z) / dotc m m) • m := by
    have h0' := h0
    simp only [wedge, dotc] at h0' hmm ⊢
    ext i
    fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
      rw [div_mul_eq_mul_div, eq_div_iff hmm.ne']; linear_combination (-(m 1)) * h0'
    · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
      rw [div_mul_eq_mul_div, eq_div_iff hmm.ne']; linear_combination (m 0) * h0'
  have hr : 0 < dotc m (q f - q z) / dotc m m := div_pos h1 hmm
  set r := dotc m (q f - q z) / dotc m m
  have hm1 : m ≠ 0 := norm_pos_iff.1 hm0
  rcases lt_trichotomy r 1 with h | h | h
  · exact not_sees_of_sbtw (sbtw_ray (o := q z) (a := q z) hm1 (by simp : _ = (0 : ℝ) • m) e
      (by rw [one_smul]) hr h) hb
  · rw [h, one_smul] at e
    exact hne (hq (sub_left_injective e).symm)
  · exact not_sees_of_sbtw (sbtw_ray (o := q z) (a := q z) hm1 (by simp : _ = (0 : ℝ) • m)
      (by rw [one_smul]) e one_pos h) hf

theorem sbtw_chain {c p l w : P} (h : Sbtw ℝ c p w) (h' : Sbtw ℝ p l w) :
    Sbtw ℝ c l w ∧ Sbtw ℝ c p l := by
  obtain ⟨hw, r, r0, r1, e⟩ := ray_of_sbtw h
  obtain ⟨-, r', r0', r1', e'⟩ := ray_of_sbtw h'
  have e2 : l - c = (r + r' * (1 - r)) • (w - c) := by
    have h1 : l - c = (l - p) + (p - c) := by abel
    have h2 : w - p = (w - c) - (p - c) := by abel
    rw [h1, e', h2, e]; module
  have hc : c - c = (0 : ℝ) • (w - c) := by simp
  have hw' : w - c = (1 : ℝ) • (w - c) := by simp
  have h3 : 0 < r' * (1 - r) := mul_pos r0' (by linarith)
  have h4 : r' * (1 - r) < 1 - r := by nlinarith
  exact ⟨sbtw_ray hw hc e2 hw' (by linarith) (by linarith),
    sbtw_ray hw hc e e2 r0 (by linarith)⟩

theorem sbtw_chain' {c p l w : P} (h : Sbtw ℝ c p l) (h' : Sbtw ℝ c l w) : Sbtw ℝ p l w := by
  obtain ⟨-, r, r0, r1, e⟩ := ray_of_sbtw h
  obtain ⟨hw, r', r0', r1', e'⟩ := ray_of_sbtw h'
  refine sbtw_ray hw (by rw [e, e', smul_smul]) e' (by simp : _ = (1 : ℝ) • (w - c)) ?_ r1'
  nlinarith

/-! ## The bounded rule -/

/-- In the configuration `q`, robot `i` sees robot `j` (another robot, at another point). -/
def Seen (q : Config k) (i j : Fin k) : Prop := q j ≠ q i ∧ SeesOpaque q i j

/-- A **block robot** (step 4 of the rule): `b` sees the stuck centre `c`, has not moved in this level,
and is strictly between `c` and another robot. -/
def Block (s s' : Config k) (c b : Fin k) : Prop :=
  SeesOpaque s b c ∧ s' b = s b ∧ ∃ x, Sbtw ℝ (s x) (s b) (s c)

/-- **The length condition for a hidden robot**, a condition on its own view `q` at its Look (all robots
named are seen by `z`; `blk` says which robots show `block`; every line is homogeneous, so the unit of
the view does not matter).  The hop `h` is at most `1/128` of
* the least distance times the quotient of the least and the greatest distance,
* every positive altitude of a triangle with corner `z`, from a seen robot `f` to the line `z g`,
* the first bound times the sine of every positive acute angle at `z` between a block robot and a seen
  robot. -/
structure ShortHidden (q : Config k) (blk : Fin k → Prop) (z : Fin k) (h : ℝ) : Prop where
  ratio : ∀ e e' g, Seen q z e → Seen q z e' → Seen q z g →
    128 * (h * dist (q z) (q g)) ≤ dist (q z) (q e) * dist (q z) (q e')
  altitude : ∀ f g, Seen q z f → Seen q z g → cr (q z) (q f) (q g) ≠ 0 →
    128 * (h * dist (q z) (q g)) ≤ |cr (q z) (q f) (q g)|
  angle : ∀ b f e e' g, blk b → Seen q z b → Seen q z f → Seen q z e → Seen q z e' → Seen q z g →
    cr (q z) (q b) (q f) ≠ 0 → 0 < dotc (q b - q z) (q f - q z) →
    128 * (h * dist (q z) (q g) * (dist (q z) (q b) * dist (q z) (q f))) ≤
      dist (q z) (q e) * dist (q z) (q e') * |cr (q z) (q b) (q f)|

/-- **The direction of a hidden hop**: perpendicular to the seen block robot `b`, which dominates every
other *seen block robot* (this clause of step 4 is not in `HiddenHop`), and which is or dominates the
unmoved robot that hides `c` from `z` (this one is). -/
structure DominatorHop (s s' q : Config k) (c z b : Fin k) : Prop where
  seen : Seen q z b
  block : Block s s' c b
  perp : inner ℝ (s' z - s z) (s b - s z) = 0
  best : ∀ b₁, Seen q z b₁ → Block s s' c b₁ → b₁ = b ∨ Dominates s z b b₁
  near : ∀ b₁, SeesOpaque s z b₁ → Sbtw ℝ (s z) (s b₁) (s c) →
    s' b₁ = s b₁ ∧ (b₁ = b ∨ Dominates s z b b₁)

/-- **Step 4 for a robot `z` hidden from the stuck centre `c`**, with `q` the positions at its Look, `s`
those at the beginning of the level and `s'` those now: every robot it sees that sees `c` has finished
its step, no hidden robot it sees has moved, it hops as in `DominatorHop`, and the hop is short.  About
robots that `z` does *not* see at its Look nothing is asked. -/
structure HiddenRule (s s' q : Config k) (c z : Fin k) : Prop where
  wait : ∀ e, Seen q z e → SeesOpaque s e c → q e = s' e
  stay : ∀ e, Seen q z e → ¬ SeesOpaque s e c → q e = s e
  hop : ∃ b, DominatorHop s s' q c z b
  short : ShortHidden q (Block s s' c) z ‖s' z - s z‖

/-- **Bounded hops** from time `a`, the beginning of a level, to time `t`; `τ i` is the time of the Look
of robot `i` that led to its hop.  A robot stands still until this Look and then moves on a segment
(where it is at time `t`, the adversary decides); its hop is at most `1/128` of its distance to every
robot it sees at the Look; and a robot hidden from a balanced, stuck robot obeys `HiddenRule`. -/
structure BoundedHops (pos : ℕ → Config k) (a t : ℕ) (τ : Fin k → ℕ) : Prop where
  path : ∀ i u, a ≤ u → u ≤ t → pos u i ∈ segment ℝ (pos a i) (pos t i)
  time : ∀ i, pos t i ≠ pos a i → a ≤ τ i ∧ τ i ≤ t
  still : ∀ i u, pos t i ≠ pos a i → a ≤ u → u ≤ τ i → pos u i = pos a i
  short : ∀ i, pos t i ≠ pos a i → ∀ j, Seen (pos (τ i)) i j →
    128 * ‖pos t i - pos a i‖ ≤ dist (pos (τ i) i) (pos (τ i) j)
  hidden : ∀ c z, Balanced (pos a) c → pos t c = pos a c → ¬ SeesOpaque (pos a) z c →
    pos t z ≠ pos a z → HiddenRule (pos a) (pos t) (pos (τ z)) c z

/-- A hop of the bounded rule is a `HiddenHop`. -/
theorem HiddenRule.hiddenHop {s s' q : Config k} {c z : Fin k} (h : HiddenRule s s' q c z)
    (hz : ¬ SeesOpaque s z c) (hm : s' z ≠ s z) : HiddenHop s s' c z := by
  obtain ⟨b, hb⟩ := h.hop
  exact ⟨hz, hm, b, fun e => hb.seen.1 (by rw [e]), hb.block.2.1, hb.block.2.2, hb.perp, hb.near⟩

/-! ## A level that ends symmetric -/

/-- A level from `a` to `t` with bounded hops, at the end of which the team is symmetric about the
stuck robot `c`; `σ` gives the opposite robot. -/
structure Sym (pos : ℕ → Config k) (a t : ℕ) (τ : Fin k → ℕ) (c : Fin k)
    (σ : Equiv.Perm (Fin k)) : Prop where
  le : a ≤ t
  level : ∀ u, a ≤ u → u ≤ t → LevelStep (pos a) (pos u)
  hops : BoundedHops pos a t τ
  stuck : pos t c = pos a c
  opp : ∀ i, pos t (σ i) = Equiv.pointReflection (pos t c) (pos t i)
  btw : ∀ i, i ≠ c → Sbtw ℝ (pos a i) (pos a c) (pos a (σ i))

/-- How far the pair of `i` was from being opposite at the beginning of the level. -/
def gap (s : Config k) (c : Fin k) (σ : Equiv.Perm (Fin k)) (i : Fin k) : P :=
  (s (σ i) - s c) + (s i - s c)

namespace Sym

variable {pos : ℕ → Config k} {a t : ℕ} {τ : Fin k → ℕ} {c : Fin k} {σ : Equiv.Perm (Fin k)}

theorem inj (H : Sym pos a t τ c σ) : Function.Injective (pos a) := (H.level a le_rfl H.le).inj

theorem path_le (H : Sym pos a t τ c σ) {u : ℕ} (h1 : a ≤ u) (h2 : u ≤ t) (i : Fin k) :
    ‖pos u i - pos a i‖ ≤ ‖pos t i - pos a i‖ :=
  norm_sub_le_of_mem_segment (H.hops.path i u h1 h2)

theorem fix (H : Sym pos a t τ c σ) {u : ℕ} (h1 : a ≤ u) (h2 : u ≤ t) {i : Fin k}
    (h : pos t i = pos a i) : pos u i = pos a i := by
  have := H.path_le h1 h2 i
  rw [h, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem hop_aux (H : Sym pos a t τ c σ) {i j : Fin k} (hij : i ≠ j) :
    128 * ‖pos t i - pos a i‖ ≤ ‖pos a j - pos a i‖ + ‖pos t j - pos a j‖ := by
  by_cases hm : pos t i = pos a i
  · rw [hm, sub_self, norm_zero, mul_zero]; positivity
  obtain ⟨h1, h2⟩ := H.hops.time i hm
  have hi := H.hops.still i _ hm h1 le_rfl
  obtain ⟨l, hl, sl, r, r0, r1, e⟩ := exists_seen (pos (τ i)) ((H.level _ h1 h2).inj.ne hij)
  have := H.hops.short i hm l ⟨hl, sl⟩
  rw [dist_comm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg r0.le, hi] at this
  have h3 : ‖pos (τ i) j - pos a i‖ ≤ ‖pos a j - pos a i‖ + ‖pos (τ i) j - pos a j‖ := by
    have : pos (τ i) j - pos a i = (pos a j - pos a i) + (pos (τ i) j - pos a j) := by abel
    rw [this]; exact norm_add_le _ _
  have h4 := H.path_le h1 h2 j
  nlinarith [norm_nonneg (pos (τ i) j - pos a i)]

/-- A hop is at most `1/127` of the distance to every robot, seen or not, at the beginning. -/
theorem hop_le (H : Sym pos a t τ c σ) {i j : Fin k} (hij : i ≠ j) :
    127 * ‖pos t i - pos a i‖ ≤ ‖pos a j - pos a i‖ := by
  have h1 := H.hop_aux hij
  have h2 := H.hop_aux hij.symm
  rw [norm_sub_rev (pos a i)] at h2
  linarith

theorem opp_opp (H : Sym pos a t τ c σ) (i : Fin k) : σ (σ i) = i :=
  (H.level t H.le le_rfl).inj (by
    rw [H.opp, H.opp, pointReflection_eq, pointReflection_eq]; abel)

theorem opp_centre (H : Sym pos a t τ c σ) : σ c = c :=
  (H.level t H.le le_rfl).inj (by rw [H.opp]; simp)

theorem opp_ne (H : Sym pos a t τ c σ) {i j : Fin k} (h : i ≠ σ j) : σ i ≠ j := fun e =>
  h (by rw [← e, H.opp_opp])

theorem gap_opp (H : Sym pos a t τ c σ) (i : Fin k) : gap (pos a) c σ (σ i) = gap (pos a) c σ i := by
  rw [gap, gap, H.opp_opp, add_comm]

theorem gap_eq (H : Sym pos a t τ c σ) (i : Fin k) :
    (pos t i - pos a i) + (pos t (σ i) - pos a (σ i)) = -gap (pos a) c σ i := by
  rw [gap, H.opp, pointReflection_eq, H.stuck]; abel

theorem gap_le (H : Sym pos a t τ c σ) (i : Fin k) :
    ‖gap (pos a) c σ i‖ ≤ ‖pos t i - pos a i‖ + ‖pos t (σ i) - pos a (σ i)‖ := by
  rw [← norm_neg, ← H.gap_eq]; exact norm_add_le _ _

/-- **The order on a ray is the order on the opposite ray.** -/
theorem order (H : Sym pos a t τ c σ) {i j : Fin k} (h : Sbtw ℝ (pos a c) (pos a j) (pos a i)) :
    Sbtw ℝ (pos a c) (pos a (σ j)) (pos a (σ i)) := by
  have hic : i ≠ c := fun e => h.left_ne_right (by rw [e])
  have hjc : j ≠ c := fun e => h.2.1 (by rw [e])
  have hij : i ≠ j := fun e => h.2.2 (by rw [e])
  obtain ⟨hZ, r, r0, r1, er⟩ := ray_of_sbtw h
  obtain ⟨-, T, hT, eT⟩ := sbtw_iff_opp.1 (H.btw i hic)
  obtain ⟨-, T', hT', eT'⟩ := sbtw_iff_opp.1 (H.btw j hjc)
  set Z := pos a i - pos a c with hZd
  have hN : 0 < ‖Z‖ := norm_pos_iff.2 hZ
  have e1 : pos a (σ i) - pos a c = (-T) • Z := by rw [eT, neg_smul]
  have e2 : pos a (σ j) - pos a c = (-(T' * r)) • Z := by rw [eT', er, smul_smul, neg_smul]
  refine (sbtw_ray (o := pos a c) hZ e1 e2 (by simp : _ = (0 : ℝ) • Z) (neg_lt_neg ?_)
    (neg_neg_of_pos (mul_pos hT' r0))).symm
  by_contra hcon
  rw [not_lt] at hcon
  have d1 : ‖pos a j - pos a i‖ = (1 - r) * ‖Z‖ := by
    have : pos a j - pos a i = -((1 - r) • Z) := by
      have : pos a j - pos a i = (pos a j - pos a c) - Z := by rw [hZd]; abel
      rw [this, er]; module
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
  have d2 : ‖pos a (σ j) - pos a (σ i)‖ = (T' * r - T) * ‖Z‖ := by
    have : pos a (σ j) - pos a (σ i) = -((T' * r - T) • Z) := by
      have : pos a (σ j) - pos a (σ i) = (pos a (σ j) - pos a c) - (pos a (σ i) - pos a c) := by abel
      rw [this, e1, e2]; module
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
  have g1 : ‖gap (pos a) c σ i‖ = |1 - T| * ‖Z‖ := by
    rw [gap, e1, ← hZd, ← Real.norm_eq_abs, ← norm_smul]; congr 1; module
  have g2 : ‖gap (pos a) c σ j‖ = |r * (1 - T')| * ‖Z‖ := by
    rw [gap, e2, er, ← Real.norm_eq_abs, ← norm_smul]; congr 1; module
  have l1 := H.gap_le i
  have l2 := H.gap_le j
  have m1 := H.hop_le hij
  have m2 := H.hop_le hij.symm
  have m3 := H.hop_le (σ.injective.ne hij)
  have m4 := H.hop_le (σ.injective.ne hij.symm)
  rw [norm_sub_rev (pos a i)] at m2
  rw [norm_sub_rev (pos a (σ i))] at m4
  rw [g1] at l1; rw [g2] at l2; rw [d1] at m1 m2; rw [d2] at m3 m4
  have k1 := mul_le_mul_of_nonneg_right (le_abs_self (1 - T)) hN.le
  have k2 := mul_le_mul_of_nonneg_right (neg_abs_le (r * (1 - T'))) hN.le
  have k3 : 0 < (1 - r) * ‖Z‖ := mul_pos (by linarith) hN
  have k4 : 0 ≤ (T' * r - T) * ‖Z‖ := mul_nonneg (by linarith) hN.le
  have k5 : (1 - r) * ‖Z‖ + (T' * r - T) * ‖Z‖ = (1 - T) * ‖Z‖ - r * (1 - T') * ‖Z‖ := by ring
  linarith

theorem sees_opp (H : Sym pos a t τ c σ) {i : Fin k} (h : SeesOpaque (pos a) i c) :
    SeesOpaque (pos a) (σ i) c := by
  refine sees_of_no_sbtw H.inj fun l hl => ?_
  have := H.order hl.symm
  rw [H.opp_opp] at this
  exact not_sees_of_sbtw this.symm h

theorem perp (H : Sym pos a t τ c σ) {i : Fin k} (hic : i ≠ c) (h : SeesOpaque (pos a) i c) :
    PerpHop (pos a) (pos t) c i := by
  have L := H.level t H.le le_rfl
  rcases L.centre c ⟨σ, H.btw⟩ with h1 | ⟨-, h1⟩
  · refine absurd (sbtw_iff_opp.2 ⟨L.inj.ne hic, 1, one_pos, ?_⟩) (h1 i (σ i))
    rw [H.opp, pointReflection_eq]; module
  · exact (h1 i).resolve_right fun h' => h'.1 h

theorem gap_of_eq {s : Config k} {i : Fin k}
    (h : s (σ i) = Equiv.pointReflection (s c) (s i)) : gap s c σ i = 0 := by
  rw [gap, h, pointReflection_eq]; abel

/-- A robot that sees the centre was opposite to its partner. -/
theorem gap_seen (H : Sym pos a t τ c σ) {i : Fin k} (h : SeesOpaque (pos a) i c) :
    gap (pos a) c σ i = 0 := by
  by_cases hic : i = c
  · subst hic; simp [gap, H.opp_centre]
  have h' : σ i ≠ c := fun e => hic (by rw [← H.opp_opp i, e, H.opp_centre])
  exact gap_of_eq (perp_pair H.stuck (H.btw i hic) (H.perp hic h) (H.perp h' (H.sees_opp h)) (H.opp i))

theorem rule (H : Sym pos a t τ c σ) {z : Fin k} (h : ¬ SeesOpaque (pos a) z c)
    (hm : pos t z ≠ pos a z) : HiddenRule (pos a) (pos t) (pos (τ z)) c z :=
  H.hops.hidden c z ⟨σ, H.btw⟩ H.stuck h hm

/-- A robot of a displaced pair is hidden from the centre and really moved. -/
theorem displaced (H : Sym pos a t τ c σ) {z : Fin k} (h : gap (pos a) c σ z ≠ 0) :
    z ≠ c ∧ ¬ SeesOpaque (pos a) z c ∧ pos t z ≠ pos a z := by
  have hs : ∀ {i}, gap (pos a) c σ i ≠ 0 → ¬ SeesOpaque (pos a) i c := fun h h' => h (H.gap_seen h')
  have hc : ∀ {i}, gap (pos a) c σ i ≠ 0 → i ≠ c := by
    rintro i h rfl; exact h (by simp [gap, H.opp_centre])
  refine ⟨hc h, hs h, fun hm => ?_⟩
  have h' : gap (pos a) c σ (σ z) ≠ 0 := by rwa [H.gap_opp]
  by_cases hm' : pos t (σ z) = pos a (σ z)
  · have := H.gap_eq z
    rw [hm, hm', sub_self, sub_self, add_zero] at this
    exact h (neg_eq_zero.1 this.symm)
  · have hb := H.btw (σ z) (hc h')
    rw [H.opp_opp] at hb
    refine hidden_single H.inj H.stuck hb ((H.rule (hs h') hm').hiddenHop (hs h') hm') hm ?_
    have := H.opp (σ z)
    rwa [H.opp_opp] at this

/-- The partner of a block robot is a block robot, exactly opposite. -/
theorem block_opp (H : Sym pos a t τ c σ) {b : Fin k} (h : Block (pos a) (pos t) c b) :
    Block (pos a) (pos t) c (σ b) := by
  obtain ⟨h1, h2, x, h3⟩ := h
  refine ⟨H.sees_opp h1, ?_, σ x, (H.order h3.symm).symm⟩
  have h4 := H.gap_eq b
  rw [H.gap_seen h1, h2, sub_self, zero_add, neg_zero] at h4
  exact sub_eq_zero.1 h4

/-- The robot that hides the centre from `z`. -/
theorem exists_near (H : Sym pos a t τ c σ) {z : Fin k} (hz : z ≠ c)
    (h : ¬ SeesOpaque (pos a) z c) :
    ∃ b₁, SeesOpaque (pos a) z b₁ ∧ Sbtw ℝ (pos a z) (pos a b₁) (pos a c) := by
  obtain ⟨b₁, h1, sb, r, r0, r1, e⟩ := exists_seen (pos a) (H.inj.ne hz)
  have hbc : b₁ ≠ c := by rintro rfl; exact h sb
  refine ⟨b₁, sb, ⟨r, ⟨r0.le, r1⟩, ?_⟩, h1, H.inj.ne hbc⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, ← e]; simp

theorem near_opp (H : Sym pos a t τ c σ) {z b₁ : Fin k} (h1 : SeesOpaque (pos a) z b₁)
    (h2 : Sbtw ℝ (pos a z) (pos a b₁) (pos a c)) :
    SeesOpaque (pos a) (σ z) (σ b₁) ∧ Sbtw ℝ (pos a (σ z)) (pos a (σ b₁)) (pos a c) := by
  have h3 := H.order h2.symm
  refine ⟨sees_of_no_sbtw H.inj fun l hl => ?_, h3.symm⟩
  obtain ⟨h4, h5⟩ := sbtw_chain h3 hl.symm
  have h6 := H.order h4
  have h7 := H.order h5
  rw [H.opp_opp] at h6 h7
  exact not_sees_of_sbtw (sbtw_chain' h7 h6).symm h1

/-- The displacement of a pair is along its line to the centre. -/
theorem gap_along (H : Sym pos a t τ c σ) {z b₁ : Fin k} (hz : z ≠ c)
    (h2 : Sbtw ℝ (pos a z) (pos a b₁) (pos a c)) :
    ∃ κ : ℝ, gap (pos a) c σ z = κ • (pos a b₁ - pos a z) := by
  obtain ⟨-, T, -, e⟩ := sbtw_iff_opp.1 (H.btw z hz)
  obtain ⟨-, r, r0, -, e'⟩ := ray_of_sbtw h2
  refine ⟨(T - 1) / r, ?_⟩
  rw [e', smul_smul, div_mul_cancel₀ _ r0.ne', gap, e]; module

theorem near_ge {s : Config k} {z b b₁ : Fin k} (h : b₁ = b ∨ Dominates s z b b₁) :
    ‖s b - s z‖ ^ 2 ≤ dotc (s b₁ - s z) (s b - s z) := by
  rcases h with rfl | h
  · rw [dotc_self]
  · rw [Dominates, inner_eq_dotc] at h
    have : dotc (s b₁ - s z) (s b - s z) =
        dotc (s b₁ - s b) (s b - s z) + dotc (s b - s z) (s b - s z) := by simp [dotc]; ring
    rw [this, dotc_self]; linarith

/-- A robot seen at the beginning of the level and unmoved is still seen at a Look in the level. -/
theorem seen_keep (H : Sym pos a t τ c σ) {u : ℕ} (h1 : a ≤ u) (h2 : u ≤ t) {z b₁ : Fin k}
    (hz : z ≠ b₁) (h : SeesOpaque (pos a) z b₁) : Seen (pos u) z b₁ :=
  have L := H.level u h1 h2
  ⟨L.inj.ne hz.symm, sees_of_no_sbtw L.inj fun _ hl => not_sees_of_sbtw (L.block _ _ _ hl) h⟩

/-! ## First case: each sees the partner of the other's dominator -/

theorem both_seen (H : Sym pos a t τ c σ) {z b d : Fin k} (hz : gap (pos a) c σ z ≠ 0)
    (hb : DominatorHop (pos a) (pos t) (pos (τ z)) c z b)
    (hd : DominatorHop (pos a) (pos t) (pos (τ (σ z))) c (σ z) d)
    (h1 : Seen (pos (τ z)) z (σ d)) (h2 : Seen (pos (τ (σ z))) (σ z) (σ b)) : False := by
  have hw : gap (pos a) c σ (σ z) ≠ 0 := by rwa [H.gap_opp]
  obtain ⟨zc, zh, zm⟩ := H.displaced hz
  obtain ⟨wc, wh, wm⟩ := H.displaced hw
  obtain ⟨b₁, n1, n2⟩ := H.exists_near zc zh
  obtain ⟨n3, n4⟩ := H.near_opp n1 n2
  obtain ⟨κ, hκ⟩ := H.gap_along zc n2
  obtain ⟨κ', hκ'⟩ := H.gap_along wc n4
  rw [H.gap_opp] at hκ'
  obtain ⟨z1, z2⟩ := H.hops.time z zm
  obtain ⟨w1, w2⟩ := H.hops.time _ wm
  have zq := H.hops.still z _ zm z1 le_rfl
  have wq := H.hops.still _ _ wm w1 le_rfl
  have hzb : z ≠ b := fun e => zh (e ▸ hb.block.1)
  have hwd : σ z ≠ d := fun e => wh (e ▸ hd.block.1)
  have hzb₁ : z ≠ b₁ := fun e => n2.2.1 (by rw [e])
  have rz := (H.rule zh zm).short.ratio b b b₁ hb.seen hb.seen (H.seen_keep z1 z2 hzb₁ n1)
  have rw' := (H.rule wh wm).short.ratio d d (σ b₁) hd.seen hd.seen
    (H.seen_keep w1 w2 (σ.injective.ne hzb₁) n3)
  rw [zq, H.fix z1 z2 hb.block.2.1, H.fix z1 z2 (hb.near b₁ n1 n2).1, dist_comm, dist_eq_norm,
    dist_comm, dist_eq_norm] at rz
  rw [wq, H.fix w1 w2 hd.block.2.1, H.fix w1 w2 (hd.near _ n3 n4).1, dist_comm, dist_eq_norm,
    dist_comm, dist_eq_norm] at rw'
  have gb := H.gap_seen hb.block.1
  have gd := H.gap_seen hd.block.1
  have eS := H.gap_eq z
  have hb' : pos a (σ b) = pos a c + pos a c - pos a b := by
    rw [gap] at gb; rw [← sub_eq_zero, ← gb]; abel
  have hd' : pos a (σ d) = pos a c + pos a c - pos a d := by
    rw [gap] at gd; rw [← sub_eq_zero, ← gd]; abel
  have e1 : (pos a (σ d) - pos a z) + gap (pos a) c σ z = -(pos a d - pos a (σ z)) := by
    rw [gap, hd']; abel
  have e2 : (pos a (σ b) - pos a (σ z)) + gap (pos a) c σ z = -(pos a b - pos a z) := by
    rw [gap, hb']; abel
  have pz : dotc (pos t z - pos a z) (pos a b - pos a z) = 0 := by rw [← inner_eq_dotc]; exact hb.perp
  have pw : dotc (pos t (σ z) - pos a (σ z)) (pos a d - pos a (σ z)) = 0 := by
    rw [← inner_eq_dotc]; exact hd.perp
  have neg0 : ∀ {v m : P}, dotc v m = 0 → dotc v (-m) = 0 := fun h => by
    simp only [dotc, PiLp.neg_apply] at h ⊢; linarith
  have close : ‖(pos a b - pos a z) - (pos a (σ d) - pos a z)‖ ≤ ‖gap (pos a) c σ z‖ := by
    refine dominators_close ?_ ?_
    · refine (hb.best _ h1 (H.block_opp hd.block)).imp (fun e => by rw [e]) fun h => ?_
      rw [Dominates, inner_eq_dotc] at h
      rwa [sub_sub_sub_cancel_right]
    · by_cases hbd : σ d = b
      · exact .inl (by rw [hbd])
      right
      have := (hd.best _ h2 (H.block_opp hb.block)).resolve_left
        fun e => hbd (by rw [← e, H.opp_opp])
      rw [Dominates, inner_eq_dotc] at this
      rw [e1]
      convert this using 1
      have : pos a (σ b) - pos a d = -((pos a b - pos a z) - (pos a (σ d) - pos a z)) := by
        rw [hb', hd']; abel
      rw [this]; simp only [dotc, PiLp.neg_apply]; ring
  have S0 := norm_pos_iff.2 hz
  have I1 := hop_lower' hκ S0 eS pz (by rw [e1]; exact neg0 pw) (near_ge (hb.near b₁ n1 n2).2) close
  have I2 := hop_lower' (m' := pos a (σ b) - pos a (σ z)) hκ' S0 (by rw [add_comm]; exact eS) pw
    (by rw [e2]; exact neg0 pz) (near_ge (hd.near _ n3 n4).2) (by
      refine le_trans (le_of_eq ?_) close
      rw [hb', hd']; congr 1; abel)
  have p1 : 0 < ‖pos a b - pos a z‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (H.inj.ne hzb.symm))) 2
  have p2 : 0 < ‖pos a d - pos a (σ z)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (H.inj.ne hwd.symm))) 2
  rw [← pow_two] at rz rw'
  have q1 := mul_le_mul I1 I2 p2.le (by positivity)
  have q2 := mul_le_mul rz rw' (by positivity) p1.le
  nlinarith [mul_pos p1 p2]

/-! ## Second case: the partner of the dominator is not seen from the other side -/

/-- **A thin angle allows only a short hop.**  `z` hops for `b`, and its partner `σ z` for `d`.  If at the
Look of `z` some robot `σ e` stands within `η` of the point that divides the segment from `-(σ z)` to `b`
in the ratio `r`, then the displacement of the pair and the hop of `z` are at most `η / 100`. -/
theorem thin_core (H : Sym pos a t τ c σ) {z b d e : Fin k} {r η : ℝ} (hz : gap (pos a) c σ z ≠ 0)
    (hb : DominatorHop (pos a) (pos t) (pos (τ z)) c z b)
    (hd : DominatorHop (pos a) (pos t) (pos (τ (σ z))) c (σ z) d)
    (hez : e ≠ σ z) (heb : e ≠ σ b) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (hF : ‖(pos (τ z) (σ e) - pos a z) + gap (pos a) c σ z -
      r • ((pos a b - pos a z) + gap (pos a) c σ z)‖ ≤ η)
    (hη : η ≤ ‖gap (pos a) c σ e‖ + ‖pos t (σ e) - pos a (σ e)‖) :
    100 * ‖gap (pos a) c σ z‖ ≤ η ∧ 100 * ‖pos t z - pos a z‖ ≤ η := by
  have hw : gap (pos a) c σ (σ z) ≠ 0 := by rwa [H.gap_opp]
  obtain ⟨zc, zh, zm⟩ := H.displaced hz
  obtain ⟨wc, wh, wm⟩ := H.displaced hw
  obtain ⟨b₁, n1, n2⟩ := H.exists_near zc zh
  obtain ⟨n3, n4⟩ := H.near_opp n1 n2
  obtain ⟨κ', hκ'⟩ := H.gap_along wc n4
  rw [H.gap_opp] at hκ'
  obtain ⟨z1, z2⟩ := H.hops.time z zm
  have zq := H.hops.still z _ zm z1 le_rfl
  have qi := (H.level _ z1 z2).inj
  have hzb : z ≠ b := fun e => zh (e ▸ hb.block.1)
  have hwd : σ z ≠ d := fun e => wh (e ▸ hd.block.1)
  have hwb : σ z ≠ σ b := σ.injective.ne hzb
  have hzd : z ≠ σ d := fun e => zh (e ▸ H.sees_opp hd.block.1)
  have hzb₁ : z ≠ b₁ := fun e => n2.2.1 (by rw [e])
  have hze : z ≠ σ e := fun h => hez (by rw [h, H.opp_opp])
  have heb' : σ e ≠ b := H.opp_ne heb
  have gb := H.gap_seen hb.block.1
  have gd := H.gap_seen hd.block.1
  have eS := H.gap_eq z
  have ub : pos (τ z) b = pos a b := H.fix z1 z2 hb.block.2.1
  have ud : pos (τ z) (σ d) = pos a (σ d) := H.fix z1 z2 (H.block_opp hd.block).2.1
  have u1 : pos (τ z) b₁ = pos a b₁ := H.fix z1 z2 (hb.near b₁ n1 n2).1
  have hb' : pos a (σ b) = pos a c + pos a c - pos a b := by
    rw [gap] at gb; rw [← sub_eq_zero, ← gb]; abel
  have hd' : pos a (σ d) = pos a c + pos a c - pos a d := by
    rw [gap] at gd; rw [← sub_eq_zero, ← gd]; abel
  have h1' : pos a (σ b₁) = pos a c + pos a c - pos a b₁ := by
    have := H.gap_eq b₁
    rw [(hb.near b₁ n1 n2).1, (hd.near _ n3 n4).1, sub_self, sub_self, add_zero, eq_comm, neg_eq_zero,
      gap] at this
    rw [← sub_eq_zero, ← this]; abel
  -- the quantities
  have S0 : 0 < ‖gap (pos a) c σ z‖ := norm_pos_iff.2 hz
  have D1 := H.gap_le z
  have D2 := H.gap_le e
  have p1 := H.hop_le hze
  have p2 := H.hop_le hze.symm
  have p3 := H.hop_le hez
  have p4 := H.hop_le hez.symm
  have p5 := H.hop_le heb'
  have p6 := H.hop_le heb
  have p7 := H.hop_le hzb
  have p8 := H.hop_le hwb
  have p9 := H.hop_le hzd
  have p10 := H.hop_le hwd
  have p11 := H.hop_le hzb₁
  have p12 := H.hop_le (σ.injective.ne hzb₁)
  rw [norm_sub_rev (pos a z) (pos a (σ e))] at p2
  rw [norm_sub_rev (pos a (σ z)) (pos a e)] at p3
  rw [norm_sub_rev (pos a b)] at p5
  rw [norm_sub_rev (pos a (σ b))] at p6
  have t1 : ‖pos a e - pos a (σ z)‖ ≤ ‖pos a (σ e) - pos a z‖ + ‖gap (pos a) c σ z‖ +
      ‖gap (pos a) c σ e‖ := by
    have : pos a e - pos a (σ z) =
        -(pos a (σ e) - pos a z) - gap (pos a) c σ z + gap (pos a) c σ e := by
      rw [gap, gap]; abel
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans ?_) _)
    rw [norm_neg]
  have t2 : ‖pos a e - pos a (σ b)‖ ≤ ‖pos a (σ e) - pos a b‖ + ‖gap (pos a) c σ e‖ := by
    have : pos a e - pos a (σ b) = -(pos a (σ e) - pos a b) + gap (pos a) c σ e := by
      rw [gap, hb']; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
  have pe := H.path_le z1 z2 (σ e)
  have t3 : ‖pos a (σ e) - pos a z‖ ≤ ‖pos (τ z) (σ e) - pos a z‖ + ‖pos t (σ e) - pos a (σ e)‖ := by
    have : pos a (σ e) - pos a z =
        (pos (τ z) (σ e) - pos a z) - (pos (τ z) (σ e) - pos a (σ e)) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have t4 : ‖pos a (σ e) - pos a b‖ ≤ ‖pos (τ z) (σ e) - pos a b‖ + ‖pos t (σ e) - pos a (σ e)‖ := by
    have : pos a (σ e) - pos a b =
        (pos (τ z) (σ e) - pos a b) - (pos (τ z) (σ e) - pos a (σ e)) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have t5 : ‖pos a (σ b) - pos a (σ z)‖ ≤ ‖pos a b - pos a z‖ + ‖gap (pos a) c σ z‖ := by
    have : pos a (σ b) - pos a (σ z) = -(pos a b - pos a z) - gap (pos a) c σ z := by
      rw [gap, hb']; abel
    rw [this]; refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
  have t6 : ‖pos a (σ d) - pos a z‖ ≤ ‖pos a d - pos a (σ z)‖ + ‖gap (pos a) c σ z‖ := by
    have : pos a (σ d) - pos a z = -(pos a d - pos a (σ z)) - gap (pos a) c σ z := by
      rw [gap, hd']; abel
    rw [this]; refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
  have t7 : ‖pos a (σ b₁) - pos a (σ z)‖ ≤ ‖pos a b₁ - pos a z‖ + ‖gap (pos a) c σ z‖ := by
    have : pos a (σ b₁) - pos a (σ z) = -(pos a b₁ - pos a z) - gap (pos a) c σ z := by
      rw [gap, h1']; abel
    rw [this]; refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
  have m0 : 0 < ‖pos a b - pos a z‖ := norm_pos_iff.2 (sub_ne_zero.2 (H.inj.ne hzb.symm))
  have mw0 : 0 < ‖pos a d - pos a (σ z)‖ := norm_pos_iff.2 (sub_ne_zero.2 (H.inj.ne hwd.symm))
  have s1 : 0 < ‖pos a (σ e) - pos a z‖ := norm_pos_iff.2 (sub_ne_zero.2 (H.inj.ne hze.symm))
  have s2 : 0 < ‖pos a (σ e) - pos a b‖ := norm_pos_iff.2 (sub_ne_zero.2 (H.inj.ne heb'))
  have η0 : 0 ≤ η := (norm_nonneg _).trans hF
  have N1 : 4 * (‖gap (pos a) c σ z‖ + η) ≤ ‖pos (τ z) (σ e) - pos a z‖ := by linarith
  have N2 : 4 * η ≤ ‖pos (τ z) (σ e) - pos a b‖ := by linarith
  have N3 : 50 * ‖gap (pos a) c σ z‖ ≤ ‖pos a b - pos a z‖ := by linarith
  have N4 : 50 * ‖gap (pos a) c σ z‖ ≤ ‖pos a d - pos a (σ z)‖ := by linarith
  have N5 : 50 * ‖gap (pos a) c σ z‖ ≤ ‖pos a b₁ - pos a z‖ := by linarith
  have f0 : 0 < ‖pos (τ z) (σ e) - pos a z‖ := by linarith
  have g0 : 0 < ‖pos (τ z) (σ e) - pos a b‖ := by linarith
  -- the robot that `z` sees in the direction of `σ e`
  obtain ⟨E1, E2⟩ := thin_err r0 r1 hF
  obtain ⟨f, fz, sf, ρ, ρ0, ρ1, ef⟩ := exists_seen (pos (τ z)) (qi.ne hze)
  obtain ⟨g, gz, sg, ρ', ρ0', ρ1', eg⟩ := exists_seen (pos (τ z)) (qi.ne hzd)
  rw [zq] at ef eg
  rw [ud] at eg
  have dot0 : 0 < dotc (pos a b - pos a z) (pos (τ z) f - pos a z) := by
    rw [ef]
    have h1 := thin_dot m0 f0 r0 E1 N1
    have : dotc (pos a b - pos a z) (ρ • (pos (τ z) (σ e) - pos a z)) =
        ρ * dotc (pos a b - pos a z) (pos (τ z) (σ e) - pos a z) := by simp [dotc]; ring
    rw [this]; exact mul_pos ρ0 h1
  have e3 : (pos (τ z) (σ e) - pos a z) - (pos a b - pos a z) = pos (τ z) (σ e) - pos a b := by abel
  have cr0 : wedge (pos a b - pos a z) (pos (τ z) f - pos a z) ≠ 0 := by
    intro h
    have hbf : b = f := seen_dir qi hb.seen.2 sf hzb.symm (by rw [ub, zq]; exact h)
      (by rw [ub, zq]; exact dot0)
    rw [← hbf, ub] at ef
    exact thin_ne ρ0 ρ1 r1 E2 N3 (by rw [e3]; exact N2) (by rw [e3]; exact g0) ef
  have A := (H.rule zh zm).short.angle b f g f b₁ hb.block hb.seen ⟨fz, sf⟩ ⟨gz, sg⟩ ⟨fz, sf⟩
    (H.seen_keep z1 z2 hzb₁ n1) (by rw [cr, ub, zq]; exact cr0) (by rw [ub, zq]; exact dot0)
  rw [cr, zq, ub, u1, dist_comm, dist_eq_norm, dist_comm, dist_eq_norm, dist_comm, dist_eq_norm,
    dist_comm, dist_eq_norm] at A
  have B1 : |wedge (pos a b - pos a z) (pos (τ z) f - pos a z)| ≤
      ‖pos a b - pos a z‖ * (‖gap (pos a) c σ z‖ + η) := by
    rw [ef, wedge_smul_right, abs_mul, abs_of_pos ρ0]
    exact (mul_le_of_le_one_left (abs_nonneg _) ρ1).trans (thin_wedge E1)
  have B2 : ‖pos (τ z) g - pos a z‖ ≤ ‖pos a (σ d) - pos a z‖ := by
    rw [eg, norm_smul, Real.norm_of_nonneg ρ0'.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ρ1'
  have F0 : 0 < ‖pos (τ z) f - pos a z‖ := norm_pos_iff.2 (sub_ne_zero.2 (by rw [← zq]; exact fz))
  have L := hop_lower hκ' eS (by rw [← inner_eq_dotc]; exact hd.perp) (near_ge (hd.near _ n3 n4).2) mw0
  have M : ‖pos a d - pos a (σ z)‖ ≤ ‖pos a (σ b₁) - pos a (σ z)‖ := by
    have h1 := (near_ge (hd.near _ n3 n4).2).trans ((le_abs_self _).trans (abs_dotc_le _ _))
    exact le_of_mul_le_mul_right (by rw [← pow_two]; exact h1) mw0
  have ω0 := abs_nonneg (wedge (pos a b - pos a z) (pos (τ z) f - pos a z))
  generalize ‖pos t z - pos a z‖ = u at *
  generalize ‖gap (pos a) c σ z‖ = D at *
  generalize ‖pos a b₁ - pos a z‖ = G at *
  generalize ‖pos a (σ b₁) - pos a (σ z)‖ = G' at *
  generalize ‖pos a d - pos a (σ z)‖ = W at *
  generalize ‖pos a (σ d) - pos a z‖ = M' at *
  generalize ‖pos a b - pos a z‖ = m at *
  generalize ‖pos (τ z) f - pos a z‖ = φ at *
  generalize ‖pos (τ z) g - pos a z‖ = γ at *
  generalize |wedge (pos a b - pos a z) (pos (τ z) f - pos a z)| = ω at *
  have G0 : 0 < G := by linarith
  have K1 : 128 * (u * G) ≤ (W + D) * (D + η) := by
    have h1 : 128 * (u * G * (m * φ)) ≤ (W + D) * φ * (m * (D + η)) :=
      A.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) F0.le) B1 (by positivity)
        (by positivity))
    have h2 : 128 * (u * G) * (m * φ) ≤ (W + D) * (D + η) * (m * φ) := by linarith
    exact le_of_mul_le_mul_right h2 (mul_pos m0 F0)
  have u0 : 0 ≤ u := by
    by_contra h
    have : u * G' < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (by linarith)
    linarith [mul_pos S0 mw0]
  constructor
  · have h1 : u * (50 * G') ≤ u * (51 * G) := mul_le_mul_of_nonneg_left (by linarith) u0
    have h2 : (50 * (W + D)) * (D + η) ≤ (51 * W) * (D + η) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : (128 * 50 * 50 * D) * W ≤ (51 * 51 * (D + η)) * W := by linarith
    have h4 := le_of_mul_le_mul_right h3 mw0
    linarith
  · have h1 : (50 * (W + D)) * (D + η) ≤ (52 * G) * (D + η) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : (128 * 50 * u) * G ≤ (52 * (D + η)) * G := by linarith
    have h4 := le_of_mul_le_mul_right h2 G0
    have h1 : u * (50 * G') ≤ u * (51 * G) := mul_le_mul_of_nonneg_left (by linarith) u0
    have h2 : (50 * (W + D)) * (D + η) ≤ (51 * W) * (D + η) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : (128 * 50 * 50 * D) * W ≤ (51 * 51 * (D + η)) * W := by linarith
    have h5 := le_of_mul_le_mul_right h3 mw0
    linarith

/-- **The altitude bounds a hidden robot that hopped before.**  `σ e` was exactly opposite to `e`, stood
between `-(σ z)` and `b`, and had hopped when `z` looked. -/
theorem altitude_core (H : Sym pos a t τ c σ) {z b e : Fin k} {r : ℝ} (hz : gap (pos a) c σ z ≠ 0)
    (hb : DominatorHop (pos a) (pos t) (pos (τ z)) c z b) (r0 : 0 < r) (r1 : r < 1)
    (he : pos a e - pos a (σ z) = r • (pos a (σ b) - pos a (σ z)))
    (hg : gap (pos a) c σ e = 0) (hs : ¬ SeesOpaque (pos a) e c)
    (hm : pos (τ z) (σ e) ≠ pos a (σ e)) :
    128 * ‖pos t (σ e) - pos a (σ e)‖ ≤ ‖gap (pos a) c σ z‖ := by
  obtain ⟨zc, zh, zm⟩ := H.displaced hz
  obtain ⟨b₁, n1, n2⟩ := H.exists_near zc zh
  obtain ⟨z1, z2⟩ := H.hops.time z zm
  have zq := H.hops.still z _ zm z1 le_rfl
  have qi := (H.level _ z1 z2).inj
  have hzb : z ≠ b := fun e => zh (e ▸ hb.block.1)
  have hzb₁ : z ≠ b₁ := fun e => n2.2.1 (by rw [e])
  have hs' : ¬ SeesOpaque (pos a) (σ e) c := fun h => hs (by
    have := H.sees_opp h; rwa [H.opp_opp] at this)
  have em : pos t (σ e) ≠ pos a (σ e) := fun h => hm (H.fix z1 z2 h)
  obtain ⟨e1, e2⟩ := H.hops.time _ em
  have eq := H.hops.still _ _ em e1 le_rfl
  have lt : τ (σ e) ≤ τ z := by
    by_contra h
    exact hm (H.hops.still _ _ em z1 (not_le.1 h).le)
  have zq' := H.hops.still z _ zm e1 lt
  have ub : pos (τ (σ e)) b = pos a b := H.fix e1 e2 hb.block.2.1
  have qi' := (H.level _ e1 e2).inj
  have gb := H.gap_seen hb.block.1
  have hb' : pos a (σ b) = pos a c + pos a c - pos a b := by
    rw [gap] at gb; rw [← sub_eq_zero, ← gb]; abel
  have he' : pos a (σ e) = pos a c + pos a c - pos a e := by
    rw [gap] at hg; rw [← sub_eq_zero, ← hg]; abel
  set S := gap (pos a) c σ z with hSd
  set m := pos a b - pos a z with hmd
  have Z1 : pos a z - pos a (σ e) = S - r • (m + S) := by
    have h1 : pos a (σ b) - pos a (σ z) = -(m + S) := by rw [hSd, gap, hmd, hb']; abel
    have h2 : pos a z - pos a (σ e) = S + (pos a e - pos a (σ z)) := by rw [hSd, gap, he']; abel
    rw [h2, he, h1]; module
  have Z2 : pos a b - pos a (σ e) = (1 - r) • (m + S) := by
    have : pos a b - pos a (σ e) = m + (pos a z - pos a (σ e)) := by rw [hmd]; abel
    rw [this, Z1]; module
  have W1 : wedge (pos a z - pos a (σ e)) (pos a b - pos a (σ e)) =
      wedge S (pos a b - pos a (σ e)) := by
    rw [Z1, Z2]; simp [wedge]; ring
  have hbe : σ e ≠ b := by
    intro h
    exact hs' (h ▸ hb.block.1)
  have hze : σ e ≠ z := by
    intro h
    have h1 : e = σ z := by rw [← h, H.opp_opp]
    rw [h1, sub_self] at he
    exact (smul_ne_zero r0.ne' (sub_ne_zero.2 (H.inj.ne (σ.injective.ne hzb.symm)))) he.symm
  by_cases hW : wedge (pos a z - pos a (σ e)) (pos a b - pos a (σ e)) = 0
  · exfalso
    have W2 : wedge S m = 0 := by
      have : wedge S (pos a b - pos a (σ e)) = (1 - r) * wedge S m := by
        rw [Z2]; simp [wedge]; ring
      rw [W1, this] at hW
      exact (mul_eq_zero.1 hW).resolve_left (by linarith)
    obtain ⟨κ, hκ⟩ := H.gap_along zc n2
    rw [← hSd] at hκ
    have κ0 : κ ≠ 0 := by rintro rfl; exact hz (by rw [hκ, zero_smul])
    have W3 : wedge m (pos a b₁ - pos a z) = 0 := by
      have : wedge S m = -(κ * wedge m (pos a b₁ - pos a z)) := by rw [hκ]; simp [wedge]; ring
      rw [this, neg_eq_zero] at W2
      exact (mul_eq_zero.1 W2).resolve_left κ0
    have W4 : 0 < dotc m (pos a b₁ - pos a z) := by
      have h1 := near_ge (hb.near b₁ n1 n2).2
      have h2 : 0 < ‖pos a b - pos a z‖ ^ 2 :=
        pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (H.inj.ne hzb.symm))) 2
      have h3 : dotc m (pos a b₁ - pos a z) = dotc (pos a b₁ - pos a z) (pos a b - pos a z) := by
        simp only [dotc, hmd]; ring
      rw [h3]; linarith
    have s1 := H.seen_keep z1 z2 hzb₁ n1
    have hbb : b = b₁ := by
      refine seen_dir qi hb.seen.2 s1.2 hzb.symm ?_ ?_
      · rw [H.fix z1 z2 hb.block.2.1, H.fix z1 z2 (hb.near b₁ n1 n2).1, zq]; exact W3
      · rw [H.fix z1 z2 hb.block.2.1, H.fix z1 z2 (hb.near b₁ n1 n2).1, zq]; exact W4
    subst hbb
    have n4 := (H.near_opp n1 n2).2
    have hne : pos a (σ b) - pos a (σ z) ≠ 0 := sub_ne_zero.2 (H.inj.ne (σ.injective.ne hzb.symm))
    have h1 : Sbtw ℝ (pos a (σ b)) (pos a e) (pos a (σ z)) :=
      (sbtw_ray (o := pos a (σ z)) hne (by simp : _ = (0 : ℝ) • _) he (one_smul _ _).symm r0 r1).symm
    obtain ⟨h2, h3⟩ := sbtw_chain n4.symm h1
    have h4 := H.order h2
    have h5 := H.order h3
    rw [H.opp_opp] at h4 h5
    exact not_sees_of_sbtw (sbtw_chain' h5 h4).symm n1
  · obtain ⟨f, fz, sf, ρ, ρ0, ρ1, ef⟩ := exists_seen (pos (τ (σ e))) (qi'.ne hze)
    obtain ⟨g, gz, sg, ρ', ρ0', ρ1', eg⟩ := exists_seen (pos (τ (σ e))) (qi'.ne hbe)
    rw [eq, zq'] at ef
    rw [eq, ub] at eg
    have e3 : cr (pos (τ (σ e)) (σ e)) (pos (τ (σ e)) f) (pos (τ (σ e)) g) =
        ρ * ρ' * wedge (pos a z - pos a (σ e)) (pos a b - pos a (σ e)) := by
      rw [cr, eq, ef, eg]; simp [wedge]; ring
    have A := (H.rule hs' em).short.altitude f g ⟨fz, sf⟩ ⟨gz, sg⟩
      (by rw [e3]; exact mul_ne_zero (mul_pos ρ0 ρ0').ne' hW)
    rw [e3, eq, dist_comm, dist_eq_norm, eg, norm_smul, Real.norm_of_nonneg ρ0'.le, abs_mul,
      abs_of_pos (mul_pos ρ0 ρ0'), W1] at A
    have B := abs_wedge_le S (pos a b - pos a (σ e))
    have hN : 0 < ‖pos a b - pos a (σ e)‖ := norm_pos_iff.2 (sub_ne_zero.2 (H.inj.ne hbe.symm))
    have h1 : ρ * ρ' * |wedge S (pos a b - pos a (σ e))| ≤ ρ' * (‖S‖ * ‖pos a b - pos a (σ e)‖) := by
      have h2 := mul_le_mul_of_nonneg_left B (mul_pos ρ0 ρ0').le
      have h3 : ρ * ρ' * (‖S‖ * ‖pos a b - pos a (σ e)‖) ≤ ρ' * (‖S‖ * ‖pos a b - pos a (σ e)‖) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ρ0'.le ρ1) (by positivity)
      exact h2.trans h3
    have h4 := A.trans h1
    refine le_of_mul_le_mul_right ?_ (mul_pos ρ0' hN)
    linarith

/-- **Not seen from the other side.**  If `σ z` did not see the partner of the dominator of `z`, then there
is a displaced pair with a longer hop. -/
theorem not_seen (H : Sym pos a t τ c σ) {z b d : Fin k} (hz : gap (pos a) c σ z ≠ 0)
    (hb : DominatorHop (pos a) (pos t) (pos (τ z)) c z b)
    (hd : DominatorHop (pos a) (pos t) (pos (τ (σ z))) c (σ z) d)
    (h2 : ¬ Seen (pos (τ (σ z))) (σ z) (σ b)) :
    ∃ e, gap (pos a) c σ e ≠ 0 ∧
      max ‖pos t z - pos a z‖ ‖pos t (σ z) - pos a (σ z)‖ <
        max ‖pos t e - pos a e‖ ‖pos t (σ e) - pos a (σ e)‖ := by
  have hw : gap (pos a) c σ (σ z) ≠ 0 := by rwa [H.gap_opp]
  obtain ⟨zc, zh, zm⟩ := H.displaced hz
  obtain ⟨wc, wh, wm⟩ := H.displaced hw
  obtain ⟨z1, z2⟩ := H.hops.time z zm
  obtain ⟨w1, w2⟩ := H.hops.time _ wm
  have wq := H.hops.still _ _ wm w1 le_rfl
  have L := H.level _ w1 w2
  have hzb : z ≠ b := fun e => zh (e ▸ hb.block.1)
  have hwb : σ z ≠ σ b := σ.injective.ne hzb
  have ub : pos (τ (σ z)) (σ b) = pos a (σ b) := H.fix w1 w2 (H.block_opp hb.block).2.1
  have gb := H.gap_seen hb.block.1
  have hb' : pos a (σ b) = pos a c + pos a c - pos a b := by
    rw [gap] at gb; rw [← sub_eq_zero, ← gb]; abel
  have S0 : 0 < ‖gap (pos a) c σ z‖ := norm_pos_iff.2 hz
  have R := H.rule wh wm
  obtain ⟨e, ew, se, r, r0, r1, he⟩ := exists_seen (pos (τ (σ z))) (L.inj.ne hwb)
  have heb : e ≠ σ b := by rintro rfl; exact h2 ⟨ew, se⟩
  have hez : e ≠ σ z := fun h => ew (by rw [h])
  have hr1 : r < 1 := lt_of_le_of_ne r1 (by
    rintro rfl; rw [one_smul] at he; exact heb (L.inj (sub_left_injective he)))
  have M : pos a (σ b) - pos a (σ z) = -((pos a b - pos a z) + gap (pos a) c σ z) := by
    rw [gap, hb']; abel
  by_cases hs : SeesOpaque (pos a) e c
  · -- `e` sees the centre: it has finished, and it moved along the line
    exfalso
    have ge := H.gap_seen hs
    have q1 := R.wait e ⟨ew, se⟩ hs
    have hne : pos (τ (σ z)) (σ b) - pos (τ (σ z)) (σ z) ≠ 0 := sub_ne_zero.2 (L.inj.ne hwb.symm)
    have B := L.block _ _ _ (sbtw_ray (o := pos (τ (σ z)) (σ z)) (a := pos (τ (σ z)) (σ z)) hne
      (by simp : _ = (0 : ℝ) • _) he (one_smul _ _).symm r0 hr1)
    obtain ⟨-, r', r0', r1', he'⟩ := ray_of_sbtw B
    rw [q1, wq, ub] at he
    have p1 : pos a (σ e) - pos a z + gap (pos a) c σ z =
        r' • ((pos a b - pos a z) + gap (pos a) c σ z) := by
      have : pos a (σ e) - pos a z + gap (pos a) c σ z =
          gap (pos a) c σ e - (pos a e - pos a (σ z)) := by rw [gap, gap]; abel
      rw [this, ge, he', M]; module
    have p2 : pos t (σ e) - pos a z + gap (pos a) c σ z =
        r • ((pos a b - pos a z) + gap (pos a) c σ z) := by
      have : pos t (σ e) - pos a z + gap (pos a) c σ z = -(pos t e - pos a (σ z)) := by
        rw [gap, H.opp, pointReflection_eq, H.stuck]; abel
      rw [this, he, M]; module
    obtain ⟨x, y, hx, hy, hxy, hF⟩ := H.hops.path (σ e) _ z1 z2
    have := (H.thin_core hz hb hd hez heb (r := x * r' + y * r) (η := 0) (by positivity)
      (by nlinarith) (by
        refine le_of_eq (norm_eq_zero.2 ?_)
        have : pos (τ z) (σ e) - pos a z + gap (pos a) c σ z =
            x • (pos a (σ e) - pos a z + gap (pos a) c σ z) +
              y • (pos t (σ e) - pos a z + gap (pos a) c σ z) := by
          rw [← hF]
          have h1 : pos a z = (x + y) • pos a z := by rw [hxy, one_smul]
          have h2 : gap (pos a) c σ z = (x + y) • gap (pos a) c σ z := by rw [hxy, one_smul]
          calc _ = x • pos a (σ e) + y • pos t (σ e) - (x + y) • pos a z +
                (x + y) • gap (pos a) c σ z := by rw [← h1, ← h2]
            _ = _ := by module
        rw [this, p1, p2]; module) (by positivity)).1
    linarith
  · -- `e` is hidden from the centre: `σ z` saw it at its first place
    have q1 := R.stay e ⟨ew, se⟩ hs
    rw [q1, wq, ub] at he
    have F : pos (τ z) (σ e) - pos a z + gap (pos a) c σ z -
        r • ((pos a b - pos a z) + gap (pos a) c σ z) =
          (pos (τ z) (σ e) - pos a (σ e)) + gap (pos a) c σ e := by
      have h1 : r • ((pos a b - pos a z) + gap (pos a) c σ z) = -(pos a e - pos a (σ z)) := by
        rw [he, M]; module
      rw [h1, gap, gap]; abel
    have pe := H.path_le z1 z2 (σ e)
    by_cases ge : gap (pos a) c σ e = 0
    · exfalso
      rw [ge, add_zero] at F
      have T := (H.thin_core hz hb hd hez heb r0.le r1 (le_of_eq (by rw [F]))
        (by rw [ge, norm_zero, zero_add]; exact pe)).1
      by_cases hm : pos (τ z) (σ e) = pos a (σ e)
      · rw [hm, sub_self, norm_zero] at T; linarith
      · have := H.altitude_core hz hb r0 hr1 he ge hs hm
        linarith
    · refine ⟨e, ge, ?_⟩
      obtain ⟨T1, T2⟩ := H.thin_core hz hb hd hez heb r0.le r1
        (η := ‖gap (pos a) c σ e‖ + ‖pos t (σ e) - pos a (σ e)‖)
        (by rw [F]; exact (norm_add_le _ _).trans (by linarith)) le_rfl
      have G1 := H.gap_le e
      have G0 : 0 < ‖gap (pos a) c σ e‖ := norm_pos_iff.2 ge
      have hw' : ‖pos t (σ z) - pos a (σ z)‖ ≤ ‖gap (pos a) c σ z‖ + ‖pos t z - pos a z‖ := by
        have : pos t (σ z) - pos a (σ z) = -gap (pos a) c σ z - (pos t z - pos a z) := by
          rw [← H.gap_eq]; abel
        rw [this]; refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
      have m1 := le_max_left ‖pos t e - pos a e‖ ‖pos t (σ e) - pos a (σ e)‖
      have m2 := le_max_right ‖pos t e - pos a e‖ ‖pos t (σ e) - pos a (σ e)‖
      exact max_lt (by linarith) (by linarith)

/-- **No pair is displaced.** -/
theorem gap_zero (H : Sym pos a t τ c σ) (i : Fin k) : gap (pos a) c σ i = 0 := by
  classical
  by_contra hi
  let T : Finset (Fin k) := Finset.univ.filter fun i => gap (pos a) c σ i ≠ 0
  obtain ⟨z, hz, hmax⟩ := T.exists_max_image
    (fun i => max ‖pos t i - pos a i‖ ‖pos t (σ i) - pos a (σ i)‖)
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hz := (Finset.mem_filter.1 hz).2
  have big : ∀ e, gap (pos a) c σ e ≠ 0 →
      ¬ max ‖pos t z - pos a z‖ ‖pos t (σ z) - pos a (σ z)‖ <
        max ‖pos t e - pos a e‖ ‖pos t (σ e) - pos a (σ e)‖ := fun e he =>
    not_lt.2 (hmax e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩))
  have hw : gap (pos a) c σ (σ z) ≠ 0 := by rwa [H.gap_opp]
  obtain ⟨-, zh, zm⟩ := H.displaced hz
  obtain ⟨-, wh, wm⟩ := H.displaced hw
  obtain ⟨b, hb⟩ := (H.rule zh zm).hop
  obtain ⟨d, hd⟩ := (H.rule wh wm).hop
  by_cases h2 : Seen (pos (τ (σ z))) (σ z) (σ b)
  · by_cases h1 : Seen (pos (τ z)) z (σ d)
    · exact H.both_seen hz hb hd h1 h2
    · obtain ⟨e, he, hlt⟩ := H.not_seen hw hd (by rw [H.opp_opp]; exact hb) (by rwa [H.opp_opp])
      rw [H.opp_opp, max_comm] at hlt
      exact big e he hlt
  · obtain ⟨e, he, hlt⟩ := H.not_seen hz hb hd h2
    exact big e he hlt

end Sym

/-! ## The result -/

/-- **Case H holds for bounded hops.**  Let `LevelStep` hold at all times from the beginning `a` of a level
to `t`, and let the hops be bounded (`BoundedHops`).  Then `HiddenSafe`: a pair that is opposite about a
stuck centre of a symmetric team at time `t` was opposite at time `a`. -/
theorem hiddenSafe_of_bounded {pos : ℕ → Config k} {a t : ℕ} {τ : Fin k → ℕ} (hat : a ≤ t)
    (HL : ∀ u, a ≤ u → u ≤ t → LevelStep (pos a) (pos u)) (HB : BoundedHops pos a t τ) :
    HiddenSafe (pos a) (pos t) := by
  intro c i j hs hc _ hj _
  have L := HL t hat le_rfl
  obtain ⟨σ, h1, h2⟩ := balanced_of_halfTurn L.inj L.block hs
  have H : Sym pos a t τ c σ := ⟨hat, HL, HB, hc, h1, h2⟩
  obtain rfl : j = σ i := L.inj (hj.trans (h1 i).symm)
  have := H.gap_zero i
  rw [gap] at this
  rw [pointReflection_eq, ← sub_eq_zero, ← this]; abel

/-- The run is cut into levels as in `Levels`, and at every time `t` of a level the hops made so far in
this level are bounded. -/
def BoundedLevels (pos : ℕ → Config k) (T : ℕ → ℕ) : Prop :=
  ∀ h t, T h ≤ t → t ≤ T (h + 1) → ∃ τ, BoundedHops pos (T h) t τ

/-- **Centre first with bounded hops is never steered**, hidden robots included; no hypothesis
`HiddenSafe`. -/
theorem noSteering_of_bounded {pos : ℕ → Config k} {T : ℕ → ℕ} (hk : 2 ≤ k) (H : Levels pos T)
    (HB : BoundedLevels pos T) : NoSteering pos :=
  noSteering_of_levels hk H fun h t h1 h2 => by
    obtain ⟨τ, hτ⟩ := HB h t h1 h2
    exact hiddenSafe_of_bounded h1 (fun u h3 h4 => H.2.2.2.1 h u h3 (h4.trans h2)) hτ

/-! ## Integer teams -/

/-- The team at integer points `f`. -/
def ipc (f : Fin 9 → ℤ × ℤ) : Config 9 := fun i => ip (f i)

/-- Strict betweenness of integer points. -/
def IB (a p b : ℤ × ℤ) : Prop :=
  (a.1 - p.1) * (b.2 - p.2) = (a.2 - p.2) * (b.1 - p.1) ∧
    (a.1 - p.1) * (b.1 - p.1) + (a.2 - p.2) * (b.2 - p.2) < 0

instance (a p b : ℤ × ℤ) : Decidable (IB a p b) := inferInstanceAs (Decidable (_ ∧ _))

/-- The product that decides `Dominates` for integer points. -/
def idom (f : Fin 9 → ℤ × ℤ) (z b b₁ : Fin 9) : ℤ :=
  ((f b₁).1 - (f b).1) * ((f b).1 - (f z).1) + ((f b₁).2 - (f b).2) * ((f b).2 - (f z).2)

theorem sbtw_int {a p b : ℤ × ℤ} : Sbtw ℝ (ip a) (ip p) (ip b) ↔ IB a p b := by
  refine ⟨fun h => int_of_mem (fun e => h.2.2 (by rw [e])) ?_, fun h => sbtw_ip h.1 h.2⟩
  rw [openSegment_eq_image_lineMap]; exact h.mem_image_Ioo

theorem sees_int {f : Fin 9 → ℤ × ℤ} (hf : Function.Injective f) {i j : Fin 9} :
    SeesOpaque (ipc f) i j ↔ ∀ l, ¬ IB (f i) (f l) (f j) :=
  ⟨fun h _ hl => not_sees_of_sbtw (s := ipc f) (sbtw_int.2 hl) h,
    fun h => sees_of_no_sbtw (ip_injective.comp hf) fun l hl => h l (sbtw_int.1 hl)⟩

theorem dominates_int {f : Fin 9 → ℤ × ℤ} {z b b₁ : Fin 9} :
    Dominates (ipc f) z b b₁ ↔ 0 < idom f z b b₁ := by
  rw [Dominates, inner_eq_dotc]
  have : dotc (ipc f b₁ - ipc f b) (ipc f b - ipc f z) = (idom f z b b₁ : ℝ) := by
    simp [dotc, ipc, ip, idom]
  rw [this]; exact_mod_cast Iff.rfl

/-- `b` is a block robot of the integer team (robot 0 is the centre). -/
def IBlock (f f' : Fin 9 → ℤ × ℤ) (b : Fin 9) : Prop :=
  (∀ l, ¬ IB (f b) (f l) (f 0)) ∧ f' b = f b ∧ ∃ x, IB (f x) (f b) (f 0)

instance (f f' : Fin 9 → ℤ × ℤ) (b : Fin 9) : Decidable (IBlock f f' b) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem block_int {f f' : Fin 9 → ℤ × ℤ} (hf : Function.Injective f) {b : Fin 9} :
    Block (ipc f) (ipc f') 0 b ↔ IBlock f f' b := by
  unfold Block IBlock
  rw [sees_int hf]
  exact and_congr Iff.rfl (and_congr ip_injective.eq_iff (exists_congr fun _ => sbtw_int))

/-- The integer form of the clauses on the direction of a hidden hop of `z` for `b`, without the clause
on the other block robots. -/
def IHop (f f' : Fin 9 → ℤ × ℤ) (z b : Fin 9) : Prop :=
  (∃ l, IB (f z) (f l) (f 0)) ∧ b ≠ z ∧ IBlock f f' b ∧ (∀ l, ¬ IB (f z) (f l) (f b)) ∧
    ((f' z).1 - (f z).1) * ((f b).1 - (f z).1) + ((f' z).2 - (f z).2) * ((f b).2 - (f z).2) = 0 ∧
    ∀ b₁, (∀ l, ¬ IB (f z) (f l) (f b₁)) → IB (f z) (f b₁) (f 0) →
      f' b₁ = f b₁ ∧ (b₁ = b ∨ 0 < idom f z b b₁)

instance (f f' : Fin 9 → ℤ × ℤ) (z b : Fin 9) : Decidable (IHop f f' z b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- What is checked of a start `f` and an end `f'`: robot 0 is balanced and still, no new blocking, and
every robot that moved made a hidden hop. -/
def ICheck (f f' : Fin 9 → ℤ × ℤ) (o : Fin 9 → Fin 9) : Prop :=
  (∀ i j, f i = f j → i = j) ∧ (∀ i j, f' i = f' j → i = j) ∧ (∀ i, o (o i) = i) ∧
    (∀ i, i ≠ 0 → IB (f i) (f 0) (f (o i))) ∧ f' 0 = f 0 ∧
    (∀ i j l, IB (f' i) (f' j) (f' l) → IB (f i) (f j) (f l)) ∧
    ∀ i, f' i = f i ∨ ∃ b, IHop f f' i b

instance (f f' : Fin 9 → ℤ × ℤ) (o : Fin 9 → Fin 9) : Decidable (ICheck f f' o) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem ICheck.inj {f f' : Fin 9 → ℤ × ℤ} {o : Fin 9 → Fin 9} (h : ICheck f f' o) :
    Function.Injective f := fun i j => h.1 i j

theorem ICheck.balanced {f f' : Fin 9 → ℤ × ℤ} {o : Fin 9 → Fin 9} (h : ICheck f f' o) :
    Balanced (ipc f) 0 :=
  have inv : Function.Involutive o := h.2.2.1
  ⟨inv.toPerm o, fun i hi => sbtw_int.2 (h.2.2.2.1 i hi)⟩

theorem ICheck.centre {f f' : Fin 9 → ℤ × ℤ} {o : Fin 9 → Fin 9} (h : ICheck f f' o) {c : Fin 9}
    (hc : Balanced (ipc f) c) : c = 0 :=
  h.inj (ip_injective (balanced_unique hc h.balanced))

theorem IHop.perp {f f' : Fin 9 → ℤ × ℤ} {z b : Fin 9} (h : IHop f f' z b) :
    inner ℝ (ipc f' z - ipc f z) (ipc f b - ipc f z) = 0 := by
  rw [inner_eq_dotc]
  have := h.2.2.2.2.1
  have h' : (((f' z).1 : ℝ) - (f z).1) * ((f b).1 - (f z).1) +
      ((f' z).2 - (f z).2) * ((f b).2 - (f z).2) = 0 := by exact_mod_cast this
  simpa [dotc, ipc, ip] using h'

theorem IHop.near {f f' : Fin 9 → ℤ × ℤ} (hf : Function.Injective f) {z b : Fin 9}
    (h : IHop f f' z b) : ∀ b₁, SeesOpaque (ipc f) z b₁ → Sbtw ℝ (ipc f z) (ipc f b₁) (ipc f 0) →
      ipc f' b₁ = ipc f b₁ ∧ (b₁ = b ∨ Dominates (ipc f) z b b₁) := fun b₁ h1 h2 =>
  (h.2.2.2.2.2 b₁ ((sees_int hf).1 h1) (sbtw_int.1 h2)).imp (congrArg ip)
    (Or.imp_right dominates_int.2)

theorem ICheck.levelStep {f f' : Fin 9 → ℤ × ℤ} {o : Fin 9 → Fin 9} (h : ICheck f f' o) :
    LevelStep (ipc f) (ipc f') where
  inj := ip_injective.comp fun i j => h.2.1 i j
  block := fun i j l hb => sbtw_int.2 (h.2.2.2.2.2.1 i j l (sbtw_int.1 hb))
  centre := by
    intro c hc
    obtain rfl := h.centre hc
    refine .inr ⟨congrArg ip h.2.2.2.2.1, fun i => ?_⟩
    by_cases hm : f' i = f i
    · left; simp [PerpHop, ipc, hm]
    obtain ⟨b, hb⟩ := (h.2.2.2.2.2.2 i).resolve_left hm
    obtain ⟨l, hl⟩ := hb.1
    exact .inr ⟨not_sees_of_sbtw (s := ipc f) (sbtw_int.2 hl), ip_injective.ne hm, b, hb.2.1,
      congrArg ip hb.2.2.1.2.1, hb.2.2.1.2.2.imp fun _ => sbtw_int.2, hb.perp, hb.near h.inj⟩

/-- The checks for the lengths of the hops of `z`: distances from `z` between `3 * 10^12` and
`25 * 10^12`, areas `0` or at least `10^25`, hop at most `10^7`. -/
def ILen (f f' : Fin 9 → ℤ × ℤ) (z : Fin 9) : Prop :=
  (∀ j, j ≠ z → (3 * 10 ^ 12) ^ 2 ≤ ((f z).1 - (f j).1) ^ 2 + ((f z).2 - (f j).2) ^ 2 ∧
      ((f z).1 - (f j).1) ^ 2 + ((f z).2 - (f j).2) ^ 2 ≤ (25 * 10 ^ 12) ^ 2) ∧
    (∀ i j, ((f i).1 - (f z).1) * ((f j).2 - (f z).2) - ((f i).2 - (f z).2) * ((f j).1 - (f z).1) = 0 ∨
      10 ^ 25 ≤ |((f i).1 - (f z).1) * ((f j).2 - (f z).2) -
        ((f i).2 - (f z).2) * ((f j).1 - (f z).1)|) ∧
    |(f' z).1 - (f z).1| + |(f' z).2 - (f z).2| ≤ 10 ^ 7

instance (f f' : Fin 9 → ℤ × ℤ) (z : Fin 9) : Decidable (ILen f f' z) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem ILen.dist_bounds {f f' : Fin 9 → ℤ × ℤ} {z j : Fin 9} (h : ILen f f' z)
    (hj : ipc f j ≠ ipc f z) : 3 * 10 ^ 12 ≤ dist (ipc f z) (ipc f j) ∧
      dist (ipc f z) (ipc f j) ≤ 25 * 10 ^ 12 := by
  obtain ⟨h1, h2⟩ := h.1 j fun e => hj (by rw [e])
  have e : dist (ipc f z) (ipc f j) ^ 2 =
      ((((f z).1 - (f j).1) ^ 2 + ((f z).2 - (f j).2) ^ 2 : ℤ) : ℝ) := by
    rw [dist_eq_norm, norm_sq_coord]; simp [ipc, ip]
  constructor
  · refine (pow_le_pow_iff_left₀ (by positivity) dist_nonneg two_ne_zero).1 ?_
    rw [e]; exact_mod_cast h1
  · refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [e]; exact_mod_cast h2

theorem ILen.cr_ge {f f' : Fin 9 → ℤ × ℤ} {z : Fin 9} (h : ILen f f' z) (i j : Fin 9)
    (h0 : cr (ipc f z) (ipc f i) (ipc f j) ≠ 0) : 10 ^ 25 ≤ |cr (ipc f z) (ipc f i) (ipc f j)| := by
  have e : cr (ipc f z) (ipc f i) (ipc f j) =
      ((((f i).1 - (f z).1) * ((f j).2 - (f z).2) -
        ((f i).2 - (f z).2) * ((f j).1 - (f z).1) : ℤ) : ℝ) := by
    simp [cr, wedge, ipc, ip]
  rw [e] at h0 ⊢
  exact_mod_cast (h.2.1 i j).resolve_left (by exact_mod_cast h0)

theorem ILen.hop {f f' : Fin 9 → ℤ × ℤ} {z : Fin 9} (h : ILen f f' z) :
    ‖ipc f' z - ipc f z‖ ≤ 10 ^ 7 := by
  have e : ipc f' z - ipc f z =
      !₂[(((f' z).1 - (f z).1 : ℤ) : ℝ), (((f' z).2 - (f z).2 : ℤ) : ℝ)] := by
    ext m; fin_cases m <;> simp [ipc, ip]
  rw [e]
  exact (norm_le_coord _ _).trans (by exact_mod_cast h.2.2)

theorem ILen.short {f f' : Fin 9 → ℤ × ℤ} {z : Fin 9} (h : ILen f f' z) :
    (∀ j, Seen (ipc f) z j → 128 * ‖ipc f' z - ipc f z‖ ≤ dist (ipc f z) (ipc f j)) ∧
      ∀ blk, ShortHidden (ipc f) blk z ‖ipc f' z - ipc f z‖ := by
  have H := h.hop
  have H0 := norm_nonneg (ipc f' z - ipc f z)
  set u := ‖ipc f' z - ipc f z‖
  refine ⟨fun j hj => by linarith [(h.dist_bounds hj.1).1], fun blk => ⟨?_, ?_, ?_⟩⟩
  · intro e e' g he he' hg
    have h1 := mul_le_mul H (h.dist_bounds hg.1).2 dist_nonneg (by positivity)
    have h2 := mul_le_mul (h.dist_bounds he.1).1 (h.dist_bounds he'.1).1 (by positivity) dist_nonneg
    refine le_trans ?_ h2
    linarith
  · intro f₁ g _ hg h0
    have h1 := mul_le_mul H (h.dist_bounds hg.1).2 dist_nonneg (by positivity)
    have h2 := h.cr_ge f₁ g h0
    linarith
  · intro b f₁ e e' g _ hb hf he he' hg h0 _
    have h1 := mul_le_mul H (h.dist_bounds hg.1).2 dist_nonneg (by positivity)
    have h2 := mul_le_mul (h.dist_bounds hb.1).2 (h.dist_bounds hf.1).2 dist_nonneg (by positivity)
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul (h.dist_bounds he.1).1 (h.dist_bounds he'.1).1 (by positivity) dist_nonneg
    have h5 := mul_le_mul h4 (h.cr_ge b f₁ h0) (by positivity) (by positivity)
    refine le_trans ?_ h5
    linarith

/-! ## The counterexample to the implication as it stands -/

/-- The robot on the other side of robot 0. -/
def cexOpp : Fin 9 → Fin 9 := ![0, 2, 1, 4, 3, 6, 5, 8, 7]

/-- The start, in units of `10^-12`: `0`; `±(4,0)`; `z = (10,0)` and `w = -(10 + 2·10^-12, 0)`; `±(7,2)`;
`±(14,4)`. -/
def cexStart : Fin 9 → ℤ × ℤ := ![(0, 0), (4000000000000, 0), (-4000000000000, 0),
  (10000000000000, 0), (-10000000000002, 0), (7000000000000, 2000000000000),
  (-7000000000000, -2000000000000), (14000000000000, 4000000000000),
  (-14000000000000, -4000000000000)]

/-- `z` has hopped by `(2, 3)`, perpendicular to its line to robot 5, and `w` by `(0, -3)`, perpendicular
to its line to robot 2. -/
def cexEnd : Fin 9 → ℤ × ℤ := ![(0, 0), (4000000000000, 0), (-4000000000000, 0),
  (10000000000002, 3), (-10000000000002, -3), (7000000000000, 2000000000000),
  (-7000000000000, -2000000000000), (14000000000000, 4000000000000),
  (-14000000000000, -4000000000000)]

theorem cex_check : ICheck cexStart cexEnd cexOpp := by decide +kernel

theorem cex_len : ∀ i, cexEnd i ≠ cexStart i → ILen cexStart cexEnd i := by decide +kernel

/-- **`LevelStep` does not give `HiddenSafe`, and a length condition alone does not repair it.**  Nine
robots; the two hidden robots 3 and 4 hop at the same time and become opposite.  Both hops satisfy all
length clauses of the bounded rule, with the start as the view and whatever robots show `block`.
Robot 4 hops for robot 2, which does not dominate the block robot 6 that robot 4 sees too: `HiddenHop`
allows this, `DominatorHop` does not. -/
theorem not_hiddenSafe : ∃ s s' : Config 9, LevelStep s s' ∧ ¬ HiddenSafe s s' ∧
    ∀ i, s' i ≠ s i → (∀ j, Seen s i j → 128 * ‖s' i - s i‖ ≤ dist (s i) (s j)) ∧
      ∀ blk, ShortHidden s blk i ‖s' i - s i‖ := by
  have L := cex_check.levelStep
  have refl : ∀ i, ipc cexEnd (cexOpp i) = Equiv.pointReflection (ipc cexEnd 0) (ipc cexEnd i) := by
    have h : ∀ i, (cexEnd (cexOpp i)).1 = -(cexEnd i).1 ∧ (cexEnd (cexOpp i)).2 = -(cexEnd i).2 := by
      decide +kernel
    intro i
    rw [pointReflection_eq]
    have h0 : cexEnd 0 = (0, 0) := rfl
    ext m
    fin_cases m
    · simp [ipc, ip, h0, (h i).1]
    · simp [ipc, ip, h0, (h i).2]
  refine ⟨ipc cexStart, ipc cexEnd, L, fun H => ?_, fun i hi =>
    (cex_len i fun e => hi (congrArg ip e)).short⟩
  have hh : HiddenHop (ipc cexStart) (ipc cexEnd) 0 3 := by
    rcases L.centre 0 cex_check.balanced with h | ⟨-, h⟩
    · refine absurd (sbtw_iff_opp.2 ⟨L.inj.ne (by decide : (3 : Fin 9) ≠ 0), 1, one_pos, ?_⟩)
        (h 3 (cexOpp 3))
      rw [refl, pointReflection_eq]; module
    · refine (h 3).resolve_left fun hp => ?_
      rw [PerpHop, inner_eq_dotc] at hp
      norm_num [dotc, ipc, ip, cexStart, cexEnd] at hp
  have := H 0 3 4 (fun i => ⟨_, refl i⟩) (congrArg ip cex_check.2.2.2.2.1)
    (sbtw_int.2 (by decide +kernel)) (refl 3) (.inl hh)
  have h0 := congrArg (fun p : P => p 0) this
  rw [pointReflection_eq] at h0
  norm_num [ipc, ip, cexStart] at h0

/-- The implication as asked is false. -/
theorem levelStep_not_enough :
    ¬ ∀ (k : ℕ) (s s' : Config k), 2 ≤ k → LevelStep s s' → HiddenSafe s s' := by
  obtain ⟨s, s', h1, h2, -⟩ := not_hiddenSafe
  exact fun H => h2 (H 9 s s' (by norm_num) h1)

/-! ## The bounded rule is not empty: two hidden robots hop at the same time -/

/-- The start of the witness: as `cexStart`, with `w = -(10 + 3·10^-6, 0)`. -/
def witStart : Fin 9 → ℤ × ℤ := ![(0, 0), (4000000000000, 0), (-4000000000000, 0),
  (10000000000000, 0), (-10000003000000, 0), (7000000000000, 2000000000000),
  (-7000000000000, -2000000000000), (14000000000000, 4000000000000),
  (-14000000000000, -4000000000000)]

/-- Both hidden robots have hopped, each perpendicular to its dominator (robots 5 and 6). -/
def witEnd : Fin 9 → ℤ × ℤ := ![(0, 0), (4000000000000, 0), (-4000000000000, 0),
  (10000000000002, 3), (-10000005000000, -3000003), (7000000000000, 2000000000000),
  (-7000000000000, -2000000000000), (14000000000000, 4000000000000),
  (-14000000000000, -4000000000000)]

/-- The positions of the witness. -/
def witPos (t : ℕ) : Config 9 := if t = 0 then ipc witStart else ipc witEnd

theorem wit_check : ICheck witStart witEnd cexOpp := by decide +kernel

theorem wit_len : ∀ i, witEnd i ≠ witStart i → ILen witStart witEnd i := by decide +kernel

theorem wit_best : ∀ i, witEnd i ≠ witStart i → ∃ b, IHop witStart witEnd i b ∧
    ∀ b₁, (∀ l, ¬ IB (witStart i) (witStart l) (witStart b₁)) → b₁ ≠ i →
      IBlock witStart witEnd b₁ → b₁ = b ∨ 0 < idom witStart i b b₁ := by decide +kernel

theorem wit_wait : ∀ i, witEnd i ≠ witStart i → ∀ e, (∀ l, ¬ IB (witStart e) (witStart l) (witStart 0)) →
    witEnd e = witStart e := by decide +kernel

/-- Bounded hops in which nobody moves. -/
theorem boundedHops_still {pos : ℕ → Config k} {a t : ℕ} (h : ∀ u, a ≤ u → u ≤ t → pos u = pos a)
    (hat : a ≤ t) : BoundedHops pos a t fun _ => a where
  path := fun i u h1 h2 => by rw [h u h1 h2]; exact left_mem_segment _ _ _
  time := fun i hm => absurd (by rw [h t hat le_rfl]) hm
  still := fun i u hm => absurd (by rw [h t hat le_rfl]) hm
  short := fun i hm => absurd (by rw [h t hat le_rfl]) hm
  hidden := fun c z _ _ _ hm => absurd (by rw [h t hat le_rfl]) hm

theorem wit_bounded : BoundedHops witPos 0 1 fun _ => 0 where
  path := fun i u h1 h2 => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with rfl | rfl
    · exact left_mem_segment _ _ _
    · exact right_mem_segment _ _ _
  time := fun _ _ => ⟨le_rfl, zero_le_one⟩
  still := fun i u _ _ h => by rw [Nat.le_zero.1 h]
  short := fun i hm => (wit_len i fun e => hm (congrArg ip e)).short.1
  hidden := fun c z hc _ _ hm => by
    obtain rfl := wit_check.centre hc
    have hm' : witEnd z ≠ witStart z := fun e => hm (congrArg ip e)
    have hf := wit_check.inj
    obtain ⟨b, h1, h2⟩ := wit_best z hm'
    refine ⟨fun e _ hs => ?_, fun _ _ _ => rfl, ⟨b, ⟨ip_injective.ne (hf.ne h1.2.1),
      (sees_int hf).2 h1.2.2.2.1⟩, (block_int hf).2 h1.2.2.1, h1.perp, fun b₁ hs hb => ?_,
      h1.near hf⟩, (wit_len z hm').short.2 _⟩
    · exact (congrArg ip (wit_wait z hm' e ((sees_int hf).1 hs))).symm
    · exact (h2 b₁ ((sees_int hf).1 hs.2) (fun e => hs.1 (by rw [e])) ((block_int hf).1 hb)).imp_right
        dominates_int.2

/-- **The hypotheses of `noSteering_of_bounded` can hold with two hidden robots that hop at the same time**
and were not opposite before.  (Positions, not a run of a program.) -/
theorem witness_bounded : Levels witPos id ∧ BoundedLevels witPos id ∧
    HiddenHop (witPos 0) (witPos 1) 0 3 ∧ HiddenHop (witPos 0) (witPos 1) 0 4 ∧
    ¬ HalfTurnAbout (witPos 0) 0 := by
  have h1 : ∀ t, t ≠ 0 → witPos t = witPos 1 := fun t ht => by simp [witPos, ht]
  have L : LevelStep (witPos 0) (witPos 1) := wit_check.levelStep
  have hid : ∀ z, witEnd z ≠ witStart z → HiddenHop (witPos 0) (witPos 1) 0 z := by
    intro z hm
    obtain ⟨b, hb, -⟩ := wit_best z hm
    obtain ⟨l, hl⟩ := hb.1
    have hs : ¬ SeesOpaque (witPos 0) z 0 := not_sees_of_sbtw (s := ipc witStart) (sbtw_int.2 hl)
    exact (wit_bounded.hidden 0 z wit_check.balanced (congrArg ip wit_check.2.2.2.2.1) hs
      (ip_injective.ne hm)).hiddenHop hs (ip_injective.ne hm)
  refine ⟨⟨rfl, fun t => ⟨t, le_rfl, Nat.le_succ t⟩, fun h => Nat.le_succ h, ?_, ?_⟩, ?_,
    hid 3 (by decide +kernel), hid 4 (by decide +kernel), ?_⟩
  · intro h t (h2 : h ≤ t) (h3 : t ≤ h + 1)
    show LevelStep (witPos h) (witPos t)
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h3 with rfl | rfl
      · exact levelStep_refl (ip_injective.comp wit_check.inj)
      · exact L
    · rw [h1 h h0.ne', h1 t (h0.trans_le h2).ne']; exact levelStep_refl L.inj
  · intro h u t c (h2 : h ≤ u) (h3 : u ≤ t) (h4 : t ≤ h + 1) _ (h5 : witPos t c = witPos h c)
    show witPos u c = witPos h c
    rcases Nat.lt_or_ge h u with h6 | h6
    · rw [show u = t by omega, h5]
    · rw [show u = h by omega]
  · intro h t (h2 : h ≤ t) (h3 : t ≤ h + 1)
    show ∃ τ, BoundedHops witPos h t τ
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h3 with rfl | rfl
      · exact ⟨_, boundedHops_still (fun u _ hu => by rw [Nat.le_zero.1 hu]) le_rfl⟩
      · exact ⟨_, wit_bounded⟩
    · exact ⟨_, boundedHops_still (fun u hu _ => by
        rw [h1 h h0.ne', h1 u (h0.trans_le hu).ne']) h2⟩
  · intro hs
    obtain ⟨j, hj⟩ := hs 3
    have h : ∀ j, (witStart j).1 ≠ -10000000000000 := by decide +kernel
    have h0 := congrArg (fun p : P => p 0) hj
    rw [pointReflection_eq] at h0
    have : ((witStart j).1 : ℝ) = -10000000000000 := by
      simpa [witPos, ipc, ip, witStart] using h0
    exact h j (by exact_mod_cast this)

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenPair
