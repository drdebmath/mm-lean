module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleDesign

@[expose] public section

/-!
# A level with stable hops makes no new opposite pair

Hub task 7120, obligation C of `HiddenRuleDesign.lean` (#7069).  Source of the survey row: [Pramanick2026Mutual],
publisher PDF, pp. 470-486; Theorem 1, p. 486; mobility faults at any time, pp. 472, 474.  **The program of
#7069 is our own; the printed algorithm of [Pramanick2026Mutual] is not treated here.  No survey row is booked.**

**The premise is false.**  `StableSafeStmt` has `HiddenViewStmt` (B) as a premise, and #7119 found a
counterexample to B with 17 robots (a hidden robot whose view has a rotation by 120 degrees).  So `StableSafeStmt`
alone would say nothing.  **Here its conclusion is proved without B** (`pairsFrom_of_stableLevel`), and
`StableSafeStmt` follows at once; its premise is not used.

**Why B is not needed.**  The proof needs only that the view of `z` has no mirror whose normal is the line from
`z` to the balanced robot `c` (`not_mirrorNormal`).  This half of B is true, also if `z` sees `c`.  A view with a rotation does no
harm: a `StableHop` has a positive length, so its margin is positive, and `StableRule.clear` holds for every view.

**The proof.**  Let `S i` be the sum of the vectors from `c` to `i` and to its partner.  Take the pair `z`, `w` with
the longest `S`, and suppose it is not `0`.
1. *Nobody of the pair hops*: both moves are perpendicular to the line, so `S = 0`.
2. *`z` hops, `w` stands still*: the hop is parallel to `S`, against `clear`.
3. *`z` hops, `w` sees `c` and moves perpendicular to its line* (`no_mixed`): `z` does not see `c`, so a robot `b` hides it; `w` sees `c`, so the
   partner of `b` is farther from `c` than `w`.  Then the `S` of `b` is longer than that of `z`.
4. *Both hop* (`no_two_hops`): turn the team by the half-turn about `c` and exchange the partners.  Every robot is then displaced by at most the
   length of `S`, so the two views are a `Twin`, and `stable_pair` applies.

**Search before the proof** (exact fractions, `ownscratch/lane2/7120/search.py`; evidence, not part of the proof): 83,051 configurations with a balanced
robot, 176,380 hidden robots, 12 directions for each: no view with the mirror, no closed pair.  Without the clause `stable`
24,931 longest pairs can be closed, so the clause is needed for this argument.  Control: under the first version of `StableLevel`, in which a
hidden robot may move perpendicular to its line to `c`, the counterexample of #7069 is found again.

## Status

| source | Lean name | status |
|---|---|---|
| own, second half of B: no mirror with normal `z c` | `not_mirrorNormal` | PROVED (hypotheses: distinct points, not on one line, `c` balanced, `z` is not `c`) |
| own, C without the premise B | `pairsFrom_of_stableLevel` | PROVED (hypotheses: at least 3 robots, distinct points, not on one line, `StableLevel`, the half-turn at the end) |
| own, C as named in #7069 | `stableSafeStmt` | PROVED; its premise `HiddenViewStmt` is not used (and is false by #7119) |
| own, no live pair is steered, without B and C | `noLiveSteering_of_stableLevels` | PROVED (hypotheses: `StableLevels` and off the line from `T₀` on, no steering up to `T₀`) |
| p. 486 Theorem 1, the row | none here | STATED ONLY (`row_of_stmts` still has B and D to H as hypotheses) |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleDesign

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop (Sim dirOf lin_sub)
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced
  (Balanced NoNewBlock PerpHop PairsFrom balanced_of_halfTurn sbtw_iff_opp)

noncomputable section

open Classical

section Safe

variable {k : ℕ}

/-! ## Plane geometry -/

/-- Two vectors that are perpendicular to the same vector are parallel. -/
theorem wedge_zero_of_perp {w x y : P} (hw : w ≠ 0) (hx : inner ℝ w x = 0) (hy : inner ℝ w y = 0) :
    wedge x y = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hx hy
  by_contra h
  refine hw ?_
  ext i
  fin_cases i
  · refine (mul_eq_zero.1 (?_ : w 0 * wedge x y = 0)).resolve_right h
    simp only [wedge]; linear_combination y 1 * hx - x 1 * hy
  · refine (mul_eq_zero.1 (?_ : w 1 * wedge x y = 0)).resolve_right h
    simp only [wedge]; linear_combination x 0 * hy - y 0 * hx

/-- A vector parallel to a unit vector is a multiple of it. -/
theorem eq_smul_of_wedge {v e : P} (hv : ‖v‖ = 1) (h : wedge v e = 0) :
    e = (v 0 * e 0 + v 1 * e 1) • v := by
  have h1 := norm_sq_coord v
  rw [hv] at h1
  simp only [wedge] at h
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
    linear_combination e 0 * h1 - v 1 * h
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
    linear_combination e 1 * h1 + v 0 * h

/-- In the direction of every robot a robot is seen, at most as far (`exists_front` with a factor). -/
theorem front_ray {s : Config k} (hs : Function.Injective s) {i j : Fin k} (hj : j ≠ i) :
    ∃ m, m ≠ i ∧ SeesOpaque s i m ∧ ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ s m - s i = r • (s j - s i) := by
  obtain ⟨m, hm, hv, e, hl⟩ := exists_front hs hj
  have pj : 0 < ‖s j - s i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hs.ne hj))
  have pm : 0 < ‖s m - s i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hs.ne hm))
  refine ⟨m, hm, hv, ‖s m - s i‖ / ‖s j - s i‖, div_pos pm pj, (div_le_one pj).2 hl, ?_⟩
  calc s m - s i = ‖s m - s i‖ • dn (s m - s i) := (norm_smul_dn _).symm
    _ = _ := by rw [e, dn, smul_smul, div_eq_mul_inv]

theorem mem_hview {s : Config k} {z : Fin k} {p : P} :
    p ∈ (hview s z).2 ↔ ∃ j, j ≠ z ∧ SeesOpaque s z j ∧ s j = p := by
  simp [hview, and_assoc]

/-! ## The view of a robot has no mirror with normal towards a balanced robot -/

/-- **The second half of `HiddenViewStmt`**: no view has a mirror whose normal is the line to a balanced robot `c`.  Take
a seen robot off this line at the least angle to it, on the side away from `c` (it or its image).  Its partner behind `c` is at a smaller angle, and
a robot is seen in that direction. -/
theorem not_mirrorNormal {s : Config k} {c z : Fin k} (hs : Function.Injective s) (hN : NonLinear s)
    (hb : Balanced s c) (hz : c ≠ z) : ¬ MirrorNormal (hview s z) (s c - s z) := by
  rintro ⟨g, r, hg, hx, hv, w, hw, hgw⟩
  obtain ⟨σ, hσ⟩ := hb
  have he : s c - s z ≠ 0 := sub_ne_zero.2 (hs.ne hz)
  have hr : r = 1 := by
    have h1 := hg.norm_lin w
    rw [hgw] at h1
    have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
    nlinarith
  subst hr
  have gz : g (s z) = s z := congrArg Prod.fst hx
  have gV : ∀ p ∈ (hview s z).2, g p ∈ (hview s z).2 := fun p hp => by
    have h1 : (hview s z).2.image g = (hview s z).2 := congrArg Prod.snd hx
    rw [← h1]; exact Finset.mem_image_of_mem _ hp
  have ew : inner ℝ w (s c - s z) = 0 := by
    have h1 := hg.inner_lin w (s c - s z)
    rw [hgw, hv, inner_neg_right] at h1
    linarith
  obtain ⟨A, hA⟩ : ∃ A : P → ℝ, ∀ p, A p = inner ℝ (s c - s z) (p - s z) := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : P → ℝ, ∀ p, B p = inner ℝ w (p - s z) := ⟨_, fun _ => rfl⟩
  have lin : ∀ p, g p - s z = g.linear (p - s z) := fun p => by rw [lin_sub, gz]
  have gA : ∀ p, A (g p) = -A p := fun p => by
    have h1 := hg.inner_lin (s c - s z) (p - s z)
    rw [hv, inner_neg_left, ← lin] at h1
    rw [hA, hA]; linarith
  have gB : ∀ p, B (g p) = B p := fun p => by
    have h1 := hg.inner_lin w (p - s z)
    rw [hgw, ← lin] at h1
    rw [hB, hB]; linarith
  have off : ((hview s z).2.filter fun p => B p ≠ 0).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h0
    have h1 : ∀ j, inner ℝ w (s j - s z) = 0 := fun j => by
      by_cases hj : j = z
      · rw [hj, sub_self, inner_zero_right]
      · obtain ⟨m, hm, hvm, q, hq, -, e⟩ := front_ray hs hj
        have h2 := not_not.1 (h0 (mem_hview.2 ⟨m, hm, hvm, rfl⟩))
        rw [hB, e, inner_smul_right] at h2
        exact (mul_eq_zero.1 h2).resolve_left hq.ne'
    obtain ⟨a, b, d, hne⟩ := hN
    have h2 : ∀ i j, inner ℝ w (s i - s j) = 0 := fun i j => by
      rw [show s i - s j = (s i - s z) - (s j - s z) by abel, inner_sub_right, h1, h1, sub_zero]
    exact hne (wedge_zero_of_perp hw (h2 _ _) (h2 _ _))
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ (fun p => |A p| / |B p|) off
  obtain ⟨p, hp, hBp, hAp, hmax⟩ : ∃ p ∈ (hview s z).2, B p ≠ 0 ∧ A p ≤ 0 ∧
      ∀ q ∈ (hview s z).2, B q ≠ 0 → |A q| / |B q| ≤ |A p| / |B p| := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    rcases le_total (A p) 0 with h | h
    · exact ⟨p, h1, h2, h, fun q hq hq' => hmax q (Finset.mem_filter.2 ⟨hq, hq'⟩)⟩
    · refine ⟨g p, gV p h1, by rwa [gB], by rw [gA]; linarith, fun q hq hq' => ?_⟩
      rw [gA, gB, abs_neg]
      exact hmax q (Finset.mem_filter.2 ⟨hq, hq'⟩)
  obtain ⟨i, hi, -, rfl⟩ := mem_hview.1 hp
  have hic : i ≠ c := fun e => hBp (by rw [e, hB, ew])
  obtain ⟨-, t, ht, e⟩ := sbtw_iff_opp.1 (hσ i hic)
  have e1 : s (σ i) - s z = (1 + t) • (s c - s z) - t • (s i - s z) := by
    rw [← sub_add_sub_cancel (s (σ i)) (s c) (s z), e]; module
  have hE : 0 < inner ℝ (s c - s z) (s c - s z) := real_inner_self_pos.2 he
  have Al : A (s (σ i)) = (1 + t) * inner ℝ (s c - s z) (s c - s z) - t * A (s i) := by
    rw [hA, hA, e1, inner_sub_right, inner_smul_right, inner_smul_right]
  have Bl : B (s (σ i)) = -(t * B (s i)) := by
    rw [hB, hB, e1, inner_sub_right, inner_smul_right, inner_smul_right, ew]; ring
  have hlz : σ i ≠ z := fun h => by
    have h1 : B (s (σ i)) = 0 := by rw [h, hB, sub_self, inner_zero_right]
    rw [Bl, neg_eq_zero] at h1
    exact (mul_ne_zero ht.ne' hBp) h1
  obtain ⟨m, hm, hvm, q, hq, -, e2⟩ := front_ray hs hlz
  have Am : A (s m) = q * A (s (σ i)) := by rw [hA, hA, e2, inner_smul_right]
  have Bm : B (s m) = q * B (s (σ i)) := by rw [hB, hB, e2, inner_smul_right]
  have pB : 0 < |B (s i)| := abs_pos.2 hBp
  have aB : |B (s m)| = q * (t * |B (s i)|) := by
    rw [Bm, Bl, abs_mul, abs_neg, abs_mul, abs_of_pos hq, abs_of_pos ht]
  have pBm : 0 < |B (s m)| := by rw [aB]; positivity
  have h1 := hmax _ (mem_hview.2 ⟨m, hm, hvm, rfl⟩) (abs_pos.1 pBm)
  have pA : 0 < A (s (σ i)) := by rw [Al]; nlinarith
  rw [div_le_div_iff₀ pBm pB, aB, Am, abs_mul, abs_of_pos hq, abs_of_pos pA, abs_of_nonpos hAp] at h1
  have h2 : A (s (σ i)) ≤ t * -A (s i) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hq pB)
    calc _ = q * A (s (σ i)) * |B (s i)| := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  rw [Al] at h2
  nlinarith

/-! ## Facts on one hop -/

/-- The line of a stable rule keeps clear of the direction towards a balanced robot. -/
theorem clear_centre (ρ : StableRule) {s : Config k} {c z : Fin k} (hs : Function.Injective s)
    (hN : NonLinear s) (hb : Balanced s c) (hz : c ≠ z) {v : P} (hv : v ∈ ρ.line (hview s z)) (q : ℝ) :
    ρ.margin (hview s z) * ‖q • (s c - s z)‖ ≤ |wedge v (q • (s c - s z))| := by
  obtain ⟨m, hm, hvm, r, hr, -, e⟩ := front_ray hs hz
  have h1 : ρ.margin (hview s z) * ‖s c - s z‖ ≤ |wedge v (s c - s z)| := by
    rcases ρ.clear _ v hv (s m) (mem_hview.2 ⟨m, hm, hvm, rfl⟩) with h | ⟨h, h'⟩
    · change _ * dist (s m) (s z) ≤ |wedge v (s m - s z)| at h
      rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hr.le, wedge_smul_right, abs_mul,
        abs_of_pos hr] at h
      refine le_of_mul_le_mul_left ?_ hr
      linarith
    · change wedge v (s m - s z) = 0 at h
      rw [e, wedge_smul_right] at h
      have h2 := eq_smul_of_wedge (ρ.unit _ v hv) ((mul_eq_zero.1 h).resolve_left hr.ne')
      obtain ⟨g, a, h3, h4, h5, h6⟩ := h'
      refine absurd ⟨g, a, h3, h4, ?_, h6⟩ (not_mirrorNormal hs hN hb hz)
      rw [h2, map_smul, h5, smul_neg]
  rw [norm_smul, Real.norm_eq_abs, wedge_smul_right, abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg q)]

/-- The margin of a robot that made a stable hop is positive. -/
theorem margin_pos_of_hop (ρ : StableRule) {x : HObs} {δ d : ℝ} (hδ : 0 < δ)
    (h : 128 * δ ≤ ρ.margin x ^ 2 * d) : 0 < ρ.margin x := by
  refine (ρ.margin_mem x).1.lt_of_ne fun e => ?_
  rw [← e] at h
  norm_num at h
  linarith

/-- The view does not depend on the names of the robots. -/
theorem hview_perm (s : Config k) (σ : Equiv.Perm (Fin k)) (z : Fin k) :
    hview (fun i => s (σ i)) z = hview s (σ z) := by
  refine Prod.ext rfl (Finset.ext fun p => ?_)
  have key : ∀ j, SeesOpaque (fun i => s (σ i)) z j ↔ SeesOpaque s (σ z) (σ j) := fun j => by
    constructor
    · intro h l h1 h2
      have := h (σ.symm l) (fun e => h1 (by rw [← e, σ.apply_symm_apply]))
        (fun e => h2 (by rw [← e, σ.apply_symm_apply]))
      simpa using this
    · exact fun h l h1 h2 => h (σ l) (σ.injective.ne h1) (σ.injective.ne h2)
  rw [mem_hview, mem_hview]
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨σ j, σ.injective.ne h1, (key j).1 h2, h3⟩
  · rintro ⟨j, h1, h2, h3⟩
    refine ⟨σ.symm j, fun e => h1 (by rw [← e, σ.apply_symm_apply]), (key _).2 ?_, ?_⟩
    · rwa [σ.apply_symm_apply]
    · simpa using h3

/-- The sum of the vectors from `c` to `i` and to its partner. -/
def gap (s : Config k) (σ : Equiv.Perm (Fin k)) (c i : Fin k) : P := (s i - s c) + (s (σ i) - s c)

/-! ## The longest gap is not closed -/

/-- **A hidden robot that hops and a partner that sees the centre and moves perpendicular to its line do not close the longest gap.**
The robot that hides `c` from `z` has a partner behind `w`, so its gap would be longer. -/
theorem no_mixed (ρ : StableRule) {s s' : Config k} {c z : Fin k} {σ : Equiv.Perm (Fin k)}
    (hs : Function.Injective s) (hσc : σ c = c) (hσ : ∀ i, i ≠ c → Sbtw ℝ (s i) (s c) (s (σ i)))
    (hzc : z ≠ c) (hmax : ∀ i, ‖gap s σ c i‖ ≤ ‖gap s σ c z‖)
    (hcl : (s' z - s z) + (s' (σ z) - s (σ z)) = -gap s σ c z)
    (h1 : StableHop ρ s s' c z) (h2 : SeesOpaque s (σ z) c) (h3 : PerpHop s s' c (σ z)) : False := by
  obtain ⟨hns, v, hv, δ, hδ, e, hl⟩ := h1
  obtain ⟨b, hbz, hvb, r, hr, hr1, eb⟩ := front_ray hs hzc.symm
  have hbc : b ≠ c := fun h => hns (h ▸ hvb)
  have hr1 : r < 1 := hr1.lt_of_ne fun h => hbc (hs (by
    rw [h, one_smul] at eb; exact sub_left_injective eb))
  obtain ⟨x, hx⟩ : ∃ x, x = s z - s c := ⟨_, rfl⟩
  have xne : x ≠ 0 := by rw [hx]; exact sub_ne_zero.2 (hs.ne hzc)
  have xpos : 0 < ‖x‖ := norm_pos_iff.2 xne
  have eb' : s b - s c = (1 - r) • x := by
    rw [← sub_add_sub_cancel (s b) (s z) (s c), eb, hx]; module
  obtain ⟨-, t, ht, et⟩ := sbtw_iff_opp.1 (hσ z hzc)
  obtain ⟨-, t', ht', et'⟩ := sbtw_iff_opp.1 (hσ b hbc)
  rw [← hx] at et
  rw [eb', smul_smul] at et'
  -- the partner of `b` is behind the partner of `z`
  have hbeh : t ≤ t' * (1 - r) := by
    by_contra hlt
    rw [not_le] at hlt
    refine h2 (σ b) (σ.injective.ne hbz) (fun h => hbc (σ.injective (h.trans hσc.symm))) ?_
    rw [openSegment_eq_image_lineMap]
    have p1 : 0 < t' * (1 - r) := mul_pos ht' (by linarith)
    refine ⟨1 - t' * (1 - r) / t, ⟨?_, ?_⟩, ?_⟩
    · rw [sub_pos, div_lt_one ht]; exact hlt
    · have := div_pos p1 ht; linarith
    · have e3 : s (σ z) = s c - t • x := by rw [← sub_add_cancel (s (σ z)) (s c), et]; abel
      have e4 : s (σ b) = s c - (t' * (1 - r)) • x := by
        rw [← sub_add_cancel (s (σ b)) (s c), et']; abel
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, e3, e4]
      have e5 : t' * (1 - r) = t' * (1 - r) / t * t := by field_simp
      generalize t' * (1 - r) / t = u at e5 ⊢
      rw [e5]; module
  have gz : gap s σ c z = (1 - t) • x := by rw [gap, et, ← hx]; module
  have gb : gap s σ c b = ((1 - r) - t' * (1 - r)) • x := by rw [gap, et', eb']; module
  have hm := hmax b
  rw [gz, gb, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hm
  have hm := le_of_mul_le_mul_right hm xpos
  -- the length of the hop bounds the gap of `z`
  have hperp : inner ℝ (s' (σ z) - s (σ z)) x = 0 := by
    have h4 : inner ℝ (s' (σ z) - s (σ z)) (s (σ z) - s c) = 0 := h3
    rw [et, inner_neg_right, inner_smul_right, neg_eq_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left ht.ne'
  have h5 : δ * inner ℝ v x = -((1 - t) * ‖x‖ ^ 2) := by
    have h6 := congrArg (fun y => inner ℝ y x) hcl
    simp only [inner_add_left, hperp, add_zero, gz, inner_neg_left] at h6
    rw [e, add_sub_cancel_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq] at h6
    simpa using h6
  have h7 : |1 - t| * ‖x‖ ≤ δ := by
    have h8 : |inner ℝ v x| ≤ ‖x‖ := by
      simpa [ρ.unit _ v hv] using abs_real_inner_le_norm v x
    have h9 : |1 - t| * ‖x‖ ^ 2 = δ * |inner ℝ v x| := by
      have := congrArg abs h5
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hδ, abs_of_nonneg (sq_nonneg ‖x‖)] at this
      exact this.symm
    refine le_of_mul_le_mul_right ?_ xpos
    nlinarith [mul_le_mul_of_nonneg_left h8 hδ.le]
  have h10 : 128 * δ ≤ r * ‖x‖ := by
    refine (hl b hbz).trans ?_
    have h11 : dist (s z) (s b) = r * ‖x‖ := by
      rw [dist_comm, dist_eq_norm, eb, norm_smul, Real.norm_of_nonneg hr.le, hx, norm_sub_rev]
    rw [h11]
    obtain ⟨m0, m1⟩ := ρ.margin_mem (hview s z)
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ m0 m1)
  have h12 : 128 * |1 - t| ≤ r := by
    refine le_of_mul_le_mul_right ?_ xpos
    linarith
  have h13 := neg_abs_le ((1 - r) - t' * (1 - r))
  have h14 := le_abs_self (1 - t)
  linarith

/-- **Two hidden robots that hop do not close the longest gap**: `stable_pair` for the view of `z` and the view of its partner, turned by the
half-turn about `c`. -/
theorem no_two_hops (ρ : StableRule) {s s' : Config k} {c z : Fin k} {σ : Equiv.Perm (Fin k)}
    (hs : Function.Injective s) (hN : NonLinear s) (hb : Balanced s c)
    (hσc : σ c = c) (hσσ : ∀ i, σ (σ i) = i) (hzc : z ≠ c)
    (hpar : ∀ i, i ≠ c → ∃ q : ℝ, gap s σ c i = q • (s c - s i))
    (hmax : ∀ i, ‖gap s σ c i‖ ≤ ‖gap s σ c z‖) (h0 : gap s σ c z ≠ 0)
    (hcl : (s' z - s z) + (s' (σ z) - s (σ z)) = -gap s σ c z)
    (h1 : StableHop ρ s s' c z) (h2 : StableHop ρ s s' c (σ z)) : False := by
  obtain ⟨-, v, hv, δ, hδ, e, hl⟩ := h1
  obtain ⟨-, v', hv', δ', hδ', e', hl'⟩ := h2
  have hwc : σ z ≠ c := fun h => hzc (σ.injective (h.trans hσc.symm))
  have hm := margin_pos_of_hop ρ hδ (hl c hzc.symm)
  have hm' := margin_pos_of_hop ρ hδ' (hl' c hwc.symm)
  have m1 := (ρ.margin_mem (hview s z)).2
  have m1' := (ρ.margin_mem (hview s (σ z))).2
  rw [e, e', add_sub_cancel_left, add_sub_cancel_left] at hcl
  have hS : 0 < ‖gap s σ c z‖ := norm_pos_iff.2 h0
  obtain ⟨l, hl0, hmin⟩ := (Finset.univ.filter fun l => l ≠ z).exists_min_image
    (fun l => dist (s z) (s l)) ⟨c, by simp [hzc.symm]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl0 hmin
  have hd : 0 < dist (s z) (s l) := dist_pos.2 (hs.ne hl0.symm)
  -- the turned team
  have hg : Sim (AffineEquiv.pointReflection ℝ (s c)) 1 :=
    ⟨one_pos, fun x y => by
      rw [one_mul, AffineEquiv.pointReflection_apply, AffineEquiv.pointReflection_apply]
      simp [dist_eq_norm, norm_sub_rev]⟩
  have hgl : ∀ u, (AffineEquiv.pointReflection ℝ (s c)).linear u = -u := fun u => by
    have h3 := lin_sub (AffineEquiv.pointReflection ℝ (s c)) u 0
    rw [sub_zero] at h3
    rw [h3, AffineEquiv.pointReflection_apply, AffineEquiv.pointReflection_apply]
    simp
  have hview' : hview (fun i => AffineEquiv.pointReflection ℝ (s c) (s (σ i))) z =
      hact (AffineEquiv.pointReflection ℝ (s c)) (hview s (σ z)) := by
    rw [hview_act (AffineEquiv.pointReflection ℝ (s c)) (fun i => s (σ i)) z, hview_perm]
  obtain ⟨hmg, hln⟩ := ρ.equiv _ _ (hview s (σ z)) hg
  have hln := hln v' hv'
  rw [dirOf, hgl, inv_one, one_smul] at hln
  have tw : Twin (‖gap s σ c z‖ / dist (s z) (s l)) (hview s z)
      (hact (AffineEquiv.pointReflection ℝ (s c)) (hview s (σ z))) := by
    refine ⟨by positivity, k, s, _, z, hs,
      (AffineEquiv.pointReflection ℝ (s c)).injective.comp (hs.comp σ.injective),
      fun j i hi => ?_, rfl, hview'.symm⟩
    have h3 : dist (s j) (AffineEquiv.pointReflection ℝ (s c) (s (σ j))) = ‖gap s σ c j‖ := by
      rw [dist_eq_norm, AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, gap]
      congr 1; abel
    simp only [Function.comp_apply]
    rw [h3]
    calc ‖gap s σ c j‖ ≤ ‖gap s σ c z‖ := hmax j
      _ = ‖gap s σ c z‖ / dist (s z) (s l) * dist (s z) (s l) := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmin i hi) (by positivity)
  have st := ρ.stable _ _ _ tw v hv _ hln
  rw [hmg] at st
  have st : min (ρ.margin (hview s z)) (ρ.margin (hview s (σ z))) * |wedge v v'| ≤
      ‖gap s σ c z‖ / dist (s z) (s l) := by
    have h3 : wedge v (-v') = -wedge v v' := by simp [wedge]; ring
    rwa [h3, abs_neg] at st
  have gsym : gap s σ c (σ z) = gap s σ c z := by rw [gap, gap, hσσ, add_comm]
  have cv : ρ.margin (hview s z) * ‖gap s σ c z‖ ≤ |wedge v (gap s σ c z)| := by
    obtain ⟨q, hq⟩ := hpar z hzc
    rw [hq]; exact clear_centre ρ hs hN hb hzc.symm hv q
  have cw : ρ.margin (hview s (σ z)) * ‖gap s σ c z‖ ≤ |wedge v' (gap s σ c z)| := by
    obtain ⟨q, hq⟩ := hpar (σ z) hwc
    rw [← gsym, hq]; exact clear_centre ρ hs hN hb hwc.symm hv' q
  -- the lengths
  have l1 := hl l hl0
  have l2 := hl' (σ l) (σ.injective.ne hl0)
  have hSle : ‖gap s σ c z‖ ≤ δ + δ' := by
    rw [← norm_neg, ← hcl]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, ρ.unit _ v hv, ρ.unit _ v' hv', Real.norm_of_nonneg hδ.le,
      Real.norm_of_nonneg hδ'.le, mul_one, mul_one]
  have hdist : dist (s (σ z)) (s (σ l)) ≤ dist (s z) (s l) + 2 * (δ + δ') := by
    rw [dist_eq_norm, dist_eq_norm, show s (σ z) - s (σ l) =
      (gap s σ c z - gap s σ c l) - (s z - s l) by simp only [gap]; abel]
    have h3 := norm_sub_le (gap s σ c z - gap s σ c l) (s z - s l)
    have h4 := norm_sub_le (gap s σ c z) (gap s σ c l)
    have h5 := hmax l
    linarith
  have q1 : ρ.margin (hview s z) ^ 2 ≤ 1 := pow_le_one₀ hm.le m1
  have q2 : ρ.margin (hview s (σ z)) ^ 2 ≤ 1 := pow_le_one₀ hm'.le m1'
  have q0 : 0 ≤ ρ.margin (hview s (σ z)) ^ 2 := sq_nonneg _
  have k1 : 128 * δ ≤ dist (s z) (s l) := l1.trans (mul_le_of_le_one_left hd.le q1)
  have k2 := mul_le_mul_of_nonneg_left hdist q0
  have k3 := mul_le_mul_of_nonneg_left k1 q0
  have k4 := mul_le_mul_of_nonneg_right q2 hδ'.le
  exact stable_pair hS hm hm' hδ.le hδ'.le hd (by linarith) (by nlinarith) cv cw st hcl

/-! ## C, without B -/

/-- **A level makes no new opposite pair.**  If the team is symmetric about `c` at some moment of a level that obeys
`StableLevel`, then every pair that is opposite then was opposite at the beginning of the level.  `HiddenViewStmt` is not
needed. -/
theorem pairsFrom_of_stableLevel (ρ : StableRule) {s s' : Config k} {c : Fin k} (hk : 3 ≤ k)
    (hs : Function.Injective s) (hN : NonLinear s) (H : StableLevel ρ s s')
    (h : HalfTurnAbout s' c) : PairsFrom s s' c := by
  obtain ⟨hbal, hc⟩ := H.fix (by omega) h
  obtain ⟨σ, hσ, hb⟩ := balanced_of_halfTurn H.inj H.block h
  have hσc : σ c = c := H.inj (by rw [hσ, pointReflection_eq]; abel)
  have hσσ : ∀ i, σ (σ i) = i := fun i => H.inj (by
    rw [hσ, hσ, pointReflection_eq, pointReflection_eq]; abel)
  have hop : ∀ i, s' i = s i ∨ (SeesOpaque s i c ∧ PerpHop s s' c i) ∨ StableHop ρ s s' c i := by
    rcases H.centre c hbal with h1 | h1
    · have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 (by omega)
      obtain ⟨i, hi⟩ := exists_ne c
      refine absurd (sbtw_iff_opp.2 ⟨H.inj.ne hi, 1, one_pos, ?_⟩) (h1 i (σ i))
      rw [hσ, pointReflection_eq]; module
    · exact h1.2
  have hcl : ∀ i, (s' i - s i) + (s' (σ i) - s (σ i)) = -gap s σ c i := fun i => by
    rw [hσ, pointReflection_eq, hc, gap]; abel
  have hpar : ∀ i, i ≠ c → ∃ q : ℝ, gap s σ c i = q • (s c - s i) := fun i hi => by
    obtain ⟨-, t, -, e⟩ := sbtw_iff_opp.1 (hb i hi)
    exact ⟨t - 1, by rw [gap, e]; module⟩
  suffices h0 : ∀ i, gap s σ c i = 0 by
    intro i j e
    have hj : j = σ i := H.inj (by rw [e, hσ])
    have h1 := h0 i
    rw [hj, pointReflection_eq, ← sub_eq_zero, ← h1, gap]; abel
  have : Nonempty (Fin k) := ⟨c⟩
  obtain ⟨z, hmax⟩ := Finite.exists_max fun i => ‖gap s σ c i‖
  by_contra hne
  have h0 : gap s σ c z ≠ 0 := fun h0 => hne fun i => by
    have := hmax i
    rw [h0, norm_zero] at this
    exact norm_le_zero_iff.1 this
  have hzc : z ≠ c := fun e => h0 (by rw [e, gap, hσc, sub_self, add_zero])
  have hwc : σ z ≠ c := fun h => hzc (σ.injective (h.trans hσc.symm))
  have gsym : gap s σ c (σ z) = gap s σ c z := by rw [gap, gap, hσσ, add_comm]
  -- one robot hops, the other one does not
  have one : ∀ z, z ≠ c → gap s σ c z ≠ 0 → (∀ i, ‖gap s σ c i‖ ≤ ‖gap s σ c z‖) →
      StableHop ρ s s' c z →
      (s' (σ z) = s (σ z) ∨ (SeesOpaque s (σ z) c ∧ PerpHop s s' c (σ z))) → False := by
    rintro z hzc h0 hmax h1 (h2 | ⟨h2, h3⟩)
    · obtain ⟨-, v, hv, δ, hδ, e, hl⟩ := h1
      have hm := margin_pos_of_hop ρ hδ (hl c hzc.symm)
      have h3 := hcl z
      rw [h2, sub_self, add_zero, e, add_sub_cancel_left] at h3
      obtain ⟨q, hq⟩ := hpar z hzc
      have h4 := clear_centre ρ hs hN hbal hzc.symm hv q
      have h5 : gap s σ c z = (-δ) • v := by rw [neg_smul, h3, neg_neg]
      have h6 : wedge v (gap s σ c z) = 0 := by rw [h5]; simp [wedge]; ring
      rw [← hq, h6, abs_zero] at h4
      have := mul_pos hm (norm_pos_iff.2 h0)
      linarith
    · exact no_mixed ρ hs hσc hb hzc hmax (hcl z) h1 h2 h3
  have soft : ∀ i, (s' i = s i ∨ (SeesOpaque s i c ∧ PerpHop s s' c i)) → PerpHop s s' c i := by
    rintro i (h1 | h1)
    · simp [PerpHop, h1]
    · exact h1.2
  rcases or_assoc.2 (hop z) with h1 | h1 <;> rcases or_assoc.2 (hop (σ z)) with h2 | h2
  · refine h0 ?_
    have h3 := SteeringForced.perp_pair hc (hb z hzc) (soft _ h1) (soft _ h2) (hσ z)
    rw [gap, h3, pointReflection_eq]; abel
  · refine one (σ z) hwc (by rwa [gsym]) (by rwa [gsym]) h2 ?_
    rwa [hσσ]
  · exact one z hzc h0 hmax h1 h2
  · exact no_two_hops ρ hs hN hbal hσc hσσ hzc hpar hmax h0 (hcl z) h1 h2

/-- **C, `StableSafeStmt`**, as named in #7069.  The premise `HiddenViewStmt` is false (#7119) and **not used**: see
`pairsFrom_of_stableLevel`. -/
theorem stableSafeStmt : StableSafeStmt :=
  fun _ ρ _ _ _ _ hk hs hN H h => pairsFrom_of_stableLevel ρ hk hs hN H h

/-- **No live pair is ever steered**: `noLiveSteering_of_levels` without its hypotheses `HiddenViewStmt` and `StableSafeStmt`. -/
theorem noLiveSteering_of_stableLevels {alg : PlaneAlgo axes_mobility_async k} (hk : 3 ≤ k)
    {ρ : StableRule} {r : PlaneMobilityRun axes_mobility_async alg} {T₀ : ℕ} {T : ℕ → ℕ}
    (H : StableLevels ρ r.posAt T₀ T) (hN : ∀ t ≥ T₀, NonLinear (r.posAt t))
    (h0 : ∀ t ≤ T₀, NoLiveSteering r t) (t : ℕ) : NoLiveSteering r t := by
  obtain ⟨hT0, hcov, hT, hL, hR⟩ := H
  have ge : ∀ h, T₀ ≤ T h := fun h => hT0.ge.trans (monotone_nat_of_le_succ hT (Nat.zero_le h))
  have step : ∀ h t, T h ≤ t → t ≤ T (h + 1) → NoLiveSteering r (T h) → NoLiveSteering r t := by
    intro h t h1 h2 ih c a b hac ha hb hs e
    have L := hL h t h1 h2
    obtain ⟨hbal, hfix⟩ := L.fix (by omega) hs
    have hp := pairsFrom_of_stableLevel ρ hk (hL h _ le_rfl (hT h)).inj (hN _ (ge h)) L hs
    obtain ⟨g1, g2, g3⟩ := ih c a b hac ha hb (hp.halfTurn hs) (hp a b e)
    refine ⟨fun u hu => ?_, g2, g3⟩
    rcases le_total u (T h) with h3 | h3
    · exact g1 u h3
    · exact (hR h u t c h3 hu h2 hbal hfix).trans (g1 _ le_rfl)
  have base : ∀ h, NoLiveSteering r (T h) := fun h => by
    induction h with
    | zero => rw [hT0]; exact h0 _ le_rfl
    | succ h ih => exact step h _ (hT h) le_rfl ih
  rcases le_total t T₀ with h | h
  · exact h0 t h
  · obtain ⟨n, h1, h2⟩ := hcov t h
    exact step n t h1 h2 (base n)

end Safe

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleDesign
