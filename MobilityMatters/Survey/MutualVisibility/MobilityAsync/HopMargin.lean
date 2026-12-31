module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop

@[expose] public section

/-!
# The margin of rule T: the errors of two different lines add up to 64 small steps

Hub task 6984, for the hop rule of `RepairedHop.lean` (task 6971).  Source of the row:
[Pramanick2026Mutual], publisher PDF, pp. 470-486; Theorem 1, p. 486.  **Rule T is our own rule, not
the printed algorithm of [Pramanick2026Mutual]**; the statement here is plane geometry about that rule,
it is not in the paper, and no survey row is booked.

## Proof

All points are taken relative to the robot `p`.  Let `c = t b` be a centre with seen partners up to the
error `ε`, `c' = t' b'` a centre with possible partners up to `ε'`, on different lines through `p`, and
`T = 2 (c' - c)`.  Let `K` be a lower bound of all altitudes of the view, and suppose `2 (ε + ε') < K`.
From a seen robot `v` go to the seen partner about `c`, from there to the possible partner `x` about `c'`,
and from `x` to the seen robot `l x` on the way, `0 < l ≤ 1`.  Then `x = v + T + e` with `|e| ≤ ε + ε'`.
Start with `v = b'` and keep: `v` is on the side of `b'` towards `T`, and `T` is farther than `ε + ε'` from
the line `p v` (`chain_step`).
* The direction turns strictly towards `T`, because `T` is far from the line `p v` and `e` is short.
* It does not come near the direction of `T`: then `v = x - T - e` would be within `2 (ε + ε')` of the line
  `p x`, but this distance is an altitude of the view.
* It does not jump over the direction of `T`: then an altitude of `p`, `v`, `l x` would be at most `ε + ε'`.
So the chain never ends and never returns, but the view is finite.

The proof uses only the altitudes of triples that contain `p`, and `σ ≤ 1`.  It gives 64 small steps
(`margin_double`); `MarginStmt` asks for 32.

## Status

| source | Lean name | status |
|---|---|---|
| own, a chain that jumps over `T` forces a short altitude | `jump_altitude` | PROVED |
| own, one step of the chain | `chain_step` | PROVED |
| own, the chain contradicts finiteness | `no_two_centres` | PROVED |
| own, at least 64 small steps | `margin_double` | PROVED |
| own, `MarginStmt` of `RepairedHop.lean` | `margin` | PROVED (no hypothesis) |
| own, small displacements keep a line trusted | `trusted_of_small_error` | PROVED (`trusted_of_margin` without its hypothesis `MarginStmt`) |
| p. 486 Theorem 1, the survey row | none | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedProgram

noncomputable section

open Classical

/-! ## The signed area with a chosen orientation -/

/-- The signed area of `u` and `v`, for the orientation `s = 1` or `s = -1`. -/
def br (s : ℝ) (u v : P) : ℝ := s * wedge u v

theorem abs_br_le {s : ℝ} (hs : |s| = 1) (u v : P) : |br s u v| ≤ ‖u‖ * ‖v‖ := by
  rw [br, abs_mul, hs, one_mul]; exact abs_wedge_le u v

theorem br_smul_right (s l : ℝ) (u v : P) : br s u (l • v) = l * br s u v := by
  simp [br, wedge]; ring

theorem br_smul_left (s l : ℝ) (u v : P) : br s (l • u) v = l * br s u v := by
  simp [br, wedge]; ring

/-- The three-term relation of signed areas. -/
theorem br_three (s : ℝ) (a b u v : P) :
    br s u v * br s a b = br s u b * br s a v - br s a u * br s v b := by
  simp [br, wedge]; ring

/-- A vector in the basis of two others. -/
theorem br_basis (s : ℝ) (v x T : P) : br s v x • T = br s v T • x - br s x T • v := by
  ext i; fin_cases i <;> simp [br, wedge] <;> ring

/-! ## The chain -/

/-- **No jump.**  If `v` and `x = v + T + e` lie on different sides of the direction `T`, with the area of
`T` and `e` at most `|T| η`, then a common lower bound `K` of the two altitudes is at most `η`. -/
theorem jump_altitude {s K η : ℝ} {v x T e : P} (hxv : x = v + T + e)
    (hTe : |br s T e| ≤ ‖T‖ * η) (hvT : 0 < br s v T) (hxT : br s x T < 0) (hvx : 0 < br s v x)
    (hx0 : 0 < ‖x‖) (hKv : K * ‖v‖ ≤ br s v x) (hKx : K * ‖x‖ ≤ br s v x) : K ≤ η := by
  have hTn : 0 < ‖T‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h] at hvT; simp [br, wedge] at hvT
  have h6 : br s v T - br s x T ≤ ‖T‖ * η := by
    have e5 : br s v T - br s x T = br s T e := by rw [hxv]; simp [br, wedge]; ring
    rw [e5]; exact (abs_le.1 hTe).2
  have h7 : br s v x * ‖T‖ ≤ br s v T * ‖x‖ + -br s x T * ‖v‖ := by
    have h8 := congrArg norm (br_basis s v x T)
    rw [norm_smul, Real.norm_of_nonneg hvx.le] at h8
    rw [h8]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hvT.le, Real.norm_of_nonpos hxT.le]
  have hM : ∀ M : ℝ, ‖x‖ ≤ M → ‖v‖ ≤ M → K * M ≤ br s v x → K ≤ η := by
    intro M hxM hvM hKM
    have hM0 : 0 < M := hx0.trans_le hxM
    have a1 := mul_le_mul_of_nonneg_left hxM hvT.le
    have a2 := mul_le_mul_of_nonneg_left hvM (neg_nonneg.2 hxT.le)
    have a3 := mul_le_mul_of_nonneg_right h6 hM0.le
    have a4 := mul_le_mul_of_nonneg_right hKM hTn.le
    refine le_of_mul_le_mul_right ?_ (mul_pos hM0 hTn)
    linarith
  rcases le_total ‖x‖ ‖v‖ with h | h
  · exact hM _ h le_rfl hKv
  · exact hM _ le_rfl h hKx

/-- **One step of the chain.**  `V` is the view relative to the robot, `K` bounds its altitudes, and
`T = 2 (t' B' - t B)`.  From a seen `v` on the side of `B'` towards `T`, with `T` farther than `ε + ε'` from
the line of `v`, the two half-turns lead to such a robot again, strictly nearer to the direction of `T`. -/
theorem chain_step {V : Finset P} {B B' : P} {s t t' K ε ε' : ℝ} (hs : |s| = 1)
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hη : 2 * (ε + ε') < K)
    (hV : ∀ u ∈ V, ∀ v ∈ V, br s u v ≠ 0 → K * ‖v‖ ≤ |br s u v|)
    (hB : B ∈ V) (hB' : B' ∈ V) (ht : 1 ≤ t) (ht' : 1 ≤ t') (h0 : 0 < br s B B')
    (hS : ∀ z ∈ V, br s B z ≠ 0 → ∃ w ∈ V, ‖w - ((2 * t) • B - z)‖ ≤ ε)
    (hP : ∀ z ∈ V, br s B' z ≠ 0 → ∃ (l : ℝ) (x : P), 0 < l ∧ l ≤ 1 ∧ l • x ∈ V ∧
      ‖x - ((2 * t') • B' - z)‖ ≤ ε')
    {v : P} (hv : v ∈ V) (h1 : 0 ≤ br s B' v)
    (h2 : (ε + ε') * ‖v‖ < br s v ((2 * t') • B' - (2 * t) • B)) :
    ∃ v' ∈ V, 0 ≤ br s B' v' ∧ (ε + ε') * ‖v'‖ < br s v' ((2 * t') • B' - (2 * t) • B) ∧
      0 < br s v v' := by
  set T : P := (2 * t') • B' - (2 * t) • B with hT
  have hη0 : 0 ≤ ε + ε' := add_nonneg hε hε'
  have hvT : 0 < br s v T := lt_of_le_of_lt (mul_nonneg hη0 (norm_nonneg v)) h2
  have hBT : br s B T = 2 * t' * br s B B' := by rw [hT]; simp [br, wedge]; ring
  have hB'T : br s B' T = 2 * t * br s B B' := by rw [hT]; simp [br, wedge]; ring
  have hsw : br s B' B = -br s B B' := by simp [br, wedge]; ring
  have hB'T0 : 0 < br s B' T := by rw [hB'T]; positivity
  have hBT0 : 0 < br s B T := by rw [hBT]; positivity
  have hKB : K * ‖B'‖ ≤ br s B B' := by
    have := hV B hB B' hB' h0.ne'
    rwa [abs_of_pos h0] at this
  have hKB2 : 2 * (K * ‖B'‖) ≤ 2 * t * br s B B' := by nlinarith
  have hB'0 : 0 < ‖B'‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h] at h0; simp [br, wedge] at h0
  -- `v` is off the line of `B`
  have hBv : br s B v ≠ 0 := by
    have h3 := br_three s B' T B v
    rw [hsw] at h3
    intro h; rw [h] at h3
    nlinarith [mul_pos h0 hvT, mul_nonneg hBT0.le h1]
  obtain ⟨w, hw, hwe⟩ := hS v hv hBv
  set e₁ : P := w - ((2 * t) • B - v) with he₁
  -- its partner is off the line of `B'`
  have hB'w : br s B' w ≠ 0 := by
    have e : br s B' w = -(2 * t * br s B B') - br s B' v + br s B' e₁ := by
      rw [he₁]; simp [br, wedge]; ring
    have h3 := (abs_le.1 (abs_br_le hs B' e₁)).2
    have h4 : ‖B'‖ * ‖e₁‖ ≤ ‖B'‖ * ε := mul_le_mul_of_nonneg_left hwe hB'0.le
    rw [e]
    have : 0 < ‖B'‖ * (2 * K - ε) := mul_pos hB'0 (by linarith)
    apply ne_of_lt; nlinarith
  obtain ⟨l, x, hl, hl1, hx, hxe⟩ := hP w hw hB'w
  set e₂ : P := x - ((2 * t') • B' - w) with he₂
  set e : P := e₂ - e₁ with he
  have hxv : x = v + T + e := by rw [he, he₂, he₁, hT]; abel
  have hen : ‖e‖ ≤ ε + ε' := (norm_sub_le _ _).trans (by linarith)
  have key : ∀ u : P, |br s u e| ≤ ‖u‖ * (ε + ε') := fun u =>
    (abs_br_le hs u e).trans (mul_le_mul_of_nonneg_left hen (norm_nonneg u))
  have evx : br s v x = br s v T + br s v e := by rw [hxv]; simp [br, wedge]; ring
  have hvx : 0 < br s v x := by
    have := (abs_le.1 (key v)).1
    rw [evx]; linarith [mul_comm ‖v‖ (ε + ε')]
  have hvx' : 0 < br s v (l • x) := by rw [br_smul_right]; exact mul_pos hl hvx
  have hx0 : 0 < ‖x‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h] at hvx; simp [br, wedge] at hvx
  have hKx : K * ‖x‖ ≤ br s v x := by
    have := hV v hv _ hx hvx'.ne'
    rw [abs_of_pos hvx', br_smul_right, norm_smul, Real.norm_of_nonneg hl.le] at this
    exact le_of_mul_le_mul_left (by linarith) hl
  have hxT : (ε + ε') * ‖x‖ < br s x T := by
    by_contra hc
    replace hc := not_lt.1 hc
    rcases le_or_gt (-((ε + ε') * ‖x‖)) (br s x T) with hc' | hc'
    · -- `x` near the direction of `T`
      have e3 : br s v x = br s x T + br s x e := by rw [hxv]; simp [br, wedge]; ring
      have h3 := (abs_le.1 (key x)).2
      nlinarith
    · -- `x` beyond the direction of `T`
      have hxT0 : br s x T < 0 := by nlinarith [mul_nonneg hη0 hx0.le]
      have hKv : K * ‖v‖ ≤ br s v x := by
        have e4 : br s (l • x) v = -(l * br s v x) := by simp [br, wedge]; ring
        have h5 := hV _ hx v hv (by rw [e4]; exact neg_ne_zero.2 (mul_pos hl hvx).ne')
        rw [e4, abs_neg, abs_of_pos (mul_pos hl hvx)] at h5
        nlinarith
      have := jump_altitude hxv (key T) hvT hxT0 hvx hx0 hKv hKx
      linarith
  refine ⟨_, hx, ?_, ?_, hvx'⟩
  · rw [br_smul_right]
    refine mul_nonneg hl.le ?_
    have e6 : br s B' x = br s B' v + br s B' T + br s B' e := by
      rw [hxv]; simp [br, wedge]; ring
    have h3 := (abs_le.1 (key B')).1
    rw [e6, hB'T]
    have : 0 < ‖B'‖ * (2 * K - (ε + ε')) := mul_pos hB'0 (by linarith)
    linarith
  · rw [br_smul_left, norm_smul, Real.norm_of_nonneg hl.le]
    have := mul_lt_mul_of_pos_left hxT hl
    linarith

/-- **No two centres.**  In a finite view with altitudes at least `K`, a centre with seen partners up to
`ε` and a centre with possible partners up to `ε'` on different lines need `K ≤ 2 (ε + ε')`. -/
theorem no_two_centres {V : Finset P} {B B' : P} {s t t' K ε ε' : ℝ} (hs : |s| = 1)
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hV : ∀ u ∈ V, ∀ v ∈ V, br s u v ≠ 0 → K * ‖v‖ ≤ |br s u v|)
    (hB : B ∈ V) (hB' : B' ∈ V) (ht : 1 ≤ t) (ht' : 1 ≤ t') (h0 : 0 < br s B B')
    (hS : ∀ z ∈ V, br s B z ≠ 0 → ∃ w ∈ V, ‖w - ((2 * t) • B - z)‖ ≤ ε)
    (hP : ∀ z ∈ V, br s B' z ≠ 0 → ∃ (l : ℝ) (x : P), 0 < l ∧ l ≤ 1 ∧ l • x ∈ V ∧
      ‖x - ((2 * t') • B' - z)‖ ≤ ε') : K ≤ 2 * (ε + ε') := by
  by_contra hη
  replace hη := not_le.1 hη
  set T : P := (2 * t') • B' - (2 * t) • B with hT
  have hη0 : 0 ≤ ε + ε' := add_nonneg hε hε'
  have hB'T : br s B' T = 2 * t * br s B B' := by rw [hT]; simp [br, wedge]; ring
  have hB'T0 : 0 < br s B' T := by rw [hB'T]; positivity
  have hB'0 : 0 < ‖B'‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h] at h0; simp [br, wedge] at h0
  let S := V.filter fun v => 0 ≤ br s B' v ∧ (ε + ε') * ‖v‖ < br s v T
  have hne : S.Nonempty := by
    refine ⟨B', Finset.mem_filter.2 ⟨hB', by simp [br, wedge, mul_comm], ?_⟩⟩
    have := hV B hB B' hB' h0.ne'
    rw [abs_of_pos h0] at this
    have h3 : 0 < ‖B'‖ * (K - (ε + ε')) := mul_pos hB'0 (by linarith)
    rw [hB'T]; nlinarith
  obtain ⟨v, hv, hmax⟩ := S.exists_max_image (fun v => br s B' v / br s v T) hne
  obtain ⟨hv, h1, h2⟩ := Finset.mem_filter.1 hv
  obtain ⟨v', hv', h1', h2', h3⟩ :=
    chain_step hs hε hε' hη hV hB hB' ht ht' h0 hS hP hv h1 h2
  have h4 := hmax v' (Finset.mem_filter.2 ⟨hv', h1', h2'⟩)
  have p1 : 0 < br s v T := lt_of_le_of_lt (mul_nonneg hη0 (norm_nonneg v)) h2
  have p2 : 0 < br s v' T := lt_of_le_of_lt (mul_nonneg hη0 (norm_nonneg v')) h2'
  rw [div_le_div_iff₀ p2 p1] at h4
  have h5 := br_three s B' T v v'
  nlinarith [mul_pos h3 hB'T0]

/-! ## The margin -/

/-- Where a robot may stand, a seen robot stands on the way there, not farther than that place. -/
theorem mayStand_scale_le {p x : P} {O : HView} (h : MayStand p O x) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ p + l • (x - p) ∈ pts O := by
  rcases h with h | ⟨b, hb, -, hs⟩
  · exact ⟨1, one_pos, le_rfl, by simpa using h⟩
  · rw [openSegment_eq_image'] at hs
    obtain ⟨l, hl, rfl⟩ := hs
    exact ⟨l, hl.1, hl.2.le, hb⟩

/-- **The margin with the constant 64.**  On two different lines the error with seen partners and the
error with possible partners add up to at least 64 small steps. -/
theorem margin_double {p : P} {O : HView} {b b' : P} {ε ε' δ : ℝ} (hp : p ∈ pts O) (hb : b ∈ pts O)
    (hbp : b ≠ p) (hb' : b' ∈ pts O) (hD : cr p b b' ≠ 0) (hδ : SmallStepT p O δ)
    (h : SeenCentre p O b ε) (h' : PossCentre p O b' ε') : 64 * δ ≤ ε + ε' := by
  obtain ⟨n, σ, ⟨hn, hc⟩, -, hA⟩ := hδ
  obtain ⟨hε, t, ht, hS⟩ := h
  obtain ⟨hε', t', ht', hP⟩ := h'
  have hσ : σ ≤ 1 := by
    have h1 := hc b hb hbp
    have h2 := abs_wedge_le n (b - p)
    rw [hn, one_mul, ← dist_eq_norm, dist_comm] at h2
    have h3 : 0 < dist p b := dist_pos.2 hbp.symm
    nlinarith
  obtain ⟨s, hs, h0⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 < br s (b - p) (b' - p) := by
    rcases lt_or_gt_of_ne hD with h | h
    · exact ⟨-1, by simp, by unfold br; unfold cr at h; linarith⟩
    · exact ⟨1, by simp, by unfold br; unfold cr at h; linarith⟩
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have opp : ∀ (a w z : P) (r : ℝ),
      dist w (oppAt p a r z) = ‖(w - p) - ((2 * r) • (a - p) - (z - p))‖ := by
    intro a w z r
    rw [dist_eq_norm]; congr 1; unfold oppAt; module
  have hK := no_two_centres (V := (pts O).image fun z => z - p) (B := b - p) (B' := b' - p)
    (s := s) (t := t) (t' := t') (K := 128 * δ) (ε := ε) (ε' := ε') hs hε hε' ?_
    (Finset.mem_image_of_mem _ hb) (Finset.mem_image_of_mem _ hb') ht ht' h0 ?_ ?_
  · linarith
  · intro u hu v hv huv
    obtain ⟨u, hu', rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 hv
    have e : cr p v u = -wedge (u - p) (v - p) := by simp [cr, wedge]; ring
    have h1 := hA p hp v hv' u hu' (by
      rw [e]; intro h; exact huv (by rw [br, neg_eq_zero.1 h, mul_zero]))
    rw [e, abs_neg, dist_comm, dist_eq_norm] at h1
    rw [br, abs_mul, hs, one_mul]
    nlinarith [abs_nonneg (wedge (u - p) (v - p))]
  · intro z hz hne
    obtain ⟨z, hz', rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨w, hw, -, hd⟩ := hS z hz' fun h => hne (by unfold cr at h; rw [br, h, mul_zero])
    exact ⟨w - p, Finset.mem_image_of_mem _ hw, by rwa [← opp]⟩
  · intro z hz hne
    obtain ⟨z, hz', rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨x, hx, -, hd⟩ := hP z hz' fun h => hne (by unfold cr at h; rw [br, h, mul_zero])
    obtain ⟨l, hl, hl1, hm⟩ := mayStand_scale_le hx
    exact ⟨l, x - p, hl, hl1, Finset.mem_image.2 ⟨_, hm, by abel⟩, by rwa [← opp]⟩

/-- **The margin holds.** -/
theorem margin : MarginStmt := by
  intro p O b b' ε ε' δ hp hb hbp hb' _ hD hδ h h'
  have := margin_double hp hb hbp hb' hD hδ h h'
  linarith [h.1, h'.1]

/-- A line whose seen partners are out of place by at most six small steps is trusted, with no open
hypothesis. -/
theorem trusted_of_small_error {p b : P} {O : HView} {δ : ℝ} (hp : p ∈ pts O) (hb : b ∈ pts O)
    (hbp : b ≠ p) (hδ : SmallStepT p O δ) (h : SeenCentre p O b (6 * δ)) : TrustedLine p O b :=
  trusted_of_margin margin hp hb hbp hδ h

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop
