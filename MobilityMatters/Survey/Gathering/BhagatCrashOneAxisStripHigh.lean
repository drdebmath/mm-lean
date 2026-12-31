module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbMono
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHold
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopFlush

@[expose] public section

/-!
# `GatheringObstructed`: strip of the climb, case 2 (heights approach `ℓ`; the Zeno case)

Hub task #1231 piece (#1294), [Bhagat2016Faulttolerant] (papers/Bhagat2016Faulttolerant.pdf) Algorithm GatheringObstructed p.58-59, Lemma 7 and Theorem 3 p.60-61.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] Theorem 3 p.60-61: the correct robots below the line `ℓ` cannot climb towards `ℓ` for ever without reaching it | `strip_high` | PROVED (over the ASYNC event runs, under the hypotheses of `BhagatCrashOneAxisClimbStrip.strip`) |

Proof (a slope invariant, not the paper's height argument, which does not exclude Zeno behaviour):
once the points of the line `ℓ` are fixed (`Λ`, its extreme abscissae are the *corners*), call a
point `z` below `ℓ` **good** when `σ₀ · |z₀ - c| ≤ ℓ - z₁` for some corner `c`, with `σ₀ > 0` chosen
from the finitely many positions, targets and snapshot points at one time `t2`.  A move towards
the nearer corner keeps every point of its path good (`sh_toward`), copies of good points are
good, and a move towards a point of a robot below `ℓ` never goes above the highest robot below
`ℓ`.  Hence every robot at the top of the robots below `ℓ` is good from `t2` on (`hInv`).  A
good robot at height `> ℓ - ε` is within distance `< 1` of its nearer corner, so a *Compute*
from the top of a late snapshot sends it to the line `ℓ` (`hlate`, minimum step `1`), which a
robot below `ℓ` for ever cannot reach; without such a *Compute* the heights below `ℓ` stay
under their maximum at one time (`hcap`), against `hhigh`.  The hypotheses `hgap`, `hlo`, `hbox`,
`hstuck` are not needed.

`strip_high` is the second case of the strip lemma — the correct robots below the line `ℓ` approach
it while a correct robot stays below it for ever.  Self-contained sketch (hub #1647), to be read
before the lemma is cited in prose:

* Claim.  Top `g` fixed (`htop`), a line `ℓ ≤ g 1` of crashed points fixed from `T₂` on (`hfrz`),
  every correct robot once below `ℓ` staying below it (`hstay`), and `hhigh` (after every time, for
  every `m < ℓ`, some correct robot is strictly between `m` and `ℓ`): `False` — the heights below
  `ℓ` cannot approach `ℓ` for ever, so a Zeno run is impossible.
* Scaffolding.  Heights are monotone (`climb_mono`, `hmono`); after `TL` the finite set `Λ` of
  points at height `ℓ` is fixed (`hRsub`, `hposc`), and `IsCorner` picks out its extreme abscissae.
* Destinations (`hdest`).  From a snapshot taken after `TL`, a point `p` below `ℓ` either sends its
  robot to a seen point strictly above it and still below `ℓ` (`sh_dest_up`), or — with nothing seen
  between `p` and `ℓ` — to the *nearer corner* `!₂[c, ℓ]` of `Λ` (`sh_dest_top`).
* The monovariant.  The positions, targets and seen points at one time `t2` are finitely many
  (`Z`), so the slope `σ₀ = min { (ℓ - z 1) / (|z 0 - c₀| + 1) : z ∈ Z }` is positive (`hσ0`).  A
  point `z` below `ℓ` is *good* when `σ₀ * |z 0 - c| ≤ ℓ - z 1` for some corner `c` of `Λ`.
* The invariant (`hInv`, induction from `t2`).  A move towards a corner keeps a good point good
  (`sh_toward`); a whole segment between good points is good (`sh_seg_c`: on it the gap `ℓ - z 1`
  and the distance `|z 0 - c|` shrink by the same factor `1 - β`); a move to a point below `ℓ`
  stays below `ℓ` (`sh_below_strict`).  So every correct robot below `ℓ`, with its targets and seen
  points, is good, or `Cap`ped (no higher than another correct robot below `ℓ`).
* The minimum step.  A good point with `ℓ - z 1 < ε = σ₀ / (2 * (σ₀ + 1))` is at distance `< 1`
  from its nearer corner (`sh_dist_le` and the slope bound), and a non-rigid `stopPoint` with step
  `1` reaches that corner exactly (`stopPoint_reaches_or_far`); a *Compute* from such a point lands
  on the line `ℓ` (`hlate`), where `hstay` says the robot can never be.  This is where a geometric
  series would sum the shrinking gaps: one uniform slope replaces the sum, and the minimum step `1`
  closes the argument.
* The cap.  A late *Compute* below `ℓ` then needs a seen point strictly between its own height and
  `ℓ`, and its target is no higher than another correct robot below `ℓ` at that time
  (`cm_seg_height`); hence all heights below `ℓ` stay under one maximum `mstar` (`hcap`), which
  `hhigh` contradicts at a later time `t6`.

Where this goes beyond the paper.  [Bhagat2016Faulttolerant] Lemma 6 (p.60) argues only from the
first robot of the topmost line that moves upward: "Now consider the possible scenarios when, for
the first time, at least one robot on the topmost horizontal line ... starts moving in upward
direction along a non-horizontal side of Δ. Then at any time t > t′, L1(Ct) contains one or two
robot positions ... Therefore, all robots on L1(Ct) lie on non-horizontal sides of Δ, ∀t ≥ t′."
Theorem 3 (p.60-61) dismisses the case in which no robot reaches the peak with "After all other
robots complete their current motion, they simply move to the unique topmost point", and closes
with "Arguing in lines similar to GatheringFull, we can show that the time for gathering is
finite."  Neither passage excludes infinitely many moves whose heights approach `ℓ` from below
without reaching it, and the paper exhibits no monovariant; `strip_high` supplies that step for the
ASYNC event model (under the hypotheses listed above, which include the fixed line `ℓ` and `hhigh`),
so it is an addition to the paper, not a restatement of it.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisStripHigh
open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

theorem sh_coord (a b : ℝ) (p q : P) (i : Fin 2) : (a • p + b • q) i = a * p i + b * q i := by
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem sh_up_strict {p q z : P} (hz : z ∈ segment ℝ p q) (hpq : p 1 < q 1) (hzp : z ≠ p) :
    p 1 < z 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [sh_coord]
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · exfalso; apply hzp
    have ha1 : a = 1 := by linarith
    rw [← hb0, ha1, zero_smul, one_smul, add_zero]
  · have : a = 1 - b := by linarith
    subst this; nlinarith

theorem sh_below_strict {p q z : P} (hz : z ∈ segment ℝ p q) (hpq : p 1 < q 1) (hzq : z ≠ q) :
    z 1 < q 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [sh_coord]
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · exfalso; apply hzq
    have hb1 : b = 1 := by linarith
    rw [← ha0, hb1, zero_smul, one_smul, zero_add]
  · have : b = 1 - a := by linarith
    subst this; nlinarith

theorem sh_toward {σ ℓ c : ℝ} (_hσ : 0 ≤ σ) {p z : P} (hp : σ * |p 0 - c| ≤ ℓ - p 1)
    (hz : z ∈ segment ℝ p (!₂[c, ℓ] : P)) : σ * |z 0 - c| ≤ ℓ - z 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [sh_coord, sh_coord, bc_vec0, bc_vec1]
  have e0 : a * p 0 + b * c - c = a * (p 0 - c) := by
    have : b = 1 - a := by linarith
    subst this; ring
  have e1 : ℓ - (a * p 1 + b * ℓ) = a * (ℓ - p 1) := by
    have : b = 1 - a := by linarith
    subst this; ring
  rw [e0, e1, abs_mul, abs_of_nonneg ha]
  nlinarith [abs_nonneg (p 0 - c)]

theorem sh_seg_c {σ ℓ c : ℝ} (hσ : 0 ≤ σ) {p y z : P} (hp : σ * |p 0 - c| ≤ ℓ - p 1)
    (hy : σ * |y 0 - c| ≤ ℓ - y 1) (hz : z ∈ segment ℝ p y) : σ * |z 0 - c| ≤ ℓ - z 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [sh_coord, sh_coord]
  have e0 : a * p 0 + b * y 0 - c = a * (p 0 - c) + b * (y 0 - c) := by
    have : b = 1 - a := by linarith
    subst this; ring
  have e1 : ℓ - (a * p 1 + b * y 1) = a * (ℓ - p 1) + b * (ℓ - y 1) := by
    have : b = 1 - a := by linarith
    subst this; ring
  rw [e0, e1]
  have h1 : |a * (p 0 - c) + b * (y 0 - c)| ≤ a * |p 0 - c| + b * |y 0 - c| := by
    calc _ ≤ |a * (p 0 - c)| + |b * (y 0 - c)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hy hb]

theorem sh_dist_le (p q : P) : dist p q ≤ |p 0 - q 0| + |p 1 - q 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  have h : |p 0 - q 0| ^ 2 + |p 1 - q 1| ^ 2 ≤ (|p 0 - q 0| + |p 1 - q 1|) ^ 2 := by
    nlinarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]
  calc _ ≤ √((|p 0 - q 0| + |p 1 - q 1|) ^ 2) := Real.sqrt_le_sqrt h
    _ = _ := Real.sqrt_sq (by positivity)

/-- The destination with a seen point strictly North: a seen point strictly above `p`, not above
any seen point strictly above `p`. -/
theorem sh_dest_up (b : Bool) (p : P) (S : Finset P) (h : (upPts p S).Nonempty) :
    bdestB b p S ∈ S ∧ p 1 < (bdestB b p S) 1 ∧ ∀ x ∈ S, p 1 < x 1 → (bdestB b p S) 1 ≤ x 1 := by
  have hLn : ((upPts p S).filter
      (fun x => x 1 = (upPts p S).inf' h (fun x => x 1))).Nonempty := by
    obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' h (fun x => x 1)
    exact Finset.filter_nonempty_iff.2 ⟨i, hi, hfi.symm⟩
  have hv : bdestB b p S = !₂[if |((upPts p S).filter
      (fun x => x 1 = (upPts p S).inf' h (fun x => x 1))).inf' hLn (fun x => x 0) - p 0| <
        |((upPts p S).filter
      (fun x => x 1 = (upPts p S).inf' h (fun x => x 1))).sup' hLn (fun x => x 0) - p 0| ∨
        (|((upPts p S).filter
      (fun x => x 1 = (upPts p S).inf' h (fun x => x 1))).inf' hLn (fun x => x 0) - p 0| =
        |((upPts p S).filter
      (fun x => x 1 = (upPts p S).inf' h (fun x => x 1))).sup' hLn (fun x => x 0) - p 0| ∧ b = true)
      then ((upPts p S).filter
      (fun x => x 1 = (upPts p S).inf' h (fun x => x 1))).inf' hLn (fun x => x 0)
      else ((upPts p S).filter
      (fun x => x 1 = (upPts p S).inf' h (fun x => x 1))).sup' hLn (fun x => x 0),
      (upPts p S).inf' h (fun x => x 1)] := by
    rw [bdestB, dite_eq_left h]
    dsimp only
    rw [dite_eq_left hLn]
  have hmem : bdestB b p S ∈ S := by
    rcases MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopFlush.bdest_up_mem b p S h with h1 | h1
    · exfalso
      have h2 : (bdestB b p S) 1 = (upPts p S).inf' h (fun x => x 1) := by rw [hv, bc_vec1]
      rw [h1] at h2
      have h3 : p 1 < (upPts p S).inf' h (fun x => x 1) :=
        (Finset.lt_inf'_iff _).2 fun x hx => (Finset.mem_filter.1 hx).2
      linarith
    · exact h1
  refine ⟨hmem, ?_, ?_⟩
  · rw [hv, bc_vec1]
    exact (Finset.lt_inf'_iff _).2 fun x hx => (Finset.mem_filter.1 hx).2
  · intro x hx hpx
    rw [hv, bc_vec1]
    exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨hx, hpx⟩)

/-- A corner of a finite set of points: an abscissa of one of them, extreme on one side. -/
def IsCorner (Λ : Finset P) (c : ℝ) : Prop :=
  (∃ x ∈ Λ, x 0 = c) ∧ ((∀ x ∈ Λ, c ≤ x 0) ∨ (∀ x ∈ Λ, x 0 ≤ c))

/-- **The destination with nothing seen strictly between `p` and the line `ℓ`**: the nearer
corner of the seen points of the line `ℓ`. -/
theorem sh_dest_top (b : Bool) (p : P) (S : Finset P) (ℓ : ℝ) (hp : p 1 < ℓ)
    (hℓ : ∃ x ∈ S, x 1 = ℓ) (hno : ∀ x ∈ S, p 1 < x 1 → ℓ ≤ x 1) :
    ∃ c, IsCorner (S.filter (fun x => x 1 = ℓ)) c ∧
      (∀ c', IsCorner (S.filter (fun x => x 1 = ℓ)) c' → |c - p 0| ≤ |c' - p 0|) ∧
      bdestB b p S = !₂[c, ℓ] := by
  obtain ⟨x₀, hx₀, hx₀ℓ⟩ := hℓ
  have h : (upPts p S).Nonempty := ⟨x₀, Finset.mem_filter.2 ⟨hx₀, by linarith⟩⟩
  have hL : (upPts p S).inf' h (fun x => x 1) = ℓ := by
    apply le_antisymm
    · rw [← hx₀ℓ]; exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨hx₀, by linarith⟩)
    · exact Finset.le_inf' _ _ fun x hx => hno x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
  have hLeq : (upPts p S).filter (fun x => x 1 = (upPts p S).inf' h (fun x => x 1)) =
      S.filter (fun x => x 1 = ℓ) := by
    rw [hL]; ext x
    simp only [upPts, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
  have hLn : ((upPts p S).filter
      (fun x => x 1 = (upPts p S).inf' h (fun x => x 1))).Nonempty := by
    rw [hLeq]; exact ⟨x₀, Finset.mem_filter.2 ⟨hx₀, hx₀ℓ⟩⟩
  generalize hmx : ((upPts p S).filter
      (fun x => x 1 = (upPts p S).inf' h (fun x => x 1))).inf' hLn (fun x => x 0) = mx
  generalize hMx : ((upPts p S).filter
      (fun x => x 1 = (upPts p S).inf' h (fun x => x 1))).sup' hLn (fun x => x 0) = Mx
  have hcm : IsCorner (S.filter (fun x => x 1 = ℓ)) mx := by
    obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hLn (fun x => x 0)
    rw [hmx] at hfi
    rw [hLeq] at hi
    refine ⟨⟨i, hi, hfi.symm⟩, Or.inl fun x hx => ?_⟩
    rw [← hmx]; exact Finset.inf'_le _ (by rw [hLeq]; exact hx)
  have hcM : IsCorner (S.filter (fun x => x 1 = ℓ)) Mx := by
    obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' hLn (fun x => x 0)
    rw [hMx] at hfi
    rw [hLeq] at hi
    refine ⟨⟨i, hi, hfi.symm⟩, Or.inr fun x hx => ?_⟩
    rw [← hMx]; exact Finset.le_sup' (fun x : P => x 0) (by rw [hLeq]; exact hx)
  have hany : ∀ c', IsCorner (S.filter (fun x => x 1 = ℓ)) c' → c' = mx ∨ c' = Mx := by
    rintro c' ⟨⟨x, hx, rfl⟩, hs | hs⟩
    · left
      obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hLn (fun x => x 0)
      rw [hmx] at hfi
      rw [hLeq] at hi
      apply le_antisymm
      · rw [hfi]; exact hs i hi
      · rw [← hmx]; exact Finset.inf'_le _ (by rw [hLeq]; exact hx)
    · right
      obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' hLn (fun x => x 0)
      rw [hMx] at hfi
      rw [hLeq] at hi
      apply le_antisymm
      · rw [← hMx]; exact Finset.le_sup' (fun x : P => x 0) (by rw [hLeq]; exact hx)
      · rw [hfi]; exact hs i hi
  have hv : bdestB b p S = !₂[if |mx - p 0| < |Mx - p 0| ∨ (|mx - p 0| = |Mx - p 0| ∧ b = true)
      then mx else Mx, ℓ] := by
    rw [bdestB, dite_eq_left h]
    dsimp only
    rw [dite_eq_left hLn, hmx, hMx, hL]
  by_cases hc : |mx - p 0| < |Mx - p 0| ∨ (|mx - p 0| = |Mx - p 0| ∧ b = true)
  · refine ⟨mx, hcm, fun c' hc' => ?_, by rw [hv, ite_eq_left hc]⟩
    rcases hany c' hc' with rfl | rfl
    · exact le_rfl
    · rcases hc with hc | ⟨hc, -⟩ <;> linarith
  · refine ⟨Mx, hcM, fun c' hc' => ?_, by rw [hv, ite_eq_right hc]⟩
    rcases hany c' hc' with rfl | rfl
    · exact not_lt.1 fun h' => hc (Or.inl h')
    · exact le_rfl

/-- A point of the plane, read from a position of the system. -/
def ptOf {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k} (q : (PlaneAlgo.system axes alg).Pos) : P := q

/-- A correct robot reaches the target it is moving to. -/
theorem sh_arrive {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (j : Fin k) (hfj : ∀ T, ∃ t ≥ T, r.Completes t j)
    (t : ℕ) (y : P) (h : (r.state t).phase j = .moving y) : ∃ u > t, r.posAt u j = y := by
  classical
  have hex : ∃ v, t ≤ v ∧ r.ev v = .arrive j := by
    obtain ⟨u, hu, hc⟩ := hfj t; exact ⟨u, hu, hc.1⟩
  have hkeep : ∀ w, t ≤ w → w ≤ Nat.find hex → (r.state w).phase j = .moving y := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base => intro _; exact h
    | succ w hw ih =>
      intro hle
      exact BhagatCrashOneAxisTopHold.hold_moving_keep r w j y (ih (by omega))
        (fun he => Nat.find_min hex (by omega : w < Nat.find hex) ⟨hw, he⟩)
  obtain ⟨hv1, hv2⟩ := Nat.find_spec hex
  have hm := hkeep _ hv1 le_rfl
  generalize Nat.find hex = v at hv1 hv2 hm
  refine ⟨v + 1, by omega, ?_⟩
  have hh := MobilityMatters.Assemble.PlaneEvents.EState.pos_arrive (alg := PlaneAlgo.algorithm axes alg)
    (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg) (r.state v) (r.adv v) j hm
  rw [← hv2] at hh
  exact hh

theorem strip_high {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T : ℕ) (g : P)
    (htop : ∀ t ≥ T,
      ((∃ j, r.posAt t j = g) ∧
        ∀ j, r.posAt t j 1 ≤ g 1 ∧ (r.posAt t j 1 = g 1 → r.posAt t j = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ y : P, (r.state t).phase j = .moving y →
        y 1 ≤ g 1 ∧ (y 1 = g 1 → y = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ a cf, (r.state t).phase j = .looked a cf →
        (∃ l, (show P from (cf l).1) = g) ∧
          ∀ l, (show P from (cf l).1) 1 ≤ g 1 ∧ ((show P from (cf l).1) 1 = g 1 → (show P from (cf l).1) = g)))
    (T₂ : ℕ) (hT₂ : T ≤ T₂) (hcr : ∀ j ∈ d.crashed, d.crashAt j ≤ T₂)
    (lo ℓ : ℝ) (hℓ : ℓ = g 1 ∨ ∃ j ∈ d.crashed, r.posAt T₂ j 1 = ℓ)
    (hgap : ∀ j ∈ d.crashed, ¬ (lo < r.posAt T₂ j 1 ∧ r.posAt T₂ j 1 < ℓ))
    (hlo : ∃ T₄ : ℕ, ∀ t ≥ T₄, ∀ i, i ∉ d.crashed → lo ≤ r.posAt t i 1)
    (hfrz : ∀ j ∈ d.crashed, ∀ t ≥ T₂, r.posAt t j = r.posAt T₂ j)
    (X₀ X₁ : ℝ) (TX : ℕ) (hbox : ∀ t ≥ TX, ∀ j, X₀ ≤ r.posAt t j 0 ∧ r.posAt t j 0 ≤ X₁)
    (i₀ : Fin k) (hi₀ : i₀ ∉ d.crashed) (Ts : ℕ) (hstuck : ∀ t ≥ Ts, r.posAt t i₀ 1 < ℓ)
    (hhigh : ∀ m < ℓ, ∀ T₅ : ℕ, ∃ t ≥ T₅, ∃ i, i ∉ d.crashed ∧ m < r.posAt t i 1 ∧ r.posAt t i 1 < ℓ) :
    False := by
  have _unused := And.intro hcr (And.intro hgap (And.intro hlo (And.intro hbox (And.intro hi₀ hstuck))))
  clear _unused
  have hpos : ∀ t i, r.posAt (t + 1) i = r.posAt t i ∨ ∃ y : P, (r.state t).phase i = .moving y ∧
      (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y ∨ r.posAt (t + 1) i = y) := fun t i =>
    MobilityMatters.Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm axes alg) (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
      (r.state t) (r.adv t) (r.ev t) i
  have hseen : ∀ s l, (((r.state s).seen l).1 : P) = r.posAt s l := fun _ _ => rfl
  have hseenP : ∀ s l, ptOf (((r.state s).seen l).1) = r.posAt s l := fun _ _ => rfl
  -- monotone heights
  obtain ⟨T1, hT1T, hcm⟩ := BhagatCrashOneAxisClimbMono.climb_mono r d hrule hfair T g htop
  obtain ⟨t0, ht0a, ht0b⟩ : ∃ t0, T1 ≤ t0 ∧ T₂ ≤ t0 := ⟨max T1 T₂, le_max_left _ _, le_max_right _ _⟩
  have hmono : ∀ j, ∀ t ≥ t0, ∀ u ≥ t, r.posAt t j 1 ≤ r.posAt u j 1 := by
    intro j t ht u hu
    by_cases hj : j ∈ d.crashed
    · rw [hfrz j hj t (by omega), hfrz j hj u (by omega)]
    · induction u, hu using Nat.le_induction with
      | base => exact le_rfl
      | succ u hu ih => exact ih.trans (hcm u (by omega) j hj).1
  -- robots below `ℓ` stay below
  have hS : ∀ j, ∃ c ≥ t0, ∀ t ≥ c, r.posAt t j 1 < ℓ → ∀ u ≥ t, r.posAt u j 1 < ℓ := by
    intro j
    by_cases hex : ∃ c ≥ t0, ℓ ≤ r.posAt c j 1
    · obtain ⟨c, hc, hcl⟩ := hex
      exact ⟨c, hc, fun t ht hlt => absurd (hcl.trans (hmono j c hc t ht)) (not_le.2 hlt)⟩
    · refine ⟨t0, le_rfl, fun t ht _ u hu => ?_⟩
      exact lt_of_not_ge fun h => hex ⟨u, by omega, h⟩
  choose cS hcS0 hcS using hS
  obtain ⟨TS, hTS0, hTS⟩ : ∃ TS, t0 ≤ TS ∧ ∀ j, cS j ≤ TS :=
    ⟨t0 + Finset.univ.sup cS, by omega,
      fun j => (Finset.le_sup (Finset.mem_univ j)).trans (by omega)⟩
  have hstay : ∀ j, ∀ t ≥ TS, r.posAt t j 1 < ℓ → ∀ u ≥ t, r.posAt u j 1 < ℓ :=
    fun j t ht h u hu => hcS j t (le_trans (hTS j) ht) h u hu
  have hℓg : ℓ ≤ g 1 := by
    rcases hℓ with h | ⟨j, -, hj⟩
    · exact h.le
    · rw [← hj]; exact ((htop T₂ hT₂).1.2 j).1
  -- targets strictly above the robot
  have hB0 : ∀ j, ∃ c ≥ TS, j ∉ d.crashed → ∀ t ≥ c, r.posAt t j 1 < g 1 →
      ∀ y : P, (r.state t).phase j = .moving y → r.posAt t j = y ∨ r.posAt t j 1 < y 1 := by
    intro j
    by_cases hj : j ∉ d.crashed
    · obtain ⟨c1, hc1, hC⟩ := hfair j hj TS
      refine ⟨c1 + 1, by omega, fun _ t ht => ?_⟩
      induction t, ht using Nat.le_induction with
      | base =>
        intro _ y hy
        rw [BhagatCrashOneAxisCapture.idle_after_complete r c1 j hC] at hy
        cases hy
      | succ t ht ih =>
        intro hlt y hy
        rcases BhagatCrashOneAxisCapture.phase_moving_step r t j y hy with hm | ⟨hev, a, cf, hl⟩
        · have hlt' : r.posAt t j 1 < g 1 := lt_of_le_of_lt (hcm t (by omega) j hj).1 hlt
          rcases hpos t j with h | ⟨y', hy', h | h⟩
          · rw [h]; exact ih hlt' y hm
          · obtain rfl := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj (hm.symm.trans hy')
            rcases ih hlt' y hm with he | hlt2
            · left; rw [he, segment_same] at h; exact Set.mem_singleton_iff.1 h
            · by_cases hey : r.posAt (t + 1) j = y
              · exact Or.inl hey
              · exact Or.inr (sh_below_strict h hlt2 hey)
          · obtain rfl := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj (hm.symm.trans hy')
            exact Or.inl h
        · obtain ⟨b, τ, hτ⟩ := hrule t j a cf hev hl
          have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj (hτ.symm.trans hy)
          have hfix : r.posAt (t + 1) j = r.posAt t j := by
            rcases hpos t j with h | ⟨y', hy', -⟩
            · exact h
            · rw [hl] at hy'; cases hy'
          rw [hfix] at hlt ⊢
          obtain ⟨⟨l, hl'⟩, -⟩ := (htop t (by omega)).2.2 j hj a cf hl
          have hup : (upPts (r.posAt t j) (Finset.univ.image fun j => ((cf j).1 : P))).Nonempty :=
            ⟨g, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl'⟩, hlt⟩⟩
          obtain ⟨-, hD, -⟩ := sh_dest_up b _ _ hup
          rw [← hyy]
          rcases stopPoint_reaches_or_far (r.posAt t j)
            (bdestB b (r.posAt t j) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1 with he | hfar
          · right; rw [he]; exact hD
          · right
            apply sh_up_strict (stopPoint_mem_segment _ _ _ _) hD
            intro he; rw [he, dist_self] at hfar; norm_num at hfar
    · exact ⟨TS, le_rfl, fun h => absurd h hj⟩
  choose cB hcB0 hcB using hB0
  obtain ⟨TB, hTB0, hTB⟩ : ∃ TB, TS ≤ TB ∧ ∀ j, cB j ≤ TB :=
    ⟨TS + Finset.univ.sup cB, by omega,
      fun j => (Finset.le_sup (Finset.mem_univ j)).trans (by omega)⟩
  have hB0' : ∀ j, j ∉ d.crashed → ∀ t ≥ TB, r.posAt t j 1 < g 1 →
      ∀ y : P, (r.state t).phase j = .moving y → r.posAt t j = y ∨ r.posAt t j 1 < y 1 :=
    fun j hj t ht => hcB j hj t (le_trans (hTB j) ht)
  -- the points of the line `ℓ` are eventually fixed
  have hfixℓ : ∀ t ≥ TB, ∀ j, r.posAt (t + 1) j 1 = ℓ → r.posAt (t + 1) j = r.posAt t j := by
    intro t ht j h
    by_cases hj : j ∈ d.crashed
    · rw [hfrz j hj (t + 1) (by omega), hfrz j hj t (by omega)]
    · have hle := (hcm t (by omega) j hj).1
      have hteq : r.posAt t j 1 = ℓ := by
        by_contra hne
        have hlt : r.posAt t j 1 < ℓ := lt_of_le_of_ne (by linarith) hne
        have := hstay j t (by omega) hlt (t + 1) (by omega)
        linarith
      rcases eq_or_lt_of_le hℓg with hg | hg
      · rw [((htop (t + 1) (by omega)).1.2 j).2 (by rw [h, hg]),
          ((htop t (by omega)).1.2 j).2 (by rw [hteq, hg])]
      · rcases hpos t j with h' | ⟨y, hy, hseg | hy'⟩
        · exact h'
        · rcases hB0' j hj t ht (by rw [hteq]; exact hg) y hy with he | hlt
          · rw [he, segment_same] at hseg; rw [Set.mem_singleton_iff.1 hseg, he]
          · by_contra hne
            have := sh_up_strict hseg hlt hne
            linarith
        · rcases hB0' j hj t ht (by rw [hteq]; exact hg) y hy with he | hlt
          · rw [hy', he]
          · exfalso; rw [hy'] at h; linarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Finset (Fin k), ∀ t j, j ∈ R t ↔ r.posAt t j 1 = ℓ :=
    ⟨fun t => Finset.univ.filter (fun j => r.posAt t j 1 = ℓ), fun t j => by simp⟩
  have hRsub : ∀ t ≥ TB, ∀ u ≥ t, R u ⊆ R t := by
    intro t ht u hu
    induction u, hu using Nat.le_induction with
    | base => exact le_rfl
    | succ u hu ih =>
      intro j hj
      apply ih
      rw [hR] at hj ⊢
      rw [← hfixℓ u (by omega) j hj]; exact hj
  have key : ∀ n, ∀ t ≥ TB, (R t).card ≤ n → ∃ TL ≥ t, ∀ u ≥ TL, R u = R TL := by
    intro n
    induction n with
    | zero =>
      intro t ht hc
      refine ⟨t, le_rfl, fun u hu => ?_⟩
      have h1 := hRsub t ht u hu
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at h1 ⊢
      exact Finset.subset_empty.1 h1
    | succ n ih =>
      intro t ht hc
      by_cases hall : ∀ u ≥ t, R u = R t
      · exact ⟨t, le_rfl, hall⟩
      · obtain ⟨u, hu, hne⟩ : ∃ u ≥ t, R u ≠ R t := by
          by_contra hh; exact hall fun u hu => by_contra fun h => hh ⟨u, hu, h⟩
        have hss : R u ⊂ R t := Finset.ssubset_iff_subset_ne.2 ⟨hRsub t ht u hu, hne⟩
        have := Finset.card_lt_card hss
        obtain ⟨TL, hTL, h⟩ := ih u (by omega) (by omega)
        exact ⟨TL, by omega, h⟩
  obtain ⟨TL, hTL0, hTL⟩ := key _ TB le_rfl le_rfl
  have hposc : ∀ u ≥ TL, ∀ j, r.posAt u j 1 = ℓ → r.posAt u j = r.posAt TL j := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => intro j _; rfl
    | succ u hu ih =>
      intro j h
      have h2 := hfixℓ u (by omega) j h
      rw [h2]; apply ih; rw [← h2]; exact h
  set Λ : Finset P := (Finset.univ.image (r.posAt TL)).filter (fun x => x 1 = ℓ) with hΛdef
  have hΛ : ∀ u ≥ TL, (Finset.univ.image (r.posAt u)).filter (fun x => x 1 = ℓ) = Λ := by
    intro u hu
    ext x
    simp only [hΛdef, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hx⟩
      exact ⟨⟨j, (hposc u hu j hx).symm⟩, hx⟩
    · rintro ⟨⟨j, rfl⟩, hx⟩
      have hj : j ∈ R u := by rw [hTL u hu, hR]; exact hx
      rw [hR] at hj
      exact ⟨⟨j, hposc u hu j hj⟩, hx⟩
  have hΛn : Λ.Nonempty := by
    rcases hℓ with h | ⟨j, hj, hj'⟩
    · obtain ⟨j, hj⟩ := (htop TL (by omega)).1.1
      exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩, h.symm⟩⟩
    · refine ⟨r.posAt TL j, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
      rw [hfrz j hj TL (by omega), hj']
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, IsCorner Λ c₀ := by
    obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hΛn (fun x : P => x 0)
    exact ⟨_, ⟨i, hi, hfi.symm⟩, Or.inl fun x hx => Finset.inf'_le _ hx⟩
  -- the destination from a snapshot taken after `TL`
  have hdest : ∀ s ≥ TL, ∀ p : P, p 1 < ℓ → ∀ b : Bool,
      ((∃ l, p 1 < r.posAt s l 1 ∧ r.posAt s l 1 < ℓ) →
        ∃ l, bdestB b p (Finset.univ.image fun l => (((r.state s).seen l).1 : P)) = r.posAt s l ∧
          p 1 < r.posAt s l 1 ∧ r.posAt s l 1 < ℓ) ∧
      ((∀ l, r.posAt s l 1 < ℓ → r.posAt s l 1 ≤ p 1) →
        ∃ c, IsCorner Λ c ∧ (∀ c', IsCorner Λ c' → |c - p 0| ≤ |c' - p 0|) ∧
          bdestB b p (Finset.univ.image fun l => (((r.state s).seen l).1 : P)) = !₂[c, ℓ]) := by
    intro s hs p hp b
    have hS' : (Finset.univ.image fun l => (((r.state s).seen l).1 : P) : Finset P) =
        Finset.univ.image (r.posAt s) := rfl
    rw [hS']
    refine ⟨fun ⟨l, hl1, hl2⟩ => ?_, fun hall => ?_⟩
    · have hup : (upPts p (Finset.univ.image (r.posAt s))).Nonempty :=
        ⟨r.posAt s l, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hl1⟩⟩
      obtain ⟨hm, h1, h2⟩ := sh_dest_up b p _ hup
      obtain ⟨l', -, hl'⟩ := Finset.mem_image.1 hm
      rw [← hl'] at h1 h2 ⊢
      exact ⟨l', rfl, h1, lt_of_le_of_lt (h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hl1) hl2⟩
    · obtain ⟨x₀, hx₀⟩ := hΛn
      rw [← hΛ s hs] at hx₀
      obtain ⟨hx₀S, hx₀ℓ⟩ := Finset.mem_filter.1 hx₀
      obtain ⟨c, hc, hmin, hD⟩ := sh_dest_top b p (Finset.univ.image (r.posAt s)) ℓ hp
        ⟨x₀, hx₀S, hx₀ℓ⟩ (by
          intro x hx hpx
          obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
          by_contra hlt
          have := hall l (lt_of_not_ge hlt)
          linarith)
      rw [hΛ s hs] at hc hmin
      exact ⟨c, hc, hmin, hD⟩
  -- completions after `TL`
  have hC2 : ∀ j, ∃ c ≥ TL, j ∉ d.crashed → r.Completes c j := by
    intro j
    by_cases hj : j ∉ d.crashed
    · obtain ⟨c, hc, hC⟩ := hfair j hj TL; exact ⟨c, hc, fun _ => hC⟩
    · exact ⟨TL, le_rfl, fun h => absurd h hj⟩
  choose cc hcc0 hcc using hC2
  obtain ⟨t2, ht20, ht2⟩ : ∃ t2, TL ≤ t2 ∧ ∀ j, cc j + 1 ≤ t2 :=
    ⟨TL + Finset.univ.sup cc + 1, by omega,
      fun j => by have := Finset.le_sup (f := cc) (Finset.mem_univ j); omega⟩
  have hist : ∀ j, j ∉ d.crashed → ∀ t ≥ t2, ∀ a cf, (r.state t).phase j = .looked a cf →
      ∃ s, TL ≤ s ∧ s < t ∧ cf = (r.state s).seen := by
    intro j hj t ht a cf h
    obtain ⟨s, hs1, hs2, hs3⟩ := BhagatCrashOneAxisTopFlush.looked_seen r j (cc j)
      (BhagatCrashOneAxisCapture.idle_after_complete r (cc j) j (hcc j hj)) t
      (le_trans (ht2 j) ht) a cf h
    exact ⟨s, by have := hcc0 j; omega, hs2, hs3⟩
  -- the slope bound `σ0` at `t2`
  obtain ⟨tg, htg⟩ : ∃ tg : Fin k → P, ∀ j (y : P), (r.state t2).phase j = .moving y → tg j = y :=
    ⟨fun j => match (r.state t2).phase j with
      | .moving y => y
      | _ => r.posAt t2 j, fun j y h => by dsimp only; rw [h]⟩
  obtain ⟨sn, hsn⟩ : ∃ sn : Fin k × Fin k → P, ∀ j l a cf,
      (r.state t2).phase j = .looked a cf → sn (j, l) = ptOf (cf l).1 :=
    ⟨fun jl => match (r.state t2).phase jl.1 with
      | .looked _ cf => ptOf (cf jl.2).1
      | _ => r.posAt t2 jl.1, fun j l a cf h => by dsimp only; rw [h]⟩
  set Z : Finset P := (Finset.univ.image (r.posAt t2) ∪ Finset.univ.image tg) ∪
    Finset.univ.image sn with hZ
  have hZn : Z.Nonempty := ⟨r.posAt t2 i₀, by
    rw [hZ]; exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  set f : P → ℝ := fun z => if z 1 < ℓ then (ℓ - z 1) / (|z 0 - c₀| + 1) else 1 with hf
  set σ0 := Z.inf' hZn f with hσ0def
  have hσ0 : 0 < σ0 := by
    rw [hσ0def, Finset.lt_inf'_iff]
    intro z _
    rw [hf]; dsimp only
    split_ifs with h
    · exact div_pos (by linarith) (by positivity)
    · exact one_pos
  have hZgood : ∀ z ∈ Z, z 1 < ℓ → σ0 * |z 0 - c₀| ≤ ℓ - z 1 := by
    intro z hz hlt
    have hle : σ0 ≤ f z := Finset.inf'_le _ hz
    rw [hf] at hle; dsimp only at hle; rw [ite_eq_left hlt] at hle
    calc σ0 * |z 0 - c₀| ≤ (ℓ - z 1) / (|z 0 - c₀| + 1) * |z 0 - c₀| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ ≤ ℓ - z 1 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg (z 0 - c₀)]
  have hZpos : ∀ j, r.posAt t2 j ∈ Z := fun j => by
    rw [hZ]; exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hZtg : ∀ j (y : P), (r.state t2).phase j = .moving y → y ∈ Z := fun j y h => by
    rw [hZ, ← htg j y h]; exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hZsn : ∀ j l a cf, (r.state t2).phase j = .looked a cf → ptOf (cf l).1 ∈ Z :=
    fun j l a cf h => by
      rw [hZ, ← hsn j l a cf h]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  -- the predicates of the invariant
  obtain ⟨Good, hGood⟩ : ∃ G : P → Prop, ∀ z, G z ↔ ∃ c, IsCorner Λ c ∧ σ0 * |z 0 - c| ≤ ℓ - z 1 :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Dom, hDom⟩ : ∃ D : ℕ → P → Prop, ∀ t z, D t z ↔
      ∃ j', r.posAt t j' 1 < ℓ ∧ z 1 < r.posAt t j' 1 := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Cap, hCap⟩ : ∃ C : ℕ → P → Prop, ∀ t z, C t z ↔
      ∃ j', r.posAt t j' 1 < ℓ ∧ z 1 ≤ r.posAt t j' 1 := ⟨_, fun _ _ => Iff.rfl⟩
  have hdom_mono : ∀ t ≥ t2, ∀ z, Dom t z → Dom (t + 1) z := by
    intro t ht z h
    obtain ⟨j', h1, h2⟩ := (hDom t z).1 h
    exact (hDom _ z).2 ⟨j', hstay j' t (by omega) h1 (t + 1) (by omega),
      lt_of_lt_of_le h2 (hmono j' t (by omega) (t + 1) (by omega))⟩
  have hcap_mono : ∀ t ≥ t2, ∀ z, Cap t z → Cap (t + 1) z := by
    intro t ht z h
    obtain ⟨j', h1, h2⟩ := (hCap t z).1 h
    exact (hCap _ z).2 ⟨j', hstay j' t (by omega) h1 (t + 1) (by omega),
      le_trans h2 (hmono j' t (by omega) (t + 1) (by omega))⟩
  have hgood_of : ∀ p : P, Good p → ∀ c, IsCorner Λ c → (∀ c', IsCorner Λ c' → |c - p 0| ≤ |c' - p 0|) →
      σ0 * |p 0 - c| ≤ ℓ - p 1 := by
    intro p hp c _ hmin
    obtain ⟨c', hc', h'⟩ := (hGood p).1 hp
    calc σ0 * |p 0 - c| = σ0 * |c - p 0| := by rw [abs_sub_comm]
      _ ≤ σ0 * |c' - p 0| := mul_le_mul_of_nonneg_left (hmin c' hc') hσ0.le
      _ = σ0 * |p 0 - c'| := by rw [abs_sub_comm]
      _ ≤ ℓ - p 1 := h'
  -- the invariant
  have hInv : ∀ t ≥ t2,
      (∀ j, r.posAt t j 1 < ℓ → ¬ Dom t (r.posAt t j) → Good (r.posAt t j)) ∧
      (∀ j, j ∉ d.crashed → r.posAt t j 1 < ℓ → ∀ y : P, (r.state t).phase j = .moving y →
        (Cap t y ∧ (¬ Dom t y → Good y)) ∨ (∀ z ∈ segment ℝ (r.posAt t j) y, Good z)) ∧
      (∀ j, j ∉ d.crashed → r.posAt t j 1 < ℓ → ∀ a cf, (r.state t).phase j = .looked a cf →
        ((∀ l, ptOf (cf l).1 1 < ℓ → ptOf (cf l).1 1 ≤ r.posAt t j 1) → Good (r.posAt t j)) ∧
        (∀ l, ptOf (cf l).1 1 < ℓ → Cap t (ptOf (cf l).1) ∧
          (¬ Dom t (ptOf (cf l).1) → Good (ptOf (cf l).1)))) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      refine ⟨fun j hlt _ => (hGood _).2 ⟨c₀, hc₀, hZgood _ (hZpos j) hlt⟩, ?_, ?_⟩
      · intro j hj hlt y hy
        right
        obtain ⟨u, hu, hpu⟩ := sh_arrive r j (hfair j hj) t2 y hy
        have hy1 : y 1 < ℓ := by
          have := hstay j t2 (by omega) hlt u hu.le; rwa [hpu] at this
        intro z hz
        exact (hGood z).2 ⟨c₀, hc₀, sh_seg_c hσ0.le (hZgood _ (hZpos j) hlt)
          (hZgood _ (hZtg j y hy) hy1) hz⟩
      · intro j hj hlt a cf hl
        refine ⟨fun _ => (hGood _).2 ⟨c₀, hc₀, hZgood _ (hZpos j) hlt⟩, fun l hl' => ⟨?_, fun _ =>
          (hGood _).2 ⟨c₀, hc₀, hZgood _ (hZsn j l a cf hl) hl'⟩⟩⟩
        obtain ⟨s, hs1, hs2, hcf⟩ := hist j hj t2 le_rfl a cf hl
        subst hcf
        rw [hseenP] at hl' ⊢
        exact (hCap _ _).2 ⟨l, hstay l s (by omega) hl' t2 hs2.le, hmono l s (by omega) t2 hs2.le⟩
    | succ t ht IH =>
      refine ⟨?_, ?_, ?_⟩
      · -- (A)
        intro j hlt hnd
        by_cases heq : r.posAt (t + 1) j = r.posAt t j
        · rw [heq] at hlt hnd ⊢
          exact IH.1 j hlt (fun hd => hnd (hdom_mono t ht _ hd))
        · have hj : j ∉ d.crashed := fun hc =>
            heq (by rw [hfrz j hc (t + 1) (by omega), hfrz j hc t (by omega)])
          have hlt0 : r.posAt t j 1 < ℓ :=
            lt_of_le_of_lt (hmono j t (by omega) (t + 1) (by omega)) hlt
          rcases hpos t j with h | ⟨y, hy, hseg⟩
          · exact absurd h heq
          · have hseg' : r.posAt (t + 1) j ∈ segment ℝ (r.posAt t j) y := by
              rcases hseg with h | h
              · exact h
              · rw [h]; exact right_mem_segment _ _ _
            rcases IH.2.1 j hj hlt0 y hy with ⟨hcap, hgood⟩ | hall
            · rcases hB0' j hj t (by omega) (by linarith) y hy with he | hlt2
              · rw [he, segment_same] at hseg'
                exact absurd ((Set.mem_singleton_iff.1 hseg').trans he.symm) heq
              · by_cases hey : r.posAt (t + 1) j = y
                · rw [hey] at hnd ⊢
                  exact hgood (fun hd => hnd (hdom_mono t ht _ hd))
                · exfalso
                  apply hnd
                  obtain ⟨j', hj'1, hj'2⟩ := (hCap t y).1 hcap
                  exact (hDom _ _).2 ⟨j', hstay j' t (by omega) hj'1 (t + 1) (by omega),
                    by linarith [sh_below_strict hseg' hlt2 hey,
                      hmono j' t (by omega) (t + 1) (by omega)]⟩
            · exact hall _ hseg'
      · -- (B)
        intro j hj hlt y hy
        rcases BhagatCrashOneAxisCapture.phase_moving_step r t j y hy with hm | ⟨hev, a, cf, hl⟩
        · have hlt0 : r.posAt t j 1 < ℓ :=
            lt_of_le_of_lt (hmono j t (by omega) (t + 1) (by omega)) hlt
          rcases IH.2.1 j hj hlt0 y hm with ⟨hcap, hgood⟩ | hall
          · exact Or.inl ⟨hcap_mono t ht y hcap, fun hnd => hgood (fun hd => hnd (hdom_mono t ht y hd))⟩
          · right
            intro z hz
            apply hall
            have hin : r.posAt (t + 1) j ∈ segment ℝ (r.posAt t j) y := by
              rcases hpos t j with h | ⟨y', hy', h | h⟩
              · rw [h]; exact left_mem_segment _ _ _
              · obtain rfl := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj (hm.symm.trans hy'); exact h
              · obtain rfl := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj (hm.symm.trans hy')
                rw [h]; exact right_mem_segment _ _ _
            exact (convex_segment _ _).segment_subset hin (right_mem_segment _ _ _) hz
        · obtain ⟨b, τ, hτ⟩ := hrule t j a cf hev hl
          have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj (hτ.symm.trans hy)
          have hfix : r.posAt (t + 1) j = r.posAt t j := by
            rcases hpos t j with h | ⟨y', hy', -⟩
            · exact h
            · rw [hl] at hy'; cases hy'
          rw [hfix] at hlt ⊢
          obtain ⟨s, hs1, hs2, hcf⟩ := hist j hj t (by omega) a cf hl
          have hC := IH.2.2 j hj hlt a cf hl
          subst hcf
          obtain ⟨hA, hBp⟩ := hdest s hs1 (r.posAt t j) hlt b
          by_cases hex : ∃ l, r.posAt t j 1 < r.posAt s l 1 ∧ r.posAt s l 1 < ℓ
          · obtain ⟨l', hD, hD1, hD2⟩ := hA hex
            rw [hD] at hyy
            have hyseg : y ∈ segment ℝ (r.posAt t j) (r.posAt s l') := by
              rw [← hyy]; exact stopPoint_mem_segment _ _ _ _
            obtain ⟨hcap, hgood⟩ := hC.2 l' hD2
            rw [hseenP] at hcap hgood
            obtain ⟨j', hj'1, hj'2⟩ := (hCap t _).1 hcap
            left
            refine ⟨(hCap _ _).2 ⟨j', hstay j' t (by omega) hj'1 (t + 1) (by omega), ?_⟩, fun hnd => ?_⟩
            · linarith [(BhagatCrashOneAxisClimbMono.cm_seg_height hyseg hD1.le).2, hmono j' t (by omega) (t + 1) (by omega)]
            · by_cases hyq : y = r.posAt s l'
              · rw [hyq] at hnd ⊢
                exact hgood (fun hd => hnd (hdom_mono t ht _ hd))
              · exfalso
                exact hnd ((hDom _ _).2 ⟨j', hstay j' t (by omega) hj'1 (t + 1) (by omega),
                  by linarith [sh_below_strict hyseg hD1 hyq,
                    hmono j' t (by omega) (t + 1) (by omega)]⟩)
          · have hall : ∀ l, r.posAt s l 1 < ℓ → r.posAt s l 1 ≤ r.posAt t j 1 :=
              fun l h => le_of_not_gt fun h' => hex ⟨l, h', h⟩
            have hgp : Good (r.posAt t j) := hC.1 (fun l h => hall l h)
            obtain ⟨c, hc, hmin, hD⟩ := hBp hall
            rw [hD] at hyy
            have hpc := hgood_of _ hgp c hc hmin
            right
            intro z hz
            have hyseg : y ∈ segment ℝ (r.posAt t j) (!₂[c, ℓ] : P) := by
              rw [← hyy]; exact stopPoint_mem_segment _ _ _ _
            exact (hGood z).2 ⟨c, hc, sh_toward hσ0.le hpc
              ((convex_segment _ _).segment_subset (left_mem_segment _ _ _) hyseg hz)⟩
      · -- (C)
        intro j hj hlt a cf hl
        rcases BhagatCrashOneAxisTopFlush.phase_looked_step r t j a cf hl with hl0 | ⟨-, hid, hcf⟩
        · have hfix : r.posAt (t + 1) j = r.posAt t j :=
            BhagatCrashOneAxisTopHold.hold_still r t j (fun y hy => by rw [hl0] at hy; cases hy)
          rw [hfix] at hlt ⊢
          obtain ⟨h1, h2⟩ := IH.2.2 j hj hlt a cf hl0
          exact ⟨h1, fun l hl' => ⟨hcap_mono t ht _ (h2 l hl').1,
            fun hnd => (h2 l hl').2 (fun hd => hnd (hdom_mono t ht _ hd))⟩⟩
        · have hfix : r.posAt (t + 1) j = r.posAt t j :=
            BhagatCrashOneAxisTopHold.hold_still r t j (fun y hy => by rw [hid] at hy; cases hy)
          rw [hfix] at hlt ⊢
          subst hcf
          simp only [hseenP]
          refine ⟨fun hall => IH.1 j hlt (fun hd => ?_), fun l hl' => ⟨?_, fun hnd => ?_⟩⟩
          · obtain ⟨j', h1, h2⟩ := (hDom t _).1 hd
            have := hall j' h1
            linarith
          · exact (hCap _ _).2 ⟨l, hstay l t (by omega) hl' (t + 1) (by omega),
              hmono l t (by omega) (t + 1) (by omega)⟩
          · exact IH.1 l hl' (fun hd => hnd (hdom_mono t ht _ hd))
  -- a late Compute from the top of its snapshot reaches the line `ℓ`
  set ε : ℝ := σ0 / (2 * (σ0 + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεσ : ε * (σ0 + 1) = σ0 / 2 := by rw [hεdef]; field_simp; try ring
  obtain ⟨th, hth, ih, hih, hih1, hih2⟩ := hhigh (ℓ - ε) (by linarith) t2
  have hlate : ∀ t ≥ t2, ∀ s, th ≤ s → TL ≤ s → s ≤ t → ∀ j, j ∉ d.crashed → r.posAt t j 1 < ℓ →
      ∀ a, (r.state t).phase j = .looked a ((r.state s).seen) → r.ev t = .compute j →
      (∀ l, r.posAt s l 1 < ℓ → r.posAt s l 1 ≤ r.posAt t j 1) → False := by
    intro t ht s hs hsL hst j hj hlt a hl hev hall
    have hgp : Good (r.posAt t j) := ((hInv t ht).2.2 j hj hlt a _ hl).1 (fun l h => hall l h)
    have hhp : ℓ - ε < r.posAt t j 1 := by
      have h1 := hall ih (hstay ih th (by omega) hih2 s hs)
      have h2 := hmono ih th (by omega) s hs
      linarith
    obtain ⟨c, hc, hmin, hD⟩ := (hdest s hsL (r.posAt t j) hlt true).2 hall
    obtain ⟨b, τ, hτ⟩ := hrule t j a _ hev hl
    obtain ⟨c', hc', hmin', hD'⟩ := (hdest s hsL (r.posAt t j) hlt b).2 hall
    rw [hD'] at hτ
    have hpc := hgood_of _ hgp c' hc' hmin'
    have hdist : dist (r.posAt t j) (!₂[c', ℓ] : P) < 1 := by
      have h1 := sh_dist_le (r.posAt t j) (!₂[c', ℓ] : P)
      rw [bc_vec0, bc_vec1] at h1
      have hB : |r.posAt t j 1 - ℓ| = ℓ - r.posAt t j 1 := by
        rw [abs_sub_comm]; exact abs_of_pos (by linarith)
      rw [hB] at h1
      have h2 : σ0 * (|r.posAt t j 0 - c'| + (ℓ - r.posAt t j 1)) < σ0 * 1 := by
        nlinarith [abs_nonneg (r.posAt t j 0 - c')]
      have h3 := lt_of_mul_lt_mul_left h2 hσ0.le
      linarith
    have hst' : stopPoint (r.posAt t j) (!₂[c', ℓ] : P) τ 1 = !₂[c', ℓ] := by
      rcases stopPoint_reaches_or_far (r.posAt t j) (!₂[c', ℓ] : P) τ 1 with he | hfar
      · exact he
      · exfalso
        have := dist_add_dist_of_mem_segment
          (stopPoint_mem_segment (r.posAt t j) (!₂[c', ℓ] : P) τ 1)
        linarith [dist_nonneg (x := stopPoint (r.posAt t j) (!₂[c', ℓ] : P) τ 1) (y := !₂[c', ℓ])]
    rw [hst'] at hτ
    obtain ⟨u, hu, hpu⟩ := sh_arrive r j (hfair j hj) (t + 1) _ hτ
    have := hstay j t (by omega) hlt u (by omega)
    rw [hpu, bc_vec1] at this
    exact lt_irrefl _ this
  -- completions after `th`, and the cap
  have hC3 : ∀ j, ∃ c ≥ th, j ∉ d.crashed → r.Completes c j := by
    intro j
    by_cases hj : j ∉ d.crashed
    · obtain ⟨c, hc, hC⟩ := hfair j hj th; exact ⟨c, hc, fun _ => hC⟩
    · exact ⟨th, le_rfl, fun h => absurd h hj⟩
  choose c3 hc30 hc3 using hC3
  obtain ⟨t5, ht50, ht5⟩ : ∃ t5, th ≤ t5 ∧ ∀ j, c3 j + 1 ≤ t5 :=
    ⟨th + Finset.univ.sup c3 + 1, by omega,
      fun j => by have := Finset.le_sup (f := c3) (Finset.mem_univ j); omega⟩
  have hFn : (Finset.univ.filter (fun j => r.posAt t5 j 1 < ℓ)).Nonempty :=
    ⟨ih, Finset.mem_filter.2 ⟨Finset.mem_univ _, hstay ih th (by omega) hih2 t5 ht50⟩⟩
  set mstar := (Finset.univ.filter (fun j => r.posAt t5 j 1 < ℓ)).sup' hFn
    (fun j => r.posAt t5 j 1) with hmdef
  have hmℓ : mstar < ℓ := by
    rw [hmdef, Finset.sup'_lt_iff]
    intro j hj; exact (Finset.mem_filter.1 hj).2
  have hcap : ∀ t ≥ t5, ∀ j, r.posAt t j 1 < ℓ → r.posAt t j 1 ≤ mstar := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro j hj
      exact Finset.le_sup' (fun j => r.posAt t5 j 1) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
    | succ t ht IH =>
      intro j hlt
      by_cases heq : r.posAt (t + 1) j = r.posAt t j
      · rw [heq] at hlt ⊢; exact IH j hlt
      · have hj : j ∉ d.crashed := fun hc =>
          heq (by rw [hfrz j hc (t + 1) (by omega), hfrz j hc t (by omega)])
        have hlt0 : r.posAt t j 1 < ℓ :=
          lt_of_le_of_lt (hmono j t (by omega) (t + 1) (by omega)) hlt
        rcases hpos t j with h | ⟨y, hy, hseg⟩
        · exact absurd h heq
        · have hidle := BhagatCrashOneAxisCapture.idle_after_complete r (c3 j) j (hc3 j hj)
          obtain ⟨s, hs1, hs2, hev, ⟨a, cf, hl⟩, hmv⟩ :=
            BhagatCrashOneAxisCapture.compute_before r j (c3 j) hidle t
              (le_trans (ht5 j) ht) y hy
          obtain ⟨s', hs'1, hs'2, hcf⟩ :=
            BhagatCrashOneAxisTopFlush.looked_seen r j (c3 j) hidle s hs1 a cf hl
          subst hcf
          have hc3th := hc30 j
          obtain ⟨b, τ, hτ⟩ := hrule s j a _ hev hl
          have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj (hτ.symm.trans hmv)
          have hls : r.posAt s j 1 < ℓ :=
            lt_of_le_of_lt (hmono j s (by omega) t (by omega)) hlt0
          by_cases hex : ∃ l, r.posAt s j 1 < r.posAt s' l 1 ∧ r.posAt s' l 1 < ℓ
          · obtain ⟨l', hD, hD1, hD2⟩ := (hdest s' (by omega) (r.posAt s j) hls b).1 hex
            rw [hD] at hyy
            have hyseg : y ∈ segment ℝ (r.posAt s j) (r.posAt s' l') := by
              rw [← hyy]; exact stopPoint_mem_segment _ _ _ _
            have hy1 := (BhagatCrashOneAxisClimbMono.cm_seg_height hyseg hD1.le).2
            have hl't := IH l' (hstay l' s' (by omega) hD2 t (by omega))
            have hl'm := hmono l' s' (by omega) t (by omega)
            have hpy := ((hcm t (by omega) j hj).2.2 y hy).1
            have hnew : r.posAt (t + 1) j 1 ≤ y 1 := by
              rcases hseg with h | h
              · exact (BhagatCrashOneAxisClimbMono.cm_seg_height h hpy).2
              · rw [h]
            linarith
          · exact (hlate s (by omega) s' (by omega) (by omega) hs'2.le j hj hls a hl hev
              (fun l h => le_of_not_gt fun h' => hex ⟨l, h', h⟩)).elim
  obtain ⟨t6, ht6, i6, -, h61, h62⟩ := hhigh mstar hmℓ t5
  have := hcap t6 ht6 i6 h62
  linarith

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisStripHigh
