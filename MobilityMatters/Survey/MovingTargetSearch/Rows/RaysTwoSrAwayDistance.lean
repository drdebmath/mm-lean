module

public import MobilityMatters.Formalization.Bound.MovingTargetSearch.RaysTwoSrAwayDistance
public import MobilityMatters.Techniques.Excursions.Ends
public import MobilityMatters.Techniques.Excursions.Rays

@[expose] public section

/-!
# A sender and a receiver on `m` rays, target moving away, `d` known (`rays_two_sr_away_distance`)

The row `obligation_Jawhar2026Capturing_rays_two_sr_away_distance_0` asks, for odd `m`, for a
strategy of a sender and a receiver that know the initial distance `d` of the target but not its
speed `u`, with the competitive ratio `O(M) + O(M^(2^((m+1)/2)+1) log² M)`, `M = 1/(1-u)`
([Jawhar2026Capturing], Theorem 3.4, §3.3, p. 10).  The constants depend on `m`.

The strategy below meets this bound.  It is **not** claimed to be the source's Algorithm 5, whose
analysis counts one round too few (audit, hub task 288).  The source's analysis is not used.

**The strategy** (`srStrat`; robot `0` is the sender, robot `1` the receiver, `senders = {0}`).
Let `h = ⌊m/2⌋ + 1`, which is `(m+1)/2` for odd `m`.  Both robots make excursions from the origin
with the same ends `E_k = d (2^(2^k) - 2)` (`exEnd`), and they are at the origin together at every end.

* The **sender** visits the `h` rays `0, …, h-1` in turn.  The **receiver** visits the other `h-1`
  rays in turn (`srRay`).  The unequal cycles are the point of the strategy: a target met by the
  receiver costs one more excursion, and the receiver's cycle is one excursion shorter.
* **The sender meets the target** at the time `t₁` of excursion `K`: it tells the receiver at once.
  Both robots are on their way out at the same depth `t₁ - E_K`, both turn, and both are at the
  origin at the time `X = 2 t₁ - E_K`.
* **The receiver meets the target** on excursion `K`: it completes the excursion and tells the
  sender at the origin, at the time `X = E_(K+1)`.
* From the time `X` both robots run along the target's ray and capture it at `(X + d) M`: the ratio
  is `(X + d)/d`.

With `a_k = 2^(2^k)`, the ratio is at most `2 M a_K`, `K ≤ k₀ + h - 1`, in the first case, and at
most `a_(K+1)`, `K + 1 ≤ k₀ + h - 1`, in the second, where `a_(k₀) ≤ (4M)²` is the first
`a_k ≥ 2M + 2`.  So it is at most `2 · 4^(2^h) · M^(2^h + 1)`, which has no logarithm.

**Model reading** (hub task 288, accepted): capture means both robots on the target; the sender is
fixed per strategy; `SameKnown .distance` equates `d` (and `m`) only; no robot infers anything from
the absence of the other.  `WellFormed` has `m ≥ 2`, so the odd `m` of the row are `m ≥ 3`.  There
is no deviation from the row's statement, and no case of it is excluded.

## Status

| source | Lean name | status |
|---|---|---|
| [Jawhar2026Capturing] Thm 3.4 (§3.3, p. 10), odd `m`, `d` known: `O(M) + O(M^(2^((m+1)/2)+1) log² M)` | `obligation_Jawhar2026Capturing_rays_two_sr_away_distance_0` | **PROVED** (the bound, by the strategy `srStrat`; the source's analysis of its Algorithm 5 is not formalised) |
| the strategy is admissible (unit speed, causal, sender `{0}`) | `srStrat_admissible` | **PROVED** |
| it captures every target within `(X + d)/d`, for every `m ≥ 2` | `srStrat_captures` | **PROVED** |
| the ratio is at most `2 · 4^(2^h) · M^(2^h + 1)`, `h = ⌊m/2⌋ + 1` | `srRatio_le` | **PROVED** |
-/

namespace MobilityMatters.Survey.MovingTargetSearch.RowsRaysTwoSrAwayDistance

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (Learns rayPoint starPlane)
open MobilityMatters.Survey.MovingTargetSearch.Models
open MobilityMatters.Techniques.Excursions
open MobilityMatters.Techniques.Search.Star (rayPoint_zero dist_rayPoint_same)

/-! ## The schedule of the rays -/

/-- The number of rays of the sender's cycle, `⌊m/2⌋ + 1`; it is `(m+1)/2` for odd `m`. -/
def srH (m : ℕ) : ℕ := m / 2 + 1

/-- The ray of robot `i` on excursion `k`: the sender (`0`) goes round the first `h` rays, the
receiver round the next `h - 1`. -/
def srRay (m i k : ℕ) : ℕ := if i = 0 then k % srH m else srH m + k % (srH m - 1)

/-- The first excursion from `k₀` with index `r` modulo `n`. -/
def srVisit (n r k₀ : ℕ) : ℕ := k₀ + (r + n - k₀ % n) % n

/-- For `r < n`, the excursion `srVisit n r k₀` is one of the `n` excursions from `k₀`, and its
index is `r` modulo `n`. -/
lemma srVisit_spec {n r : ℕ} (hr : r < n) (k₀ : ℕ) :
    k₀ ≤ srVisit n r k₀ ∧ srVisit n r k₀ + 1 ≤ k₀ + n ∧ srVisit n r k₀ % n = r := by
  have hn : 0 < n := by omega
  have hy := Nat.mod_lt k₀ hn
  have hx := Nat.mod_lt (r + n - k₀ % n) hn
  refine ⟨Nat.le_add_right _ _, by unfold srVisit; omega, ?_⟩
  have e : Nat.ModEq n (k₀ + (r + n - k₀ % n) % n) (k₀ % n + (r + n - k₀ % n)) :=
    Nat.ModEq.add (Nat.mod_modEq k₀ n).symm (Nat.mod_modEq _ n)
  have e3 : k₀ % n + (r + n - k₀ % n) = r + n := by omega
  unfold srVisit
  rw [e, e3, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-! ## The run with a common return -/

/-- The walk of robot `i` before any news: excursion `k` on the ray `srRay m i k`. -/
noncomputable def srBase (m : ℕ) (E : ℕ → ℝ) (i : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  rayPoint m (srRay m i (exIdx E t)) (ePos E t)

/-- The run of robot `i` that is back at the origin at the time `X` and then goes out on ray `r`:
until `X` it follows its excursions, but no deeper than `X - t`. -/
noncomputable def srRun (m : ℕ) (E : ℕ → ℝ) (X : ℝ) (r i : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if t ≤ X then rayPoint m (srRay m i (exIdx E t)) (min (ePos E t) (X - t))
  else rayPoint m r (t - X)

/-- The run `srRun` has unit speed. -/
lemma srRun_lip (m : ℕ) {E : ℕ → ℝ} (hE0 : E 0 = 0) (hE : StrictMono E)
    (hunb : ∀ t, ∃ j, t < E (j + 1)) (X : ℝ) (r i : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (srRun m E X r i s) (srRun m E X r i t) ≤ t - s := by
  unfold srRun
  by_cases ht : t ≤ X
  · have hsX : s ≤ X := hst.trans ht
    rw [ite_eq_left ht, ite_eq_left hsX]
    rcases eq_or_lt_of_le (exIdx_mono hE0 hE hunb hs hst) with h | h
    · rw [h, dist_rayPoint_same]
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
      · refine (ePos_lip E t s).trans (le_of_eq ?_)
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      · rw [show X - s - (X - t) = t - s by ring, abs_of_nonneg (by linarith)]
    · have hs' := exIdx_spec hE0 hunb hs
      have ht' := exIdx_spec hE0 hunb (hs.trans hst)
      have hle := hE.monotone (show exIdx E s + 1 ≤ exIdx E t by omega)
      have e1 := ePos_le E s (exIdx E s + 1)
      have e2 := ePos_le E t (exIdx E t)
      rw [abs_of_nonpos (by linarith)] at e1
      rw [abs_of_nonneg (by linarith)] at e2
      refine (dist_rayPoint_le _ _ _ _ _).trans ?_
      rw [abs_of_nonneg (le_min (ePos_nonneg E s) (by linarith)),
        abs_of_nonneg (le_min (ePos_nonneg E t) (by linarith))]
      have := min_le_left (ePos E s) (X - s)
      have := min_le_left (ePos E t) (X - t)
      linarith
  · have ht' : X < t := not_le.1 ht
    rw [ite_eq_right ht]
    by_cases hsX : s ≤ X
    · rw [ite_eq_left hsX]
      refine (dist_rayPoint_le _ _ _ _ _).trans ?_
      rw [abs_of_nonneg (le_min (ePos_nonneg E s) (by linarith)),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - X)]
      have := min_le_right (ePos E s) (X - s)
      linarith
    · rw [ite_eq_right hsX, dist_rayPoint_same, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith

/-- At the time `X ≥ 0` the run is at the origin. -/
lemma srRun_at (m : ℕ) (E : ℕ → ℝ) (X : ℝ) (r i : ℕ) : srRun m E X r i X = 0 := by
  unfold srRun
  rw [ite_eq_left le_rfl, sub_self, min_eq_right (ePos_nonneg E X), rayPoint_zero]

/-- While the depth of the excursion is at most `X - t`, the run is the walk `srBase`. -/
lemma srRun_eq_base (m : ℕ) (E : ℕ → ℝ) {X : ℝ} (r i : ℕ) {t : ℝ} (h : ePos E t ≤ X - t) :
    srRun m E X r i t = srBase m E i t := by
  have ht : t ≤ X := by linarith [ePos_nonneg E t]
  unfold srRun srBase
  rw [ite_eq_left ht, min_eq_left h]

/-! ## The strategy -/

/-- `M = 1/(1-u)`. -/
noncomputable def srM (w : MTInstance) : ℝ := 1 / (1 - w.u)

/-- The first excursion that is long enough for the target's speed: `2^(2^k) ≥ 2M + 2`. -/
noncomputable def srFirst (w : MTInstance) : ℕ := Nat.find (exists_aSeq_ge (2 * srM w + 2))

/-- The excursion on which the target is met. -/
noncomputable def srK (w : MTInstance) : ℕ :=
  if w.ray < srH w.m then srVisit (srH w.m) w.ray (srFirst w)
  else srVisit (srH w.m - 1) (w.ray - srH w.m) (srFirst w)

/-- The time at which the target is met on excursion `srK w`. -/
noncomputable def srMeet (w : MTInstance) : ℝ := (w.d + exEnd w.d (srK w)) / (1 - w.u)

/-- The time at which both robots are at the origin and know the target's ray. -/
noncomputable def srX (w : MTInstance) : ℝ :=
  if w.ray < srH w.m then 2 * srMeet w - exEnd w.d (srK w) else exEnd w.d (srK w + 1)

/-- The ratio that the strategy claims. -/
noncomputable def srRatio (w : MTInstance) : ℝ := (srX w + w.d) / w.d

/-- The **strategy**: excursions with unequal cycles, robot `0` is the sender. -/
noncomputable def srStrat : MTStrategy where
  k := 2
  senders := {0}
  γ w i t := srRun w.m (exEnd w.d) (srX w) w.ray (i : ℕ) t
  T := srRatio

/-- The facts of a well-formed instance of the variant. -/
lemma srWf {w : MTInstance} (hw : WellFormed axes_rays_two_sr_away_distance w) :
    2 ≤ w.m ∧ w.ray < w.m ∧ 1 ≤ w.d ∧ 0 ≤ w.u ∧ w.u < 1 ∧ w.toward = false ∧ w.k = 2 := by
  obtain ⟨hk, hdm, ht, hd, hu, hu1⟩ := hw
  exact ⟨hdm.1, hdm.2, hd, hu, hu1 ht, ht, hk⟩

/-- `M ≥ 1`. -/
lemma one_le_srM {w : MTInstance} (hu : 0 ≤ w.u) (hu1 : w.u < 1) : 1 ≤ srM w := by
  unfold srM
  rw [le_div_iff₀ (by linarith)]; linarith

/-- The excursion of the meeting: not before `srFirst w`, within the finder's cycle, and on the
target's ray. -/
lemma srK_spec {w : MTInstance} (hr : w.ray < w.m) :
    srFirst w ≤ srK w ∧
      ((w.ray < srH w.m ∧ srK w + 1 ≤ srFirst w + srH w.m ∧ srRay w.m 0 (srK w) = w.ray) ∨
       (¬ w.ray < srH w.m ∧ srK w + 1 ≤ srFirst w + (srH w.m - 1) ∧
          srRay w.m 1 (srK w) = w.ray)) := by
  by_cases h : w.ray < srH w.m
  · obtain ⟨h1, h2, h3⟩ := srVisit_spec h (srFirst w)
    have hK : srK w = srVisit (srH w.m) w.ray (srFirst w) := ite_eq_left h
    rw [hK]
    exact ⟨h1, Or.inl ⟨h, h2, by unfold srRay; rw [ite_eq_left rfl, h3]⟩⟩
  · have hlt : w.ray - srH w.m < srH w.m - 1 := by unfold srH at h ⊢; omega
    obtain ⟨h1, h2, h3⟩ := srVisit_spec hlt (srFirst w)
    have hK : srK w = srVisit (srH w.m - 1) (w.ray - srH w.m) (srFirst w) := ite_eq_right h
    rw [hK]
    refine ⟨h1, Or.inr ⟨h, h2, ?_⟩⟩
    unfold srRay
    rw [ite_eq_right one_ne_zero, h3]
    omega

/-- An excursion `k` with `a_k ≥ 2M + 2` is long enough to meet the target on the way out. -/
lemma srCatch {d u a : ℝ} (hd : 0 < d) (hu1 : u < 1)
    (ha : 2 * (1 / (1 - u)) + 2 ≤ a) :
    d + u * (d * (a - 2)) ≤ (1 - u) * ((d * (a ^ 2 - 2) - d * (a - 2)) / 2) := by
  have hv : 0 < 1 - u := by linarith
  have h1 : 4 - 2 * u ≤ (1 - u) * a := by
    have := mul_le_mul_of_nonneg_left ha hv.le
    have e : (1 - u) * (2 * (1 / (1 - u)) + 2) = 4 - 2 * u := by field_simp; ring
    linarith
  have hM : 0 < 1 / (1 - u) := by positivity
  have h2 : (4 - 2 * u) * (a - 1) ≤ (1 - u) * a * (a - 1) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have h3 : 1 + u * (a - 2) ≤ (1 - u) * a * (a - 1) / 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hd.le
  nlinarith

/-- The times of the run: the meeting is on the way out of excursion `srK w`, and the common
return `srX w` is after it and not after the end of the excursion. -/
lemma srTimes {w : MTInstance} (hw : WellFormed axes_rays_two_sr_away_distance w) :
    0 ≤ exEnd w.d (srK w) ∧ exEnd w.d (srK w) ≤ srMeet w ∧
      srMeet w ≤ exEnd w.d (srK w) + (exEnd w.d (srK w + 1) - exEnd w.d (srK w)) / 2 ∧
      srMeet w < exEnd w.d (srK w + 1) ∧ srMeet w ≤ srX w ∧
      2 * srMeet w ≤ srX w + exEnd w.d (srK w) ∧
      srMeet w - exEnd w.d (srK w) = w.d + w.u * srMeet w := by
  obtain ⟨-, hr, hd, hu, hu1, -, -⟩ := srWf hw
  have hd0 : 0 < w.d := by linarith
  have hv : 0 < 1 - w.u := by linarith
  have ha : 2 * (1 / (1 - w.u)) + 2 ≤ aSeq (srK w) :=
    (Nat.find_spec (exists_aSeq_ge (2 * srM w + 2))).trans (aSeq_mono (srK_spec hr).1)
  have hc := srCatch hd0 hu1 ha
  rw [← aSeq_succ] at hc
  change w.d + w.u * exEnd w.d (srK w) ≤
    (1 - w.u) * ((exEnd w.d (srK w + 1) - exEnd w.d (srK w)) / 2) at hc
  have hlt := exEnd_strictMono hd0 (Nat.lt_succ_self (srK w))
  have h0 : 0 ≤ exEnd w.d (srK w) := by
    rw [← exEnd_zero w.d]; exact exEnd_mono hd0.le (Nat.zero_le _)
  have h1 : exEnd w.d (srK w) ≤ srMeet w := by
    unfold srMeet; rw [le_div_iff₀ hv]; nlinarith
  have h2 : srMeet w ≤
      exEnd w.d (srK w) + (exEnd w.d (srK w + 1) - exEnd w.d (srK w)) / 2 := by
    unfold srMeet; rw [div_le_iff₀ hv]; nlinarith
  have h3 : srMeet w * (1 - w.u) = w.d + exEnd w.d (srK w) := by
    unfold srMeet; field_simp
  have hlt' : exEnd w.d (srK w) < exEnd w.d (srK w + 1) := hlt
  refine ⟨h0, h1, h2, by linarith, ?_, ?_, by linarith⟩
  · unfold srX; split_ifs <;> linarith
  · unfold srX; split_ifs <;> linarith

/-- The position of a target moving away. -/
lemma srTarget {w : MTInstance} (h : w.toward = false) (t : ℝ) :
    targetPos w t = rayPoint w.m w.ray (w.d + w.u * t) := by
  simp [targetPos, targetDist, h]

/-- A robot whose ray on excursion `srK w` is the target's stands on the target at `srMeet w`. -/
lemma srMet {w : MTInstance} (hw : WellFormed axes_rays_two_sr_away_distance w) (j : Fin 2)
    (hj : srRay w.m (j : ℕ) (srK w) = w.ray) : Met srStrat w j (srMeet w) := by
  obtain ⟨-, -, hd, -, -, ht, -⟩ := srWf hw
  have hd0 : 0 < w.d := by linarith
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := srTimes hw
  show srRun w.m (exEnd w.d) (srX w) w.ray (j : ℕ) (srMeet w) = targetPos w (srMeet w)
  have hp := ePos_leg (exEnd_strictMono hd0).monotone (srK w) h1 h2
  rw [srRun_eq_base _ _ _ _ (by rw [hp]; linarith), srBase,
    exIdx_eq (exEnd_zero _) (exEnd_strictMono hd0) (exEnd_unbounded hd0) (h0.trans h1) h1 h3,
    hj, hp, h6, srTarget ht]

/-- A robot that has left its walk `srBase` has learnt of a meeting with the target. -/
lemma srLearn {w : MTInstance} (hw : WellFormed axes_rays_two_sr_away_distance w) (i : Fin 2)
    {s : ℝ} (hne : srStrat.γ w i s ≠ srBase w.m (exEnd w.d) (i : ℕ) s) :
    ∃ (j : Fin 2) (v : ℝ), 0 ≤ v ∧ v ≤ s ∧
      (Learns .sr srStrat.senders (srStrat.γ w) j i v s ∧ Met srStrat w j v) := by
  obtain ⟨-, hr, -⟩ := srWf hw
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := srTimes hw
  have hX : srX w < s + ePos (exEnd w.d) s := by
    by_contra hcon
    push Not at hcon
    exact hne (srRun_eq_base _ _ _ _ (by linarith))
  rcases (srK_spec hr).2 with ⟨hray, -, hj⟩ | ⟨hray, -, hj⟩
  · have hs : srMeet w ≤ s := by
      by_contra hcon
      push Not at hcon
      have := ePos_le (exEnd w.d) s (srK w)
      rcases le_total s (exEnd w.d (srK w)) with h | h
      · rw [abs_of_nonpos (by linarith)] at this; linarith
      · rw [abs_of_nonneg (by linarith)] at this; linarith
    refine ⟨0, srMeet w, h0.trans h1, hs, ?_, srMet hw 0 hj⟩
    by_cases hi : i = 0
    · exact Or.inl (Or.inl hi.symm)
    · exact Or.inr ⟨rfl, hi, hs⟩
  · have hXe : srX w = exEnd w.d (srK w + 1) := ite_eq_right hray
    have hs : srX w ≤ s := by
      by_contra hcon
      push Not at hcon
      have := ePos_le (exEnd w.d) s (srK w + 1)
      rw [← hXe, abs_of_nonpos (by linarith)] at this
      linarith
    refine ⟨1, srMeet w, h0.trans h1, h4.trans hs, Or.inl (Or.inr ⟨srX w, h4, hs, ?_⟩),
      srMet hw 1 hj⟩
    show srRun _ _ _ _ _ _ = srRun _ _ _ _ _ _
    rw [srRun_at, srRun_at]

/-- **The strategy is admissible**: two robots, unit speed, on the star, causal with the sender
`0`. -/
theorem srStrat_admissible : Admissible axes_rays_two_sr_away_distance srStrat := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro w hw i
    obtain ⟨h0, h1, -, -, h4, -, -⟩ := srTimes hw
    have hp : ePos (exEnd w.d) 0 = 0 := by
      have := ePos_at (exEnd w.d) 0
      rwa [exEnd_zero] at this
    show srRun w.m (exEnd w.d) (srX w) w.ray (i : ℕ) 0 = 0
    rw [srRun_eq_base _ _ _ _ (by rw [hp]; linarith), srBase, hp, rayPoint_zero]
  · intro w hw i s t hs hst
    have hd0 : 0 < w.d := by linarith [(srWf hw).2.2.1]
    rw [one_mul]
    exact srRun_lip w.m (exEnd_zero _) (exEnd_strictMono hd0) (exEnd_unbounded hd0) _ _ _ hs hst
  · intro w _ i t _
    show srRun w.m (exEnd w.d) (srX w) w.ray (i : ℕ) t ∈ starPlane w.m
    unfold srRun
    split_ifs with h
    · exact ⟨_, _, rfl, le_min (ePos_nonneg _ _) (by linarith)⟩
    · exact ⟨_, _, rfl, by linarith⟩
  · intro w w' hw hw' hsame i s _ hne
    by_cases h1 : srStrat.γ w i s = srBase w.m (exEnd w.d) (i : ℕ) s
    · by_cases h2 : srStrat.γ w' i s = srBase w'.m (exEnd w'.d) (i : ℕ) s
      · exact absurd (by rw [h1, h2, hsame.2.1, hsame.2.2.1 rfl]) hne
      · obtain ⟨j, v, hv0, hvs, h⟩ := srLearn hw' i h2
        exact ⟨j, v, hv0, hvs, Or.inr h⟩
    · obtain ⟨j, v, hv0, hvs, h⟩ := srLearn hw i h1
      exact ⟨j, v, hv0, hvs, Or.inl h⟩

/-- **The strategy captures every target within its claimed ratio** `(X + d)/d`. -/
theorem srStrat_captures {w : MTInstance} (hw : WellFormed axes_rays_two_sr_away_distance w) :
    CapturesWithin srStrat w := by
  obtain ⟨-, -, hd, hu, hu1, ht, -⟩ := srWf hw
  obtain ⟨h0, h1, -, -, h4, -, -⟩ := srTimes hw
  have hv : 0 < 1 - w.u := by linarith
  have hX : 0 ≤ srX w := by linarith
  have hgt : srX w < (srX w + w.d) / (1 - w.u) := by
    rw [lt_div_iff₀ hv]; nlinarith
  refine ⟨(srX w + w.d) / (1 - w.u), by positivity, ?_, fun i => ?_⟩
  · show (srX w + w.d) / (1 - w.u) ≤ srRatio w * optTime w
    have ho : optTime w = w.d / (1 - w.u) := by simp [optTime, ht]
    rw [srRatio, ho]
    apply le_of_eq
    field_simp
  · show srRun w.m (exEnd w.d) (srX w) w.ray (i : ℕ) _ = _
    unfold srRun
    rw [ite_eq_right (not_le.2 hgt), srTarget ht]
    congr 1
    field_simp
    ring

/-! ## The ratio -/

/-- `a_n ≤ x^(2^(H+1))` for `n ≤ k₀ + H`, where `a_(k₀)` is the first `a_k ≥ x`. -/
lemma srSeq_le {x : ℝ} (hx : 2 ≤ x) {n H : ℕ} (hn : n ≤ Nat.find (exists_aSeq_ge x) + H) :
    aSeq n ≤ x ^ (2 ^ (H + 1)) := by
  have h1 := aSeq_mono hn
  rw [aSeq_add] at h1
  have h3 := pow_le_pow_left₀ (by linarith [two_le_aSeq (Nat.find (exists_aSeq_ge x))])
    (aSeq_find_le x hx) (2 ^ H)
  rw [← pow_mul, show 2 * 2 ^ H = 2 ^ (H + 1) by ring] at h3
  exact h1.trans h3

/-- **The ratio is at most `2 · 4^(2^h) · M^(2^h + 1)`**, `h = ⌊m/2⌋ + 1`. -/
theorem srRatio_le {w : MTInstance} (hw : WellFormed axes_rays_two_sr_away_distance w) :
    srRatio w ≤ 2 * 4 ^ (2 ^ srH w.m) * srM w ^ (2 ^ srH w.m + 1) := by
  obtain ⟨-, hr, hd, hu, hu1, -, -⟩ := srWf hw
  have hd0 : 0 < w.d := by linarith
  have hv : 0 < 1 - w.u := by linarith
  have hM := one_le_srM hu hu1
  have hseq : ∀ n, n ≤ srFirst w + (srH w.m - 1) → aSeq n ≤ (4 * srM w) ^ (2 ^ srH w.m) := by
    intro n hn
    have h := srSeq_le (x := 2 * srM w + 2) (by linarith) hn
    rw [show srH w.m - 1 + 1 = srH w.m by unfold srH; omega] at h
    exact h.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  have hgoal : 2 * 4 ^ (2 ^ srH w.m) * srM w ^ (2 ^ srH w.m + 1) =
      2 * srM w * (4 * srM w) ^ (2 ^ srH w.m) := by
    rw [mul_pow, pow_succ]; ring
  rw [hgoal]
  have hP : 0 ≤ (4 * srM w) ^ (2 ^ srH w.m) := by positivity
  rcases (srK_spec hr).2 with ⟨hray, hK, -⟩ | ⟨hray, hK, -⟩
  · have ha := hseq (srK w) (by omega)
    have h2 := two_le_aSeq (srK w)
    have e : srRatio w = 2 * srM w * (aSeq (srK w) - 1) - aSeq (srK w) + 3 := by
      unfold srRatio srX srMeet srM exEnd
      rw [ite_eq_left hray]
      field_simp
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 2 * srM w)
    linarith
  · have ha := hseq (srK w + 1) (by omega)
    have e : srRatio w = aSeq (srK w + 1) - 1 := by
      unfold srRatio srX exEnd
      rw [ite_eq_right hray]
      field_simp
      ring
    rw [e]
    nlinarith

/-! ## The row -/

/-- **Row 0** ([Jawhar2026Capturing], Theorem 3.4, §3.3, p. 10): for odd `m`, a sender and a
receiver that know `d` capture the target with the ratio
`O_m(M) + O_m(M^(2^((m+1)/2)+1) log² M)`, `M = 1/(1-u)`. -/
theorem obligation_Jawhar2026Capturing_rays_two_sr_away_distance_0 :
    Claims.moving_target_search.obligation_Jawhar2026Capturing_rays_two_sr_away_distance_0_at_model := by
  refine ⟨fun m => 2 * 4 ^ (2 ^ srH m) * 3 ^ (2 ^ srH m + 1), ⟨srStrat, srStrat_admissible⟩,
    trivial, trivial, trivial, ?_, ?_⟩
  · refine ⟨⟨⟨2, 3, 0, false, 1, 0⟩, rfl, ⟨by norm_num, by norm_num⟩, rfl, le_rfl, le_rfl,
      fun _ => by norm_num⟩, rfl, ⟨1, rfl⟩⟩
  rintro ⟨w, hw⟩ _ hD
  change Odd w.m at hD
  refine ⟨srStrat_captures hw, ?_⟩
  obtain ⟨-, -, -, hu, hu1, -, -⟩ := srWf hw
  have hM := one_le_srM hu hu1
  have hexp : (((w.m : ℕ) : ℝ) + 1) / 2 = ((srH w.m : ℕ) : ℝ) := by
    obtain ⟨j, hj⟩ := hD
    have : srH w.m = j + 1 := by unfold srH; omega
    rw [this, hj]; push_cast; ring
  show srRatio w ≤ 2 * 4 ^ (2 ^ srH w.m) * 3 ^ (2 ^ srH w.m + 1) * max 1 (srM w) +
    2 * 4 ^ (2 ^ srH w.m) * 3 ^ (2 ^ srH w.m + 1) *
      max 1 (srM w ^ ((2 : ℝ) ^ ((((w.m : ℕ) : ℝ) + 1) / 2) + 1) * Real.log (srM w) ^ 2)
  have hrpow : srM w ^ ((2 : ℝ) ^ ((((w.m : ℕ) : ℝ) + 1) / 2) + 1) =
      srM w ^ (2 ^ srH w.m + 1) := by
    rw [two_rpow_half hexp, ← Real.rpow_natCast (srM w) (2 ^ srH w.m + 1)]
    push_cast
    rfl
  rw [hrpow]
  have h1 := srRatio_le hw
  have h2 := mul_le_mul_of_nonneg_left (pow_le_log_bound (2 ^ srH w.m + 1) hM)
    (by positivity : (0 : ℝ) ≤ 2 * 4 ^ (2 ^ srH w.m))
  have h3 : (0 : ℝ) ≤ 2 * 4 ^ (2 ^ srH w.m) * 3 ^ (2 ^ srH w.m + 1) * max 1 (srM w) := by
    positivity
  rw [← mul_assoc] at h2
  linarith

end MobilityMatters.Survey.MovingTargetSearch.RowsRaysTwoSrAwayDistance
