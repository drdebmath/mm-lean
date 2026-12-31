module

public import MobilityMatters.Assemble.Plane.EventCore
public import MobilityMatters.Plane.FairTargetCapture
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# Capture of one robot by a fixed point, in an event run of the plane

Hub task #1164 (part of #772), subtask B: an engine-generic lemma.  If, from some time on, every
*Compute* of robot `i` sets its target to the non-rigid stop (minimum step `1`) on the way to
one fixed point `g`, the move in progress at that time already heads along the segment to `g`,
and `i` completes infinitely many cycles, then `i` reaches `g` and stays there.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.3, the capture step of Lemmas 6-7 / Theorem 3 (a robot that keeps moving towards a fixed point by at least the minimum step reaches it) | `capture` | PROVED (engine-generic: any axes, any program, over the ASYNC event runs) |

Proof: the invariant "a target in progress lies on the segment from the robot to `g`" holds from
`T₀` on (`inv_from`); hence the distance to `g` never increases (`dist_antitone`); between two
completed cycles there is a *Compute* after `T₀` whose target is `stopPoint (pos) g τ 1`
(`compute_before`), so each second completion lowers the distance by `1` or to `0`
(`stopPoint_remaining_distance`); after `⌈dist⌉` such rounds the robot is at `g`.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Assemble.PlaneEvents

/-- A point of the segment from `x` to `g` is no farther from `g` than `x`. -/
theorem dist_le_of_mem_seg {x z g : P} (h : z ∈ segment ℝ x g) : dist z g ≤ dist x g := by
  have := dist_add_dist_of_mem_segment h
  linarith [dist_nonneg (x := x) (y := z)]

/-- A robot that is moving after an event was moving to the same target before it, or the event
was its *Compute* on a snapshot it held. -/
theorem phase_moving_step {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (j : Fin k) (y : P)
    (h : (r.state (t + 1)).phase j = .moving y) :
    (r.state t).phase j = .moving y ∨
      (r.ev t = .compute j ∧ ∃ a cf, (r.state t).phase j = .looked a cf) := by
  have h' : ((r.state t).run (PlaneAlgo.algorithm axes alg)
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg) (r.adv t) (r.ev t)).phase j
        = .moving y := h
  generalize r.state t = s at h' ⊢
  generalize r.ev t = e at h' ⊢
  generalize r.adv t = adv at h'
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl h'
  · simp only [EState.run] at h'
    split at h'
    · dsimp only at h'
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at h'
        cases h'
      · rw [Function.update_of_ne hji] at h'
        exact Or.inl h'
    · exact Or.inl h'
  · simp only [EState.run] at h'
    split at h'
    · next a cf hph =>
      dsimp only at h'
      by_cases hji : j = i
      · subst hji
        exact Or.inr ⟨rfl, a, cf, hph⟩
      · rw [Function.update_of_ne hji] at h'
        exact Or.inl h'
    · exact Or.inl h'
  · simp only [EState.run] at h'
    split at h'
    · split at h' <;> (try dsimp only at h') <;> exact Or.inl h'
    · exact Or.inl h'
  · simp only [EState.run] at h'
    split at h'
    · dsimp only at h'
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at h'
        cases h'
      · rw [Function.update_of_ne hji] at h'
        exact Or.inl h'
    · exact Or.inl h'

/-- One step of the invariant: the target in progress stays on the segment to `g`, and the
distance to `g` does not increase. -/
theorem inv_step {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (i : Fin k) (g : P) (T₀ : ℕ)
    (hcomp : ∀ t ≥ T₀, r.ev t = .compute i → ∀ a cf, (r.state t).phase i = .looked a cf →
      ∃ τ : ℝ, (r.state (t + 1)).phase i = .moving (stopPoint (r.posAt t i) g τ 1))
    (t : ℕ) (ht : T₀ ≤ t)
    (hinv : ∀ y : P, (r.state t).phase i = .moving y → y ∈ segment ℝ (r.posAt t i) g) :
    (∀ y : P, (r.state (t + 1)).phase i = .moving y → y ∈ segment ℝ (r.posAt (t + 1) i) g) ∧
      dist (r.posAt (t + 1) i) g ≤ dist (r.posAt t i) g := by
  have hpos : r.posAt (t + 1) i = r.posAt t i ∨ ∃ y : P, (r.state t).phase i = .moving y ∧
      (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y ∨ r.posAt (t + 1) i = y) :=
    EState.pos_run (alg := PlaneAlgo.algorithm axes alg)
      (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
      (r.state t) (r.adv t) (r.ev t) i
  refine ⟨?_, ?_⟩
  · intro y' hy'
    rcases phase_moving_step r t i y' hy' with hm | ⟨hev, a, cf, hl⟩
    · rcases hpos with h | ⟨y, hy, h | h⟩
      · rw [h]; exact hinv y' hm
      · rw [hm] at hy
        have hyy : y' = y := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy
        subst hyy
        exact mem_segment_iff_wbtw.2
          ((mem_segment_iff_wbtw.1 (hinv y' hm)).trans_left_right (mem_segment_iff_wbtw.1 h))
      · rw [hm] at hy
        have hyy : y' = y := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy
        subst hyy
        rw [h]
        exact left_mem_segment ℝ y' g
    · obtain ⟨τ, hτ⟩ := hcomp t ht hev a cf hl
      rw [hτ] at hy'
      have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy'
      rw [← hyy]
      rcases hpos with h | ⟨y, hy, -⟩
      · rw [h]; exact stopPoint_mem_segment _ _ _ _
      · rw [hl] at hy; cases hy
  · rcases hpos with h | ⟨y, hy, h | h⟩
    · rw [h]
    · have hyseg := hinv y hy
      exact dist_le_of_mem_seg
        ((convex_segment (r.posAt t i) g).segment_subset (left_mem_segment ℝ _ g) hyseg h)
    · rw [h]
      exact dist_le_of_mem_seg (hinv y hy)

/-- The invariant holds from `T₀` on. -/
theorem inv_from {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (i : Fin k) (g : P) (T₀ : ℕ)
    (hstart : ∀ y, (r.state T₀).phase i = .moving y → y ∈ segment ℝ (r.posAt T₀ i) g)
    (hcomp : ∀ t ≥ T₀, r.ev t = .compute i → ∀ a cf, (r.state t).phase i = .looked a cf →
      ∃ τ : ℝ, (r.state (t + 1)).phase i = .moving (stopPoint (r.posAt t i) g τ 1)) :
    ∀ t ≥ T₀, ∀ y : P, (r.state t).phase i = .moving y → y ∈ segment ℝ (r.posAt t i) g := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hstart
  | succ t ht ih => exact (inv_step r i g T₀ hcomp t ht ih).1

/-- The distance to `g` never increases from `T₀` on. -/
theorem dist_antitone {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (i : Fin k) (g : P) (T₀ : ℕ)
    (hstart : ∀ y, (r.state T₀).phase i = .moving y → y ∈ segment ℝ (r.posAt T₀ i) g)
    (hcomp : ∀ t ≥ T₀, r.ev t = .compute i → ∀ a cf, (r.state t).phase i = .looked a cf →
      ∃ τ : ℝ, (r.state (t + 1)).phase i = .moving (stopPoint (r.posAt t i) g τ 1))
    (t : ℕ) (ht : T₀ ≤ t) : ∀ u ≥ t, dist (r.posAt u i) g ≤ dist (r.posAt t i) g := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact le_rfl
  | succ u hu ih =>
    exact ((inv_step r i g T₀ hcomp u (ht.trans hu)
      (inv_from r i g T₀ hstart hcomp u (ht.trans hu))).2).trans ih

/-- After a completed cycle the robot waits. -/
theorem idle_after_complete {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (i : Fin k) (h : r.Completes t i) :
    (r.state (t + 1)).phase i = .idle := by
  obtain ⟨hev, y, hy⟩ := h
  have h' : ((r.state t).run (PlaneAlgo.algorithm axes alg)
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg) (r.adv t) (.arrive i)).phase i
        = .idle := by
    simp [EState.run, hy]
  rw [← hev] at h'
  exact h'

/-- A target held at time `t`, after the robot waited at time `t₁ + 1`, was set by a *Compute*
at some time `s` in between. -/
theorem compute_before {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (i : Fin k) (t₁ : ℕ)
    (hidle : (r.state (t₁ + 1)).phase i = .idle) :
    ∀ t ≥ t₁ + 1, ∀ y : P, (r.state t).phase i = .moving y →
      ∃ s, t₁ + 1 ≤ s ∧ s < t ∧ r.ev s = .compute i ∧
        (∃ a cf, (r.state s).phase i = .looked a cf) ∧ (r.state (s + 1)).phase i = .moving y := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro y hy
    rw [hidle] at hy
    cases hy
  | succ t ht ih =>
    intro y hy
    rcases phase_moving_step r t i y hy with hm | ⟨hev, hl⟩
    · obtain ⟨s, hs1, hs2, hs3⟩ := ih y hm
      exact ⟨s, hs1, by omega, hs3⟩
    · exact ⟨t, ht, by omega, hev, hl, hy⟩

/-- From any time `T ≥ T₀` on, the distance to `g` later drops by `1`, or to `0`. -/
theorem drop {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (i : Fin k) (g : P) (T₀ : ℕ)
    (hstart : ∀ y, (r.state T₀).phase i = .moving y → y ∈ segment ℝ (r.posAt T₀ i) g)
    (hcomp : ∀ t ≥ T₀, r.ev t = .compute i → ∀ a cf, (r.state t).phase i = .looked a cf →
      ∃ τ : ℝ, (r.state (t + 1)).phase i = .moving (stopPoint (r.posAt t i) g τ 1))
    (hfair : ∀ T, ∃ t ≥ T, r.Completes t i) (T : ℕ) (hT : T₀ ≤ T) :
    ∃ T' ≥ T, dist (r.posAt T' i) g ≤ max (dist (r.posAt T i) g - 1) 0 := by
  obtain ⟨t₁, ht₁, hc₁⟩ := hfair T
  obtain ⟨t₂, ht₂, hc₂⟩ := hfair (t₁ + 1)
  have hidle := idle_after_complete r t₁ i hc₁
  obtain ⟨hev₂, y, hy₂⟩ := hc₂
  obtain ⟨s, hs1, hs2, hsev, ⟨a, cf, hl⟩, hs⟩ := compute_before r i t₁ hidle t₂ ht₂ y hy₂
  obtain ⟨τ, hτ⟩ := hcomp s (by omega) hsev a cf hl
  rw [hτ] at hs
  have hy : stopPoint (r.posAt s i) g τ 1 = y := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hs
  have harr : r.posAt (t₂ + 1) i = y := by
    have h := EState.pos_arrive (alg := PlaneAlgo.algorithm axes alg)
      (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
      (r.state t₂) (r.adv t₂) i hy₂
    rw [← hev₂] at h
    exact h
  refine ⟨t₂ + 1, by omega, ?_⟩
  rw [harr, ← hy]
  have hmono := dist_antitone r i g T₀ hstart hcomp T hT s (by omega)
  calc dist (stopPoint (r.posAt s i) g τ 1) g ≤ max (dist (r.posAt s i) g - 1) 0 :=
        stopPoint_remaining_distance one_pos
    _ ≤ max (dist (r.posAt T i) g - 1) 0 := max_le_max (by linarith) le_rfl

theorem capture {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (i : Fin k) (g : P) (T₀ : ℕ)
    (hstart : ∀ y, (r.state T₀).phase i = .moving y → y ∈ segment ℝ (r.posAt T₀ i) g)
    (hcomp : ∀ t ≥ T₀, r.ev t = .compute i → ∀ a cf, (r.state t).phase i = .looked a cf →
      ∃ τ : ℝ, (r.state (t + 1)).phase i = .moving (stopPoint (r.posAt t i) g τ 1))
    (hfair : ∀ T, ∃ t ≥ T, r.Completes t i) :
    ∃ T, ∀ t ≥ T, r.posAt t i = g := by
  have hiter : ∀ m : ℕ, ∃ T ≥ T₀,
      dist (r.posAt T i) g ≤ max (dist (r.posAt T₀ i) g - m) 0 := by
    intro m
    induction m with
    | zero => exact ⟨T₀, le_rfl, by simp⟩
    | succ m ih =>
      obtain ⟨T, hT, hd⟩ := ih
      obtain ⟨T', hT', hd'⟩ := drop r i g T₀ hstart hcomp hfair T hT
      refine ⟨T', hT.trans hT', hd'.trans ?_⟩
      push_cast
      rcases le_total (dist (r.posAt T₀ i) g - m) 0 with h | h
      · rw [max_eq_right h] at hd
        exact le_trans (max_le (by linarith) le_rfl) (le_max_right _ _)
      · rw [max_eq_left h] at hd
        exact max_le_max (by linarith) le_rfl
  obtain ⟨T, hT, hd⟩ := hiter ⌈dist (r.posAt T₀ i) g⌉₊
  have hle : dist (r.posAt T₀ i) g - (⌈dist (r.posAt T₀ i) g⌉₊ : ℝ) ≤ 0 := by
    linarith [Nat.le_ceil (dist (r.posAt T₀ i) g)]
  rw [max_eq_right hle] at hd
  refine ⟨T, fun t ht => ?_⟩
  have h := (dist_antitone r i g T₀ hstart hcomp T hT t ht).trans hd
  exact dist_le_zero.1 h

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture
