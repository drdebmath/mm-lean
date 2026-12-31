module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareMotion
public import MobilityMatters.Plane.FairTargetCapture

@[expose] public section

/-!
# Finite travel to fixed square vertices

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §2, p. 2 | `finishes_of_fixed_targets` | PROVED (abstract motion run with fixed targets and minimum travel 1) |

A fair completion clears each robot's old booking. During each subsequent cycle,
the distance bound applies to the booked endpoint until the robot arrives.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquareMotion

open MobilityMatters.Plane

/-- One-robot view of a motion step toward the fixed vertex `v`. Relates (position, pending booking) before to (position, pending booking) after, with a flag that holds exactly when the robot's cycle completes. `stay`: nothing changes; `book`: an idle robot books the stop point at distance at least 1 toward `v`; `travel`: it moves within the segment to its booked endpoint `p`; `finish`: it arrives at `p` and clears the booking. -/
inductive LocalStep (v : P) :
    P → Option P → Prop → P → Option P → Prop where
  | stay (x : P) (o : Option P) :
      LocalStep v x o False x o
  | book (x : P) (τ : ℝ) :
      LocalStep v x none False x (some (stopPoint x v τ 1))
  | travel (x p q : P) (hq : q ∈ segment ℝ x p) :
      LocalStep v x (some p) False q (some p)
  | finish (x p : P) :
      LocalStep v x (some p) True p none

/-- Projects a global `MotionStep` onto robot `i`. If the world target of `i` equals `v` in every frame, then the step of `i` is a `LocalStep` toward `v`, with completion flag `c = some i`. Steps of other robots are `stay`. -/
private theorem project_step {act : Finset P → P} {v : P}
    (i : Fin 4) {s s' : MotionState} {c : Option (Fin 4)}
    (hs : MotionStep act s c s')
    (h : ∀ F : Frame, worldTarget act F s.pos i = v) :
    LocalStep v (s.pos i) (s.pending i) (c = some i)
      (s'.pos i) (s'.pending i) := by
  cases hs with
  | idle =>
      simpa using (LocalStep.stay (v := v) (s.pos i) (s.pending i))
  | book j F τ hj =>
      by_cases hji : j = i
      · subst j
        simpa [hj, h F] using (LocalStep.book (v := v) (s.pos i) τ)
      · simpa [Function.update, hji, Ne.symm hji] using
          (LocalStep.stay (v := v) (s.pos i) (s.pending i))
  | progress j p q hj hq =>
      by_cases hji : j = i
      · subst j
        simpa [hj] using (LocalStep.travel (v := v) (s.pos i) p q hq)
      · simpa [Function.update, hji, Ne.symm hji] using
          (LocalStep.stay (v := v) (s.pos i) (s.pending i))
  | arrive j p hj =>
      by_cases hji : j = i
      · subst j
        simpa [hj] using (LocalStep.finish (v := v) (s.pos i) p)
      · simpa [Function.update, hji, Ne.symm hji] using
          (LocalStep.stay (v := v) (s.pos i) (s.pending i))

/-- Distance invariant with budget `a`. With no booking the robot is within `a + 1` of `v`; with booking `p` the booked endpoint is within `a` of `v`. -/
def distanceBudget (v x : P) (o : Option P) (a : ℝ) : Prop :=
  match o with
  | none => dist x v ≤ a + 1
  | some p => dist p v ≤ a

/-- A `LocalStep` preserves `distanceBudget` for any `a ≥ 0`. A completing step leaves no booking and the robot within `a` of `v`. -/
private theorem budget_step {v x y : P} {o o' : Option P} {c : Prop}
    (hs : LocalStep v x o c y o') {a : ℝ} (ha : 0 ≤ a)
    (hb : distanceBudget v x o a) :
    distanceBudget v y o' a ∧ (c → o' = none ∧ dist y v ≤ a) := by
  cases hs with
  | stay =>
      exact ⟨hb, False.elim⟩
  | book τ =>
      change dist x v ≤ a + 1 at hb
      have hbound := stopPoint_remaining_distance (p := x) (g := v) (τ := τ)
        (show (0 : ℝ) < 1 from zero_lt_one)
      exact ⟨hbound.trans (max_le ((sub_le_iff_le_add).2 hb) ha), False.elim⟩
  | travel =>
      exact ⟨hb, False.elim⟩
  | finish =>
      change dist _ v ≤ a at hb
      exact ⟨hb.trans (le_add_of_nonneg_right zero_le_one), fun _ => ⟨rfl, hb⟩⟩

/-- A completing `LocalStep` leaves no pending booking. -/
private theorem clears_booking {v x y : P} {o o' : Option P} {c : Prop}
    (hs : LocalStep v x o c y o') (hc : c) : o' = none := by
  cases hs <;> first | rfl | exact False.elim hc

/-- If the robot is at `v` and its booking is none or `v`, then after any `LocalStep` it is still at `v` with booking none or `v`. -/
private theorem stays_at_vertex {v x y : P} {o o' : Option P} {c : Prop}
    (hs : LocalStep v x o c y o') (hx : x = v)
    (ho : o = none ∨ o = some v) : y = v ∧ (o' = none ∨ o' = some v) := by
  cases hs with
  | stay =>
      exact ⟨hx, ho⟩
  | book τ =>
      rw [hx]
      have hstop : stopPoint v v τ 1 = v :=
        stopPoint_eq_target_of_dist_le zero_lt_one (by simp)
      exact ⟨rfl, Or.inr (congrArg some hstop)⟩
  | travel p q hq =>
      have hp : p = v := by simpa using ho
      rw [hx, hp] at hq
      exact ⟨by simpa only [segment_same, Set.mem_singleton_iff] using hq,
        Or.inr (congrArg some hp)⟩
  | finish =>
      exact ⟨by simpa using ho, Or.inl rfl⟩

/-- Finite travel to fixed vertices. In a fair motion run, if from time `T` on every robot's world target in every frame is the corresponding vertex of a regular polygon `z`, then each robot eventually stays at its vertex, so the run reaches `Goal`. -/
theorem finishes_of_fixed_targets {act : Finset P → P} (r : MotionRun act)
    (hf : r.Fair) (T : ℕ) (z : Config 4) (hz : IsRegularPolygon z)
    (h : ∀ t ≥ T, ∀ (F : Frame) (i : Fin 4), worldTarget act F (r.pos t) i = z i) :
    Goal r.pos := by
  have hstep (i : Fin 4) (t : ℕ) (ht : T ≤ t) :
      LocalStep (z i) (r.pos t i) ((r.state t).pending i)
        (r.completed t = some i) (r.pos (t + 1) i) ((r.state (t + 1)).pending i) :=
    project_step i (r.step t) (fun F => h t ht F i)
  have hreach (i : Fin 4) :
      ∀ n s : ℕ, T ≤ s → (r.state s).pending i = none →
        dist (r.pos s i) (z i) ≤ (n : ℝ) →
        ∃ u ≥ s, r.pos u i = z i ∧ (r.state u).pending i = none := by
    intro n
    induction n with
    | zero =>
        intro s _ he hd
        have hp : r.pos s i = z i :=
          dist_eq_zero.mp (le_antisymm (by simpa using hd) dist_nonneg)
        exact ⟨s, le_rfl, hp, he⟩
    | succ n ih =>
        intro s hs he hd
        have hbudget : ∀ u ≥ s, distanceBudget (z i) (r.pos u i)
            ((r.state u).pending i) (n : ℝ) := by
          intro u hu
          induction u, hu using Nat.le_induction with
          | base =>
              simpa [distanceBudget, he, Nat.cast_succ] using hd
          | succ u hu ihu =>
              exact (budget_step (hstep i u (hs.trans hu)) (Nat.cast_nonneg n) ihu).1
        obtain ⟨u, hu, hc⟩ := hf i s
        obtain ⟨he', hd'⟩ :=
          (budget_step (hstep i u (hs.trans hu)) (Nat.cast_nonneg n) (hbudget u hu)).2 hc
        have hsu := hu.trans (Nat.le_succ u)
        obtain ⟨w, hw, hp, he''⟩ := ih (u + 1) (hs.trans hsu) he' hd'
        exact ⟨w, hsu.trans hw, hp, he''⟩
  have hstay (i : Fin 4) : ∃ s : ℕ, ∀ t ≥ s, r.pos t i = z i := by
    obtain ⟨u, hu, hc⟩ := hf i T
    have he := clears_booking (hstep i u hu) hc
    have hu' := hu.trans (Nat.le_succ u)
    obtain ⟨n, hn⟩ := exists_nat_gt (dist (r.pos (u + 1) i) (z i))
    obtain ⟨s, hs, hp, hs0⟩ := hreach i n (u + 1) hu' he hn.le
    have hvertex : ∀ t ≥ s, r.pos t i = z i ∧
        ((r.state t).pending i = none ∨ (r.state t).pending i = some (z i)) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact ⟨hp, Or.inl hs0⟩
      | succ t ht ih =>
          exact stays_at_vertex (hstep i t (hu'.trans (hs.trans ht))) ih.1 ih.2
    exact ⟨s, fun t ht => (hvertex t ht).1⟩
  choose cutoff hcutoff using hstay
  let S := Finset.univ.sup cutoff
  have hstable (t : ℕ) (ht : S ≤ t) : r.pos t = z := by
    funext i
    exact hcutoff i t ((Finset.le_sup (Finset.mem_univ i)).trans ht)
  have hS : r.pos S = z := hstable S le_rfl
  exact formsRegularPolygon_iff.2
    ⟨S, hS.symm ▸ hz, fun t ht => (hstable t ht).trans hS.symm⟩

end MobilityMatters.Survey.UniformCircleFormation.SquareMotion
