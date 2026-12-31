module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquarePlans
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareMotion
public import Mathlib.Analysis.Convex.Between

@[expose] public section

/-!
# Cautious square-formation policies: the one-step interface

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §4 (p. 4, cautious moves) and §5 (pp. 5–6, proof of Theorem 8) | `maneuvers_of_policy` | PROVED (CONDITIONAL: `CautiousPolicy act`), but vacuous: no `act` satisfies `CautiousPolicy` |

**Superseded.** No rule satisfies `CautiousPolicy` (hub task #1270, checked in Lean outside the library, on a
Thin Hexagon start), so `maneuvers_of_policy` says nothing. `mamino_maneuvers` is proved through
`AsyncSquarePolicyTwo.lean` instead, whose invariant keeps an escape that is already booked. This file is kept
for the record; the text below describes the first design.

`mamino_maneuvers` (hub task #739) asks for one local rule `act` with four properties over every
asynchronous `MotionRun`. This file reduces the two run-level safety and rank properties to
one-step facts about the rule. Only the waypoint property and liveness stay as they were.

The invariant is `Booked`: every booked endpoint lies on the segment from the robot's
current position to a waypoint that the *current* configuration gives it. The waypoint can be
computed in any frame. `booked_step` shows that a step preserves the invariant when the rule
satisfies `keep_self` and `keep_other`. On a run with `Booked`, every position change moves one
robot `j` to a point `q` on `[x j, w]`, where `w` is a waypoint of the current configuration
(`step_pos`). Safety (`safe`) and rank (`rank`) therefore only need to be checked for such single
moves.

`safe` and `rank` are also *necessary* for conjuncts 2 and 3 of `mamino_maneuvers`. A run can
start at any injective `x` with nothing booked. Robot `j` books with `τ = 1` and is moved by
`progress` to any `q` on `[x j, worldTarget act F x j]`. Its rank after that step is
`classOf (update x j q) + 1`, or `2` exactly when `classOf x = 2` and the new class is `5`. So
the only extra design requirements are `keep_self` and `keep_other`. They say that a waypoint
does not recede along its line while another robot moves along its own waypoint segment, or while
the robot itself moves toward it. This is the paper's requirement that critical points be frozen
or growing: a "frozen thin-hexagon boundary" (§5, p. 6, Scissors case) and "safe zones get longer"
(Lemma 5, p. 6).

## Design hazards (from the #739 handoff, notes 6515–6516) and where they sit

1. *Stop at the first class change* (p. 4: "making each moving robot stop at the first critical
   point it encounters"). An Orthogonal configuration formed in the middle of a stale move breaks
   the rank. Here this is `rank` for single moves together with `keep_*`. A sole mover's
   waypoint must not lie beyond the first point where the class would drop to `1`.
2. *Infimum critical points.* If the class-changing set on a path is not closed, stopping at its
   infimum makes the next waypoint equal to the position. The robot then never progresses. This
   is not a safety issue (`keep_self` holds trivially) but a liveness issue: it sits in `live`.
3. *Reflection-symmetric beacon tie* (Thin Hexagon, same side, both robots on the bisector).
   `worldTarget` may depend on the frame. `Booked` therefore quantifies over frames, and
   `keep_other` must hold for every frame `G` of the other robot. A rule that sends only the
   robot nearer the main diagonal first meets `safe`: equal heights together with a tie in
   distance sums force equal positions.
4. *Paired moves.* Each robot's waypoint is computed from its own snapshot. `keep_other` is exactly
   the condition that a partner's move along its segment never pulls the waypoint back. The pair
   positions then never cross a boundary that either robot's rule respects.
5. *The Thin Hexagon to Scissors exit.* This is the only allowed class increase (`rank`). The
   class of the adjacent-beacon trapezoid is a separate lemma (sibling subtask).
6. *Per-class liveness* is the field `live`. It may use `Booked` along the run, which
   `run_booked` supplies.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicy

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquareMotion

/-- The rank of `SquareManeuvers.maneuverRank`, repeated here so that this file does not import
the file that states `mamino_maneuvers`. The two definitions have the same body. -/
noncomputable def policyRank {act : Finset P → P} (r : MotionRun act) (t : ℕ) : ℕ := by
  classical
  exact if classOf (r.pos t) = 1 then 1
    else if ∃ s < t, classOf (r.pos s) = 2 ∧ classOf (r.pos (s + 1)) = 5 then 2
    else classOf (r.pos t) + 1

/-- Every booked endpoint lies between the robot and one of its current waypoints. -/
def Booked (act : Finset P → P) (s : MotionState) : Prop :=
  ∀ (i : Fin 4) (p : P), s.pending i = some p →
    ∃ F : Frame, p ∈ segment ℝ (s.pos i) (worldTarget act F s.pos i)

/-- One-step requirements on a local rule for four robots. `waypoint` and `live` are conjuncts
1 and 4 of `mamino_maneuvers`. `safe` and `rank` are necessary for conjuncts 2 and 3. The
`keep_*` fields are the design condition that waypoints never recede. -/
structure CautiousPolicy (act : Finset P → P) : Prop where
  waypoint : ∀ (x : Config 4) (F : Frame) (i : Fin 4), Function.Injective x →
    PaperWaypoint x i (worldTarget act F x i)
  safe : ∀ (x : Config 4) (j : Fin 4) (F : Frame) (q : P), Function.Injective x →
    q ∈ segment ℝ (x j) (worldTarget act F x j) → Function.Injective (Function.update x j q)
  rank : ∀ (x : Config 4) (j : Fin 4) (F : Frame) (q : P), Function.Injective x →
    q ∈ segment ℝ (x j) (worldTarget act F x j) →
    classOf (Function.update x j q) ≤ classOf x ∨
      (classOf x = 2 ∧ classOf (Function.update x j q) = 5)
  keep_self : ∀ (x : Config 4) (j : Fin 4) (F : Frame) (q : P), Function.Injective x →
    q ∈ segment ℝ (x j) (worldTarget act F x j) →
    ∃ G : Frame, worldTarget act F x j ∈
      segment ℝ q (worldTarget act G (Function.update x j q) j)
  keep_other : ∀ (x : Config 4) (j : Fin 4) (F : Frame) (q : P) (i : Fin 4) (G : Frame),
    Function.Injective x → q ∈ segment ℝ (x j) (worldTarget act F x j) → i ≠ j →
    ∃ G' : Frame, worldTarget act G x i ∈
      segment ℝ (x i) (worldTarget act G' (Function.update x j q) i)
  live : ∀ (r : MotionRun act), r.Fair → (∀ t, Function.Injective (r.pos t)) →
    (∀ t, Booked act (r.state t)) →
    ∀ T, (∀ t ≥ T, policyRank r t = policyRank r T) →
    ∃ U ≥ T, ∃ z : Config 4, IsRegularPolygon z ∧
      ∀ t ≥ U, ∀ (F : Frame) (i : Fin 4), worldTarget act F (r.pos t) i = z i

/-- Under `Booked`, a step either keeps every position or moves one robot along a segment
toward one of its current waypoints. -/
theorem step_pos {act : Finset P → P} {s s' : MotionState} {c : Option (Fin 4)}
    (hs : MotionStep act s c s') (hb : Booked act s) :
    s'.pos = s.pos ∨ ∃ (j : Fin 4) (F : Frame) (q : P),
      q ∈ segment ℝ (s.pos j) (worldTarget act F s.pos j) ∧
        s'.pos = Function.update s.pos j q := by
  cases hs with
  | idle => exact Or.inl rfl
  | book i F τ hi => exact Or.inl rfl
  | progress i p q hp hq =>
    obtain ⟨F, hF⟩ := hb i p hp
    exact Or.inr ⟨i, F, q, mem_segment_iff_wbtw.2
      ((mem_segment_iff_wbtw.1 hF).trans_left (mem_segment_iff_wbtw.1 hq)), rfl⟩
  | arrive i p hp =>
    obtain ⟨F, hF⟩ := hb i p hp
    exact Or.inr ⟨i, F, p, hF, rfl⟩

/-- A step preserves `Booked` for a cautious policy. -/
theorem booked_step {act : Finset P → P} (h : CautiousPolicy act) {s s' : MotionState}
    {c : Option (Fin 4)} (hs : MotionStep act s c s') (hinj : Function.Injective s.pos)
    (hb : Booked act s) : Booked act s' := by
  cases hs with
  | idle => exact hb
  | book i F τ hi =>
    intro k p hp
    dsimp only at hp ⊢
    by_cases hk : k = i
    · rw [hk, Function.update_self, Option.some.injEq] at hp
      rw [hk]
      subst hp
      exact ⟨F, stopPoint_mem_segment _ _ _ _⟩
    · rw [Function.update_of_ne hk] at hp
      exact hb k p hp
  | progress i p q hp hq =>
    obtain ⟨F, hF⟩ := hb i p hp
    have hw : Wbtw ℝ (s.pos i) p (worldTarget act F s.pos i) := mem_segment_iff_wbtw.1 hF
    have hqp : Wbtw ℝ (s.pos i) q p := mem_segment_iff_wbtw.1 hq
    have hqW : q ∈ segment ℝ (s.pos i) (worldTarget act F s.pos i) :=
      mem_segment_iff_wbtw.2 (hw.trans_left hqp)
    intro k p' hp'
    dsimp only at hp' ⊢
    by_cases hk : k = i
    · rw [hk] at hp' ⊢
      rw [hp, Option.some.injEq] at hp'
      subst hp'
      obtain ⟨G, hG⟩ := h.keep_self s.pos i F q hinj hqW
      refine ⟨G, ?_⟩
      rw [Function.update_self]
      exact mem_segment_iff_wbtw.2
        ((mem_segment_iff_wbtw.1 hG).trans_left (hw.trans_left_right hqp))
    · obtain ⟨F', hF'⟩ := hb k p' hp'
      obtain ⟨G', hG'⟩ := h.keep_other s.pos i F q k F' hinj hqW hk
      refine ⟨G', ?_⟩
      rw [Function.update_of_ne hk]
      exact mem_segment_iff_wbtw.2
        ((mem_segment_iff_wbtw.1 hG').trans_left (mem_segment_iff_wbtw.1 hF'))
  | arrive i p hp =>
    obtain ⟨F, hF⟩ := hb i p hp
    intro k p' hp'
    dsimp only at hp' ⊢
    by_cases hk : k = i
    · rw [hk, Function.update_self] at hp'
      cases hp'
    · rw [Function.update_of_ne hk] at hp'
      obtain ⟨F', hF'⟩ := hb k p' hp'
      obtain ⟨G', hG'⟩ := h.keep_other s.pos i F p k F' hinj hF hk
      refine ⟨G', ?_⟩
      rw [Function.update_of_ne hk]
      exact mem_segment_iff_wbtw.2
        ((mem_segment_iff_wbtw.1 hG').trans_left (mem_segment_iff_wbtw.1 hF'))

/-- `Booked` holds along every run as long as the positions stay injective. -/
theorem run_booked {act : Finset P → P} (h : CautiousPolicy act) (r : MotionRun act) :
    ∀ t, (∀ s ≤ t, Function.Injective (r.pos s)) → Booked act (r.state t) := by
  intro t
  induction t with
  | zero =>
    intro _ i p hp
    rw [r.init i] at hp
    cases hp
  | succ t ih =>
    intro hinj
    exact booked_step h (r.step t) (hinj t (Nat.le_succ t))
      (ih fun s hs => hinj s (Nat.le_succ_of_le hs))

/-- The one-step class condition gives a nonincreasing `policyRank`. -/
theorem rank_step {act : Finset P → P} (r : MotionRun act) (t : ℕ)
    (h0 : Function.Injective (r.pos t)) (h1 : Function.Injective (r.pos (t + 1)))
    (key : classOf (r.pos (t + 1)) ≤ classOf (r.pos t) ∨
      (classOf (r.pos t) = 2 ∧ classOf (r.pos (t + 1)) = 5)) :
    policyRank r (t + 1) ≤ policyRank r t := by
  have hv1 : 1 ≤ classOf (r.pos (t + 1)) := (classOf_valid h1).1
  have hv0 : 1 ≤ classOf (r.pos t) := (classOf_valid h0).1
  have hnew : classOf (r.pos t) = 2 → classOf (r.pos (t + 1)) = 5 →
      ∃ s < t + 1, classOf (r.pos s) = 2 ∧ classOf (r.pos (s + 1)) = 5 :=
    fun h2 h5 => ⟨t, Nat.lt_succ_self t, h2, h5⟩
  have hmono : (∃ s < t, classOf (r.pos s) = 2 ∧ classOf (r.pos (s + 1)) = 5) →
      ∃ s < t + 1, classOf (r.pos s) = 2 ∧ classOf (r.pos (s + 1)) = 5 :=
    fun ⟨s, hs, hc⟩ => ⟨s, Nat.lt_succ_of_lt hs, hc⟩
  unfold policyRank
  by_cases a0 : classOf (r.pos t) = 1
  · rw [if_pos a0]
    have a1 : classOf (r.pos (t + 1)) = 1 := by
      rcases key with k | ⟨k2, _⟩ <;> omega
    rw [if_pos a1]
  · rw [if_neg a0]
    by_cases a1 : classOf (r.pos (t + 1)) = 1
    · rw [if_pos a1]
      split_ifs <;> omega
    · rw [if_neg a1]
      by_cases f0 : ∃ s < t, classOf (r.pos s) = 2 ∧ classOf (r.pos (s + 1)) = 5
      · rw [if_pos f0, if_pos (hmono f0)]
      · rw [if_neg f0]
        by_cases f1 : ∃ s < t + 1, classOf (r.pos s) = 2 ∧ classOf (r.pos (s + 1)) = 5
        · rw [if_pos f1]
          omega
        · rw [if_neg f1]
          rcases key with k | ⟨k2, k5⟩
          · omega
          · exact absurd (hnew k2 k5) f1

/-- A cautious policy has the four properties of `mamino_maneuvers` (with `policyRank`, which is
definitionally `maneuverRank`). -/
theorem maneuvers_of_policy {act : Finset P → P} (h : CautiousPolicy act) :
    (∀ (x : Config 4) (F : Frame) (i : Fin 4), Function.Injective x →
        PaperWaypoint x i (worldTarget act F x i)) ∧
      (∀ (r : MotionRun act) (t : ℕ),
        (∀ s ≤ t, Function.Injective (r.pos s)) → Function.Injective (r.pos (t + 1))) ∧
      (∀ (r : MotionRun act), (∀ t, Function.Injective (r.pos t)) →
        ∀ t, policyRank r (t + 1) ≤ policyRank r t) ∧
      (∀ (r : MotionRun act), r.Fair → (∀ t, Function.Injective (r.pos t)) →
        ∀ T, (∀ t ≥ T, policyRank r t = policyRank r T) →
        ∃ U ≥ T, ∃ z : Config 4, IsRegularPolygon z ∧
          ∀ t ≥ U, ∀ (F : Frame) (i : Fin 4), worldTarget act F (r.pos t) i = z i) := by
  refine ⟨h.waypoint, ?_, ?_, ?_⟩
  · intro r t hinj
    have h0 : Function.Injective (r.state t).pos := hinj t le_rfl
    change Function.Injective (r.state (t + 1)).pos
    rcases step_pos (r.step t) (run_booked h r t hinj) with he | ⟨j, F, q, hq, he⟩
    · rw [he]
      exact h0
    · rw [he]
      exact h.safe _ j F q h0 hq
  · intro r hinj t
    apply rank_step r t (hinj t) (hinj (t + 1))
    have h0 : Function.Injective (r.state t).pos := hinj t
    change classOf (r.state (t + 1)).pos ≤ classOf (r.state t).pos ∨
      (classOf (r.state t).pos = 2 ∧ classOf (r.state (t + 1)).pos = 5)
    rcases step_pos (r.step t) (run_booked h r t fun s _ => hinj s) with he | ⟨j, F, q, hq, he⟩
    · rw [he]
      exact Or.inl le_rfl
    · rw [he]
      exact h.rank _ j F q h0 hq
  · intro r hf hinj T hT
    exact h.live r hf hinj (fun t => run_booked h r t fun s _ => hinj s) T hT

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicy
