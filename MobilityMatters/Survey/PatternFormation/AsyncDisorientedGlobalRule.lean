module

public import MobilityMatters.Survey.PatternFormation.Models.AsyncDisoriented
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Survey.PatternFormation.ChiralityGlobalRule

@[expose] public section

/-!
# Pattern formation without agreement: a global rule read in the robots' frames (split of hub task 1712)

The algorithm of [Cicerone2019Asynchronous] (§3–§4) is a rule `D F S x`: the destination, in
global coordinates, of the robot at `x` when the robots stand at the multiset `S` and the pattern
is `F`.  `IsSimEquivariant D`: the rule commutes with every similarity of the plane, reflections
included (the robots of `model_async_disoriented` agree on nothing: `frames = none`).
`globalProgram D` is the zero-colour oblivious program that reads its local view as `S` and `x`
(in local coordinates).  The lemmas below say that in every event run whose frames are admitted
(`framesOkRun`), the destination a robot moves to is `D` applied to the configuration at its last
*Look*, in global coordinates (the frame cancels), and that a held snapshot is that configuration.
They are the disoriented analogues of `ChiralityRule.looked_snapshot` / `moving_target`
(`ChiralityGlobalRule.lean`, hub task 1707).

| Statement | Lean name | Status |
| --- | --- | --- |
| a held snapshot is the configuration at the robot's last Look | `looked_snapshot` | PROVED |
| a pending move goes to `D` of the configuration at the last Look, stopped non-rigidly | `moving_target` | PROVED (for a similarity-equivariant `D`; every frame reads the plane by a similarity, so `hfr` is not needed) |

Proofs: the event-level helpers `looked_step`, `pos_step_of_not_moving`, `dist_toLocal_cr`,
`visiblePositions_unlimited` are those of `ChiralityGlobalRule.lean` (imported, hub task 6496; no copy here);
`toLocal_isSim` (every frame is a similarity) replaces the chirality determinant
argument in `move_compute`.
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule

open MobilityMatters.Assemble.Plane
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Survey.PatternFormation.Models

/-- A **global rule**: pattern `F`, configuration `S` (a multiset of points), own position `x`
↦ destination. -/
abbrev GlobalRule : Type := Multiset P → Multiset P → P → P

export MobilityMatters.Survey.PatternFormation.ChiralityRule
  (looked_step pos_step_of_not_moving dist_toLocal_cr visiblePositions_unlimited)

/-- The rule commutes with every **similarity** of the plane, reflections included (no common
chirality). -/
def IsSimEquivariant (D : GlobalRule) : Prop :=
  ∀ σ : P → P, MobilityMatters.Specs.IsSimilarity σ → ∀ (F S : Multiset P) (x : P),
    D F (S.map σ) (σ x) = σ (D F S x)

/-- The zero-colour oblivious program of the variant that applies `D` to its local view
(the strong multiplicity view read as a multiset). -/
def globalProgram (D : GlobalRule) : PlaneUniformProgram axes_async_disoriented where
  c := 1
  init := idleState axes_async_disoriented.memory
  initLight := idleLight axes_async_disoriented.memory
  compute := fun F v => (idleState axes_async_disoriented.memory,
    idleLight axes_async_disoriented.memory,
    D F (Finsupp.toMultiset (show P →₀ ℕ from
      (show planeView axes_async_disoriented.multiplicity.level
        axes_async_disoriented.memory.access 1 0 from v).seen))
      (show planeView axes_async_disoriented.multiplicity.level
        axes_async_disoriented.memory.access 1 0 from v).own)

/-- The program on a team of `k` robots and the pattern `F`. -/
abbrev globalAlgo (k : ℕ) (D : GlobalRule) (F : Multiset P) : PlaneAlgo axes_async_disoriented k :=
  ((globalProgram D).run k).at F

/-- **Every frame reads the plane by a similarity** (reflections included). -/
theorem toLocal_isSim (F : Frame) : MobilityMatters.Specs.IsSimilarity F.toLocal :=
  ⟨F.scale, F.scale_pos, dist_toLocal_cr F⟩

/-- **The destination of a *Compute* in any frame**: the frame cancels. -/
theorem move_compute {k : ℕ} (D : GlobalRule) (hD : IsSimEquivariant D) (F : Multiset P)
    (a : PlaneAdv k) (i : Fin k) (cf : Fin k → P × Unit)
    (st : planeState axes_async_disoriented.memory) :
    (PlaneAlgo.system axes_async_disoriented (globalAlgo k D F)).move a cf i
      ((PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F)).compute st
        ((PlaneAlgo.system axes_async_disoriented (globalAlgo k D F)).look a cf i)).2.2 =
      stopPoint (cf i).1 (D F (strongSnapshot (fun j => (cf j).1)) (cf i).1) (a.travel i) 1 := by
  show stopPoint (cf i).1 ((a.frames i).toGlobal (D F (Finsupp.toMultiset (Multiset.toFinsupp
    (visiblePositions .unlimited (a.frames i) (fun j => (cf j).1) i)))
      ((a.frames i).toLocal (cf i).1))) (a.travel i) 1 = _
  rw [Multiset.toFinsupp_toMultiset, visiblePositions_unlimited,
    hD _ (toLocal_isSim _), Frame.toGlobal_toLocal]

/-- **A held snapshot is the configuration at the robot's last *Look***, and the robot has not
moved since. -/
theorem looked_snapshot {k : ℕ} (D : GlobalRule) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F)) (t : ℕ) (i : Fin k)
    (a : PlaneAdv k) (cf : Fin k → P × Unit)
    (h : (r.state t).phase i = .looked a cf) :
    ∃ s < t, r.Looks s i ∧ a = r.adv s ∧ (fun j => (cf j).1) = r.posAt s ∧
      ∀ u, s < u → u ≤ t → (r.state u).phase i = .looked a cf ∧ r.posAt u i = r.posAt s i := by
  induction t with
  | zero =>
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    have h2 : ((r.state t).run (PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F))
        (Assemble.PlaneEvents.planePaths axes_async_disoriented (globalAlgo k D F)) (r.adv t)
        (r.ev t)).phase i = .looked a cf := h
    have hpos : r.posAt (t + 1) i = r.posAt t i := by
      show (((r.state t).run (PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F))
        (Assemble.PlaneEvents.planePaths axes_async_disoriented (globalAlgo k D F)) (r.adv t)
        (r.ev t)).conf i).1.1 = ((r.state t).conf i).1.1
      rcases looked_step (sys := PlaneAlgo.system axes_async_disoriented (globalAlgo k D F))
          _ _ _ _ _ i a cf h2 with h' | ⟨-, hidle, -, -⟩
      · exact pos_step_of_not_moving _ _ _ i (fun y hy => by rw [h'] at hy; cases hy)
      · exact pos_step_of_not_moving _ _ _ i (fun y hy => by rw [hidle] at hy; cases hy)
    rcases looked_step (sys := PlaneAlgo.system axes_async_disoriented (globalAlgo k D F))
        _ _ _ _ _ i a cf h2 with h' | ⟨hev, hidle, ha, hcf⟩
    · obtain ⟨s, hs, hl, ha, hc, hu⟩ := ih h'
      refine ⟨s, by omega, hl, ha, hc, fun u hsu hut => ?_⟩
      rcases Nat.lt_or_ge u (t + 1) with hu' | hu'
      · exact hu u hsu (by omega)
      · obtain rfl : u = t + 1 := by omega
        exact ⟨h, by rw [hpos]; exact (hu t (by omega) le_rfl).2⟩
    · refine ⟨t, by omega, ⟨hev, hidle⟩, ha, by subst hcf; rfl, fun u hsu hut => ?_⟩
      obtain rfl : u = t + 1 := by omega
      exact ⟨h, hpos⟩

/-- **A pending move goes to `D` of the configuration at the robot's last *Look***, in global
coordinates, stopped by the adversary as a non-rigid move (`stopPoint`, `δ = 1`), and the robot
stays on the segment from its Look position to that point. -/
theorem moving_target {k : ℕ} (D : GlobalRule) (hD : IsSimEquivariant D) (F : Multiset P)
    (r : PlaneEventRun axes_async_disoriented (globalAlgo k D F))
    (hfr : parts_async_disoriented.framesOkRun axes_async_disoriented (globalAlgo k D F) r.adv)
    (t : ℕ) (i : Fin k) (y : P) (h : (r.state t).phase i = .moving y) :
    ∃ s < t, r.Looks s i ∧
      y = stopPoint (r.posAt s i) (D F (strongSnapshot (r.posAt s)) (r.posAt s i))
        ((r.adv s).travel i) 1 ∧
      ∀ u, s < u → u ≤ t → (r.state u).phase i ≠ .idle ∧
        r.posAt u i ∈ segment ℝ (r.posAt s i) y := by
  have _u := hfr
  induction t with
  | zero =>
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    have h2 : ((r.state t).run (PlaneAlgo.algorithm axes_async_disoriented (globalAlgo k D F))
        (Assemble.PlaneEvents.planePaths axes_async_disoriented (globalAlgo k D F)) (r.adv t)
        (r.ev t)).phase i = .moving y := h
    have hposr := Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm
      axes_async_disoriented (globalAlgo k D F)) (paths := Assemble.PlaneEvents.planePaths
      axes_async_disoriented (globalAlgo k D F)) (r.state t) (r.adv t) (r.ev t) i
    change r.posAt (t + 1) i = r.posAt t i ∨ ∃ y', (r.state t).phase i = .moving y' ∧
      (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y' ∨ r.posAt (t + 1) i = y') at hposr
    rcases Assemble.PlaneEvents.EState.phase_run (alg := PlaneAlgo.algorithm
      axes_async_disoriented (globalAlgo k D F)) (paths := Assemble.PlaneEvents.planePaths
      axes_async_disoriented (globalAlgo k D F)) (r.state t) (r.adv t) (r.ev t) i
      with h3 | h3 | h3 | ⟨a, cf, h4, h3⟩
    · rw [h2] at h3
      obtain ⟨s, hs, hl, hy, hu⟩ := ih h3.symm
      refine ⟨s, by omega, hl, hy, fun u hsu hut => ?_⟩
      rcases Nat.lt_or_ge u (t + 1) with hu' | hu'
      · exact hu u hsu (by omega)
      · obtain rfl : u = t + 1 := by omega
        refine ⟨(by rw [h]; exact fun h' => by cases h'), ?_⟩
        have hmt := (hu t (by omega) le_rfl).2
        rcases hposr with hp | ⟨y', hy', hp | hp⟩
        · rw [hp]; exact hmt
        · rw [← h3] at hy'
          cases hy'
          exact (convex_segment _ _).segment_subset hmt (right_mem_segment ℝ _ _) hp
        · rw [← h3] at hy'
          cases hy'
          rw [hp]; exact right_mem_segment ℝ _ _
    · rw [h2] at h3; cases h3
    · rw [h2] at h3; cases h3
    · rw [h2] at h3
      injection h3 with h3
      obtain ⟨s, hs, hl, ha, hc, hu⟩ := looked_snapshot D F r t i a cf h4
      rw [move_compute D hD F a i cf, hc, congrFun hc i, ha] at h3
      have hpos : r.posAt (t + 1) i = r.posAt t i := by
        rcases hposr with hp | ⟨y', hy', -⟩
        · exact hp
        · rw [h4] at hy'; cases hy'
      refine ⟨s, by omega, hl, h3, fun u hsu hut => ?_⟩
      rcases Nat.lt_or_ge u (t + 1) with hu' | hu'
      · obtain ⟨hph, hp⟩ := hu u hsu (by omega)
        refine ⟨(by rw [hph]; exact fun h' => by cases h'), ?_⟩
        rw [hp]; exact left_mem_segment ℝ _ _
      · obtain rfl : u = t + 1 := by omega
        refine ⟨(by rw [h]; exact fun h' => by cases h'), ?_⟩
        rw [hpos, (hu t (by omega) le_rfl).2]; exact left_mem_segment ℝ _ _

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule
