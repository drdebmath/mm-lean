module

public import MobilityMatters.Survey.MutualVisibility.Models.FatFsync
public import MobilityMatters.Survey.UniformCircleFormation.Models.FatAsyncLimited

@[expose] public section

/-!
# Fat robot routing

| Source | Lean declarations | Status |
| --- | --- | --- |
| Sharma2018Fat §2, Alsaedi2022Fat §2, hub #718 | `touching_start_admitted`, `touching_start_rejected` | PROVED (engine sanity) |
| Sharma2018Fat §2, Alsaedi2022Fat §2, hub #718 | `touching_run_contact` | PROVED (engine sanity) |
| Mondal2020Uniform §4.1, hub #718 | `range_looks`, `range_world_admitted` | PROVED (engine sanity) |
| Hub #1482 range adapter | `range_measures` | PROVED (engine sanity) |

The Sharma route has strict initial separation. The Alsaedi route uses the
displayed nonoverlap inequality, in radius units. Alsaedi also calls contact
a collision. The engine sanity checks concern the chosen inequality.
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.UniformCircleFormation.Models

noncomputable section

def touching : Config 2 := ![!₂[0, 0], !₂[2, 0]]

private theorem touching_dist : dist (touching 0) (touching 1) = 2 := by
  have hs : dist (touching 0) (touching 1) ^ 2 = 4 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ((0 - 2 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2) = 4
    norm_num
  have hnon : 0 ≤ dist (touching 0) (touching 1) := dist_nonneg
  nlinarith

private theorem touching_fat : FatConfig touching := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact le_of_eq touching_dist.symm
  · rw [dist_comm]
    exact le_of_eq touching_dist.symm
  · exact (hij rfl).elim

def touchingWorld : PlaneWorld :=
  ⟨2, { start := touching, pattern := 0 }⟩

def alsaediAxes : PlaneAxes :=
  { axes_fat_fsync with fatBoundarySight := true }

def alsaediParts : Compose.Parts :=
  { parts_fat_fsync with
    body := Assumptions.Model.Body.Fat.boundaryMeaning
    goal := Assumptions.Family.MutualVisibility.Goal.boundaryMeaning goal_fat_fsync }

def sharmaParts : Compose.Parts :=
  parts_fat_fsync.withStrictFatStart

/-- Equality at the diameter threshold passes the Alsaedi start route. -/
theorem touching_start_admitted :
    (alsaediParts.readings alsaediAxes goal_fat_fsync (some .touchAllowed)).wellFormed
      touchingWorld :=
  ⟨le_rfl, touching_fat, FatConfig.injective touching_fat⟩

/-- Equality at the diameter threshold fails the Sharma start route. -/
theorem touching_start_rejected :
    ¬ (sharmaParts.readings axes_fat_fsync goal_fat_fsync (some .noTouch)).wellFormed
      touchingWorld := by
  intro h
  have hs : StrictFatConfig touching := h.2.2.2
  have hsep := hs 0 1 (by decide)
  rw [touching_dist] at hsep
  exact (lt_irrefl _) hsep

def globalAdv (k : ℕ) : PlaneAdv k :=
  ⟨fun _ => compassFrame, fun _ => 1⟩

def touchingRun : PlaneRun alsaediAxes (idlePlaneAlgo alsaediAxes 2) where
  conf := fun _ => PlaneInstance.initialConf alsaediAxes (idlePlaneAlgo alsaediAxes 2)
    rfl touchingWorld.2
  sched := fun _ => Set.univ
  adv := fun _ => globalAdv 2

private theorem touchingRun_admitted (rule : ContactRule) :
    Compose.Admitted (alsaediParts.readings alsaediAxes goal_fat_fsync (some rule))
      (PlaneProgram.ofAlgo (idlePlaneAlgo alsaediAxes 2)) rfl touchingWorld.2 touchingRun := by
  refine ⟨rfl, fun _ => rfl, ⟨fun _ _ => ?_, fun _ _ => rfl⟩, ?_⟩
  · trivial
  · change NoFaults touchingRun
    intro t i
    have hmove := Compose.idlePlaneAlgo_stay alsaediAxes 2 (touchingRun.adv t)
      (fun j => (touchingRun.conf t j).1) i (touchingRun.conf t i).2
    have hi : i ∈ touchingRun.sched t := Set.mem_univ i
    simp only [RelaxedExecution.FollowsStep, Common.step, hi, ite_true]
    exact Prod.ext (Prod.ext hmove.symm rfl) rfl

/-- The engine admits this idle FSYNC run under the scheduler, frame and fault
constraints. Its boundary-sight goal passes with touching allowed and fails
when the same goal reading requires strict swept separation. -/
theorem touching_run_contact :
    (∃ e : PlaneRun alsaediAxes (idlePlaneAlgo alsaediAxes 2),
      Compose.Admitted (alsaediParts.readings alsaediAxes goal_fat_fsync (some .touchAllowed))
        (PlaneProgram.ofAlgo (idlePlaneAlgo alsaediAxes 2)) rfl touchingWorld.2 e ∧
      (alsaediParts.readings alsaediAxes goal_fat_fsync (some .touchAllowed)).goalRun 2 _ e 0 ∧
      ¬ (alsaediParts.readings alsaediAxes goal_fat_fsync (some .noTouch)).goalRun 2 _ e 0) := by
  refine ⟨touchingRun, touchingRun_admitted _, ⟨?_, ?_⟩, ?_⟩
  · change (∀ t : ℕ, FatConfig touching) ∧
      ∃ t : ℕ, ∀ i j, i ≠ j → SeesFatBoundary touching i j
    refine ⟨fun _ => touching_fat, 0, fun i j hij => ?_⟩
    apply seesFatBoundary_of_openSegment (touching_fat i j hij)
    intro l hli hlj
    have : False := by
      fin_cases l <;> fin_cases i <;> fin_cases j <;> contradiction
    exact this.elim
  · exact collisionFreeRun_constant_touchAllowed touching_fat
  · intro h
    have hs : CollisionFreeRun .noTouch (fun _ => touching) := h.2
    have hsep : 2 < dist (touching 0) (touching 1) :=
      hs 0 0 1 (by decide) _ (left_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _)
    rw [touching_dist] at hsep
    exact (lt_irrefl _) hsep

-- The coordinator 2b routes only this source variant through the range adapter.
def ucfRangeAxes : PlaneAxes :=
  { axes_fat_async_limited with unit := .known }

abbrev limited := Assumptions.Model.Visibility.Limited.meaning

def ucfRange : Model :=
  Compose.composeRangeT ucfRangeAxes goal_fat_async_limited parts_fat_async_limited limited
    (some .touchAllowed)

def ucfIdle : ucfRange.Algo := by
  refine ⟨⟨PlaneProgram.ofAlgo (idlePlaneAlgo ucfRangeAxes 0), ?_⟩, ?_⟩
  · intro k hk
    exact parts_fat_async_limited.admitsIdle ucfRangeAxes goal_fat_async_limited rfl k hk
  · intro V k hk
    exact ({ parts_fat_async_limited with visibility := limited V.val } : Compose.Parts).admitsIdle
      (ucfRangeAxes.withVisibilityRange V.val) goal_fat_async_limited rfl k hk

def ucfWorld (c : Config 3) (hc : FatConfig c) (V : Compose.FatVisibilityRange) :
    ucfRange.World :=
  ⟨V, ⟨⟨3, ⟨c, 0⟩⟩, le_rfl, hc, FatConfig.injective hc⟩⟩

/-- One uniform program is admitted on actual well-formed three-robot worlds
at two different legal ranges. Overlapping discs are rejected at both ranges. -/
theorem range_world_admitted :
    ∃ w w' : ucfRange.World, w.1.val = 3 ∧ w'.1.val = 4 ∧
      ucfRange.admits ucfIdle w ∧ ucfRange.admits ucfIdle w' ∧
      ucfRange.teamAt ucfIdle w = 3 ∧ ucfRange.teamAt ucfIdle w' = 3 ∧
      ¬ ∃ bad : ucfRange.World, bad.2.val.1 = 3 ∧
        ∀ i : Fin bad.2.val.1, bad.2.val.2.start i = 0 := by
  obtain ⟨c, hc, _, _⟩ := seesFatBoundary_strict
  refine ⟨ucfWorld c (fun i j hij => (hc i j hij).le) ⟨3, by norm_num⟩,
    ucfWorld c (fun i j hij => (hc i j hij).le) ⟨4, by norm_num⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rintro ⟨bad, hteam, hz⟩
  have hf : FatConfig bad.2.val.2.start := bad.2.property.2.1
  let i := Fin.cast hteam.symm (0 : Fin 3)
  let j := Fin.cast hteam.symm (1 : Fin 3)
  have hij : i ≠ j := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  have hsep := hf i j hij
  rw [hz, hz, dist_self] at hsep
  norm_num at hsep

-- Use a lighted boundary-sight route to exercise the generic adapter's palette
-- and verify the contents of the actual opaque Look on a three-robot world.
def lightRangeAxes : PlaneAxes :=
  alsaediAxes.withVisibilityRange 1

def lightRange : Model :=
  Compose.composeRangeT lightRangeAxes goal_fat_fsync
    { alsaediParts with visibility := limited 1 } limited (some .touchAllowed)

def elevenColourProgram : PlaneUniformProgram lightRangeAxes where
  c := 11
  init := idleState .lights
  initLight := (0 : Fin 11)
  compute := fun _ v => (idleState .lights, (0 : Fin 11), v.own)

def lightProgram : lightRange.Algo := by
  refine ⟨⟨elevenColourProgram, ?_⟩, ?_⟩
  · intro k hk
    exact ⟨lightConstraint_both _, fun _ _ _ _ => rfl, hk⟩
  · intro V k hk
    exact ⟨lightConstraint_both _, fun _ _ _ _ => rfl, hk⟩

def lightWorld {k : ℕ} (c : Config k) (hc : FatConfig c) (hk : TeamOk goal_fat_fsync.team k)
    (V : Compose.FatVisibilityRange) : lightRange.World :=
  ⟨V, ⟨⟨k, ⟨c, 0⟩⟩, hk, hc, FatConfig.injective hc⟩⟩

def lightLook (V : Compose.FatVisibilityRange) (c : Config 3) : Finset P :=
  let axes := lightRangeAxes.withVisibilityRange V.val
  let alg := (PlaneUniformProgram.run (lightProgram.val.val.withVisibilityRange V.val) 3).at 0
  ((PlaneAlgo.system axes alg).look (globalAdv 3) (fun i => (c i, alg.initLight)) 0).seen

private theorem lightLook_iff (c : Config 3) (hc : Function.Injective c)
    (V : Compose.FatVisibilityRange) :
    c 1 ∈ lightLook V c ↔ dist (c 0) (c 1) ≤ V.val ∧ SeesFatBoundary c 0 1 := by
  classical
  change c 1 ∈ Multiplicity.observe .none
    (sightPositions (.limited V.val) (fun c i j => SeesFatBoundary c i j) compassFrame c 0) ↔ _
  rw [Multiplicity.observe_none_mem]
  simp only [sightPositions, compassFrame_toLocal, Multiset.mem_cons, Multiset.mem_map]
  have hne : (1 : Fin 3) ≠ 0 := by decide
  simp only [show c 1 ≠ c 0 from fun h => hne (hc h), false_or, Finset.mem_val]
  have hmem : (∃ a ∈ sightRobots (.limited V.val) (@SeesFatBoundary 3) c 0, c a = c 1) ↔
      (1 : Fin 3) ∈ sightRobots (.limited V.val) (@SeesFatBoundary 3) c 0 := by
    exact ⟨fun ⟨a, ha, he⟩ => hc he ▸ ha, fun h => ⟨1, h, rfl⟩⟩
  rw [hmem]
  rw [sightRobots, Finset.mem_filter, visibleRobots, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Visibility.Sees, SeesLimited]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hne, h.1⟩, h.2⟩⟩

/-- A third disc blocks centre sight, but boundary sight shows the robot at
exactly the world's range. In the same configuration the opaque Look hides it
at a smaller legal range. -/
theorem range_looks :
    ∃ w w' : lightRange.World, ∃ (c : Config 3) (hf : FatConfig c),
      w = lightWorld c hf (Nat.le_succ 2) w.1 ∧
      w' = lightWorld c hf (Nat.le_succ 2) w'.1 ∧
      w.1.val = dist (c 0) (c 1) ∧ w'.1.val < w.1.val ∧
      (∃ x ∈ openSegment ℝ (c 0) (c 1), x ∈ Metric.closedBall (c 2) 1) ∧
      c 1 ∈ lightLook w.1 c ∧ c 1 ∉ lightLook w'.1 c := by
  obtain ⟨c, hs, hb, hblock⟩ := seesFatBoundary_strict
  have hf : FatConfig c := fun i j hij => (hs i j hij).le
  have hdist := hs 0 1 (by decide)
  let large : Compose.FatVisibilityRange := ⟨dist (c 0) (c 1), hdist⟩
  let small : Compose.FatVisibilityRange := ⟨(2 + dist (c 0) (c 1)) / 2, by linarith⟩
  refine ⟨lightWorld c hf (Nat.le_succ 2) large, lightWorld c hf (Nat.le_succ 2) small, c, hf,
    rfl, rfl, rfl, ?_, hblock, ?_, ?_⟩
  · change (2 + dist (c 0) (c 1)) / 2 < dist (c 0) (c 1)
    linarith
  · exact (lightLook_iff c (FatConfig.injective hf) large).2 ⟨le_rfl, hb⟩
  · intro h
    have hle := ((lightLook_iff c (FatConfig.injective hf) small).1 h).1
    change dist (c 0) (c 1) ≤ (2 + dist (c 0) (c 1)) / 2 at hle
    linarith

/-- The palette (including its program-level measure) survives range
specialization. The run's team count depends on the world. -/
theorem range_measures :
    ∃ w w' : lightRange.World,
      lightRange.admits lightProgram w ∧ lightRange.admits lightProgram w' ∧
      lightRange.colours lightProgram = 11 ∧
      lightRange.coloursAt lightProgram w = 11 ∧ lightRange.coloursAt lightProgram w' = 11 ∧
      lightRange.teamAt lightProgram w = 2 ∧ lightRange.teamAt lightProgram w' = 3 ∧
      ¬ ∃ n, ∀ v, lightRange.admits lightProgram v → lightRange.teamAt lightProgram v = n := by
  obtain ⟨c, hs, _, _⟩ := seesFatBoundary_strict
  let V : Compose.FatVisibilityRange := ⟨3, by norm_num⟩
  let pair := lightWorld touching touching_fat (le_rfl : 2 ≤ 2) V
  let triple := lightWorld c (fun i j hij => (hs i j hij).le) (Nat.le_succ 2) V
  refine ⟨pair, triple, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rintro ⟨n, h⟩
  have h2 : 2 = n := h pair rfl
  have h3 : 3 = n := h triple rfl
  omega

end

end MobilityMatters.Assemble.Plane
