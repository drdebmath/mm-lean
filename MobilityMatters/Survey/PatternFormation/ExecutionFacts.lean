module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Uniform

@[expose] public section

/-! # Geometry and execution facts independent of the assembled model.
Moved verbatim from PatternFormation.Scope, preserving all declaration names.
These facts use only program/run types, not the legacy engine or any model reading. -/

namespace MobilityMatters.Survey.PatternFormation.Scope

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
  MobilityMatters.Specs

/-- The frame the adversary gives every robot: origin at the robot, unit scale, identity
rotation. -/
noncomputable def homeFrame (p : P) : Frame where
  origin := p
  scale := 1
  scale_pos := one_pos
  R := 1
  orthogonal := by simp

/-! ## Uniform configurations stay uniform -/

section Uniform

variable {k : ℕ}

/-- In a uniform configuration c, where hc says every robot has the same position, visibility between any two robots does not depend on which pair is chosen: Visibility.Sees vis c a b holds exactly when Visibility.Sees vis c a' b' holds. Under unlimited visibility both sides hold; under limited visibility both distances are distances between the common position and itself. -/
theorem sees_uniform (vis : Visibility) (c : Config k) (hc : ∀ a b, c a = c b)
    (a b a' b' : Fin k) : Visibility.Sees vis c a b ↔ Visibility.Sees vis c a' b' := by
  cases vis with
  | unlimited => exact Iff.rfl
  | limited V =>
      show dist (c a) (c b) ≤ V ↔ dist (c a') (c b') ≤ V
      rw [hc a a', hc b b']

/-- In a uniform configuration c (all robots at the same position, by hc), every robot sees the same number of other robots: the cardinalities of visibleRobots vis c i and visibleRobots vis c j agree for all i j. Either every robot sees itself (hence all other robots) or no robot sees itself (hence no other robot), by sees_uniform. -/
theorem card_visibleRobots_uniform (vis : Visibility) (c : Config k) (hc : ∀ a b, c a = c b)
    (i j : Fin k) : (visibleRobots vis c i).card = (visibleRobots vis c j).card := by
  by_cases hS : Visibility.Sees vis c i i
  · have hi : visibleRobots vis c i = Finset.univ.erase i := by
      ext x
      simp only [visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      exact ⟨fun h => h.1, fun h => ⟨h, (sees_uniform vis c hc i x i i).2 hS⟩⟩
    have hj : visibleRobots vis c j = Finset.univ.erase j := by
      ext x
      simp only [visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      exact ⟨fun h => h.1, fun h => ⟨h, (sees_uniform vis c hc j x i i).2 hS⟩⟩
    rw [hi, hj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
  · have hi : visibleRobots vis c i = ∅ := by
      ext x
      simp only [visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      exact fun _ h => hS ((sees_uniform vis c hc i x i i).1 h)
    have hj : visibleRobots vis c j = ∅ := by
      ext x
      simp only [visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      exact fun _ h => hS ((sees_uniform vis c hc j x i i).1 h)
    rw [hi, hj]

/-- Mapping the visible robots of i by g collapses to a constant multiset when hg says g j = x for every robot j: the image of (visibleRobots vis c i).val under g is Multiset.replicate (visibleRobots vis c i).card x, that is, the value x repeated as many times as there are visible robots. No hypothesis on c or vis is needed beyond the definition of visibleRobots. -/
theorem map_visibleRobots_const {α : Type*} (vis : Visibility) (c : Config k) (i : Fin k)
    (g : Fin k → α) (x : α) (hg : ∀ j, g j = x) :
    (visibleRobots vis c i).val.map g = Multiset.replicate (visibleRobots vis c i).card x := by
  rw [Multiset.map_congr rfl (fun j _ => hg j), Multiset.map_const']
  rfl

/-- In a uniform configuration c (all robots at the same position, by hc), the visible positions in frame F do not depend on the observer: visiblePositions vis F c i = visiblePositions vis F c j. Every visible robot contributes the same local point F.toLocal (c i), and i and j have the same number of visible robots by card_visibleRobots_uniform. -/
theorem visiblePositions_uniform (vis : Visibility) (F : Frame) (c : Config k)
    (hc : ∀ a b, c a = c b) (i j : Fin k) :
    visiblePositions vis F c i = visiblePositions vis F c j := by
  unfold visiblePositions
  rw [map_visibleRobots_const vis c i _ (F.toLocal (c i)) (fun j' => by rw [hc j' i]),
    map_visibleRobots_const vis c j _ (F.toLocal (c i)) (fun j' => by rw [hc j' i]),
    card_visibleRobots_uniform vis c hc i j, hc i j]

/-- In a configuration c that is uniform in position (hc) and in light (hl: all robots carry the same light), the visible coloured robots in frame F do not depend on the observer: visibleColoredRobots vis F c light i = visibleColoredRobots vis F c light j. Every visible robot contributes the same pair (F.toLocal (c i), light i), and i and j have the same number of visible robots by card_visibleRobots_uniform. -/
theorem visibleColoredRobots_uniform {L : Type} (vis : Visibility) (F : Frame) (c : Config k)
    (light : Fin k → L) (hc : ∀ a b, c a = c b) (hl : ∀ a b, light a = light b) (i j : Fin k) :
    visibleColoredRobots vis F c light i = visibleColoredRobots vis F c light j := by
  unfold visibleColoredRobots
  rw [map_visibleRobots_const vis c i _ (F.toLocal (c i), light i)
      (fun j' => by rw [hc j' i, hl j' i]),
    map_visibleRobots_const vis c j _ (F.toLocal (c i), light i)
      (fun j' => by rw [hc j' i, hl j' i]),
    card_visibleRobots_uniform vis c hc i j]

/-- **The look of a uniform configuration does not depend on the robot**, when all the
robots have the same frame. -/
theorem look_uniform (d : Multiplicity) (vis : Visibility) (mv : Movement)
    (a : Common.LightAccess) (cc : ℕ) (adv : PlaneAdv k)
    (cfg : Fin k → P × planeLight a cc) (hcfg : ∀ i j, cfg i = cfg j)
    (hF : ∀ i j, adv.frames i = adv.frames j) (i j : Fin k) :
    (planeLightSystem k d vis mv a cc).look adv cfg i =
      (planeLightSystem k d vis mv a cc).look adv cfg j := by
  have hpos : ∀ a b, (fun j => (cfg j).1) a = (fun j => (cfg j).1) b :=
    fun a b => by simp only [hcfg a b]
  have hlt : ∀ a b, (fun j => (cfg j).2) a = (fun j => (cfg j).2) b :=
    fun a b => by simp only [hcfg a b]
  have hvp := visiblePositions_uniform vis (adv.frames j) _ hpos i j
  cases a with
  | none =>
      simp only [planeLightSystem]
      rw [hF i j, hcfg i j, hvp]
  | own =>
      simp only [planeLightSystem]
      rw [hF i j, hcfg i j, hvp]
  | others =>
      have hvc := visibleColoredRobots_uniform (L := Fin cc) vis (adv.frames j)
        (fun j => (cfg j).1) (fun j => (cfg j).2) hpos hlt i j
      simp only [planeLightSystem]
      rw [hF i j, hvp, hvc, hcfg i j]
  | both =>
      have hvc := visibleColoredRobots_uniform (L := Fin cc) vis (adv.frames j)
        (fun j => (cfg j).1) (fun j => (cfg j).2) hpos hlt i j
      simp only [planeLightSystem]
      rw [hF i j, hvp, hvc, hcfg i j]

/-- A move does not depend on the robot when the starting data and the adversary agree: hcfg says all robots have the same cfg (position and auxiliary data), hF says adv.frames is the same for all robots, and ht says adv.travel is the same for all robots. Then planeMove mv adv cfg i x = planeMove mv adv cfg j x for the same local destination x; ht is used only in the non-rigid case, where the stopping point also depends on the travel. -/
theorem planeMove_uniform {L : Type} (mv : Movement) (adv : PlaneAdv k)
    (cfg : Fin k → P × L) (hcfg : ∀ i j, cfg i = cfg j)
    (hF : ∀ i j, adv.frames i = adv.frames j) (ht : ∀ i j, adv.travel i = adv.travel j)
    (x : P) (i j : Fin k) : planeMove mv adv cfg i x = planeMove mv adv cfg j x := by
  cases mv with
  | rigid => simp only [planeMove, hF i j]
  | nonRigid δ => simp only [planeMove, hF i j, ht i j, hcfg i j]

/-- The adversary of the co-located start: every robot gets the home frame at its own
position, and every move reaches its destination. -/
noncomputable def homeAdv {L S : Type*} (c : Fin k → (P × L) × S) : PlaneAdv k :=
  ⟨fun i => homeFrame (c i).1.1, fun _ => 1⟩

/-- **One round of the FSYNC schedule keeps a uniform configuration uniform.** -/
theorem step_uniform (axes : PlaneAxes) (ho : axes.opacity = .transparent)
    (alg : PlaneAlgo axes k)
    (c : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (hc : ∀ i j, c i = c j) (i j : Fin k) :
    step (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) Set.univ (homeAdv c) c i =
      step (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) Set.univ
        (homeAdv c) c j := by
  have hcfg : ∀ a b, (fun j => (c j).1) a = (fun j => (c j).1) b :=
    fun a b => by simp only [hc a b]
  have hF : ∀ a b, (homeAdv c).frames a = (homeAdv c).frames b :=
    fun a b => by simp only [homeAdv, hc a b]
  have ht : ∀ a b, (homeAdv c).travel a = (homeAdv c).travel b := fun _ _ => rfl
  have hlook := look_uniform (axes.multiplicity.level) (axes.visibility.visibility)
    (axes.movement.movement) (axes.memory.access) alg.c (homeAdv c) (fun j => (c j).1)
    hcfg hF i j
  simp only [step, Set.mem_univ, ite_true]
  have hl : (PlaneAlgo.system axes alg).look (homeAdv c) (fun j => (c j).1) i =
      (PlaneAlgo.system axes alg).look (homeAdv c) (fun j => (c j).1) j := by
    rw [PlaneAlgo.look_transparent alg ho]; exact hlook
  rw [hl, hc i j]
  have hm := planeMove_uniform (axes.movement.movement) (homeAdv c) (fun j => (c j).1) hcfg hF ht
  have hm' : ∀ x, (PlaneAlgo.system axes alg).move (homeAdv c) (fun j => (c j).1) i x =
      (PlaneAlgo.system axes alg).move (homeAdv c) (fun j => (c j).1) j x := fun x => hm x i j
  rw [hm']

end Uniform

/-! ## The synchronous run of an algorithm -/

section Run

variable {k : ℕ}

/-- The configurations of the FSYNC run with the home frames. -/
noncomputable def homeConf (axes : PlaneAxes) (alg : PlaneAlgo axes k)
    (c0 : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    ℕ → Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)
  | 0 => c0
  | t + 1 => step (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) Set.univ
      (homeAdv (homeConf axes alg c0 t)) (homeConf axes alg c0 t)

/-- The FSYNC execution with the home frames. -/
noncomputable def homeExec (axes : PlaneAxes) (alg : PlaneAlgo axes k)
    (c0 : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    Execution (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) where
  conf := homeConf axes alg c0
  sched := fun _ => Set.univ
  adv := fun t => homeAdv (homeConf axes alg c0 t)
  step_eq := fun _ => rfl

/-- Uniformity of the initial configuration c0 (h0) is preserved by the FSYNC run with home frames: under transparency (ho), for every time t and all robots i j, homeConf axes alg c0 t i = homeConf axes alg c0 t j. This is induction on t, using step_uniform for each successor step. -/
theorem homeConf_uniform (axes : PlaneAxes) (ho : axes.opacity = .transparent)
    (alg : PlaneAlgo axes k)
    (c0 : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (h0 : ∀ i j, c0 i = c0 j) (t : ℕ) : ∀ i j, homeConf axes alg c0 t i = homeConf axes alg c0 t j := by
  induction t with
  | zero => exact h0
  | succ t ih => exact step_uniform axes ho alg _ ih

end Run
/-- When the starting point and the destination of a non-rigid move coincide, the stopping point is that point: stopPoint p p tau delta = p, for every travel tau and minimum progress delta. There is no distance to cover, so neither parameter can move the robot. -/
theorem stopPoint_same (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

/-- **The idle program never moves a robot**, under every adversary and every schedule. -/
theorem idle_step_pos (axes : PlaneAxes) {k : ℕ} (active : Set (Fin k)) (adv : PlaneAdv k)
    (c : Configuration (PlaneAlgo.system axes (idlePlaneAlgo axes k)) (planeState axes.memory))
    (i : Fin k) :
    (step (PlaneAlgo.system axes (idlePlaneAlgo axes k))
      (PlaneAlgo.algorithm axes (idlePlaneAlgo axes k)) active adv c i).1.1 = (c i).1.1 := by
  by_cases hi : i ∈ active
  · rw [step_active_position (PlaneAlgo.system axes (idlePlaneAlgo axes k))
      (PlaneAlgo.algorithm axes (idlePlaneAlgo axes k)) active adv c hi]
    have hdest : ((PlaneAlgo.algorithm axes (idlePlaneAlgo axes k)).compute (c i).2
        ((PlaneAlgo.system axes (idlePlaneAlgo axes k)).look adv (fun j => (c j).1) i)).2.2 =
        (adv.frames i).toLocal (c i).1.1 := by
      obtain ⟨body, scheduler, memory, frames, movement, multiplicity, visibility, opacity,
        faults, faultBudget, algorithm, ids, crashAllButOne⟩ := axes
      cases memory <;> cases opacity <;> rfl
    rw [hdest]
    show planeMove axes.movement.movement adv (fun j => (c j).1) i
      ((adv.frames i).toLocal (c i).1.1) = (c i).1.1
    cases axes.movement.movement with
    | rigid => exact Frame.toGlobal_toLocal _ _
    | nonRigid δ =>
        show stopPoint (c i).1.1 ((adv.frames i).toGlobal ((adv.frames i).toLocal (c i).1.1))
          (adv.travel i) δ = (c i).1.1
        exact (congrArg (fun D => stopPoint ((c i).1.1 : P) D (adv.travel i) δ)
          (Frame.toGlobal_toLocal (adv.frames i) ((c i).1.1 : P))).trans (stopPoint_same _ _ _)
  · simp only [step, hi, ite_false]

/-- In a fault-free run of the idle program, the positions never change. -/
theorem idle_positions_const (axes : PlaneAxes) {k : ℕ}
    (e : PlaneRun axes (idlePlaneAlgo axes k)) (hnf : NoFaults e) (t : ℕ) (i : Fin k) :
    (e.conf t i).1.1 = (e.conf 0 i).1.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [hnf t i]
      exact (idle_step_pos axes (e.sched t) (e.adv t) (e.conf t) i).trans ih


end MobilityMatters.Survey.PatternFormation.Scope
