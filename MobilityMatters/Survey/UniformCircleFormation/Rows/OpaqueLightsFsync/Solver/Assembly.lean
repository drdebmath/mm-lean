module

public import MobilityMatters.Survey.UniformCircleFormation.Models.OpaqueLightsFsync
public import Mathlib.Analysis.Convex.Independent

@[expose] public section

/-!
# UCF opaque lights FSYNC (hub task #1884 split): assembly

Stub.  From the finishing map (`FinishMap.lean`) and the complete-visibility interface
(`CompleteVisibility.lean`), stated here as hypotheses, the O(1)-colour O(1)-round solver of
`Solver.lean` ([Feletti2018Opaque] sect. 5 p. 330).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models

/-- In a convex-independent configuration, every robot sees every other robot under opaque visibility: no third robot lies on the open segment between two robots, since it would then be in the convex hull of the others. -/
private theorem assembly_sees {k : ℕ} {cfg : Config k} (h : ConvexIndependent ℝ cfg)
    (i j : Fin k) : SeesOpaque cfg i j := by
  intro l hli hlj hseg
  let s : Set (Fin k) := {a | a ≠ l}
  have hi : cfg i ∈ cfg '' s := ⟨i, Ne.symm hli, rfl⟩
  have hj : cfg j ∈ cfg '' s := ⟨j, Ne.symm hlj, rfl⟩
  exact (h s l (segment_subset_convexHull hi hj
    (openSegment_subset_segment ℝ _ _ hseg))) rfl

open Classical in
/-- For a convex-independent configuration, the set of positions a robot sees (itself included) in its local frame `f` is exactly the image of all robot positions under `f.toLocal`. -/
private theorem assembly_seen {k : ℕ} (cfg : Config k) (h : ConvexIndependent ℝ cfg)
    (f : Frame) (i : Fin k) :
    (sightPositions .unlimited SeesOpaque f cfg i).toFinset =
      (Finset.univ.image cfg).image f.toLocal := by
  have hvis (j : Fin k) :
      j ∈ sightRobots .unlimited SeesOpaque cfg i ↔ j ≠ i := by
    simp [sightRobots, visibleRobots, Visibility.Sees, SeesUnlimited, assembly_sees h]
  rw [Finset.image_image]
  ext x
  simp only [Multiset.mem_toFinset, sightPositions, Multiset.mem_cons, Multiset.mem_map,
    Finset.mem_val, hvis, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro (rfl | ⟨j, _, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hji : j = i
    · subst j
      exact Or.inl rfl
    · exact Or.inr ⟨j, hji, rfl⟩

/-- The light view of robot `i` under unlimited opaque visibility: the adversary-chosen local look at positions and colours `cfg`, re-indexed as a view without multiplicity. -/
noncomputable abbrev assemblyView {k c : ℕ} (adv : PlaneAdv k)
    (cfg : Fin k → P × Fin c) (i : Fin k) : LightView Common.Multiplicity.none (Fin c) 0 :=
  reindexPlaneView (planeSnapshot.view .both
    (sightLook k .none .unlimited .both c SeesOpaque adv cfg i))

/-- In an FSYNC, fault-free run of a uniform program, every robot is activated each round, so its next position and colour are the program's `compute` output on its assemblyView, with the position mapped back through its frame. -/
private theorem assembly_step {k : ℕ} {p : PlaneUniformProgram axes_opaque_lights_fsync}
    {B : Multiset P} (r : PlaneRun axes_opaque_lights_fsync ((p.run k).at B))
    (hs : Schedule.IsFSync r.sched) (hf : Common.NoFaults r) (t : ℕ) (i : Fin k) :
    let v := assemblyView (r.adv t) (fun j => (r.conf t j).1) i
    (r.conf (t + 1) i).1 =
      (((r.adv t).frames i).toGlobal (p.compute B v).2.2, (p.compute B v).2.1) := by
  have hi : i ∈ r.sched t := by rw [hs t]; trivial
  have hstep := hf t i
  unfold Common.RelaxedExecution.FollowsStep at hstep
  rw [hstep]
  simp only [Common.step, ite_eq_left hi]
  rfl

/- [Feletti2018Opaque], §5, p. 330, motivates the two-phase construction.
PROVED (CONDITIONAL on the complete-visibility interface and the equivariant finishing map).
The finish uses one additional rigid FSYNC round, with the palette supplied by the interface. -/
open Classical in
/-- Assembly of the O(1)-colour, O(1)-round solver for UCF with opaque lights under FSYNC. Given an equivariant finishing map `F` sending convex-independent injective configurations (n ≥ 3) to a regular polygon (`hfin`), and a complete-visibility program that, under the composed model, turns all lights to `d` after `C₀` rounds with distinct, convex-independent positions (`hcv`), it builds an algorithm that uses boundedly many colours, is time-bounded by `C₀ + 1` and solves the problem on every admitted world with at least 3 robots, and some such world exists. -/
theorem assemble
    (hfin : ∃ F : Finset P → P → P,
        (∀ (f : Frame) (S : Finset P) (x : P),
          F (S.image f.toLocal) (f.toLocal x) = f.toLocal (F S x)) ∧
        (∀ (n : ℕ) (c : Config n), 3 ≤ n → Function.Injective c → ConvexIndependent ℝ c →
          Survey.UniformCircleFormation.IsRegularPolygon
            (fun i => F (Finset.univ.image c) (c i))))
    (hcv : ∃ (cv : PlaneUniformProgram axes_opaque_lights_fsync) (C₀ : ℕ) (d e : Fin cv.c), d ≠ e ∧
        ∀ (g : Multiset P →
            planeView (axes_opaque_lights_fsync.multiplicity.level)
              (axes_opaque_lights_fsync.memory.access) cv.c 0 →
            planeState axes_opaque_lights_fsync.memory ×
              planeLight axes_opaque_lights_fsync.memory.access cv.c × P),
        ∀ (k : ℕ), 3 ≤ k → ∀ (w : PlaneInstance k), Function.Injective w.start →
        ∀ (e' : PlaneRun axes_opaque_lights_fsync
            ((PlaneUniformProgram.run
              ({ cv with
                  compute := fun F v =>
                    if (show LightView Common.Multiplicity.none (Fin cv.c) 0 from v).ownLight = some d ∨
                        (show LightView Common.Multiplicity.none (Fin cv.c) 0 from v).ownLight = some e
                    then g F v else cv.compute F v } : PlaneUniformProgram axes_opaque_lights_fsync)
              k).at w.pattern)),
          Compose.Admitted (parts_opaque_lights_fsync.readings axes_opaque_lights_fsync
              goal_opaque_lights_fsync) _ rfl w e' →
          (∀ t < C₀, ∀ i, (e'.conf t i).1.2 ≠ d ∧ (e'.conf t i).1.2 ≠ e) ∧
          (∀ i, (e'.conf C₀ i).1.2 = d) ∧
          Function.Injective (fun i => (show P from (e'.conf C₀ i).1.1)) ∧
          ConvexIndependent ℝ (fun i => (show P from (e'.conf C₀ i).1.1))) :
    ∃ u : model_opaque_lights_fsync.Algo, ∃ K C : ℕ,
      (∀ w : model_opaque_lights_fsync.World, model_opaque_lights_fsync.admits u w →
        3 ≤ model_opaque_lights_fsync.teamAt u w →
          model_opaque_lights_fsync.coloursAt u w ≤ K ∧
          model_opaque_lights_fsync.timeBounded u w ∧
          model_opaque_lights_fsync.time u w ≤ C ∧
          model_opaque_lights_fsync.Solves u w) ∧
      ∃ w : model_opaque_lights_fsync.World, model_opaque_lights_fsync.admits u w ∧
        3 ≤ model_opaque_lights_fsync.teamAt u w := by
  obtain ⟨F, hframe, hpolygon⟩ := hfin
  obtain ⟨cv, C₀, d, e, hde, hcv⟩ := hcv
  let g (_ : Multiset P) (v : LightView Common.Multiplicity.none (Fin cv.c) 0) :
      (ℕ → Bool) × Fin cv.c × P :=
    (fun _ => false, e, if v.ownLight = some d then F v.seen v.own else v.own)
  let p : PlaneUniformProgram axes_opaque_lights_fsync :=
    { cv with compute := fun B v =>
        if (show LightView Common.Multiplicity.none (Fin cv.c) 0 from v).ownLight = some d ∨
            (show LightView Common.Multiplicity.none (Fin cv.c) 0 from v).ownLight = some e
        then g B v else cv.compute B v }
  let R := parts_opaque_lights_fsync.readings axes_opaque_lights_fsync goal_opaque_lights_fsync
  let u : model_opaque_lights_fsync.Algo :=
    ⟨p, fun k hk => ⟨Common.lightConstraint_both _, fun _ _ _ _ => rfl, hk⟩⟩
  have hanonymous (k : ℕ) (B : Multiset P) :
      AnonymousRobots (fun _ : Fin k => ((p.run k).at B).compute) := fun _ _ => rfl
  have finished (k : ℕ) (hk : 3 ≤ k) (w : PlaneInstance k) (hw : Function.Injective w.start)
      (r : PlaneRun axes_opaque_lights_fsync ((p.run k).at w.pattern))
      (hr : Compose.Admitted R (p.run k) rfl w r) (T : ℕ) (hT : C₀ + 1 ≤ T) :
      FinishedAt (fun t i => (r.conf t i).1.1) T := by
    obtain ⟨_, hd, hinj, hconv⟩ := hcv g k hk w hw r hr
    have hs : Schedule.IsFSync r.sched := hr.2.1
    have hf : Common.NoFaults r := hr.2.2.2
    let pos : ℕ → Config k := fun t i => (r.conf t i).1.1
    have advance (t : ℕ) (i : Fin k) :
        let f := (r.adv t).frames i
        let v := assemblyView (r.adv t) (fun j => (r.conf t j).1) i
        (r.conf t i).1.2 = d ∨ (r.conf t i).1.2 = e →
        (r.conf (t + 1) i).1 =
          (f.toGlobal (if (r.conf t i).1.2 = d then F v.seen v.own else v.own), e) := by
      dsimp only
      intro hc
      rw [assembly_step r hs hf t i]
      let v := assemblyView (r.adv t) (fun j => (r.conf t j).1) i
      have hv : v.ownLight = some (r.conf t i).1.2 := rfl
      change (((r.adv t).frames i).toGlobal (p.compute w.pattern v).2.2,
          (p.compute w.pattern v).2.1) =
        (((r.adv t).frames i).toGlobal
          (if (r.conf t i).1.2 = d then F v.seen v.own else v.own), e)
      rcases hc with hd' | he'
      · have hopt : v.ownLight = some d := hv.trans (congrArg some hd')
        rw [ite_eq_left hd']
        simp [p, g, hopt]
        rfl
      · have hopt : v.ownLight = some e := hv.trans (congrArg some he')
        have hn : (r.conf t i).1.2 ≠ d := fun h => hde (h.symm.trans he')
        rw [ite_eq_right hn]
        simp [p, g, hopt, Ne.symm hde]
        rfl
    have finishStep (i : Fin k) :
        (r.conf (C₀ + 1) i).1 = (F (Finset.univ.image (pos C₀)) (pos C₀ i), e) := by
      let f := (r.adv C₀).frames i
      have hv := assembly_seen (pos C₀) hconv f i
      have hstep := advance C₀ i (Or.inl (hd i))
      rw [ite_eq_left (hd i)] at hstep
      change (r.conf (C₀ + 1) i).1 =
        (f.toGlobal (F (sightPositions .unlimited SeesOpaque f (pos C₀) i).toFinset
          (f.toLocal (pos C₀ i))), e) at hstep
      rw [hv, hframe, Frame.toGlobal_toLocal] at hstep
      exact hstep
    have stayStep (t : ℕ) (i : Fin k) (he : (r.conf t i).1.2 = e) :
        (r.conf (t + 1) i).1 = (r.conf t i).1 := by
      have hstep := advance t i (Or.inr he)
      rw [ite_eq_right (fun h => hde (h.symm.trans he))] at hstep
      change (r.conf (t + 1) i).1 =
        (((r.adv t).frames i).toGlobal (((r.adv t).frames i).toLocal (pos t i)), e) at hstep
      rw [Frame.toGlobal_toLocal] at hstep
      exact hstep.trans (Prod.ext rfl he.symm)
    have settled (t : ℕ) (ht : C₀ + 1 ≤ t) (i : Fin k) :
        (r.conf t i).1 = (r.conf (C₀ + 1) i).1 := by
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t _ ih =>
        have he : (r.conf t i).1.2 = e := congrArg Prod.snd (ih.trans (finishStep i))
        exact (stayStep t i he).trans ih
    have hpos (t : ℕ) (ht : C₀ + 1 ≤ t) : pos t = pos (C₀ + 1) :=
      funext fun i => congrArg Prod.fst (settled t ht i)
    have hreg : IsRegularPolygon (pos (C₀ + 1)) := by
      have hpos' : pos (C₀ + 1) = fun i => F (Finset.univ.image (pos C₀)) (pos C₀ i) :=
        funext fun i => congrArg Prod.fst (finishStep i)
      rw [hpos']
      exact hpolygon k (pos C₀) hk hinj hconv
    change FinishedAt pos T
    exact ⟨(hpos T hT).symm ▸ hreg,
      fun t ht => (hpos t (hT.trans ht)).trans (hpos T hT).symm⟩
  have hnoev : ¬ R.events := by
    intro h
    have hh : PlaneScheduler.fsync = PlaneScheduler.async := h.1
    cases hh
  let runAt := Compose.uniformRun axes_opaque_lights_fsync goal_opaque_lights_fsync R
    (parts_opaque_lights_fsync.admitsIdle axes_opaque_lights_fsync goal_opaque_lights_fsync rfl) u
  have hrun (k : ℕ) (hk : 3 ≤ k) :
      runAt () k = ⟨k, p.run k, u.2 k hk⟩ := by
    exact dite_eq_left (show TeamOk goal_opaque_lights_fsync.team k from hk)
  refine ⟨u, cv.c, C₀ + 1, ?_, ?_⟩
  · intro w _ hk
    change 3 ≤ w.val.1 at hk
    have hstart : Function.Injective w.val.2.start := w.property.2.2
    have hbound : Compose.TimeBound R (p.run w.val.1) w.val (C₀ + 1) := by
      intro h r hr T hE
      have hs : Schedule.IsFSync r.sched := hr.2.1
      have hT := (epochsBetween_fsync_iff (by omega : 0 < w.val.1) hs).mp hE
      exact finished _ hk w.val.2 hstart r hr T (by omega)
    let M := Compose.modelOf axes_opaque_lights_fsync goal_opaque_lights_fsync R
    change M.colours (runAt () w.val.1) ≤ cv.c ∧ M.timeBounded (runAt () w.val.1) w ∧
      M.time (runAt () w.val.1) w ≤ C₀ + 1 ∧ M.Solves (runAt () w.val.1) w
    rw [hrun _ hk]
    simp only [M, Compose.modelOf, ite_eq_right hnoev]
    refine ⟨le_rfl, ⟨C₀ + 1, hbound⟩, ?_, trivial, ?_⟩
    · rw [Compose.leastBound, dite_eq_left ⟨C₀ + 1, hbound⟩]
      exact Nat.find_min' _ hbound
    · intro h r hinit hs hfr hf
      exact goal_iff_finishedAt.mpr
        ⟨C₀ + 1, finished _ hk w.val.2 hstart r ⟨hinit, hs, hfr, hf⟩ _ le_rfl⟩
  · let start : Config 3 := Specs.ngonVertex 0 1 0
    let w : model_opaque_lights_fsync.World :=
      ⟨⟨3, ⟨start, 0⟩⟩, le_rfl, trivial, fun _ _ h => ngonVertex_injective 0 (by norm_num) h⟩
    refine ⟨w, ?_, le_rfl⟩
    change (runAt () 3).1 = 3
    rw [hrun 3 le_rfl]

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver
