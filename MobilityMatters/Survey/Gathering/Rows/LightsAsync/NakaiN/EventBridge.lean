module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore

@[expose] public section

/-!
# Project admitted runs to global Look outcomes

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Algorithm 4, p. 20 | `event_of_admitted` | PROVED (event projection) |

In the generated lights-async model, the projection retains the snapshot, travel, and
actual global outcome of a successful Look until Compute. It preserves positions and
late cycle completions.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

noncomputable def bridgeView {n : ℕ} (a : PlaneAdv n)
    (cf : Fin n → P × Fin 3) (i : Fin n) : LightView Multiplicity.none (Fin 3) n :=
  planeSnapshot.view .both
    ((planeLightSystem n .none .unlimited (.nonRigid 1) .both 3).look a cf i)

private theorem bridgeView_support {n : ℕ} (a : PlaneAdv n)
    (cf : Fin n → P × Fin 3) (i : Fin n) :
    (bridgeView a cf i).othersLights = locS (a.frames i) (Finset.univ.image cf) := by
  ext q
  change q ∈ Multiplicity.observe .none _ ↔ _
  rw [Multiplicity.observe_none_mem]
  simp only [Multiset.mem_cons, visibleColoredRobots, Multiset.mem_map,
    Finset.mem_val, visibleRobots, Finset.mem_filter, Finset.mem_univ,
    Visibility.Sees, SeesUnlimited, and_true, true_and, locS,
    Finset.image_image, Finset.mem_image, Function.comp_apply]
  constructor
  · rintro (h | ⟨j, _, h⟩)
    · exact ⟨i, h.symm⟩
    · exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases hj : j = i
    · subst j
      exact Or.inl h.symm
    · exact Or.inr ⟨j, hj, h⟩

/-- The actual output of the view rule, with its destination in global coordinates. -/
noncomputable def bridgeOut {n : ℕ} (a : PlaneAdv n)
    (cf : Fin n → P × Fin 3) (i : Fin n) : Fin 3 × P :=
  let v := bridgeView a cf i
  let result := out4L v.othersLights v.own (v.ownLight.getD cS)
  (result.1, (a.frames i).toGlobal result.2)

noncomputable abbrev bridgeAlg {n : ℕ} (F : Multiset P) := (nakaiNProg.run n).at F
noncomputable abbrev bridgeSys {n : ℕ} (F : Multiset P) :=
  PlaneAlgo.system axes_lights_async (bridgeAlg (n := n) F)
noncomputable abbrev bridgeEngine {n : ℕ} (F : Multiset P) :=
  PlaneAlgo.algorithm axes_lights_async (bridgeAlg (n := n) F)
noncomputable abbrev bridgePaths {n : ℕ} (F : Multiset P) :=
  planePaths axes_lights_async (bridgeAlg (n := n) F)
abbrev BridgeState {n : ℕ} (F : Multiset P) :=
  EState (bridgeSys (n := n) F) (planeState axes_lights_async.memory)

private theorem bridgeCompute {n : ℕ} (F : Multiset P) (a : PlaneAdv n)
    (cf : Fin n → P × Fin 3) (st : planeState axes_lights_async.memory) (i : Fin n) :
    let v := (bridgeSys F).look a cf i
    let result := (bridgeEngine F).compute st v
    result.2.1 = (bridgeOut a cf i).1 ∧
      (bridgeSys F).move a cf i result.2.2 =
        stopPoint (cf i).1 (bridgeOut a cf i).2 (a.travel i) 1 := by
  exact ⟨rfl, rfl⟩

/-- A held phase uses the snapshot and adversary of its own Look. -/
noncomputable def bridgePhase {n : ℕ} (F : Multiset P) (i : Fin n) :
    Phase (bridgeSys (n := n) F) → NPhase n
  | .idle => .idle
  | .looked a cf => .looked ((show PlaneAdv n from a).travel i) cf (bridgeOut a cf i)
  | .moving y => .moving y

noncomputable def bridgeState {n : ℕ} (F : Multiset P) (s : BridgeState (n := n) F) :
    NState n :=
  ⟨fun i => (s.conf i).1.1, fun i => (s.conf i).1.2, fun i => bridgePhase F i (s.phase i)⟩

private theorem bridgeState_ext {n : ℕ} {g g' : NState n}
    (hp : g.pos = g'.pos) (hl : g.lt = g'.lt) (hh : g.ph = g'.ph) : g = g' := by
  cases g
  cases g'
  simp_all

private theorem bridgeConf_update {n : ℕ} {F : Multiset P}
    (s : BridgeState (n := n) F) (i j : Fin n)
    (v : ((bridgeSys (n := n) F).Pos × (bridgeSys (n := n) F).Light) ×
      planeState axes_lights_async.memory) :
    Function.update s.conf i v j = if j = i then v else s.conf j :=
  Function.update_apply s.conf i v j

private theorem bridgeStep {n : ℕ} (F : Multiset P) (s : BridgeState (n := n) F)
    (a : PlaneAdv n) (ev : Ev n P) :
    bridgeState F (s.run (bridgeEngine F) (bridgePaths F) a ev) =
      eventStep (bridgeState F s) a.travel (bridgeOut a s.seen) ev := by
  have hp (i : Fin n) : (bridgeState F s).ph i = bridgePhase F i (s.phase i) := rfl
  cases ev with
  | idle => rfl
  | look i =>
    cases hi : s.phase i <;> simp only [EState.run, eventStep, hp, hi, bridgePhase]
    refine bridgeState_ext rfl rfl ?_
    funext j
    by_cases hj : j = i
    · subst j
      simp only [bridgeState, Function.update_self, bridgePhase]
      rfl
    · simp only [bridgeState, Function.update_of_ne hj]
  | compute i =>
    cases hi : s.phase i <;> simp only [EState.run, eventStep, hp, hi, bridgePhase]
    case looked held cf =>
      obtain ⟨hcolour, hmove⟩ := bridgeCompute F held cf (s.conf i).2 i
      have hwrite := planePaths_plain (PlaneAlgo.noKeep_of_axes (bridgeAlg (n := n) F) rfl)
      apply bridgeState_ext <;> funext j <;> by_cases hj : j = i
      · subst j
        dsimp only [bridgeState]
        rw [bridgeConf_update, ite_eq_left rfl]
      · dsimp only [bridgeState]
        rw [bridgeConf_update, ite_eq_right hj]
      · subst j
        dsimp only [bridgeState]
        rw [bridgeConf_update, ite_eq_left rfl]
        refine Eq.trans ((hwrite ((bridgeSys F).look held cf i) (s.conf i).1.2 _).trans hcolour) ?_
        exact (Function.update_self i _ (fun j => (s.conf j).1.2)).symm
      · dsimp only [bridgeState]
        rw [bridgeConf_update, ite_eq_right hj]
        exact (Function.update_of_ne hj _ (fun j => (s.conf j).1.2)).symm
      · subst j
        simp only [bridgeState, Function.update_self, bridgePhase, hmove]
      · simp only [bridgeState, Function.update_of_ne hj]
  | progress i q =>
    cases hi : s.phase i <;> simp only [EState.run, eventStep, hp, hi, bridgePhase]
    case moving y =>
      let onPath : P → P → P → Prop := fun x y z => z ∈ segment ℝ x y
      change bridgeState F
        (if onPath (s.conf i).1.1 y q then
          { s with conf := Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2) }
        else s) =
        if onPath (s.conf i).1.1 y q then
          { bridgeState F s with pos := Function.update (bridgeState F s).pos i q }
        else bridgeState F s
      by_cases hq : onPath (s.conf i).1.1 y q
      · simp only [ite_eq_left hq]
        refine bridgeState_ext ?_ ?_ rfl
        · funext j
          by_cases hj : j = i
          · subst j
            dsimp only [bridgeState]
            rw [bridgeConf_update, ite_eq_left rfl]
            exact (Function.update_self i q (fun j => (s.conf j).1.1)).symm
          · dsimp only [bridgeState]
            rw [bridgeConf_update, ite_eq_right hj]
            exact (Function.update_of_ne hj _ (fun j => (s.conf j).1.1)).symm
        · funext j
          dsimp only [bridgeState]
          rw [bridgeConf_update]
          split_ifs with hj
          · subst j
            rfl
          · rfl
      · simp only [ite_eq_right hq]
  | arrive i =>
    cases hi : s.phase i <;> simp only [EState.run, eventStep, hp, hi, bridgePhase]
    apply bridgeState_ext <;> funext j <;> by_cases hj : j = i
    · subst j
      dsimp only [bridgeState]
      rw [bridgeConf_update, ite_eq_left rfl]
      exact (Function.update_self i _ (fun j => (s.conf j).1.1)).symm
    · dsimp only [bridgeState]
      rw [bridgeConf_update, ite_eq_right hj]
      exact (Function.update_of_ne hj _ (fun j => (s.conf j).1.1)).symm
    · subst j
      dsimp only [bridgeState]
      rw [bridgeConf_update, ite_eq_left rfl]
    · dsimp only [bridgeState]
      rw [bridgeConf_update, ite_eq_right hj]
    · subst j
      simp only [bridgeState, Function.update_self, bridgePhase]
    · simp only [bridgeState, Function.update_of_ne hj]

private theorem bridgeLegal {n : ℕ} (F : Multiset P) (s : BridgeState (n := n) F)
    (a : PlaneAdv n) (i : Fin n) (hdet : (a.frames i).R.det = 1) :
    ∃ b, Out4 (eventSupport (bridgeState F s)) ((bridgeState F s).pos i)
      ((bridgeState F s).lt i) b (bridgeOut a s.seen i) := by
  let cf : Fin n → P × Fin 3 := s.seen
  change ∃ b, Out4 (Finset.univ.image cf) (cf i).1 (cf i).2 b (bridgeOut a cf i)
  have hi : cf i ∈ Finset.univ.image cf :=
    Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hx : (cf i).1 ∈ pts (Finset.univ.image cf) :=
    Finset.mem_image.2 ⟨cf i, hi, rfl⟩
  have hown : (bridgeView a cf i).own = (a.frames i).toLocal (cf i).1 := rfl
  have hlight : (bridgeView a cf i).ownLight = some (cf i).2 := rfl
  unfold bridgeOut
  dsimp only
  rw [bridgeView_support a cf i, hown, hlight]
  exact out4L_frame (a.frames i) hdet _ _ _ hx

theorem event_of_admitted (w : PlaneWorld) {n : ℕ} {h : w.1 = n}
    (r : PlaneEventRun axes_lights_async ((nakaiNProg.run n).at w.2.pattern))
    (d : PlaneEventCrash r)
    (hadm : parts_lights_async.eventAdmitted axes_lights_async
      (PlaneInstance.initialConf axes_lights_async ((nakaiNProg.run n).at w.2.pattern) h w.2) r d) :
    ∃ g tr out, NRun g tr out r.ev ∧ EventInitial (g 0) ∧ ∀ t, (g t).pos = r.posAt t := by
  obtain ⟨h0, hfr, hcr, hfair, -⟩ := hadm
  have hfault : AtMostFaulty 0 d.crashed := hcr
  have hcr' : d.crashed = ∅ := (Set.ncard_eq_zero hfault.1).1 (Nat.le_zero.1 hfault.2)
  have hnh (i : Fin n) : ¬ r.Halts i :=
    PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i
  let F := w.2.pattern
  let g := fun t => bridgeState F (r.state t)
  let travel := fun t => (show PlaneAdv n from r.adv t).travel
  let outcome := fun t => bridgeOut (r.adv t) (r.state t).seen
  refine ⟨g, travel, outcome, ⟨?_, ?_, ?_⟩, ?_, fun _ => rfl⟩
  · intro t
    exact bridgeStep F (r.state t) (r.adv t) (r.ev t)
  · intro t i _ _
    exact bridgeLegal F (r.state t) (r.adv t) i (PlaneUnit.withUnit.left hfr t i)
  · intro i T
    obtain ⟨t, ht, he, y, hy⟩ := hfair i (by rw [hcr']; exact Set.notMem_empty i) (hnh i) T
    refine ⟨t, ht, he, y, ?_⟩
    show bridgePhase F i ((r.state t).phase i) = _
    rw [hy]
    rfl
  · intro i
    refine ⟨?_, rfl⟩
    change (r.c₀ i).1.2 = cS
    rw [h0]
    rfl

end MobilityMatters.Survey.Gathering.NakaiN
