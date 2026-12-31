module

public import MobilityMatters.Survey.Gathering.LightsSimEvents
public import MobilityMatters.Survey.Gathering.LightsAsyncSolves

@[expose] public section

/-!
# SIM-for-Unfair with the three-colour rule solves `lights-async` (rows 60 and 62)

`proof/gathering-lights-async.md`.  The **uniform program** `simProg` (nine colours: SIM phase ×
rule colour) of the generated model `model_lights_async` (true ASYNC event runs, non-rigid
`δ = 1`, chirality, no multiplicity detection, every team `k ≥ 3`): its *Compute*, read in global
coordinates, is `LightsSim.simOut` (the robot's frame is a similarity: centres and colour classes
commute with it); its event runs are runs of the global abstraction of `LightsSimEvents`, which
gather (`event_gathers`).
-/

namespace MobilityMatters.Survey.Gathering.LightsSim

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Variants.Gathering.ThreeColourWitness
open MobilityMatters.Survey.Gathering.ThreeColourGeometry

set_option linter.unusedSectionVars false

/-! ## The nine colours -/

/-- The colour of a light. -/
def enc (l : Lt) : Fin 9 := finProdFinEquiv l
/-- The light of a colour. -/
def dec (c : Fin 9) : Lt := finProdFinEquiv.symm c

@[simp] theorem dec_enc (l : Lt) : dec (enc l) = l := finProdFinEquiv.symm_apply_apply l
@[simp] theorem enc_dec (c : Fin 9) : enc (dec c) = c := by
  unfold enc dec; exact Equiv.apply_symm_apply _ _

/-! ## The program, in the robot's frame -/

section Local

variable {m : ℕ}

/-- The robot's view. -/
abbrev LV (m : ℕ) := LightView Multiplicity.none (Fin 9) m

/-- The robot's own light. -/
def oLt (v : LV m) : Lt := dec (v.ownLight.getD (enc (pS, cA)))

/-- Some robot shows the phase `k`. -/
def lHas (v : LV m) (k : Fin 3) : Prop := ∃ q ∈ v.othersLights, (dec q.2).1 = k

/-- The points of the rule colour `k`. -/
noncomputable def lSupp (v : LV m) (k : Fin 3) : Finset P :=
  (v.othersLights.filter fun q => (dec q.2).2 = k).image Prod.fst

/-- The occupied points. -/
noncomputable def lOcc (v : LV m) : Finset P := v.othersLights.image Prod.fst

/-- The rule, in the robot's frame. -/
noncomputable def lRule (v : LV m) : Fin 3 × P :=
  if (lSupp v cC).Nonempty then
    (if (oLt v).2 = cC then ((oLt v).2, v.own) else ((oLt v).2, centre (lSupp v cC)))
  else if lSupp v cB = ∅ then (cB, v.own)
  else if lSupp v cA = ∅ then (cA, centre (lOcc v))
  else if (oLt v).2 = cB then (cB, v.own)
  else if v.own = centre (lSupp v cB) then (cC, v.own)
  else (cA, centre (lSupp v cB))

/-- SIM-for-Unfair around the rule, in the robot's frame. -/
noncomputable def lSim (v : LV m) : Lt × P :=
  if ¬ lHas v pM ∧ ¬ lHas v pE then
    (if lRule v ≠ ((oLt v).2, v.own) then ((pM, (lRule v).1), (lRule v).2) else (oLt v, v.own))
  else if lHas v pS ∧ ¬ lHas v pE then ((pM, (oLt v).2), v.own)
  else if ¬ lHas v pS ∧ lHas v pM then ((pE, (oLt v).2), v.own)
  else if ¬ lHas v pM then ((pS, (oLt v).2), v.own)
  else (oLt v, v.own)

end Local

/-- **The uniform program** (nine colours, initially (S, A)). -/
noncomputable def simProg : PlaneUniformProgram axes_lights_async where
  c := 9
  init := fun _ => false
  initLight := enc (pS, cA)
  compute := fun _ v => (fun _ => false, enc (lSim (m := 0) v).1, (lSim (m := 0) v).2)

/-! ## The view of a robot -/

section View

variable {k : ℕ}

/-- The view a robot gets in the plane system of the variant. -/
noncomputable def aView (adv : PlaneAdv k) (cf : Fin k → P × Fin 9) (i : Fin k) : LV k :=
  planeSnapshot.view .both
    ((planeLightSystem k .none .unlimited (.nonRigid 1) .both 9).look adv cf i)

theorem aView_lights (adv : PlaneAdv k) (cf : Fin k → P × Fin 9) (i : Fin k) :
    (aView adv cf i).othersLights =
      Finset.univ.image (fun j => ((adv.frames i).toLocal (cf j).1, (cf j).2)) := by
  ext q
  change q ∈ Multiplicity.observe .none _ ↔ _
  rw [Multiplicity.observe_none_mem]
  simp only [Multiset.mem_cons, visibleColoredRobots, Multiset.mem_map,
    Finset.mem_val, visibleRobots, Finset.mem_filter, Finset.mem_univ,
    Visibility.Sees, SeesUnlimited, and_true, true_and, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact ⟨i, h.symm⟩
    · exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases hj : j = i
    · subst j
      exact Or.inl h.symm
    · exact Or.inr ⟨j, hj, h⟩

@[simp] theorem aView_ownLight (adv : PlaneAdv k) (cf : Fin k → P × Fin 9) (i : Fin k) :
    (aView adv cf i).ownLight = some (cf i).2 := rfl

@[simp] theorem aView_own (adv : PlaneAdv k) (cf : Fin k → P × Fin 9) (i : Fin k) :
    (aView adv cf i).own = (adv.frames i).toLocal (cf i).1 := rfl

/-- The snapshot in global coordinates. -/
def decS (cf : Fin k → P × Fin 9) : Snap k := fun j => ((cf j).1, dec (cf j).2)

theorem oLt_aView (adv : PlaneAdv k) (cf : Fin k → P × Fin 9) (i : Fin k) :
    oLt (aView adv cf i) = (decS cf i).2 := by
  simp [oLt, decS]

theorem lHas_aView (adv : PlaneAdv k) (cf : Fin k → P × Fin 9) (i : Fin k) (ph : Fin 3) :
    lHas (aView adv cf i) ph ↔ HasPh (decS cf) ph := by
  simp only [lHas, aView_lights, Finset.mem_image, Finset.mem_univ, true_and, HasPh, decS]
  constructor
  · rintro ⟨q, ⟨j, rfl⟩, h⟩; exact ⟨j, h⟩
  · rintro ⟨j, h⟩; exact ⟨_, ⟨j, rfl⟩, h⟩

theorem lSupp_aView (adv : PlaneAdv k) (cf : Fin k → P × Fin 9) (i : Fin k) (c : Fin 3) :
    lSupp (aView adv cf i) c = (supp (strip (decS cf)) c).image (adv.frames i).toLocal := by
  ext p
  simp only [lSupp, aView_lights, supp, strip, decS, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, ⟨⟨j, rfl⟩, hc⟩, rfl⟩
    exact ⟨_, ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨j, hc, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨j, rfl⟩, (Finset.mem_filter.1 hc).2⟩, rfl⟩

theorem lOcc_aView (adv : PlaneAdv k) (cf : Fin k → P × Fin 9) (i : Fin k) :
    lOcc (aView adv cf i) = (occ (strip (decS cf))).image (adv.frames i).toLocal := by
  ext p
  simp only [lOcc, aView_lights, occ, strip, decS, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, ⟨j, rfl⟩, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨j, rfl⟩, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩

end View

/-! ## The *Compute* in global coordinates -/

section Bridge

variable {k : ℕ}

theorem toGlobal_injective (F : Frame) : Function.Injective F.toGlobal := by
  intro x y h
  have := congrArg F.toLocal h
  simpa only [F.toLocal_toGlobal] using this

/-- **The rule, read in the robot's frame, is the global rule.** -/
theorem lRule_eq (adv : PlaneAdv k) (cf : Fin k → P × Fin 9) (i : Fin k) :
    ((lRule (aView adv cf i)).1, (adv.frames i).toGlobal (lRule (aView adv cf i)).2) =
      rule (strip (decS cf)) i := by
  set c := strip (decS cf) with hcdef
  set Fr := adv.frames i with hFr
  have hS := lSupp_aView adv cf i
  have hne : ∀ col, (lSupp (aView adv cf i) col).Nonempty ↔ (supp c col).Nonempty := by
    intro col; rw [hS]; exact Finset.image_nonempty
  have hemp : ∀ col, lSupp (aView adv cf i) col = ∅ ↔ supp c col = ∅ := by
    intro col; rw [hS]; exact Finset.image_eq_empty
  have hcen : ∀ col, (supp c col).Nonempty →
      Fr.toGlobal (centre (lSupp (aView adv cf i) col)) = centre (supp c col) := by
    intro col h; rw [hS]; exact centre_frame _ _ h
  have hocc : Fr.toGlobal (centre (lOcc (aView adv cf i))) = centre (occ c) := by
    rw [lOcc_aView]
    exact centre_frame _ _ ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hown : Fr.toGlobal (aView adv cf i).own = (c i).1 := by
    rw [aView_own, Frame.toGlobal_toLocal]; rfl
  have hoc : (oLt (aView adv cf i)).2 = (c i).2 := by rw [oLt_aView]; rfl
  have hBeq : (supp c cB).Nonempty →
      ((aView adv cf i).own = centre (lSupp (aView adv cf i) cB) ↔
        (c i).1 = centre (supp c cB)) := by
    intro h
    rw [← hown, ← hcen cB h]
    exact (toGlobal_injective Fr).eq_iff.symm
  unfold lRule rule
  by_cases hC : (supp c cC).Nonempty
  · rw [if_pos ((hne cC).2 hC), if_pos hC]
    by_cases ho : (c i).2 = cC
    · rw [if_pos (by rw [hoc]; exact ho), if_pos ho]; exact Prod.ext hoc hown
    · rw [if_neg (by rw [hoc]; exact ho), if_neg ho]; exact Prod.ext hoc (hcen cC hC)
  · rw [if_neg (fun h => hC ((hne cC).1 h)), if_neg hC]
    by_cases hB : supp c cB = ∅
    · rw [if_pos ((hemp cB).2 hB), if_pos hB]; exact Prod.ext rfl hown
    · rw [if_neg (fun h => hB ((hemp cB).1 h)), if_neg hB]
      have hBn : (supp c cB).Nonempty := Finset.nonempty_iff_ne_empty.2 hB
      by_cases hA : supp c cA = ∅
      · rw [if_pos ((hemp cA).2 hA), if_pos hA]; exact Prod.ext rfl hocc
      · rw [if_neg (fun h => hA ((hemp cA).1 h)), if_neg hA]
        by_cases hb : (c i).2 = cB
        · rw [if_pos (by rw [hoc]; exact hb), if_pos hb]; exact Prod.ext rfl hown
        · rw [if_neg (by rw [hoc]; exact hb), if_neg hb]
          by_cases hm : (c i).1 = centre (supp c cB)
          · rw [if_pos ((hBeq hBn).2 hm), if_pos hm]; exact Prod.ext rfl hown
          · rw [if_neg (fun h => hm ((hBeq hBn).1 h)), if_neg hm]
            exact Prod.ext rfl (hcen cB hBn)

/-- **SIM-for-Unfair, read in the robot's frame, is `simOut`.** -/
theorem lSim_eq (adv : PlaneAdv k) (cf : Fin k → P × Fin 9) (i : Fin k) :
    ((lSim (aView adv cf i)).1, (adv.frames i).toGlobal (lSim (aView adv cf i)).2) =
      simOut (decS cf) i := by
  have hr := lRule_eq adv cf i
  have hown : (adv.frames i).toGlobal (aView adv cf i).own = (decS cf i).1 := by
    rw [aView_own, Frame.toGlobal_toLocal]; rfl
  have hoL : oLt (aView adv cf i) = (decS cf i).2 := oLt_aView adv cf i
  have hen : lRule (aView adv cf i) ≠ ((oLt (aView adv cf i)).2, (aView adv cf i).own) ↔
      En (strip (decS cf)) i := by
    unfold En
    rw [← hr]
    constructor
    · intro h he; apply h
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp only at h1 h2
      refine Prod.ext (by rw [h1, hoL]; rfl) ?_
      apply toGlobal_injective (adv.frames i)
      rw [h2, hown]; rfl
    · intro h he; apply h
      rw [he, hoL, hown]; rfl
  have hen' : lRule (aView adv cf i) = ((oLt (aView adv cf i)).2, (aView adv cf i).own) ↔
      ¬ En (strip (decS cf)) i := by
    rw [← hen]; exact not_not.symm
  have hH := lHas_aView adv cf i
  unfold lSim simOut
  simp only [hH, ne_eq, hen', not_not]
  split_ifs <;> first | (rw [← hr]) | (rw [hoL, hown])

end Bridge

/-! ## The event model of the program, abstracted -/

section Abs

variable {k : ℕ} (F : Multiset P)

/-- The program of the team `k`. -/
noncomputable abbrev AlgK := (simProg.run k).at F
noncomputable abbrev SysK := PlaneAlgo.system axes_lights_async (AlgK (k := k) F)
noncomputable abbrev EngK := PlaneAlgo.algorithm axes_lights_async (AlgK (k := k) F)
noncomputable abbrev PthK := planePaths axes_lights_async (AlgK (k := k) F)
abbrev StK := EState (SysK (k := k) F) (planeState axes_lights_async.memory)

theorem lSim_reindex (v : LV k) :
    lSim (m := 0) (reindexPlaneView (d := .none) (a := .both) (c := 9) (k := k) (j := 0) v) =
      lSim v := rfl

/-- **The engine's *Compute* and *Move*, in global coordinates.** -/
theorem compute_eq (adv : PlaneAdv k) (cf : Fin k → P × Fin 9)
    (st : planeState axes_lights_async.memory) (i : Fin k) :
    ((EngK F).compute st ((SysK F).look adv cf i)).2.1 = enc (simOut (decS cf) i).1 ∧
    (SysK F).move adv cf i ((EngK F).compute st ((SysK F).look adv cf i)).2.2 =
      stopPoint (cf i).1 (simOut (decS cf) i).2 (adv.travel i) 1 := by
  have h := lSim_eq adv cf i
  constructor
  · show enc (lSim (m := 0) (reindexPlaneView (d := .none) (a := .both) (c := 9) (k := k)
      (j := 0) (aView adv cf i))).1 = _
    have h1 : (lSim (aView adv cf i)).1 = (simOut (decS cf) i).1 := (Prod.ext_iff.1 h).1
    rw [lSim_reindex, h1]
  · show stopPoint (cf i).1
      ((adv.frames i).toGlobal (lSim (m := 0) (reindexPlaneView (d := .none) (a := .both)
        (c := 9) (k := k) (j := 0) (aView adv cf i))).2) (adv.travel i) 1 = _
    rw [lSim_reindex, show (adv.frames i).toGlobal (lSim (aView adv cf i)).2 =
      (simOut (decS cf) i).2 from congrArg Prod.snd h]

/-- The global phase of a phase of the event model. -/
def absPh (j : Fin k) : Phase (SysK (k := k) F) → GPh k
  | .idle => .idle
  | .looked a cf => .looked ((show PlaneAdv k from a).travel j) (decS cf)
  | .moving y => .moving y

/-- The global state of a state of the event model. -/
def absS (s : StK (k := k) F) : GS k :=
  ⟨fun j => (s.conf j).1.1, fun j => dec (s.conf j).1.2, fun j => absPh F j (s.phase j)⟩

theorem conf_upd (c : Configuration (SysK (k := k) F) (planeState axes_lights_async.memory))
    (i j : Fin k) (v : ((SysK F).Pos × (SysK F).Light) × planeState axes_lights_async.memory) :
    Function.update c i v j = if j = i then v else c j :=
  Function.update_apply c i v j

omit F in
theorem GS.ext' {a b : GS k} (h1 : a.pos = b.pos) (h2 : a.lt = b.lt) (h3 : a.ph = b.ph) :
    a = b := by
  cases a; cases b; simp_all

theorem write_eq (snap : (SysK (k := k) F).Snap) (o l : (SysK (k := k) F).Light) :
    (PthK F).write snap o l = l := by
  simp only [planePaths]
  split_ifs with h
  · simp [axes_lights_async] at h
  · rfl

/-- **The event model is simulated by the global abstraction.** -/
theorem abs_run (s : StK (k := k) F) (adv : (SysK F).Adv) (ev : Ev k P) :
    absS F (s.run (EngK F) (PthK F) adv ev) =
      gstep (absS F s) (show PlaneAdv k from adv).travel ev := by
  have hph' : ∀ j, (absS F s).ph j = absPh F j (s.phase j) := fun _ => rfl
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · rfl
  · cases hph : s.phase i with
    | idle =>
      rw [gstep_look_idle (by rw [hph', hph]; rfl)]
      simp only [EState.run, hph]
      refine GS.ext' rfl rfl (funext fun j => ?_)
      by_cases h : j = i
      · subst h; simp only [absS, absPh, Function.update_self]; rfl
      · simp [absS, Function.update_of_ne h]
    | looked a cf =>
      rw [gstep_look_not (by rw [hph', hph]; simp [absPh])]
      simp only [EState.run, hph]
    | moving y =>
      rw [gstep_look_not (by rw [hph', hph]; simp [absPh])]
      simp only [EState.run, hph]
  · cases hph : s.phase i with
    | looked a cf =>
      rw [gstep_compute (by rw [hph', hph]; rfl)]
      simp only [EState.run, hph]
      have hc := compute_eq F a cf (s.conf i).2 i
      refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
      · simp only [absS]; rw [conf_upd]
        by_cases h : j = i
        · rw [if_pos h]; subst h; rfl
        · rw [if_neg h]
      · simp only [absS]; rw [conf_upd, Function.update_apply]
        by_cases h : j = i
        · rw [if_pos h, if_pos h]; subst h; simp only; rw [write_eq, hc.1, dec_enc]
        · rw [if_neg h, if_neg h]
      · show absPh F j (Function.update s.phase i _ j) = Function.update (absS F s).ph i _ j
        rw [Function.update_apply, Function.update_apply]
        by_cases h : j = i
        · rw [if_pos h, if_pos h]; subst h; simp only [absPh]; rw [hc.2]; rfl
        · rw [if_neg h, if_neg h]; rfl
    | idle =>
      rw [gstep_compute_not (by intro τ cf; rw [hph', hph]; simp [absPh])]
      simp only [EState.run, hph]
    | moving y =>
      rw [gstep_compute_not (by intro τ cf; rw [hph', hph]; simp [absPh])]
      simp only [EState.run, hph]
  · cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, hph, gstep, hph', absPh]
      split_ifs with h1 h2 h2
      · refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) rfl
        · simp only [absS]; rw [conf_upd]
          by_cases h : j = i
          · subst h; rw [if_pos rfl]
            exact (Function.update_self (β := fun _ => P) j q (fun j => (s.conf j).1.1)).symm
          · rw [if_neg h]
            exact (Function.update_of_ne (β := fun _ => P) h q (fun j => (s.conf j).1.1)).symm
        · simp only [absS]; rw [conf_upd]
          split_ifs with h
          · subst h; rfl
          · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rfl
    | idle => simp only [EState.run, hph, gstep, hph', absPh]
    | looked a cf => simp only [EState.run, hph, gstep, hph', absPh]
  · cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, hph, gstep, hph', absPh]
      refine GS.ext' (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
      · simp only [absS]; rw [conf_upd]
        by_cases h : j = i
        · subst h; rw [if_pos rfl]
          exact (Function.update_self (β := fun _ => P) j y (fun j => (s.conf j).1.1)).symm
        · rw [if_neg h]
          exact (Function.update_of_ne (β := fun _ => P) h y (fun j => (s.conf j).1.1)).symm
      · simp only [absS]; rw [conf_upd]
        split_ifs with h
        · subst h; rfl
        · rfl
      · simp only [absS, Function.update_apply]
        split_ifs with h
        · subst h; rfl
        · rfl
    | idle => simp only [EState.run, hph, gstep, hph', absPh]
    | looked a cf => simp only [EState.run, hph, gstep, hph', absPh]

end Abs

/-! ## Every admitted event run gathers -/

section Solves

variable {k : ℕ}

theorem crashed_empty' {F : Set (Fin k)} (h : AtMostFaulty 0 F) : F = ∅ := by
  have h0 : F.ncard = 0 := Nat.le_zero.1 h.2
  exact (Set.ncard_eq_zero h.1).1 h0

/-- **SIM-for-Unfair with the rule gathers in every admitted event run**, for every team. -/
theorem event_solves (w : PlaneWorld) (hk3 : 3 ≤ k) :
    (parts_lights_async.events axes_lights_async).solves k (simProg.run k) w := by
  intro h r d hadm
  obtain ⟨h0, -, hcr, hfair, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadm
  have hcr' : d.crashed = ∅ := crashed_empty' hcr
  have hnh : ∀ i, ¬ PlaneEventRun.Halts r i := fun i =>
    PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i
  let F := w.2.pattern
  let g : ℕ → GS k := fun t => absS F (r.state t)
  let R₀ : Rd k := ⟨fun j => (r.c₀ j).1.1, fun _ => cA, ∅, fun j => (r.c₀ j).1.1⟩
  have hlt0 : ∀ j, (r.c₀ j).1.2 = enc (pS, cA) := by
    intro j; rw [h0]; rfl
  have hIR : IsRun g (fun t => (r.adv t).travel) r.ev R₀ := by
    refine ⟨fun t => abs_run F (r.state t) (r.adv t) (r.ev t), ?_, ?_⟩
    · intro i T
      obtain ⟨t, ht, he, y, hy⟩ := hfair i (by rw [hcr']; exact Set.notMem_empty i) (hnh i) T
      refine ⟨t, ht, he, y, ?_⟩
      show absPh F i ((r.state t).phase i) = _
      rw [hy]; rfl
    · have hg0 : g 0 = ⟨fun j => (r.c₀ j).1.1, fun _ => (pS, cA), fun _ => .idle⟩ := by
        show absS F ⟨r.c₀, fun _ => .idle⟩ = _
        simp only [absS, absPh, hlt0, dec_enc]
      rw [hg0]
      have hS : modeOf (fun _ : Fin k => ((pS, cA) : Lt)) = .S := modeOf_S (fun _ => rfl)
      refine ⟨by rw [hS]; exact fun _ => rfl, fun _ => rfl, fun h => absurd hS h,
        fun i hi => absurd hi (Set.notMem_empty i), fun i => by simp [R₀],
        fun i _ => rfl, fun i hi => absurd hi (Set.notMem_empty i),
        fun i hi => absurd hi (Set.notMem_empty i), fun i z h => (by simp at h),
        fun i τ cf h => (by simp at h)⟩
  have hG0 : Good (baseC R₀) := by
    intro i j hi; simp [baseC, R₀, cA, cC] at hi
  obtain ⟨T, q, hq⟩ := event_gathers hIR (by omega) hG0
  show gatheringHolds r.posAt
  exact ⟨T, q, fun t ht i => hq t ht i⟩

/-- The program, as an algorithm of the generated model. -/
noncomputable def simAlgo :
    Compose.UniformAlgo (parts_lights_async.readings axes_lights_async goal_lights_async)
      goal_lights_async :=
  ⟨simProg, Compose.Parts.uniform_admissible parts_lights_async axes_lights_async goal_lights_async
    rfl simProg⟩

theorem simAlgo_run (k : ℕ) (hk : TeamOk goal_lights_async.team k) :
    Compose.uniformRun axes_lights_async goal_lights_async
      (parts_lights_async.readings axes_lights_async goal_lights_async)
      (parts_lights_async.admitsIdle axes_lights_async goal_lights_async rfl) simAlgo () k =
      ⟨k, simProg.run k, Compose.Parts.uniform_admissible parts_lights_async axes_lights_async
        goal_lights_async rfl simProg k hk⟩ := by
  unfold Compose.uniformRun
  exact dite_eq_left_of_eq_true (eq_true hk)

theorem simAlgo_solves (w : (Compose.compose axes_lights_async goal_lights_async
    parts_lights_async).World) :
    (Compose.compose axes_lights_async goal_lights_async parts_lights_async).Solves
      (Compose.uniformRun axes_lights_async goal_lights_async
        (parts_lights_async.readings axes_lights_async goal_lights_async)
        (parts_lights_async.admitsIdle axes_lights_async goal_lights_async rfl) simAlgo ()
        w.1.1) w := by
  rw [simAlgo_run _ w.2.1]
  refine ⟨rfl, ?_⟩
  rw [if_pos (show (parts_lights_async.readings axes_lights_async goal_lights_async).events
    from ⟨rfl, rfl⟩)]
  exact event_solves w.1 w.2.1

/-- **Nine colours suffice, for every team**: one uniform program meets the goal on every
instance of the generated full-light ASYNC model (true event runs). -/
theorem nine_colours_claim :
    ClaimT model_lights_async .finite (Bound.atMost (fun _ => 10)) .finite .finite := by
  obtain ⟨-, w₀, hw₀, -, -⟩ := LightsAsyncSolves.lights_async_small_admitted
  refine ⟨simAlgo, 0, ⟨w₀, Compose.composeT_admits parts_lights_async rfl simAlgo w₀, trivial⟩, ?_,
    trivial, trivial, ?_⟩
  · intro w _
    have hk : TeamOk goal_lights_async.team w.1.1 := w.2.1
    show (Compose.compose axes_lights_async goal_lights_async parts_lights_async).colours
      (Compose.uniformRun axes_lights_async goal_lights_async
        (parts_lights_async.readings axes_lights_async goal_lights_async)
        (parts_lights_async.admitsIdle axes_lights_async goal_lights_async rfl) simAlgo ()
        w.1.1) ≤ 10
    rw [simAlgo_run _ hk]
    show 9 ≤ 10
    norm_num
  · intro w _
    exact simAlgo_solves w

end Solves

/-! ## The rows -/

/-- **Row 60, `obligation_Terai2023Gathering_lights_async_0`**: at most ten colours suffice for
full-light gathering under true ASYNC (every team `k ≥ 3`, non-rigid, chirality, no multiplicity
detection) — met with nine by SIM-for-Unfair ([Nakai2021Asynchronous], Algorithm 1) wrapped
around the three-colour rule. -/
theorem obligation_Terai2023Gathering_lights_async_0_discharged :
    Claims.gathering.obligation_Terai2023Gathering_lights_async_0 model_lights_async
      model_lights_async_assumptions :=
  nine_colours_claim

/-- **Row 62 is not vacuous**: a uniform program with more than one colour meets the goal on
every instance (row 60), and a uniform one-colour program covers a start of three distinct
points. -/
theorem lights_async_nonvacuousT :
    ClaimT model_lights_async .finite (Bound.atMost (fun _ => 10)) .finite .finite ∧
    ∃ (v : model_lights_async.Algo) (w : model_lights_async.World),
      Covers model_lights_async .finite 0 v w ∧ model_lights_async.coloursAt v w = 1 ∧
        Function.Injective w.1.2.start := by
  refine ⟨nine_colours_claim, ?_⟩
  obtain ⟨v, w, hv, hc, hinj⟩ := LightsAsyncSolves.lights_async_small_admitted
  exact ⟨v, w, ⟨hv.1, trivial⟩, hc, hinj⟩

end MobilityMatters.Survey.Gathering.LightsSim
