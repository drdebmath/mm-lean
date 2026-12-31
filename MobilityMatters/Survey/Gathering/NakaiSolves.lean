module

public import MobilityMatters.Survey.Gathering.NakaiRelabel
public import MobilityMatters.Survey.Gathering.LightsSimSolves

@[expose] public section

/-!
# Row 61 for three robots: Nakai et al.'s three-colour algorithm in the generated model

`proof/gathering-lights-async.md` §8, step 4.  **The uniform program `nakaiProg`** (three colours
S, M, E): a robot lists the pairs it sees with its own pair first (`nCf`) and applies `out4`.  Its
*Compute*, read in global coordinates, is `out4` of the global snapshot for some tie bit
(`compute_exists`: the rule reads only the pairs and the own pair, `out4_congr`, and commutes with the
chirality frames, `out4_frame`).  Its event runs are runs of `EventAbs` (`abs_run`, the bit read off
the frame of the *Look*), which gather (`nakai_gathers`).  **`nakai_three_claim`**: three colours
suffice for every instance of team three of `model_lights_async` (true ASYNC event runs).
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Variants.Gathering.ThreeColourWitness
open MobilityMatters.Survey.Gathering.ThreeColourGeometry

set_option linter.unusedSectionVars false

/-! ## The program, in the robot's frame -/

/-- The robot's view (three colours). -/
abbrev NV (m : ℕ) := LightView Multiplicity.none (Fin 3) m

/-- The robot's own pair. -/
def nOwn {m : ℕ} (v : NV m) : P × Fin 3 := (v.own, v.ownLight.getD cS)

/-- A finite set of pairs, listed with the pair `o` first. -/
noncomputable def listCf (S : Finset (P × Fin 3)) (o : P × Fin 3) : Cf :=
  fun j => if j = 0 then o
    else if j = 1 then ((S.erase o).toList).getD 0 o
    else ((S.erase o).toList).getD 1 (((S.erase o).toList).getD 0 o)

/-- The pairs the robot sees, listed with its own pair first. -/
noncomputable def nCf {m : ℕ} (v : NV m) : Cf := listCf v.othersLights (nOwn v)

/-- **The rule, in the robot's frame.** -/
noncomputable def nRule {m : ℕ} (v : NV m) : Fin 3 × P := out4 (nCf v) 0 false

/-- **The uniform program** (three colours, initially S). -/
noncomputable def nakaiProg : PlaneUniformProgram axes_lights_async where
  c := 3
  init := fun _ => false
  initLight := cS
  compute := fun _ v => (fun _ => false, (nRule (m := 0) v).1, (nRule (m := 0) v).2)

/-- The listed pairs are exactly the pairs of the set, when `o` is among them. -/
theorem pairs_listCf (S : Finset (P × Fin 3)) (o : P × Fin 3) (hown : o ∈ S) (hcard : S.card ≤ 3) :
    pairs (listCf S o) = S := by
  have hlen : (S.erase o).toList.length ≤ 2 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem hown]; omega
  have hmemL : ∀ q, q ∈ (S.erase o).toList ↔ q ∈ S.erase o := fun q => Finset.mem_toList
  ext q
  rw [mem_pairs]
  constructor
  · rintro ⟨j, rfl⟩
    simp only [listCf]
    split_ifs
    · exact hown
    · rcases h : (S.erase o).toList with _ | ⟨p, t⟩
      · exact hown
      · have : p ∈ S.erase o := (hmemL p).1 (by rw [h]; exact List.mem_cons_self)
        simpa using (Finset.mem_erase.1 this).2
    · rcases h : (S.erase o).toList with _ | ⟨p, _ | ⟨p', t⟩⟩
      · exact hown
      · have : p ∈ S.erase o := (hmemL p).1 (by rw [h]; exact List.mem_cons_self)
        simpa using (Finset.mem_erase.1 this).2
      · have : p' ∈ S.erase o := (hmemL p').1 (by rw [h]; simp)
        simpa using (Finset.mem_erase.1 this).2
  · intro hq
    by_cases hqo : q = o
    · exact ⟨0, by simp [listCf, hqo]⟩
    · have hq' : q ∈ (S.erase o).toList := (hmemL q).2 (Finset.mem_erase.2 ⟨hqo, hq⟩)
      rcases h : (S.erase o).toList with _ | ⟨p, _ | ⟨p', _ | ⟨p'', t⟩⟩⟩
      · rw [h] at hq'; simp at hq'
      · rw [h] at hq'; simp only [List.mem_singleton] at hq'
        exact ⟨1, by simp [listCf, h, hq']⟩
      · rw [h] at hq'; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · exact ⟨1, by simp [listCf, h]⟩
        · exact ⟨2, by simp [listCf, h]⟩
      · rw [h] at hlen; simp at hlen

theorem pairs_nCf {m : ℕ} (v : NV m) (hown : nOwn v ∈ v.othersLights)
    (hcard : v.othersLights.card ≤ 3) : pairs (nCf v) = v.othersLights ∧ nCf v 0 = nOwn v :=
  ⟨pairs_listCf _ _ hown hcard, by simp [nCf, listCf]⟩

/-! ## The view of a robot -/

/-- The view a robot gets in the plane system of the variant (three robots). -/
noncomputable def nView (adv : PlaneAdv 3) (cf : Fin 3 → P × Fin 3) (i : Fin 3) : NV 3 :=
  planeSnapshot.view .both
    ((planeLightSystem 3 .none .unlimited (.nonRigid 1) .both 3).look adv cf i)

theorem nView_lights (adv : PlaneAdv 3) (cf : Fin 3 → P × Fin 3) (i : Fin 3) :
    (nView adv cf i).othersLights =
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

@[simp] theorem nView_ownLight (adv : PlaneAdv 3) (cf : Fin 3 → P × Fin 3) (i : Fin 3) :
    (nView adv cf i).ownLight = some (cf i).2 := rfl

@[simp] theorem nView_own (adv : PlaneAdv 3) (cf : Fin 3 → P × Fin 3) (i : Fin 3) :
    (nView adv cf i).own = (adv.frames i).toLocal (cf i).1 := rfl

/-- **The *Compute*, read in global coordinates, is `out4` for some tie bit** (chirality frames). -/
theorem compute_exists (adv : PlaneAdv 3) (cf : Fin 3 → P × Fin 3) (i : Fin 3)
    (hdet : (adv.frames i).R.det = 1) :
    ∃ b, (nRule (nView adv cf i)).1 = (out4 cf i b).1 ∧
      (adv.frames i).toGlobal (nRule (nView adv cf i)).2 = (out4 cf i b).2 := by
  set F := adv.frames i
  have hlights : (nView adv cf i).othersLights = pairs (cfLoc F cf) := by
    rw [nView_lights]; rfl
  have hown : nOwn (nView adv cf i) = cfLoc F cf i := by simp [nOwn, cfLoc, F]
  have hmem : nOwn (nView adv cf i) ∈ (nView adv cf i).othersLights := by
    rw [hlights, hown]; exact mem_pairs.2 ⟨i, rfl⟩
  have hcard : (nView adv cf i).othersLights.card ≤ 3 := by
    rw [hlights, pairs]; exact Finset.card_image_le.trans (by simp)
  obtain ⟨hp, h0⟩ := pairs_nCf _ hmem hcard
  rw [hlights] at hp
  rw [hown] at h0
  have hc : nRule (nView adv cf i) = out4 (cfLoc F cf) i false := out4_congr hp h0 false
  obtain ⟨b', hb'⟩ := out4_frame F hdet cf i false
  refine ⟨b', ?_, ?_⟩
  · rw [hc, hb']
  · rw [hc, hb', F.toGlobal_toLocal]

/-- The bit of a *Look*: the tie bit that reads the robot's *Compute* globally. -/
noncomputable def bitOf (adv : PlaneAdv 3) (cf : Fin 3 → P × Fin 3) (i : Fin 3) : Bool :=
  if h : ∃ b, (nRule (nView adv cf i)).1 = (out4 cf i b).1 ∧
      (adv.frames i).toGlobal (nRule (nView adv cf i)).2 = (out4 cf i b).2 then h.choose else false

theorem bitOf_spec (adv : PlaneAdv 3) (cf : Fin 3 → P × Fin 3) (i : Fin 3)
    (hdet : (adv.frames i).R.det = 1) :
    (nRule (nView adv cf i)).1 = (out4 cf i (bitOf adv cf i)).1 ∧
      (adv.frames i).toGlobal (nRule (nView adv cf i)).2 = (out4 cf i (bitOf adv cf i)).2 := by
  have h := compute_exists adv cf i hdet
  unfold bitOf; rw [dif_pos h]; exact h.choose_spec

/-! ## The event model of the program, abstracted -/

section Abs

variable (F : Multiset P)

/-- The program of the team three. -/
noncomputable abbrev AlgN := (nakaiProg.run 3).at F
noncomputable abbrev SysN := PlaneAlgo.system axes_lights_async (AlgN F)
noncomputable abbrev EngN := PlaneAlgo.algorithm axes_lights_async (AlgN F)
noncomputable abbrev PthN := planePaths axes_lights_async (AlgN F)
abbrev StN := EState (SysN F) (planeState axes_lights_async.memory)

theorem nRule_reindex (v : NV 3) :
    nRule (m := 0) (reindexPlaneView (d := .none) (a := .both) (c := 3) (k := 3) (j := 0) v) =
      nRule v := rfl

/-- **The engine's *Compute* and *Move*, in global coordinates.** -/
theorem compute_eq (adv : PlaneAdv 3) (cf : Fin 3 → P × Fin 3)
    (st : planeState axes_lights_async.memory) (i : Fin 3) (hdet : (adv.frames i).R.det = 1) :
    ((EngN F).compute st ((SysN F).look adv cf i)).2.1 = (out4 cf i (bitOf adv cf i)).1 ∧
    (SysN F).move adv cf i ((EngN F).compute st ((SysN F).look adv cf i)).2.2 =
      stopPoint (cf i).1 (out4 cf i (bitOf adv cf i)).2 (adv.travel i) 1 := by
  have h := bitOf_spec adv cf i hdet
  constructor
  · show (nRule (m := 0) (reindexPlaneView (d := .none) (a := .both) (c := 3) (k := 3)
      (j := 0) (nView adv cf i))).1 = _
    rw [nRule_reindex]; exact h.1
  · show stopPoint (cf i).1
      ((adv.frames i).toGlobal (nRule (m := 0) (reindexPlaneView (d := .none) (a := .both)
        (c := 3) (k := 3) (j := 0) (nView adv cf i))).2) (adv.travel i) 1 = _
    rw [nRule_reindex, h.2]

/-- The global phase of a phase of the event model (the bit is read off the frame of the
*Look*). -/
noncomputable def absPh (j : Fin 3) : Phase (SysN F) → EventAbs.GPh 3 (Fin 3)
  | .idle => .idle
  | .looked a cf => .looked ((show PlaneAdv 3 from a).travel j) (bitOf a cf j) cf
  | .moving y => .moving y

/-- The global state of a state of the event model. -/
noncomputable def absS (s : StN F) : G3 :=
  ⟨fun j => (s.conf j).1.1, fun j => (s.conf j).1.2, fun j => absPh F j (s.phase j)⟩

theorem conf_updN (c : Configuration (SysN F) (planeState axes_lights_async.memory))
    (i j : Fin 3) (v : ((SysN F).Pos × (SysN F).Light) × planeState axes_lights_async.memory) :
    Function.update c i v j = if j = i then v else c j :=
  Function.update_apply c i v j

omit F in
theorem G3.ext' {a b : G3} (h1 : a.pos = b.pos) (h2 : a.lt = b.lt) (h3 : a.ph = b.ph) : a = b := by
  cases a; cases b; simp_all

theorem write_eqN (snap : (SysN F).Snap) (o l : (SysN F).Light) : (PthN F).write snap o l = l := by
  simp only [planePaths]
  split_ifs with h
  · simp [axes_lights_async] at h
  · rfl

/-- The adversaries held by the robots' snapshots use chirality frames. -/
def StOK (s : StN F) : Prop :=
  ∀ j a cf, s.phase j = .looked a cf → ∀ i, ((show PlaneAdv 3 from a).frames i).R.det = 1

/-- **The event model is simulated by the global abstraction.** -/
theorem abs_run (s : StN F) (adv : (SysN F).Adv) (ev : Ev 3 P) (hok : StOK F s) :
    absS F (s.run (EngN F) (PthN F) adv ev) =
      gs (absS F s) (show PlaneAdv 3 from adv).travel (fun j => bitOf adv s.seen j) ev := by
  have hph' : ∀ j, (absS F s).ph j = absPh F j (s.phase j) := fun _ => rfl
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · rfl
  · cases hph : s.phase i with
    | idle =>
      rw [gs_look_idle (by rw [hph', hph]; rfl)]
      simp only [EState.run, hph]
      refine G3.ext' rfl rfl (funext fun j => ?_)
      by_cases h : j = i
      · subst h; simp only [absS, absPh, Function.update_self]; rfl
      · simp [absS, Function.update_of_ne h]
    | looked a cf =>
      rw [gs_look_not (by rw [hph', hph]; simp [absPh])]
      simp only [EState.run, hph]
    | moving y =>
      rw [gs_look_not (by rw [hph', hph]; simp [absPh])]
      simp only [EState.run, hph]
  · cases hph : s.phase i with
    | looked a cf =>
      rw [gs_compute (by rw [hph', hph]; rfl)]
      simp only [EState.run, hph]
      have hc := compute_eq F a cf (s.conf i).2 i (hok i a cf hph i)
      refine G3.ext' (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
      · simp only [absS]; rw [conf_updN]
        by_cases h : j = i
        · rw [if_pos h]; subst h; rfl
        · rw [if_neg h]
      · simp only [absS]; rw [conf_updN]
        by_cases h : j = i
        · subst h; rw [if_pos rfl]
          refine Eq.trans ?_ (Function.update_self (β := fun _ => Fin 3) j _
            (fun j => (s.conf j).1.2)).symm
          show (PthN F).write ((SysN F).look a cf j) (s.conf j).1.2
            ((EngN F).compute (s.conf j).2 ((SysN F).look a cf j)).2.1 = _
          rw [write_eqN, hc.1]
        · rw [if_neg h]
          exact (Function.update_of_ne (β := fun _ => Fin 3) h _ (fun j => (s.conf j).1.2)).symm
      · show absPh F j (Function.update s.phase i _ j) = Function.update (absS F s).ph i _ j
        rw [Function.update_apply, Function.update_apply]
        by_cases h : j = i
        · rw [if_pos h, if_pos h]; subst h; simp only [absPh]; rw [hc.2]
        · rw [if_neg h, if_neg h]; rfl
    | idle =>
      rw [gs_compute_not (by intro τ b cf; rw [hph', hph]; simp [absPh])]
      simp only [EState.run, hph]
    | moving y =>
      rw [gs_compute_not (by intro τ b cf; rw [hph', hph]; simp [absPh])]
      simp only [EState.run, hph]
  · cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, hph, gs, EventAbs.gstep, hph', absPh]
      split_ifs with h1 h2 h2
      · refine G3.ext' (funext fun j => ?_) (funext fun j => ?_) rfl
        · simp only [absS]; rw [conf_updN]
          by_cases h : j = i
          · subst h; rw [if_pos rfl]
            exact (Function.update_self (β := fun _ => P) j q (fun j => (s.conf j).1.1)).symm
          · rw [if_neg h]
            exact (Function.update_of_ne (β := fun _ => P) h q (fun j => (s.conf j).1.1)).symm
        · simp only [absS]; rw [conf_updN]
          split_ifs with h
          · subst h; rfl
          · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rfl
    | idle => simp only [EState.run, hph, gs, EventAbs.gstep, hph', absPh]
    | looked a cf => simp only [EState.run, hph, gs, EventAbs.gstep, hph', absPh]
  · cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, hph, gs, EventAbs.gstep, hph', absPh]
      refine G3.ext' (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_)
      · simp only [absS]; rw [conf_updN]
        by_cases h : j = i
        · subst h; rw [if_pos rfl]
          exact (Function.update_self (β := fun _ => P) j y (fun j => (s.conf j).1.1)).symm
        · rw [if_neg h]
          exact (Function.update_of_ne (β := fun _ => P) h y (fun j => (s.conf j).1.1)).symm
      · simp only [absS]; rw [conf_updN]
        split_ifs with h
        · subst h; rfl
        · rfl
      · simp only [absS, Function.update_apply]
        split_ifs with h
        · subst h; rfl
        · rfl
    | idle => simp only [EState.run, hph, gs, EventAbs.gstep, hph', absPh]
    | looked a cf => simp only [EState.run, hph, gs, EventAbs.gstep, hph', absPh]

/-- The held adversaries stay chirality frames along a run whose choices are. -/
theorem stok_run (s : StN F) (adv : (SysN F).Adv) (ev : Ev 3 P) (hok : StOK F s)
    (hadv : ∀ i, ((show PlaneAdv 3 from adv).frames i).R.det = 1) :
    StOK F (s.run (EngN F) (PthN F) adv ev) := by
  intro j a cf h i
  rcases ev with _ | k | k | ⟨k, q⟩ | k
  · exact hok j a cf h i
  · cases hph : s.phase k with
    | idle =>
      simp only [EState.run, hph] at h
      by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self, Phase.looked.injEq] at h
        obtain ⟨rfl, -⟩ := h; exact hadv i
      · rw [Function.update_of_ne hjk] at h; exact hok j a cf h i
    | looked a' cf' => simp only [EState.run, hph] at h; exact hok j a cf h i
    | moving y => simp only [EState.run, hph] at h; exact hok j a cf h i
  · cases hph : s.phase k with
    | looked a' cf' =>
      simp only [EState.run, hph] at h
      by_cases hjk : j = k
      · subst hjk; simp at h
      · rw [Function.update_of_ne hjk] at h; exact hok j a cf h i
    | idle => simp only [EState.run, hph] at h; exact hok j a cf h i
    | moving y => simp only [EState.run, hph] at h; exact hok j a cf h i
  · cases hph : s.phase k with
    | moving y =>
      simp only [EState.run, hph] at h
      split_ifs at h <;> exact hok j a cf h i
    | idle => simp only [EState.run, hph] at h; exact hok j a cf h i
    | looked a' cf' => simp only [EState.run, hph] at h; exact hok j a cf h i
  · cases hph : s.phase k with
    | moving y =>
      simp only [EState.run, hph] at h
      by_cases hjk : j = k
      · subst hjk; simp at h
      · rw [Function.update_of_ne hjk] at h; exact hok j a cf h i
    | idle => simp only [EState.run, hph] at h; exact hok j a cf h i
    | looked a' cf' => simp only [EState.run, hph] at h; exact hok j a cf h i

end Abs

/-! ## Every admitted event run of three robots gathers -/

section Solves

/-- **Algorithm 4 gathers three robots in every admitted event run** of `lights-async`. -/
theorem event_solves (w : PlaneWorld) :
    (parts_lights_async.events axes_lights_async).solves 3 (nakaiProg.run 3) w := by
  intro h r d hadm
  obtain ⟨h0, hfr, hcr, hfair, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadm
  have hcr' : d.crashed = ∅ := LightsSim.crashed_empty' hcr
  have hnh : ∀ i, ¬ PlaneEventRun.Halts r i := fun i =>
    PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i
  let F := w.2.pattern
  have hdet : ∀ m i, ((show PlaneAdv 3 from r.adv m).frames i).R.det = 1 := fun m i =>
      PlaneUnit.withUnit.left hfr m i
  have hok : ∀ t, StOK F (r.state t) := by
    intro t
    induction t with
    | zero =>
      intro j a cf hj
      have : (r.state 0).phase j = .idle := rfl
      rw [this] at hj; cases hj
    | succ t ih => exact stok_run F (r.state t) (r.adv t) (r.ev t) ih (hdet t)
  let g : ℕ → G3 := fun t => absS F (r.state t)
  have hlt0 : ∀ j, (r.c₀ j).1.2 = cS := by
    intro j; rw [h0]; rfl
  have hIR : EventAbs.IsRun out4 g (fun t => (show PlaneAdv 3 from r.adv t).travel)
      (fun t j => bitOf (r.adv t) (r.state t).seen j) r.ev := by
    refine ⟨fun t => abs_run F (r.state t) (r.adv t) (r.ev t) (hok t), ?_⟩
    intro i T
    obtain ⟨t, ht, he, y, hy⟩ := hfair i (by rw [hcr']; exact Set.notMem_empty i) (hnh i) T
    refine ⟨t, ht, he, y, ?_⟩
    show absPh F i ((r.state t).phase i) = _
    rw [hy]; rfl
  have hg0 : g 0 = ⟨fun j => (r.c₀ j).1.1, fun _ => cS, fun _ => .idle⟩ := by
    show absS F ⟨r.c₀, fun _ => .idle⟩ = _
    simp only [absS, absPh, hlt0]
  obtain ⟨q, T, hq⟩ := nakai_gathers hIR hg0
  show gatheringHolds r.posAt
  exact ⟨T, q, fun t ht i => hq t ht i⟩

/-- The program of three robots, as an algorithm of the generated model. -/
noncomputable def nakaiAlgo : (Compose.compose axes_lights_async goal_lights_async
    parts_lights_async).Algo :=
  ⟨3, nakaiProg.run 3, Compose.Parts.uniform_admissible parts_lights_async axes_lights_async
    goal_lights_async rfl nakaiProg 3 (by
    show MobilityMatters.Problems.GatherThreePlus 3; exact le_refl 3)⟩

theorem nakaiAlgo_solves (w : (Compose.compose axes_lights_async goal_lights_async
    parts_lights_async).World)
    (hadmit : (Compose.compose axes_lights_async goal_lights_async
        parts_lights_async).admits nakaiAlgo w) :
    (Compose.compose axes_lights_async goal_lights_async parts_lights_async).Solves
        nakaiAlgo w := by
  refine ⟨hadmit, ?_⟩
  rw [if_pos (show (parts_lights_async.readings axes_lights_async goal_lights_async).events
    from ⟨rfl, rfl⟩)]
  exact event_solves w.1

/-- **Row 61 for three robots** (`PROVED (SUB-FAMILY: team three)`): one program with three colours
(Nakai, Sudo and Wada's Algorithm 4) meets the goal on every admitted instance of team three of the
generated full-light ASYNC model (true event runs, non-rigid `δ = 1`, chirality, no multiplicity
detection, any start). -/
theorem nakai_three_claim :
    ClaimT model_lights_async (Bound.exact 3) (Bound.atMost (fun _ => 3)) .finite .finite :=
  Compose.composeT_claim_exact_of_solver _ _ nakaiAlgo 3 (le_of_eq rfl)
    ⟨⟨⟨3, Compose.spreadInstance 3⟩, by change 3 ≤ 3; omega, trivial, trivial⟩, rfl⟩
    nakaiAlgo_solves

end Solves

end MobilityMatters.Survey.Gathering.Nakai
