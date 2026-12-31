module

public import MobilityMatters.Survey.Gathering.DefectedAdversarialOneAxisModel
public import MobilityMatters.Survey.Gathering.DefectedAdversarialView
public import MobilityMatters.Plane.CommonTargetContraction

@[expose] public section

/-!
# gathering/defected-adversarial-one-axis: a program that gathers the spread start

Subtask of hub task 814. In the defected model (`Survey/Gathering/DefectedAdversarialOneAxisModel.lean`),
some admitted program solves the spread start `world_spread` (two robots at `(0, 1)`, one at
`(0, 0)`) for every `K` and every admitted event run, and some admitted run of it exists (so the
solution is not vacuous).

| fact | Lean name | status |
|---|---|---|
| an admitted program solves the spread start, non-vacuously (model of Shukla2026Gathering, §2, pp. 4–5) | `exists_solver_spread` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.DefectedAdversarialOneAxisWitness

open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Gathering.Models

abbrev solverAxes := axes_defected_adversarial_one_axis

open MobilityMatters.Plane in
noncomputable def upperPoint : P := EuclideanSpace.single 1 1

open MobilityMatters.Plane Classical in
/-- A robot goes to a visible point strictly above it, if there is one. On the runs in
question there is at most one such point. -/
noncomputable def northDestination (own : P) (seen : Finset P) : P :=
  if h : ∃ q ∈ seen, own 1 < q 1 then Classical.choose h else own

open MobilityMatters.Plane in
noncomputable def northAlgo : PlaneAlgo solverAxes 3 where
  c := 0
  init := ()
  initLight := ()
  compute v := ((), (), northDestination (show View .none from v).own (show View .none from v).seen)

noncomputable def northProgram : PlaneProgram solverAxes 3 :=
  PlaneProgram.ofAlgo northAlgo

open MobilityMatters.Plane in
abbrev NorthState :=
  MobilityMatters.Assemble.PlaneEvents.EState (DefectedAdversarialView.system solverAxes northAlgo) (planeState solverAxes.memory)

abbrev NorthRun := DefectedAdversarialView.DRun solverAxes northAlgo

open MobilityMatters.Plane in
private lemma onColumn_iff {p : P} :
    p ∈ segment ℝ 0 upperPoint ↔ ∃ a ∈ Set.Icc (0 : ℝ) 1, p = a • upperPoint := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hp⟩
    exact ⟨b, ⟨hb, by linarith⟩, by simpa using hp.symm⟩
  · rintro ⟨b, ⟨hb, hb'⟩, rfl⟩
    exact ⟨1 - b, b, by linarith, hb, by ring, by simp⟩

open MobilityMatters.Plane in
private lemma column_dist_le {p : P} (hp : p ∈ segment ℝ 0 upperPoint) :
    dist p upperPoint ≤ 1 := by
  obtain ⟨a, ⟨ha, ha'⟩, rfl⟩ := onColumn_iff.mp hp
  have hsub : a • upperPoint - upperPoint = (a - 1) • upperPoint := by
    rw [sub_smul, one_smul]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ha')]
  have hnorm : ‖upperPoint‖ = 1 := by simp [upperPoint]
  rw [hnorm]
  linarith

open MobilityMatters.Plane in
private lemma column_height {p : P} (hp : p ∈ segment ℝ 0 upperPoint) :
    p 1 ≤ upperPoint 1 ∧ (p 1 = upperPoint 1 → p = upperPoint) := by
  obtain ⟨a, ha, rfl⟩ := onColumn_iff.mp hp
  have hy : (a • upperPoint) 1 = a := by
    change a * upperPoint 1 = a
    simp [upperPoint]
  have ht : upperPoint 1 = 1 := by simp [upperPoint]
  rw [hy, ht]
  exact ⟨ha.2, fun h => h.symm ▸ (one_smul ℝ upperPoint)⟩

open MobilityMatters.Plane in
private lemma local_height (F : Frame) (hF : F.similarity ∈ MobilityMatters.Common.Plane.oneAxisFrames)
    (p : P) : F.toLocal p 1 = F.scale * (p 1 - F.origin 1) := by
  obtain ⟨h01, h11⟩ := MobilityMatters.Common.Plane.mem_oneAxisFrames.mp hF
  change F.R 0 1 = 0 at h01
  change F.R 1 1 = 1 at h11
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) F.orthogonal
  have h10' : F.R 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h11] using h10
  change F.scale * (F.R.mulVec (fun i => p i - F.origin i)) 1 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10', h11]

open MobilityMatters.Plane in
private lemma northDestination_eq (F : Frame) (hF : F.similarity ∈ MobilityMatters.Common.Plane.oneAxisFrames)
    {c : Config 3} (hupper : ∀ i ≠ 2, c i = upperPoint)
    (hcolumn : ∀ i, c i ∈ segment ℝ 0 upperPoint) {i : Fin 3} {S : Finset P} {K : ℕ}
    (hK : 1 ≤ K) (hS : DefectedAdversarialView.LegalSelection K c i S) :
    northDestination (F.toLocal (c i)) (insert (F.toLocal (c i)) (S.image F.toLocal)) =
      F.toLocal upperPoint := by
  classical
  have hlt (j : Fin 3) : (F.toLocal (c i)) 1 < (F.toLocal (c j)) 1 ↔ c i 1 < c j 1 := by
    rw [local_height F hF, local_height F hF, mul_lt_mul_iff_of_pos_left F.scale_pos, sub_lt_sub_iff_right]
  have selected (p : P) (hp : p ∈ S) : p ≠ c i ∧ ∃ j, c j = p := by
    have hm := hS.1 hp
    simp only [DefectedAdversarialView.othersPositions, Finset.mem_erase, Finset.mem_image] at hm
    obtain ⟨hne, j, -, rfl⟩ := hm
    exact ⟨hne, j, rfl⟩
  have higher_unique (q : P)
      (hq : q ∈ insert (F.toLocal (c i)) (S.image F.toLocal))
      (hq' : (F.toLocal (c i)) 1 < q 1) : q = F.toLocal upperPoint := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact (lt_irrefl _ hq').elim
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, j, rfl⟩ := selected p hp
    by_cases hj : j = 2
    · by_cases hi : i = 2
      · simp [hi, hj] at hq'
      · have hbad := (hlt j).mp hq'
        rw [hupper i hi] at hbad
        exact (not_lt_of_ge (column_height (hcolumn j)).1 hbad).elim
    · rw [hupper j hj]
  unfold northDestination
  split
  · rename_i hex
    exact higher_unique _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
  · rename_i hnone
    congr 1
    by_contra hne
    have hi : i = 2 := by
      by_contra hi
      exact hne (hupper i hi)
    have hothers : DefectedAdversarialView.othersPositions c i = {upperPoint} := by
      ext p
      simp only [DefectedAdversarialView.othersPositions, Finset.mem_erase, Finset.mem_image,
        Finset.mem_univ, Finset.mem_singleton]
      constructor
      · rintro ⟨hpi, j, hj, rfl⟩
        exact hupper j (by simpa [hi] using hj)
      · rintro rfl
        exact ⟨Ne.symm hne, 0, by simp [hi], hupper 0 (by decide)⟩
    have hS' : S = {upperPoint} := by
      rw [← hothers]
      exact DefectedAdversarialView.legalSelection_all hS (by simpa [hothers] using hK)
    apply hnone
    refine ⟨F.toLocal upperPoint, ?_, ?_⟩
    · simp [hS']
    · rw [← hupper 0 (by decide), hlt]
      rw [hupper 0 (by decide)]
      exact lt_of_le_of_ne (column_height (hcolumn i)).1
        (fun he => hne ((column_height (hcolumn i)).2 he))

open MobilityMatters.Plane in
abbrev NorthAdv := (DefectedAdversarialView.system solverAxes northAlgo).Adv

abbrev NorthSeen :=
  Fin 3 → (DefectedAdversarialView.system solverAxes northAlgo).Pos × (DefectedAdversarialView.system solverAxes northAlgo).Light

open MobilityMatters.Plane in
noncomputable def northTarget (a : NorthAdv) (cf : NorthSeen) (i : Fin 3) : P :=
  (DefectedAdversarialView.system solverAxes northAlgo).move a cf i
    ((DefectedAdversarialView.algorithm solverAxes northAlgo).compute ()
      ((DefectedAdversarialView.system solverAxes northAlgo).look a cf i)).2.2

open MobilityMatters.Plane in
private lemma northTarget_eq (a : NorthAdv) (cf : NorthSeen) (i : Fin 3)
    (hF : (a.1.frames i).similarity ∈ MobilityMatters.Common.Plane.oneAxisFrames)
    (hupper : ∀ j ≠ 2, (cf j).1 = upperPoint)
    (hcolumn : ∀ j, (cf j).1 ∈ segment ℝ 0 upperPoint) {K : ℕ}
    (hK : 1 ≤ K) (hS : DefectedAdversarialView.LegalSelection K (fun j => (cf j).1) i (a.2 i)) :
    northTarget a cf i = upperPoint := by
  let F := a.1.frames i
  change stopPoint (cf i).1 (F.toGlobal (northDestination (F.toLocal (cf i).1)
    (sightPositions Visibility.unlimited (fun c _ j => c j ∈ a.2 i) F
      (fun j => (cf j).1) i).toFinset)) (a.1.travel i) 1 = _
  rw [DefectedAdversarialView.sightPositions_toFinset F _ i hS.1,
    northDestination_eq F hF hupper hcolumn hK hS, Frame.toGlobal_toLocal]
  exact stopPoint_eq_target_of_dist_le one_pos (column_dist_le (hcolumn i))

open MobilityMatters.Plane MobilityMatters.Common in
abbrev NorthConf :=
  Configuration (DefectedAdversarialView.system solverAxes northAlgo) (planeState solverAxes.memory)

abbrev NorthEntry :=
  ((DefectedAdversarialView.system solverAxes northAlgo).Pos × (DefectedAdversarialView.system solverAxes northAlgo).Light) ×
    planeState solverAxes.memory

open MobilityMatters.Plane in
private lemma northPos_self [inst : DecidableEq (Fin 3)]
    (c : NorthConf) (i : Fin 3) (v : NorthEntry) :
    ((@Function.update (Fin 3) (fun _ => NorthEntry) inst c i v i).1.1 : P) = v.1.1 := by
  exact congrArg (fun x : NorthEntry => (x.1.1 : P)) (Function.update_self i v c)

open MobilityMatters.Plane in
private lemma northPos_other [inst : DecidableEq (Fin 3)]
    (c : NorthConf) {i j : Fin 3} (v : NorthEntry) (h : j ≠ i) :
    ((@Function.update (Fin 3) (fun _ => NorthEntry) inst c i v j).1.1 : P) = (c j).1.1 := by
  exact congrArg (fun x : NorthEntry => (x.1.1 : P)) (Function.update_of_ne h v c)

open MobilityMatters.Plane in
private lemma point_of_stationary_progress {p y q : P} (hp : p = upperPoint) (hy : y = upperPoint)
    (hq : q ∈ segment ℝ p y) : q = upperPoint := by
  simpa [hp, hy, segment_same] using hq

open MobilityMatters.Plane in
/-- The upper robots stay at the destination, and every stored Look and Move points there. -/
def NorthInvariant (s : NorthState) : Prop :=
  ∀ i, (s.conf i).1.1 ∈ segment ℝ 0 upperPoint ∧
    (i ≠ 2 → (s.conf i).1.1 = upperPoint) ∧
    (∀ a cf, s.phase i = .looked a cf → northTarget a cf i = upperPoint) ∧
    (∀ y, s.phase i = .moving y → y = upperPoint)

open MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents in
private lemma northInvariant_step (s : NorthState) (hs : NorthInvariant s)
    (a : NorthAdv) (e : Ev 3 P)
    (hlook : ∀ i, e = .look i → s.phase i = .idle → northTarget a s.seen i = upperPoint) :
    NorthInvariant (s.run (DefectedAdversarialView.algorithm solverAxes northAlgo)
      (DefectedAdversarialView.paths solverAxes northAlgo) a e) := by
  cases e with
  | idle => exact hs
  | look i =>
    simp only [EState.run]
    split
    · rename_i hIdle
      intro j
      by_cases hji : j = i
      · subst j
        refine ⟨(hs i).1, (hs i).2.1, ?_, ?_⟩
        · intro b cf h
          simp only [Function.update_self, Phase.looked.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hlook i rfl hIdle
        · intro y h
          simp only [Function.update_self, reduceCtorEq] at h
      · simpa only [northPos_other _ _ hji, Function.update_of_ne hji] using hs j
    · exact hs
  | compute i =>
    simp only [EState.run]
    split
    · rename_i b cf he
      intro j
      by_cases hji : j = i
      · subst j
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa only [northPos_self] using (hs i).1
        · intro hi
          simpa only [northPos_self] using (hs i).2.1 hi
        · intro b' cf' h
          simp only [Function.update_self, reduceCtorEq] at h
        · intro y h
          simp only [Function.update_self, Phase.moving.injEq] at h
          rw [← h]
          rw [show (s.conf i).2 = () from @Subsingleton.elim Unit inferInstance _ _]
          exact (hs i).2.2.1 b cf he
      · simpa only [northPos_other _ _ hji, Function.update_of_ne hji] using hs j
    · exact hs
  | progress i q =>
    simp only [EState.run]
    split
    · rename_i y he
      split
      · rename_i hon
        have hy := (hs i).2.2.2 y he
        have hseg : q ∈ segment ℝ (show P from (s.conf i).1.1) upperPoint :=
          hy ▸ hon
        intro j
        by_cases hji : j = i
        · subst j
          refine ⟨?_, ?_, (hs i).2.2.1, (hs i).2.2.2⟩
          · simp only [northPos_self]
            exact (convex_segment (0 : P) upperPoint).segment_subset (hs i).1
              (right_mem_segment ℝ _ _) hseg
          · intro hi
            simp only [northPos_self]
            exact point_of_stationary_progress ((hs i).2.1 hi) hy hon
        · simpa only [northPos_other _ _ hji, Function.update_of_ne hji] using hs j
      · exact hs
    · exact hs
  | arrive i =>
    simp only [EState.run]
    split
    · rename_i y he
      have hy := (hs i).2.2.2 y he
      intro j
      by_cases hji : j = i
      · subst j
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [northPos_self, hy]
          exact right_mem_segment ℝ _ _
        · intro _
          simpa only [northPos_self] using hy
        · intro b cf h
          simp only [Function.update_self, reduceCtorEq] at h
        · intro y' h
          simp only [Function.update_self, reduceCtorEq] at h
      · simpa only [northPos_other _ _ hji, Function.update_of_ne hji] using hs j
    · exact hs

open MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents in
private lemma stays_upper (s : NorthState) (hs : NorthInvariant s)
    (a : NorthAdv) (e : Ev 3 P) (i : Fin 3) (hi : (s.conf i).1.1 = upperPoint) :
    ((s.run (DefectedAdversarialView.algorithm solverAxes northAlgo)
      (DefectedAdversarialView.paths solverAxes northAlgo) a e).conf i).1.1 = upperPoint := by
  cases e with
  | idle => exact hi
  | look j =>
    simp only [EState.run]
    split <;> exact hi
  | compute j =>
    simp only [EState.run]
    split
    · by_cases hij : i = j
      · subst j
        simpa only [northPos_self] using hi
      · simpa only [northPos_other _ _ hij] using hi
    · exact hi
  | progress j q =>
    simp only [EState.run]
    split
    · rename_i y he
      split
      · rename_i hon
        by_cases hij : i = j
        · subst j
          simp only [northPos_self]
          exact point_of_stationary_progress hi ((hs i).2.2.2 y he) hon
        · simpa only [northPos_other _ _ hij] using hi
      · exact hi
    · exact hi
  | arrive j =>
    simp only [EState.run]
    split
    · rename_i y he
      by_cases hij : i = j
      · subst j
        simpa only [northPos_self] using (hs i).2.2.2 y he
      · simpa only [northPos_other _ _ hij] using hi
    · exact hi

open MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents in
private lemma northInvariant_run (r : NorthRun) (K : Fin 3 → ℕ) (hK : DefectedAdversarialView.KOk 3 K)
    (hadm : DefectedAdversarialView.Admitted parts_defected_adversarial_one_axis solverAxes
      (DefectedAdversarialView.initialConf solverAxes northAlgo rfl world_spread.2) K r) :
    ∀ t, NorthInvariant (r.state t) := by
  have hframes := Assumptions.Model.FramePersistence.guard_left
    (PlaneUnit.withUnit.left hadm.2.1)
  intro t
  induction t with
  | zero =>
    intro i
    have hstart : ((r.state 0).conf i).1.1 = world_spread.2.start i := by
      change (r.c₀ i).1.1 = _
      rw [hadm.1]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstart]
      fin_cases i
      · exact right_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
      · exact left_mem_segment ℝ _ _
    · intro hi
      rw [hstart]
      fin_cases i
      · rfl
      · rfl
      · exact (hi rfl).elim
    · intro a cf h
      cases h
    · intro y h
      cases h
  | succ t ih =>
    apply northInvariant_step _ ih
    intro i he hp
    exact northTarget_eq (r.adv t) (r.state t).seen i (hframes t i)
      (fun j hj => (ih j).2.1 hj) (fun j => (ih j).1) (hK i).1 (hadm.2.2.1 t i ⟨he, hp⟩)

open MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents in
private lemma northGathers (r : NorthRun) (K : Fin 3 → ℕ) (hK : DefectedAdversarialView.KOk 3 K)
    (hadm : DefectedAdversarialView.Admitted parts_defected_adversarial_one_axis solverAxes
      (DefectedAdversarialView.initialConf solverAxes northAlgo rfl world_spread.2) K r) :
    ∃ T p, ∀ t ≥ T, ∀ i, r.posAt t i = p := by
  have hinv := northInvariant_run r K hK hadm
  obtain ⟨t, -, he, y, hy⟩ := hadm.2.2.2 2 0
  have ht : r.posAt (t + 1) 2 = upperPoint := by
    change ((r.state (t + 1)).conf 2).1.1 = _
    rw [ERun.state, he]
    simp only [EState.run, hy]
    exact (hinv t 2).2.2.2 y hy
  refine ⟨t + 1, upperPoint, ?_⟩
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    intro i
    by_cases hi : i = 2
    · simpa only [hi] using ht
    · exact (hinv (t + 1) i).2.1 hi
  | succ u hu ih =>
    intro i
    exact stays_upper (r.state u) (hinv u) (r.adv u) (r.ev u) i (ih i)

open MobilityMatters.Plane in
noncomputable def northAdv (c : NorthConf) : NorthAdv :=
  (⟨fun _ => compassFrame, fun _ => 1⟩,
    fun i => Classical.choose (DefectedAdversarialView.exists_legalSelection 1 (fun j => (c j).1.1) i))

open MobilityMatters.Assemble.PlaneEvents in
noncomputable def northExec :
    WExecution (DefectedAdversarialView.system solverAxes northAlgo)
      (DefectedAdversarialView.algorithm solverAxes northAlgo) (DefectedAdversarialView.paths solverAxes northAlgo) :=
  let step := fun c : NorthConf => stepW (DefectedAdversarialView.algorithm solverAxes northAlgo)
    (DefectedAdversarialView.paths solverAxes northAlgo) Set.univ (northAdv c) c
  let conf := fun t => step^[t] (DefectedAdversarialView.initialConf solverAxes northAlgo rfl world_spread.2)
  { conf := conf
    sched := fun _ => Set.univ
    adv := fun t => northAdv (conf t)
    step_eq := fun _ => Function.iterate_succ_apply' _ _ _ }

open MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents in
private lemma northExec_legal :
    DefectedAdversarialView.Admitted parts_defected_adversarial_one_axis solverAxes
      (DefectedAdversarialView.initialConf solverAxes northAlgo rfl world_spread.2) (fun _ => 1) northExec.run := by
  have hn : 0 < (3 : ℕ) := by decide
  refine ⟨rfl, ?_, ?_, northExec.run_fair hn (fun i t => ⟨t, le_rfl, Set.mem_univ i⟩)⟩
  · apply PlaneUnit.withUnit_intro
    · apply Assumptions.Model.FramePersistence.guard_intro
      · intro t i
        change compassFrame.similarity ∈ parts_defected_adversarial_one_axis.frames.group.frames
        rw [show compassFrame.similarity = 1 from rfl]
        exact parts_defected_adversarial_one_axis.frames.group.frames.one_mem
      · intro t i
        rfl
    · apply PlaneUnit.holds_of_one
      intro t i
      rfl
  · intro t i hlook
    obtain ⟨he, -⟩ := hlook
    let n := t / (3 * 3)
    let k := t % (3 * 3)
    have hk : k < 3 * 3 := Nat.mod_lt _ (by decide)
    have ht : 3 * 3 * n + k = t := Nat.div_add_mod t (3 * 3)
    rw [← ht, northExec.run_ev hn n k hk] at he
    have hslot : k < 3 := by
      by_contra h
      simp only [slotEv, h, dite_false] at he
      have hs (j : Fin 3) : j ∈ northExec.sched n := Set.mem_univ j
      simp only [hs, ite_true] at he
      split at he
      · cases he
      · cases he
    have hst := (northExec.run_state_slot hn n (northExec.run_state hn n)).1 k hslot.le
    change DefectedAdversarialView.LegalSelection 1 (fun j => ((northExec.run.state t).conf j).1.1)
      i ((northExec.run.adv t).2 i)
    rw [← ht, hst, northExec.run_adv hn n k hk]
    exact Classical.choose_spec (DefectedAdversarialView.exists_legalSelection 1
      (fun j => (northExec.conf n j).1.1) i)

open MobilityMatters.Common in
private lemma northAdmissible :
    (DefectedAdversarialView.readings parts_defected_adversarial_one_axis solverAxes
      goal_defected_adversarial_one_axis).admissible 3 northProgram := by
  refine ⟨?_, ?_, ?_⟩
  · intro a c c' i hpos _
    have heq : c = c' := by
      funext j
      exact Prod.ext (hpos j) (@Subsingleton.elim Unit inferInstance _ _)
    rw [heq]
  · intro F s s' v
    rfl
  · show MobilityMatters.Problems.GatherThreePlus 3
    unfold MobilityMatters.Problems.GatherThreePlus
    omega

/-- **A solver** of the spread start in the defected model: admitted, solving, and with an admitted
gathering run. -/
theorem exists_solver_spread :
    ∃ prog : PlaneProgram axes_defected_adversarial_one_axis 3,
      (DefectedAdversarialView.readings parts_defected_adversarial_one_axis axes_defected_adversarial_one_axis
          goal_defected_adversarial_one_axis).admissible 3 prog ∧
      (DefectedAdversarialView.events parts_defected_adversarial_one_axis
          axes_defected_adversarial_one_axis).solves 3 prog world_spread ∧
      (DefectedAdversarialView.events parts_defected_adversarial_one_axis
          axes_defected_adversarial_one_axis).meets 3 prog world_spread := by
  refine ⟨northProgram, northAdmissible, ?_, ?_⟩
  · intro h K hK r hr
    have he : h = (rfl : world_spread.1 = 3) := Subsingleton.elim _ _
    rw [he] at hr
    exact northGathers r K hK hr
  · have hK : DefectedAdversarialView.KOk 3 (fun _ => 1) := fun _ => ⟨le_rfl, le_rfl⟩
    exact ⟨rfl, (fun _ => 1), hK, northExec.run, northExec_legal,
      northGathers northExec.run _ hK northExec_legal⟩

end MobilityMatters.Survey.Gathering.DefectedAdversarialOneAxisWitness
