module

public import MobilityMatters.Survey.Dispersion.DynRingProgram
public import MobilityMatters.Survey.Dispersion.CapTimeLower

@[expose] public section

/-!
# The `dynamic-ring` solver: the runs and the rows (11 Nov 2026)

Lemma 5 of the plan of `proof/dispersion-dynamics.md` §9.  In every admitted run of the program of
`DynRingProgram` on a chiral ring (synchronous, every round's graph a connected spanning subgraph
of the ring, unique labels, `k ≤ n`): the lights never change; a round is a round of the rule
(`move_eq`); while the agents are not dispersed the occupied nodes grow (`keep`, `fill`; the round's
graph misses at most one edge, `one_missing`); dispersed agents stay (`next_of_disp`).  So the run is
dispersed from round `k - 1` on, with no memory.  The rows of `dynamic-ring` follow, exactly as
generated.

The model is read over the parts of the axes (`Compose.partsOf axes goal`, task 90); the round
graphs of an admitted run are read by a `GraphReading`: any one for the lemmas that do not look at
them, and the `1-interval` reading of the variant (`Dynamics.OneInterval.reading`) for those that
do.
An admitted instance of the capability model is `(partsOf axes goal).instanceOk axes w ∧
(capsR.chiral = true → PortsChiral w)` (the legacy `CapInstanceOk capsR axes w`, unfolded).
-/

namespace MobilityMatters.Survey.Dispersion.DynRingRows

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound Function
open MobilityMatters.Survey.Dispersion.Models MobilityMatters.Survey.Dispersion.RingTimeLower
open MobilityMatters.Survey.Dispersion.DynRingChains MobilityMatters.Survey.Dispersion.DynRingRound
open MobilityMatters.Survey.Dispersion.DynRingCycle MobilityMatters.Survey.Dispersion.DynRingSolver
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics

/-- The hypotheses on the variant: synchronous, `1-interval`, unique labels, `k ≤ n`, a ring. -/
structure VariantOk (axes : GraphAgentAxes) : Prop where
  sync : axes.timing = .sync
  dyn : axes.dynamics = .oneInterval
  ids : axes.ids = .unique
  count : axes.count = .kLeN
  ring : axes.topology = .ring

section run

variable {axes : GraphAgentAxes} {goal : GraphAgentGoal} {graphs : GraphReading}
  {w : GraphAgentInstance}

/-- The light of agent `i` before the first round. -/
def light0 (axes : GraphAgentAxes) (w : GraphAgentInstance) (i : Fin w.team) : Mem w.D :=
  ⟨⟨none, 0⟩, (idsOf axes.ids).visible w i, ()⟩

/-- The configuration of the agents at round `t`. -/
abbrev cfg (e : CapRun capsR program w) (t : ℕ) : Fin w.team → Fin w.n × Mem w.D :=
  fun j => (e.conf t j).1

theorem step_conf (e : CapRun capsR program w)
    (hadm : (partsOf axes goal).CapAdmitted graphs axes capsR program w e)
    (hsync : axes.timing = .sync) (t : ℕ) (i : Fin w.team) :
    (e.conf (t + 1) i).1.1 = capMove w (e.adv t).extra (e.conf t i).1.1
        (act (view (cfg e t) (e.adv t).extra (e.adv t).board i)) ∧
      (e.conf (t + 1) i).1.2 = (e.conf t i).1.2 := by
  have hstep := hadm.2.2.1 t i
  have hfs : (timingOf axes.timing).predicate e.sched := hadm.1
  rw [hsync] at hfs
  have hi : i ∈ e.sched t := by
    have : e.sched t = Set.univ := hfs t
    rw [this]; trivial
  unfold Common.RelaxedExecution.FollowsStep at hstep
  rw [hstep]
  unfold Common.step
  rw [ite_eq_left hi]
  exact ⟨rfl, rfl⟩

theorem light_const (e : CapRun capsR program w)
    (hadm : (partsOf axes goal).CapAdmitted graphs axes capsR program w e)
    (hsync : axes.timing = .sync) (t : ℕ) (i : Fin w.team) :
    (e.conf t i).1.2 = light0 axes w i := by
  induction t with
  | zero => rw [hadm.2.1]; rfl
  | succ t ih => rw [(step_conf e hadm hsync t i).2, ih]

theorem key_inj (hids : axes.ids = .unique) (hw : (partsOf axes goal).instanceOk axes w)
    (e : CapRun capsR program w)
    (hadm : (partsOf axes goal).CapAdmitted graphs axes capsR program w e)
    (hsync : axes.timing = .sync) (t : ℕ) : Injective (keyF (cfg e t)) := by
  intro a b h
  have hu : Injective w.labels := by
    have : (idsOf axes.ids).admits w.labels := hw.2.1
    rw [hids] at this
    exact this
  simp only [keyF, cfg, light_const e hadm hsync] at h
  simp only [light0, hids] at h
  change w.labels a + 1 = w.labels b + 1 at h
  exact hu (by omega)

/-- The positions at round `t`. -/
abbrev posAt (e : CapRun capsR program w) (t : ℕ) : Fin w.team → Fin w.n :=
  fun i => (e.conf t i).1.1

/-- The number of occupied nodes at round `t`. -/
noncomputable def occ (e : CapRun capsR program w) (t : ℕ) : ℕ :=
  (Finset.univ.image (posAt e t)).card

/-- The memory contents of the run: the initial ones. -/
theorem mem_const (e : CapRun capsR program w)
    (hadm : (partsOf axes goal).CapAdmitted graphs axes capsR program w e)
    (hsync : axes.timing = .sync) (t : ℕ) (i : Fin w.team) :
    ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) =
      ((0 : Fin 1), (0 : Fin 1), (none : Option (Fin w.D))) := by
  have h := light_const e hadm hsync t i
  have hs : ∀ a b : Fin program.states, a = b := fun a b =>
    Fin.ext (by have h1 : a.val < 1 := a.isLt; have h2 : b.val < 1 := b.isLt; omega)
  have hd : ∀ a b : Fin program.dataStates, a = b := fun a b =>
    Fin.ext (by have h1 : a.val < 1 := a.isLt; have h2 : b.val < 1 := b.isLt; omega)
  refine Prod.ext (hs _ _) (Prod.ext (hd _ _) ?_)
  change (e.conf t i).1.2.mem.entry = none
  rw [h]
  rfl

variable (hax : VariantOk axes)
  (hw : (partsOf axes goal).instanceOk axes w ∧ (capsR.chiral = true → PortsChiral w))
  (e : CapRun capsR program w)
  (hadm : (partsOf axes goal).CapAdmitted OneInterval.reading axes capsR program w e)
include hax hw hadm

/-- **A round of the run is a round of the rule.** -/
theorem pos_succ (t : ℕ) :
    posAt e (t + 1) = next (succ w) (pred w) (Ed (e.adv t).extra) (posAt e t)
      (keyF (cfg e t)) := by
  funext i
  rw [posAt, (step_conf e hadm hax.sync t i).1]
  exact move_eq hax.ring hw.1 (hw.2 rfl) _ _ _ i

omit hw in
theorem round_graph (t : ℕ) : (e.adv t).extra ≤ w.H ∧ (e.adv t).extra.Connected := by
  have hrg := hadm.2.2.2.2.2
  exact ⟨hrg.1 t, hrg.2 t⟩

theorem hmiss (t : ℕ) : ∀ u u', ¬ Ed (e.adv t).extra u → ¬ Ed (e.adv t).extra u' → u = u' := by
  intro u u' hu hu'
  obtain ⟨b, hb, rfl⟩ := iterate_surj hax.ring hw.1 (hw.2 rfl) u u'
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · subst h0; rfl
  · exfalso
    obtain ⟨hle, hconn⟩ := round_graph hax e hadm t
    have := one_missing hax.ring hw.1 (hw.2 rfl) _ hle hconn u h0 hb (by simpa [Ed] using hu)
    apply hu'
    simpa [Ed, iterate_succ_apply'] using this

/-- **Dispersed agents stay.** -/
theorem stay_of_inj (t : ℕ) (hinj : Injective (posAt e t)) : posAt e (t + 1) = posAt e t := by
  rw [pos_succ hax hw e hadm]
  funext i
  apply next_of_disp (pred_succ hax.ring hw.1 (hw.2 rfl)) (succ_pred hax.ring hw.1 (hw.2 rfl))
    (key_inj hax.ids hw.1 e hadm hax.sync t)
  intro x
  classical
  unfold cnt
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hab (hinj (ha.trans hb.symm))

/-- **Not dispersed, the occupied nodes grow.** -/
theorem occ_grow (t : ℕ) (hnot : ¬ Injective (posAt e t)) : occ e t < occ e (t + 1) := by
  classical
  have hgf := pred_succ hax.ring hw.1 (hw.2 rfl)
  have hfg := succ_pred hax.ring hw.1 (hw.2 rfl)
  have hkey := key_inj hax.ids hw.1 e hadm hax.sync t
  set p := posAt e t
  -- a multinode
  obtain ⟨a, b, hab, hpab⟩ : ∃ a b, a ≠ b ∧ p a = p b := by
    by_contra h; push Not at h
    exact hnot fun a b hp => by_contra fun hne => h a b hne hp
  have hm : ∃ m, 2 ≤ cnt p m := by
    refine ⟨p a, ?_⟩
    unfold cnt
    exact Finset.one_lt_card.2 ⟨a, by simp, b, by simp [hpab], hab⟩
  -- a hole
  have hkn : w.team ≤ w.n := by
    have h1 : (countOf axes.count).ok w.team w.n := hw.1.1
    rw [hax.count] at h1
    exact h1.2
  have hh : ∃ h, cnt p h = 0 := by
    by_contra hno
    push Not at hno
    have hsurj : Surjective p := fun y => by
      have := hno y
      obtain ⟨j, hj⟩ := exists_agent p (show 1 ≤ cnt p y by omega)
      exact ⟨j, hj⟩
    have hcard : Fintype.card (Fin w.n) ≤ Fintype.card (Fin w.team) :=
      Fintype.card_le_of_surjective _ hsurj
    simp only [Fintype.card_fin] at hcard
    have hbij : Bijective p :=
      (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp; omega⟩
    exact hnot hbij.1
  have hsurjf : ∀ x y, ∃ c, (succ w)^[c] x = y := fun x y => by
    obtain ⟨c, -, hc⟩ := iterate_surj hax.ring hw.1 (hw.2 rfl) x y
    exact ⟨c, hc⟩
  rw [occ, occ, pos_succ hax hw e hadm]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨j, h, hh0, hj⟩ := fill hgf hfg hkey hsurjf (hmiss hax hw e hadm t) hm hh
    refine ⟨h, hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j), fun hmem => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
    exact cnt_zero p hh0 i hi
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj⟩ := keep hgf hfg hkey i
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩

omit hax hw hadm in
theorem occ_le (t : ℕ) : occ e t ≤ w.team := by
  unfold occ
  exact (Finset.card_image_le).trans (by simp)

omit hax hw hadm in
theorem inj_of_occ (t : ℕ) (h : w.team ≤ occ e t) : Injective (posAt e t) := by
  have hc : (Finset.univ.image (posAt e t)).card = (Finset.univ : Finset (Fin w.team)).card := by
    have := occ_le e t
    unfold occ at h this
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have := Finset.card_image_iff.1 hc
  intro a b hab
  exact this (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab

theorem progress (t : ℕ) : Injective (posAt e t) ∨ t + 1 ≤ occ e t := by
  induction t with
  | zero =>
    right
    unfold occ
    exact (Finset.image_nonempty.2 ⟨⟨0, w.hteam⟩, Finset.mem_univ _⟩).card_pos
  | succ t ih =>
    by_cases hinj : Injective (posAt e t)
    · left
      rw [stay_of_inj hax hw e hadm t hinj]
      exact hinj
    · right
      have := occ_grow hax hw e hadm t hinj
      rcases ih with h | h
      · exact absurd h hinj
      · omega

theorem stays_from (r : ℕ) (hinj : Injective (posAt e r)) :
    ∀ t ≥ r, posAt e t = posAt e r := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [stay_of_inj hax hw e hadm t (ih ▸ hinj), ih]

/-- **The run is dispersed from round `k - 1` on.** -/
theorem dispersed_from : e.DispersedFrom (w.team - 1) := by
  have hinj : Injective (posAt e (w.team - 1)) := by
    rcases progress hax hw e hadm (w.team - 1) with h | h
    · exact h
    · exact inj_of_occ e _ (by have := w.hteam; omega)
  exact ⟨hinj, fun t ht i => congrFun (stays_from hax hw e hadm _ hinj t ht) i⟩

end run

/-! ## The program in the model -/

section model

variable {axes : GraphAgentAxes} {goal : GraphAgentGoal} (hax : VariantOk axes)
include hax

theorem solves (w : GraphAgentInstance)
    (hw : (partsOf axes goal).instanceOk axes w ∧ (capsR.chiral = true → PortsChiral w)) :
    (partsOf axes goal).capTask OneInterval.reading axes capsR program w := by
  refine ⟨⟨0, ?_⟩, fun e hadm => ⟨_, dispersed_from hax hw e hadm⟩⟩
  rintro _ ⟨r, -, rfl⟩
  show Nat.size (regCode false r) ≤ 0
  simp [regCode]

theorem capTime_le_team (w : GraphAgentInstance)
    (hw : (partsOf axes goal).instanceOk axes w ∧ (capsR.chiral = true → PortsChiral w)) :
    (partsOf axes goal).capTime OneInterval.reading axes capsR program w ≤ w.team - 1 :=
  CapTimeLower.capTime_le_parts _ _ _ _ _ _ _ fun e hadm =>
    ⟨w.team - 1, by omega, dispersed_from hax hw e hadm⟩

theorem timeBounded (w : GraphAgentInstance)
    (hw : (partsOf axes goal).instanceOk axes w ∧ (capsR.chiral = true → PortsChiral w)) :
    ∃ t, (partsOf axes goal).CapTimeBound OneInterval.reading axes capsR program w t :=
  ⟨w.team - 1, fun e hadm => ⟨w.team - 1, by omega, dispersed_from hax hw e hadm⟩⟩

theorem capBits_eq_zero {graphs : GraphReading} (w : GraphAgentInstance) :
    (partsOf axes goal).capBits graphs axes capsR program w = 0 := by
  classical
  have h1 : ((partsOf axes goal).capUsedMemory graphs axes capsR program w).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro x hx y hy
    unfold Parts.capUsedMemory at hx hy
    obtain ⟨e, t, i, hadm, rfl⟩ := (Finset.mem_filter.1 hx).2
    obtain ⟨e', t', i', hadm', rfl⟩ := (Finset.mem_filter.1 hy).2
    exact (mem_const e hadm hax.sync t i).trans (mem_const e' hadm' hax.sync t' i').symm
  have h2 : sSup ((regSize program.usesReg) ''
      (partsOf axes goal).capUsedRegs graphs axes capsR program w) ≤ 0 := by
    apply csSup_le'
    rintro _ ⟨r, -, rfl⟩
    show Nat.size (regCode false r) ≤ 0
    simp [regCode]
  have h3 : Nat.clog 2 ((partsOf axes goal).capUsedMemory graphs axes capsR program w).card =
      0 :=
    Nat.le_zero.1 ((Nat.clog_mono_right 2 h1).trans (Nat.clog_one_right 2).le)
  unfold Parts.capBits
  omega

end model

/-! ## The rows -/

theorem variantOk : VariantOk axes_dynamic_ring := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem admits_iff (u : CapProgram) (w : GraphAgentInstance) :
    model_dynamic_ring.admits u w ↔
      (partsOf axes_dynamic_ring familyGoal).instanceOk axes_dynamic_ring w ∧
        (capsR.chiral = true → PortsChiral w) :=
  Iff.rfl

theorem bits_zero (w : GraphAgentInstance) : model_dynamic_ring.bits program w = 0 := by
  change (partsOf axes_dynamic_ring familyGoal).capBits OneInterval.reading axes_dynamic_ring capsR
    program w +
    (if false then capLabelCharge program w else 0) = 0
  rw [capBits_eq_zero variantOk]
  rfl

theorem kn (w : GraphAgentInstance)
    (hw : (partsOf axes_dynamic_ring familyGoal).instanceOk axes_dynamic_ring w ∧
      (capsR.chiral = true → PortsChiral w)) :
    w.team ≤ w.n := by
  have h1 := hw.1.1
  change Graphs.AtMostNodes w.team w.n at h1
  exact h1.2

/-- An admitted instance: the ring of three nodes, three agents on one node. -/
theorem admitted_ring3 :
    (partsOf axes_dynamic_ring familyGoal).instanceOk axes_dynamic_ring
        (ringInst 0 3 (by norm_num)) ∧
      (capsR.chiral = true → PortsChiral (ringInst 0 3 (by norm_num))) :=
  ⟨ringInst_ok axes_dynamic_ring 0 3 (by norm_num) le_rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl,
    fun _ => CapTimeLower.ringInst_chiral 0 3 (by norm_num)⟩

theorem solver_dynamic_ring :
    ∃ u : model_dynamic_ring.Algo, ∀ w, model_dynamic_ring.admits u w →
      model_dynamic_ring.Solves u w :=
  ⟨program, fun w hw => solves (goal := familyGoal) variantOk w hw⟩

/-- The claim with `k = n`, memory `O(1)` and time `O(n)`. -/
theorem claim_full :
    ∃ alg : model_dynamic_ring.Algo, ∃ C : ℕ, MeetsOn model_dynamic_ring
      (fun w => Covers model_dynamic_ring Bound.finite C alg w ∧
        model_dynamic_ring.team w = model_dynamic_ring.size w)
      Bound.finite (Bound.bigO fun _ => 1) (Bound.bigO fun w => model_dynamic_ring.size w) alg := by
  refine ⟨program, 0, ⟨⟨_, ⟨admitted_ring3, trivial⟩, rfl⟩, trivial, ⟨0, fun w _ => ?_⟩,
    ⟨⟨1, fun w hw => ?_⟩, fun w hw => timeBounded (goal := familyGoal) variantOk w hw.1.1⟩,
    fun w hw => solves (goal := familyGoal) variantOk w hw.1.1⟩⟩
  · exact (bits_zero w).le.trans (Nat.zero_le _)
  · have h1 := capTime_le_team (goal := familyGoal) variantOk w hw.1.1
    have h2 := kn w hw.1.1
    change (partsOf axes_dynamic_ring familyGoal).capTime OneInterval.reading axes_dynamic_ring
      capsR program w ≤
      1 * w.n + 1
    omega

/-- **Row `Agarwalla2018DynamicRings_dynamic_ring_0`** (`k = n`, memory `O(1)`, time `O(n)`),
exactly as generated. -/
theorem obligation_Agarwalla2018DynamicRings_dynamic_ring_0 :
    Claims.dispersion.obligation_Agarwalla2018DynamicRings_dynamic_ring_0 model_dynamic_ring
      model_dynamic_ring_assumptions :=
  claim_full

/-- **Row `optimal_memory_dynamic_ring`** (memoryless apart from identifiers), exactly as
generated. -/
theorem obligation_optimal_memory_dynamic_ring :
    Claims.dispersion.obligation_optimal_memory_dynamic_ring_upper model_dynamic_ring
      model_dynamic_ring_assumptions :=
  claim_full

/-- **Row `Mondal2025DkDDynamicRing_dynamic_ring_1`** (every team, time `O(n)`), exactly as
generated. -/
theorem obligation_Mondal2025DkDDynamicRing_dynamic_ring_1 :
    Claims.dispersion.obligation_Mondal2025DkDDynamicRing_dynamic_ring_1 model_dynamic_ring
      model_dynamic_ring_assumptions := by
  refine ⟨program, 0, ⟨⟨_, admitted_ring3, trivial⟩, trivial, trivial,
    ⟨⟨1, fun w hw => ?_⟩, fun w hw => timeBounded (goal := familyGoal) variantOk w hw.1⟩,
    fun w hw => solves (goal := familyGoal) variantOk w hw.1⟩⟩
  have h1 := capTime_le_team (goal := familyGoal) variantOk w hw.1
  have h2 := kn w hw.1
  change (partsOf axes_dynamic_ring familyGoal).capTime OneInterval.reading axes_dynamic_ring capsR
      program w ≤
    1 * w.n + 1
  omega

/-- **Row `Mondal2025SimulatingChirality_dynamic_ring_2`** (`k ≥ 3`, time `O(k n)`), exactly as
generated (the model has chirality, which the source does without: weaker than the source). -/
theorem obligation_Mondal2025SimulatingChirality_dynamic_ring_2 :
    Claims.dispersion.obligation_Mondal2025SimulatingChirality_dynamic_ring_2 model_dynamic_ring
      model_dynamic_ring_assumptions := by
  refine ⟨program, 0, ⟨⟨_, admitted_ring3, show 3 ≤ 3 from le_rfl⟩, trivial, trivial,
    ⟨⟨1, fun w hw => ?_⟩, fun w hw => timeBounded (goal := familyGoal) variantOk w hw.1⟩,
    fun w hw => solves (goal := familyGoal) variantOk w hw.1⟩⟩
  have h1 := capTime_le_team (goal := familyGoal) variantOk w hw.1
  have h2 := kn w hw.1
  have h3 : w.team ≤ w.team * w.n :=
    Nat.le_mul_of_pos_right w.team (show 0 < w.n by have := w.hteam; omega)
  change (partsOf axes_dynamic_ring familyGoal).capTime OneInterval.reading axes_dynamic_ring capsR
      program w ≤
    1 * (w.team * w.n) + 1
  omega

/-- **Row `lb_Mondal2025DkDDynamicRing_dynamic_ring_0`** (`Ω(n)` with `k = n`), with its
non-vacuity witness in the same model. -/
theorem obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0_nonvacuous :
    Claims.dispersion.obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0 model_dynamic_ring
        model_dynamic_ring_assumptions CapTimeLower.DynRingRooted ∧
      ∃ u : model_dynamic_ring.Algo, ∀ w, model_dynamic_ring.admits u w →
        model_dynamic_ring.Solves u w :=
  ⟨CapTimeLower.obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0, solver_dynamic_ring⟩

/-- **Row `optimal_time_dynamic_ring`** (`Θ(n)` with `k = n`), exactly as generated. -/
theorem obligation_optimal_time_dynamic_ring :
    Claims.dispersion.obligation_optimal_time_dynamic_ring model_dynamic_ring
      model_dynamic_ring_assumptions CapTimeLower.DynRingRooted :=
  ⟨claim_full, CapTimeLower.obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0⟩

#print axioms obligation_Agarwalla2018DynamicRings_dynamic_ring_0
#print axioms obligation_optimal_memory_dynamic_ring
#print axioms obligation_Mondal2025DkDDynamicRing_dynamic_ring_1
#print axioms obligation_Mondal2025SimulatingChirality_dynamic_ring_2
#print axioms obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0_nonvacuous
#print axioms obligation_optimal_time_dynamic_ring

end MobilityMatters.Survey.Dispersion.DynRingRows
