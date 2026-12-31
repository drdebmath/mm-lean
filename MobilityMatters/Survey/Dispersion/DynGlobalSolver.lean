module

public import MobilityMatters.Survey.Dispersion.DynGlobalRound
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.DynCap
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.OneInterval

@[expose] public section

/-!
# The solver of `dynamic-global`: the runs (11 Nov 2026)

Lemma (e) of the plan of `proof/dispersion-dynamics.md` §6.  In every admitted run of `program`
(synchronous, fault-free, every round's graph a connected spanning subgraph of the instance's
graph, unique labels, `k ≤ n`):

* the lights never change (`light_const`), so the keys are the labels plus one, pairwise distinct;
* a round of the run is a round of `DynGlobalRound` (`pos_succ`);
* while the agents are not dispersed the occupied nodes grow by one at least, and once dispersed
  they stay (`round_stay`), so the run is dispersed from round `k - 1` on (`dispersed_from`);
* the program meets the goal (`solves`) within `k - 1` rounds (`timeBound`), with memory `0`
  besides the identifier (`capBits_eq_zero`).

The model is read over the parts of the axes (`Compose.partsOf axes goal`, task 90); the round
graphs of an admitted run are read by a `GraphReading`: any one for the lemmas that do not look at
them, and the `1-interval` reading of the variant (`Dynamics.OneInterval.reading`) for those that
do.
-/

namespace MobilityMatters.Survey.Dispersion.DynGlobalSolver

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics

section run

variable {axes : GraphAgentAxes} {goal : GraphAgentGoal} {graphs : GraphReading}
  {w : GraphAgentInstance}

/-- The light of agent `i` before the first round. -/
def light0 (axes : GraphAgentAxes) (w : GraphAgentInstance) (i : Fin w.team) : Mem w.D :=
  ⟨⟨none, 0⟩, (idsOf axes.ids).visible w i, ()⟩

/-- The configuration of the agents (positions and lights) at round `t`. -/
abbrev cfg (e : CapRun capsG program w) (t : ℕ) : Fin w.team → Fin w.n × Mem w.D :=
  fun j => (e.conf t j).1

theorem step_conf (e : CapRun capsG program w)
    (hadm : (partsOf axes goal).CapAdmitted graphs axes capsG program w e)
    (hsync : axes.timing = .sync) (t : ℕ) (i : Fin w.team) :
    (e.conf (t + 1) i).1.1 = pos' w (cfg e t) (e.adv t).extra (e.adv t).board i ∧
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

/-- **The lights never change.** -/
theorem light_const (e : CapRun capsG program w)
    (hadm : (partsOf axes goal).CapAdmitted graphs axes capsG program w e)
    (hsync : axes.timing = .sync) (t : ℕ) (i : Fin w.team) :
    (e.conf t i).1.2 = light0 axes w i := by
  induction t with
  | zero => rw [hadm.2.1]; rfl
  | succ t ih => rw [(step_conf e hadm hsync t i).2, ih]

theorem key_light0 (hids : axes.ids = .unique) (i : Fin w.team) :
    key (light0 axes w i) = w.labels i + 1 := by
  simp only [light0, hids]
  rfl

theorem key_inj (hids : axes.ids = .unique) (hw : (partsOf axes goal).instanceOk axes w)
    (e : CapRun capsG program w)
    (hadm : (partsOf axes goal).CapAdmitted graphs axes capsG program w e)
    (hsync : axes.timing = .sync) (t : ℕ) :
    Function.Injective fun a => key (cfg e t a).2 := by
  intro a b h
  have hu : Function.Injective w.labels := by
    have : (idsOf axes.ids).admits w.labels := hw.2.1
    rw [hids] at this
    exact this
  simp only [cfg, light_const e hadm hsync, key_light0 hids] at h
  exact hu (by omega)

/-- The positions at round `t`. -/
abbrev posAt (e : CapRun capsG program w) (t : ℕ) : Fin w.team → Fin w.n :=
  fun i => (e.conf t i).1.1

/-- The number of occupied nodes at round `t`. -/
noncomputable def occ (e : CapRun capsG program w) (t : ℕ) : ℕ :=
  (Finset.univ.image (posAt e t)).card

/-- The hypotheses on the variant: synchronous, `1-interval` dynamics, unique labels, `k ≤ n`. -/
structure VariantOk (axes : GraphAgentAxes) : Prop where
  sync : axes.timing = .sync
  dyn : axes.dynamics = .oneInterval
  ids : axes.ids = .unique
  count : axes.count = .kLeN

variable (hax : VariantOk axes) (hw : (partsOf axes goal).instanceOk axes w)
  (e : CapRun capsG program w)
  (hadm : (partsOf axes goal).CapAdmitted OneInterval.reading axes capsG program w e)
include hax hw hadm

theorem round_facts (t : ℕ) :
    Function.Injective (fun a => key (cfg e t a).2) ∧ ((e.adv t).extra).Connected ∧
      (e.adv t).extra ≤ w.H ∧ w.team ≤ w.n := by
  have hrg := hadm.2.2.2.2.2
  refine ⟨key_inj hax.ids hw e hadm hax.sync t, ?_, hrg.1 t, ?_⟩
  · exact hrg.2 t
  · have h1 : (countOf axes.count).ok w.team w.n := hw.1
    rw [hax.count] at h1
    exact h1.2

/-- **(d) in the run**: dispersed agents stay. -/
theorem stay_of_inj (t : ℕ) (hinj : Function.Injective (posAt e t)) :
    posAt e (t + 1) = posAt e t := by
  funext i
  obtain ⟨hkey, -, -, -⟩ := round_facts hax hw e hadm t
  rw [posAt, (step_conf e hadm hax.sync t i).1]
  exact round_stay (c := cfg e t) _ hkey hinj i

/-- **(c) in the run**: not dispersed, the occupied nodes grow. -/
theorem occ_grow (t : ℕ) (hnot : ¬ Function.Injective (posAt e t)) : occ e t < occ e (t + 1) := by
  obtain ⟨hkey, hconn, hsub, hkn⟩ := round_facts hax hw e hadm t
  have h := round_grow (c := cfg e t) (e.adv t).board hkey hconn hsub hkn hnot
  have hpos : posAt e (t + 1) = pos' w (cfg e t) (e.adv t).extra (e.adv t).board := by
    funext i; exact (step_conf e hadm hax.sync t i).1
  unfold occ
  rw [hpos]
  exact Finset.card_lt_card h

omit hax hw hadm in
theorem occ_le (t : ℕ) : occ e t ≤ w.team := by
  unfold occ
  exact (Finset.card_image_le).trans (by simp)

omit hax hw hadm in
theorem inj_of_occ (t : ℕ) (h : w.team ≤ occ e t) : Function.Injective (posAt e t) := by
  have hc : (Finset.univ.image (posAt e t)).card = (Finset.univ : Finset (Fin w.team)).card := by
    have := occ_le e t
    unfold occ at h this
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have := Finset.card_image_iff.1 hc
  intro a b hab
  exact this (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab

theorem progress (t : ℕ) : Function.Injective (posAt e t) ∨ t + 1 ≤ occ e t := by
  induction t with
  | zero =>
    right
    unfold occ
    have : (Finset.univ.image (posAt e 0)).Nonempty :=
      Finset.image_nonempty.2 ⟨⟨0, w.hteam⟩, Finset.mem_univ _⟩
    exact this.card_pos
  | succ t ih =>
    by_cases hinj : Function.Injective (posAt e t)
    · left
      rw [stay_of_inj hax hw e hadm t hinj]
      exact hinj
    · right
      have := occ_grow hax hw e hadm t hinj
      rcases ih with h | h
      · exact absurd h hinj
      · omega

theorem stays_from (r : ℕ) (hinj : Function.Injective (posAt e r)) :
    ∀ t ≥ r, posAt e t = posAt e r := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    rw [stay_of_inj hax hw e hadm t (ih ▸ hinj), ih]

/-- **(e) The run is dispersed from round `k - 1` on.** -/
theorem dispersed_from : e.DispersedFrom (w.team - 1) := by
  have hinj : Function.Injective (posAt e (w.team - 1)) := by
    rcases progress hax hw e hadm (w.team - 1) with h | h
    · exact h
    · exact inj_of_occ e _ (by have := w.hteam; omega)
  refine ⟨hinj, fun t ht i => ?_⟩
  exact congrFun (stays_from hax hw e hadm _ hinj t ht) i

omit hax hw hadm in
/-- The memory contents of the run: the initial ones. -/
theorem mem_const (hadm : (partsOf axes goal).CapAdmitted graphs axes capsG program w e)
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

end run

/-! ## The program in the model -/

section model

variable {axes : GraphAgentAxes} {goal : GraphAgentGoal} (hax : VariantOk axes)
include hax

/-- **The program meets the goal** on every admitted instance. -/
theorem solves (w : GraphAgentInstance) (hw : (partsOf axes goal).instanceOk axes w) :
    (partsOf axes goal).capTask OneInterval.reading axes capsG program w := by
  refine ⟨⟨0, ?_⟩, fun e hadm => ⟨_, dispersed_from hax hw e hadm⟩⟩
  rintro _ ⟨r, -, rfl⟩
  show Nat.size (regCode false r) ≤ 0
  simp [regCode]

/-- **Within `k - 1` rounds.** -/
theorem timeBound (w : GraphAgentInstance) (hw : (partsOf axes goal).instanceOk axes w) :
    (partsOf axes goal).CapTimeBound OneInterval.reading axes capsG program w
      (w.team - 1) :=
  fun e hadm => ⟨w.team - 1, by omega, dispersed_from hax hw e hadm⟩

theorem capTime_le_team (w : GraphAgentInstance) (hw : (partsOf axes goal).instanceOk axes w) :
    (partsOf axes goal).capTime OneInterval.reading axes capsG program w ≤ w.team - 1 := by
  classical
  have ht := timeBound hax w hw
  unfold Parts.capTime
  rw [dite_eq_left ⟨_, ht⟩]
  exact Nat.find_min' _ ht

/-- **The memory besides the identifier is `0` bits.** -/
theorem capBits_eq_zero {graphs : GraphReading} (w : GraphAgentInstance) :
    (partsOf axes goal).capBits graphs axes capsG program w = 0 := by
  classical
  have h1 : ((partsOf axes goal).capUsedMemory graphs axes capsG program w).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro x hx y hy
    unfold Parts.capUsedMemory at hx hy
    obtain ⟨e, t, i, hadm, rfl⟩ := (Finset.mem_filter.1 hx).2
    obtain ⟨e', t', i', hadm', rfl⟩ := (Finset.mem_filter.1 hy).2
    exact (mem_const e hadm hax.sync t i).trans (mem_const e' hadm' hax.sync t' i').symm
  have h2 : sSup ((regSize program.usesReg) ''
      (partsOf axes goal).capUsedRegs graphs axes capsG program w) ≤ 0 := by
    apply csSup_le'
    rintro _ ⟨r, -, rfl⟩
    show Nat.size (regCode false r) ≤ 0
    simp [regCode]
  have h3 : Nat.clog 2 ((partsOf axes goal).capUsedMemory graphs axes capsG program w).card =
      0 :=
    Nat.le_zero.1 ((Nat.clog_mono_right 2 h1).trans (Nat.clog_one_right 2).le)
  unfold Parts.capBits
  omega

end model

end MobilityMatters.Survey.Dispersion.DynGlobalSolver
