module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.TreeEmbed
public import MobilityMatters.Assemble.CollaborativeExplorationTree

@[expose] public section

/-!
# The phase adversary of Cos25 Lemma 5.2: definitions (hub task #3024, P4d)

Contract #1180, rulings (a)-(c), approved 7 Dec 2026 (Cos25 v2 Lemma 5.2 p.10, App. B.2 p.18).
On the tree instance `E.inst k hk` of a layered instance `I` (`TreeEmbed`), the run of a program in
the global view (`graphAgentSystemG true`, whiteboards `0`) under an adaptive scheduler with a state
(`runSeq`, `runOf`), and the **phase adversary** (`phaseSel`) with cut-off `m`: at phase state `q`
it advances to the phase `q' = advance I P q` (the least `q' ≥ q` that is `len` or with a robot not
on `L(q' + 1)`; phases with nothing to do take no round); before round `m` and while `q' < len` it
activates the least robot not on `L(q' + 1)`, otherwise round robin. `startRound t` is the first
round whose phase is `≥ t`, `phaseStart t` the robots' nodes of `I` then (robots indexed by `Fin k`),
`Reached t`: phase `t` starts within the cut-off.

| Lean | content | status |
|---|---|---|
| `runSeq`, `runOf`, `phaseSel`, `phaseSeq`, `phaseRun`, `phaseAt`, `startRound`, `phaseStart`, `Reached` | the run and the phase adversary | definition |
| `runOf_execOk`, `phaseRun_execOk` | the run follows the global step, boards `0` (`execOk` of the model) | PROVED |
| `phaseRun_fair`, `phaseRun_sequential`, `phaseRun_conf_zero` | fair (round robin after `m`), one robot per round, `initialConf` | PROVED |
| `startRound_zero`, `startRound_spec`, `reached_mono`, `startRound_mono` | the phase start rounds | PROVED |
-/


namespace MobilityMatters.Survey.CollaborativeExploration.PhaseSched

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.CollaborativeExploration.LayeredTree
open MobilityMatters.Survey.CollaborativeExploration.TreeEmbed

noncomputable abbrev X : Parts := partsOf axes_tree_async_global collaborativeExplorationGoal

abbrev Conf (al : GraphAgentAlgorithm) (x : GraphAgentInstance) : Type :=
  Common.Configuration (graphAgentSystem x al.program) al.program.stateType

def env0 (al : GraphAgentAlgorithm) (x : GraphAgentInstance) : (graphAgentSystem x al.program).Adv :=
  ⟨fun _ => 0, ()⟩

noncomputable def gstep (al : GraphAgentAlgorithm) (x : GraphAgentInstance)
    (s : Set (Fin al.program.agents)) (c : Conf al x) : Conf al x :=
  Common.step (graphAgentSystemG true x al.program) (al.program.toAlgorithmG x true) s (env0 al x) c

abbrev Sel (al : GraphAgentAlgorithm) (x : GraphAgentInstance) : Type :=
  ℕ → ℕ → Conf al x → Set (Fin al.program.agents) × ℕ

noncomputable def runSeq (al : GraphAgentAlgorithm) (x : GraphAgentInstance) (c0 : Conf al x)
    (sel : Sel al x) : ℕ → Conf al x × ℕ
  | 0 => (c0, 0)
  | t + 1 =>
    ((gstep al x (sel t (runSeq al x c0 sel t).2 (runSeq al x c0 sel t).1).1 (runSeq al x c0 sel t).1),
      (sel t (runSeq al x c0 sel t).2 (runSeq al x c0 sel t).1).2)

noncomputable def runOf (al : GraphAgentAlgorithm) (x : GraphAgentInstance) (c0 : Conf al x)
    (sel : Sel al x) : GraphAgentExecution al x where
  conf t := (runSeq al x c0 sel t).1
  sched t := (sel t (runSeq al x c0 sel t).2 (runSeq al x c0 sel t).1).1
  adv _ := env0 al x

/-- The run `runOf al x c0 sel`, viewed as the global-view execution (`viewAs true`), has no faults: its adversary is the constant `env0` (whiteboards `0`), so each fault predicate holds by `rfl`. Used by `runOf_execOk`. -/
theorem runOf_noFaults (al : GraphAgentAlgorithm) (x : GraphAgentInstance) (c0 : Conf al x)
    (sel : Sel al x) : Common.NoFaults ((runOf al x c0 sel).viewAs true) := fun _ _ => rfl

/-- Every run `runOf al x c0 sel` of an adaptive scheduler is an execution of the model `X` (`axes_tree_async_global`) on `x`, given `al.program.agents = x.team`: no faults (`runOf_noFaults`), whiteboards `0`, and the two remaining components are discharged by `decide`. Used by `phaseRun_execOk`. -/
theorem runOf_execOk (al : GraphAgentAlgorithm) (x : GraphAgentInstance) (c0 : Conf al x)
    (sel : Sel al x) (h : al.program.agents = x.team) :
    X.execOk axes_tree_async_global x h (runOf al x c0 sel) := by
  refine ⟨runOf_noFaults al x c0 sel, fun _ _ _ => rfl, ?_, ?_⟩
  · intro h; exact absurd h (by decide)
  · intro h; exact absurd h (by decide)

/-! ## The phase adversary -/

variable {w : ℕ} {I : Instance}

/-- The node of `I` at a node of the tree instance (back through `E.node`; `[]` off its image). -/
noncomputable def back (E : TreeEmb w I) (v : Fin E.n) : Node := by
  classical
  exact if h : ∃ u ∈ I.nodes, E.node u = v then h.choose else []

/-- The robots' nodes of `I` in a configuration. -/
noncomputable def posN (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) {al : GraphAgentAlgorithm}
    (c : Conf al (E.inst k hk)) (i : Fin al.program.agents) : Node :=
  back E (c i).1.1

/-- Existence of the phase to advance to: for any `q`, some `q' ≥ q` is either `I.len` or has a robot (nodes `P`, indexed by `ι`) not on `I.layer (q' + 1)`. Witness `max q I.len`, first disjunct. Makes the `Nat.find` in `advance` well defined; also used in `PhaseInv`. -/
theorem advance_exists (I : Instance) {ι : Type*} (P : ι → Node) (q : ℕ) :
    ∃ q', q ≤ q' ∧ (I.len ≤ q' ∨ ∃ i, P i ∉ I.layer (q' + 1)) :=
  ⟨max q I.len, le_max_left _ _, Or.inl (le_max_right _ _)⟩

/-- The current phase: the least `q' ≥ q` that is the end (`len`) or that some robot is not on
`L(q' + 1)` (the phases between `q` and `q'` have nothing to do and take no round). -/
noncomputable def advance (I : Instance) {ι : Type*} (P : ι → Node) (q : ℕ) : ℕ := by
  classical
  exact Nat.find (advance_exists I P q)

/-- Round robin. -/
def rr {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : Fin n := ⟨t % n, Nat.mod_lt _ (by omega)⟩

/-- The least robot not on `L`, if any. -/
noncomputable def pick (L : Finset Node) {n : ℕ} (P : Fin n → Node) : Set (Fin n) := by
  classical
  exact if h : (Finset.univ.filter fun i => P i ∉ L).Nonempty then
    {(Finset.univ.filter fun i => P i ∉ L).min' h} else ∅

/-- **The phase adversary** with cut-off `m`: in round `t`, at phase state `q`, advance the phase
to `q'`; before the cut-off and while `q' < len`, activate the least robot not on `L(q' + 1)`;
otherwise round robin. -/
noncomputable def phaseSel (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) : Sel al (E.inst k hk) := fun t q c =>
  (if m ≤ t ∨ I.len ≤ advance I (posN E k hk c) q then {rr al.program.hagents t}
    else pick (I.layer (advance I (posN E k hk c) q + 1)) (posN E k hk c),
   advance I (posN E k hk c) q)

/-- The sequence (configuration, phase state) of the phase adversary's run from the initial
configuration of the model. -/
noncomputable def phaseSeq (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) : ℕ → Conf al (E.inst k hk) × ℕ :=
  runSeq al (E.inst k hk) (X.initialConf (E.inst k hk) al.program h) (phaseSel E k hk al m)

/-- **The phase adversary's run** (an execution of the model). -/
noncomputable def phaseRun (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) : GraphAgentExecution al (E.inst k hk) :=
  runOf al (E.inst k hk) (X.initialConf (E.inst k hk) al.program h) (phaseSel E k hk al m)

/-- The phase in round `r` (after advancing). -/
noncomputable def phaseAt (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) (r : ℕ) : ℕ :=
  advance I (posN E k hk (phaseSeq E k hk al m h r).1) (phaseSeq E k hk al m h r).2

/-- Phase `t` starts within the cut-off `m`. -/
def Reached (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) (t : ℕ) : Prop :=
  ∃ r ≤ m, t ≤ phaseAt E k hk al m h r

/-- The round in which phase `t` starts (`0` if never). -/
noncomputable def startRound (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) (t : ℕ) : ℕ := by
  classical
  exact if hr : ∃ r, t ≤ phaseAt E k hk al m h r then Nat.find hr else 0

/-- The robots' nodes of `I` at the start of phase `t`, robots indexed by `Fin k`. -/
noncomputable def phaseStart (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) (t : ℕ) : Fin k → Node := fun i =>
  posN E k hk (phaseSeq E k hk al m h (startRound E k hk al m h t)).1 (Fin.cast h.symm i)

/-! ## Basic facts -/

/-- The configuration of `phaseRun` in round `r` is the first component of `phaseSeq` at `r` (definitional, `rfl`). -/
theorem phaseRun_conf (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) (r : ℕ) :
    (phaseRun E k hk al m h).conf r = (phaseSeq E k hk al m h r).1 := rfl

/-- The phase adversary's run starts in the model's initial configuration `X.initialConf` of the tree instance (definitional, `rfl`). Used in `PhaseEnd` together with `phaseRun_execOk`. -/
theorem phaseRun_conf_zero (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) :
    (phaseRun E k hk al m h).conf 0 = X.initialConf (E.inst k hk) al.program h := rfl

theorem phaseRun_sched (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) (r : ℕ) :
    (phaseRun E k hk al m h).sched r =
      if m ≤ r ∨ I.len ≤ phaseAt E k hk al m h r then {rr al.program.hagents r}
      else pick (I.layer (phaseAt E k hk al m h r + 1)) (posN E k hk (phaseSeq E k hk al m h r).1) :=
  rfl

theorem phaseSeq_succ (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) (r : ℕ) :
    phaseSeq E k hk al m h (r + 1) =
      (gstep al (E.inst k hk) ((phaseRun E k hk al m h).sched r) (phaseSeq E k hk al m h r).1,
        phaseAt E k hk al m h r) := rfl

theorem phaseRun_execOk (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) :
    X.execOk axes_tree_async_global (E.inst k hk) h (phaseRun E k hk al m h) :=
  runOf_execOk _ _ _ _ h

theorem pick_sub (L : Finset Node) {n : ℕ} (P : Fin n → Node) :
    ∀ i j, i ∈ pick L P → j ∈ pick L P → i = j := by
  intro i j hi hj
  unfold pick at hi hj
  split_ifs at hi hj with hne
  · exact hi.trans hj.symm
  · exact absurd hi (Set.notMem_empty _)

theorem phaseRun_sequential (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) : sequential (phaseRun E k hk al m h) := by
  intro t i j hi hj
  rw [phaseRun_sched] at hi hj
  split_ifs at hi hj
  · exact hi.trans hj.symm
  · exact pick_sub _ _ i j hi hj

theorem phaseRun_fair (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) :
    X.timing.predicate (phaseRun E k hk al m h).sched := by
  show MobilityMatters.Schedule.RoundSchedule.Fair _
  intro i t
  have hn : 1 ≤ al.program.agents := al.program.hagents
  have h1 : max t m ≤ max t m * al.program.agents := Nat.le_mul_of_pos_right _ hn
  have h2 := le_max_left t m
  have h3 := le_max_right t m
  refine ⟨(max t m) * al.program.agents + i.val, by omega, ?_⟩
  rw [phaseRun_sched, if_pos (Or.inl (by omega)), Set.mem_singleton_iff]
  apply Fin.ext
  simp [rr, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]

theorem startRound_zero (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) : startRound E k hk al m h 0 = 0 := by
  classical
  unfold startRound
  rw [dite_cond_eq_true (eq_true ⟨0, Nat.zero_le _⟩)]
  exact (Nat.find_eq_zero _).2 (Nat.zero_le _)

theorem startRound_spec (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) {t : ℕ} (hr : Reached E k hk al m h t) :
    startRound E k hk al m h t ≤ m ∧ t ≤ phaseAt E k hk al m h (startRound E k hk al m h t) ∧
      ∀ r < startRound E k hk al m h t, phaseAt E k hk al m h r < t := by
  classical
  obtain ⟨r, hrm, hr⟩ := hr
  have hex : ∃ r, t ≤ phaseAt E k hk al m h r := ⟨r, hr⟩
  unfold startRound
  rw [dite_cond_eq_true (eq_true hex)]
  refine ⟨(Nat.find_min' hex hr).trans hrm, Nat.find_spec hex, fun r' hr' => ?_⟩
  exact Nat.lt_of_not_le (Nat.find_min hex hr')

theorem reached_mono (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) {t t' : ℕ} (htt : t' ≤ t) (hr : Reached E k hk al m h t) :
    Reached E k hk al m h t' := by
  obtain ⟨r, hrm, hr⟩ := hr
  exact ⟨r, hrm, htt.trans hr⟩

theorem startRound_mono (E : TreeEmb w I) (k : ℕ) (hk : 1 ≤ k) (al : GraphAgentAlgorithm)
    (m : ℕ) (h : al.program.agents = k) {t t' : ℕ} (htt : t' ≤ t) (hr : Reached E k hk al m h t) :
    startRound E k hk al m h t' ≤ startRound E k hk al m h t := by
  have h1 := startRound_spec E k hk al m h hr
  have h2 := startRound_spec E k hk al m h (reached_mono E k hk al m h htt hr)
  by_contra hlt
  have := h2.2.2 _ (Nat.lt_of_not_le hlt)
  have := h1.2.1
  omega

end MobilityMatters.Survey.CollaborativeExploration.PhaseSched
