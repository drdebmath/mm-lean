module

public import MobilityMatters.Survey.DecidingAgents.Models.KnownTeam
public import MobilityMatters.Survey.DecidingAgents.Models.Assumptions.KnownTeam
public import MobilityMatters.Formalization.Claims.DecidingAgents.KnownTeam
public import MobilityMatters.Survey.DecidingAgents.Problems
public import MobilityMatters.Survey.DecidingAgents.KnownTeamMap

@[expose] public section

/-!
# Deciding agents, variant `known_team`: the result row (hub task 413)

Fraigniaud & Pelc, "Decidability classes for mobile agents computing", arXiv 1011.2719
(`papers/Fraigniaud2017Decidability`), §4 p.12 and §5 p.14: if the agents know their number
`k ≥ 2`, they compute an isomorphic copy of the graph with the initial positions (and inputs) of
all agents, and so decide every problem, in finite time (Claims 3.1 p.8, 3.3 p.10, 3.4 p.11).
The row is unchanged by the audit, hub task 191 (APPROVAL #191 of 18 Nov 2026).

| source | Lean | status |
|---|---|---|
| §4 p.12, §5 p.14: `k ≥ 2` known agents decide every problem, time finite | `obligation_Fraigniaud2017Decidability_known_team_0` | PROVED (via `KnownTeamMap.exists_mapping_protocol`, subtask #496, proved) |

## The argument

`KnownTeamMap.exists_mapping_protocol` (subtask #496, the content of Claims 3.3 and 3.4) gives a
program whose states eventually decode to a configuration, and only ever to configurations
isomorphic to the real one. The algorithm `answerProg` moves as that program and outputs, from
its state, the answer of the problem on the decoded configuration (`answer_run`: same states,
nodes and entry ports; `answer_dec_some`: every output is such an answer). Problems are
isomorphism-invariant (`Config.Iso` relabels the agents by `σ` since engine task #510, finding
D5), so every output is the right answer (`known_team_solves`); every agent
decides once its state decodes. The covered class is inhabited by two agents on the one-node
graph (`Problems.teamInst_ok`). All bounds are `finite`.

## Declared deviations of the audit the proof relies on (#191)

* D1: `InstanceOk` admits self-loops and parallel edges, so the claim (and the subtask's
  theorem) covers multigraphs, a larger class than the paper's simple graphs.
* D2 / D3: the algorithm is a program per problem; problems read no identifiers and need not be
  computable (programs are arbitrary functions), so "every problem" is the model's class,
  narrower than the paper's `Δ` in reading no identifiers.
-/

namespace MobilityMatters.Survey.DecidingAgents.RowsKnownTeam

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models

/-- The program that moves as `prog` and outputs, from its state, the answer of the problem on
the configuration its state decodes to (no output while it decodes to none). -/
noncomputable def answerProg (prog : Program) (decode : ℕ → Option Config) (P : Problem) :
    Program := by
  classical
  exact ⟨prog.init, fun s v =>
    ((prog.step s v).1, (prog.step s v).2.1, (decode s).map fun c => decide (P.1 c))⟩

/-- **The answering program moves as `prog`**: same states, nodes and entry ports. -/
theorem answer_run (prog : Program) (decode : ℕ → Option Config) (P : Problem) (K : Know)
    (c : Config) (ids : Fin c.k → ℕ) : ∀ t i,
    (run (answerProg prog decode P) K c ids t i).st = (run prog K c ids t i).st ∧
    (run (answerProg prog decode P) K c ids t i).node = (run prog K c ids t i).node ∧
    (run (answerProg prog decode P) K c ids t i).entry = (run prog K c ids t i).entry := by
  intro t
  induction t with
  | zero => intro i; exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    intro i
    have hv := KnownTeamMap.viewOf_congr c _ _ (fun j => (ih j).1) (fun j => (ih j).2.1) (fun j => (ih j).2.2) i
    show (stepAll _ c _ i).st = (stepAll _ c _ i).st ∧ (stepAll _ c _ i).node =
      (stepAll _ c _ i).node ∧ (stepAll _ c _ i).entry = (stepAll _ c _ i).entry
    unfold stepAll
    simp only [KnownTeamMap.moveAgent_st, hv, (ih i).1]
    refine ⟨rfl, ?_⟩
    exact KnownTeamMap.moveAgent_node c.g _ _ (ih i).2.1 _ _ _ _

/-- **One-step output recursion of the answering program.** The output (`dec`) at time `t + 1` is the output at time `t`, kept if already set (`Option.or`), otherwise the answer `decide (P.1 c)` on the configuration decoded from the state of `prog` at time `t`, if any. Used by `answer_dec_some` and `answer_dec_ne_none`. -/
theorem answer_dec_succ (prog : Program) (decode : ℕ → Option Config) (P : Problem) (K : Know)
    (c : Config) (ids : Fin c.k → ℕ) (t : ℕ) (i : Fin c.k) :
    (run (answerProg prog decode P) K c ids (t + 1) i).dec =
      ((run (answerProg prog decode P) K c ids t i).dec).or
        (by classical exact (decode (run prog K c ids t i).st).map fun c => decide (P.1 c)) := by
  show (stepAll _ c _ i).dec = _
  unfold stepAll
  rw [Problems.moveAgent_dec, (answer_run prog decode P K c ids t i).1]
  rfl

/-- **Every output of the answering program is the answer on a decoded configuration.** -/
theorem answer_dec_some (prog : Program) (decode : ℕ → Option Config) (P : Problem) (K : Know)
    (c : Config) (ids : Fin c.k → ℕ) (i : Fin c.k) : ∀ t b,
    (run (answerProg prog decode P) K c ids t i).dec = some b →
      ∃ t' c', decode (run prog K c ids t' i).st = some c' ∧ (P.1 c' ↔ b = true) := by
  classical
  intro t
  induction t with
  | zero => intro b h; exact absurd h (by simp [run])
  | succ t ih =>
    intro b h
    rw [answer_dec_succ] at h
    cases hd : (run (answerProg prog decode P) K c ids t i).dec with
    | some b' =>
      rw [hd] at h
      simp only [Option.some_or] at h
      exact ih b (hd.trans h)
    | none =>
      rw [hd] at h
      simp only [Option.none_or] at h
      cases hc : decode (run prog K c ids t i).st with
      | none => rw [hc] at h; exact absurd h (by simp)
      | some c' =>
        rw [hc] at h
        simp only [Option.map_some, Option.some.injEq] at h
        refine ⟨t, c', hc, ?_⟩
        rw [← h]; simp

/-- **Once the state decodes, the agent has output.** If `decode` maps the state of `prog` for agent `i` at time `t` to some configuration `c'`, then the answering program has a non-`none` output at time `t + 1`. Proved from `answer_dec_succ`; used in `known_team_solves` for termination and for the output of a witness agent. -/
theorem answer_dec_ne_none (prog : Program) (decode : ℕ → Option Config) (P : Problem) (K : Know)
    (c : Config) (ids : Fin c.k → ℕ) (i : Fin c.k) (t : ℕ) (c' : Config)
    (h : decode (run prog K c ids t i).st = some c') :
    (run (answerProg prog decode P) K c ids (t + 1) i).dec ≠ none := by
  rw [answer_dec_succ, h]
  cases (run (answerProg prog decode P) K c ids t i).dec <;> simp

/-- **The answering program solves every admissible problem instance.** Hypothesis `hprog`: on every instance `w` satisfying `InstanceOk axes_known_team`, every agent eventually decodes its state, and every decoded configuration is isomorphic (`Config.Iso`) to the real one `w.c`. Conclusion `DSolves axes_known_team (answerProg prog decode) w`: every agent eventually outputs; every output is correct (by isomorphism-invariance of the problem, `w.prob.2`, with `answer_dec_some`); and if the problem fails on `w.c`, some agent outputs `false`. Used in `obligation_Fraigniaud2017Decidability_known_team_0`. -/
theorem known_team_solves (prog : Program) (decode : ℕ → Option Config)
    (hprog : ∀ w : DInstance, InstanceOk axes_known_team w → ∀ i : Fin w.c.k,
        (∃ t c', decode (run prog (knowOf axes_known_team w.c) w.c w.ids t i).st = some c') ∧
        ∀ t c', decode (run prog (knowOf axes_known_team w.c) w.c w.ids t i).st = some c' →
          Nonempty (Config.Iso c' w.c))
    (w : DInstance) (hw : InstanceOk axes_known_team w) :
    DSolves axes_known_team (answerProg prog decode) w := by
  refine ⟨hw, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨t, c', hc⟩ := (hprog w hw i).1
    exact ⟨t + 1, answer_dec_ne_none prog decode w.prob _ _ _ i t c' hc⟩
  · intro hP i t b hb
    obtain ⟨t', c', hc, hiff⟩ := answer_dec_some prog decode w.prob _ _ _ i t b hb
    exact hiff.1 ((w.prob.2 c' w.c ((hprog w hw i).2 t' c' hc)).2 hP)
  · intro hP
    have hk : 0 < w.c.k := lt_of_lt_of_le (by norm_num) hw.2.2.1
    let i : Fin w.c.k := ⟨0, hk⟩
    obtain ⟨t, c', hc⟩ := (hprog w hw i).1
    have hne := answer_dec_ne_none prog decode w.prob _ _ _ i t c' hc
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨t', c'', hc', hiff⟩ := answer_dec_some prog decode w.prob _ _ _ i _ b hb
    have hb' : b = false := by
      cases b
      · rfl
      · exact absurd ((w.prob.2 c'' w.c ((hprog w hw i).2 t' c'' hc')).1 (hiff.2 rfl)) hP
    exact ⟨i, t + 1, hb' ▸ hb⟩

/-- **[Fraigniaud2017Decidability], §4 p.12**: with `k ≥ 2` agents that know `k`, one algorithm
decides every problem, in finite time. -/
theorem obligation_Fraigniaud2017Decidability_known_team_0 :
    Claims.deciding_agents.obligation_Fraigniaud2017Decidability_known_team_0 model_known_team
      model_known_team_assumptions := by
  unfold Claims.deciding_agents.obligation_Fraigniaud2017Decidability_known_team_0
  obtain ⟨prog, decode, hprog⟩ := KnownTeamMap.exists_mapping_protocol
  have hw0 := Problems.teamInst_ok axes_known_team 2 (show 2 ≤ 2 from le_rfl)
    ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩ []
  refine ⟨answerProg prog decode, 0, ⟨_, hw0, trivial⟩, trivial, trivial, trivial, ?_⟩
  rintro w ⟨hw, -⟩
  exact known_team_solves prog decode hprog w hw

end MobilityMatters.Survey.DecidingAgents.RowsKnownTeam
