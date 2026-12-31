module

public import MobilityMatters.Survey.Rendezvous.TreeLabelLower
public import MobilityMatters.Formalization.Bound.Rendezvous.Labelled
public import MobilityMatters.Survey.Rendezvous.Rows.LabelledCliquesLower
public import MobilityMatters.Survey.Rendezvous.Rows.LabelledKowalski
public import MobilityMatters.Survey.Rendezvous.Rows.LabelledTaShma

@[expose] public section

/-!
# Rendezvous, variant `labelled`: the outstanding source-scoped rows (hub task #907)

Model: `Models.model_labelled` (arbitrary connected finite graphs, two agents with distinct
positive labels, adversarial wake-ups, time from the later wake-up; #310 ruling, 28 Nov 2026).

| Row | Source | Lean | Status |
|---|---|---|---|
| `obligation_lb_Dessmark2006Deterministic_labelled_3` (`Ω(log λ)`) | [Dessmark2006Deterministic] Thm 2.3 p.74, two-node graph, simultaneous start | `obligation_lb_Dessmark2006Deterministic_labelled_3` below | **PROVED** at `_at_model` |
| `obligation_lb_Dessmark2006Deterministic_labelled_2` (`Ω(n²)`) | Thm 4.4, two cliques | subtask #2135, `Rows/LabelledCliquesLower.lean` | the current existential `_at_model` statement is proved (exponential-label ring witness); **Thm 4.4 credit WITHHELD** (coordinator ruling 1 Dec 2026: needs a source-faithful arbitrary-label-pair binding) |
| `obligation_Kowalski2008Meet_labelled_1` | [Kowalski2008Meet] | subtask #2136, `Rows/LabelledKowalski.lean` | proved at `_at_model` (submitted, review ok); qualifier: restricted, a dormant agent can be met (#310 M1) |
| `obligation_TaShma2014Deterministic_labelled_2` | [TaShma2014Deterministic] | subtask #2137, `Rows/LabelledTaShma.lean` | proved at `_at_model` (accepted, Lean bdbada530); qualifier: restricted, a dormant agent can be met (#310 M1) |

**The `Ω(log λ)` proof** is the source's, as in `TreeLabelLower.lb_trees_label`: on the two-node
graph `k2Inst a b` with simultaneous start a lone agent's position is a function of its label;
among the labels of `[2^{K+1}, 2^{K+2})` two share their first `K` move parities
(`exists_same_code`), and placed at the two nodes they stay apart for `K` rounds (`apart`; a
crossing is not a meeting).  The synchronous bound carries over to the delayed model with delay 0
(`needsOmegaTimeT_D_parts`).  A lower bound is unaffected by the dormant-agent qualification
(#310 M1).
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.LabelledRemaining

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule
open MobilityMatters.Survey.Rendezvous.TreeDistanceLower
open MobilityMatters.Survey.Rendezvous.TreeLabelLower
open MobilityMatters.Survey.Dispersion.PathInstance

/-- The synchronous model of the variant `labelled` (no start delay). -/
noncomputable abbrev syncLab : Formalization.Model :=
  composeArbitrary Models.axes_labelled Models.familyGoal false
    (partsOf Models.axes_labelled Models.familyGoal)

/-- The two-node instance `k2Inst a b` is admissible in the model `labelled`: for positive, distinct labels `a` and `b` it satisfies `arbitraryInstanceOk` (a two-node tree, two agents, distinct positive labels, graph size and label space within bounds). -/
theorem k2Inst_ok_labelled (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (partsOf Models.axes_labelled Models.familyGoal).arbitraryInstanceOk
      Models.axes_labelled (k2Inst a b) := by
  have htree : (SimpleGraph.pathGraph 2).IsTree := pathGraph_isTree 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · show 1 ≤ 2; norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [k2Inst]
  · intro i
    show 0 < (if i.val = 0 then a else b)
    split_ifs <;> assumption
  · exact ⟨by show 1 ≤ 2; norm_num, le_rfl, fun _ => rfl⟩
  · trivial
  · exact htree.1
  · intro _; exact htree.1
  · intro _ u v huv; exact huv.symm
  · show 1 ≤ 2; norm_num

/-- The path instance `pairPath m k hk` (with `k ≥ 1` agents) is admissible in the model `labelled`, i.e. satisfies `arbitraryInstanceOk`. It is used to show that a solving algorithm must handle exactly two agents. -/
theorem pairPath_ok_labelled (m k : ℕ) (hk : 1 ≤ k) :
    (partsOf Models.axes_labelled Models.familyGoal).arbitraryInstanceOk
      Models.axes_labelled (pairPath m k hk) := by
  have htree := pathGraph_isTree (m + 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · intro a b hab
    have : a.val + 1 = b.val + 1 := hab
    exact Fin.ext (by omega)
  · intro i; exact Nat.succ_pos _
  · exact ⟨hk, le_rfl, fun _ => rfl⟩
  · trivial
  · exact htree.1
  · intro _; exact htree.1
  · intro _ u v huv; exact huv.symm
  · exact hk

/-- Lower bound in the synchronous model `syncLab`: every solving algorithm needs time `Ω(log λ)`, where `λ` is the smaller label (measured as `Nat.log2 (minLabel w) + 1`). Algorithms for other team sizes are refuted via `pairPath`; for two agents, two labels sharing the first `K` move parities stay apart on `k2Inst` for `K` rounds. -/
theorem lb_labelled_label :
    NeedsOmegaTimeT syncLab (fun w => Nat.log2 (syncLab.minLabel w) + 1) := by
  intro A hsol
  refine ⟨1, by norm_num, fun K => ?_⟩
  by_cases hA : A.1.program.agents = 2
  · obtain ⟨a, b, ha1, ha2, hb1, hb2, hab, hc⟩ := exists_same_code A.1.program K
    have hp : 0 < 2 ^ (K + 1) := by positivity
    have hadm : syncLab.admits A (k2Inst a b) :=
      ⟨hA.symm, k2Inst_ok_labelled a b (by omega) (by omega) hab⟩
    have hml : syncLab.minLabel (k2Inst a b) = min a b := k2Inst_minLabel a b
    have hmin1 : 2 ^ (K + 1) ≤ min a b := le_min ha1 hb1
    have hmin2 : min a b < 2 ^ (K + 2) := lt_of_le_of_lt (min_le_left a b) ha2
    have hlog1 : K + 1 ≤ Nat.log2 (min a b) := (Nat.le_log2 (by omega)).2 hmin1
    have hlog2 : Nat.log2 (min a b) < K + 2 := (Nat.log2_lt (by omega)).2 hmin2
    refine ⟨k2Inst a b, hadm, trivial, ?_, ?_⟩
    · show K ≤ Nat.log2 (syncLab.minLabel (k2Inst a b)) + 1
      rw [hml]; omega
    · by_cases hb : syncLab.timeBounded A (k2Inst a b)
      · right
        obtain ⟨h, t, ht⟩ : ∃ h : A.1.program.agents = (k2Inst a b).team,
            ∃ t, (partsOf Models.axes_labelled Models.familyGoal).TimeBound Models.axes_labelled A.1 (k2Inst a b) h t := hb
        have hex : ∃ t, (partsOf Models.axes_labelled Models.familyGoal).TimeBound Models.axes_labelled A.1 (k2Inst a b) h t :=
          ⟨t, ht⟩
        have hkey : K + 1 ≤ leastTime ((partsOf Models.axes_labelled Models.familyGoal).TimeBound
            Models.axes_labelled A.1 (k2Inst a b)) := by
          let e : Common.RelaxedExecution (graphAgentSystem (k2Inst a b) A.1.program)
              (A.1.program.toAlgorithm (k2Inst a b)) :=
            { conf := syncConf a b A.1.program h
              sched := fun _ => Set.univ
              adv := fun _ => env0 a b A.1.program }
          have hfs : IsFSync e.sched := fun _ => rfl
          obtain ⟨r, hr, hmeet⟩ := leastTime_spec h hex e hfs rfl
            ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun hs => absurd hs (by decide),
              fun hf => absurd hf (by decide)⟩
          rw [execDelay_of_FSync e hfs, zero_add] at hr
          obtain ⟨i, j, -, -, hij, hpos⟩ := hmeet
          by_contra hlt
          exact apart K a b A.1.program h hc r (by omega) i j hij hpos
        have htime : syncLab.time A (k2Inst a b) =
            leastTime ((partsOf Models.axes_labelled Models.familyGoal).TimeBound Models.axes_labelled A.1 (k2Inst a b)) := rfl
        show Nat.log2 (syncLab.minLabel (k2Inst a b)) + 1 ≤
          1 * syncLab.time A (k2Inst a b) + 1
        rw [hml, htime]
        omega
      · left; exact hb
  · exfalso
    have hk : 1 ≤ A.1.program.agents := A.1.program.hagents
    set w := pairPath 0 A.1.program.agents hk with hw
    have hS := hsol w ⟨rfl, pairPath_ok_labelled 0 _ hk⟩ trivial
    have h2 : w.team = 2 := hS.2.2.2.1 rfl
    exact hA h2

/-- **[Dessmark2006Deterministic] Theorem 2.3, the `Ω(log λ)` term, at the variant's model.** -/
theorem obligation_lb_Dessmark2006Deterministic_labelled_3 :
    Claims.rendezvous.obligation_lb_Dessmark2006Deterministic_labelled_3_at_model :=
  needsOmegaTimeT_D_parts _ rfl _ _ lb_labelled_label

end MobilityMatters.Survey.Rendezvous.Rows.LabelledRemaining
