module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.TreeEmbed
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.RunTransport
public import MobilityMatters.Assemble.CollaborativeExplorationTree
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PhaseSched
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PhaseWalk
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PhaseEnd
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PhaseIndep

@[expose] public section

/-!
# The phase adversary of Cos25 Lemma 5.2 in the model `tree_async_global` (hub task #1180, P4d)

Contract #1180, rulings (a)-(c), approved 7 Dec 2026 (Cos25 v2 Lemma 5.2 p.10, App. B.2 p.18). On
the tree instance `(E I hI).inst k hk` (`TreeEmbed`) the **phase adversary** runs phase `t`
(`t < len`): sequential, it activates one robot not on `L(t+1)` per round until every robot stands
on `L(t+1)` (phases with nothing to do take no round); after the last phase, round robin. A run
whose phases have not ended after `b + 1` rounds is extended round robin from there (fair,
sequential, `execOk`, `initialConf` of `partsOf axes_tree_async_global`); no robot is ever strictly
below `L(t+1)` or on the sentinel during phase `t` (the sentinel hangs under `u* ∈ L len`), so the
sentinel is unoccupied through the phases and a valid bound `b` of `meas.movesAtMost` bounds all
phase activations (`moves`, `TeamExploresBy`): every phase ends and `Σ_t A t ≤ b`.
`b ≤ c (n + k depth) ≤ c (L + 1 + k (D + 1))` by `TreeEmb.Good`.

`pos h`: for the history `h = I.hist t` of some width-`w` instance, the robots' nodes at the start
of phase `t` (mapped back by `TreeEmb.node`); this does not depend on the choice of `I`:
`RunTransport.prefix_transport` (with `graphAgentSystemG_eq_coCount`) and `AgreeFamily` at the
nodes of the activated robots, which are settled at time `t` (ruling (c)). Each activation is one
`OneStep` (a valid port leads to a tree neighbour, an invalid one back to the node).

| Lean | content | status |
|---|---|---|
| `meas` | the row's measures (`measuresAt … true`, task #364) | definition |
| `simulation_of_emb` | the phase trace of the program, within `c (L + 1 + k (D + 1))` activations | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.PhaseRun

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.LayeredTree
open MobilityMatters.Survey.CollaborativeExploration.TraversalTrace
open MobilityMatters.Survey.CollaborativeExploration.TreeEmbed

/-! Pieces (hub split of #3024, 7 Dec 2026): `PhaseSched` (the phase adversary's run: definitions,
`execOk`, fair, sequential, phase start rounds; #3024), `PhaseInv.phase_inv` (#3056),
`PhaseWalk.phaseStart_mem`, `PhaseWalk.phase_walk` (#3057), `PhaseEnd.phases_end` (#3058),
`PhaseIndep.phaseStart_indep` (#3059). `pos h` is the start of phase `t` on a chosen instance with
history `h`; the sum of the phase lengths telescopes to the start of phase `len`, at most `b`. -/

/-- The measures of the row `obligation_lb_Cosson2025Asynchronous_tree_async_global_0` (task #364). -/
noncomputable abbrev meas : Measures model_tree_async_global :=
  measuresAt axes_tree_async_global (by decide) true

/-- **The phase trace of the program** (Cos25 Lemma 5.2, rulings (a)-(c)): if the program explores
every admitted team-`k` instance within `c (n + k D)` moves, the phase adversary on the tree
instances `E` gives a phase trace within `c (L + 1 + k (D + 1))` activations. -/
theorem simulation_of_emb (a : model_tree_async_global.Algo) (w k : ℕ) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ x : model_tree_async_global.World, model_tree_async_global.admits a x →
      model_tree_async_global.teamAt a x = k →
      ∃ b : ℕ, meas.movesAtMost a x b ∧
        (b : ℝ) ≤ c * ((model_tree_async_global.size x : ℝ) + (k : ℝ) * (meas.depth x : ℝ)))
    (E : ∀ I : Instance, I.WidthLe w → TreeEmb w I)
    (hgood : ∀ I hI, (E I hI).Good k hk) (hagree : AgreeFamily w E) :
    ∃ pos : List (Finset Node) → Fin k → Node,
      IsTrace w k pos fun I => c * ((I.length : ℝ) + 1 + (k : ℝ) * ((I.depth : ℝ) + 1)) := by
  classical
  have h : (a.1.runAlgorithm k).program.agents = k := Nat.max_eq_right hk
  have hb : ∀ (I : Instance) (hI : I.WidthLe w), ∃ b : ℕ,
      moveBound axes_tree_async_global (a.1.runAlgorithm k) ((E I hI).inst k hk)
        (Nat.max_eq_right hk) b ∧
      (b : ℝ) ≤ c * ((I.length : ℝ) + 1 + (k : ℝ) * ((I.depth : ℝ) + 1)) := by
    intro I hI
    obtain ⟨hadm, hn, hdep, -⟩ := hgood I hI
    obtain ⟨b, hb1, hb2⟩ := hbound _ (hadm a) rfl
    refine ⟨b, hb1, hb2.trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
    have e1 : ((E I hI).n : ℝ) ≤ I.length + 1 := by exact_mod_cast hn
    have e2 : (depth ((E I hI).inst k hk) : ℝ) ≤ I.depth + 1 := by exact_mod_cast hdep
    have e3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    show ((E I hI).n : ℝ) + (k : ℝ) * (depth ((E I hI).inst k hk) : ℝ) ≤ _
    nlinarith
  choose bI hbI hbc using hb
  let st : ∀ I : Instance, I.WidthLe w → ℕ → Fin k → Node := fun I hI =>
    PhaseSched.phaseStart (E I hI) k hk (a.1.runAlgorithm k) (bI I hI + 1) h
  have hend := fun I hI => PhaseEnd.phases_end a w k hk I (E I hI) (hgood I hI) (bI I hI) (hbI I hI)
  have hreach : ∀ I hI t, t ≤ I.len →
      PhaseSched.Reached (E I hI) k hk (a.1.runAlgorithm k) (bI I hI + 1) h t :=
    fun I hI t ht => PhaseSched.reached_mono _ _ _ _ _ _ ht (hend I hI).1
  let pos : List (Finset Node) → Fin k → Node := fun l =>
    if hx : ∃ J : Instance, ∃ hJ : J.WidthLe w, ∃ t, t ≤ J.len ∧ J.hist t = l then
      st hx.choose hx.choose_spec.choose hx.choose_spec.choose_spec.choose
    else fun _ => []
  have hpos : ∀ I hI t, t ≤ I.len → pos (I.hist t) = st I hI t := by
    intro I hI t ht
    have hx : ∃ J : Instance, ∃ hJ : J.WidthLe w, ∃ t', t' ≤ J.len ∧ J.hist t' = I.hist t :=
      ⟨I, hI, t, ht, rfl⟩
    simp only [pos, dite_cond_eq_true (eq_true hx)]
    obtain ⟨ht', hh⟩ := hx.choose_spec.choose_spec.choose_spec
    have htt : hx.choose_spec.choose_spec.choose = t := by
      have := congrArg List.length hh
      simpa [Instance.hist] using this
    revert ht' hh
    rw [htt]
    intro ht' hh
    exact PhaseIndep.phaseStart_indep _ w k hk h E hgood hagree _ I _ hI t ht' ht hh _ _
      (hreach _ _ t ht') (hreach I hI t ht)
  refine ⟨pos, fun I hI => ⟨fun t ht i => ?_, ?_⟩⟩
  · rw [hpos I hI t ht]
    exact PhaseWalk.phaseStart_mem _ w k hk I (E I hI) (hgood I hI) _ h t ht (hreach I hI t ht) i
  set s := PhaseSched.startRound (E I hI) k hk (a.1.runAlgorithm k) (bI I hI + 1) h with hs
  refine ⟨fun t => s (t + 1) - s t, fun t ht => ?_, ?_⟩
  · rw [hpos I hI t ht.le, hpos I hI (t + 1) ht]
    exact PhaseWalk.phase_walk _ w k hk I (E I hI) (hgood I hI) _ h t ht (hreach I hI (t + 1) ht)
  have htel : ∀ n ≤ I.len, ∑ t ∈ Finset.range n, (s (t + 1) - s t) = s n := by
    intro n
    induction n with
    | zero => intro _; simp [hs, PhaseSched.startRound_zero]
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega)]
      have hm : s n ≤ s (n + 1) := PhaseSched.startRound_mono (E I hI) k hk (a.1.runAlgorithm k)
        (bI I hI + 1) h (Nat.le_succ n) (hreach I hI (n + 1) hn)
      omega
  rw [htel I.len le_rfl]
  have h1 : (s I.len : ℝ) ≤ bI I hI := by exact_mod_cast (hend I hI).2
  exact h1.trans (hbc I hI)


end MobilityMatters.Survey.CollaborativeExploration.PhaseRun
