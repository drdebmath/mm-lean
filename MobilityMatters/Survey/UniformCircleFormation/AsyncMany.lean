module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameDest
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdEquivariant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdRulesOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCrit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRuns
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyProgress

@[expose] public section

/-!
# Uniform circle formation in ASYNC: more than five robots

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.3.14, p. 72.

**Proof.** Take the critical points of §5.2 (`exists_critOk_std`) and a local rule realizing
Algorithm UCF with the standard walkers and finish set in every frame (`genDest_frame`, with
`walkerEquivariant_stdWalker`, `finishEquivariant_stdFinish`). By the phase analysis (`phases`,
Lemmas 5.3.1-5.3.10, with the `RulesOk` fields of the standard rules) every event run from distinct
positions stays collision-free, and a fair run reaches the Goal or produces an infinite chain of
frozen Valid configurations, which `no_valid_chain` (Lemmas 5.3.11-5.3.13) excludes.

The program is Algorithm UCF with one deviation, recorded in `AsyncCircleAlgorithm`: the locked
override of the finish set carries the extra guard `FinishOverride`. The theorem states the existence
of one rule for all teams of more than five robots, as Theorem 5.3.14 does.

The modules `AsyncCircleSpec` and `AsyncCircleStdRules` assemble the same facts; this file imports
their sources directly (the local rule `manyTarget` repeats `genTarget`).

| Source | Lean statement | Status |
| --- | --- | --- |
| More than five robots, Flocchini2017Uniform Theorem 5.3.14 | `many_solver` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncMany

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle in
theorem genDest_ne (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) (S : Finset P)
    (x : P) : (genDest W Fs Cr S x).Nonempty := by
  unfold genDest orStay
  split_ifs with h
  · exact h
  · exact Set.singleton_nonempty x

open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle in
/-- The local rule: a chosen destination of `genDest`, read in the robot's own coordinates. -/
noncomputable def manyTarget (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule)
    (v : View .none) : P :=
  (genDest_ne W Fs Cr v.seen v.own).choose

open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle in
private theorem many_genSpec {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hW : WalkerEquivariant W) (hF : FinishEquivariant Fs) (hC : CritEquivariant Cr) :
    ∃ target : View .none → P, GenSpec target W Fs Cr := by
  refine ⟨manyTarget W Fs Cr, fun F S x hx => ?_⟩
  have h : manyTarget W Fs Cr ⟨F.toLocal x, S.image F.toLocal⟩ ∈
      genDest W Fs Cr (S.image F.toLocal) (F.toLocal x) :=
    (genDest_ne W Fs Cr (S.image F.toLocal) (F.toLocal x)).choose_spec
  have h' : manyTarget W Fs Cr ⟨F.toLocal x, S.image F.toLocal⟩ ∈
      F.toLocal '' genDest W Fs Cr S x := genDest_frame hW hF hC F hx ▸ h
  obtain ⟨y, hy, hxy⟩ := h'
  rw [← hxy, Frame.toGlobal_toLocal]
  exact hy

theorem many_solver : ∃ target : View .none → P, ∀ k, 5 < k → SolvesTeam k target := by
  obtain ⟨Cr, hCe, hCok⟩ := AsyncCircle.exists_critOk_std
  obtain ⟨target, hT⟩ := many_genSpec AsyncCircle.walkerEquivariant_stdWalker
    AsyncCircle.finishEquivariant_stdFinish hCe
  refine ⟨target, fun k hk r h0 => ?_⟩
  have hR : AsyncCircle.RulesOk AsyncCircle.stdWalker AsyncCircle.stdFinish k :=
    ⟨AsyncCircle.stdWalker_foot hk, AsyncCircle.stdWalker_none hk,
      AsyncCircle.stdWalker_movable hk, AsyncCircle.stdFinish_corr hk,
      AsyncCircle.stdFinish_analogous hk, AsyncCircle.stdFinish_reach hk,
      AsyncCircle.stdFinish_stable hk⟩
  obtain ⟨hsafe, hlive⟩ := AsyncCircle.phases (by omega) hR (hCok k hk) hT r h0
  refine ⟨hsafe, fun hf => ?_⟩
  rcases hlive hf with hg | ⟨ts, -, hts⟩
  · exact hg
  · exact (AsyncCircle.no_valid_chain hk
      (fun i => AsyncCircle.footSet (AsyncCircle.cfgAt r (ts i))) fun i => (hts i).2).elim

end MobilityMatters.Survey.UniformCircleFormation.AsyncMany
