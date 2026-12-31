module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameDest
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRuns
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerEquivariant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishEquivariant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishCorr
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishReach
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveCrit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveProgressSym
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveProgressAsym

@[expose] public section

/-!
# Uniform circle formation in ASYNC: five robots

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.3, pp. 73-75.

**Proof.** The rule is Algorithm UCF (§4.2) with the walkers and the finish set of pp. 73-74
(`fiveWalker`, `fiveFinish`) and the critical points `crHalf`; `genDest_frame` realizes it in every
frame. By the phase analysis (`phases`, Lemmas 5.3.1-5.3.10) every event run from distinct positions
stays collision-free, and a fair run reaches the Goal or produces an infinite chain of frozen Valid
configurations. Such a chain contains a symmetric configuration (`five_chain_asym`), which is
impossible (`five_chain_sym`). Lemmas 5.3.11-5.3.13 are not used. The readings of the printed
algorithm are recorded in `AsyncCircleAlgorithm`.

| Source | Lean statement | Status |
| --- | --- | --- |
| Five robots, Flocchini2017Uniform Theorem 5.4.3 | `five_solver` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncFive

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle in
/-- The five-robot algorithm (§4.2 with the walkers and finish set of Thm 5.4.3, critical points
`crHalf`) always proposes a destination. -/
theorem five_genDest_ne (S : Finset P) (x : P) :
    (genDest fiveWalker fiveFinish crHalf S x).Nonempty := by
  unfold genDest orStay
  split_ifs with h
  · exact h
  · exact Set.singleton_nonempty x

open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle in
/-- The local rule: a chosen destination of the five-robot algorithm, in the robot's own
coordinates. It uses only the robot's view. -/
noncomputable def fiveTarget (v : View .none) : P :=
  (five_genDest_ne v.seen v.own).choose

open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle in
/-- The local rule realizes the five-robot algorithm in every similarity frame (`genDest_frame`
with the equivariance of `fiveWalker`, `fiveFinish` and `crHalf`). -/
theorem five_genSpec : GenSpec fiveTarget fiveWalker fiveFinish crHalf := by
  intro F S x hx
  have h : fiveTarget ⟨F.toLocal x, S.image F.toLocal⟩ ∈
      genDest fiveWalker fiveFinish crHalf (S.image F.toLocal) (F.toLocal x) :=
    (five_genDest_ne (S.image F.toLocal) (F.toLocal x)).choose_spec
  have h' : fiveTarget ⟨F.toLocal x, S.image F.toLocal⟩ ∈
      F.toLocal '' genDest fiveWalker fiveFinish crHalf S x :=
    genDest_frame walkerEquivariant_fiveWalker finishEquivariant_fiveFinish
      (fun F S => crHalf_frame F S) F hx ▸ h
  obtain ⟨y, hy, hxy⟩ := h'
  rw [← hxy, Frame.toGlobal_toLocal]
  exact hy

theorem five_solver : ∃ target : View .none → P, SolvesTeam 5 target := by
  refine ⟨fiveTarget, fun r h0 => ?_⟩
  have hR : AsyncCircle.RulesOk AsyncCircle.fiveWalker AsyncCircle.fiveFinish 5 :=
    ⟨AsyncCircle.fiveWalker_foot, AsyncCircle.fiveWalker_none, AsyncCircle.fiveWalker_movable,
      AsyncCircle.fiveFinish_corr, AsyncCircle.fiveFinish_analogous, AsyncCircle.fiveFinish_reach,
      AsyncCircle.fiveFinish_stable⟩
  obtain ⟨hsafe, hlive⟩ := AsyncCircle.phases le_rfl hR
    (AsyncCircle.critOk_crHalf_five _ _) five_genSpec r h0
  refine ⟨hsafe, fun hf => ?_⟩
  rcases hlive hf with hg | ⟨ts, -, hts⟩
  · exact hg
  · have hl : ∀ i, AsyncCircle.ValidChainLink AsyncCircle.fiveWalker AsyncCircle.fiveFinish 5
        ((fun i => AsyncCircle.footSet (AsyncCircle.cfgAt r (ts i))) i)
        ((fun i => AsyncCircle.footSet (AsyncCircle.cfgAt r (ts i))) (i + 1)) :=
      fun i => (hts i).2
    obtain ⟨s, hs⟩ := AsyncCircle.five_chain_asym _ hl
    exact (AsyncCircle.five_chain_sym _ hl s hs).elim

end MobilityMatters.Survey.UniformCircleFormation.AsyncFive
