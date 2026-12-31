module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases

@[expose] public section

/-! Shared trajectory laws and entry conditions for the ASYNC phase proofs
(moved word for word from `AsyncCircleLookEarly`, #977 ruling of 23 Nov 2026). -/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Event facts about the pending paths. The concrete paths come from the event engine. -/
structure LookPathLaws {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (W : WalkerRule) (Fs : FinishRule)
    (Cr : CritRule) (path : ℕ → Fin n → Set P) : Prop where
  pos_mem : ∀ u i, r.posAt u i ∈ path u i
  idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i}
  frozen : ∀ u, FrozenAt r u ↔ ∀ i, path u i = {r.posAt u i}
  shrink : ∀ u i, ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle) →
    path (u + 1) i ⊆ path u i
  fresh : ∀ u i, (r.state u).phase i = .idle → r.ev u = .look i →
    r.posAt (u + 1) i = r.posAt u i ∧
      ∃ d ∈ genDest W Fs Cr (cfgAt r u) (r.posAt u i),
        path (u + 1) i ⊆ segment ℝ (r.posAt u i) d
  /-- a moving robot's path is the rest of its segment to its target (restub of #968: without
  it, a robot whose progress reached its target could keep the old chord) -/
  moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d
  /-- a robot that has looked but not computed has the path to the end of the Move its snapshot
  determines (restub of #968: without it, a pending Look could be hidden at an entry time) -/
  looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
    path u i = segment ℝ (r.posAt u i)
      ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
        ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
          ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2)

/-- The next successful Look has a pending path disjoint from the other current paths. -/
def LookPathsSafe {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (t : ℕ) : Prop :=
  ∀ i, (r.state t).phase i = .idle → r.ev t = .look i →
    ∀ j, j ≠ i → Disjoint (path (t + 1) i) (path t j)

/-- Entry to Lemma 5.3.4. Each nontrivial path is inside SED/3 and the paths have
disjoint radial directions, so a robot that stops early may extend its own ray. -/
def InnerDiskEntry {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (u : ℕ) : Prop :=
  let S := cfgAt r u
  ¬ IsRegular S ∧ ¬ IsPreRegular S ∧ ¬ IsCentral S ∧ ¬ IsHalfDisk S ∧ ¬ IsCoRadial S ∧
    (∀ i, path u i = {r.posAt u i} ∨
      InInt3 S (r.posAt u i) ∧ path u i ⊆ {x | InSED3 S x}) ∧
    ∀ i j, i ≠ j → ∀ x ∈ path u i, ∀ y ∈ path u j,
      ¬ SameRay ℝ (x - center S) (y - center S)

/-- Entry to the stationary Regular phase or the matching-vertex phase. -/
def MatchingEntry {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (u : ℕ) : Prop :=
  FrozenAt r u ∧ (IsRegular (cfgAt r u) ∨ IsPreRegular (cfgAt r u))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
