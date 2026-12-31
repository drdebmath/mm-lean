module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import MobilityMatters.Survey.Gathering.TwoColourAwareNative

@[expose] public section

/-!
# gathering/lights-ssync: the hybrid two-colour program (definitions; hub task 915)

[Terai2023Gathering] Theorem 5 (p.20): two full lights suffice for Gathering in SSYNC with
non-rigid moves and common chirality, from every start (team at least 3). The source proves it by
Lemma 8 (p.14, ElectOneLDS: reduce to an onLDS configuration) followed by Algorithm 1 (p.15).
Algorithm 1 read local-aware is proved on onLDS starts (`TwoColourAwareSolves.algorithm_solves`).

The program here runs Algorithm 1 (local-aware, `awareLightRule`) whenever the colour supports
`a` (A) and `b` (B) are collinear or there is exactly one A point and some B robot
(`InAlg1`), and otherwise a *pre-rule* `e` (own local position, own colour, local A and B
supports) whose global reading `D` is fixed by chirality frames (`Equivariant`). `IsHybridStep`
is one SSYNC round in global coordinates, with non-rigid stops (`stopPoint`).

| item | Lean | status |
|---|---|---|
| pre-rule interface | `LocalRule`, `GlobalRule`, `Equivariant` | DEFINED |
| Algorithm 1 domain | `InAlg1` | DEFINED |
| native program (2 colours, all start A) | `hybridPlaneAlgorithm`, `hybridPlaneAlgorithm_admissible` | DEFINED, PROVED |
| singleton-A phase predicate | `SingletonA` | DEFINED |
| one global SSYNC round | `IsHybridStep` | DEFINED |
-/

namespace MobilityMatters.Survey.Gathering.LightsSsyncHybrid

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Problems MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.TwoColourAwareNative
open MobilityMatters.Variants.Gathering.TwoColourProgram

/-- A pre-rule on local data: own position, own colour, A support, B support (local
coordinates) to (new colour, local destination). -/
abbrev LocalRule := P → Fin 2 → Finset P → Finset P → Fin 2 × P

/-- The global reading of a pre-rule: A support, B support, own position, own colour to
(new colour, global destination). -/
abbrev GlobalRule := Finset P → Finset P → P → Fin 2 → Fin 2 × P

/-- `e` read in any orientation-preserving frame (the model's chirality frames) is `D`. -/
def Equivariant (e : LocalRule) (D : GlobalRule) : Prop :=
  ∀ F : Frame, F.R.det = 1 → ∀ (a b : Finset P) (x : P) (c : Fin 2), x ∈ a ∪ b →
    ((e (F.toLocal x) c (a.image F.toLocal) (b.image F.toLocal)).1,
      F.toGlobal (e (F.toLocal x) c (a.image F.toLocal) (b.image F.toLocal)).2) = D a b x c

/-- The configurations handled by Algorithm 1: collinear occupied points, or one A point
and some B robot. -/
def InAlg1 (a b : Finset P) : Prop :=
  Collinear ℝ ((a ∪ b : Finset P) : Set P) ∨ (a.card = 1 ∧ b.Nonempty)

/-- The hybrid rule on the native (local-aware) view. -/
noncomputable def hybridLightRule {n : ℕ} (e : LocalRule) (v : LightView2 n) : Fin 2 × P :=
  if InAlg1 (awarePointsOf v A) (awarePointsOf v B) then awareLightRule v
  else e v.own (v.ownLight.getD A) (awarePointsOf v A) (awarePointsOf v B)

/-- The native hybrid program: two colours, every robot initialised A. -/
noncomputable def hybridPlaneAlgorithm (e : LocalRule) (n : ℕ) :
    PlaneAlgo axes_lights_ssync n where
  c := 2
  init := fun _ => false
  initLight := A
  compute := fun v => let r := hybridLightRule e v; (fun _ => false, r.1, r.2)

/-- Membership in the survey's model (full lights, deterministic, team three-plus). -/
theorem hybridPlaneAlgorithm_admissible (e : LocalRule) (n : ℕ) (hn : 3 ≤ n) :
    parts_lights_ssync.AlgoAdmissible axes_lights_ssync goal_lights_ssync
      (hybridPlaneAlgorithm e n) := by
  refine ⟨lightConstraint_both _, ?_, ?_⟩
  · intro s s' v
    rfl
  · simpa [TeamOk, goal_lights_ssync, GatherThreePlus] using hn

/-- Exactly one A point and some B robot. -/
def SingletonA {n : ℕ} (cfg : Variants.Gathering.TwoColourProgram.Config n) : Prop :=
  (support cfg A).card = 1 ∧ (support cfg B).Nonempty

/-- One SSYNC round of the hybrid program in global coordinates: Algorithm 1 (local-aware,
ordered LDS endpoints chosen among the longest pairs) on `InAlg1` configurations, the global
pre-rule `D` otherwise; non-rigid stops with minimum move `δ` and travel `τ`. -/
structure IsHybridStep {n : ℕ} (D : GlobalRule) (δ : ℝ) (active : Set (Fin n))
    (τ : Fin n → ℝ) (cfg cfg' : Variants.Gathering.TwoColourProgram.Config n) : Prop where
  alg1 : InAlg1 (support cfg A) (support cfg B) → ∀ i ∈ active, ∃ lp : P × P,
    IsLongestPair (seenSet cfg) lp ∧
    cfg' i = (stopPoint (cfg i).1 (awareRuleLP cfg i lp).2 (τ i) δ, (awareRuleLP cfg i lp).1)
  pre : ¬ InAlg1 (support cfg A) (support cfg B) → ∀ i ∈ active,
    cfg' i = (stopPoint (cfg i).1 (D (support cfg A) (support cfg B) (cfg i).1 (cfg i).2).2
      (τ i) δ, (D (support cfg A) (support cfg B) (cfg i).1 (cfg i).2).1)
  idle : ∀ i ∉ active, cfg' i = cfg i

end MobilityMatters.Survey.Gathering.LightsSsyncHybrid
