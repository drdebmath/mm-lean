module

public import MobilityMatters.Survey.Gathering.Models.LightsSsync
public import MobilityMatters.Assemble.Plane.ComposeAdmissible

@[expose] public section

/-!
# Terai--Wada--Katayama's two-colour full-light subroutine

Source: Terai2023Gathering, Algorithm 1, PDF p. 15, and Lemmas 9--14,
PDF pp. 17--20. The program reads only the multiplicity-free set of occupied
positions and the set of colours at each position. It has colours A and B,
uniform A initialization, and no private-state dependence or knowledge of delta.

| Source item | Lean declaration | Status |
|---|---|---|
| PA, PB in a snapshot | `pointsOf`, `snapshotSupport` | DEFINED as sets, not robot counts |
| nearest/farthest LDS endpoints | `longestPair`, `nearestEndpoint` | DEFINED; longest-pair existence/maximality proved |
| Algorithm 1, lines 1--20 | `ruleCore`, `fullLightRule`, `globalRule` | DEFINED, including implicit stay in lines 12--16 |
| native two-colour program | `planeAlgorithm`, `planeAlgorithm_admissible` | DEFINED; syntactic admissibility proved |
| mixed singleton-A rule | `ruleCore_mixed_singleton` | PROVED directly from the rule table |
| Lemmas 9--14 convergence | `TwoColourAwareConvergence.lean` (local-aware reading); refuted for the local-unaware reading in `TwoColourCounterexample.lean` | PROVED under local awareness, NOT here |
| Lemma 8 reduction from arbitrary starts | none | NOT STATED: convex-hull election still required |
| Theorem 5, arbitrary-start two-colour solver | none | NOT PROVED |

Algorithm 1's input promise is onLDS with every robot initially A. This file's
total local program is not claimed to gather from arbitrary configurations;
the complete source theorem additionally requires the modified ElectOneLDS
reduction of Lemma 8. Native/global agreement also needs a bridge respecting
the choices of equally near endpoints. The source's local-unaware convention
(Section 2 and footnote 4, PDF pp. 7, 9) is implemented by discarding other lights
at the observer's position and retaining its own light. This discards information
present in the native stronger view; no source-awareness equivalence is presumed.
-/

namespace MobilityMatters.Variants.Gathering.TwoColourProgram

open Classical
open MobilityMatters
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Problems
open MobilityMatters.Survey.Gathering.Models

abbrev Config (n : ℕ) := Fin n → P × Fin 2
abbrev LightView2 (n : ℕ) := planeView .none .both 2 n

def A : Fin 2 := 0
def B : Fin 2 := 1

/-- The source's local-unaware snapshot retains the observer's own light but
does not report lights of other robots at its position. -/
noncomputable def observedPairs {n : ℕ} (v : LightView2 n) : Finset (P × Fin 2) :=
  insert (v.own, v.ownLight.getD A) (v.othersLights.filter fun q => q.1 ≠ v.own)

/-- Position support for one colour in the source snapshot, without counts. -/
noncomputable def pointsOf {n : ℕ} (v : LightView2 n) (c : Fin 2) : Finset P :=
  ((observedPairs v).filter fun q => q.2 = c).image Prod.fst

/-- The corresponding position support in an actual global configuration. -/
noncomputable def support {n : ℕ} (cfg : Config n) (c : Fin 2) : Finset P :=
  (Finset.univ.filter fun i : Fin n => (cfg i).2 = c).image fun i => (cfg i).1

/-- Source snapshot as a global analytical set; indices are erased before
the snapshot is passed to the rule table. -/
noncomputable def globalObservedPairs {n : ℕ} (cfg : Config n) (i : Fin n) :
    Finset (P × Fin 2) :=
  insert (cfg i) ((Finset.univ.image cfg).filter fun q => q.1 ≠ (cfg i).1)

/-- A colour support visible in the observer's source snapshot. It need not
equal the complete configuration support at a mixed-colour tower. -/
noncomputable def snapshotSupport {n : ℕ} (cfg : Config n) (i : Fin n) (c : Fin 2) :
    Finset P :=
  ((globalObservedPairs cfg i).filter fun q => q.2 = c).image Prod.fst

/-- A longest-distance pair of occupied nodes. The endpoints are unordered in
the source; an ordering is chosen only to resolve local ties. -/
def IsLongestPair (s : Finset P) (p : P × P) : Prop :=
  p.1 ∈ s ∧ p.2 ∈ s ∧ ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ dist p.1 p.2

/-- Every nonempty finite set `s` of points has a longest-distance pair: two points of `s`, possibly
equal, whose distance is at least that of any two points of `s`. Used to define `longestPair` and in
`longestPair_spec`. -/
theorem exists_longestPair (s : Finset P) (hs : s.Nonempty) :
    ∃ p : P × P, IsLongestPair s p := by
  obtain ⟨x, hx⟩ := hs
  have hp : (s ×ˢ s).Nonempty := ⟨(x, x), Finset.mem_product.mpr ⟨hx, hx⟩⟩
  obtain ⟨p, hmem, hmax⟩ := Finset.exists_max_image (s ×ˢ s)
    (fun q : P × P => dist q.1 q.2) hp
  have hm := Finset.mem_product.mp hmem
  exact ⟨p, hm.1, hm.2, fun x hx y hy => hmax (x, y)
    (Finset.mem_product.mpr ⟨hx, hy⟩)⟩

/-- A choice made from the local finite view only; no global frame is read. -/
noncomputable def longestPair (s : Finset P) : P × P :=
  if hs : s.Nonempty then Classical.choose (exists_longestPair s hs) else (0, 0)

/-- For a nonempty finite set `s`, the chosen pair `longestPair s` is a longest-distance pair of `s`.
For empty `s` the pair is `(0, 0)` and nothing is claimed. Used, for example, in `TwoColourSegment`
and `LightsSsyncHybridReduce`. -/
theorem longestPair_spec (s : Finset P) (hs : s.Nonempty) :
    IsLongestPair s (longestPair s) := by
  unfold longestPair
  rw [dite_eq_left hs]
  exact Classical.choose_spec (exists_longestPair s hs)

/-- The endpoint nearest the observing robot. Equal distances use the local
ordering choice; the source permits either equally near endpoint. -/
noncomputable def nearestEndpoint (s : Finset P) (own : P) : P :=
  let p := longestPair s
  if dist own p.1 ≤ dist own p.2 then p.1 else p.2

noncomputable def endpointSet (s : Finset P) : Finset P :=
  {(longestPair s).1, (longestPair s).2}

noncomputable def ldsMidpoint (s : Finset P) : P :=
  midpoint (longestPair s).1 (longestPair s).2

/-- A point chosen from a nonempty position set. Only the singleton branch
uses this operation in Algorithm 1. -/
noncomputable def onlyPoint (s : Finset P) : P :=
  if hs : s.Nonempty then Classical.choose hs else 0

@[simp] theorem onlyPoint_singleton (g : P) : onlyPoint {g} = g := by
  unfold onlyPoint
  rw [dite_eq_left (Finset.singleton_nonempty g)]
  exact Finset.mem_singleton.mp (Classical.choose_spec (Finset.singleton_nonempty g))

/-- Source input predicate: one nondegenerate longest-distance segment
contains every occupied position, and every longest pair has its endpoints. -/
def OnLDS (s : Finset P) : Prop :=
  ∃ p : P × P, IsLongestPair s p ∧ p.1 ≠ p.2 ∧
    (∀ x ∈ s, x ∈ segment ℝ p.1 p.2) ∧
    ∀ q : P × P, IsLongestPair s q → {q.1, q.2} = ({p.1, p.2} : Finset P)

/-- Algorithm 1's exact three-colour-set cases (the alphabet has two colours).
The mixed A branch has an implicit stay when neither of its tests succeeds.
Its cardinalities count positions, never robots. -/
noncomputable def ruleCore (own : P) (ownColour : Fin 2)
    (seen a b : Finset P) : Fin 2 × P :=
  if b = ∅ then
    if a.card = 1 then (ownColour, own)
    else if a.card = 2 then (B, ldsMidpoint seen)
    else if own = nearestEndpoint seen own then (ownColour, own)
    else (ownColour, nearestEndpoint seen own)
  else if a = ∅ then
    (if own = nearestEndpoint seen own then A else ownColour, own)
  else if ownColour = A then
    if a.card = 1 then (ownColour, own)
    else if a = endpointSet seen ∧ b = {ldsMidpoint seen} then
      (B, ldsMidpoint seen)
    else (ownColour, own)
  else if a.card = 1 then (ownColour, onlyPoint a)
  else (ownColour, ldsMidpoint seen)

/-- Anonymous full-light rule on the actual permitted set view. -/
noncomputable def fullLightRule {n : ℕ} (v : LightView2 n) : Fin 2 × P :=
  ruleCore v.own (v.ownLight.getD A) v.seen (pointsOf v A) (pointsOf v B)

/-- Same source table on local-unaware snapshots of global configurations.
Native/global equality is a separate required geometric bridge. -/
noncomputable def globalRule {n : ℕ} (cfg : Config n) (i : Fin n) : Fin 2 × P :=
  ruleCore (cfg i).1 (cfg i).2 (Finset.univ.image fun j => (cfg j).1)
    (snapshotSupport cfg i A) (snapshotSupport cfg i B)

/-- Actual non-rigid stopping rule, with arbitrary delta and travel choices. -/
noncomputable def globalStep {n : ℕ} (δ : ℝ) (active : Set (Fin n))
    (τ : Fin n → ℝ) (cfg : Config n) : Config n := fun i =>
  if i ∈ active then
    let r := globalRule cfg i
    (stopPoint (cfg i).1 r.2 (τ i) δ, r.1)
  else cfg i

/-- Direct table equation for Lemma 14's fixed-target phase. -/
theorem ruleCore_mixed_singleton (own : P) (ownColour : Fin 2)
    (seen b : Finset P) (g : P) (hb : b.Nonempty) :
    ruleCore own ownColour seen {g} b =
      (ownColour, if ownColour = A then own else g) := by
  have hbe : b ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hb
  by_cases hc : ownColour = A <;>
    simp [ruleCore, hbe, hc]

/-- The total native program uses two colours and initializes every robot A.
Theorem 5 is not claimed: the reduction and progress proofs remain separate. -/
noncomputable def planeAlgorithm (n : ℕ) : PlaneAlgo axes_lights_ssync n where
  c := 2
  init := fun _ => false
  initLight := A
  compute := fun v =>
    let r := fullLightRule v
    (fun _ => false, r.1, r.2)

/-- Membership only, not convergence or a uniform solver certificate. -/
theorem planeAlgorithm_admissible (n : ℕ) (hn : 3 ≤ n) :
    parts_lights_ssync.AlgoAdmissible axes_lights_ssync goal_lights_ssync (planeAlgorithm n) := by
  refine ⟨lightConstraint_both _, ?_, ?_⟩
  · intro s s' v
    rfl
  · simpa [TeamOk, goal_lights_ssync, GatherThreePlus] using hn

end MobilityMatters.Variants.Gathering.TwoColourProgram
