module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoView

@[expose] public section

/-!
# Shared canonical-shape moves of the 5-ring five-four `esmo ... IsoMoveToward` proofs

Navarra2025Oblivious, Corollary III.1 (pp. 5–6).  Cleanup task #6748: the theorems
`canon` and `move` were copied (with prefixes `ebto_`/`efto_`) in
`FiveFourEsmoBwdTIsoMoveToward` and `FiveFourEsmoFwdTIsoMoveToward`.

| source | Lean | status |
|---|---|---|
| Navarra2025Oblivious Cor. III.1 (helper) | `S0`, `CL`, `legal`, `canon`, `move` | PROVED (helper, no survey claim) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCanonCommon

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- The two canonical shapes: four occupied nodes with the hole at `0`, and the split configuration `{0, 1, 3}`. -/
def S0 : Bool → ZMod 5 → Bool
  | true, u => u != 0
  | false, u => u == 0 || u == 1 || u == 3

/-- The moves the adversary can force in the canonical shapes. -/
def CL : Bool → ZMod 5 → ZMod 5 → Bool
  | true, x, d => ((x == 1 || x == 4) && d == 0) || (x == 2 && d == -1) || (x == 3 && d == 1)
  | false, x, d => (x == 0 && d == 1) || (x == 1 && d == -1) || (x == 3 && (d == 1 || d == -1))

/-- The displacement `δ` is legal at `x` for `occ`: `occ` is a canonical shape shifted by `h` and `CL kind (x - h) δ`. -/
abbrev legal (occ : ZMod 5 → Bool) (x δ : ZMod 5) : Prop :=
  ∃ kind : Bool, ∃ h : ZMod 5, (∀ u : ZMod 5, occ u = S0 kind (u - h)) ∧
    CL kind (x - h) δ = true

/-- Given the program's responses on the five canonical views and a canonical move `CL kind x δ`, some orientation makes the program take `x` to `x + δ`. -/
theorem canon (alg : RingProgram)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hP1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hP2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (kind : Bool) (x δ : ZMod 5) (hL : CL kind x δ = true) :
    ∃ o : Bool, x + sign o * (alg.move 5
      (fun z => if S0 kind (x + sign o * z) = true then 1 else 0)).delta = x + δ := by
  cases kind
  · have hc : ∀ x δ : ZMod 5, CL false x δ = true →
        (x = 0 ∧ δ = 1) ∨ (x = 1 ∧ δ = -1) ∨ (x = 3 ∧ δ = 1) ∨ (x = 3 ∧ δ = -1) := by
      decide
    have hv : ∀ o : Bool,
        (fun z : ZMod 5 => if S0 false (3 + sign o * z) = true then 1 else 0) =
          (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) := by
      intro o; funext z; revert o z; decide
    rcases hc x δ hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- the pair robot on `0` steps onto its partner `1`
      refine ⟨true, ?_⟩
      have hw : (fun z : ZMod 5 => if S0 false (0 + sign true * z) = true then 1 else 0) =
          (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) := by
        funext z; revert z; decide
      rw [hw, hP1]; decide
    · -- the pair robot on `1` steps onto its partner `0`
      refine ⟨true, ?_⟩
      have hw : (fun z : ZMod 5 => if S0 false (1 + sign true * z) = true then 1 else 0) =
          (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
        funext z; revert z; decide
      rw [hw, hP2]; decide
    · cases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
      | stay => exact absurd hmv hV
      | fwd => exact ⟨true, by rw [hv, hmv]; decide⟩
      | bwd => exact ⟨false, by rw [hv, hmv]; decide⟩
    · cases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
      | stay => exact absurd hmv hV
      | fwd => exact ⟨false, by rw [hv, hmv]; decide⟩
      | bwd => exact ⟨true, by rw [hv, hmv]; decide⟩
  · have hc : ∀ x δ : ZMod 5, CL true x δ = true →
        (x = 1 ∧ δ = 0) ∨ (x = 4 ∧ δ = 0) ∨ (x = 2 ∧ δ = -1) ∨ (x = 3 ∧ δ = 1) := by
      decide
    rcases hc x δ hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨true, ?_⟩
      have hw : (fun z : ZMod 5 => if S0 true (1 + sign true * z) = true then 1 else 0) =
          (fun z => if z = -1 then 0 else 1) := by
        funext z; revert z; decide
      rw [hw, h0]; decide
    · refine ⟨false, ?_⟩
      have hw : (fun z : ZMod 5 => if S0 true (4 + sign false * z) = true then 1 else 0) =
          (fun z => if z = -1 then 0 else 1) := by
        funext z; revert z; decide
      rw [hw, h0]; decide
    · refine ⟨true, ?_⟩
      have hw : (fun z : ZMod 5 => if S0 true (2 + sign true * z) = true then 1 else 0) =
          (fun z => if z = -2 then 0 else 1) := by
        funext z; revert z; decide
      rw [hw, h1]; decide
    · refine ⟨false, ?_⟩
      have hw : (fun z : ZMod 5 => if S0 true (3 + sign false * z) = true then 1 else 0) =
          (fun z => if z = -2 then 0 else 1) := by
        funext z; revert z; decide
      rw [hw, h1]; decide

/-- A legal displacement of the robot `jr` is realised by some orientation: `dest .none alg c o jr = y + sign e * (x + δ)`. -/
theorem move (alg : RingProgram)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hP1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hP2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (c : Fin alg.robots → ZMod 5) (y : ZMod 5) (e : Bool) (occ : ZMod 5 → Bool)
    (hocc : ∀ u, (∃ j, c j = y + sign e * u) ↔ occ u = true) (jr : Fin alg.robots)
    (x δ : ZMod 5) (hx : c jr = y + sign e * x) (hL : legal occ x δ) :
    ∃ o, dest .none alg c o jr = y + sign e * (x + δ) := by
  obtain ⟨kind, h, hS, hC⟩ := hL
  obtain ⟨o', ho'⟩ := canon alg h0 h1 hP1 hP2 hV kind (x - h) δ hC
  have hsg : (sign (if e then o' else !o') : ZMod 5) = sign e * sign o' := by
    cases e <;> cases o' <;> decide
  refine ⟨if e then o' else !o', ?_⟩
  have hview : view .none c (c jr) (if e then o' else !o') =
      fun z => if S0 kind (x - h + sign o' * z) = true then 1 else 0 := by
    rw [EbtoView.view_none_eq_ite]
    funext z
    refine if_congr ?_ rfl rfl
    rw [hx, hsg, show y + sign e * x + sign e * sign o' * z = y + sign e * (x + sign o' * z) by
      ring, hocc, hS, show x + sign o' * z - h = x - h + sign o' * z by ring]
  have hd : sign o' * (alg.move 5
      (fun z => if S0 kind (x - h + sign o' * z) = true then 1 else 0)).delta = δ :=
    add_left_cancel ho'
  unfold dest
  rw [hview, hx, hsg, mul_assoc, hd]
  ring


end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EbtoCanonCommon
