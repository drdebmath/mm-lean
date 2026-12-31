module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SuccModEq
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay and inner nodes move inward

| Source | Lean | Status |
|---|---|---|
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6) | `fiveFour_esmiPairStayIsoMoves` | PROVED (CONDITIONAL: the move hypotheses of this case) |

Case where a pair robot can stay and the isolated robot moves (piece of hub task #1396), under
no multiplicity detection and round robin.

**The adversary.** One fixed cyclic order: the robot at the inner node next to an endpoint tower
first, then the others (`Equiv.swap 0 d` applied to the identity order).  The execution alternates
between two kinds of configurations, whatever the multiplicities:

* three occupied nodes `a, a + σ, a + 3σ` (`σ = ±1`; a pair and an isolated node) with two robots
  or more at `a` and at the isolated node `a + 3σ` (`Inv3`).  Pair robots take the stay frame
  (`P` or `Q`, `hstay`); the first isolated robot activated moves to `a + 2σ` (`hiso`, either
  orientation gives the symmetric view `V`), and the isolated node stays occupied;
* four occupied nodes, hole `h`, with two robots or more at the endpoint `h + σ`, and every robot at
  the inner node `D = h + 2σ` activated before every robot at the other inner node `F = h + 3σ`
  (`Inv4`, read with the waiting times of the fixed order).  Endpoint robots stay (`h0`), robots at
  `D` move to `F` (`h1`), and robots at `F` are not activated before `D` empties; when it empties,
  the configuration is again of the first kind with `a = F`.

The sizes follow the period-three cycle `(p₁, p₂, c) ↦ (p₂ + 1, c − 1, p₁)` of the pair and isolated
counts, so the isolated node always holds two robots when it is first activated.  Neither kind is
gathered.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The occupied nodes of a split configuration: the pair `a, a + σ` and the isolated `a + 3σ`. -/
def sup3 (a : ZMod 5) (s : Bool) (x : ZMod 5) : Bool :=
  decide (x = a) || decide (x = a + sign s) || decide (x = a + 3 * sign s)

/-- Two distinct robots stand at `x`. -/
def Two {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) : Prop :=
  ∃ i₁ i₂, i₁ ≠ i₂ ∧ c i₁ = x ∧ c i₂ = x

/-- The three-node invariant. -/
def Inv3 {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  ∃ a : ZMod 5, ∃ s : Bool, (∀ x, (∃ i, c i = x) ↔ sup3 a s x = true) ∧ Two c a ∧
    Two c (a + 3 * sign s)

/-- The four-node invariant, with the waiting times `W` of the robots. -/
def Inv4 {k : ℕ} (W : Fin k → ℕ) (c : Fin k → ZMod 5) : Prop :=
  ∃ h : ZMod 5, ∃ s : Bool, (∀ x, (∃ i, c i = x) ↔ x ≠ h) ∧ Two c (h + sign s) ∧
    ∀ i i', c i = h + 2 * sign s → c i' = h + 3 * sign s → W i < W i'

/-! ### Finite facts on the ring of five nodes -/

/-- Indicator at the endpoint `h + sign s`: the node `h + sign s + sign s * z` differs from `h` exactly when `z ≠ -1` in `ZMod 5`, so the indicator is `0` at `z = -1` and `1` otherwise. -/
private theorem fE1 : ∀ (h : ZMod 5) (s : Bool) (z : ZMod 5),
    (if decide (h + sign s + sign s * z ≠ h) = true then 1 else 0 : ℕ) =
      if z = -1 then 0 else 1 := by decide
/-- Indicator at the opposite endpoint `h + 4 * sign s`, viewed in the flipped orientation `sign (!s)`: the node `h + 4 * sign s + sign (!s) * z` differs from `h` exactly when `z ≠ -1` in `ZMod 5`, so the indicator is `0` at `z = -1` and `1` otherwise. -/
private theorem fE2 : ∀ (h : ZMod 5) (s : Bool) (z : ZMod 5),
    (if decide (h + 4 * sign s + sign (!s) * z ≠ h) = true then 1 else 0 : ℕ) =
      if z = -1 then 0 else 1 := by decide
/-- Indicator at the inner node `h + 2 * sign s`: the node `h + 2 * sign s + sign s * z` differs from `h` exactly when `z ≠ -2` in `ZMod 5`, so the indicator is `0` at `z = -2` and `1` otherwise. -/
private theorem fI : ∀ (h : ZMod 5) (s : Bool) (z : ZMod 5),
    (if decide (h + 2 * sign s + sign s * z ≠ h) = true then 1 else 0 : ℕ) =
      if z = -2 then 0 else 1 := by decide
/-- Occupancy indicator of the split set `sup3 a s` at the node `a + sign s * z`, seen from the pair node `a` in orientation `s`: the node lies in `sup3 a s` exactly when `z ∈ {0, 1, 3}`, i.e. the offset is `0`, `sign s` or `3 * sign s`. -/
private theorem fPa : ∀ (a : ZMod 5) (s : Bool) (z : ZMod 5),
    (if sup3 a s (a + sign s * z) = true then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := by decide
/-- Occupancy indicator of the split set `sup3 a s` at the node `a + sign (!s) * z`, seen from the pair node `a` in the flipped orientation `!s`: the node lies in `sup3 a s` exactly when `z ∈ {0, 2, 4}`, i.e. the offset is `0`, `sign s` or `3 * sign s`. -/
private theorem fQa : ∀ (a : ZMod 5) (s : Bool) (z : ZMod 5),
    (if sup3 a s (a + sign (!s) * z) = true then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 := by decide
/-- Occupancy indicator of the split set `sup3 a s` at the node `a + sign s + sign (!s) * z`, seen from the pair node `a + sign s` in the flipped orientation `!s`: the node lies in `sup3 a s` exactly when `z ∈ {0, 1, 3}`. -/
private theorem fPb : ∀ (a : ZMod 5) (s : Bool) (z : ZMod 5),
    (if sup3 a s (a + sign s + sign (!s) * z) = true then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := by decide
/-- Occupancy indicator of the split set `sup3 a s` at the node `a + sign s + sign s * z`, seen from the pair node `a + sign s` in orientation `s`: the node lies in `sup3 a s` exactly when `z ∈ {0, 2, 4}`. -/
private theorem fQb : ∀ (a : ZMod 5) (s : Bool) (z : ZMod 5),
    (if sup3 a s (a + sign s + sign s * z) = true then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 := by decide
/-- Occupancy indicator of the split set `sup3 a s` at the node `a + 3 * sign s + sign s * z`, seen from the isolated node `a + 3 * sign s` in orientation `s`: the node lies in `sup3 a s` exactly when `z ∈ {0, 2, 3}`. -/
private theorem fV1 : ∀ (a : ZMod 5) (s : Bool) (z : ZMod 5),
    (if sup3 a s (a + 3 * sign s + sign s * z) = true then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 := by decide
/-- Occupancy indicator of the split set `sup3 a s` at the node `a + 3 * sign s + sign (!s) * z`, seen from the isolated node `a + 3 * sign s` in the flipped orientation `!s`: the node lies in `sup3 a s` exactly when `z ∈ {0, 2, 3}`. -/
private theorem fV2 : ∀ (a : ZMod 5) (s : Bool) (z : ZMod 5),
    (if sup3 a s (a + 3 * sign s + sign (!s) * z) = true then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 := by decide
/-- A forward step of length `1` from the inner node `h + 2 * sign s` reaches the next node `h + 3 * sign s`. -/
private theorem gD : ∀ (h : ZMod 5) (s : Bool), h + 2 * sign s + sign s * 1 = h + 3 * sign s := by decide
/-- A backward step of length `1` from the isolated node `a + 3 * sign s` in orientation `s` reaches the inner node `a + 2 * sign s`. -/
private theorem gV1 : ∀ (a : ZMod 5) (s : Bool), a + 3 * sign s + sign s * (-1) = a + 2 * sign s := by
  decide
/-- A forward step of length `1` from the isolated node `a + 3 * sign s` in the flipped orientation `!s` reaches the inner node `a + 2 * sign s`. -/
private theorem gV2 : ∀ (a : ZMod 5) (s : Bool), a + 3 * sign s + sign (!s) * 1 = a + 2 * sign s := by
  decide
/-- For `a : ZMod 5`, `s : Bool` and `x : ZMod 5`, `x` is either the inner node `a + 2 * sign s` or lies in the split set `sup3 a s` exactly when `x` is not the remaining node `a + 4 * sign s`. -/
private theorem sIso : ∀ (a : ZMod 5) (s : Bool) (x : ZMod 5),
    (x = a + 2 * sign s ∨ sup3 a s x = true) ↔ x ≠ a + 4 * sign s := by decide
/-- For `h : ZMod 5`, `s : Bool` and `x : ZMod 5`, `x` is the node `h + 3 * sign s` or is neither the hole `h` nor the inner node `h + 2 * sign s` exactly when `x` lies in the split set `sup3 (h + 3 * sign s) s`, whose occupied nodes are `h + 3 * sign s`, `h + 4 * sign s` and `h + sign s`. -/
private theorem sD : ∀ (h : ZMod 5) (s : Bool) (x : ZMod 5),
    (x = h + 3 * sign s ∨ (x ≠ h ∧ x ≠ h + 2 * sign s)) ↔ sup3 (h + 3 * sign s) s x = true := by
  decide
/-- The isolated node `a + 3 * sign s` is distinct from the pair node `a`. -/
private theorem d1 : ∀ (a : ZMod 5) (s : Bool), a + 3 * sign s ≠ a := by decide
/-- One step of `sign s` from `a + 4 * sign s` returns to `a`, since five steps of `sign s` make a full cycle of the ring of five nodes. -/
private theorem d2 : ∀ (a : ZMod 5) (s : Bool), a + 4 * sign s + sign s = a := by decide
/-- Three steps of `sign s` from `h + 3 * sign s` reach `h + sign s`, since six steps of `sign s` are one step modulo `5`. -/
private theorem d3 : ∀ (h : ZMod 5) (s : Bool), h + 3 * sign s + 3 * sign s = h + sign s := by decide
/-- The inner node `a + 2 * sign s` is not in the split set `sup3 a s`, whose occupied nodes are `a`, `a + sign s` and `a + 3 * sign s`. -/
private theorem d4 : ∀ (a : ZMod 5) (s : Bool), sup3 a s (a + 2 * sign s) = false := by decide
/-- Under the hypothesis `x ≠ h`, the node `x` is one of the four nodes other than the hole `h`: `h + sign s`, `h + 2 * sign s`, `h + 3 * sign s` or `h + 4 * sign s`. -/
private theorem d5 : ∀ (h : ZMod 5) (s : Bool) (x : ZMod 5), x ≠ h →
    x = h + sign s ∨ x = h + 2 * sign s ∨ x = h + 3 * sign s ∨ x = h + 4 * sign s := by decide
/-- Under the hypothesis `sup3 a s x = true`, the node `x` is one of the three occupied nodes of the split set: `a`, `a + sign s` or `a + 3 * sign s`. -/
private theorem d7 : ∀ (a : ZMod 5) (s : Bool) (x : ZMod 5), sup3 a s x = true →
    x = a ∨ x = a + sign s ∨ x = a + 3 * sign s := by decide
/-- The endpoint `h + sign s` is distinct from the inner node `h + 2 * sign s`. -/
private theorem d6a : ∀ (h : ZMod 5) (s : Bool), h + sign s ≠ h + 2 * sign s := by decide
/-- The endpoint `h + sign s` is distinct from the other inner node `h + 3 * sign s`. -/
private theorem d6b : ∀ (h : ZMod 5) (s : Bool), h + sign s ≠ h + 3 * sign s := by decide
/-- The inner node `h + 2 * sign s` is distinct from the endpoint `h + sign s`. -/
private theorem d6a' : ∀ (h : ZMod 5) (s : Bool), h + 2 * sign s ≠ h + sign s := by decide
/-- The other inner node `h + 3 * sign s` is distinct from the hole `h`. -/
private theorem d6c : ∀ (h : ZMod 5) (s : Bool), h + 3 * sign s ≠ h := by decide
/-- The other inner node `h + 3 * sign s` is distinct from the inner node `h + 2 * sign s`. -/
private theorem d6e : ∀ (h : ZMod 5) (s : Bool), h + 3 * sign s ≠ h + 2 * sign s := by decide
/-- The inner node `h + 2 * sign s` is distinct from the hole `h`. -/
private theorem d6f : ∀ (h : ZMod 5) (s : Bool), h + 2 * sign s ≠ h := by decide
/-- The opposite endpoint `h + 4 * sign s` is distinct from the inner node `h + 2 * sign s`. -/
private theorem d6g : ∀ (h : ZMod 5) (s : Bool), h + 4 * sign s ≠ h + 2 * sign s := by decide
/-- The opposite endpoint `h + 4 * sign s` is distinct from the other inner node `h + 3 * sign s`. -/
private theorem d6h : ∀ (h : ZMod 5) (s : Bool), h + 4 * sign s ≠ h + 3 * sign s := by decide
/-- The endpoint `h + sign s` is distinct from the hole `h`. -/
private theorem d6s : ∀ (h : ZMod 5) (s : Bool), h + sign s ≠ h := by decide
/-- Two steps of `sign s` from `a + 4 * sign s` reach `a + sign s`, since six steps of `sign s` are one step modulo `5`. -/
private theorem e1 : ∀ (a : ZMod 5) (s : Bool), a + 4 * sign s + 2 * sign s = a + sign s := by decide
/-- Three steps of `sign s` from `a + 4 * sign s` reach `a + 2 * sign s`, since seven steps of `sign s` are two steps modulo `5`. -/
private theorem e2 : ∀ (a : ZMod 5) (s : Bool), a + 4 * sign s + 3 * sign s = a + 2 * sign s := by decide
/-- The inner node `a + 2 * sign s` is distinct from the pair neighbour `a + sign s`. -/
private theorem e3 : ∀ (a : ZMod 5) (s : Bool), a + 2 * sign s ≠ a + sign s := by decide
/-- The pair nodes `a` and `a + sign s` both lie in the split set `sup3 a s`, whose occupied nodes are `a`, `a + sign s` and `a + 3 * sign s`, and they are distinct. -/
private theorem e4 : ∀ (a : ZMod 5) (s : Bool), sup3 a s a = true ∧ sup3 a s (a + sign s) = true ∧
    a + sign s ≠ a := by decide
/-- Under the hypothesis `x ≠ y`, the node `x` is one of the four nodes other than `y`: `y + sign true` and `y + sign false` are the two neighbours of `y`, and `y + 2` and `y - 2` are the two nodes at distance two from `y`. -/
private theorem dstart : ∀ (y x : ZMod 5), x ≠ y →
    x = y + sign true ∨ x = y + sign false ∨ x = y + 2 ∨ x = y - 2 := by decide
/-- Two steps of `sign s` from `y` reach `y + 2` when `s` is `true` and `y - 2` when `s` is `false`, since `sign false = -1`. -/
private theorem dy : ∀ (y : ZMod 5) (s : Bool), (y + 2 * sign s = y + 2 ∨ y + 2 * sign s = y - 2) := by
  decide

/-! ### Configurations -/

/-- Occupancy after one move: in the configuration `Function.update c j d`, obtained from `c` by moving robot `j` to the destination `d`, some robot stands at `x` exactly when `x = d`, the destination of the moved robot, or some other robot `i ≠ j` already stood at `x` in `c`. -/
private theorem occ_update {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) (d x : ZMod 5) :
    (∃ i, Function.update c j d i = x) ↔ x = d ∨ ∃ i, i ≠ j ∧ c i = x := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self] at hi
      exact Or.inl hi.symm
    · rw [Function.update_of_ne hij] at hi
      exact Or.inr ⟨i, hij, hi⟩
  · rintro (h | ⟨i, hij, hi⟩)
    · exact ⟨j, by rw [Function.update_self, h]⟩
    · exact ⟨i, by rw [Function.update_of_ne hij, hi]⟩

private theorem occ_ne {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) (x : ZMod 5)
    (hx : x = c j → ∃ i, i ≠ j ∧ c i = c j) : (∃ i, i ≠ j ∧ c i = x) ↔ ∃ i, c i = x := by
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    by_cases hxj : x = c j
    · obtain ⟨i', hi', he⟩ := hx hxj
      exact ⟨i', hi', he.trans hxj.symm⟩
    · exact ⟨i, fun e => hxj (by rw [← hi, e]), hi⟩

private theorem two_other {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} (h : Two c x) (j : Fin k)
    (hj : c j = x) : ∃ i, i ≠ j ∧ c i = c j := by
  obtain ⟨i₁, i₂, hne, h₁, h₂⟩ := h
  by_cases e : i₁ = j
  · exact ⟨i₂, fun e2 => hne (e.trans e2.symm), h₂.trans hj.symm⟩
  · exact ⟨i₁, e, h₁.trans hj.symm⟩

private theorem two_update {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} (h : Two c x) {j : Fin k}
    (hj : c j ≠ x) (d : ZMod 5) : Two (Function.update c j d) x := by
  obtain ⟨i₁, i₂, hne, h₁, h₂⟩ := h
  refine ⟨i₁, i₂, hne, ?_, ?_⟩
  · rw [Function.update_of_ne (fun e => hj (by rw [← e]; exact h₁))]
    exact h₁
  · rw [Function.update_of_ne (fun e => hj (by rw [← e]; exact h₂))]
    exact h₂

private theorem dest_of {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {j : Fin alg.robots}
    {o : Bool} {f : ZMod 5 → ℕ} {mv : Move} (hv : view .none c (c j) o = f)
    (hm : alg.move 5 f = mv) : dest .none alg c o j = c j + sign o * mv.delta := by
  simp only [dest, hv, hm]

/-! ### One activation keeps the invariant -/

private theorem step_inv (alg : RingProgram)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .fwd)
    (hstay : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (hiso : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) (W W' : Fin alg.robots → ℕ)
    (hW0 : W j = 0) (hW1 : ∀ i, i ≠ j → W' i + 1 = W i) (hW2 : ∀ i, i ≠ j → W' i < W' j)
    (hc : Inv3 c ∨ Inv4 W c) :
    ∃ o, Inv3 (Function.update c j (dest .none alg c o j)) ∨
      Inv4 W' (Function.update c j (dest .none alg c o j)) := by
  rcases hc with ⟨a, s, hsup, htwoA, htwoC⟩ | ⟨h, s, hsup, htwoE, hord⟩
  · have hj : sup3 a s (c j) = true := (hsup _).1 ⟨j, rfl⟩
    have hkeep : ∀ o, dest .none alg c o j = c j →
        Inv3 (Function.update c j (dest .none alg c o j)) ∨
          Inv4 W' (Function.update c j (dest .none alg c o j)) := by
      intro o ho
      rw [ho, Function.update_eq_self]
      exact Or.inl ⟨a, s, hsup, htwoA, htwoC⟩
    rcases d7 a s (c j) hj with hcj | hcj | hcj
    · rcases hstay with hP | hQ
      · refine ⟨s, hkeep s ?_⟩
        have hv : view .none c (c j) s = fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := by
          rw [view_eq_ite_of_bool c _ hsup, hcj]
          funext z
          exact fPa a s z
        rw [dest_of hv hP]
        simp [Move.delta]
      · refine ⟨!s, hkeep _ ?_⟩
        have hv : view .none c (c j) (!s) = fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
          rw [view_eq_ite_of_bool c _ hsup, hcj]
          funext z
          exact fQa a s z
        rw [dest_of hv hQ]
        simp [Move.delta]
    · rcases hstay with hP | hQ
      · refine ⟨!s, hkeep _ ?_⟩
        have hv : view .none c (c j) (!s) = fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := by
          rw [view_eq_ite_of_bool c _ hsup, hcj]
          funext z
          exact fPb a s z
        rw [dest_of hv hP]
        simp [Move.delta]
      · refine ⟨s, hkeep _ ?_⟩
        have hv : view .none c (c j) s = fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
          rw [view_eq_ite_of_bool c _ hsup, hcj]
          funext z
          exact fQb a s z
        rw [dest_of hv hQ]
        simp [Move.delta]
    · have hmv : ∃ o, dest .none alg c o j = a + 2 * sign s := by
        rcases hm : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with _ | _ | _
        · exact absurd hm hiso
        · refine ⟨!s, ?_⟩
          have hv : view .none c (c j) (!s) =
              fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
            rw [view_eq_ite_of_bool c _ hsup, hcj]
            funext z
            exact fV2 a s z
          rw [dest_of hv hm, hcj]
          exact gV2 a s
        · refine ⟨s, ?_⟩
          have hv : view .none c (c j) s =
              fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
            rw [view_eq_ite_of_bool c _ hsup, hcj]
            funext z
            exact fV1 a s z
          rw [dest_of hv hm, hcj]
          exact gV1 a s
      obtain ⟨o, ho⟩ := hmv
      refine ⟨o, Or.inr ⟨a + 4 * sign s, s, ?_, ?_, ?_⟩⟩ <;> rw [ho]
      · intro x
        rw [occ_update, occ_ne c j x (fun _ => two_other htwoC j hcj), hsup]
        exact sIso a s x
      · rw [d2]
        exact two_update htwoA (by rw [hcj]; exact d1 a s) _
      · intro i i' hi hi'
        rw [e1] at hi
        rw [e2] at hi'
        have hi'j : i' = j := by
          by_contra hne
          rw [Function.update_of_ne hne] at hi'
          have := (hsup _).1 ⟨i', hi'⟩
          rw [d4] at this
          exact Bool.false_ne_true this
        subst hi'j
        have hij : i ≠ i' := by
          rintro rfl
          rw [Function.update_self] at hi
          exact e3 a s hi
        exact hW2 i hij
  · have hjh : c j ≠ h := (hsup _).1 ⟨j, rfl⟩
    have hR : ∀ x, (∃ i, c i = x) ↔ decide (x ≠ h) = true :=
      fun x => (hsup x).trans decide_eq_true_iff.symm
    have hkeep : ∀ o, dest .none alg c o j = c j → c j ≠ h + 2 * sign s →
        c j ≠ h + 3 * sign s →
        Inv3 (Function.update c j (dest .none alg c o j)) ∨
          Inv4 W' (Function.update c j (dest .none alg c o j)) := by
      intro o ho hD hF
      rw [ho, Function.update_eq_self]
      refine Or.inr ⟨h, s, hsup, htwoE, fun i i' hi hi' => ?_⟩
      have hi1 : i ≠ j := by
        rintro rfl
        exact hD hi
      have hi2 : i' ≠ j := by
        rintro rfl
        exact hF hi'
      have := hord i i' hi hi'
      have := hW1 i hi1
      have := hW1 i' hi2
      omega
    rcases d5 h s (c j) hjh with hcj | hcj | hcj | hcj
    · refine ⟨s, hkeep s ?_ (by rw [hcj]; exact d6a h s) (by rw [hcj]; exact d6b h s)⟩
      have hv : view .none c (c j) s = fun z => if z = -1 then 0 else 1 := by
        rw [view_eq_ite_of_bool c _ hR, hcj]
        funext z
        exact fE1 h s z
      rw [dest_of hv h0]
      simp [Move.delta]
    · refine ⟨s, ?_⟩
      have hv : view .none c (c j) s = fun z => if z = -2 then 0 else 1 := by
        rw [view_eq_ite_of_bool c _ hR, hcj]
        funext z
        exact fI h s z
      have ho : dest .none alg c s j = h + 3 * sign s := by
        rw [dest_of hv h1, hcj]
        exact gD h s
      rw [ho]
      by_cases hother : ∃ i, i ≠ j ∧ c i = c j
      · refine Or.inr ⟨h, s, fun x => ?_, ?_, ?_⟩
        · rw [occ_update, occ_ne c j x (fun _ => hother), hsup]
          constructor
          · rintro (e | e)
            · rw [e]
              exact d6c h s
            · exact e
          · exact Or.inr
        · exact two_update htwoE (by rw [hcj]; exact d6a' h s) _
        · intro i i' hi hi'
          have hij : i ≠ j := by
            rintro rfl
            rw [Function.update_self] at hi
            exact d6e h s hi
          rw [Function.update_of_ne hij] at hi
          by_cases hi'j : i' = j
          · subst hi'j
            exact hW2 i hij
          · rw [Function.update_of_ne hi'j] at hi'
            have := hord i i' hi hi'
            have := hW1 i hij
            have := hW1 i' hi'j
            omega
      · refine Or.inl ⟨h + 3 * sign s, s, fun x => ?_, ?_, ?_⟩
        · rw [occ_update]
          have hiff : (∃ i, i ≠ j ∧ c i = x) ↔ (x ≠ h ∧ x ≠ h + 2 * sign s) := by
            constructor
            · rintro ⟨i, hij, hi⟩
              exact ⟨(hsup x).1 ⟨i, hi⟩, fun e => hother ⟨i, hij, by rw [hi, e, hcj]⟩⟩
            · rintro ⟨hx1, hx2⟩
              obtain ⟨i, hi⟩ := (hsup x).2 hx1
              refine ⟨i, ?_, hi⟩
              rintro rfl
              exact hx2 (hi.symm.trans hcj)
          rw [hiff]
          exact sD h s x
        · obtain ⟨i, hi⟩ := (hsup (h + 3 * sign s)).2 (d6c h s)
          have hij : i ≠ j := by
            rintro rfl
            exact d6e h s (hi.symm.trans hcj)
          refine ⟨i, j, hij, ?_, by rw [Function.update_self]⟩
          rw [Function.update_of_ne hij]
          exact hi
        · rw [d3]
          exact two_update htwoE (by rw [hcj]; exact d6a' h s) _
    · exfalso
      obtain ⟨i, hi⟩ := (hsup (h + 2 * sign s)).2 (d6f h s)
      have := hord i j hi hcj
      omega
    · refine ⟨!s, hkeep _ ?_ (by rw [hcj]; exact d6g h s) (by rw [hcj]; exact d6h h s)⟩
      have hv : view .none c (c j) (!s) = fun z => if z = -1 then 0 else 1 := by
        rw [view_eq_ite_of_bool c _ hR, hcj]
        funext z
        exact fE2 h s z
      rw [dest_of hv h0]
      simp [Move.delta]

private theorem not_gathered {k : ℕ} (W : Fin k → ℕ) (c : Fin k → ZMod 5) (hc : Inv3 c ∨ Inv4 W c) :
    ¬ Gathered c := by
  intro hg
  rcases hc with ⟨a, s, hsup, -, -⟩ | ⟨h, s, hsup, -, -⟩
  · obtain ⟨ha, hb, hne⟩ := e4 a s
    obtain ⟨i, hi⟩ := (hsup a).2 ha
    obtain ⟨l, hl⟩ := (hsup _).2 hb
    have := hg i l
    rw [hi, hl] at this
    exact hne this.symm
  · obtain ⟨i, hi⟩ := (hsup (h + sign s)).2 (d6s h s)
    obtain ⟨l, hl⟩ := (hsup (h + 2 * sign s)).2 (d6f h s)
    have := hg i l
    rw [hi, hl] at this
    exact d6a h s this

/-! ### Waiting times of a fixed cyclic order -/

private theorem wnat {k r m m' : ℕ} (hr : r < k) (hm : m < k)
    (hm' : m' = if m + 1 < k then m + 1 else 0) :
    (r = m → (r + k - m) % k = 0 ∧ (r + k - m') % k = k - 1) ∧
    (r ≠ m → 0 < (r + k - m) % k ∧ (r + k - m') % k + 1 = (r + k - m) % k ∧
      (r + k - m') % k < k - 1) := by
  have h1 : r + k - m' < 2 * k := by split_ifs at hm' <;> omega
  rw [mod_eq_ite_of_lt_two_mul (by omega : r + k - m < 2 * k), mod_eq_ite_of_lt_two_mul h1]
  split_ifs at hm' ⊢ <;> omega

private theorem succ_mod_eq {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (t + 1) % k = if t % k + 1 < k then t % k + 1 else 0 := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.succ_mod_eq_ite hk t

theorem fiveFour_esmiPairStayIsoMoves (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (y : ZMod w.n) (hy : ∀ j, w.start alg.robots j ≠ y)
    (hcov : ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .fwd)
    (hinner : ∀ i j, (w.start alg.robots i = y + 2 ∨ w.start alg.robots i = y - 2) →
      w.start alg.robots i = w.start alg.robots j → i = j)
    (hother : alg.move w.n (fun z => if z = 2 then 0 else 1) ≠ .stay)
    (hstay : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hiso : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn, st⟩
  change n = 5 at h5
  subst n
  have hk0 : 0 < alg.robots := by omega
  have hinner' : ∀ i j, (st alg.robots i = y + 2 ∨ st alg.robots i = y - 2) →
      st alg.robots i = st alg.robots j → i = j := hinner
  -- an endpoint with two robots or more
  obtain ⟨s0, htwo0⟩ : ∃ s0 : Bool, Two (st alg.robots) (y + sign s0) := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective (st alg.robots) := by
      intro i j hij
      by_contra hne
      rcases dstart y (st alg.robots i) (hy i) with e | e | e | e
      · exact hno true ⟨i, j, hne, e, hij.symm.trans e⟩
      · exact hno false ⟨i, j, hne, e, hij.symm.trans e⟩
      · exact hne (hinner' i j (Or.inl e) hij)
      · exact hne (hinner' i j (Or.inr e) hij)
    have := Fintype.card_lt_of_injective_of_notMem _ hinj (b := y)
      (by rintro ⟨i, hi⟩; exact hy i hi)
    simp only [Fintype.card_fin, ZMod.card] at this
    omega
  obtain ⟨d, hd⟩ := hcov _ (d6f y s0)
  -- the fixed cyclic order: robot `d` first
  let π : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk0⟩ d
  let idx : ℕ → Fin alg.robots := fun t => π ⟨t % alg.robots, Nat.mod_lt t hk0⟩
  let W : ℕ → Fin alg.robots → ℕ := fun t i =>
    ((π.symm i).val + alg.robots - t % alg.robots) % alg.robots
  have hidx : ∀ t (i : Fin alg.robots), (π.symm i).val = t % alg.robots ↔ i = idx t := by
    intro t i
    constructor
    · intro e
      have : π.symm i = ⟨t % alg.robots, Nat.mod_lt t hk0⟩ := Fin.ext e
      rw [Equiv.symm_apply_eq] at this
      exact this
    · rintro rfl
      simp [idx]
  have hwn : ∀ t (i : Fin alg.robots), _ := fun t i =>
    wnat (k := alg.robots) (π.symm i).isLt (Nat.mod_lt t hk0) (succ_mod_eq hk0 t)
  have hW0 : ∀ t, W t (idx t) = 0 := fun t => ((hwn t (idx t)).1 ((hidx t _).2 rfl)).1
  have hWpos : ∀ t i, i ≠ idx t → 0 < W t i :=
    fun t i hi => ((hwn t i).2 (fun e => hi ((hidx t i).1 e))).1
  have hW1 : ∀ t i, i ≠ idx t → W (t + 1) i + 1 = W t i :=
    fun t i hi => ((hwn t i).2 (fun e => hi ((hidx t i).1 e))).2.1
  have hW2 : ∀ t i, i ≠ idx t → W (t + 1) i < W (t + 1) (idx t) := by
    intro t i hi
    have a1 := ((hwn t i).2 (fun e => hi ((hidx t i).1 e))).2.2
    have a2 := ((hwn t (idx t)).1 ((hidx t _).2 rfl)).2
    show _ < ((π.symm (idx t)).val + alg.robots - (t + 1) % alg.robots) % alg.robots
    rw [a2]
    exact a1
  have hidx0 : idx 0 = d := by
    have : (⟨0 % alg.robots, Nat.mod_lt 0 hk0⟩ : Fin alg.robots) = ⟨0, hk0⟩ :=
      Fin.ext (Nat.zero_mod _)
    simp only [idx, this, π, Equiv.swap_apply_left]
  have hstart : Inv3 (st alg.robots) ∨ Inv4 (W 0) (st alg.robots) := by
    refine Or.inr ⟨y, s0, fun x => ⟨fun ⟨i, hi⟩ e => hy i (hi.trans e), fun hx => hcov x hx⟩,
      htwo0, fun i i' hi hi' => ?_⟩
    have hid : i = d := hinner' i d (by rw [hi]; exact dy y s0) (hi.trans hd.symm)
    have hi'd : i' ≠ idx 0 := by
      rw [hidx0]
      rintro rfl
      exact d6e y s0 (hi'.symm.trans hd)
    rw [hid, ← hidx0, hW0]
    exact hWpos 0 i' hi'd
  have step : ∀ t (c : Fin alg.robots → ZMod 5), (Inv3 c ∨ Inv4 (W t) c) →
      ∃ o, Inv3 (Function.update c (idx t) (dest .none alg c o (idx t))) ∨
        Inv4 (W (t + 1)) (Function.update c (idx t) (dest .none alg c o (idx t))) :=
    fun t c hc => step_inv alg h0 h1 hstay hiso c (idx t) (W t) (W (t + 1)) (hW0 t) (hW1 t)
      (hW2 t) hc
  let orient : ℕ → (Fin alg.robots → ZMod 5) → Bool := fun t c =>
    if h : (Inv3 c ∨ Inv4 (W t) c) then Classical.choose (step t c h) else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (st alg.robots) (fun t c =>
      Function.update c (idx t) (dest .none alg c (orient t c) (idx t)))
  have hpos (t : ℕ) : pos (t + 1) = Function.update (pos t) (idx t)
      (dest .none alg (pos t) (orient t (pos t)) (idx t)) := rfl
  have hinv : ∀ t, Inv3 (pos t) ∨ Inv4 (W t) (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      rw [hpos]
      have e : orient t (pos t) = Classical.choose (step t (pos t) ih) := dite_eq_left ih
      rw [e]
      exact Classical.choose_spec (step t (pos t) ih)
  let active : MobilityMatters.Schedule.RoundSchedule (Fin alg.robots) := fun t => {idx t}
  have hact (t : ℕ) (j : Fin alg.robots) : j ∈ active t ↔ j = idx t :=
    Set.mem_singleton_iff
  have hrr : RoundRobin active := by
    refine ⟨π, fun t j ht => ?_⟩
    have : (⟨t % alg.robots, Nat.mod_lt t hk0⟩ : Fin alg.robots) = j := Fin.ext ht
    show ({π ⟨t % alg.robots, Nat.mod_lt t hk0⟩} : Set (Fin alg.robots)) = {π j}
    rw [this]
  have hfair : active.Fair := by
    intro a t
    refine ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩
    · have : t ≤ alg.robots * t := Nat.le_mul_of_pos_left t hk0
      omega
    · rw [hact]
      have he : (alg.robots * t + (π.symm a).val) % alg.robots = (π.symm a).val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (π.symm a).isLt]
      exact ((hidx _ a).1 he.symm)
  refine ⟨{
    pos := pos
    active := active
    orient := fun t _ => orient t (pos t)
    start := rfl
    step_active := ?_
    step_idle := ?_
    sched := by
      rw [hs, ho]
      exact ⟨⟨fun t => ⟨idx t, rfl⟩, hfair⟩, hrr⟩ }, ?_⟩
  · intro t j hj
    have hj' := (hact t j).1 hj
    subst j
    rw [hpos, Function.update_self, hm]
  · intro t j hj
    rw [hpos, Function.update_of_ne (fun e => hj ((hact t j).2 e))]
  · exact not_gathers_of_forall (fun t => not_gathered (W t) _ (hinv t))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
