module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start, V3 moves, a pair robot may stay, ManyBwd, inner robots forced inward: P, P' merge, E not fwd

Piece of hub task 1433 (`RingRRUC.fiveTowerMoveS_manyBwd`, [Navarra2025Oblivious] Theorem III.3,
p.5; proof only sketched for k = 5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`,
at least two on `0`, at least one on `1`, at least two on `3`; no multiplicity detection, sequential
round robin (ONE cyclic order for the whole run, chosen by the adversary; orientation free per
activation).  Start views (frame `z`, node `p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair
robots, one of them stays: `hS`), `V3 = {0,2,3}` (robot on `3`, moves: `h3`, either side).
Four-node views (hole `h`): an end robot (`h ± 1`) sees `F1 = {z ≠ -1}` (`hF1`: moves backward, into
the hole) or `F1' = {z ≠ 1}`; an inner robot (`h ± 2`) sees `F2 = {z ≠ -2}` or `F2' = {z ≠ 2}`.
Here `hF2 : F2 = fwd`, `hF2' : F2' = bwd`: an inner robot can only move onto the other inner node,
so a lone inner robot leaves its end isolated (possibly a single robot, which then must move:
three consecutive nodes follow).  Two-node views: `P = {0,1}`, `P' = {0,-1}`; three-consecutive
end views `E = {0,1,2}`, `E' = {0,-1,-2}`.
Sub-case: `P = fwd`, `P' = bwd`, `E ≠ fwd`.
FINDING (hub 1433, exhaustive search on the abstraction "count per node in 0, 1, >= 2", every
robot activated in any order, adversary choosing only orientations): an order-independent invariant
exists for every rule of this case EXCEPT when `P = fwd`, `P' = bwd`, `E = fwd` and `E' = bwd` all
hold; for those rules a search over the round-robin orders (k = 5, 6, all starts) still finds an
adversary, which must then use the choice of the cyclic order.
WARNING: from-start sibling theorems (`threeConsecutive_never`, `fiveFour_never`) cannot be chained
after a prefix (the order is fixed from round 0).  Pattern: `RingRRUC/FiveTowerMoveSManyStayBwd.lean`
(invariant over occupied-node shapes, orientation chosen per step, order by robot index).
Proof (hub 1529).  One invariant serves every rule of this sub-case, found by an exhaustive search
(capped counts per node in 0, 1, >= 2; every robot activated in any order; the adversary picks the
orientation only): four or five occupied nodes, three occupied nodes with a tower on one of them, or
two towers at distance two.  It excludes gathering, holds at the start (towers on `0` and `3`), and
every activated robot has a frame that keeps it.  The last fact is a finite check (`enfFin`, by
`decide +kernel`) over the capped counts, the robot's node and the two moves its two views can have
under the hypotheses (`hF1`, `hF2`, `hF2'`, `hP`, `hP'`, `hE`, `h3`, `hS`; a self-mirror view gives
the same move in both frames); it is transferred to the robots by `enfSucc` / `enfLeft` (one robot
leaves `p` for `d`: the capped counts change only at `p` and `d`).  The orientation is chosen per
step, the order is the robot index (so no use of the choice of the cyclic order is needed).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, sub-case `P = fwd`, `P' = bwd`, `E ≠ fwd` | `fiveTowerMoveS_manyBwd_endNoFwd` | PROVED |
| the invariant on capped counts, finite check | `enfJ`, `enfFin` (private) | PROVED |
| one step keeps the invariant | `enfStep` (private) | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The count of robots on a node, capped at two. -/
def enfC {k : ℕ} (c : Fin k → ZMod 5) (q : ZMod 5) : ℕ := min (count c q) 2

/-- A function on the 5-ring from its five values. -/
def enfAt (a0 a1 a2 a3 a4 : ℕ) (z : ZMod 5) : ℕ :=
  if z = 0 then a0 else if z = 1 then a1 else if z = 2 then a2 else if z = 3 then a3 else a4

/-- Every g : ZMod 5 to Nat is enfAt (g 0) (g 1) (g 2) (g 3) (g 4): by funext and a case split on the five values of ZMod 5. -/
private theorem enfAt_eta (g : ZMod 5 → ℕ) : g = enfAt (g 0) (g 1) (g 2) (g 3) (g 4) := by
  funext z
  have hz : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hz z with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Transfer from five capped values to a general function: if P (enfAt a0 a1 a2 a3 a4) holds whenever each ai < 3, and g q < 3 for every q, then P g. The proof rewrites g with enfAt_eta and applies hP at the five values of g. -/
private theorem enfOfFin {P : (ZMod 5 → ℕ) → Prop}
    (hP : ∀ a0, a0 < 3 → ∀ a1, a1 < 3 → ∀ a2, a2 < 3 → ∀ a3, a3 < 3 → ∀ a4, a4 < 3 →
      P (enfAt a0 a1 a2 a3 a4)) (g : ZMod 5 → ℕ) (hb : ∀ q, g q < 3) : P g := by
  rw [enfAt_eta g]
  exact hP _ (hb 0) _ (hb 1) _ (hb 2) _ (hb 3) _ (hb 4)

/-- Number of occupied nodes. -/
def enfOcc (g : ZMod 5 → ℕ) : ℕ :=
  (if g 0 = 0 then 0 else 1) + (if g 1 = 0 then 0 else 1) + (if g 2 = 0 then 0 else 1) +
    (if g 3 = 0 then 0 else 1) + (if g 4 = 0 then 0 else 1)

/-- Number of towers. -/
def enfTw (g : ZMod 5 → ℕ) : ℕ :=
  (if 2 ≤ g 0 then 1 else 0) + (if 2 ≤ g 1 then 1 else 0) + (if 2 ≤ g 2 then 1 else 0) +
    (if 2 ≤ g 3 then 1 else 0) + (if 2 ≤ g 4 then 1 else 0)

/-- Two adjacent occupied nodes. -/
def enfAdj (g : ZMod 5 → ℕ) : Bool :=
  (g 0 != 0 && g 1 != 0) || (g 1 != 0 && g 2 != 0) || (g 2 != 0 && g 3 != 0) ||
    (g 3 != 0 && g 4 != 0) || (g 4 != 0 && g 0 != 0)

/-- **The invariant**: four or five occupied nodes, three occupied nodes with a tower, or two
towers at distance two. -/
def enfJ (g : ZMod 5 → ℕ) : Bool :=
  decide (4 ≤ enfOcc g) || (decide (enfOcc g = 3) && decide (1 ≤ enfTw g)) ||
    (decide (enfOcc g = 2) && decide (enfTw g = 2) && !enfAdj g)

/-- The view (occupied or not) through the frame `o` from node `p`. -/
def enfV (g : ZMod 5 → ℕ) (p : ZMod 5) (o : Bool) (z : ZMod 5) : ℕ :=
  min (g (p + sign o * z)) 1

/-- Boolean equality of two views V W : ZMod 5 to Nat: true exactly when V and W agree at each of 0, 1, 2, 3, 4, checked coordinatewise with == and combined with &&. -/
def enfEq (V W : ZMod 5 → ℕ) : Bool :=
  V 0 == W 0 && V 1 == W 1 && V 2 == W 2 && V 3 == W 3 && V 4 == W 4

/-- If enfEq V W = true then V = W as functions ZMod 5 to Nat: the five coordinate equalities from enfEq are combined by funext and a case split on the five values of ZMod 5. -/
private theorem enfEq_spec {V W : ZMod 5 → ℕ} (h : enfEq V W = true) : V = W := by
  simp only [enfEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  funext z
  have hz : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hz z with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The four-node view F1: occupied (1) at every z different from -1 and empty (0) at z = -1. -/
def enfF1 : ZMod 5 → ℕ := fun z => if z = -1 then 0 else 1
/-- The four-node view F2: occupied (1) at every z different from -2 and empty (0) at z = -2. -/
def enfF2 : ZMod 5 → ℕ := fun z => if z = -2 then 0 else 1
/-- The four-node view F2': occupied (1) at every z different from 2 and empty (0) at z = 2. -/
def enfF2' : ZMod 5 → ℕ := fun z => if z = 2 then 0 else 1
/-- The two-node view P: occupied (1) exactly at z = 0 and z = 1, and empty (0) elsewhere. -/
def enfP : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 1 then 1 else 0
/-- The two-node view P': occupied (1) exactly at z = 0 and z = -1, and empty (0) elsewhere. -/
def enfP' : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = -1 then 1 else 0
/-- The three-consecutive view E: occupied (1) exactly at z = 0, z = 1 and z = 2, and empty (0) elsewhere. -/
def enfE : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0
/-- The start view V1: occupied (1) exactly at z = 0, z = 1 and z = 3, and empty (0) elsewhere. -/
def enfV1 : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0
/-- The start view V2: occupied (1) exactly at z = 0, z = 2 and z = 4, and empty (0) elsewhere. -/
def enfV2 : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0
def enfV3 : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0

/-- What the rule's hypotheses say about its move `m` on the view `V`. -/
abbrev enfOk (V : ZMod 5 → ℕ) (m : Move) : Prop :=
  (enfEq V enfF1 = true → m = .bwd) ∧ (enfEq V enfF2 = true → m = .fwd) ∧
    (enfEq V enfF2' = true → m = .bwd) ∧ (enfEq V enfP = true → m = .fwd) ∧
    (enfEq V enfP' = true → m = .bwd) ∧ (enfEq V enfE = true → m ≠ .fwd) ∧
    (enfEq V enfV3 = true → m ≠ .stay)

/-- A pair robot of the split shape can be made to stay (`hS`). -/
abbrev enfS (Vt Vf : ZMod 5 → ℕ) (mt mf : Move) : Prop :=
  (enfEq Vt enfV1 = true → enfEq Vf enfV2 = true → mt = .stay ∨ mf = .stay) ∧
    (enfEq Vt enfV2 = true → enfEq Vf enfV1 = true → mt = .stay ∨ mf = .stay)

/-- The capped counts after the robot on `p` moves to `d`, leaving `v` robots on `p`. -/
def enfUpd (g : ZMod 5 → ℕ) (p d : ZMod 5) (v : ℕ) (q : ZMod 5) : ℕ :=
  if q = d then min (g d + 1) 2 else if q = p then v else g q

/-- The move `m` in the frame `o` keeps the invariant, whatever the count left behind. -/
abbrev enfGood (g : ZMod 5 → ℕ) (p : ZMod 5) (o : Bool) (m : Move) : Prop :=
  p + sign o * m.delta = p ∨
    (enfJ (enfUpd g p (p + sign o * m.delta) (g p - 1)) = true ∧
      (g p = 2 → enfJ (enfUpd g p (p + sign o * m.delta) 2) = true))

def enfMoves : List Move := [.stay, .fwd, .bwd]

abbrev enfFinP (g : ZMod 5 → ℕ) : Prop :=
  enfJ g = true → ∀ p : ZMod 5, g p ≠ 0 → ∀ mt ∈ enfMoves, ∀ mf ∈ enfMoves,
    enfOk (enfV g p true) mt → enfOk (enfV g p false) mf →
    (enfEq (enfV g p true) (enfV g p false) = true → mt = mf) →
    enfS (enfV g p true) (enfV g p false) mt mf →
    enfGood g p true mt ∨ enfGood g p false mf

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The finite check** (all capped counts, all robots, all moves the hypotheses allow). -/
private theorem enfFin : ∀ a0, a0 < 3 → ∀ a1, a1 < 3 → ∀ a2, a2 < 3 → ∀ a3, a3 < 3 →
    ∀ a4, a4 < 3 → enfFinP (enfAt a0 a1 a2 a3 a4) := by
  decide +kernel


abbrev enfTwoP (g : ZMod 5 → ℕ) : Prop :=
  enfJ g = true → ∃ q₁ q₂ : ZMod 5, q₁ ≠ q₂ ∧ g q₁ ≠ 0 ∧ g q₂ ≠ 0

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The invariant leaves two occupied nodes. -/
private theorem enfTwo : ∀ a0, a0 < 3 → ∀ a1, a1 < 3 → ∀ a2, a2 < 3 → ∀ a3, a3 < 3 →
    ∀ a4, a4 < 3 → enfTwoP (enfAt a0 a1 a2 a3 a4) := by
  decide +kernel

private theorem enfC_lt {k : ℕ} (c : Fin k → ZMod 5) (q : ZMod 5) : enfC c q < 3 := by
  simp only [enfC]; omega

/-- One robot moves from `c i` to `d`: the counts change by one at each end. -/
private theorem enfCnt {k : ℕ} (c : Fin k → ZMod 5) (i : Fin k) (d q : ZMod 5) :
    count (Function.update c i d) q + (if c i = q then 1 else 0) =
      count c q + (if d = q then 1 else 0) := by
  classical
  simp only [count, Finset.card_filter]
  have hf : (fun j => if Function.update c i d j = q then 1 else 0) =
      Function.update (fun j => if c j = q then 1 else 0) i (if d = q then 1 else 0) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  rw [hf, Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => if c j = q then 1 else 0) (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  omega

private theorem enfSucc {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k} {d : ZMod 5} (hd : d ≠ c i) :
    enfC (Function.update c i d) =
      enfUpd (enfC c) (c i) d (enfC (Function.update c i d) (c i)) := by
  funext q
  have h := enfCnt c i d q
  unfold enfUpd
  by_cases hqd : q = d
  · subst hqd
    rw [ite_eq_left rfl]
    rw [ite_eq_right (Ne.symm hd), ite_eq_left rfl] at h
    simp only [enfC]
    omega
  · rw [ite_eq_right hqd]
    by_cases hqp : q = c i
    · rw [ite_eq_left hqp, hqp]
    · rw [ite_eq_right hqp]
      rw [ite_eq_right (Ne.symm hqp), ite_eq_right (Ne.symm hqd)] at h
      simp only [enfC]
      omega

private theorem enfLeft {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k} {d : ZMod 5} (hd : d ≠ c i) :
    enfC (Function.update c i d) (c i) = enfC c (c i) - 1 ∨
      (enfC c (c i) = 2 ∧ enfC (Function.update c i d) (c i) = 2) := by
  have h := enfCnt c i d (c i)
  rw [ite_eq_left rfl, ite_eq_right hd] at h
  simp only [enfC]
  omega

private theorem enfPos {k : ℕ} (c : Fin k → ZMod 5) (i : Fin k) : enfC c (c i) ≠ 0 := by
  have : 0 < count c (c i) := Finset.card_pos.mpr ⟨i, by simp⟩
  simp only [enfC]
  omega

/-- A move that the finite check accepts keeps the invariant. -/
private theorem enfMove {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k} {d : ZMod 5}
    (hc : enfJ (enfC c) = true)
    (h : d = c i ∨ (enfJ (enfUpd (enfC c) (c i) d (enfC c (c i) - 1)) = true ∧
      (enfC c (c i) = 2 → enfJ (enfUpd (enfC c) (c i) d 2) = true))) :
    enfJ (enfC (Function.update c i d)) = true := by
  by_cases hd : d = c i
  · rw [hd, Function.update_eq_self]
    exact hc
  rcases h with h | ⟨h1, h2⟩
  · exact absurd h hd
  rw [enfSucc hd]
  rcases enfLeft hd with hv | ⟨h2', hv⟩
  · rw [hv]
    exact h1
  · rw [hv]
    exact h2 h2'

private theorem enfView {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) (o : Bool) :
    view .none c p o = enfV (enfC c) p o := by
  funext z
  simp only [view, cap, enfV, enfC]
  omega

/-- **One step**: every activated robot has a frame that keeps the invariant. -/
private theorem enfStep {alg : RingProgram}
    (h3 : alg.move 5 enfV3 ≠ .stay)
    (hS : alg.move 5 enfV1 = .stay ∨ alg.move 5 enfV2 = .stay)
    (hF1 : alg.move 5 enfF1 = .bwd) (hF2 : alg.move 5 enfF2 = .fwd)
    (hF2' : alg.move 5 enfF2' = .bwd) (hP : alg.move 5 enfP = .fwd)
    (hP' : alg.move 5 enfP' = .bwd) (hE : alg.move 5 enfE ≠ .fwd)
    {c : Fin alg.robots → ZMod 5} (hc : enfJ (enfC c) = true) (i : Fin alg.robots) :
    ∃ o, enfJ (enfC (Function.update c i (dest .none alg c o i))) = true := by
  have hok : ∀ V, enfOk V (alg.move 5 V) := by
    intro V
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_⟩ <;> rw [enfEq_spec h]
    · exact hF1
    · exact hF2
    · exact hF2'
    · exact hP
    · exact hP'
    · exact hE
    · exact h3
  have hmem : ∀ m : Move, m ∈ enfMoves := by
    intro m
    cases m <;> simp [enfMoves]
  have hdest : ∀ o, dest .none alg c o i =
      c i + sign o * (alg.move 5 (enfV (enfC c) (c i) o)).delta := by
    intro o
    unfold dest
    rw [enfView]
  have hF := enfOfFin (P := enfFinP) enfFin (enfC c) (enfC_lt c) hc (c i) (enfPos c i)
    _ (hmem _) _ (hmem _) (hok _) (hok _)
    (fun h => by rw [enfEq_spec h])
    ⟨fun h1 h2 => by rw [enfEq_spec h1, enfEq_spec h2]; exact hS,
      fun h1 h2 => by rw [enfEq_spec h1, enfEq_spec h2]; exact hS.symm⟩
  rcases hF with hF | hF
  · exact ⟨true, by rw [hdest]; exact enfMove hc hF⟩
  · exact ⟨false, by rw [hdest]; exact enfMove hc hF⟩

private theorem enfNotGathered {k : ℕ} {c : Fin k → ZMod 5} (h : enfJ (enfC c) = true) :
    ¬ Gathered c := by
  obtain ⟨q₁, q₂, hne, h1, h2⟩ := enfOfFin (P := enfTwoP) enfTwo (enfC c) (enfC_lt c) h
  have p1 : 0 < count c q₁ := by simp only [enfC] at h1; omega
  have p2 : 0 < count c q₂ := by simp only [enfC] at h2; omega
  obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp p1
  obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp p2
  rw [Finset.mem_filter] at hj₁ hj₂
  intro hg
  exact hne (hj₁.2.symm.trans ((hg j₁ j₂).trans hj₂.2))

/-- **ManyBwd, inner robots forced inward, P, P' merge, E not fwd** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_manyBwd_endNoFwd (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .bwd)
    (hF2 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .fwd)
    (hF2' : alg.move w.n (fun z => if z = 2 then 0 else 1) = .bwd)
    (hP : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd)
    (hP' : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)
    (hE : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hnge, start⟩
  change n = 5 at h5
  subst n
  let w : RingInstance := ⟨5, hnge, start⟩
  obtain ⟨hall, ⟨i0, j0, hij0, hi0, hj0⟩, ⟨i1, hi1⟩, -⟩ := hn
  obtain ⟨i3, j3, hij3, hi3, hj3⟩ := hc2
  dsimp only at hall hi0 hj0 hi1 hi3 hj3
  have hstart : enfJ (enfC (start alg.robots)) = true := by
    have hzero : ∀ q : ZMod 5, q ≠ 0 → q ≠ 1 → q ≠ 3 → enfC (start alg.robots) q = 0 := by
      intro q h0 h1 h3'
      have : count (start alg.robots) q = 0 := by
        simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
          true_implies]
        intro j hj
        rcases hall j with h | h | h <;> rw [h] at hj <;> subst hj
        · exact h0 rfl
        · exact h1 rfl
        · exact h3' rfl
      simp [enfC, this]
    have htwo : ∀ q : ZMod 5, ∀ i j : Fin alg.robots, i ≠ j → start alg.robots i = q →
        start alg.robots j = q → enfC (start alg.robots) q = 2 := by
      intro q i j hij hi hj
      have : 1 < count (start alg.robots) q :=
        Finset.one_lt_card.mpr ⟨i, by simp [hi], j, by simp [hj], hij⟩
      simp only [enfC]
      omega
    have hone : enfC (start alg.robots) 1 = 1 ∨ enfC (start alg.robots) 1 = 2 := by
      have := enfPos (start alg.robots) i1
      have := enfC_lt (start alg.robots) (start alg.robots i1)
      rw [hi1] at *
      omega
    rw [enfAt_eta (enfC (start alg.robots)), htwo 0 i0 j0 hij0 hi0 hj0,
      htwo 3 i3 j3 hij3 hi3 hj3, hzero 2 (by decide) (by decide) (by decide),
      hzero 4 (by decide) (by decide) (by decide)]
    rcases hone with h | h <;> rw [h] <;> decide
  have hk : 0 < alg.robots := Nat.zero_lt_of_lt i3.isLt
  let activeRobot (t : ℕ) : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt t hk⟩
  let frame (c : Fin alg.robots → ZMod 5) (i : Fin alg.robots) : Bool :=
    if h : ∃ o, enfJ (enfC (Function.update c i (dest .none alg c o i))) = true
    then h.choose else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (start alg.robots) fun t c =>
      Function.update c (activeRobot t) (dest .none alg c (frame c (activeRobot t)) (activeRobot t))
  have hinv : ∀ t, enfJ (enfC (pos t)) = true := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      have hex := enfStep h3 hS hF1 hF2 hF2' hP hP' hE ih (activeRobot t)
      change enfJ (enfC (Function.update (pos t) (activeRobot t)
        (dest .none alg (pos t) (frame (pos t) (activeRobot t)) (activeRobot t)))) = true
      simpa only [frame, dite_eq_left hex] using hex.choose_spec
  let e : Execution axes w alg := {
    pos := pos
    active := rrSchedule alg.robots hk
    orient := fun t i => frame (pos t) i
    start := rfl
    step_active := by
      intro t i hi
      change i ∈ ({activeRobot t} : Set (Fin alg.robots)) at hi
      obtain rfl := Set.mem_singleton_iff.mp hi
      rw [hm]
      change Function.update (pos t) (activeRobot t) _ (activeRobot t) = _
      exact Function.update_self _ _ _
    step_idle := by
      intro t i hi
      change i ∉ ({activeRobot t} : Set (Fin alg.robots)) at hi
      change Function.update (pos t) (activeRobot t) _ i = pos t i
      exact Function.update_of_ne (fun h => hi (Set.mem_singleton_iff.mpr h)) _ _
    sched := by
      rw [hs, ho]
      refine ⟨⟨fun t => ⟨activeRobot t, rfl⟩, rrSchedule_fair _ hk⟩,
        Equiv.refl _, fun t j hj => ?_⟩
      change ({activeRobot t} : Set (Fin alg.robots)) = {j}
      rw [show activeRobot t = j from Fin.ext hj]
  }
  exact ⟨e, not_gathers_of_forall fun t => enfNotGathered (hinv t)⟩


end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
