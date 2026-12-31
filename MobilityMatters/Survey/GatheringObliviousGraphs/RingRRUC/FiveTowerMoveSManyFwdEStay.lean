module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyFwdEnd

@[expose] public section

/-!
# The 5-ring tower start, V3 moves, a pair robot may stay, ManyFwd: sub-case EStay

Piece of hub task 1432 (`RingRRUC.fiveTowerMoveS_manyFwd`, [Navarra2025Oblivious] Theorem III.3,
p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least
one on `1`, at least two on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run; orientation free per activation).  Start views: `V1 = {0,1,3}`, `V2 = {0,2,4}`
(pair robots, one of them stays: `hS`), `V3 = {0,2,3}` (robot on `3`, moves: `h3`, either side).
Views of a four-node state (hole `h`, no multiplicity), in the frame of the robot: `F1 = {z ≠ -1}`
(hole right behind), `F1' = {z ≠ 1}` (hole right ahead), `F2 = {z ≠ -2}`, `F2' = {z ≠ 2}`.  A robot
next to the hole (an *end*, `h ± 1`) sees `F1` or `F1'`; a robot at distance two (*inner*, `h ± 2`) sees
`F2` or `F2'` (the adversary picks the orientation).  `hF1`: an end robot can always be sent inward.

Sub-case: an end robot can be made to stay (`F1' = stay`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! Proof (hub task 1523).  Source → Lean → status: [Navarra2025Oblivious] Theorem III.3 (p.5), the
5-ring tower start in this sub-case → `fiveTowerMoveS_manyFwd_endStay` → PROVED (any team; `hS` is
not needed).  Split on the rule's answer on `F2 = {z ≠ -2}`:

* `F2 = bwd`: an inner robot can be sent to its end, the proved sibling
  `fiveTowerMoveS_manyFwd_end` applies.
* `F2 = stay` (freeze): order "one robot `a` on `3` first, then the rest".  `a` steps `3 → 2`
  (`V3`); the occupied nodes are `0,1,2,3` (hole `4`) and every robot stays forever: the ends `0`, `3`
  by `F1' = stay`, the inner robots on `1`, `2` by `F2 = stay`.
* `F2 = fwd` (shuttle): an inner robot always crosses to the other inner node.  Order: `a` (on `3`),
  then one robot `p` on `0`, then the robots on `1`, then the rest.  Round 0: `a` steps `3 → 2`, `p`
  (an end of the state with hole `4`) steps inward `0 → 1` (`F1`), the robots on `1` cross to `2`;
  afterwards `a`, `p` and the robots that started on `1` cross between `1` and `2` at every activation,
  while the other robots (on `0` and `3`) stay (`F1'`).  Closed form `fes_G`: after `h`
  activations a robot that started on `1` is on `Y h` (`1` for even `h`, `2` for odd), `a` on `Y h`
  (`h ≥ 1`), `p` on `Y (h+1)` (`h ≥ 1`); before each crossing the crossing robot's node holds another
  robot, so the occupied nodes stay `0,1,2,3`.

The robots left on `0` and `3` never move, so the run never gathers. -/

/-- Number of activations of robot `j` before step `t` under the round robin of `σ`. -/
def fes_H {k : ℕ} (σ : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) : ℕ :=
  t / k + if (σ.symm j).val < t % k then 1 else 0

/-- Arithmetic of the round robin count: for `0 < k`, `t : ℕ` and `v < k`, the quantity `(t + 1) / k + (if v < (t + 1) % k then 1 else 0)` equals `t / k + (if v < t % k then 1 else 0)` plus `1` exactly when `v = t % k`, i.e. stepping from `t` to `t + 1` adds one activation only to the position `t % k`. -/
theorem fes_arith {k : ℕ} (hk : 0 < k) (t v : ℕ) (hv : v < k) :
    (t + 1) / k + (if v < (t + 1) % k then 1 else 0) =
      t / k + (if v < t % k then 1 else 0) + (if v = t % k then 1 else 0) := by
  have e : t + 1 = (t % k + 1) + k * (t / k) := by
    have := Nat.mod_add_div t k; omega
  have hdiv : (t + 1) / k = (t % k + 1) / k + t / k := by
    rw [e, Nat.add_mul_div_left _ _ hk]
  have hmod : (t + 1) % k = (t % k + 1) % k := by
    rw [e, Nat.add_mul_mod_self_left]
  have hlt := Nat.mod_lt t hk
  rcases Nat.lt_or_ge (t % k + 1) k with h | h
  · have hd : (t + 1) / k = t / k := by rw [hdiv, Nat.div_eq_of_lt h, zero_add]
    have hm : (t + 1) % k = t % k + 1 := by rw [hmod, Nat.mod_eq_of_lt h]
    rw [hd, hm]
    split_ifs <;> omega
  · have h' : t % k + 1 = k := by omega
    have hd : (t + 1) / k = t / k + 1 := by rw [hdiv, h', Nat.div_self hk, add_comm]
    have hm : (t + 1) % k = 0 := by rw [hmod, h', Nat.mod_self]
    rw [hd, hm]
    split_ifs <;> omega

/-- One step of `fes_H`: for `0 < k`, a permutation `σ` and a robot `j`, `fes_H σ (t + 1) j` is `fes_H σ t j` plus `1` if `j` is the robot `σ ⟨t % k, _⟩` activated at step `t`, and plus `0` otherwise. Follows from `fes_arith`. -/
theorem fes_H_succ {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    fes_H σ (t + 1) j = fes_H σ t j + if j = σ ⟨t % k, Nat.mod_lt _ hk⟩ then 1 else 0 := by
  unfold fes_H
  rw [fes_arith hk t (σ.symm j).val (σ.symm j).isLt]
  congr 1
  by_cases hj : j = σ ⟨t % k, Nat.mod_lt _ hk⟩
  · rw [ite_eq_left hj, ite_eq_left (by rw [hj, Equiv.symm_apply_apply])]
  · rw [ite_eq_right hj, ite_eq_right]
    intro e'
    exact hj (by rw [← Equiv.apply_symm_apply σ j]; exact congrArg σ (Fin.ext e'))

/-- The closed form: robot `j` is at `G j h` after `h` of its activations. -/
def fes_F {k : ℕ} (G : Fin k → ℕ → ZMod 5) (σ : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    ZMod 5 :=
  G j (fes_H σ t j)

/-- One step of `fes_F`: for `0 < k`, the position vector `fes_F G σ (t + 1)` is `fes_F G σ t` with the single entry of the activated robot `σ ⟨t % k, _⟩` replaced by `G` of that robot at its next activation count `fes_H σ t (σ ⟨t % k, _⟩) + 1` (`Function.update`); all other robots keep their node. -/
theorem fes_F_succ {k : ℕ} (hk : 0 < k) (G : Fin k → ℕ → ZMod 5) (σ : Equiv.Perm (Fin k))
    (t : ℕ) :
    fes_F G σ (t + 1) = Function.update (fes_F G σ t) (σ ⟨t % k, Nat.mod_lt _ hk⟩)
      (G (σ ⟨t % k, Nat.mod_lt _ hk⟩) (fes_H σ t (σ ⟨t % k, Nat.mod_lt _ hk⟩) + 1)) := by
  funext j
  by_cases hj : j = σ ⟨t % k, Nat.mod_lt _ hk⟩
  · subst hj
    rw [Function.update_self]
    unfold fes_F
    rw [fes_H_succ hk, ite_eq_left rfl]
  · rw [Function.update_of_ne hj]
    unfold fes_F
    rw [fes_H_succ hk, ite_eq_right hj, add_zero]

/-- Activation counts under the order `Tuple.sort cls` (robots sorted by class `cls`), with `r = Tuple.sort cls ⟨t % k, _⟩` the robot activated at step `t`: a robot `l` of smaller class than `r` has already been activated `t / k + 1` times, a robot of larger class `t / k` times, and `r` itself `t / k` times (before its current activation). Requires `0 < k`. -/
theorem fes_idx {k : ℕ} (hk : 0 < k) (cls : Fin k → ℕ) (t : ℕ) (l : Fin k) :
    (cls l < cls (Tuple.sort cls ⟨t % k, Nat.mod_lt _ hk⟩) →
        fes_H (Tuple.sort cls) t l = t / k + 1) ∧
    (cls (Tuple.sort cls ⟨t % k, Nat.mod_lt _ hk⟩) < cls l →
        fes_H (Tuple.sort cls) t l = t / k) ∧
    fes_H (Tuple.sort cls) t (Tuple.sort cls ⟨t % k, Nat.mod_lt _ hk⟩) = t / k := by
  have hmono := Tuple.monotone_sort cls
  refine ⟨fun hl => ?_, fun hl => ?_, ?_⟩
  · unfold fes_H
    rw [ite_eq_left]
    by_contra hn
    have := hmono (show (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) ≤ (Tuple.sort cls).symm l from
      Nat.le_of_not_lt hn)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    omega
  · unfold fes_H
    rw [ite_eq_right, add_zero]
    intro hlt
    have := hmono (show (Tuple.sort cls).symm l ≤ (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) from hlt.le)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    omega
  · unfold fes_H
    rw [Equiv.symm_apply_apply]
    simp

/-- A view read off an occupied set `S`. -/
theorem fes_view {k : ℕ} (c : Fin k → ZMod 5) (S : ZMod 5 → Prop) (h1 : ∀ l, S (c l))
    (h2 : ∀ u, S u → ∃ l, c l = u) (p : ZMod 5) (o : Bool) (V : ZMod 5 → Prop)
    [DecidablePred V] (hV : ∀ z, S (p + sign o * z) ↔ V z) :
    view .none c p o = fun z => if V z then 1 else 0 :=
  view_eq_ite_of_iff c p o V (fun z =>
    ⟨fun ⟨l, hl⟩ => (hV z).1 (hl ▸ h1 l), fun hv => h2 _ ((hV z).2 hv)⟩)

/-- The four-node state with hole `4`. -/
def fes_Full {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  (∀ l, c l ≠ 4) ∧ ∀ u : ZMod 5, u ≠ 4 → ∃ l, c l = u

/-- The view predicates of the four-node state with hole `4`, for all `z : ZMod 5`: seen from `0` (orientation `true`) the node `0 + z` is occupied (`≠ 4`) iff `z ≠ -1` (`F1`); from `0` with orientation `false` iff `z ≠ 1` (`F1'`); from `3` with `true` iff `z ≠ 1` (`F1'`); from `1` with `true` iff `z ≠ -2` (`F2`); from `2` with `false` iff `z ≠ -2` (`F2`). Closed by `decide`. -/
theorem fes_dv : ∀ z : ZMod 5,
    ((0 + sign true * z ≠ 4) ↔ ¬ z = -1) ∧ ((0 + sign false * z ≠ 4) ↔ ¬ z = 1) ∧
    ((3 + sign true * z ≠ 4) ↔ ¬ z = 1) ∧ ((1 + sign true * z ≠ 4) ↔ ¬ z = -2) ∧
    ((2 + sign false * z ≠ 4) ↔ ¬ z = -2) := by decide

/-- Destinations of a `Move.fwd` step in `ZMod 5`: from `0` with orientation `true` the robot reaches `1`, from `1` with `true` it reaches `2`, and from `2` with `false` it reaches `1`. Closed by `decide`. -/
theorem fes_dmv : (0 : ZMod 5) + sign true * (Move.fwd.delta : ZMod 5) = 1 ∧
    (1 : ZMod 5) + sign true * (Move.fwd.delta : ZMod 5) = 2 ∧
    (2 : ZMod 5) + sign false * (Move.fwd.delta : ZMod 5) = 1 := by decide

/-- A `Move.stay` leaves the robot where it is: for any `p : ZMod n` and orientation `o`, `p + sign o * (Move.stay.delta : ZMod n) = p`. -/
theorem fes_stay {n : ℕ} (p : ZMod n) (o : Bool) : p + sign o * (Move.stay.delta : ZMod n) = p := by
  simp [Move.delta]

/-- An end robot (on `0`) of the state with hole `4` steps inward to `1`. -/
theorem fes_endIn (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots)
    (hF : fes_Full c) (hr : c r = 0)
    (hF1 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd) :
    ∃ o, dest .none alg c o r = 1 := by
  have hv := (fes_view c (fun u => u ≠ 4) hF.1 hF.2 0 true (fun z => ¬ z = -1)
    (fun z => (fes_dv z).1)).trans (fwe_ite _)
  refine ⟨true, ?_⟩
  unfold dest; rw [hr, hv, hF1]; exact fes_dmv.1

/-- An end robot (on `0` or `3`) of the state with hole `4` stays. -/
theorem fes_endStay (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots)
    (hF : fes_Full c) (hr : c r = 0 ∨ c r = 3)
    (hE : alg.move 5 (fun z => if z = 1 then 0 else 1) = .stay) :
    ∃ o, dest .none alg c o r = c r := by
  rcases hr with hr | hr
  · have hv := (fes_view c (fun u => u ≠ 4) hF.1 hF.2 0 false (fun z => ¬ z = 1)
      (fun z => (fes_dv z).2.1)).trans (fwe_ite _)
    exact ⟨false, by unfold dest; rw [hr, hv, hE]; exact fes_stay _ _⟩
  · have hv := (fes_view c (fun u => u ≠ 4) hF.1 hF.2 3 true (fun z => ¬ z = 1)
      (fun z => (fes_dv z).2.2.1)).trans (fwe_ite _)
    exact ⟨true, by unfold dest; rw [hr, hv, hE]; exact fes_stay _ _⟩

/-- An inner robot (on `1` or `2`) of the state with hole `4`: its move on `F2` is applied. -/
theorem fes_inner (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots)
    (hF : fes_Full c) (hr : c r = 1 ∨ c r = 2) :
    (alg.move 5 (fun z => if z = -2 then 0 else 1) = .stay → ∃ o, dest .none alg c o r = c r) ∧
    (alg.move 5 (fun z => if z = -2 then 0 else 1) = .fwd →
      ∃ o, dest .none alg c o r = 3 - c r) := by
  rcases hr with hr | hr
  · have hv := (fes_view c (fun u => u ≠ 4) hF.1 hF.2 1 true (fun z => ¬ z = -2)
      (fun z => (fes_dv z).2.2.2.1)).trans (fwe_ite _)
    refine ⟨fun h => ⟨true, ?_⟩, fun h => ⟨true, ?_⟩⟩ <;> unfold dest <;> rw [hr, hv, h]
    · exact fes_stay _ _
    · rw [fes_dmv.2.1]; decide
  · have hv := (fes_view c (fun u => u ≠ 4) hF.1 hF.2 2 false (fun z => ¬ z = -2)
      (fun z => (fes_dv z).2.2.2.2)).trans (fwe_ite _)
    refine ⟨fun h => ⟨false, ?_⟩, fun h => ⟨false, ?_⟩⟩ <;> unfold dest <;> rw [hr, hv, h]
    · exact fes_stay _ _
    · rw [fes_dmv.2.2]; decide

/-- The robot on `3` of the start (tower view `V3`) steps to `2`. -/
theorem fes_tower (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots)
    (h1 : ∀ l, c l = 0 ∨ c l = 1 ∨ c l = 3) (h2 : ∀ u : ZMod 5, (u = 0 ∨ u = 1 ∨ u = 3) →
      ∃ l, c l = u) (hr : c r = 3)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay) :
    ∃ o, dest .none alg c o r = 2 := by
  obtain ⟨o, ho⟩ := exists_orient_add_delta_eq _ h3 (3 : ZMod 5) 2 (Or.inl (by decide))
  refine ⟨o, ?_⟩
  unfold dest
  rw [hr, fes_view c (fun u => u = 0 ∨ u = 1 ∨ u = 3) h1 h2 3 o _ (fun z => (fwe_dT o z).1)]
  exact ho

/-- The adversary's classes: `a` first, then `p`, then the robots on `1`, then the rest. -/
def fes_cls {k : ℕ} (s : Fin k → ZMod 5) (a p : Fin k) (j : Fin k) : ℕ :=
  if j = a then 0 else if j = p then 1 else if s j = 1 then 2 else 3

/-- Case split of the class function `fes_cls s a p` for distinct robots `a ≠ p` (hypothesis `_hap`, unused) and any robot `j`: either `j = a` with class `0`, or `j = p` with class `1`, or `j` differs from both, starts on `1` (`s j = 1`) and has class `2`, or `j` differs from both, does not start on `1` and has class `3`. -/
theorem fes_cls_cases {k : ℕ} (s : Fin k → ZMod 5) (a p : Fin k) (_hap : a ≠ p) (j : Fin k) :
    (j = a ∧ fes_cls s a p j = 0) ∨ (j = p ∧ fes_cls s a p j = 1) ∨
      (j ≠ a ∧ j ≠ p ∧ s j = 1 ∧ fes_cls s a p j = 2) ∨
      (j ≠ a ∧ j ≠ p ∧ s j ≠ 1 ∧ fes_cls s a p j = 3) := by
  unfold fes_cls
  by_cases ha : j = a
  · exact Or.inl ⟨ha, ite_eq_left ha⟩
  by_cases hp : j = p
  · exact Or.inr (Or.inl ⟨hp, by rw [ite_eq_right ha, ite_eq_left hp]⟩)
  by_cases h1 : s j = 1
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hp, h1, by rw [ite_eq_right ha, ite_eq_right hp, ite_eq_left h1]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha, hp, h1, by rw [ite_eq_right ha, ite_eq_right hp, ite_eq_right h1]⟩))

/-- The inner node after `h` crossings of a robot that started on `1`. -/
def fes_Y (h : ℕ) : ZMod 5 := if h % 2 = 0 then 1 else 2

/-- For every `h`, the two consecutive values of `fes_Y` are `(1, 2)` or `(2, 1)`: either `fes_Y h = 1 ∧ fes_Y (h + 1) = 2`, or `fes_Y h = 2 ∧ fes_Y (h + 1) = 1`, according to the parity of `h`. -/
theorem fes_Y_cases (h : ℕ) : (fes_Y h = 1 ∧ fes_Y (h + 1) = 2) ∨ (fes_Y h = 2 ∧ fes_Y (h + 1) = 1) := by
  unfold fes_Y
  rcases Nat.mod_two_eq_zero_or_one h with e | e
  · left; rw [ite_eq_left e, ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩
  · right; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact ⟨rfl, rfl⟩

/-- A crossing swaps the two inner nodes: `fes_Y (h + 1) = 3 - fes_Y h` in `ZMod 5` (`3 - 1 = 2`, `3 - 2 = 1`). Follows from `fes_Y_cases`. -/
theorem fes_Y_succ (h : ℕ) : fes_Y (h + 1) = 3 - fes_Y h := by
  rcases fes_Y_cases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> decide

/-- Two crossings return to the same inner node: `fes_Y (h + 2) = fes_Y h`. Follows from applying `fes_Y_succ` twice. -/
theorem fes_Y_two (h : ℕ) : fes_Y (h + 2) = fes_Y h := by
  rw [fes_Y_succ, fes_Y_succ]; ring

/-- Shuttle closed form. -/
def fes_G {k : ℕ} (s : Fin k → ZMod 5) (a p : Fin k) (j : Fin k) (h : ℕ) : ZMod 5 :=
  if j = a then (if h = 0 then 3 else fes_Y h)
  else if j = p then (if h = 0 then 0 else fes_Y (h + 1))
  else if s j = 1 then fes_Y h else s j

/-- Freeze closed form. -/
def fes_G0 {k : ℕ} (s : Fin k → ZMod 5) (a : Fin k) (j : Fin k) (h : ℕ) : ZMod 5 :=
  if j = a then (if h = 0 then 3 else 2) else s j

/-- An invariant given in closed form gives an execution. -/
theorem fes_run (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn3 : 3 ≤ 5) (st : (k : ℕ) → Fin k → ZMod 5) (hk : 0 < alg.robots)
    (σ : Equiv.Perm (Fin alg.robots)) (G : Fin alg.robots → ℕ → ZMod 5)
    (h0 : ∀ j, G j 0 = st alg.robots j)
    (hstep : ∀ t, ∃ o, dest .none alg (fes_F G σ t) o (σ ⟨t % alg.robots, Nat.mod_lt _ hk⟩) =
      G (σ ⟨t % alg.robots, Nat.mod_lt _ hk⟩) (fes_H σ t (σ ⟨t % alg.robots, Nat.mod_lt _ hk⟩) + 1))
    (hng : ∀ t, ¬ Gathered (fes_F G σ t)) :
    ∃ e : Execution axes ⟨5, hn3, st⟩ alg, ¬ Gathers e.pos := by
  refine fwe_exec axes hm hs ho alg ⟨5, hn3, st⟩ hk σ (fun t c => c = fes_F G σ t) ?_ ?_ ?_
  · funext j
    show st alg.robots j = G j (fes_H σ 0 j)
    rw [← h0 j]
    simp [fes_H]
  · intro t c hc
    change c = _ at hc
    subst hc
    obtain ⟨o, ho⟩ := hstep t
    refine ⟨o, ?_⟩
    show fwe_step alg _ _ o = _
    rw [fes_F_succ hk]
    unfold fwe_step
    rw [ho]
  · intro t c hc
    change c = _ at hc
    subst hc
    exact hng t

/-- **ManyFwd, sub-case EStay** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_manyFwd_endStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (hE : alg.move w.n (fun z => if z = 1 then 0 else 1) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  -- `F2 = bwd`: the sibling sub-case
  by_cases hB : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd
  · exact fiveTowerMoveS_manyFwd_end axes hm hs ho alg w h5 hn h3 hS hc2 hF1 (Or.inl hB)
  obtain ⟨n, hn3, st⟩ := w
  change n = 5 at h5
  subst h5
  set s := st alg.robots with hsdef
  have hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3 := hn.1
  obtain ⟨p, p', hpp', hp, hp'⟩ : ∃ i j, i ≠ j ∧ s i = 0 ∧ s j = 0 := hn.2.1
  obtain ⟨q, hq⟩ : ∃ j, s j = 1 := hn.2.2.1
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ i j, i ≠ j ∧ s i = 3 ∧ s j = 3 := hc2
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  replace h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay := h3
  replace hF1 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd := hF1
  replace hE : alg.move 5 (fun z => if z = 1 then 0 else 1) = .stay := hE
  replace hB : ¬ alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd := hB
  have hpa : p ≠ a := fun e => by rw [e, ha] at hp; exact absurd hp (by decide)
  have hp'a : p' ≠ a := fun e => by rw [e, ha] at hp'; exact absurd hp' (by decide)
  have hqa : q ≠ a := fun e => by rw [e, ha] at hq; exact absurd hq (by decide)
  have hqp : q ≠ p := fun e => by rw [e, hp] at hq; exact absurd hq (by decide)
  have hbp : b ≠ p := fun e => by rw [e, hp] at hb; exact absurd hb (by decide)
  have hap : a ≠ p := fun e => hpa e.symm
  set σ := Tuple.sort (fes_cls s a p) with hσ
  have hca : fes_cls s a p a = 0 := by unfold fes_cls; rw [ite_eq_left rfl]
  have hcp : fes_cls s a p p = 1 := by unfold fes_cls; rw [ite_eq_right hpa, ite_eq_left rfl]
  have hcq : fes_cls s a p q = 2 := by unfold fes_cls; rw [ite_eq_right hqa, ite_eq_right hqp, ite_eq_left hq]
  have hcp' : fes_cls s a p p' = 3 := by
    unfold fes_cls; rw [ite_eq_right hp'a, ite_eq_right (Ne.symm hpp'), ite_eq_right (by rw [hp']; decide)]
  have hcb : fes_cls s a p b = 3 := by
    unfold fes_cls; rw [ite_eq_right (Ne.symm hab), ite_eq_right hbp, ite_eq_right (by rw [hb]; decide)]
  have hcls := fes_cls_cases s a p hap
  -- the robots on `0` and `3` other than `a`, `p` never move: no gathering
  by_cases hF2 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .fwd
  · -- shuttle
    refine fes_run axes hm hs ho alg hn3 st hk σ (fes_G s a p) ?_ ?_ ?_
    · intro j
      show fes_G s a p j 0 = s j
      unfold fes_G
      by_cases hja : j = a
      · rw [ite_eq_left hja, ite_eq_left rfl, hja, ha]
      by_cases hjp : j = p
      · rw [ite_eq_right hja, ite_eq_left hjp, ite_eq_left rfl, hjp, hp]
      rw [ite_eq_right hja, ite_eq_right hjp]
      by_cases hj1 : s j = 1
      · rw [ite_eq_left hj1, hj1]; rfl
      · rw [ite_eq_right hj1]
    · intro t
      set r := σ ⟨t % alg.robots, Nat.mod_lt _ hk⟩ with hr
      obtain ⟨-, -, hHr⟩ := fes_idx hk (fes_cls s a p) t r
      set c := fes_F (fes_G s a p) σ t with hc
      have hlo : ∀ l, fes_cls s a p l < fes_cls s a p r → fes_H σ t l = t / alg.robots + 1 :=
        fun l => (fes_idx hk (fes_cls s a p) t l).1
      have hhi : ∀ l, fes_cls s a p r < fes_cls s a p l → fes_H σ t l = t / alg.robots :=
        fun l => (fes_idx hk (fes_cls s a p) t l).2.1
      have cA : ∀ h, h ≠ 0 → fes_G s a p a h = fes_Y h := fun h hh => by
        unfold fes_G; rw [ite_eq_left rfl, ite_eq_right hh]
      have cP : ∀ h, h ≠ 0 → fes_G s a p p h = fes_Y (h + 1) := fun h hh => by
        unfold fes_G; rw [ite_eq_right hpa, ite_eq_left rfl, ite_eq_right hh]
      have cQ : ∀ l, l ≠ a → l ≠ p → s l = 1 → c l = fes_Y (fes_H σ t l) := fun l h1 h2 h3 => by
        show fes_G s a p l _ = _
        unfold fes_G; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      have cR : ∀ l, l ≠ a → l ≠ p → s l ≠ 1 → c l = s l := fun l h1 h2 h3 => by
        show fes_G s a p l _ = _
        unfold fes_G; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
      have cp' : c p' = 0 := by rw [cR p' hp'a (Ne.symm hpp') (by rw [hp']; decide), hp']
      have cb : c b = 3 := by rw [cR b (Ne.symm hab) hbp (by rw [hb]; decide), hb]
      have hY4 : ∀ h, fes_Y h ≠ 4 := fun h => by
        rcases fes_Y_cases h with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> decide
      have hne4 : ∀ l, c l ≠ 4 := by
        intro l
        show fes_G s a p l _ ≠ 4
        unfold fes_G
        split_ifs
        · decide
        · exact hY4 _
        · decide
        · exact hY4 _
        · exact hY4 _
        · rcases hall l with e | e | e <;> rw [e] <;> decide
      -- full occupancy from robots on `1` and `2`
      have full : ∀ x y : Fin alg.robots, ∀ h : ℕ, c x = fes_Y h → c y = fes_Y (h + 1) →
          fes_Full c := by
        intro x y h hx hy
        refine ⟨hne4, fun u hu => ?_⟩
        have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by revert u; decide
        rcases this with rfl | rfl | rfl | rfl
        · exact ⟨p', cp'⟩
        · rcases fes_Y_cases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨x, hx.trans e1⟩
          · exact ⟨y, hy.trans e2⟩
        · rcases fes_Y_cases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨y, hy.trans e2⟩
          · exact ⟨x, hx.trans e1⟩
        · exact ⟨b, cb⟩
      have hcr : c r = fes_G s a p r (fes_H σ t r) := rfl
      rcases hcls r with ⟨hra, -⟩ | ⟨hrp, -⟩ | ⟨hra, hrp, hr1, hcr2⟩ | ⟨hra, hrp, hr1, hcr3⟩
      · -- `a`
        have hhi' : ∀ l, l ≠ a → fes_H σ t l = t / alg.robots := fun l hl => hhi l (by
          rw [hra, hca]; rcases hcls l with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩
          · exact absurd e hl
          all_goals omega)
        have hHa : fes_H σ t a = t / alg.robots := hra ▸ hHr
        rw [hHr, hra]
        rw [hra] at hcr
        by_cases hm0 : t / alg.robots = 0
        · -- the start: tower view
          have cs : ∀ l, c l = s l := by
            intro l
            show fes_G s a p l (fes_H σ t l) = s l
            by_cases hla : l = a
            · rw [hla, hHa, hm0]; unfold fes_G; rw [ite_eq_left rfl, ite_eq_left rfl, ha]
            rw [hhi' l hla, hm0]
            unfold fes_G
            rw [ite_eq_right hla]
            by_cases hlp : l = p
            · rw [ite_eq_left hlp, ite_eq_left rfl, hlp, hp]
            rw [ite_eq_right hlp]
            by_cases hl1 : s l = 1
            · rw [ite_eq_left hl1, hl1]; rfl
            · rw [ite_eq_right hl1]
          rw [hm0, zero_add, cA 1 one_ne_zero, show fes_Y 1 = 2 by decide]
          exact fes_tower alg c a (fun l => by rw [cs]; exact hall l)
            (by rintro u (rfl | rfl | rfl)
                · exact ⟨p, by rw [cs, hp]⟩
                · exact ⟨q, by rw [cs, hq]⟩
                · exact ⟨a, by rw [cs, ha]⟩)
            (by rw [cs, ha]) h3
        · have hxa : c a = fes_Y (t / alg.robots) := by
            rw [hcr, hHa]; exact cA _ hm0
          have hxp : c p = fes_Y (t / alg.robots + 1) := by
            show fes_G s a p p _ = _; rw [hhi' p hpa]; exact cP _ hm0
          rw [cA _ (Nat.succ_ne_zero _), fes_Y_succ, ← hxa]
          exact (fes_inner alg c a (full a p _ hxa hxp)
            (by rw [hxa]; rcases fes_Y_cases (t / alg.robots) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
              simp)).2 hF2
      · -- `p`
        have hHp : fes_H σ t p = t / alg.robots := hrp ▸ hHr
        have hHa : fes_H σ t a = t / alg.robots + 1 := hlo a (by rw [hrp, hca, hcp]; omega)
        have hHq : fes_H σ t q = t / alg.robots := hhi q (by rw [hrp, hcq, hcp]; omega)
        have hxa : c a = fes_Y (t / alg.robots + 1) := by
          show fes_G s a p a _ = _; rw [hHa]; exact cA _ (Nat.succ_ne_zero _)
        have hxq : c q = fes_Y (t / alg.robots) := by rw [cQ q hqa hqp hq, hHq]
        rw [hrp, hHp, cP _ (Nat.succ_ne_zero _)]
        by_cases hm0 : t / alg.robots = 0
        · have hx0 : c p = 0 := by
            show fes_G s a p p _ = 0
            rw [hHp, hm0]; unfold fes_G; rw [ite_eq_right hpa, ite_eq_left rfl, ite_eq_left rfl]
          rw [hm0, show fes_Y (0 + 1 + 1) = 1 by decide]
          rw [hm0] at hxq hxa
          exact fes_endIn alg c p (full q a 0 hxq hxa) hx0 hF1
        · have hxp : c p = fes_Y (t / alg.robots + 1) := by
            show fes_G s a p p _ = _; rw [hHp]; exact cP _ hm0
          rw [fes_Y_succ, ← hxp]
          exact (fes_inner alg c p (full q p _ hxq hxp)
            (by rw [hxp]; rcases fes_Y_cases (t / alg.robots + 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
              rw [e] <;> simp)).2 hF2
      · -- a robot on `1`
        have hHa : fes_H σ t a = t / alg.robots + 1 := hlo a (by rw [hca, hcr2]; omega)
        have hHp : fes_H σ t p = t / alg.robots + 1 := hlo p (by rw [hcp, hcr2]; omega)
        have hxa : c a = fes_Y (t / alg.robots + 1) := by
          show fes_G s a p a _ = _; rw [hHa]; exact cA _ (Nat.succ_ne_zero _)
        have hxp : c p = fes_Y (t / alg.robots) := by
          show fes_G s a p p _ = _; rw [hHp, cP _ (Nat.succ_ne_zero _), fes_Y_two]
        have hxr : c r = fes_Y (t / alg.robots) := by rw [cQ r hra hrp hr1, hHr]
        have hG : fes_G s a p r (t / alg.robots + 1) = fes_Y (t / alg.robots + 1) := by
          unfold fes_G; rw [ite_eq_right hra, ite_eq_right hrp, ite_eq_left hr1]
        rw [hHr, hG, fes_Y_succ, ← hxr]
        exact (fes_inner alg c r (full p a _ hxp hxa)
          (by rw [hxr]; rcases fes_Y_cases (t / alg.robots) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
            simp)).2 hF2
      · -- the robots that stay on `0` and `3`
        have hHa : fes_H σ t a = t / alg.robots + 1 := hlo a (by rw [hca, hcr3]; omega)
        have hHp : fes_H σ t p = t / alg.robots + 1 := hlo p (by rw [hcp, hcr3]; omega)
        have hxa : c a = fes_Y (t / alg.robots + 1) := by
          show fes_G s a p a _ = _; rw [hHa]; exact cA _ (Nat.succ_ne_zero _)
        have hxp : c p = fes_Y (t / alg.robots) := by
          show fes_G s a p p _ = _; rw [hHp, cP _ (Nat.succ_ne_zero _), fes_Y_two]
        have hxr : c r = s r := cR r hra hrp hr1
        have hG : fes_G s a p r (fes_H σ t r + 1) = s r := by
          unfold fes_G; rw [ite_eq_right hra, ite_eq_right hrp, ite_eq_right hr1]
        rw [hG, ← hxr]
        exact fes_endStay alg c r (full p a _ hxp hxa)
          (by rw [hxr]; rcases hall r with e | e | e
              · exact Or.inl e
              · exact absurd e hr1
              · exact Or.inr e) hE
    · intro t hg
      have h1 := hg p' b
      have e1 : fes_F (fes_G s a p) σ t p' = s p' := by
        show fes_G s a p p' _ = _
        unfold fes_G; rw [ite_eq_right hp'a, ite_eq_right (Ne.symm hpp'), ite_eq_right (by rw [hp']; decide)]
      have e2 : fes_F (fes_G s a p) σ t b = s b := by
        show fes_G s a p b _ = _
        unfold fes_G; rw [ite_eq_right (Ne.symm hab), ite_eq_right hbp, ite_eq_right (by rw [hb]; decide)]
      rw [e1, e2, hp', hb] at h1
      exact absurd h1 (by decide)
  · -- freeze: `F2 = stay`
    have hF2s : alg.move 5 (fun z => if z = -2 then 0 else 1) = .stay := by
      cases h : alg.move 5 (fun z => if z = -2 then 0 else 1)
      · rfl
      · exact absurd h hF2
      · exact absurd h hB
    refine fes_run axes hm hs ho alg hn3 st hk σ (fes_G0 s a) ?_ ?_ ?_
    · intro j
      show fes_G0 s a j 0 = s j
      unfold fes_G0
      by_cases hja : j = a
      · rw [ite_eq_left hja, ite_eq_left rfl, hja, ha]
      · rw [ite_eq_right hja]
    · intro t
      set r := σ ⟨t % alg.robots, Nat.mod_lt _ hk⟩ with hr
      obtain ⟨-, -, hHr⟩ := fes_idx hk (fes_cls s a p) t r
      set c := fes_F (fes_G0 s a) σ t with hc
      have cR : ∀ l, l ≠ a → c l = s l := fun l h1 => by
        show fes_G0 s a l _ = _
        unfold fes_G0; rw [ite_eq_right h1]
      have hcr : c r = fes_G0 s a r (fes_H σ t r) := rfl
      by_cases hra : r = a
      · rw [hra] at hcr ⊢
        have hG : fes_G0 s a a (fes_H σ t a + 1) = 2 := by
          unfold fes_G0; rw [ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero _)]
        rw [hG]
        by_cases hm0 : fes_H σ t a = 0
        · have hxa : c a = 3 := by rw [hcr, hm0]; unfold fes_G0; rw [ite_eq_left rfl, ite_eq_left rfl]
          have cs : ∀ l, c l = s l := fun l => by
            by_cases hla : l = a
            · rw [hla, hxa, ha]
            · exact cR l hla
          exact fes_tower alg c a (fun l => by rw [cs]; exact hall l)
            (by rintro u (rfl | rfl | rfl)
                · exact ⟨p, by rw [cs, hp]⟩
                · exact ⟨q, by rw [cs, hq]⟩
                · exact ⟨a, by rw [cs, ha]⟩)
            hxa h3
        · have hxa : c a = 2 := by rw [hcr]; unfold fes_G0; rw [ite_eq_left rfl, ite_eq_right hm0]
          have hF : fes_Full c := by
            refine ⟨fun l => ?_, fun u hu => ?_⟩
            · by_cases hla : l = a
              · rw [hla, hxa]; decide
              · rw [cR l hla]; rcases hall l with e | e | e <;> rw [e] <;> decide
            · have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by revert u; decide
              rcases this with rfl | rfl | rfl | rfl
              · exact ⟨p, by rw [cR p hpa, hp]⟩
              · exact ⟨q, by rw [cR q hqa, hq]⟩
              · exact ⟨a, hxa⟩
              · exact ⟨b, by rw [cR b (Ne.symm hab), hb]⟩
          rw [← hxa]
          exact (fes_inner alg c a hF (Or.inr hxa)).1 hF2s
      · have hlo0 : fes_cls s a p a < fes_cls s a p r → fes_H σ t a = t / alg.robots + 1 :=
          (fes_idx hk (fes_cls s a p) t a).1
        have hHa : fes_H σ t a = t / alg.robots + 1 :=
          hlo0 (by
            rw [hca]; rcases hcls r with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩
            · exact absurd e hra
            all_goals omega)
        have hxa : c a = 2 := by
          show fes_G0 s a a _ = 2
          unfold fes_G0; rw [ite_eq_left rfl, hHa, ite_eq_right (Nat.succ_ne_zero _)]
        have hF : fes_Full c := by
          refine ⟨fun l => ?_, fun u hu => ?_⟩
          · by_cases hla : l = a
            · rw [hla, hxa]; decide
            · rw [cR l hla]; rcases hall l with e | e | e <;> rw [e] <;> decide
          · have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by revert u; decide
            rcases this with rfl | rfl | rfl | rfl
            · exact ⟨p, by rw [cR p hpa, hp]⟩
            · exact ⟨q, by rw [cR q hqa, hq]⟩
            · exact ⟨a, hxa⟩
            · exact ⟨b, by rw [cR b (Ne.symm hab), hb]⟩
        have hG : fes_G0 s a r (fes_H σ t r + 1) = s r := by unfold fes_G0; rw [ite_eq_right hra]
        rw [hG, ← cR r hra]
        rcases hall r with e | e | e
        · exact fes_endStay alg c r hF (Or.inl (by rw [cR r hra, e])) hE
        · exact (fes_inner alg c r hF (Or.inl (by rw [cR r hra, e]))).1 hF2s
        · exact fes_endStay alg c r hF (Or.inr (by rw [cR r hra, e])) hE
    · intro t hg
      have h1 := hg p b
      have e1 : fes_F (fes_G0 s a) σ t p = s p := by
        show fes_G0 s a p _ = _; unfold fes_G0; rw [ite_eq_right hpa]
      have e2 : fes_F (fes_G0 s a) σ t b = s b := by
        show fes_G0 s a b _ = _; unfold fes_G0; rw [ite_eq_right (Ne.symm hab)]
      rw [e1, e2, hp, hb] at h1
      exact absurd h1 (by decide)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
