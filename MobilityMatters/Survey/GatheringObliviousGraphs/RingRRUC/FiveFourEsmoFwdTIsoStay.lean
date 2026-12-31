module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SuccModEq
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay, inner robots step out, pair toward, isolated view stays

| Source | Lean | Status |
|---|---|---|
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6) | `fiveFour_esmoFwdT_isoStay` | PROVED (CONDITIONAL: the move hypotheses of this case) |

Piece of hub task #1472 (`RingRRUC.fiveFour_esmoFwdT`, itself a piece of #1397
`fiveFour_endStayMiddleOut`), under no multiplicity detection, the sequential scheduler and round
robin, for every team of at least five robots and arbitrary multiplicities.  Endpoints stay, inner
robots step out, pair robots may step onto the partner, and the isolated view `{0,2,3}` stays.

**The adversary.**  With the hole `y` and a direction `ε` (`g = ±1`), name the occupied nodes
`A = y + g`, `B = y + 2g`, `C = y + 3g`, `D = y + 4g`.  Five robots on four nodes put two robots
`u, u'` on one node; choose `ε` so that this node is `C` or `D` (`eft_pick`), and let `v` be a robot
on the other node of the pair `{C, D}`.  The fixed cyclic order (`exists_perm_monotone_rank`, by rank) lists the
robots of `B` first, then `u`, `v`, `u'`, then the others.  Each robot of `B` sees the hole at `-2`
in the frame `ε` and steps back to `A` (`h1`); afterwards the occupied nodes are exactly `A, C, D`:
the robots of `A` see the view `{0,2,3}` and stay (`hV`), a robot of `C` or `D` takes the frame in
which `hT` steps it onto the other pair node (`eft_move_flip`).  The sides of `u, v, u'` follow a
parity rule (`eftPh`): in every period each of them flips once, so at every time two of them stand
on different pair nodes (`eft_ph_occ`).  Three nodes stay occupied forever and the run never gathers.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The node `y + g i` of the direction `ε`. -/
def eftNd (ε : Bool) (y i : ZMod 5) : ZMod 5 := y + sign ε * i

/-- The pair node on side `s`: `C` when `s`, `D` otherwise. -/
def eftPn (ε : Bool) (y : ZMod 5) (s : Bool) : ZMod 5 :=
  if s then eftNd ε y 3 else eftNd ε y 4

/-- Where a robot goes: pair robots flip, the others stay. -/
def eftFlip (ε : Bool) (y x : ZMod 5) : ZMod 5 :=
  if x = eftNd ε y 3 then eftNd ε y 4 else if x = eftNd ε y 4 then eftNd ε y 3 else x

/-- The occupancy `{A, C, D}`. -/
def eftOcc (ε : Bool) (y x : ZMod 5) : Bool :=
  decide (x = eftNd ε y 1) || decide (x = eftNd ε y 3) || decide (x = eftNd ε y 4)

/-- For every direction `ε` and hole `y`, the `eftOcc ε y` view indicator seen from `A = eftNd ε y 1` in the frame `ε` is `1` exactly at the offsets `z ∈ {0, 2, 3}` and `0` elsewhere: `0` is `A` itself, `2` reaches `C = eftNd ε y 3`, and `3` reaches `D = eftNd ε y 4`. This is the `{0, 2, 3}` view of a robot at `A`. -/
private theorem eft_fV : ∀ (ε : Bool) (y z : ZMod 5),
    (if eftOcc ε y (eftNd ε y 1 + sign ε * z) = true then 1 else 0) =
      (if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 : ℕ) := by decide
/-- For every direction `ε` and hole `y`, the `eftOcc ε y` view indicator seen from `C = eftNd ε y 3` in the frame `ε` is `1` exactly at the offsets `z ∈ {0, 1, 3}` and `0` elsewhere: `0` is `C` itself, `1` reaches `D = eftNd ε y 4`, and `3` reaches `A = eftNd ε y 1`. -/
private theorem eft_fP3 : ∀ (ε : Bool) (y z : ZMod 5),
    (if eftOcc ε y (eftNd ε y 3 + sign ε * z) = true then 1 else 0) =
      (if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 : ℕ) := by decide
/-- For every direction `ε` and hole `y`, the `eftOcc ε y` view indicator seen from `C = eftNd ε y 3` in the frame `!ε` is `1` exactly at the offsets `z ∈ {0, 2, 4}` and `0` elsewhere: `0` is `C` itself, `2` reaches `A = eftNd ε y 1`, and `4` reaches `D = eftNd ε y 4`. -/
private theorem eft_fQ3 : ∀ (ε : Bool) (y z : ZMod 5),
    (if eftOcc ε y (eftNd ε y 3 + sign (!ε) * z) = true then 1 else 0) =
      (if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 : ℕ) := by decide
/-- For every direction `ε` and hole `y`, the `eftOcc ε y` view indicator seen from `D = eftNd ε y 4` in the frame `!ε` is `1` exactly at the offsets `z ∈ {0, 1, 3}` and `0` elsewhere: `0` is `D` itself, `1` reaches `C = eftNd ε y 3`, and `3` reaches `A = eftNd ε y 1`. -/
private theorem eft_fP4 : ∀ (ε : Bool) (y z : ZMod 5),
    (if eftOcc ε y (eftNd ε y 4 + sign (!ε) * z) = true then 1 else 0) =
      (if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 : ℕ) := by decide
/-- For every direction `ε` and hole `y`, the `eftOcc ε y` view indicator seen from `D = eftNd ε y 4` in the frame `ε` is `1` exactly at the offsets `z ∈ {0, 2, 4}` and `0` elsewhere: `0` is `D` itself, `2` reaches `A = eftNd ε y 1`, and `4` reaches `C = eftNd ε y 3`. -/
private theorem eft_fQ4 : ∀ (ε : Bool) (y z : ZMod 5),
    (if eftOcc ε y (eftNd ε y 4 + sign ε * z) = true then 1 else 0) =
      (if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 : ℕ) := by decide
/-- For every direction `ε` and hole `y`, the indicator of the node `eftNd ε y 2 + sign ε * z` differing from the hole `y` is `0` exactly at `z = -2`, where that node is `y` itself, and `1` at every other offset `z`. This distinguishes the hole from the other nodes in the view from `B = eftNd ε y 2` in the frame `ε`. -/
private theorem eft_fI : ∀ (ε : Bool) (y z : ZMod 5),
    (if decide (eftNd ε y 2 + sign ε * z ≠ y) = true then 1 else 0) =
      (if z = -2 then 0 else 1 : ℕ) := by decide

/-- For every direction `ε` and hole `y`, the `Move.stay` move from `A = eftNd ε y 1` in the frame `ε` lands on `A` itself, which is exactly `eftFlip ε y (eftNd ε y 1)`: the flip leaves the `A` node fixed. -/
private theorem eft_gV : ∀ (ε : Bool) (y : ZMod 5),
    eftNd ε y 1 + sign ε * (Move.stay.delta : ZMod 5) = eftFlip ε y (eftNd ε y 1) := by decide
/-- For every direction `ε` and hole `y`, the `Move.fwd` move from `C = eftNd ε y 3` in the frame `ε` lands on `D = eftNd ε y 4`, which is exactly `eftFlip ε y (eftNd ε y 3)`: the forward move flips the pair node `C` to `D`. -/
private theorem eft_gP3 : ∀ (ε : Bool) (y : ZMod 5),
    eftNd ε y 3 + sign ε * (Move.fwd.delta : ZMod 5) = eftFlip ε y (eftNd ε y 3) := by decide
/-- For every direction `ε` and hole `y`, the `Move.bwd` move from `C = eftNd ε y 3` in the frame `!ε` lands on `D = eftNd ε y 4`, which is exactly `eftFlip ε y (eftNd ε y 3)`: the backward move in the opposite frame flips the pair node `C` to `D`. -/
private theorem eft_gQ3 : ∀ (ε : Bool) (y : ZMod 5),
    eftNd ε y 3 + sign (!ε) * (Move.bwd.delta : ZMod 5) = eftFlip ε y (eftNd ε y 3) := by decide
/-- For every direction `ε` and hole `y`, the `Move.fwd` move from `D = eftNd ε y 4` in the frame `!ε` lands on `C = eftNd ε y 3`, which is exactly `eftFlip ε y (eftNd ε y 4)`: the forward move in the opposite frame flips the pair node `D` to `C`. -/
private theorem eft_gP4 : ∀ (ε : Bool) (y : ZMod 5),
    eftNd ε y 4 + sign (!ε) * (Move.fwd.delta : ZMod 5) = eftFlip ε y (eftNd ε y 4) := by decide
/-- For every direction `ε` and hole `y`, the `Move.bwd` move from `D = eftNd ε y 4` in the frame `ε` lands on `C = eftNd ε y 3`, which is exactly `eftFlip ε y (eftNd ε y 4)`: the backward move flips the pair node `D` to `C`. -/
private theorem eft_gQ4 : ∀ (ε : Bool) (y : ZMod 5),
    eftNd ε y 4 + sign ε * (Move.bwd.delta : ZMod 5) = eftFlip ε y (eftNd ε y 4) := by decide
/-- For every direction `ε` and hole `y`, the `Move.bwd` move from `B = eftNd ε y 2` in the frame `ε` lands on `A = eftNd ε y 1`: the isolated robot at `B` steps back to `A`. -/
private theorem eft_gI : ∀ (ε : Bool) (y : ZMod 5),
    eftNd ε y 2 + sign ε * (Move.bwd.delta : ZMod 5) = eftNd ε y 1 := by decide

private theorem eft_flipN : ∀ (ε : Bool) (y : ZMod 5) (s : Bool),
    eftFlip ε y (eftPn ε y s) = eftPn ε y (!s) := by decide
private theorem eft_flip_in : ∀ (ε : Bool) (y x : ZMod 5),
    (x = eftNd ε y 1 ∨ x = eftNd ε y 3 ∨ x = eftNd ε y 4) →
    (eftFlip ε y x = eftNd ε y 1 ∨ eftFlip ε y x = eftNd ε y 3 ∨ eftFlip ε y x = eftNd ε y 4) := by
  decide
private theorem eft_flip1 : ∀ (ε : Bool) (y : ZMod 5), eftFlip ε y (eftNd ε y 1) = eftNd ε y 1 := by
  decide
private theorem eft_in3 : ∀ (ε : Bool) (y x : ZMod 5), x ≠ y → x ≠ eftNd ε y 2 →
    (x = eftNd ε y 1 ∨ x = eftNd ε y 3 ∨ x = eftNd ε y 4) := by decide
private theorem eft_pick : ∀ y x : ZMod 5, x ≠ y → ∃ ε s : Bool, x = eftPn ε y s := by decide
private theorem eft_pn_y : ∀ (ε : Bool) (y : ZMod 5) (s : Bool), eftPn ε y s ≠ y := by decide
private theorem eft_pn_ne : ∀ (ε : Bool) (y : ZMod 5) (s : Bool), eftPn ε y (!s) ≠ eftPn ε y s := by
  decide
private theorem eft_pn_2 : ∀ (ε : Bool) (y : ZMod 5) (s : Bool), eftPn ε y s ≠ eftNd ε y 2 := by
  decide
private theorem eft_pn_1 : ∀ (ε : Bool) (y : ZMod 5) (s : Bool), eftPn ε y s ≠ eftNd ε y 1 := by
  decide
private theorem eft_pt : ∀ (ε : Bool) (y : ZMod 5), eftPn ε y true = eftNd ε y 3 := by decide
private theorem eft_pf : ∀ (ε : Bool) (y : ZMod 5), eftPn ε y false = eftNd ε y 4 := by decide
private theorem eft_n1 : ∀ (ε : Bool) (y : ZMod 5), eftNd ε y 1 ≠ y := by decide
private theorem eft_d13 : ∀ (ε : Bool) (y : ZMod 5), eftNd ε y 1 ≠ eftNd ε y 3 := by decide

/-! ### Views and moves -/

private theorem eft_dest_of {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {j : Fin alg.robots}
    {o : Bool} {f : ZMod 5 → ℕ} {mv : Move} (hv : view .none c (c j) o = f)
    (hm : alg.move 5 f = mv) : dest .none alg c o j = c j + sign o * mv.delta := by
  simp only [dest, hv, hm]

/-- In a configuration occupying exactly `A, C, D`, every robot has a frame in which it goes to
`eftFlip` of its node. -/
private theorem eft_move_flip (alg : RingProgram)
    (hT : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (ε : Bool) (y : ZMod 5) (c : Fin alg.robots → ZMod 5)
    (hin : ∀ i, c i = eftNd ε y 1 ∨ c i = eftNd ε y 3 ∨ c i = eftNd ε y 4)
    (h1 : ∃ i, c i = eftNd ε y 1) (h3 : ∃ i, c i = eftNd ε y 3) (h4 : ∃ i, c i = eftNd ε y 4)
    (j : Fin alg.robots) : ∃ o, dest .none alg c o j = eftFlip ε y (c j) := by
  have hR : ∀ x, (∃ i, c i = x) ↔ eftOcc ε y x = true := by
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      rcases hin i with h | h | h <;> simp [eftOcc, h]
    · intro hx
      simp only [eftOcc, Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with (rfl | rfl) | rfl
      · exact h1
      · exact h3
      · exact h4
  have fin : ∀ (x0 : ZMod 5) (o : Bool) (f : ZMod 5 → ℕ) (mv : Move), c j = x0 →
      (∀ z, (if eftOcc ε y (x0 + sign o * z) = true then 1 else 0) = f z) → alg.move 5 f = mv →
      x0 + sign o * mv.delta = eftFlip ε y x0 → ∃ o, dest .none alg c o j = eftFlip ε y (c j) := by
    intro x0 o f mv hx hf hm hd
    refine ⟨o, ?_⟩
    have hv : view .none c (c j) o = f := by
      rw [view_eq_ite_of_bool c (eftOcc ε y) hR (c j) o, hx]
      exact funext hf
    rw [eft_dest_of hv hm, hx, hd]
  rcases hin j with h | h | h
  · exact fin _ ε _ _ h (eft_fV ε y) hV (eft_gV ε y)
  · rcases hT with hP | hQ
    · exact fin _ ε _ _ h (eft_fP3 ε y) hP (eft_gP3 ε y)
    · exact fin _ (!ε) _ _ h (eft_fQ3 ε y) hQ (eft_gQ3 ε y)
  · rcases hT with hP | hQ
    · exact fin _ (!ε) _ _ h (eft_fP4 ε y) hP (eft_gP4 ε y)
    · exact fin _ ε _ _ h (eft_fQ4 ε y) hQ (eft_gQ4 ε y)

/-! ### The sides of the three tracked pair robots -/

/-- Before the activation at position `p` of a period: `u` and `u'` start the period on side `s`,
`v` on side `!s`, and each of them has flipped once if its position is before `p`. -/
def eftPh {k : ℕ} (ε : Bool) (y : ZMod 5) (u v u' : Fin k) (pu pv pu' p : ℕ)
    (c : Fin k → ZMod 5) : Prop :=
  ∃ s : Bool, c u = eftPn ε y (Bool.xor s (decide (pu < p))) ∧
    c v = eftPn ε y (Bool.xor (!s) (decide (pv < p))) ∧
    c u' = eftPn ε y (Bool.xor s (decide (pu' < p)))

private theorem eft_track {k : ℕ} (ε : Bool) (y : ZMod 5) (π : Equiv.Perm (Fin k)) (p : ℕ)
    (hp : p < k) (c : Fin k → ZMod 5) (x : Fin k) (px : ℕ) (hx : (π.symm x).val = px) (b : Bool)
    (h : c x = eftPn ε y (Bool.xor b (decide (px < p)))) :
    Function.update c (π ⟨p, hp⟩) (eftFlip ε y (c (π ⟨p, hp⟩))) x =
      eftPn ε y (Bool.xor (if p + 1 < k then b else !b)
        (decide (px < (if p + 1 < k then p + 1 else 0)))) := by
  by_cases hxp : x = π ⟨p, hp⟩
  · have hpx : px = p := by
      rw [← hx, hxp, Equiv.symm_apply_apply]
    rw [hxp, Function.update_self, ← hxp, h, eft_flipN, hpx]
    congr 1
    split_ifs <;> cases b <;> simp
  · have hpx : px ≠ p := by
      intro e
      apply hxp
      rw [← Equiv.apply_symm_apply π x]
      congr 1
      exact Fin.ext (hx.trans e)
    have hxk : px < k := hx ▸ (π.symm x).isLt
    rw [Function.update_of_ne hxp, h]
    congr 1
    split_ifs with hk1
    · rw [decide_eq_decide.mpr (show px < p ↔ px < p + 1 by omega)]
    · rw [decide_eq_true (show px < p by omega), decide_eq_false (show ¬ px < 0 by omega)]
      cases b <;> rfl

private theorem eft_ph_step {k : ℕ} (ε : Bool) (y : ZMod 5) (π : Equiv.Perm (Fin k))
    (u v u' : Fin k) (pu pv pu' : ℕ) (hu : (π.symm u).val = pu) (hv : (π.symm v).val = pv)
    (hu' : (π.symm u').val = pu') (p : ℕ) (hp : p < k) (c : Fin k → ZMod 5)
    (h : eftPh ε y u v u' pu pv pu' p c) :
    eftPh ε y u v u' pu pv pu' (if p + 1 < k then p + 1 else 0)
      (Function.update c (π ⟨p, hp⟩) (eftFlip ε y (c (π ⟨p, hp⟩)))) := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨if p + 1 < k then s else !s, eft_track ε y π p hp c u pu hu s h1, ?_,
    eft_track ε y π p hp c u' pu' hu' s h3⟩
  rw [eft_track ε y π p hp c v pv hv (!s) h2]
  split_ifs <;> simp

private theorem eft_ph_occ {k : ℕ} {ε : Bool} {y : ZMod 5} {u v u' : Fin k} {pu pv pu' p : ℕ}
    {c : Fin k → ZMod 5} (h12 : pu < pv) (h23 : pv < pu')
    (h : eftPh ε y u v u' pu pv pu' p c) :
    (∃ i, c i = eftNd ε y 3) ∧ (∃ i, c i = eftNd ε y 4) := by
  obtain ⟨s, h1, h2, h3⟩ := h
  have key : ∃ i i' b, c i = eftPn ε y b ∧ c i' = eftPn ε y (!b) := by
    by_cases a1 : pu < p
    · by_cases a2 : pv < p
      · refine ⟨u, v, !s, ?_, ?_⟩
        · rw [h1, decide_eq_true a1]; cases s <;> rfl
        · rw [h2, decide_eq_true a2]; cases s <;> rfl
      · refine ⟨u', u, s, ?_, ?_⟩
        · rw [h3, decide_eq_false (by omega)]; cases s <;> rfl
        · rw [h1, decide_eq_true a1]; cases s <;> rfl
    · refine ⟨u, v, s, ?_, ?_⟩
      · rw [h1, decide_eq_false a1]; cases s <;> rfl
      · rw [h2, decide_eq_false (by omega)]; cases s <;> rfl
  obtain ⟨i, i', b, hi, hi'⟩ := key
  cases b
  · rw [Bool.not_false, eft_pt] at hi'
    rw [eft_pf] at hi
    exact ⟨⟨i', hi'⟩, ⟨i, hi⟩⟩
  · rw [Bool.not_true, eft_pf] at hi'
    rw [eft_pt] at hi
    exact ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩

/-! ### The cyclic order and the invariant -/

private theorem eft_succ_mod_eq {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (t + 1) % k = if t % k + 1 < k then t % k + 1 else 0 := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.succ_mod_eq_ite hk t

/-- **The core**: a cyclic order and a set of configurations that holds at the start, that every
activation can keep with some orientation, and that contains no gathered configuration. -/
private theorem eft_core (alg : RingProgram) (hk : 5 ≤ alg.robots)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hT : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (S : Fin alg.robots → ZMod 5) (y : ZMod 5) (hy : ∀ j, S j ≠ y)
    (hcov : ∀ x, x ≠ y → ∃ j, S j = x) :
    ∃ (π : Equiv.Perm (Fin alg.robots)) (I : ℕ → (Fin alg.robots → ZMod 5) → Prop),
      I 0 S ∧ (∀ t (ht : t % alg.robots < alg.robots) c, I t c → ∃ o, I (t + 1)
        (Function.update c (π ⟨t % alg.robots, ht⟩)
          (dest .none alg c o (π ⟨t % alg.robots, ht⟩)))) ∧
      ∀ t c, I t c → ¬ Gathered c := by
  classical
  have hk0 : 0 < alg.robots := by omega
  -- two robots share a node (five robots, four occupied nodes)
  obtain ⟨i, -, j, -, hij, hijeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin alg.robots))) (t := Finset.univ.erase y) (f := S)
    (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
        ZMod.card, Fintype.card_fin]
      omega)
    (by
      intro a _
      exact Finset.mem_erase.mpr ⟨hy a, Finset.mem_univ _⟩)
  obtain ⟨ε, s0, hs0⟩ := eft_pick y (S i) (hy i)
  have hj : S j = eftPn ε y s0 := hijeq ▸ hs0
  obtain ⟨v, hv⟩ := hcov (eftPn ε y (!s0)) (eft_pn_y ε y _)
  obtain ⟨e1, he1⟩ := hcov (eftNd ε y 1) (eft_n1 ε y)
  have hvi : v ≠ i := by
    rintro rfl
    exact eft_pn_ne ε y s0 (hv.symm.trans hs0)
  have hvj : v ≠ j := by
    rintro rfl
    exact eft_pn_ne ε y s0 (hv.symm.trans hj)
  -- the rank: the robots of `B`, then `u = i`, `v`, `u' = j`, then the others
  let r : Fin alg.robots → ℕ := fun x =>
    if S x = eftNd ε y 2 then 0 else if x = i then 1 else if x = v then 2 else if x = j then 3
    else 4
  obtain ⟨π, hmono⟩ := exists_perm_monotone_rank hk0 r
  have ri : r i = 1 := by simp [r, hs0, eft_pn_2]
  have rv : r v = 2 := by simp [r, hv, eft_pn_2, hvi]
  have rj : r j = 3 := by simp [r, hj, eft_pn_2, Ne.symm hij, Ne.symm hvj]
  have rB : ∀ x, S x = eftNd ε y 2 → r x = 0 := by
    intro x hx
    simp [r, hx]
  have rle : ∀ x, r x ≤ 1 → x ≠ i → S x = eftNd ε y 2 := by
    intro x hx hxi
    by_contra hne
    simp only [r, ite_eq_right hne, ite_eq_right hxi] at hx
    split_ifs at hx <;> omega
  have mono : ∀ a b : Fin alg.robots, (π.symm a).val ≤ (π.symm b).val → r a ≤ r b := by
    intro a b hab
    have h' := hmono (show π.symm a ≤ π.symm b from Fin.le_def.mpr hab)
    simpa only [Equiv.apply_symm_apply] using h'
  obtain ⟨pu, hpu⟩ : ∃ p, (π.symm i).val = p := ⟨_, rfl⟩
  obtain ⟨pv, hpv⟩ : ∃ p, (π.symm v).val = p := ⟨_, rfl⟩
  obtain ⟨pj, hpj⟩ : ∃ p, (π.symm j).val = p := ⟨_, rfl⟩
  have hpuk : pu < alg.robots := hpu ▸ (π.symm i).isLt
  have F1 : ∀ x, (π.symm x).val < pu → S x = eftNd ε y 2 := by
    intro x hx
    apply rle
    · rw [← ri]
      exact mono x i (by omega)
    · rintro rfl
      omega
  have F2 : ∀ x, S x = eftNd ε y 2 → (π.symm x).val < pu := by
    intro x hx
    by_contra hc
    have h' := mono i x (by omega)
    rw [ri, rB x hx] at h'
    omega
  have P12 : pu < pv := by
    by_contra hc
    have h' := mono v i (by omega)
    rw [ri, rv] at h'
    omega
  have P23 : pv < pj := by
    by_contra hc
    have h' := mono j v (by omega)
    rw [rv, rj] at h'
    omega
  refine ⟨π, fun t c => (t ≤ pu ∧ ∀ x, c x = if (π.symm x).val < t then eftNd ε y 1 else S x) ∨
      (pu ≤ t ∧ (∀ x, c x = eftNd ε y 1 ∨ c x = eftNd ε y 3 ∨ c x = eftNd ε y 4) ∧
        c e1 = eftNd ε y 1 ∧ eftPh ε y i v j pu pv pj (t % alg.robots) c),
      Or.inl ⟨Nat.zero_le _, fun x => by simp⟩, ?_, ?_⟩
  · intro t ht c hc
    have hcase : (t < pu ∧ ∀ x, c x = if (π.symm x).val < t then eftNd ε y 1 else S x) ∨
        (pu ≤ t ∧ (∀ x, c x = eftNd ε y 1 ∨ c x = eftNd ε y 3 ∨ c x = eftNd ε y 4) ∧
          c e1 = eftNd ε y 1 ∧ eftPh ε y i v j pu pv pj (t % alg.robots) c) := by
      rcases hc with ⟨hle, hI⟩ | h2
      · rcases Nat.lt_or_ge t pu with hlt | hge
        · exact Or.inl ⟨hlt, hI⟩
        · have heq : t = pu := le_antisymm hle hge
          refine Or.inr ⟨hge, ?_, ?_, ?_⟩
          · intro x
            rw [hI x]
            split_ifs with hx
            · exact Or.inl rfl
            · exact eft_in3 ε y (S x) (hy x) (fun e => hx (by have := F2 x e; omega))
          · rw [hI e1]
            split_ifs
            · rfl
            · exact he1
          · rw [Nat.mod_eq_of_lt (by omega : t < alg.robots)]
            refine ⟨s0, ?_, ?_, ?_⟩
            · rw [hI i, hpu, ite_eq_right (by omega), hs0, decide_eq_false (by omega)]
              cases s0 <;> rfl
            · rw [hI v, hpv, ite_eq_right (by omega), hv, decide_eq_false (by omega)]
              cases s0 <;> rfl
            · rw [hI j, hpj, ite_eq_right (by omega), hj, decide_eq_false (by omega)]
              cases s0 <;> rfl
      · exact Or.inr h2
    rcases hcase with ⟨hlt, hI⟩ | ⟨hge, hin, hce, hph⟩
    · -- a robot of `B` steps back to `A`
      have hmod : t % alg.robots = t := Nat.mod_eq_of_lt (by omega)
      obtain ⟨jj, hjj⟩ : ∃ jj, π ⟨t % alg.robots, ht⟩ = jj := ⟨_, rfl⟩
      rw [hjj]
      have hjpos : (π.symm jj).val = t := by
        rw [← hjj, Equiv.symm_apply_apply]
        exact hmod
      have hjB : S jj = eftNd ε y 2 := F1 jj (by omega)
      have hcj : c jj = S jj := by rw [hI jj, ite_eq_right (by omega)]
      have hR : ∀ x, (∃ i, c i = x) ↔ (fun x => decide (x ≠ y)) x = true := by
        intro x
        simp only [decide_eq_true_iff]
        constructor
        · rintro ⟨i0, rfl⟩
          rw [hI i0]
          split_ifs
          · exact eft_n1 ε y
          · exact hy i0
        · intro hx
          obtain ⟨i0, hi0⟩ := hcov x hx
          by_cases hlt' : (π.symm i0).val < t
          · refine ⟨jj, ?_⟩
            rw [hcj, hjB, ← hi0, F1 i0 (by omega)]
          · exact ⟨i0, by rw [hI i0, ite_eq_right hlt', hi0]⟩
      have hview : view .none c (c jj) ε = (fun z => if z = -2 then 0 else 1) := by
        rw [view_eq_ite_of_bool c (fun x => decide (x ≠ y)) hR, hcj, hjB]
        exact funext (eft_fI ε y)
      have hdest : dest .none alg c ε jj = eftNd ε y 1 := by
        rw [eft_dest_of hview h1, hcj, hjB, eft_gI]
      refine ⟨ε, Or.inl ⟨by omega, fun x => ?_⟩⟩
      rw [hdest]
      by_cases hx : x = jj
      · rw [hx, Function.update_self, ite_eq_left (by omega)]
      · rw [Function.update_of_ne hx, hI x]
        have hne : (π.symm x).val ≠ t := by
          intro e
          apply hx
          rw [← hjj, ← Equiv.apply_symm_apply π x]
          congr 1
          exact Fin.ext (e.trans hmod.symm)
        by_cases hlt' : (π.symm x).val < t
        · rw [ite_eq_left hlt', ite_eq_left (by omega)]
        · rw [ite_eq_right hlt', ite_eq_right (by omega)]
    · -- the three-node configuration: pair robots flip, the others stay
      obtain ⟨o, hmv⟩ := eft_move_flip alg hT hV ε y c hin ⟨e1, hce⟩
        (eft_ph_occ P12 P23 hph).1 (eft_ph_occ P12 P23 hph).2 (π ⟨t % alg.robots, ht⟩)
      refine ⟨o, Or.inr ⟨by omega, ?_, ?_, ?_⟩⟩
      · intro x
        rw [hmv]
        by_cases hx : x = π ⟨t % alg.robots, ht⟩
        · rw [hx, Function.update_self]
          exact eft_flip_in ε y _ (hin _)
        · rw [Function.update_of_ne hx]
          exact hin x
      · rw [hmv]
        by_cases he : e1 = π ⟨t % alg.robots, ht⟩
        · rw [he, Function.update_self, ← he, hce, eft_flip1]
        · rw [Function.update_of_ne he, hce]
      · rw [hmv, eft_succ_mod_eq hk0 t]
        exact eft_ph_step ε y π i v j pu pv pj hpu hpv hpj (t % alg.robots) ht c hph
  · intro t c hc hg
    rcases hc with ⟨hle, hI⟩ | ⟨_, _, hce, hph⟩
    · have ce1 : c e1 = eftNd ε y 1 := by
        rw [hI e1]
        split_ifs
        · rfl
        · exact he1
      have ci : c i = S i := by rw [hI i, hpu, ite_eq_right (by omega)]
      have := hg e1 i
      rw [ce1, ci, hs0] at this
      exact eft_pn_1 ε y s0 this.symm
    · obtain ⟨i0, hi0⟩ := (eft_ph_occ P12 P23 hph).1
      have := hg e1 i0
      rw [hce, hi0] at this
      exact eft_d13 ε y this

/-- Endpoints stay, inner robots step out, pair robots may step onto the partner, and the isolated view `{0,2,3}` stays. -/
theorem fiveFour_esmoFwdT_isoStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd)
    (h2 : alg.move w.n (fun z => if z = 2 then 0 else 1) = .fwd)
    (hS : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hT : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd))
    (hV : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn, st⟩
  change n = 5 at h5
  subst n
  have hk0 : 0 < alg.robots := by omega
  have hc' : ∃ y : ZMod 5, (∀ j, st alg.robots j ≠ y) ∧
      ∀ x, x ≠ y → ∃ j, st alg.robots j = x := hc
  obtain ⟨y, hy, hcov⟩ := hc'
  obtain ⟨π, I, hI0, hstep, hng2⟩ := eft_core alg hk h1 hT hV (st alg.robots) y hy hcov
  let idx : ℕ → Fin alg.robots := fun t => π ⟨t % alg.robots, Nat.mod_lt t hk0⟩
  have step : ∀ t (c : Fin alg.robots → ZMod 5), I t c →
      ∃ o, I (t + 1) (Function.update c (idx t) (dest .none alg c o (idx t))) :=
    fun t c h => hstep t (Nat.mod_lt t hk0) c h
  let orient : ℕ → (Fin alg.robots → ZMod 5) → Bool := fun t c =>
    if h : I t c then Classical.choose (step t c h) else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (st alg.robots) (fun t c =>
      Function.update c (idx t) (dest .none alg c (orient t c) (idx t)))
  have hpos (t : ℕ) : pos (t + 1) = Function.update (pos t) (idx t)
      (dest .none alg (pos t) (orient t (pos t)) (idx t)) := rfl
  have hinv : ∀ t, I t (pos t) := by
    intro t
    induction t with
    | zero => exact hI0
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
    intro x t
    refine ⟨alg.robots * t + (π.symm x).val, ?_, ?_⟩
    · have : t ≤ alg.robots * t := Nat.le_mul_of_pos_left t hk0
      omega
    · rw [hact]
      have he : (alg.robots * t + (π.symm x).val) % alg.robots = (π.symm x).val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (π.symm x).isLt]
      show x = π ⟨(alg.robots * t + (π.symm x).val) % alg.robots, _⟩
      have hf : (⟨(alg.robots * t + (π.symm x).val) % alg.robots, Nat.mod_lt _ hk0⟩ :
          Fin alg.robots) = π.symm x := Fin.ext he
      rw [hf, Equiv.apply_symm_apply]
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
  · exact not_gathers_of_forall (fun t => hng2 t _ (hinv t))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
