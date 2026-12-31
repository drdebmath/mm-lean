module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SuccModEq
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay, inner robots step out, I' bwd: pair robots never stay and one pair view steps onto the partner, and the isolated view `{0,2,3}` stays

| Source | Lean | Status |
|---|---|---|
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6) | `fiveFour_esmoBwdT_isoStay` | PROVED (CONDITIONAL: the move hypotheses of this case) |

Piece of hub task #1476 (`RingRRUC.fiveFour_esmoBwdT`, itself a piece of #1397
`fiveFour_endStayMiddleOut`), under no multiplicity detection, the sequential scheduler and round
robin, for every team of at least five robots and arbitrary multiplicities.  Endpoints stay, the
inner view `hole at -2` steps to the nearer endpoint, the other-orientation inner view `hole at 2`
steps to the other inner node; pair robots never stay and one pair view steps onto the partner, and
the isolated view `{0,2,3}` stays.

**The adversary** (the one of the proved sibling `fiveFour_esmoFwdT_isoStay`, which uses only
`h1`, `hT`, `hV`; `h2`, `h0` and `hS` are not needed).  With the hole `y` and a direction `ε`
(`g = ±1`), name the occupied nodes `A = y + g`, `B = y + 2g`, `C = y + 3g`, `D = y + 4g`.  Five
robots on four nodes put two robots `u, u'` on one node; choose `ε` so that this node is `C` or `D`
(`ebt_pick`), and let `v` be a robot on the other node of the pair `{C, D}`.  The fixed cyclic
order (`exists_perm_monotone_rank`, by rank) lists the robots of `B` first, then `u`, `v`, `u'`, then the others.
Each robot of `B` sees the hole at `-2` in the frame `ε` and steps back to `A` (`h1`); afterwards
the occupied nodes are exactly `A, C, D`: the robots of `A` see the view `{0,2,3}` and stay (`hV`),
a robot of `C` or `D` takes the frame in which `hT` steps it onto the other pair node
(`ebt_move_flip`).  The sides of `u, v, u'` follow a parity rule (`ebtPh`): in every period each of
them flips once, so at every time two of them stand on different pair nodes (`ebt_ph_occ`).  Three
nodes stay occupied forever and the run never gathers.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The node `y + g i` of the direction `ε`. -/
def ebtNd (ε : Bool) (y i : ZMod 5) : ZMod 5 := y + sign ε * i

/-- The pair node on side `s`: `C` when `s`, `D` otherwise. -/
def ebtPn (ε : Bool) (y : ZMod 5) (s : Bool) : ZMod 5 :=
  if s then ebtNd ε y 3 else ebtNd ε y 4

/-- Where a robot goes: pair robots flip, the others stay. -/
def ebtFlip (ε : Bool) (y x : ZMod 5) : ZMod 5 :=
  if x = ebtNd ε y 3 then ebtNd ε y 4 else if x = ebtNd ε y 4 then ebtNd ε y 3 else x

/-- The occupancy `{A, C, D}`. -/
def ebtOcc (ε : Bool) (y x : ZMod 5) : Bool :=
  decide (x = ebtNd ε y 1) || decide (x = ebtNd ε y 3) || decide (x = ebtNd ε y 4)

/-- For every direction `ε`, hole `y` and offset `z : ZMod 5`, the `ebtOcc ε y`-indicator at the node `ebtNd ε y 1 + sign ε * z` (the view from `A = ebtNd ε y 1` in frame `ε`) is `1` exactly for `z = 0, 2, 3`, i.e. exactly at `A`, `C` and `D`, and `0` elsewhere. There are no hypotheses. -/
private theorem ebt_fV : ∀ (ε : Bool) (y z : ZMod 5),
    (if ebtOcc ε y (ebtNd ε y 1 + sign ε * z) = true then 1 else 0) =
      (if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 : ℕ) := by decide
/-- For every direction `ε`, hole `y` and offset `z : ZMod 5`, the `ebtOcc ε y`-indicator at the node `ebtNd ε y 3 + sign ε * z` (the view from `C = ebtNd ε y 3` in frame `ε`) is `1` exactly for `z = 0, 1, 3`, i.e. exactly at `C`, `D` and `A`, and `0` elsewhere. There are no hypotheses. -/
private theorem ebt_fP3 : ∀ (ε : Bool) (y z : ZMod 5),
    (if ebtOcc ε y (ebtNd ε y 3 + sign ε * z) = true then 1 else 0) =
      (if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 : ℕ) := by decide
/-- For every direction `ε`, hole `y` and offset `z : ZMod 5`, the `ebtOcc ε y`-indicator at the node `ebtNd ε y 3 + sign (!ε) * z` (the view from `C = ebtNd ε y 3` in the flipped frame `!ε`) is `1` exactly for `z = 0, 2, 4`, i.e. exactly at `C`, `A` and `D`, and `0` elsewhere. There are no hypotheses. -/
private theorem ebt_fQ3 : ∀ (ε : Bool) (y z : ZMod 5),
    (if ebtOcc ε y (ebtNd ε y 3 + sign (!ε) * z) = true then 1 else 0) =
      (if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 : ℕ) := by decide
/-- For every direction `ε`, hole `y` and offset `z : ZMod 5`, the `ebtOcc ε y`-indicator at the node `ebtNd ε y 4 + sign (!ε) * z` (the view from `D = ebtNd ε y 4` in the flipped frame `!ε`) is `1` exactly for `z = 0, 1, 3`, i.e. exactly at `D`, `C` and `A`, and `0` elsewhere. There are no hypotheses. -/
private theorem ebt_fP4 : ∀ (ε : Bool) (y z : ZMod 5),
    (if ebtOcc ε y (ebtNd ε y 4 + sign (!ε) * z) = true then 1 else 0) =
      (if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 : ℕ) := by decide
/-- For every direction `ε`, hole `y` and offset `z : ZMod 5`, the `ebtOcc ε y`-indicator at the node `ebtNd ε y 4 + sign ε * z` (the view from `D = ebtNd ε y 4` in frame `ε`) is `1` exactly for `z = 0, 2, 4`, i.e. exactly at `D`, `A` and `C`, and `0` elsewhere. There are no hypotheses. -/
private theorem ebt_fQ4 : ∀ (ε : Bool) (y z : ZMod 5),
    (if ebtOcc ε y (ebtNd ε y 4 + sign ε * z) = true then 1 else 0) =
      (if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 : ℕ) := by decide
/-- For every direction `ε`, hole `y` and offset `z : ZMod 5`, the indicator of the node `ebtNd ε y 2 + sign ε * z` (the view from `B = ebtNd ε y 2` in frame `ε`) being different from the hole `y` is `0` exactly at `z = -2` (the offset of `y` from `B`) and `1` for every other `z`. There are no hypotheses. -/
private theorem ebt_fI : ∀ (ε : Bool) (y z : ZMod 5),
    (if decide (ebtNd ε y 2 + sign ε * z ≠ y) = true then 1 else 0) =
      (if z = -2 then 0 else 1 : ℕ) := by decide

/-- For every direction `ε` and hole `y`, stepping `Move.stay` from `A = ebtNd ε y 1` in frame `ε` lands on `ebtFlip ε y (ebtNd ε y 1)`, i.e. the endpoint `A` stays put. There are no hypotheses. -/
private theorem ebt_gV : ∀ (ε : Bool) (y : ZMod 5),
    ebtNd ε y 1 + sign ε * (Move.stay.delta : ZMod 5) = ebtFlip ε y (ebtNd ε y 1) := by decide
/-- For every direction `ε` and hole `y`, stepping `Move.fwd` from `C = ebtNd ε y 3` in frame `ε` lands on `ebtFlip ε y (ebtNd ε y 3)`, i.e. on the other pair node `D`. There are no hypotheses. -/
private theorem ebt_gP3 : ∀ (ε : Bool) (y : ZMod 5),
    ebtNd ε y 3 + sign ε * (Move.fwd.delta : ZMod 5) = ebtFlip ε y (ebtNd ε y 3) := by decide
/-- For every direction `ε` and hole `y`, stepping `Move.bwd` from `C = ebtNd ε y 3` in the flipped frame `!ε` lands on `ebtFlip ε y (ebtNd ε y 3)`, i.e. on the other pair node `D`. There are no hypotheses. -/
private theorem ebt_gQ3 : ∀ (ε : Bool) (y : ZMod 5),
    ebtNd ε y 3 + sign (!ε) * (Move.bwd.delta : ZMod 5) = ebtFlip ε y (ebtNd ε y 3) := by decide
/-- For every direction `ε` and hole `y`, stepping `Move.fwd` from `D = ebtNd ε y 4` in the flipped frame `!ε` lands on `ebtFlip ε y (ebtNd ε y 4)`, i.e. on the other pair node `C`. There are no hypotheses. -/
private theorem ebt_gP4 : ∀ (ε : Bool) (y : ZMod 5),
    ebtNd ε y 4 + sign (!ε) * (Move.fwd.delta : ZMod 5) = ebtFlip ε y (ebtNd ε y 4) := by decide
/-- For every direction `ε` and hole `y`, stepping `Move.bwd` from `D = ebtNd ε y 4` in frame `ε` lands on `ebtFlip ε y (ebtNd ε y 4)`, i.e. on the other pair node `C`. There are no hypotheses. -/
private theorem ebt_gQ4 : ∀ (ε : Bool) (y : ZMod 5),
    ebtNd ε y 4 + sign ε * (Move.bwd.delta : ZMod 5) = ebtFlip ε y (ebtNd ε y 4) := by decide
/-- For every direction `ε` and hole `y`, stepping `Move.bwd` from `B = ebtNd ε y 2` in frame `ε` lands on `ebtNd ε y 1`, i.e. one step back toward `A`. There are no hypotheses. -/
private theorem ebt_gI : ∀ (ε : Bool) (y : ZMod 5),
    ebtNd ε y 2 + sign ε * (Move.bwd.delta : ZMod 5) = ebtNd ε y 1 := by decide

private theorem ebt_flipN : ∀ (ε : Bool) (y : ZMod 5) (s : Bool),
    ebtFlip ε y (ebtPn ε y s) = ebtPn ε y (!s) := by decide
private theorem ebt_flip_in : ∀ (ε : Bool) (y x : ZMod 5),
    (x = ebtNd ε y 1 ∨ x = ebtNd ε y 3 ∨ x = ebtNd ε y 4) →
    (ebtFlip ε y x = ebtNd ε y 1 ∨ ebtFlip ε y x = ebtNd ε y 3 ∨ ebtFlip ε y x = ebtNd ε y 4) := by
  decide
private theorem ebt_flip1 : ∀ (ε : Bool) (y : ZMod 5), ebtFlip ε y (ebtNd ε y 1) = ebtNd ε y 1 := by
  decide
private theorem ebt_in3 : ∀ (ε : Bool) (y x : ZMod 5), x ≠ y → x ≠ ebtNd ε y 2 →
    (x = ebtNd ε y 1 ∨ x = ebtNd ε y 3 ∨ x = ebtNd ε y 4) := by decide
private theorem ebt_pick : ∀ y x : ZMod 5, x ≠ y → ∃ ε s : Bool, x = ebtPn ε y s := by decide
private theorem ebt_pn_y : ∀ (ε : Bool) (y : ZMod 5) (s : Bool), ebtPn ε y s ≠ y := by decide
private theorem ebt_pn_ne : ∀ (ε : Bool) (y : ZMod 5) (s : Bool), ebtPn ε y (!s) ≠ ebtPn ε y s := by
  decide
private theorem ebt_pn_2 : ∀ (ε : Bool) (y : ZMod 5) (s : Bool), ebtPn ε y s ≠ ebtNd ε y 2 := by
  decide
private theorem ebt_pn_1 : ∀ (ε : Bool) (y : ZMod 5) (s : Bool), ebtPn ε y s ≠ ebtNd ε y 1 := by
  decide
private theorem ebt_pt : ∀ (ε : Bool) (y : ZMod 5), ebtPn ε y true = ebtNd ε y 3 := by decide
private theorem ebt_pf : ∀ (ε : Bool) (y : ZMod 5), ebtPn ε y false = ebtNd ε y 4 := by decide
private theorem ebt_n1 : ∀ (ε : Bool) (y : ZMod 5), ebtNd ε y 1 ≠ y := by decide
private theorem ebt_d13 : ∀ (ε : Bool) (y : ZMod 5), ebtNd ε y 1 ≠ ebtNd ε y 3 := by decide

/-! ### Views and moves -/

private theorem ebt_dest_of {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {j : Fin alg.robots}
    {o : Bool} {f : ZMod 5 → ℕ} {mv : Move} (hv : view .none c (c j) o = f)
    (hm : alg.move 5 f = mv) : dest .none alg c o j = c j + sign o * mv.delta := by
  simp only [dest, hv, hm]

/-- In a configuration occupying exactly `A, C, D`, every robot has a frame in which it goes to
`ebtFlip` of its node. -/
private theorem ebt_move_flip (alg : RingProgram)
    (hT : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (ε : Bool) (y : ZMod 5) (c : Fin alg.robots → ZMod 5)
    (hin : ∀ i, c i = ebtNd ε y 1 ∨ c i = ebtNd ε y 3 ∨ c i = ebtNd ε y 4)
    (h1 : ∃ i, c i = ebtNd ε y 1) (h3 : ∃ i, c i = ebtNd ε y 3) (h4 : ∃ i, c i = ebtNd ε y 4)
    (j : Fin alg.robots) : ∃ o, dest .none alg c o j = ebtFlip ε y (c j) := by
  have hR : ∀ x, (∃ i, c i = x) ↔ ebtOcc ε y x = true := by
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      rcases hin i with h | h | h <;> simp [ebtOcc, h]
    · intro hx
      simp only [ebtOcc, Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with (rfl | rfl) | rfl
      · exact h1
      · exact h3
      · exact h4
  have fin : ∀ (x0 : ZMod 5) (o : Bool) (f : ZMod 5 → ℕ) (mv : Move), c j = x0 →
      (∀ z, (if ebtOcc ε y (x0 + sign o * z) = true then 1 else 0) = f z) → alg.move 5 f = mv →
      x0 + sign o * mv.delta = ebtFlip ε y x0 → ∃ o, dest .none alg c o j = ebtFlip ε y (c j) := by
    intro x0 o f mv hx hf hm hd
    refine ⟨o, ?_⟩
    have hv : view .none c (c j) o = f := by
      rw [view_eq_ite_of_bool c (ebtOcc ε y) hR (c j) o, hx]
      exact funext hf
    rw [ebt_dest_of hv hm, hx, hd]
  rcases hin j with h | h | h
  · exact fin _ ε _ _ h (ebt_fV ε y) hV (ebt_gV ε y)
  · rcases hT with hP | hQ
    · exact fin _ ε _ _ h (ebt_fP3 ε y) hP (ebt_gP3 ε y)
    · exact fin _ (!ε) _ _ h (ebt_fQ3 ε y) hQ (ebt_gQ3 ε y)
  · rcases hT with hP | hQ
    · exact fin _ (!ε) _ _ h (ebt_fP4 ε y) hP (ebt_gP4 ε y)
    · exact fin _ ε _ _ h (ebt_fQ4 ε y) hQ (ebt_gQ4 ε y)

/-! ### The sides of the three tracked pair robots -/

/-- Before the activation at position `p` of a period: `u` and `u'` start the period on side `s`,
`v` on side `!s`, and each of them has flipped once if its position is before `p`. -/
def ebtPh {k : ℕ} (ε : Bool) (y : ZMod 5) (u v u' : Fin k) (pu pv pu' p : ℕ)
    (c : Fin k → ZMod 5) : Prop :=
  ∃ s : Bool, c u = ebtPn ε y (Bool.xor s (decide (pu < p))) ∧
    c v = ebtPn ε y (Bool.xor (!s) (decide (pv < p))) ∧
    c u' = ebtPn ε y (Bool.xor s (decide (pu' < p)))

private theorem ebt_track {k : ℕ} (ε : Bool) (y : ZMod 5) (π : Equiv.Perm (Fin k)) (p : ℕ)
    (hp : p < k) (c : Fin k → ZMod 5) (x : Fin k) (px : ℕ) (hx : (π.symm x).val = px) (b : Bool)
    (h : c x = ebtPn ε y (Bool.xor b (decide (px < p)))) :
    Function.update c (π ⟨p, hp⟩) (ebtFlip ε y (c (π ⟨p, hp⟩))) x =
      ebtPn ε y (Bool.xor (if p + 1 < k then b else !b)
        (decide (px < (if p + 1 < k then p + 1 else 0)))) := by
  by_cases hxp : x = π ⟨p, hp⟩
  · have hpx : px = p := by
      rw [← hx, hxp, Equiv.symm_apply_apply]
    rw [hxp, Function.update_self, ← hxp, h, ebt_flipN, hpx]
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

private theorem ebt_ph_step {k : ℕ} (ε : Bool) (y : ZMod 5) (π : Equiv.Perm (Fin k))
    (u v u' : Fin k) (pu pv pu' : ℕ) (hu : (π.symm u).val = pu) (hv : (π.symm v).val = pv)
    (hu' : (π.symm u').val = pu') (p : ℕ) (hp : p < k) (c : Fin k → ZMod 5)
    (h : ebtPh ε y u v u' pu pv pu' p c) :
    ebtPh ε y u v u' pu pv pu' (if p + 1 < k then p + 1 else 0)
      (Function.update c (π ⟨p, hp⟩) (ebtFlip ε y (c (π ⟨p, hp⟩)))) := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨if p + 1 < k then s else !s, ebt_track ε y π p hp c u pu hu s h1, ?_,
    ebt_track ε y π p hp c u' pu' hu' s h3⟩
  rw [ebt_track ε y π p hp c v pv hv (!s) h2]
  split_ifs <;> simp

private theorem ebt_ph_occ {k : ℕ} {ε : Bool} {y : ZMod 5} {u v u' : Fin k} {pu pv pu' p : ℕ}
    {c : Fin k → ZMod 5} (h12 : pu < pv) (h23 : pv < pu')
    (h : ebtPh ε y u v u' pu pv pu' p c) :
    (∃ i, c i = ebtNd ε y 3) ∧ (∃ i, c i = ebtNd ε y 4) := by
  obtain ⟨s, h1, h2, h3⟩ := h
  have key : ∃ i i' b, c i = ebtPn ε y b ∧ c i' = ebtPn ε y (!b) := by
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
  · rw [Bool.not_false, ebt_pt] at hi'
    rw [ebt_pf] at hi
    exact ⟨⟨i', hi'⟩, ⟨i, hi⟩⟩
  · rw [Bool.not_true, ebt_pf] at hi'
    rw [ebt_pt] at hi
    exact ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩

/-! ### The cyclic order and the invariant -/

private theorem ebt_succ_mod_eq {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (t + 1) % k = if t % k + 1 < k then t % k + 1 else 0 := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.succ_mod_eq_ite hk t

/-- **The core**: a cyclic order and a set of configurations that holds at the start, that every
activation can keep with some orientation, and that contains no gathered configuration. -/
private theorem ebt_core (alg : RingProgram) (hk : 5 ≤ alg.robots)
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
  obtain ⟨ε, s0, hs0⟩ := ebt_pick y (S i) (hy i)
  have hj : S j = ebtPn ε y s0 := hijeq ▸ hs0
  obtain ⟨v, hv⟩ := hcov (ebtPn ε y (!s0)) (ebt_pn_y ε y _)
  obtain ⟨e1, he1⟩ := hcov (ebtNd ε y 1) (ebt_n1 ε y)
  have hvi : v ≠ i := by
    rintro rfl
    exact ebt_pn_ne ε y s0 (hv.symm.trans hs0)
  have hvj : v ≠ j := by
    rintro rfl
    exact ebt_pn_ne ε y s0 (hv.symm.trans hj)
  -- the rank: the robots of `B`, then `u = i`, `v`, `u' = j`, then the others
  let r : Fin alg.robots → ℕ := fun x =>
    if S x = ebtNd ε y 2 then 0 else if x = i then 1 else if x = v then 2 else if x = j then 3
    else 4
  obtain ⟨π, hmono⟩ := exists_perm_monotone_rank hk0 r
  have ri : r i = 1 := by simp [r, hs0, ebt_pn_2]
  have rv : r v = 2 := by simp [r, hv, ebt_pn_2, hvi]
  have rj : r j = 3 := by simp [r, hj, ebt_pn_2, Ne.symm hij, Ne.symm hvj]
  have rB : ∀ x, S x = ebtNd ε y 2 → r x = 0 := by
    intro x hx
    simp [r, hx]
  have rle : ∀ x, r x ≤ 1 → x ≠ i → S x = ebtNd ε y 2 := by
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
  have F1 : ∀ x, (π.symm x).val < pu → S x = ebtNd ε y 2 := by
    intro x hx
    apply rle
    · rw [← ri]
      exact mono x i (by omega)
    · rintro rfl
      omega
  have F2 : ∀ x, S x = ebtNd ε y 2 → (π.symm x).val < pu := by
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
  refine ⟨π, fun t c => (t ≤ pu ∧ ∀ x, c x = if (π.symm x).val < t then ebtNd ε y 1 else S x) ∨
      (pu ≤ t ∧ (∀ x, c x = ebtNd ε y 1 ∨ c x = ebtNd ε y 3 ∨ c x = ebtNd ε y 4) ∧
        c e1 = ebtNd ε y 1 ∧ ebtPh ε y i v j pu pv pj (t % alg.robots) c),
      Or.inl ⟨Nat.zero_le _, fun x => by simp⟩, ?_, ?_⟩
  · intro t ht c hc
    have hcase : (t < pu ∧ ∀ x, c x = if (π.symm x).val < t then ebtNd ε y 1 else S x) ∨
        (pu ≤ t ∧ (∀ x, c x = ebtNd ε y 1 ∨ c x = ebtNd ε y 3 ∨ c x = ebtNd ε y 4) ∧
          c e1 = ebtNd ε y 1 ∧ ebtPh ε y i v j pu pv pj (t % alg.robots) c) := by
      rcases hc with ⟨hle, hI⟩ | h2
      · rcases Nat.lt_or_ge t pu with hlt | hge
        · exact Or.inl ⟨hlt, hI⟩
        · have heq : t = pu := le_antisymm hle hge
          refine Or.inr ⟨hge, ?_, ?_, ?_⟩
          · intro x
            rw [hI x]
            split_ifs with hx
            · exact Or.inl rfl
            · exact ebt_in3 ε y (S x) (hy x) (fun e => hx (by have := F2 x e; omega))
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
      have hjB : S jj = ebtNd ε y 2 := F1 jj (by omega)
      have hcj : c jj = S jj := by rw [hI jj, ite_eq_right (by omega)]
      have hR : ∀ x, (∃ i, c i = x) ↔ (fun x => decide (x ≠ y)) x = true := by
        intro x
        simp only [decide_eq_true_iff]
        constructor
        · rintro ⟨i0, rfl⟩
          rw [hI i0]
          split_ifs
          · exact ebt_n1 ε y
          · exact hy i0
        · intro hx
          obtain ⟨i0, hi0⟩ := hcov x hx
          by_cases hlt' : (π.symm i0).val < t
          · refine ⟨jj, ?_⟩
            rw [hcj, hjB, ← hi0, F1 i0 (by omega)]
          · exact ⟨i0, by rw [hI i0, ite_eq_right hlt', hi0]⟩
      have hview : view .none c (c jj) ε = (fun z => if z = -2 then 0 else 1) := by
        rw [view_eq_ite_of_bool c (fun x => decide (x ≠ y)) hR, hcj, hjB]
        exact funext (ebt_fI ε y)
      have hdest : dest .none alg c ε jj = ebtNd ε y 1 := by
        rw [ebt_dest_of hview h1, hcj, hjB, ebt_gI]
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
      obtain ⟨o, hmv⟩ := ebt_move_flip alg hT hV ε y c hin ⟨e1, hce⟩
        (ebt_ph_occ P12 P23 hph).1 (ebt_ph_occ P12 P23 hph).2 (π ⟨t % alg.robots, ht⟩)
      refine ⟨o, Or.inr ⟨by omega, ?_, ?_, ?_⟩⟩
      · intro x
        rw [hmv]
        by_cases hx : x = π ⟨t % alg.robots, ht⟩
        · rw [hx, Function.update_self]
          exact ebt_flip_in ε y _ (hin _)
        · rw [Function.update_of_ne hx]
          exact hin x
      · rw [hmv]
        by_cases he : e1 = π ⟨t % alg.robots, ht⟩
        · rw [he, Function.update_self, ← he, hce, ebt_flip1]
        · rw [Function.update_of_ne he, hce]
      · rw [hmv, ebt_succ_mod_eq hk0 t]
        exact ebt_ph_step ε y π i v j pu pv pj hpu hpv hpj (t % alg.robots) ht c hph
  · intro t c hc hg
    rcases hc with ⟨hle, hI⟩ | ⟨_, _, hce, hph⟩
    · have ce1 : c e1 = ebtNd ε y 1 := by
        rw [hI e1]
        split_ifs
        · rfl
        · exact he1
      have ci : c i = S i := by rw [hI i, hpu, ite_eq_right (by omega)]
      have := hg e1 i
      rw [ce1, ci, hs0] at this
      exact ebt_pn_1 ε y s0 this.symm
    · obtain ⟨i0, hi0⟩ := (ebt_ph_occ P12 P23 hph).1
      have := hg e1 i0
      rw [hce, hi0] at this
      exact ebt_d13 ε y this

/-- Endpoints stay, inner robots step out (I' to the other inner node); pair robots never stay and one pair view steps onto the partner, and the isolated view `{0,2,3}` stays. -/
theorem fiveFour_esmoBwdT_isoStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd)
    (h2 : alg.move w.n (fun z => if z = 2 then 0 else 1) = .bwd)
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
  obtain ⟨π, I, hI0, hstep, hng2⟩ := ebt_core alg hk h1 hT hV (st alg.robots) y hy hcov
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
