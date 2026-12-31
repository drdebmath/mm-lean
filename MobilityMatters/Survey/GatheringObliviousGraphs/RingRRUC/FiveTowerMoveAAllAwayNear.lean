module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Awntick
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Awnorder

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, the pair robots step away: case AllAwayNear

Piece of hub task 1404 (`RingRRUC.fiveTower_moveA`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` moves (the adversary picks the side).
Case: no robot of a four-node configuration can stay; ends only away from the hole, inners only near.
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs


/-! ### The adversary

Groups: `0` one tower robot `a`, `1` the other robots on `0`, `2` the robots on `1`, `3` the
robots on `3`.  Round-robin order: by group.  Robot `a` first steps `0 → 4` (view `V1`, `bwd`);
afterwards every activated robot steps `+1`: from epoch `q`, a robot of group `g` stands on
`aanrBase g + q`, plus `1` once it has moved in the epoch.  The active robot sees `V3` (groups
`0`, and `2` when it is the first of its group to move), `F1p` (later robots of group `2`) or
`F2m` (groups `1`, `3`); `aanrOcc` describes the occupied nodes.  No robot ever gathers: the
robots on `1` and on `3` stay two or three nodes apart.  Only `h3`, `h1`, `hE1`, `hI2` are used.

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Theorem III.3, p.5 (this case of the 5-ring tower start) | `fiveTower_moveA_allAwayNear` | PROVED |
-/

/-- The base node of a group, before the epoch shift and any move in the current epoch:
group `0` (the tower robot `a`) at `3`, group `1` (the other robots on `0`) at `0`,
group `2` (the robots on `1`) at `1`, and every other group — in use, group `3` (the
robots on `3`) — at `3`. -/
def aanrBase {n : ℕ} : ℕ → ZMod n
  | 0 => 3
  | 1 => 0
  | 2 => 1
  | _ => 3

/-- The position at time `t` of robot `j`, whose group is `G j`, under the round-robin
order `e`: its group's base node, shifted by the epoch `t / k`, plus `1` once the
robot has already been activated in the current epoch, i.e. when `(e j).val < t % k`. -/
def aanrPos {n k : ℕ} (G : Fin k → ℕ) (e : Equiv.Perm (Fin k)) (t : ℕ)
    (j : Fin k) : ZMod n :=
  aanrBase (G j) + (↑(t / k) : ZMod n) + (if (e j).val < t % k then 1 else 0)

/-- Division and remainder recover the decomposition `t = r + k * q`, under `hk : 0 < k`
and `hr : r < k`: then `t / k = q` and `t % k = r`. -/
private theorem aanrDivMod {k q r t : ℕ} (hk : 0 < k) (hr : r < k)
    (ht : t = r + k * q) : t / k = q ∧ t % k = r :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.tick_div_mod hk hr ht

/-- One tick under `hk : 0 < k` either stays in the same epoch with the residue
increased by `1`, or wraps to the next epoch: the residue becomes `0` and
`t % k + 1 = k`. -/
private theorem aanrTick (k t : ℕ) (hk : 0 < k) :
    ((t + 1) / k = t / k ∧ (t + 1) % k = t % k + 1) ∨
    ((t + 1) / k = t / k + 1 ∧ (t + 1) % k = 0 ∧ t % k + 1 = k) :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.tick_step k t hk

/-- From `t` to `t + 1`, robot `j` moves by `+1` exactly when it is the robot activated
at `t`, i.e. when `(e j).val = t % k`; otherwise its position is unchanged. -/
private theorem aanrPos_succ {n k : ℕ} (G : Fin k → ℕ) (e : Equiv.Perm (Fin k))
    (hk : 0 < k) (t : ℕ) (j : Fin k) :
    aanrPos (n := n) G e (t + 1) j =
      if (e j).val = t % k then aanrPos G e t j + 1 else aanrPos G e t j := by
  unfold aanrPos
  have hj := (e j).isLt
  rcases aanrTick k t hk with ⟨hd, hm⟩ | ⟨hd, hm, _⟩
  · rw [hd, hm]
    split_ifs <;> first | omega | (push_cast; ring)
  · rw [hd, hm]
    split_ifs <;> first | omega | (push_cast; ring)

/-- A permutation `e` ordering the robots by group: `g i < g j` implies
`(e i).val < (e j).val`, so lower groups are activated before higher ones. -/
private theorem aanrOrder {k : ℕ} (g : Fin k → ℕ) :
    ∃ e : Equiv.Perm (Fin k), ∀ i j, g i < g j → (e i).val < (e j).val :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.exists_perm_val_lt_of_lt g

/-- The occupied nodes, shifted back by the epoch, when a robot of group `gr` is active
(`b`: an earlier robot of its group has already moved in this epoch). -/
abbrev aanrOcc {n : ℕ} (gr : ℕ) (b : Bool) (y : ZMod n) : Prop :=
  (0 < gr ∧ y = aanrBase 0 + 1) ∨ (1 < gr ∧ y = aanrBase 1 + 1) ∨
    (2 < gr ∧ y = aanrBase 2 + 1) ∨ (gr < 1 ∧ y = aanrBase 1) ∨ (gr < 2 ∧ y = aanrBase 2) ∨
    (gr < 3 ∧ y = aanrBase 3) ∨ y = aanrBase gr ∨ (b = true ∧ y = aanrBase gr + 1)

/-- A group `g` strictly below the active group `gr` (with `gr ≤ 3`) has already moved
in this epoch, so its shifted position `aanrBase g + 1` is occupied, for either `b`. -/
private theorem aanrOcc_lt {n : ℕ} (g gr : ℕ) (hg : gr ≤ 3) (h : g < gr) (b : Bool) :
    aanrOcc (n := n) gr b (aanrBase g + 1) := by
  have : g < 3 := by omega
  interval_cases g
  · exact Or.inl ⟨by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))

/-- A group `g` strictly above the active group `gr` (with `g ≤ 3`) has not yet moved
in this epoch, so its unshifted position `aanrBase g` is occupied, for either `b`. -/
private theorem aanrOcc_gt {n : ℕ} (g gr : ℕ) (hg : g ≤ 3) (h : gr < g) (b : Bool) :
    aanrOcc (n := n) gr b (aanrBase g) := by
  have : 1 ≤ g := by omega
  interval_cases g
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))))

/-- The occupied nodes at time `t`, shifted back by the epoch `t / k`, are exactly
`aanrOcc (G r) b`: `r` is the active robot (`(e r).val = t % k`), every group is
`≤ 3` (`hG3`), each group `≤ 3` occurs (`hex`), `e` respects group order (`horder`),
and `b` is `true` exactly when an earlier robot of `r`'s group has already moved.
Thus `x` is occupied by some robot `j` iff `x - (t / k : ZMod n)` lies in `aanrOcc`. -/
private theorem aanrSupport {n k : ℕ} (G : Fin k → ℕ) (e : Equiv.Perm (Fin k)) (t : ℕ)
    (r : Fin k) (hr : (e r).val = t % k) (hG3 : ∀ j, G j ≤ 3)
    (hex : ∀ g, g ≤ 3 → ∃ j, G j = g)
    (horder : ∀ i j, G i < G j → (e i).val < (e j).val)
    (b : Bool) (hb : b = true ↔ ∃ j, G j = G r ∧ (e j).val < t % k) :
    ∀ x : ZMod n, aanrOcc (G r) b (x - (↑(t / k) : ZMod n)) ↔ ∃ j, aanrPos G e t j = x := by
  intro x
  obtain ⟨y, rfl⟩ : ∃ y, x = y + (↑(t / k) : ZMod n) := ⟨x - ↑(t / k), by ring⟩
  rw [show y + (↑(t / k) : ZMod n) - ↑(t / k) = y by ring]
  have hlt : ∀ g, g ≤ 3 → g < G r → ∃ j, aanrPos (n := n) G e t j = (aanrBase g : ZMod n) + ↑(t / k) + 1 := by
    intro g hg h
    obtain ⟨j, hj⟩ := hex g hg
    have hl : (e j).val < t % k := hr ▸ horder j r (by rw [hj]; exact h)
    exact ⟨j, by simp only [aanrPos, if_pos hl, hj]⟩
  have hgt : ∀ g, g ≤ 3 → G r < g → ∃ j, aanrPos (n := n) G e t j = (aanrBase g : ZMod n) + ↑(t / k) := by
    intro g hg h
    obtain ⟨j, hj⟩ := hex g hg
    have hl : ¬ (e j).val < t % k := by
      have := horder r j (by rw [hj]; exact h)
      omega
    exact ⟨j, by simp only [aanrPos, if_neg hl, hj, add_zero]⟩
  constructor
  · rintro (⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩ | hy | ⟨hb', hy⟩)
    · obtain ⟨j, hj⟩ := hlt 0 (by norm_num) h
      exact ⟨j, by rw [hj, hy]; ring⟩
    · obtain ⟨j, hj⟩ := hlt 1 (by norm_num) h
      exact ⟨j, by rw [hj, hy]; ring⟩
    · obtain ⟨j, hj⟩ := hlt 2 (by norm_num) h
      exact ⟨j, by rw [hj, hy]; ring⟩
    · obtain ⟨j, hj⟩ := hgt 1 (by norm_num) h
      exact ⟨j, by rw [hj, hy]⟩
    · obtain ⟨j, hj⟩ := hgt 2 (by norm_num) h
      exact ⟨j, by rw [hj, hy]⟩
    · obtain ⟨j, hj⟩ := hgt 3 (by norm_num) h
      exact ⟨j, by rw [hj, hy]⟩
    · refine ⟨r, ?_⟩
      have hl : ¬ (e r).val < t % k := by omega
      simp only [aanrPos, if_neg hl, add_zero]
      rw [hy]
    · obtain ⟨j, hj, hjl⟩ := hb.1 hb'
      refine ⟨j, ?_⟩
      simp only [aanrPos, if_pos hjl, hj]
      rw [hy]
      ring
  · rintro ⟨j, hj⟩
    have hy : y = aanrBase (G j) + (if (e j).val < t % k then 1 else 0) := by
      unfold aanrPos at hj
      linear_combination -hj
    rcases lt_trichotomy (G j) (G r) with h | h | h
    · have hl : (e j).val < t % k := hr ▸ horder j r h
      rw [hy, if_pos hl]
      exact aanrOcc_lt _ _ (hG3 r) h b
    · by_cases hl : (e j).val < t % k
      · have hbt : b = true := hb.2 ⟨j, h, hl⟩
        rw [hy, if_pos hl, h]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hbt, rfl⟩))))))
      · rw [hy, if_neg hl, h, add_zero]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · have hl : ¬ (e j).val < t % k := by
        have := horder r j h
        omega
      rw [hy, if_neg hl, add_zero]
      exact aanrOcc_gt _ _ (hG3 j) h b

/-- The view `V3`: the indicator of offsets `0`, `2` and `3`, and `0` elsewhere. -/
def aanrV3 {n : ℕ} (z : ZMod n) : ℕ := if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0

/-- The view `F1p` (later robots of group `2`): the indicator of offsets `0`, `1`, `2`
and `3`, and `0` elsewhere. -/
def aanrF1p {n : ℕ} (z : ZMod n) : ℕ := if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0

/-- The view `F2m` (groups `1` and `3`): the indicator of offsets `0`, `1`, `3` and `4`,
and `0` elsewhere. -/
def aanrF2m {n : ℕ} (z : ZMod n) : ℕ := if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0

private theorem aanrViews {n : ℕ} (h5 : n = 5) :
    (∀ o : Bool, ∀ z : ZMod n,
      (if aanrOcc 0 false (aanrBase 0 + sign o * z) then 1 else 0) = aanrV3 z) ∧
    (∀ o : Bool, ∀ z : ZMod n,
      (if aanrOcc 2 false (aanrBase 2 + sign o * z) then 1 else 0) = aanrV3 z) ∧
    (∀ b : Bool, ∀ z : ZMod n,
      (if aanrOcc 1 b (aanrBase 1 + sign true * z) then 1 else 0) = aanrF2m z) ∧
    (∀ b : Bool, ∀ z : ZMod n,
      (if aanrOcc 3 b (aanrBase 3 + sign true * z) then 1 else 0) = aanrF2m z) ∧
    (∀ z : ZMod n,
      (if aanrOcc 2 true (aanrBase 2 + sign true * z) then 1 else 0) = aanrF1p z) := by
  subst n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem aanrDest (alg : RingProgram) {n : ℕ}
    (c : Fin alg.robots → ZMod n) (j : Fin alg.robots) (o : Bool)
    (hm : alg.move n (view .none c (c j) o) = (if o then .fwd else .bwd)) :
    dest .none alg c o j = c j + 1 := by
  cases o <;> simp only [dest] <;> rw [hm] <;> simp [sign, Move.delta]

/-- One activation: the active robot steps `+1` in a frame the adversary picks. -/
private theorem aanrStep {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (G : Fin alg.robots → ℕ) (e : Equiv.Perm (Fin alg.robots)) (t : ℕ) (r : Fin alg.robots)
    (hr : (e r).val = t % alg.robots) (hG3 : ∀ j, G j ≤ 3)
    (hex : ∀ g, g ≤ 3 → ∃ j, G j = g)
    (horder : ∀ i j, G i < G j → (e i).val < (e j).val)
    (huniq : ∀ i j, G i = 0 → G j = 0 → i = j)
    (hV3 : alg.move n aanrV3 ≠ .stay) (hF1p : alg.move n aanrF1p = .fwd)
    (hF2m : alg.move n aanrF2m = .fwd) :
    ∃ o : Bool, dest .none alg (aanrPos (n := n) G e t) o r = aanrPos G e t r + 1 := by
  classical
  have hview : ∀ b : Bool, (b = true ↔ ∃ j, G j = G r ∧ (e j).val < t % alg.robots) →
      ∀ o : Bool, view .none (aanrPos (n := n) G e t) (aanrPos G e t r) o =
        fun z : ZMod n => if aanrOcc (n := n) (G r) b (aanrBase (G r) + sign o * z) then 1 else 0 := by
    intro b hb o
    have hsup := aanrSupport (n := n) G e t r hr hG3 hex horder b hb
    rw [tower5_view_indicator _ (fun x => aanrOcc (G r) b (x - (↑(t / alg.robots) : ZMod n))) hsup]
    have hpr : aanrPos (n := n) G e t r = (aanrBase (G r) : ZMod n) + ↑(t / alg.robots) := by
      have hl : ¬ (e r).val < t % alg.robots := by omega
      simp only [aanrPos, if_neg hl, add_zero]
    funext z
    rw [hpr, show aanrBase (G r) + (↑(t / alg.robots) : ZMod n) + sign o * z -
      ↑(t / alg.robots) = aanrBase (G r) + sign o * z by ring]
  obtain ⟨v0, v2, v1, v3, vY⟩ := aanrViews h5
  have hgr : G r = 0 ∨ G r = 1 ∨ G r = 2 ∨ G r = 3 := by have := hG3 r; omega
  have hmv3 : ∀ b : Bool, (∀ (o : Bool) (z : ZMod n), (if aanrOcc (n := n) (G r) b (aanrBase (G r) + sign o * z) then 1 else 0)
      = aanrV3 (n := n) z) → (∀ o : Bool, view .none (aanrPos (n := n) G e t) (aanrPos G e t r) o =
        fun z : ZMod n => if aanrOcc (n := n) (G r) b (aanrBase (G r) + sign o * z) then 1 else 0) →
      ∃ o : Bool, dest .none alg (aanrPos (n := n) G e t) o r = aanrPos G e t r + 1 := by
    intro b hv hvw
    have hvv : ∀ o, view .none (aanrPos (n := n) G e t) (aanrPos G e t r) o = aanrV3 :=
      fun o => (hvw o).trans (funext (hv o))
    cases hm3 : alg.move n aanrV3 with
    | stay => exact absurd hm3 hV3
    | fwd => exact ⟨true, aanrDest alg _ r true (by rw [hvv true, hm3]; rfl)⟩
    | bwd => exact ⟨false, aanrDest alg _ r false (by rw [hvv false, hm3]; rfl)⟩
  by_cases hb : ∃ j, G j = G r ∧ (e j).val < t % alg.robots
  · have hvw := hview true ⟨fun _ => hb, fun _ => rfl⟩
    rcases hgr with h | h | h | h
    · exfalso
      obtain ⟨j, hj, hjl⟩ := hb
      have := huniq j r (hj.trans h) h
      subst this
      omega
    · refine ⟨true, aanrDest alg _ r true ?_⟩
      rw [hvw true, h, funext (v1 true), hF2m]
      rfl
    · refine ⟨true, aanrDest alg _ r true ?_⟩
      rw [hvw true, h, funext vY, hF1p]
      rfl
    · refine ⟨true, aanrDest alg _ r true ?_⟩
      rw [hvw true, h, funext (v3 true), hF2m]
      rfl
  · have hvw := hview false ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h hb⟩
    rcases hgr with h | h | h | h
    · exact hmv3 false (by rw [h]; exact v0) hvw
    · refine ⟨true, aanrDest alg _ r true ?_⟩
      rw [hvw true, h, funext (v1 false), hF2m]
      rfl
    · exact hmv3 false (by rw [h]; exact v2) hvw
    · refine ⟨true, aanrDest alg _ r true ?_⟩
      rw [hvw true, h, funext (v3 false), hF2m]
      rfl

private theorem aanrFacts {n : ℕ} (h5 : n = 5) :
    (0 : ZMod n) ≠ 1 ∧ (0 : ZMod n) ≠ 3 ∧ (1 : ZMod n) ≠ 3 ∧
    aanrBase (n := n) 0 + 1 = 0 + 1 * Move.delta (n := n) .bwd ∧
    (∀ d₁ d₃ q : ZMod n, (d₁ = 0 ∨ d₁ = 1) → (d₃ = 0 ∨ d₃ = 1) →
      aanrBase 2 + q + d₁ ≠ aanrBase 3 + q + d₃) := by
  subst n
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro d₁ d₃ q h₁ h₃ h
  have h' : aanrBase (n := 5) 2 + d₁ = aanrBase 3 + d₃ := by linear_combination h
  revert h'
  rcases h₁ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> decide

/-- **The 5-ring tower start, the pair robots step away: AllAwayNear** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_moveA_allAwayNear
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hI1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) (hI2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨hall, ⟨a, i0, hai, ha, hi0⟩, ⟨a₁, ha₁⟩, ⟨a₃, ha₃⟩⟩ := hn
  obtain ⟨n01, n03, n13, hfirst, hsep⟩ := aanrFacts h5
  obtain ⟨G, hG⟩ : ∃ G : Fin alg.robots → ℕ, ∀ j, G j = if j = a then 0 else
      if w.start alg.robots j = 0 then 1 else if w.start alg.robots j = 1 then 2 else 3 :=
    ⟨_, fun _ => rfl⟩
  have hG3 : ∀ j, G j ≤ 3 := by
    intro j
    rw [hG]
    split_ifs <;> omega
  have hG0 : ∀ j, G j = 0 → j = a := by
    intro j hj
    rw [hG] at hj
    split_ifs at hj with h <;> first | exact h | omega
  have hGa : G a = 0 := by rw [hG, if_pos rfl]
  have hi0a : i0 ≠ a := fun h => hai h.symm
  have ha₁a : a₁ ≠ a := fun h => n01 (by rw [← ha, ← ha₁, h])
  have ha₃a : a₃ ≠ a := fun h => n03 (by rw [← ha, ← ha₃, h])
  have hbase : ∀ j, j ≠ a → aanrBase (G j) = w.start alg.robots j := by
    intro j hj
    rw [hG, if_neg hj]
    rcases hall j with h | h | h
    · rw [if_pos h, h] <;> rfl
    · have h0 : w.start alg.robots j ≠ 0 := by rw [h]; exact n01.symm
      rw [if_neg h0, if_pos h, h] <;> rfl
    · have h0 : w.start alg.robots j ≠ 0 := by rw [h]; exact n03.symm
      have h1' : w.start alg.robots j ≠ 1 := by rw [h]; exact n13.symm
      rw [if_neg h0, if_neg h1', h] <;> rfl
  have hG1 : G i0 = 1 := by rw [hG, if_neg hi0a, if_pos hi0]
  have hG2 : G a₁ = 2 := by
    have h0 : w.start alg.robots a₁ ≠ 0 := by rw [ha₁]; exact n01.symm
    rw [hG, if_neg ha₁a, if_neg h0, if_pos ha₁]
  have hG3' : G a₃ = 3 := by
    have h0 : w.start alg.robots a₃ ≠ 0 := by rw [ha₃]; exact n03.symm
    have h1' : w.start alg.robots a₃ ≠ 1 := by rw [ha₃]; exact n13.symm
    rw [hG, if_neg ha₃a, if_neg h0, if_neg h1']
  have hex : ∀ g, g ≤ 3 → ∃ j, G j = g := by
    intro g hg
    interval_cases g
    exacts [⟨a, hGa⟩, ⟨i0, hG1⟩, ⟨a₁, hG2⟩, ⟨a₃, hG3'⟩]
  have huniq : ∀ i j, G i = 0 → G j = 0 → i = j :=
    fun i j hi hj => (hG0 i hi).trans (hG0 j hj).symm
  obtain ⟨e, he⟩ := aanrOrder G
  have hk2 : 2 ≤ alg.robots := by
    have h1' := a.isLt
    have h2' := i0.isLt
    have : a.val ≠ i0.val := fun h => hai (Fin.ext h)
    omega
  have hk : 0 < alg.robots := by omega
  have hea : (e a).val = 0 := by
    by_contra hne
    have hj : e (e.symm ⟨0, hk⟩) = ⟨0, hk⟩ := e.apply_symm_apply _
    have hja : e.symm ⟨0, hk⟩ ≠ a := by
      intro h
      apply hne
      rw [← h, hj]
    have hlt := he a (e.symm ⟨0, hk⟩) (by
      rw [hGa]
      exact Nat.pos_of_ne_zero (fun h => hja (hG0 _ h)))
    rw [hj] at hlt
    exact Nat.not_lt_zero _ hlt
  let r : ℕ → Fin alg.robots := fun t => e.symm ⟨t % alg.robots, Nat.mod_lt t hk⟩
  have hr : ∀ t, (e (r t)).val = t % alg.robots := fun t => by simp [r]
  have hr0 : r 0 = a := by
    apply e.injective
    apply Fin.ext
    rw [hr, hea, Nat.zero_mod]
  have hmove : ∀ t, ∃ o : Bool,
      dest .none alg (aanrPos (n := w.n) G e t) o (r t) = aanrPos G e t (r t) + 1 :=
    fun t => aanrStep h5 alg G e t (r t) (hr t) hG3 hex he huniq h3 hE1 hI2
  choose orient horient using hmove
  obtain ⟨or', hor0, horS⟩ : ∃ or' : ℕ → Bool, or' 0 = true ∧ ∀ t, t ≠ 0 → or' t = orient t :=
    ⟨fun t => if t = 0 then true else orient t, rfl, fun t ht => if_neg ht⟩
  obtain ⟨pos, hp0, hpS⟩ : ∃ pos : ℕ → Fin alg.robots → ZMod w.n,
      pos 0 = w.start alg.robots ∧ ∀ t, t ≠ 0 → pos t = aanrPos G e t :=
    ⟨fun t => if t = 0 then w.start alg.robots else aanrPos G e t, rfl, fun t ht => if_neg ht⟩
  have hP0 : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, w.start alg.robots j = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨a, ha⟩, ⟨a₁, ha₁⟩, ⟨a₃, ha₃⟩]
    · rintro ⟨j, rfl⟩
      exact hall j
  have hv1 : view .none (w.start alg.robots) (w.start alg.robots a) true =
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := by
    rw [tower5_view_indicator _ (fun x => x = 0 ∨ x = 1 ∨ x = 3) hP0, ha]
    funext z
    simp [sign]
  let active : ℕ → Set (Fin alg.robots) := fun t => {r t}
  have hsched : axes.scheduler.allows axes.order active := by
    rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, e.symm, fun t j htj => ?_⟩
    · intro a t
      let t' := (e a).val + alg.robots * t
      have hmul : t ≤ alg.robots * t := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right t (show 1 ≤ alg.robots from hk)
      have hge : t ≤ t' := by dsimp [t']; omega
      have hmod : t' % alg.robots = (e a).val := (aanrDivMod hk (e a).isLt rfl).2
      have hidx : (⟨t' % alg.robots, Nat.mod_lt t' hk⟩ : Fin alg.robots) = e a :=
        Fin.ext hmod
      refine ⟨t', hge, ?_⟩
      simp only [active, r, hidx, Equiv.symm_apply_apply, Set.mem_singleton_iff]
    · have hj : (⟨t % alg.robots, Nat.mod_lt t hk⟩ : Fin alg.robots) = j := Fin.ext htj
      simp only [active, r, hj]
  refine ⟨⟨pos, active, fun t _ => or' t, hp0, ?_, ?_, hsched⟩, ?_⟩
  · intro t j hj
    have hjr : j = r t := by simpa only [active, Set.mem_singleton_iff] using hj
    subst hjr
    rw [hm]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [hpS (0 + 1) (Nat.add_one_ne_zero 0), hp0, hr0]
      have hd : dest .none alg (w.start alg.robots) (or' 0) a = aanrPos G e (0 + 1) a := by
        rw [hor0]
        simp only [dest]
        rw [hv1, h1, ha]
        unfold aanrPos
        rw [Nat.div_eq_of_lt (by omega : 0 + 1 < alg.robots),
          Nat.mod_eq_of_lt (by omega : 0 + 1 < alg.robots), hGa, hea,
          if_pos (by omega : 0 < 0 + 1), Nat.cast_zero, add_zero]
        exact hfirst.symm
      rw [hd]
    · have ht0 : t ≠ 0 := by omega
      rw [hpS (t + 1) (Nat.add_one_ne_zero t), hpS t ht0]
      have hd : dest .none alg (aanrPos (n := w.n) G e t) (or' t) (r t) = aanrPos G e t (r t) + 1 := by
        rw [horS t ht0]
        exact horient t
      rw [hd]
      exact (aanrPos_succ G e hk t (r t)).trans (if_pos (hr t))
  · intro t j hj
    have hjr : j ≠ r t := by simpa only [active, Set.mem_singleton_iff] using hj
    have hne : (e j).val ≠ t % alg.robots := fun h =>
      hjr (e.injective (Fin.ext (h.trans (hr t).symm)))
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hja : j ≠ a := hr0 ▸ hjr
      rw [hpS (0 + 1) (Nat.add_one_ne_zero 0), hp0,
        (aanrPos_succ G e hk 0 j).trans (if_neg hne), ← hbase j hja]
      have hl : ¬ (e j).val < 0 % alg.robots := by simp
      simp only [aanrPos, Nat.zero_div, Nat.cast_zero, add_zero, if_neg hl]
    · have ht0 : t ≠ 0 := by omega
      rw [hpS (t + 1) (Nat.add_one_ne_zero t), hpS t ht0]
      exact (aanrPos_succ G e hk t j).trans (if_neg hne)
  · apply not_gathers_of_forall
    intro t hg
    have h : pos t a₁ = pos t a₃ := hg a₁ a₃
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [hp0, ha₁, ha₃] at h
      exact n13 h
    · rw [hpS t (by omega)] at h
      unfold aanrPos at h
      rw [hG2, hG3'] at h
      exact hsep _ _ _ (by split <;> simp) (by split <;> simp) h

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
