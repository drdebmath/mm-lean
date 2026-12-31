module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FacIdx
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FacView

@[expose] public section

/-!
# The 5-ring tower start, pair robots only toward, two or more robots on 3: case FarToward

Piece of hub task 1436 (`RingRRUC.fiveTower_moveT_towardMany`, via 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Pair robots (`0`, `1`) only move toward the partner (`move V1 = fwd`, `move V2 = bwd`); the robot on `3` (view `V3 = {0,2,3}`) moves.

Four-node views (all nodes but one hole are occupied): `M1 = {0,2,3,4}` (hole at `+1`), `M4 = {0,1,2,3}` (hole at `-1`), `M2 = {0,1,3,4}` (hole at `+2`), `M3 = {0,1,2,4}` (hole at `-2`).  A robot next to the hole sees `M1` or `M4` (the adversary picks by the orientation): `M1`/`fwd` and `M4`/`bwd` step INTO the hole, `M1`/`bwd` and `M4`/`fwd` step OUT (to the far node on its other side).  A robot two steps from the hole sees `M2` or `M3`: `M2`/`fwd` and `M3`/`bwd` step TOWARD the hole, `M2`/`bwd` and `M3`/`fwd` CROSS to the other far node.  The first robot activated on `3` sees the symmetric `V3 = {0,2,3}`, moves (the adversary picks the side), and since two or more robots are on `3` the configuration becomes a four-node one (hole `2` or `4`).

Case of this file: Hole-neighbours can be frozen; far robots always move and can be sent toward the hole (onto a hole-neighbour node), which empties a far node when its last robot leaves (three-node configurations). HARD (unbounded team): split further by the remaining rule values, with an explicit adversary per case.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyFarToward` | PROVED |

Proof (hub task 1541): one adversary for every team, a rotating run.  The robots are put in
five groups: `0` one robot `C` on `3`; `1` the robots on `0` but one; `2` the robots on `1`;
`3` the remaining robot on `0`; `4` the other robots on `3`.  The round-robin order lists the
groups in this order (`Tuple.sort` of the group).  In round `r` (offset `x = -r`) the start shape
is `C` and group 4 on `x + 3`, group 3 on `x`, groups 1 and 2 on `x + 1` (group 1 on `x` in round
0).  `C` sees `V3` and is sent to `x + 2` (hole `x + 4`); groups 1 and 2 are far from the hole
and are sent toward it, to `x` (in round 0 group 1 is next to the hole and frozen); the last
robot leaving `x + 1` recreates the start shape with the group-3 robot isolated, which sees
`V3` and is sent to `x + 4` (hole `x + 1`); group 4 is far and steps toward it, to `x + 2`.  So
every robot steps once by `-1` per round (group 1 skips round 0), the configuration after
round `r` is the start shape rotated by `-(r+1)`, and `C` and the group-3 robot are never on
one node.  Only `h3`, `hadj` and `htow` are used (cross moves of far robots are never needed).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## The run: every robot steps once by `-1` per round (the extra robots on `0` stay in round 0) -/

/-- The number of moves made by robot `j` before round `t`, under the order `π`. -/
def ftwM (k : ℕ) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) : ℕ :=
  t / k + if (π.symm j).val < t % k then 1 else 0

/-- The positions of the run (group `1`, the extra robots on `0`, skip their first move). -/
def ftwPos {n k : ℕ} (s : Fin k → ZMod n) (g : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (t : ℕ)
    (j : Fin k) : ZMod n :=
  if g j = 1 ∧ 0 < ftwM k π t j then 1 - (ftwM k π t j : ZMod n) else s j - (ftwM k π t j : ZMod n)

/-- The position relative to `-r` (round `r`), by group, done flag and `r = 0`. -/
def ftwF (g : ℕ) (δ z : Bool) : ZMod 5 :=
  if g = 0 then (if δ then 2 else 3) else if g = 1 then (if δ then 0 else if z then 0 else 1)
  else if g = 2 then (if δ then 0 else 1) else if g = 3 then (if δ then 4 else 0)
  else (if δ then 2 else 3)

/-- Stepping from `t` to `t + 1` increases `ftwM k π t j` by one exactly when `j` is the robot activated at time `t`, namely `π ⟨t % k, Nat.mod_lt _ hk⟩`; for every other robot the count is unchanged. The hypothesis `hk : 0 < k` makes `t % k` a valid index of `Fin k`. -/
theorem ftwM_succ {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    ftwM k π (t + 1) j = ftwM k π t j + if j = π ⟨t % k, Nat.mod_lt _ hk⟩ then 1 else 0 := by
  have hiff : j = π ⟨t % k, Nat.mod_lt _ hk⟩ ↔ (π.symm j).val = t % k := by
    rw [← Equiv.symm_apply_eq, Fin.ext_iff]
  rw [if_congr hiff rfl rfl]
  unfold ftwM
  have hj := (π.symm j).isLt
  generalize (π.symm j).val = v at hj ⊢
  obtain ⟨i, r, hi, rfl⟩ : ∃ i r, i < k ∧ t = i + k * r :=
    ⟨t % k, t / k, Nat.mod_lt _ hk, (Nat.mod_add_div t k).symm⟩
  have e0 : (i + k * r) / k = r := by
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hi, zero_add]
  have e1 : (i + k * r) % k = i := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  rw [e0, e1]
  by_cases h : i + 1 < k
  · have e2 : (i + k * r + 1) / k = r := by
      rw [show i + k * r + 1 = (i + 1) + k * r by ring, Nat.add_mul_div_left _ _ hk,
        Nat.div_eq_of_lt h, zero_add]
    have e3 : (i + k * r + 1) % k = i + 1 := by
      rw [show i + k * r + 1 = (i + 1) + k * r by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h]
    rw [e2, e3]
    split_ifs <;> omega
  · have hk' : i + 1 = k := by omega
    have e4 : i + k * r + 1 = 0 + k * (r + 1) := by rw [← hk']; ring
    have e2 : (i + k * r + 1) / k = r + 1 := by
      rw [e4, Nat.add_mul_div_left _ _ hk, Nat.zero_div, zero_add]
    have e3 : (i + k * r + 1) % k = 0 := by rw [e4, Nat.add_mul_mod_self_left, Nat.zero_mod]
    rw [e2, e3]
    split_ifs <;> omega

/-- At time `0` no robot has moved, so `ftwPos s g π 0` is the start configuration `s`: for every robot `j`, `ftwM k π 0 j = 0`, and both branches of the definition of `ftwPos` reduce to `s j`. -/
theorem ftwPos_zero {n k : ℕ} (s : Fin k → ZMod n) (g : Fin k → ℕ) (π : Equiv.Perm (Fin k)) :
    ftwPos s g π 0 = s := by
  funext j
  simp [ftwPos, ftwM]

/-- If `j` is not the robot activated at time `t` (hypothesis `hj`), then `ftwM` does not change from `t` to `t + 1`, by `ftwM_succ`, so the position `ftwPos s g π (t + 1) j` equals the position `ftwPos s g π t j`. The hypothesis `hk : 0 < k` makes the activated robot `π ⟨t % k, Nat.mod_lt _ hk⟩` well-defined. -/
theorem ftwPos_idle {n k : ℕ} (hk : 0 < k) (s : Fin k → ZMod n) (g : Fin k → ℕ)
    (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) (hj : j ≠ π ⟨t % k, Nat.mod_lt _ hk⟩) :
    ftwPos s g π (t + 1) j = ftwPos s g π t j := by
  unfold ftwPos
  rw [ftwM_succ hk, if_neg hj, add_zero]

/-- With `g` monotone along the activation order `π` (`hmono : Monotone (g ∘ π)`), the group of a robot determines whether it has already moved in the current round: if `g j` is smaller than the group of the robot activated at `t`, then `(π.symm j).val < t % k`, and conversely if the activated robot has smaller group than `j`, then `(π.symm j).val` is not smaller than `t % k`. The hypothesis `hk : 0 < k` makes the activated robot `π ⟨t % k, Nat.mod_lt _ hk⟩` well-defined. -/
theorem ftw_idx {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (g : Fin k → ℕ)
    (hmono : Monotone (g ∘ π)) (t : ℕ) (j : Fin k) :
    (g j < g (π ⟨t % k, Nat.mod_lt _ hk⟩) → (π.symm j).val < t % k) ∧
    (g (π ⟨t % k, Nat.mod_lt _ hk⟩) < g j → ¬ (π.symm j).val < t % k) :=
  Shared.perm_idx_cmp hk π g hmono t j

/-- Under the start-shape hypothesis `hg` (group `0` or `4` starts at `3`, group `1` or `3` at `0`, group `2` at `1`), a robot whose move count is `r + if δ then 1 else 0` (hypothesis `hM`, with `r` complete rounds and `δ` recording whether `j` has already moved in the current round) sits at `-r + ftwF (g j) δ (decide (r = 0))` in `ZMod 5`. The flag `decide (r = 0)` distinguishes round `0`, where a group-`1` robot that has not moved sits on `x` (offset `0`) rather than on `x + 1` as in later rounds. -/
theorem ftw_rel {k : ℕ} (s : Fin k → ZMod 5) (g : Fin k → ℕ) (π : Equiv.Perm (Fin k))
    (hg : ∀ j, (g j = 0 ∧ s j = 3) ∨ (g j = 1 ∧ s j = 0) ∨ (g j = 2 ∧ s j = 1) ∨
      (g j = 3 ∧ s j = 0) ∨ (g j = 4 ∧ s j = 3))
    (t : ℕ) (j : Fin k) (r : ℕ) (δ : Bool) (hM : ftwM k π t j = r + if δ then 1 else 0) :
    ftwPos s g π t j = -(r : ZMod 5) + ftwF (g j) δ (decide (r = 0)) := by
  unfold ftwPos
  rw [hM]
  rcases hg j with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
    cases δ <;> by_cases hr : r = 0
  all_goals first
    | (subst hr; decide)
    | (have hr' : 0 < r := Nat.pos_of_ne_zero hr
       simp [hr, hr', ftwF]
       try (generalize (r : ZMod 5) = y
            revert y
            decide))

/-- The specialisation of `ftw_rel` at time `t`: the number of complete rounds is `r = t / k`, and `δ` is `decide ((π.symm j).val < t % k)`, recording whether `j` has already moved in the current round, with `decide (t / k = 0)` marking round `0`. The start-shape hypothesis `hg` is the same as in `ftw_rel`; no move-count hypothesis is needed, since `ftwM k π t j` unfolds to this form. -/
theorem ftw_relt {k : ℕ} (s : Fin k → ZMod 5) (g : Fin k → ℕ) (π : Equiv.Perm (Fin k))
    (hg : ∀ j, (g j = 0 ∧ s j = 3) ∨ (g j = 1 ∧ s j = 0) ∨ (g j = 2 ∧ s j = 1) ∨
      (g j = 3 ∧ s j = 0) ∨ (g j = 4 ∧ s j = 3)) (t : ℕ) (j : Fin k) :
    ftwPos s g π t j = -((t / k : ℕ) : ZMod 5) +
      ftwF (g j) (decide ((π.symm j).val < t % k)) (decide (t / k = 0)) :=
  ftw_rel s g π hg t j _ _ (by unfold ftwM; simp)

/-- If every robot of `c` lies at `x + e` for some `e ∈ A` (hypothesis `hall`) and every `e ∈ A` is occupied by some robot (hypothesis `hex`), then the view from the robot at `x + d`, with orientation `o`, is the indicator of `A` shifted by `d`: at offset `z` it is `1` exactly when `d + sign o * z ∈ A`, and `0` otherwise. -/
theorem ftw_view {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) (A : Finset (ZMod 5))
    (hall : ∀ j, ∃ e ∈ A, c j = x + e) (hex : ∀ e ∈ A, ∃ j, c j = x + e) (d : ZMod 5)
    (o : Bool) : view .none c (x + d) o = fun z => if d + sign o * z ∈ A then 1 else 0 := by
  exact Shared.view_none_zmod5 c x A hall hex d o

/-- If the occupied offsets from `x` are exactly `A` (hypotheses `hall` and `hex`), robot `a` is at `x + d` (hypothesis `ha`), and the offset `e` satisfies `d + sign o * (alg.move 5 (fun z => if d + sign o * z ∈ A then 1 else 0)).delta = e` (hypothesis `he`, using the view function given by `ftw_view`), then the actual destination is `x + e`. -/
theorem ftw_dest (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (x d e : ZMod 5)
    (A : Finset (ZMod 5)) (a : Fin alg.robots) (o : Bool)
    (hall : ∀ j, ∃ e ∈ A, c j = x + e) (hex : ∀ e ∈ A, ∃ j, c j = x + e) (ha : c a = x + d)
    (he : d + sign o * (alg.move 5 (fun z => if d + sign o * z ∈ A then 1 else 0)).delta = e) :
    x + e = dest .none alg c o a := by
  show x + e = c a + sign o * (alg.move 5 (view .none c (c a) o)).delta
  rw [ha, ftw_view c x A hall hex d o, ← he]
  ring

/-- Discharge the destination-offset equation of `ftw_dest` through a predicate `P`: if `d + sign o * z ∈ A` is equivalent to `P z` for every `z` (hypothesis `hP`), if `alg.move 5` applied to the indicator of `P` is `m` (hypothesis `hm`), and if `d + sign o * m.delta = e` (hypothesis `hd`), then the same equation holds for the view function built from `A`. The instance `[DecidablePred P]` makes the indicator of `P` well-defined. -/
theorem ftw_he (alg : RingProgram) (d e : ZMod 5) (A : Finset (ZMod 5)) (o : Bool)
    (P : ZMod 5 → Prop) [DecidablePred P] (m : Move) (hP : ∀ z, (d + sign o * z ∈ A) ↔ P z)
    (hm : alg.move 5 (fun z => if P z then 1 else 0) = m) (hd : d + sign o * m.delta = e) :
    d + sign o * (alg.move 5 (fun z => if d + sign o * z ∈ A then 1 else 0)).delta = e := by
  rw [show (fun z => if d + sign o * z ∈ A then 1 else 0) = (fun z => if P z then (1 : ℕ) else 0)
    from funext fun z => if_congr (hP z) rfl rfl, hm]
  exact hd

/-- For a group `gj < 5` and flags `δ z : Bool`, under the hypotheses `(0 < gj → δ = false)` and `(gj = 0 → δ = false)` (together forcing `δ = false`), the relative position `ftwF gj δ z` lies in `{0, 1, 3}`. This is the table of occupied offsets used for the group-`0` robot in `ftw_core`. -/
theorem ftw_tab0 : ∀ gj, gj < 5 → ∀ δ z : Bool, (0 < gj → δ = false) → (gj = 0 → δ = false) →
    ftwF gj δ z ∈ ({0, 1, 3} : Finset (ZMod 5)) := by decide

/-- For a group `gj < 5` and flags `δ z : Bool`, under the hypotheses `(gj < 1 → δ = true)` and `(1 < gj → δ = false)`, the relative position `ftwF gj δ z` lies in `{0, 1, 2, 3}`. The flag `δ` is forced for groups below and above `1`, and is free for group `1` itself. -/
theorem ftw_tab1 : ∀ gj, gj < 5 → ∀ δ z : Bool, (gj < 1 → δ = true) → (1 < gj → δ = false) →
    ftwF gj δ z ∈ ({0, 1, 2, 3} : Finset (ZMod 5)) := by decide

/-- For a group `gj < 5` and flags `δ z : Bool`, under the hypotheses `(gj < 2 → δ = true)` and `(2 < gj → δ = false)`, the relative position `ftwF gj δ z` lies in `{0, 1, 2, 3}`. The flag `δ` is forced for groups below and above `2`, and is free for group `2` itself. -/
theorem ftw_tab2 : ∀ gj, gj < 5 → ∀ δ z : Bool, (gj < 2 → δ = true) → (2 < gj → δ = false) →
    ftwF gj δ z ∈ ({0, 1, 2, 3} : Finset (ZMod 5)) := by decide

theorem ftw_tab3 : ∀ gj, gj < 5 → ∀ δ z : Bool, (gj < 3 → δ = true) → (3 ≤ gj → δ = false) →
    ftwF gj δ z ∈ ({0, 2, 3} : Finset (ZMod 5)) := by decide

theorem ftw_tab4 : ∀ gj, gj < 5 → ∀ δ z : Bool, (gj < 4 → δ = true) →
    ftwF gj δ z ∈ ({0, 2, 3, 4} : Finset (ZMod 5)) := by decide

theorem ftw_sep : ∀ δ1 δ3 z : Bool, (δ3 = true → δ1 = true) → ftwF 0 δ1 z ≠ ftwF 3 δ3 z := by
  decide

theorem ftw_core {n : ℕ} (h5 : n = 5) (alg : RingProgram) (hk : 0 < alg.robots)
    (s : Fin alg.robots → ZMod n) (g : Fin alg.robots → ℕ) (π : Equiv.Perm (Fin alg.robots))
    (hmono : Monotone (g ∘ π))
    (hg : ∀ j, (g j = 0 ∧ s j = 3) ∨ (g j = 1 ∧ s j = 0) ∨ (g j = 2 ∧ s j = 1) ∨
      (g j = 3 ∧ s j = 0) ∨ (g j = 4 ∧ s j = 3))
    (hu0 : ∀ i j, g i = 0 → g j = 0 → i = j) (hu3 : ∀ i j, g i = 3 → g j = 3 → i = j)
    (c1 p1 q c' : Fin alg.robots) (hc1 : g c1 = 0) (hp1 : g p1 = 3) (hq : g q = 2)
    (hc' : g c' = 4)
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hadj : (alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay))
    (htow : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) :
    ∃ orient : ℕ → Fin alg.robots → Bool,
      (∀ t, ftwPos s g π (t + 1) (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) =
        dest .none alg (ftwPos s g π t) (orient t (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩))
          (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩)) ∧
      ∀ t, ¬ Gathered (ftwPos s g π t) := by
  subst h5
  obtain ⟨bV, hV1, hV2⟩ : ∃ b : Bool,
      (b = true → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd) ∧
      (b = false → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) := by
    rcases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with _ | _ | _
    · exact absurd hmv h3
    · exact ⟨false, fun h => absurd h (by decide), fun _ => rfl⟩
    · exact ⟨true, fun _ => rfl, fun h => absurd h (by decide)⟩
  obtain ⟨bA, hA4, hA1⟩ : ∃ b : Bool,
      (b = true → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay) ∧
      (b = false → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) := by
    rcases hadj with h | h
    · exact ⟨false, fun h' => absurd h' (by decide), fun _ => h⟩
    · exact ⟨true, fun _ => h, fun h' => absurd h' (by decide)⟩
  obtain ⟨bT, hT3, hT2⟩ : ∃ b : Bool,
      (b = true → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) ∧
      (b = false → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) := by
    rcases htow with h | h
    · exact ⟨false, fun h' => absurd h' (by decide), fun _ => h⟩
    · exact ⟨true, fun _ => h, fun h' => absurd h' (by decide)⟩
  have relt := ftw_relt s g π hg
  have hgj : ∀ j, g j < 5 := fun j => by
    rcases hg j with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  refine ⟨fun t j => if g j = 0 ∨ g j = 3 then bV else if g j = 1 ∧ t / alg.robots = 0 then bA
    else bT, fun t => ?_, fun t hgat => ?_⟩
  · have hidx := ftw_idx hk π g hmono t
    have hai : (π.symm (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩)).val = t % alg.robots := by simp
    have relA' : ftwPos s g π (t + 1) (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) =
        -((t / alg.robots : ℕ) : ZMod 5) +
          ftwF (g (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩)) true (decide (t / alg.robots = 0)) :=
      ftw_rel s g π hg (t + 1) _ _ true (by rw [ftwM_succ hk, if_pos rfl]; simp [ftwM])
    have relj := relt t
    generalize ha : π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ = a at hidx hai relA'
    have ha0 : decide ((π.symm a).val < t % alg.robots) = false := decide_eq_false (by omega)
    have relA := relj a
    rw [ha0] at relA
    have hlt : ∀ j, g j < g a → decide ((π.symm j).val < t % alg.robots) = true :=
      fun j h => decide_eq_true ((hidx j).1 h)
    have hgt : ∀ j, g a < g j → decide ((π.symm j).val < t % alg.robots) = false :=
      fun j h => decide_eq_false ((hidx j).2 h)
    generalize hz : decide (t / alg.robots = 0) = z at relj relA relA'
    generalize hx : -((t / alg.robots : ℕ) : ZMod 5) = x at relj relA relA'
    beta_reduce
    rw [relA']
    rcases hg a with ⟨hG, -⟩ | ⟨hG, -⟩ | ⟨hG, -⟩ | ⟨hG, -⟩ | ⟨hG, -⟩
    · -- the first robot on the isolated node: `V3`, sent to `-1`
      rw [if_pos (Or.inl hG)]
      have hE : ftwF (g a) true z = 2 := by rw [hG]; simp [ftwF]
      rw [hE]
      refine ftw_dest alg _ x 3 2 {0, 1, 3} a bV (fun j => ⟨_, ftw_tab0 (g j) (hgj j) _ z
        (fun h => hgt j (by omega)) (fun h => by rw [hu0 j a h hG]; exact ha0), relj j⟩) ?_
        (by rw [relA, hG]; simp [ftwF]) ?_
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨p1, by rw [relj p1, hp1, hgt p1 (by omega)]; simp [ftwF]⟩
        · exact ⟨q, by rw [relj q, hq, hgt q (by omega)]; simp [ftwF]⟩
        · exact ⟨a, by rw [relA, hG]; simp [ftwF]⟩
      · cases bV
        · exact ftw_he alg 3 2 _ false (fun z => z = 0 ∨ z = 2 ∨ z = 3) .fwd (by decide)
            (hV2 rfl) (by decide)
        · exact ftw_he alg 3 2 _ true (fun z => z = 0 ∨ z = 2 ∨ z = 3) .bwd (by decide)
            (hV1 rfl) (by decide)
    · -- the extra robots on `0`: frozen in round 0, toward afterwards
      have hE : ftwF (g a) true z = 0 := by rw [hG]; simp [ftwF]
      rw [hE, if_neg (by omega)]
      have hall : ∀ j, ∃ e ∈ ({0, 1, 2, 3} : Finset (ZMod 5)), ftwPos s g π t j = x + e :=
        fun j => ⟨_, ftw_tab1 (g j) (hgj j) _ z (fun h => hlt j (by omega))
          (fun h => hgt j (by omega)), relj j⟩
      have hex : ∀ e ∈ ({0, 1, 2, 3} : Finset (ZMod 5)), ∃ j, ftwPos s g π t j = x + e := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨p1, by rw [relj p1, hp1, hgt p1 (by omega)]; simp [ftwF]⟩
        · exact ⟨q, by rw [relj q, hq, hgt q (by omega)]; simp [ftwF]⟩
        · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [ftwF]⟩
        · exact ⟨c', by rw [relj c', hc', hgt c' (by omega)]; simp [ftwF]⟩
      cases z
      · rw [if_neg (fun h => of_decide_eq_false hz h.2)]
        refine ftw_dest alg _ x 1 0 _ a bT hall hex (by rw [relA, hG]; simp [ftwF]) ?_
        cases bT
        · exact ftw_he alg 1 0 _ false (fun z => z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) .fwd (by decide)
            (hT2 rfl) (by decide)
        · exact ftw_he alg 1 0 _ true (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4) .bwd (by decide)
            (hT3 rfl) (by decide)
      · rw [if_pos ⟨hG, of_decide_eq_true hz⟩]
        refine ftw_dest alg _ x 0 0 _ a bA hall hex (by rw [relA, hG]; simp [ftwF]) ?_
        cases bA
        · exact ftw_he alg 0 0 _ false (fun z => z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4) .stay (by decide)
            (hA1 rfl) (by decide)
        · exact ftw_he alg 0 0 _ true (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) .stay (by decide)
            (hA4 rfl) (by decide)
    · -- the robots on `1`: toward the hole
      have hE : ftwF (g a) true z = 0 := by rw [hG]; simp [ftwF]
      rw [hE, if_neg (by omega), if_neg (fun h => absurd h.1 (by omega))]
      refine ftw_dest alg _ x 1 0 {0, 1, 2, 3} a bT (fun j => ⟨_, ftw_tab2 (g j) (hgj j) _ z
        (fun h => hlt j (by omega)) (fun h => hgt j (by omega)), relj j⟩) ?_
        (by rw [relA, hG]; simp [ftwF]) ?_
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨p1, by rw [relj p1, hp1, hgt p1 (by omega)]; simp [ftwF]⟩
        · exact ⟨a, by rw [relA, hG]; simp [ftwF]⟩
        · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [ftwF]⟩
        · exact ⟨c', by rw [relj c', hc', hgt c' (by omega)]; simp [ftwF]⟩
      · cases bT
        · exact ftw_he alg 1 0 _ false (fun z => z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) .fwd (by decide)
            (hT2 rfl) (by decide)
        · exact ftw_he alg 1 0 _ true (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4) .bwd (by decide)
            (hT3 rfl) (by decide)
    · -- the chosen robot on `0`, now isolated: `V3`, sent to `-1`
      rw [if_pos (Or.inr hG)]
      have hE : ftwF (g a) true z = 4 := by rw [hG]; simp [ftwF]
      rw [hE]
      refine ftw_dest alg _ x 0 4 {0, 2, 3} a bV (fun j => ⟨_, ftw_tab3 (g j) (hgj j) _ z
        (fun h => hlt j (by omega)) (fun h => by
          rcases Nat.lt_or_eq_of_le h with h' | h'
          · exact hgt j (by omega)
          · rw [hu3 j a h'.symm hG]; exact ha0), relj j⟩) ?_
        (by rw [relA, hG]; simp [ftwF]) ?_
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨a, by rw [relA, hG]; simp [ftwF]⟩
        · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [ftwF]⟩
        · exact ⟨c', by rw [relj c', hc', hgt c' (by omega)]; simp [ftwF]⟩
      · cases bV
        · exact ftw_he alg 0 4 _ false (fun z => z = 0 ∨ z = 2 ∨ z = 3) .fwd (by decide)
            (hV2 rfl) (by decide)
        · exact ftw_he alg 0 4 _ true (fun z => z = 0 ∨ z = 2 ∨ z = 3) .bwd (by decide)
            (hV1 rfl) (by decide)
    · -- the other robots on the isolated node: toward the hole
      have hE : ftwF (g a) true z = 2 := by rw [hG]; simp [ftwF]
      rw [hE, if_neg (by omega), if_neg (fun h => absurd h.1 (by omega))]
      refine ftw_dest alg _ x 3 2 {0, 2, 3, 4} a bT (fun j => ⟨_, ftw_tab4 (g j) (hgj j) _ z
        (fun h => hlt j (by omega)), relj j⟩) ?_
        (by rw [relA, hG]; simp [ftwF]) ?_
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨q, by rw [relj q, hq, hlt q (by omega)]; simp [ftwF]⟩
        · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [ftwF]⟩
        · exact ⟨a, by rw [relA, hG]; simp [ftwF]⟩
        · exact ⟨p1, by rw [relj p1, hp1, hlt p1 (by omega)]; simp [ftwF]⟩
      · cases bT
        · exact ftw_he alg 3 2 _ false (fun z => z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) .fwd (by decide)
            (hT2 rfl) (by decide)
        · exact ftw_he alg 3 2 _ true (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4) .bwd (by decide)
            (hT3 rfl) (by decide)
  · have e := hgat c1 p1
    rw [relt t c1, relt t p1, hc1, hp1] at e
    have e' := add_left_cancel e
    have hcp : (π.symm c1).val < (π.symm p1).val := by
      by_contra h
      push_neg at h
      have := hmono (Fin.le_iff_val_le_val.mpr h : π.symm p1 ≤ π.symm c1)
      simp only [Function.comp, Equiv.apply_symm_apply] at this
      omega
    have himp : decide ((π.symm p1).val < t % alg.robots) = true →
        decide ((π.symm c1).val < t % alg.robots) = true := by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      omega
    exact ftw_sep _ _ _ himp e'

theorem fiveTower_moveT_towardManyFarToward (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hadj : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay))
    (hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hF3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .stay)
    (htow : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨i1, hi1⟩, -⟩ := hn
  obtain ⟨C, D, hCD, hC, hD⟩ := hc
  have hk : 0 < alg.robots := Fin.pos C
  have hne : ∀ m : ℕ, m = 5 → (3 : ZMod m) ≠ 0 ∧ (3 : ZMod m) ≠ 1 ∧ (1 : ZMod m) ≠ 0 := by
    rintro m rfl
    decide
  obtain ⟨h30, h31, h10⟩ := hne w.n h5
  let s := w.start alg.robots
  let g : Fin alg.robots → ℕ := fun j =>
    if j = C then 0 else if s j = 0 then (if j = i0 then 3 else 1) else if s j = 1 then 2 else 4
  have hg : ∀ j, (g j = 0 ∧ s j = 3) ∨ (g j = 1 ∧ s j = 0) ∨ (g j = 2 ∧ s j = 1) ∨
      (g j = 3 ∧ s j = 0) ∨ (g j = 4 ∧ s j = 3) := by
    intro j
    by_cases hjC : j = C
    · subst hjC
      exact Or.inl ⟨by simp [g], hC⟩
    · rcases hall j with h | h | h
      · by_cases hj0 : j = i0
        · subst hj0
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [g, hjC, s, h], h⟩)))
        · exact Or.inr (Or.inl ⟨by simp [g, hjC, s, h, hj0], h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by simp [g, hjC, s, h, h10], h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [g, hjC, s, h, h30, h31], h⟩)))
  have hC0 : ∀ l, g l = 0 → l = C := by
    intro l hl
    by_contra hlC
    simp only [g, if_neg hlC] at hl
    split_ifs at hl <;> try omega
  have hI3 : ∀ l, g l = 3 → l = i0 := by
    intro l hl
    by_contra hl0
    by_cases hlC : l = C
    · subst hlC
      simp [g] at hl
    · simp only [g, if_neg hlC, if_neg hl0] at hl
      split_ifs at hl <;> omega
  have hi0C : i0 ≠ C := fun h => h30 (by rw [← hC, ← h]; exact hi0)
  have hi1C : i1 ≠ C := fun h => h31 (by rw [← hC, ← h]; exact hi1)
  have hc1 : g C = 0 := by simp [g]
  have hp1 : g i0 = 3 := by simp [g, hi0C, s, hi0]
  have hq : g i1 = 2 := by simp [g, hi1C, s, hi1, h10]
  have hc' : g D = 4 := by simp [g, Ne.symm hCD, s, hD, h30, h31]
  let π := Tuple.sort g
  obtain ⟨orient, hstep, hng⟩ := ftw_core h5 alg hk s g π (Tuple.monotone_sort g) hg
    (fun i j hi hj => (hC0 i hi).trans (hC0 j hj).symm)
    (fun i j hi hj => (hI3 i hi).trans (hI3 j hj).symm) C i0 i1 D hc1 hp1 hq hc' h3 hadj htow
  refine ⟨{ pos := ftwPos s g π
            active := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩}
            orient := orient
            start := ftwPos_zero s g π
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := hj
    rw [hm, hj']
    exact hstep t
  · exact ftwPos_idle hk s g π t j (fun h => hj (Set.mem_singleton_iff.mpr h))
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, fun a t => ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩⟩,
      ⟨π, fun t j htj => ?_⟩⟩
    · have := Nat.le_mul_of_pos_left t hk
      omega
    · have hfin : (⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk⟩ :
          Fin alg.robots) = π.symm a :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (π.symm a).isLt])
      show a = π ⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk⟩
      rw [hfin]
      exact (π.apply_symm_apply a).symm
    · show ({π ⟨t % alg.robots, Nat.mod_lt _ hk⟩} : Set (Fin alg.robots)) = {π j}
      rw [show (⟨t % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = j from Fin.ext htj]
  · exact not_gathers_of_forall hng

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
