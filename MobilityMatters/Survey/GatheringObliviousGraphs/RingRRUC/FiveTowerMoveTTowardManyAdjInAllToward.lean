module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FacIdx
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FacView

@[expose] public section

/-!
# The 5-ring tower start, pair robots only toward, two or more robots on 3, hole-neighbours always move and can step in: case AllToward

Piece of hub task 1539 (`RingRRUC.fiveTower_moveT_towardManyAdjIn`, via 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Pair robots only move toward the partner (`move V1 = fwd`, `move V2 = bwd`); the robot on `3` (`V3 = {0,2,3}`) moves.  Four-node views: `M1 = {0,2,3,4}` / `M4 = {0,1,2,3}` (robot next to the hole; here never stay, and `M1 = fwd` or `M4 = bwd`, so the adversary can make it step INTO the hole), `M2 = {0,1,3,4}` / `M3 = {0,1,2,4}` (robot two steps from the hole: `M2`/`fwd`, `M3`/`bwd` step toward the hole, `M2`/`bwd`, `M3`/`fwd` cross).  Full view `F = {0,1,2,3,4}` (symmetric: the adversary picks the side of a move).

Case of this file: every robot moves in every configuration with four or five occupied nodes (full view, hole-neighbour views, far views never stay); hole-neighbours can be sent into the hole, far robots can be sent toward the hole, robots in the full configuration to either side.  A far robot alone on its node empties it (three occupied nodes: unknown three-node views), and with five robots the full configuration has only singletons, so the adversary must time the moves (or handle the three-node / two-node views reached).  HARD (unbounded team): split further by the views reached (three consecutive nodes, two nodes), with an explicit adversary per case.  Check small teams first (`ownscratch/lane1/search.py`, `ownscratch/lane3/s1403/tree2.py`).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjInAllToward` | proof obligation |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Proof: a modified first round, then the rotating run of the sibling FarToward

Groups: `0` one robot `C` on `3`; `1` the robots on `1`; `2` one robot `b` on `0`; `3` the other
robots on `0`; `4` the other robots on `3`.  The round-robin order lists the groups in this
order.  Round 0: `C` sees `V3` and goes to `4` (hole `2`); the robots on `1` step into the hole
(`hin` for the first, the full view `F` after it); `b` steps into the new hole `1` (`hin`); the
other robots on `0` go to `4` (full view); the other robots on `3` are far from the hole `0` and
step toward it, to `4` (`htow`).  After round 0 the configuration is the rotating shape of
`RingRRUC.fiveTower_moveT_towardManyFarToward` (offset `1`), and from then on every robot steps
by `-1` per round (`V3` for `C` and `b`, toward-moves for the others).  A robot that has moved
`m >= 1` times is on `G(g) - m` (`G = 0, 3, 2, 0, 0` by group); `C` and `b` never share a node.
Only `h3`, `hin`, `hF` and `htow` are used.
-/

/-- The number of moves made by robot `j` before round `t`, under the order `π`. -/
def fatM (k : ℕ) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) : ℕ :=
  t / k + if (π.symm j).val < t % k then 1 else 0

/-- Step `fatM` forward by one activation. With `hk : 0 < k`, the robot activated at step `t` is `π ⟨t % k, Nat.mod_lt _ hk⟩`; the move count of `j` increases by `1` exactly when `j` is that robot, and is unchanged otherwise. -/
theorem fatM_succ {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    fatM k π (t + 1) j = fatM k π t j + if j = π ⟨t % k, Nat.mod_lt _ hk⟩ then 1 else 0 := by
  have hiff : j = π ⟨t % k, Nat.mod_lt _ hk⟩ ↔ (π.symm j).val = t % k := by
    rw [← Equiv.symm_apply_eq, Fin.ext_iff]
  rw [if_congr hiff rfl rfl]
  unfold fatM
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

/-- Relate group order to the order of activation in the current round. Under `hmono : Monotone (g ∘ π)`, groups are nondecreasing along `π`; hence, if `g j` is below the group of the robot activated at step `t`, `j` has already been activated in this round, i.e. `(π.symm j).val < t % k`, while if that robot's group is below `g j`, `j` has not yet been activated, i.e. `¬ (π.symm j).val < t % k`. -/
theorem fat_idx {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (g : Fin k → ℕ)
    (hmono : Monotone (g ∘ π)) (t : ℕ) (j : Fin k) :
    (g j < g (π ⟨t % k, Nat.mod_lt _ hk⟩) → (π.symm j).val < t % k) ∧
    (g (π ⟨t % k, Nat.mod_lt _ hk⟩) < g j → ¬ (π.symm j).val < t % k) :=
  Shared.perm_idx_cmp hk π g hmono t j

/-- Compute the multiplicity-free view from `x + d`. The hypotheses `hall` and `hex` say the offsets of the robots `c j` from `x` are exactly the finset `A`: every robot is at `x + e` for some `e ∈ A`, and every `e ∈ A` occurs. The view in orientation `o` is then the indicator of `d + sign o * z ∈ A`. -/
theorem fat_view {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) (A : Finset (ZMod 5))
    (hall : ∀ j, ∃ e ∈ A, c j = x + e) (hex : ∀ e ∈ A, ∃ j, c j = x + e) (d : ZMod 5)
    (o : Bool) : view .none c (x + d) o = fun z => if d + sign o * z ∈ A then 1 else 0 := by
  exact Shared.view_none_zmod5 c x A hall hex d o

/-- Compute the destination of robot `a` from the offset description of its configuration. As in `fat_view`, `hall` and `hex` say the robot offsets from `x` are exactly `A`; `ha` puts `a` at `x + d`, and `he` says that stepping by the program's move on the indicator view for `A` from offset `d` in orientation `o` lands at offset `e`. Hence `dest .none alg c o a = x + e`. -/
theorem fat_dest (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (x d e : ZMod 5)
    (A : Finset (ZMod 5)) (a : Fin alg.robots) (o : Bool)
    (hall : ∀ j, ∃ e ∈ A, c j = x + e) (hex : ∀ e ∈ A, ∃ j, c j = x + e) (ha : c a = x + d)
    (he : d + sign o * (alg.move 5 (fun z => if d + sign o * z ∈ A then 1 else 0)).delta = e) :
    x + e = dest .none alg c o a := by
  show x + e = c a + sign o * (alg.move 5 (view .none c (c a) o)).delta
  rw [ha, fat_view c x A hall hex d o, ← he]
  ring

/-- Transfer a computed move from a predicate view to the finset-indicator view. The hypothesis `hP` identifies `d + sign o * z ∈ A` with `P z` for every `z`, `hm` gives the program's move on the `P`-indicator as `m`, and `hd` says stepping by `m.delta` from `d` in orientation `o` lands at `e`. The same landing offset `e` therefore holds for the `A`-indicator view. -/
theorem fat_he (alg : RingProgram) (d e : ZMod 5) (A : Finset (ZMod 5)) (o : Bool)
    (P : ZMod 5 → Prop) [DecidablePred P] (m : Move) (hP : ∀ z, (d + sign o * z ∈ A) ↔ P z)
    (hm : alg.move 5 (fun z => if P z then 1 else 0) = m) (hd : d + sign o * m.delta = e) :
    d + sign o * (alg.move 5 (fun z => if d + sign o * z ∈ A then 1 else 0)).delta = e := by
  rw [show (fun z => if d + sign o * z ∈ A then 1 else 0) = (fun z => if P z then (1 : ℕ) else 0)
    from funext fun z => if_congr (hP z) rfl rfl, hm]
  exact hd

/-- The node of a robot of group `g` after its first move, before the round count. -/
def fatG {n : ℕ} (g : ℕ) : ZMod n := if g = 1 then 3 else if g = 2 then 2 else 0

/-- The positions of the run: the start until the first move, then `G(g) - m` after `m` moves. -/
def fatPos {n k : ℕ} (s : Fin k → ZMod n) (g : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (t : ℕ)
    (j : Fin k) : ZMod n :=
  if fatM k π t j = 0 then s j else fatG (g j) - (fatM k π t j : ZMod n)

/-- The position relative to `-r` (round `r`), by group, done flag and `r = 0`. -/
def fatF (g : ℕ) (δ z : Bool) : ZMod 5 :=
  if δ then (if g = 1 then 2 else if g = 2 then 1 else 4)
  else if z then (if g = 1 then 1 else if g = 2 ∨ g = 3 then 0 else 3)
  else (if g = 1 then 3 else if g = 2 then 2 else 0)

/-- At round `0` no robot has moved, so `fatPos s g π 0` is the starting configuration `s` itself. -/
theorem fatPos_zero {n k : ℕ} (s : Fin k → ZMod n) (g : Fin k → ℕ) (π : Equiv.Perm (Fin k)) :
    fatPos s g π 0 = s := by
  funext j
  simp [fatPos, fatM]

/-- A robot that is not activated at step `t` does not move. With `hk : 0 < k`, `hj` says `j ≠ π ⟨t % k, Nat.mod_lt _ hk⟩`, the robot activated at that step, so `fatPos s g π (t + 1) j = fatPos s g π t j`. -/
theorem fatPos_idle {n k : ℕ} (hk : 0 < k) (s : Fin k → ZMod n) (g : Fin k → ℕ)
    (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) (hj : j ≠ π ⟨t % k, Nat.mod_lt _ hk⟩) :
    fatPos s g π (t + 1) j = fatPos s g π t j := by
  unfold fatPos
  rw [fatM_succ hk, ite_eq_right hj, add_zero]

/-- Express `fatPos` relative to `-r` in the five-node ring. The hypothesis `hg` fixes the start `s j` by group: `g j = 0` with `s j = 3`, `g j = 1` with `s j = 1`, `g j = 2` or `g j = 3` with `s j = 0`, or `g j = 4` with `s j = 3`. The hypothesis `hM` writes the move count as `r + if δ then 1 else 0`; the position is then `-(r : ZMod 5) + fatF (g j) δ (decide (r = 0))`, where the third argument records whether `r = 0`. -/
theorem fat_rel {k : ℕ} (s : Fin k → ZMod 5) (g : Fin k → ℕ) (π : Equiv.Perm (Fin k))
    (hg : ∀ j, (g j = 0 ∧ s j = 3) ∨ (g j = 1 ∧ s j = 1) ∨ (g j = 2 ∧ s j = 0) ∨
      (g j = 3 ∧ s j = 0) ∨ (g j = 4 ∧ s j = 3))
    (t : ℕ) (j : Fin k) (r : ℕ) (δ : Bool) (hM : fatM k π t j = r + if δ then 1 else 0) :
    fatPos s g π t j = -(r : ZMod 5) + fatF (g j) δ (decide (r = 0)) := by
  unfold fatPos
  rw [hM]
  rcases hg j with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
    cases δ <;> by_cases hr : r = 0
  all_goals first
    | (subst hr; decide)
    | (have hr' : 0 < r := Nat.pos_of_ne_zero hr
       simp [hr, fatF, fatG]
       try (generalize (r : ZMod 5) = y
            revert y
            decide))

/-- The instance of `fat_rel` at the round count `r = t / k`. Under the same group/start hypothesis `hg`, the extra-move flag `δ` is `decide ((π.symm j).val < t % k)` (whether `j` has already been activated in the current round) and the third argument of `fatF` is `decide (t / k = 0)`. -/
theorem fat_relt {k : ℕ} (s : Fin k → ZMod 5) (g : Fin k → ℕ) (π : Equiv.Perm (Fin k))
    (hg : ∀ j, (g j = 0 ∧ s j = 3) ∨ (g j = 1 ∧ s j = 1) ∨ (g j = 2 ∧ s j = 0) ∨
      (g j = 3 ∧ s j = 0) ∨ (g j = 4 ∧ s j = 3)) (t : ℕ) (j : Fin k) :
    fatPos s g π t j = -((t / k : ℕ) : ZMod 5) +
      fatF (g j) (decide ((π.symm j).val < t % k)) (decide (t / k = 0)) :=
  fat_rel s g π hg t j _ _ (by unfold fatM; simp)

/-- Possible values of `fatF gj δ false` for `gj < 5` when `δ` is forced to `false`: by the hypotheses, `δ = false` when `0 < gj` and also when `gj = 0`. The value then lies in `{0, 2, 3}`. -/
theorem fat_tA0 : ∀ gj, gj < 5 → ∀ δ : Bool, (0 < gj → δ = false) → (gj = 0 → δ = false) →
    fatF gj δ false ∈ ({0, 2, 3} : Finset (ZMod 5)) := by decide

/-- Possible values of `fatF gj δ false` for `gj < 5` under the activation pattern `δ = true` when `gj < 1` and `δ = false` when `1 < gj`. The value then lies in `{0, 2, 3, 4}`. -/
theorem fat_tA1 : ∀ gj, gj < 5 → ∀ δ : Bool, (gj < 1 → δ = true) → (1 < gj → δ = false) →
    fatF gj δ false ∈ ({0, 2, 3, 4} : Finset (ZMod 5)) := by decide

/-- Possible values of `fatF gj δ false` for `gj < 5` under the activation pattern `δ = true` when `gj < 2` and `δ = false` when `2 < gj` or when `gj = 2`. The value then lies in `{0, 2, 4}`. -/
theorem fat_tA2 : ∀ gj, gj < 5 → ∀ δ : Bool, (gj < 2 → δ = true) → (2 < gj → δ = false) →
    (gj = 2 → δ = false) → fatF gj δ false ∈ ({0, 2, 4} : Finset (ZMod 5)) := by decide

theorem fat_tA3 : ∀ gj, gj < 5 → ∀ δ : Bool, (gj < 3 → δ = true) →
    fatF gj δ false ∈ ({0, 1, 2, 4} : Finset (ZMod 5)) := by decide

theorem fat_tB0 : ∀ gj, gj < 5 → ∀ δ : Bool, (0 < gj → δ = false) → (gj = 0 → δ = false) →
    fatF gj δ true ∈ ({0, 1, 3} : Finset (ZMod 5)) := by decide

theorem fat_tB1 : ∀ gj, gj < 5 → ∀ δ : Bool, (gj < 1 → δ = true) → (1 < gj → δ = false) →
    (gj = 1 → δ = false) → fatF gj δ true ∈ ({0, 1, 3, 4} : Finset (ZMod 5)) := by decide

theorem fat_tB2 : ∀ gj, gj < 5 → ∀ δ : Bool, (gj < 2 → δ = true) → (2 < gj → δ = false) →
    (gj = 2 → δ = false) → fatF gj δ true ∈ ({0, 2, 3, 4} : Finset (ZMod 5)) := by decide

theorem fat_tB4 : ∀ gj, gj < 5 → ∀ δ : Bool, (gj < 4 → δ = true) →
    fatF gj δ true ∈ ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide

theorem fat_full : ∀ y : ZMod 5, y ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 5)) := by decide

theorem fat_sep : ∀ δ1 δ2 z : Bool, fatF 0 δ1 z ≠ fatF 2 δ2 z := by decide

theorem fat_core {n : ℕ} (h5 : n = 5) (alg : RingProgram) (hk : 0 < alg.robots)
    (s : Fin alg.robots → ZMod n) (g : Fin alg.robots → ℕ) (π : Equiv.Perm (Fin alg.robots))
    (hmono : Monotone (g ∘ π))
    (hg : ∀ j, (g j = 0 ∧ s j = 3) ∨ (g j = 1 ∧ s j = 1) ∨ (g j = 2 ∧ s j = 0) ∨
      (g j = 3 ∧ s j = 0) ∨ (g j = 4 ∧ s j = 3))
    (hu0 : ∀ i j, g i = 0 → g j = 0 → i = j) (hu2 : ∀ i j, g i = 2 → g j = 2 → i = j)
    (c1 q p1 c' : Fin alg.robots) (hc1 : g c1 = 0) (hq : g q = 1) (hp1 : g p1 = 2)
    (hc' : g c' = 4)
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hin : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd)
    (hF : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (htow : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) :
    ∃ orient : ℕ → Fin alg.robots → Bool,
      (∀ t, fatPos s g π (t + 1) (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) =
        dest .none alg (fatPos s g π t) (orient t (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩))
          (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩)) ∧
      ∀ t, ¬ Gathered (fatPos s g π t) := by
  subst h5
  obtain ⟨bV, hV1, hV2⟩ : ∃ b : Bool,
      (b = true → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd) ∧
      (b = false → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) := by
    rcases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with _ | _ | _
    · exact absurd hmv h3
    · exact ⟨false, fun h => absurd h (by decide), fun _ => rfl⟩
    · exact ⟨true, fun _ => rfl, fun h => absurd h (by decide)⟩
  obtain ⟨bF, hFf, hFb⟩ : ∃ b : Bool,
      (b = true → alg.move 5
        (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) ∧
      (b = false → alg.move 5
        (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) := by
    rcases hmv : alg.move 5
        (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) with _ | _ | _
    · exact absurd hmv hF
    · exact ⟨true, fun _ => rfl, fun h => absurd h (by decide)⟩
    · exact ⟨false, fun h => absurd h (by decide), fun _ => rfl⟩
  obtain ⟨bI, hI1, hI4⟩ : ∃ b : Bool,
      (b = true → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) ∧
      (b = false → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd) := by
    rcases hin with h | h
    · exact ⟨true, fun _ => h, fun h' => absurd h' (by decide)⟩
    · exact ⟨false, fun h' => absurd h' (by decide), fun _ => h⟩
  obtain ⟨bT, hT3, hT2⟩ : ∃ b : Bool,
      (b = true → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) ∧
      (b = false → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) := by
    rcases htow with h | h
    · exact ⟨false, fun h' => absurd h' (by decide), fun _ => h⟩
    · exact ⟨true, fun _ => h, fun h' => absurd h' (by decide)⟩
  have relt := fat_relt s g π hg
  have hgj : ∀ j, g j < 5 := fun j => by
    rcases hg j with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  refine ⟨fun t j => if t / alg.robots = 0 then
      (if g j = 0 then !bV else if g j = 1 then
        (if ∃ i, g i = 1 ∧ (π.symm i).val < t % alg.robots then bF else bI)
       else if g j = 2 then bI else if g j = 3 then !bF else !bT)
    else (if g j = 0 ∨ g j = 2 then bV else bT), fun t => ?_, fun t hgat => ?_⟩
  · have hidx := fat_idx hk π g hmono t
    have hai : (π.symm (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩)).val = t % alg.robots := by simp
    have relA' : fatPos s g π (t + 1) (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) =
        -((t / alg.robots : ℕ) : ZMod 5) +
          fatF (g (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩)) true (decide (t / alg.robots = 0)) :=
      fat_rel s g π hg (t + 1) _ _ true (by rw [fatM_succ hk, ite_eq_left rfl]; simp [fatM])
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
    · -- `C`, the first robot on `3`
      have hE : fatF (g a) true z = 4 := by rw [hG]; cases z <;> simp [fatF]
      rw [hE]
      cases z
      · rw [ite_eq_right (of_decide_eq_false hz), ite_eq_left (Or.inl hG)]
        refine fat_dest alg _ x 0 4 {0, 2, 3} a bV (fun j => ⟨_, fat_tA0 (g j) (hgj j) _
          (fun h => hgt j (by omega)) (fun h => by rw [hu0 j a h hG]; exact ha0), relj j⟩) ?_
          (by rw [relA, hG]; simp [fatF]) ?_
        · intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact ⟨a, by rw [relA, hG]; simp [fatF]⟩
          · exact ⟨p1, by rw [relj p1, hp1, hgt p1 (by omega)]; simp [fatF]⟩
          · exact ⟨q, by rw [relj q, hq, hgt q (by omega)]; simp [fatF]⟩
        · cases bV
          · exact fat_he alg 0 4 _ false (fun z => z = 0 ∨ z = 2 ∨ z = 3) .fwd (by decide)
              (hV2 rfl) (by decide)
          · exact fat_he alg 0 4 _ true (fun z => z = 0 ∨ z = 2 ∨ z = 3) .bwd (by decide)
              (hV1 rfl) (by decide)
      · rw [ite_eq_left (of_decide_eq_true hz), ite_eq_left hG]
        refine fat_dest alg _ x 3 4 {0, 1, 3} a (!bV) (fun j => ⟨_, fat_tB0 (g j) (hgj j) _
          (fun h => hgt j (by omega)) (fun h => by rw [hu0 j a h hG]; exact ha0), relj j⟩) ?_
          (by rw [relA, hG]; simp [fatF]) ?_
        · intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact ⟨p1, by rw [relj p1, hp1, hgt p1 (by omega)]; simp [fatF]⟩
          · exact ⟨q, by rw [relj q, hq, hgt q (by omega)]; simp [fatF]⟩
          · exact ⟨a, by rw [relA, hG]; simp [fatF]⟩
        · cases bV
          · exact fat_he alg 3 4 _ true (fun z => z = 0 ∨ z = 2 ∨ z = 3) .fwd (by decide)
              (hV2 rfl) (by decide)
          · exact fat_he alg 3 4 _ false (fun z => z = 0 ∨ z = 2 ∨ z = 3) .bwd (by decide)
              (hV1 rfl) (by decide)
    · -- the robots on `1`
      have hE : fatF (g a) true z = 2 := by rw [hG]; cases z <;> simp [fatF]
      rw [hE]
      cases z
      · rw [ite_eq_right (of_decide_eq_false hz), ite_eq_right (show ¬ (g a = 0 ∨ g a = 2) by omega)]
        refine fat_dest alg _ x 3 2 {0, 2, 3, 4} a bT (fun j => ⟨_, fat_tA1 (g j) (hgj j) _
          (fun h => hlt j (by omega)) (fun h => hgt j (by omega)), relj j⟩) ?_
          (by rw [relA, hG]; simp [fatF]) ?_
        · intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact ⟨c', by rw [relj c', hc', hgt c' (by omega)]; simp [fatF]⟩
          · exact ⟨p1, by rw [relj p1, hp1, hgt p1 (by omega)]; simp [fatF]⟩
          · exact ⟨a, by rw [relA, hG]; simp [fatF]⟩
          · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [fatF]⟩
        · cases bT
          · exact fat_he alg 3 2 _ false (fun z => z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) .fwd
              (by decide) (hT2 rfl) (by decide)
          · exact fat_he alg 3 2 _ true (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4) .bwd
              (by decide) (hT3 rfl) (by decide)
      · rw [ite_eq_left (of_decide_eq_true hz), ite_eq_right (show ¬ g a = 0 by omega), ite_eq_left hG]
        by_cases hmv : ∃ i, g i = 1 ∧ (π.symm i).val < t % alg.robots
        · rw [ite_eq_left hmv]
          obtain ⟨i, hi1, hilt⟩ := hmv
          refine fat_dest alg _ x 1 2 {0, 1, 2, 3, 4} a bF
            (fun j => ⟨_, fat_full _, relj j⟩) ?_ (by rw [relA, hG]; simp [fatF]) ?_
          · intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl
            · exact ⟨p1, by rw [relj p1, hp1, hgt p1 (by omega)]; simp [fatF]⟩
            · exact ⟨a, by rw [relA, hG]; simp [fatF]⟩
            · exact ⟨i, by rw [relj i, hi1, decide_eq_true hilt]; simp [fatF]⟩
            · exact ⟨c', by rw [relj c', hc', hgt c' (by omega)]; simp [fatF]⟩
            · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [fatF]⟩
          · cases bF
            · exact fat_he alg 1 2 _ false (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) .bwd
                (by decide) (hFb rfl) (by decide)
            · exact fat_he alg 1 2 _ true (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) .fwd
                (by decide) (hFf rfl) (by decide)
        · rw [ite_eq_right hmv]
          refine fat_dest alg _ x 1 2 {0, 1, 3, 4} a bI (fun j => ⟨_, fat_tB1 (g j) (hgj j) _
            (fun h => hlt j (by omega)) (fun h => hgt j (by omega))
            (fun h => decide_eq_false (fun hl => hmv ⟨j, h, hl⟩)), relj j⟩) ?_
            (by rw [relA, hG]; simp [fatF]) ?_
          · intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl
            · exact ⟨p1, by rw [relj p1, hp1, hgt p1 (by omega)]; simp [fatF]⟩
            · exact ⟨a, by rw [relA, hG]; simp [fatF]⟩
            · exact ⟨c', by rw [relj c', hc', hgt c' (by omega)]; simp [fatF]⟩
            · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [fatF]⟩
          · cases bI
            · exact fat_he alg 1 2 _ false (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) .bwd
                (by decide) (hI4 rfl) (by decide)
            · exact fat_he alg 1 2 _ true (fun z => z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4) .fwd
                (by decide) (hI1 rfl) (by decide)
    · -- `b`, the chosen robot on `0`
      have hE : fatF (g a) true z = 1 := by rw [hG]; cases z <;> simp [fatF]
      rw [hE]
      cases z
      · rw [ite_eq_right (of_decide_eq_false hz), ite_eq_left (Or.inr hG)]
        refine fat_dest alg _ x 2 1 {0, 2, 4} a bV (fun j => ⟨_, fat_tA2 (g j) (hgj j) _
          (fun h => hlt j (by omega)) (fun h => hgt j (by omega))
          (fun h => by rw [hu2 j a h hG]; exact ha0), relj j⟩) ?_
          (by rw [relA, hG]; simp [fatF]) ?_
        · intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact ⟨c', by rw [relj c', hc', hgt c' (by omega)]; simp [fatF]⟩
          · exact ⟨a, by rw [relA, hG]; simp [fatF]⟩
          · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [fatF]⟩
        · cases bV
          · exact fat_he alg 2 1 _ false (fun z => z = 0 ∨ z = 2 ∨ z = 3) .fwd (by decide)
              (hV2 rfl) (by decide)
          · exact fat_he alg 2 1 _ true (fun z => z = 0 ∨ z = 2 ∨ z = 3) .bwd (by decide)
              (hV1 rfl) (by decide)
      · rw [ite_eq_left (of_decide_eq_true hz), ite_eq_right (show ¬ g a = 0 by omega),
          ite_eq_right (show ¬ g a = 1 by omega), ite_eq_left hG]
        refine fat_dest alg _ x 0 1 {0, 2, 3, 4} a bI (fun j => ⟨_, fat_tB2 (g j) (hgj j) _
          (fun h => hlt j (by omega)) (fun h => hgt j (by omega))
          (fun h => by rw [hu2 j a h hG]; exact ha0), relj j⟩) ?_
          (by rw [relA, hG]; simp [fatF]) ?_
        · intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact ⟨a, by rw [relA, hG]; simp [fatF]⟩
          · exact ⟨q, by rw [relj q, hq, hlt q (by omega)]; simp [fatF]⟩
          · exact ⟨c', by rw [relj c', hc', hgt c' (by omega)]; simp [fatF]⟩
          · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [fatF]⟩
        · cases bI
          · exact fat_he alg 0 1 _ false (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) .bwd
              (by decide) (hI4 rfl) (by decide)
          · exact fat_he alg 0 1 _ true (fun z => z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4) .fwd
              (by decide) (hI1 rfl) (by decide)
    · -- the other robots on `0`
      have hE : fatF (g a) true z = 4 := by rw [hG]; cases z <;> simp [fatF]
      rw [hE]
      cases z
      · rw [ite_eq_right (of_decide_eq_false hz), ite_eq_right (show ¬ (g a = 0 ∨ g a = 2) by omega)]
        refine fat_dest alg _ x 0 4 {0, 1, 2, 4} a bT (fun j => ⟨_, fat_tA3 (g j) (hgj j) _
          (fun h => hlt j (by omega)), relj j⟩) ?_
          (by rw [relA, hG]; simp [fatF]) ?_
        · intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact ⟨a, by rw [relA, hG]; simp [fatF]⟩
          · exact ⟨p1, by rw [relj p1, hp1, hlt p1 (by omega)]; simp [fatF]⟩
          · exact ⟨q, by rw [relj q, hq, hlt q (by omega)]; simp [fatF]⟩
          · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [fatF]⟩
        · cases bT
          · exact fat_he alg 0 4 _ false (fun z => z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) .fwd
              (by decide) (hT2 rfl) (by decide)
          · exact fat_he alg 0 4 _ true (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4) .bwd
              (by decide) (hT3 rfl) (by decide)
      · rw [ite_eq_left (of_decide_eq_true hz), ite_eq_right (show ¬ g a = 0 by omega),
          ite_eq_right (show ¬ g a = 1 by omega), ite_eq_right (show ¬ g a = 2 by omega), ite_eq_left hG]
        refine fat_dest alg _ x 0 4 {0, 1, 2, 3, 4} a (!bF)
          (fun j => ⟨_, fat_full _, relj j⟩) ?_ (by rw [relA, hG]; simp [fatF]) ?_
        · intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · exact ⟨a, by rw [relA, hG]; simp [fatF]⟩
          · exact ⟨p1, by rw [relj p1, hp1, hlt p1 (by omega)]; simp [fatF]⟩
          · exact ⟨q, by rw [relj q, hq, hlt q (by omega)]; simp [fatF]⟩
          · exact ⟨c', by rw [relj c', hc', hgt c' (by omega)]; simp [fatF]⟩
          · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [fatF]⟩
        · cases bF
          · exact fat_he alg 0 4 _ true (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) .bwd
              (by decide) (hFb rfl) (by decide)
          · exact fat_he alg 0 4 _ false (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) .fwd
              (by decide) (hFf rfl) (by decide)
    · -- the other robots on `3`
      have hE : fatF (g a) true z = 4 := by rw [hG]; cases z <;> simp [fatF]
      rw [hE]
      cases z
      · rw [ite_eq_right (of_decide_eq_false hz), ite_eq_right (show ¬ (g a = 0 ∨ g a = 2) by omega)]
        refine fat_dest alg _ x 0 4 {0, 1, 2, 4} a bT (fun j => ⟨_, fat_tA3 (g j) (hgj j) _
          (fun h => hlt j (by omega)), relj j⟩) ?_
          (by rw [relA, hG]; simp [fatF]) ?_
        · intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact ⟨a, by rw [relA, hG]; simp [fatF]⟩
          · exact ⟨p1, by rw [relj p1, hp1, hlt p1 (by omega)]; simp [fatF]⟩
          · exact ⟨q, by rw [relj q, hq, hlt q (by omega)]; simp [fatF]⟩
          · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [fatF]⟩
        · cases bT
          · exact fat_he alg 0 4 _ false (fun z => z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) .fwd
              (by decide) (hT2 rfl) (by decide)
          · exact fat_he alg 0 4 _ true (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4) .bwd
              (by decide) (hT3 rfl) (by decide)
      · rw [ite_eq_left (of_decide_eq_true hz), ite_eq_right (show ¬ g a = 0 by omega),
          ite_eq_right (show ¬ g a = 1 by omega), ite_eq_right (show ¬ g a = 2 by omega),
          ite_eq_right (show ¬ g a = 3 by omega)]
        refine fat_dest alg _ x 3 4 {1, 2, 3, 4} a (!bT) (fun j => ⟨_, fat_tB4 (g j) (hgj j) _
          (fun h => hlt j (by omega)), relj j⟩) ?_
          (by rw [relA, hG]; simp [fatF]) ?_
        · intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact ⟨p1, by rw [relj p1, hp1, hlt p1 (by omega)]; simp [fatF]⟩
          · exact ⟨q, by rw [relj q, hq, hlt q (by omega)]; simp [fatF]⟩
          · exact ⟨a, by rw [relA, hG]; simp [fatF]⟩
          · exact ⟨c1, by rw [relj c1, hc1, hlt c1 (by omega)]; simp [fatF]⟩
        · cases bT
          · exact fat_he alg 3 4 _ true (fun z => z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) .fwd
              (by decide) (hT2 rfl) (by decide)
          · exact fat_he alg 3 4 _ false (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4) .bwd
              (by decide) (hT3 rfl) (by decide)
  · have e := hgat c1 p1
    rw [relt t c1, relt t p1, hc1, hp1] at e
    exact fat_sep _ _ _ (add_left_cancel e)

theorem fiveTower_moveT_towardManyAdjInAllToward (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hin : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd)
    (hF : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay) (hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay) (hF3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .stay)
    (htow : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨i1, hi1⟩, -⟩ := hn
  obtain ⟨C, D, hCD, hC, hD⟩ := hc
  have hk : 0 < alg.robots := Fin.pos C
  have hne : ∀ m : ℕ, m = 5 → (3 : ZMod m) ≠ 0 ∧ (3 : ZMod m) ≠ 1 ∧ (1 : ZMod m) ≠ 0 := by
    rintro m rfl
    decide
  obtain ⟨h30, h31, h10⟩ := hne w.n h5
  have h01 : (0 : ZMod w.n) ≠ 1 := fun h => h10 h.symm
  let s := w.start alg.robots
  let g : Fin alg.robots → ℕ := fun j =>
    if j = C then 0 else if s j = 1 then 1 else if s j = 0 then (if j = i0 then 2 else 3) else 4
  have hg : ∀ j, (g j = 0 ∧ s j = 3) ∨ (g j = 1 ∧ s j = 1) ∨ (g j = 2 ∧ s j = 0) ∨
      (g j = 3 ∧ s j = 0) ∨ (g j = 4 ∧ s j = 3) := by
    intro j
    by_cases hjC : j = C
    · subst hjC
      exact Or.inl ⟨by simp [g], hC⟩
    · rcases hall j with h | h | h
      · by_cases hj0 : j = i0
        · subst hj0
          exact Or.inr (Or.inr (Or.inl ⟨by simp [g, hjC, s, h, h01], h⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [g, hjC, s, h, hj0, h01], h⟩)))
      · exact Or.inr (Or.inl ⟨by simp [g, hjC, s, h], h⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [g, hjC, s, h, h30, h31], h⟩)))
  have hC0 : ∀ l, g l = 0 → l = C := by
    intro l hl
    by_contra hlC
    simp only [g, ite_eq_right hlC] at hl
    split_ifs at hl
  have hI2 : ∀ l, g l = 2 → l = i0 := by
    intro l hl
    by_contra hl0
    by_cases hlC : l = C
    · subst hlC
      simp [g] at hl
    · simp only [g, ite_eq_right hlC, ite_eq_right hl0] at hl
      split_ifs at hl <;> omega
  have hi0C : i0 ≠ C := fun h => h30 (by rw [← hC, ← h]; exact hi0)
  have hi1C : i1 ≠ C := fun h => h31 (by rw [← hC, ← h]; exact hi1)
  have hc1 : g C = 0 := by simp [g]
  have hp1 : g i0 = 2 := by simp [g, hi0C, s, hi0, h01]
  have hq : g i1 = 1 := by simp [g, hi1C, s, hi1]
  have hc' : g D = 4 := by simp [g, Ne.symm hCD, s, hD, h30, h31]
  let π := Tuple.sort g
  obtain ⟨orient, hstep, hng⟩ := fat_core h5 alg hk s g π (Tuple.monotone_sort g) hg
    (fun i j hi hj => (hC0 i hi).trans (hC0 j hj).symm)
    (fun i j hi hj => (hI2 i hi).trans (hI2 j hj).symm) C i1 i0 D hc1 hq hp1 hc' h3 hin hF htow
  refine ⟨{ pos := fatPos s g π
            active := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩}
            orient := orient
            start := fatPos_zero s g π
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := hj
    rw [hm, hj']
    exact hstep t
  · exact fatPos_idle hk s g π t j (fun h => hj (Set.mem_singleton_iff.mpr h))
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
