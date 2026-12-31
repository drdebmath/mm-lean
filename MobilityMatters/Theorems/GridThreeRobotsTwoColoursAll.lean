module

public import MobilityMatters.Theorems.GridThreeRobotsTwoColours
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Three robots with two colours explore **every** grid terminally

Linkage (audit task 328): class (b), a supporting file of the grid rows of `grid-fsync-stop`.
Its user on the way to the generated model is `GridThreeRobotsStrips.lean` (`run2_eq_run`,
`GridPhase`, the theorems of this file), and through it `GridThreeRobotsThreeColours.lean`
and `GridThreeRobotsTwoColoursEvery.lean` (rows `obligation_Nagahama2022Grid_grid_fsync_stop_0` (record `exploration-luminous/grid-fsync-stop/result/Nagahama2022Grid#5c0ffddcf6147ffcc32501d250b67a986a8ee772903ce1df3c82e6dca6c5982f`), `_stop_1` (record `exploration-luminous/grid-fsync-stop/result/Nagahama2022Grid#d8f9298caa494c87e1273a20399530fccca1b79b68e0e38f0b3b2cb180e526ce`), `_stop_chirality_1` (record `exploration-luminous/grid-fsync-stop-chirality/result/Nagahama2022Grid#93131907bb943607691e2982d70b212eba44153a008c5407e30fe100c55ff560`) and `_stop_phi2_0` (record `exploration-luminous/grid-fsync-stop-phi2/result/Nagahama2022Grid#b13ceb98e34b0971eba4005db70a7fbcf5da0c02c97835092e0d3c159b088ac8`)).  Also used by
`Survey/ExplorationLuminous/GridAll.lean` (`explores`), a discharge in its own model
`gridAllModel` (the one algorithm of this file, grids `m ≥ 4`, `n ≥ 3`, not the generated model;
superseded by `Survey/ExplorationLuminous/GeneratedGrid.lean`).  Reachable (root import).

`GridThreeRobotsTwoColours.lean` proves, by a kernel check of the finitely many grids with
`4 ≤ m ≤ 7` and `3 ≤ n ≤ 7`, that the algorithm of `search/grid2/alg32.py` (result (B) of
`proof/grid-two-robots.md`, Section 4.2: three robots, two colours, FSYNC, `φ = 1`, no
chirality, towers allowed, fixed start at a corner) explores the grid and terminates.  This file
proves the **phase argument** of the report, and with it the statement on **every** grid with
`m ≥ 4` rows and `n ≥ 3` columns, for every scheduler.  No grid is checked by computation: every
round below is evaluated symbolically in `m`, `n` and the positions.

## The phases

Rows are numbered from north, columns from west.  Robot `i` of the start is robot `i` of the
model (`start`: `0 = K(0,0)`, `1 = W(2,0)`, `2 = K(3,0)`).

* **Column 0** (`d0`, `a0`): the marker `0` sits at the corner `(0,0)`; the follower `1` (`W`)
  and the leader `2` (`K`) descend (`d0 r`: `W(r,0)`, `K(r+1,0)`), swap at the south wall, and
  ascend (`a0 r`: `K(r,0)`, `W(r+1,0)`).  At time `t` (`t ≤ m - 4`) the configuration is
  `d0 (2+t)`; at time `m - 3 + k` it is `a0 (m-2-k)`.
* **The hand-over** (`h1`, `h2`, `h3`): four rounds from `a0 1` (time `2m - 6`) to `desc 1 1`
  (time `2m - 2`).  The roles change: from then on robot `0` is the leader, `1` the marker and
  `2` the follower.
* **Column `x ≥ 1`**, starting at time `s` in `desc x 1`: `desc x r` (leader `K(r+1,x)`, marker
  `K(0,x-1)`, follower `W(r,x)`) at time `s + r - 1`; the swap at the south wall gives
  `asc x (m-2)` at time `s + m - 2`; `asc x r` (leader `K(r,x)`, follower `W(r+1,x)`) at time
  `s + 2m - 4 - r`; the tower `tower x` at time `s + 2m - 3` (`column`).
* **The shift** (`x + 1 < n`): `tower x → shift (x+1) → split (x+1) → desc (x+1) 1`, so the
  next column starts at time `s + 2m` (`columns`, by induction over `x`).
* **The end** (`x = n - 1`): `tower (n-1) → fin3 (n-1) = finalConfig`, a fixed point
  (`run_final`), reached at time `2mn - 4`.

Every node of column `x` is held by a robot during the phase of column `x`.

## How a round is evaluated

`step_of` reduces the round of one robot to its action on the view computed from the five
contents it sees (`actCol`, `actDir`).  The tactic `bot col dir` computes those contents
symbolically (`contentAt_mk3`, the neighbour lemmas `nN_some` … `nW_none`, with `omega` deciding
every comparison of coordinates and every wall), then evaluates the action on the resulting
concrete view with `decide`, and finally computes the new position.  The few places where a
view depends on the grid (the marker at the corner when `x = 1`, the east wall when
`x = n - 1`, the follower at the south wall) are split into cases (`col_cases`).

## Main results

* `explores_and_terminates_all`: `ThreeRobotsTwoColoursExplore m n` for all `m ≥ 4`, `n ≥ 3`.
* `explores_terminates_and_ends_at_corner_all`: `ThreeRobotsTwoColoursEndAtCorner m n`.
* `stops_forever_all`: from some time on the configuration is `finalConfig m n` for ever.
* `explores_and_terminates_for_every_scheduler_all`,
  `stops_forever_for_every_scheduler_all`: the same for every admissible scheduler.
-/

namespace MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll

open MobilityMatters.Theorems.GridThreeRobotsTwoColours

/-! ## Evaluating a round symbolically -/

/-- The configuration with the three given robots. -/
def mk3 {m n : ℕ} (a b c : Bot) : Config m n := fun i =>
  match i with
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] lemma mk3_0 {m n : ℕ} (a b c : Bot) : (mk3 a b c : Config m n) 0 = a := rfl
@[simp] lemma mk3_1 {m n : ℕ} (a b c : Bot) : (mk3 a b c : Config m n) 1 = b := rfl
@[simp] lemma mk3_2 {m n : ℕ} (a b c : Bot) : (mk3 a b c : Config m n) 2 = c := rfl

/-- `Cell.ofCounts` without the proof argument. -/
def cellOf (w k : ℕ) : Cell :=
  if w = 0 then
    if k = 0 then .empty else if k = 1 then .k1 else if k = 2 then .k2 else .k3
  else if w = 1 then
    if k = 0 then .w1 else if k = 1 then .wk else .wk2
  else if w = 2 then
    if k = 0 then .w2 else .w2k
  else .w3

lemma card_filter3 (p : Fin 3 → Prop) [DecidablePred p] :
    ((Finset.univ : Finset (Fin 3)).filter p).card =
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_three]

lemma contentAt_mk3 {m n : ℕ} (a b c : Bot) (q : ℕ × ℕ) :
    contentAt (mk3 a b c : Config m n) q =
      cellOf ((if a.pos = q ∧ a.col = .W then 1 else 0) + (if b.pos = q ∧ b.col = .W then 1 else 0)
          + (if c.pos = q ∧ c.col = .W then 1 else 0))
        ((if a.pos = q ∧ a.col = .K then 1 else 0) + (if b.pos = q ∧ b.col = .K then 1 else 0)
          + (if c.pos = q ∧ c.col = .K then 1 else 0)) := by
  have h : ∀ w k (hh : w + k ≤ 3), Cell.ofCounts w k hh = cellOf w k := fun _ _ _ => rfl
  unfold contentAt
  rw [h]
  unfold whites blacks
  rw [card_filter3, card_filter3]
  rfl

/-- The neighbour of `p` in the world direction `d`, as the robot sees it. -/
def nbAt {m n : ℕ} (c : Config m n) (p : ℕ × ℕ) (d : Dir) : Cell :=
  match nbrPos m n p d with
  | none => .wall
  | some q => contentAt c q

lemma neighbourhood_eq {m n : ℕ} (c : Config m n) (p : ℕ × ℕ) :
    neighbourhood c p = nb4 (nbAt c p 0) (nbAt c p 1) (nbAt c p 2) (nbAt c p 3) := by
  funext d
  fin_cases d <;> rfl

/-- The colour a robot takes, given its own colour, the content of its node and its four
neighbours (in the world frame). -/
def actCol (own : Colour) (s a1 a2 a3 a4 : Cell) : Colour :=
  (action ⟨own, s, canon (nb4 a1 a2 a3 a4)⟩).1

/-- The world direction a robot moves in, given its view (in the world frame). -/
def actDir (own : Colour) (s a1 a2 a3 a4 : Cell) : Option Dir :=
  match (action ⟨own, s, canon (nb4 a1 a2 a3 a4)⟩).2 with
  | .stay => none
  | .step d => some (canonFrame (nb4 a1 a2 a3 a4) d)

/-- The robot after the round, given its colour and world direction. -/
def moveRes (m n : ℕ) (b : Bot) (col : Colour) (d : Option Dir) : Bot :=
  match d with
  | none => ⟨b.pos, col⟩
  | some w => match nbrPos m n b.pos w with
    | some q => ⟨q, col⟩
    | none => ⟨b.pos, col⟩

lemma step_eq {m n : ℕ} (c : Config m n) (i : Fin 3) :
    step m n c i = moveRes m n (c i)
      (actCol (c i).col (contentAt c (c i).pos) (nbAt c (c i).pos 0) (nbAt c (c i).pos 1)
        (nbAt c (c i).pos 2) (nbAt c (c i).pos 3))
      (actDir (c i).col (contentAt c (c i).pos) (nbAt c (c i).pos 0) (nbAt c (c i).pos 1)
        (nbAt c (c i).pos 2) (nbAt c (c i).pos 3)) := by
  unfold step newBot viewOf actCol actDir
  rw [← neighbourhood_eq]
  generalize action _ = a
  obtain ⟨col, mv⟩ := a
  cases mv <;> rfl

/-- How the round of a robot is evaluated: the action is computed on the concrete view. -/
lemma step_of {m n : ℕ} (c : Config m n) (i : Fin 3) (col : Colour) (d : Option Dir)
    (h : actCol (c i).col (contentAt c (c i).pos) (nbAt c (c i).pos 0) (nbAt c (c i).pos 1)
        (nbAt c (c i).pos 2) (nbAt c (c i).pos 3) = col ∧
      actDir (c i).col (contentAt c (c i).pos) (nbAt c (c i).pos 0) (nbAt c (c i).pos 1)
        (nbAt c (c i).pos 2) (nbAt c (c i).pos 3) = d) :
    step m n c i = moveRes m n (c i) col d := by
  rw [step_eq, h.1, h.2]

/-! ### Neighbours on the grid -/

lemma nN_some {m n r c : ℕ} (h : 0 < r) (h2 : r < m) (hc : c < n) :
    nbrPos m n (r, c) 0 = some (r - 1, c) := by
  have : r ≠ 0 := by omega
  simp [nbrPos, this]; omega
lemma nN_none {m n r c : ℕ} (h : r = 0) : nbrPos m n (r, c) 0 = none := by
  subst h; simp [nbrPos]
lemma nE_some {m n r c : ℕ} (hr : r < m) (h : c + 1 < n) :
    nbrPos m n (r, c) 1 = some (r, c + 1) := by
  simp [nbrPos]; omega
lemma nE_none {m n r c : ℕ} (h : n ≤ c + 1) : nbrPos m n (r, c) 1 = none := by
  simp [nbrPos]; omega
lemma nS_some {m n r c : ℕ} (h : r + 1 < m) (hc : c < n) :
    nbrPos m n (r, c) 2 = some (r + 1, c) := by
  simp [nbrPos]; omega
lemma nS_none {m n r c : ℕ} (h : m ≤ r + 1) : nbrPos m n (r, c) 2 = none := by
  simp [nbrPos]; omega
lemma nW_some {m n r c : ℕ} (h : 0 < c) (hr : r < m) (hc : c < n) :
    nbrPos m n (r, c) 3 = some (r, c - 1) := by
  have : c ≠ 0 := by omega
  simp [nbrPos, this]; omega
lemma nW_none {m n r c : ℕ} (h : c = 0) : nbrPos m n (r, c) 3 = none := by
  subst h; simp [nbrPos]

lemma natEq_false {a b : ℕ} (h : a ≠ b) : (a = b) = False := eq_false h
lemma natEq_true {a b : ℕ} (h : a = b) : (a = b) = True := eq_true h

lemma config_ext3 {m n : ℕ} {c c' : Config m n} (h0 : c 0 = c' 0) (h1 : c 1 = c' 1)
    (h2 : c 2 = c' 2) : c = c' := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- One robot's round: the action is `col` and the world direction `d`. -/
syntax "bot " term:max term:max : tactic
macro_rules
  | `(tactic| bot $col $d) => `(tactic| (
      rw [step_of _ _ $col $d (by
        simp (disch := omega) only [mk3_0, mk3_1, mk3_2, nbAt, contentAt_mk3, nN_some, nE_some,
          nS_some, nW_some, nN_none, nE_none, nS_none, nW_none, Prod.mk.injEq, natEq_false,
          natEq_true, Nat.add_sub_cancel, false_and, and_false, true_and, and_true, ite_false,
          ite_true]
        decide)]
      simp (disch := omega) only [moveRes, mk3_0, mk3_1, mk3_2, nN_some, nE_some, nS_some,
        nW_some, Nat.add_sub_cancel]
      try (simp only [Bot.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega)))

/-! ## The configurations of the phases -/

section Phases
variable {m n : ℕ}

/-- Column 0, descent: the marker at the corner, the follower `W` at `(r,0)` above the
leader `K` at `(r+1,0)`. -/
def d0 (r : ℕ) : Config m n := mk3 ⟨(0, 0), .K⟩ ⟨(r, 0), .W⟩ ⟨(r + 1, 0), .K⟩
/-- Column 0, ascent: the leader `K` at `(r,0)` above the follower `W` at `(r+1,0)`. -/
def a0 (r : ℕ) : Config m n := mk3 ⟨(0, 0), .K⟩ ⟨(r + 1, 0), .W⟩ ⟨(r, 0), .K⟩
/-- The hand-over, three intermediate configurations. -/
def h1 : Config m n := mk3 ⟨(0, 0), .K⟩ ⟨(1, 0), .W⟩ ⟨(1, 1), .W⟩
def h2 : Config m n := mk3 ⟨(1, 0), .K⟩ ⟨(0, 0), .K⟩ ⟨(1, 1), .K⟩
def h3 : Config m n := mk3 ⟨(2, 0), .W⟩ ⟨(0, 0), .K⟩ ⟨(1, 1), .W⟩
/-- Column `x ≥ 1`, descent: leader `K` (robot 0) at `(r+1,x)`, marker `K` (robot 1) at
`(0,x-1)`, follower `W` (robot 2) at `(r,x)`. -/
def desc (x r : ℕ) : Config m n := mk3 ⟨(r + 1, x), .K⟩ ⟨(0, x - 1), .K⟩ ⟨(r, x), .W⟩
/-- Column `x ≥ 1`, ascent: leader at `(r,x)`, follower at `(r+1,x)`. -/
def asc (x r : ℕ) : Config m n := mk3 ⟨(r, x), .K⟩ ⟨(0, x - 1), .K⟩ ⟨(r + 1, x), .W⟩
/-- The tower `{W,K}` at `(0,x)`, the marker `K` at `(0,x-1)`. -/
def tower (x : ℕ) : Config m n := mk3 ⟨(0, x), .K⟩ ⟨(0, x - 1), .K⟩ ⟨(0, x), .W⟩
/-- After the shift: the tower at `(0,x)`, the marker `W` at `(0,x-1)`. -/
def shift (x : ℕ) : Config m n := mk3 ⟨(0, x), .K⟩ ⟨(0, x - 1), .W⟩ ⟨(0, x), .W⟩
/-- After the split: the leader at `(1,x)`, the follower at `(0,x)`, the marker `W`. -/
def split (x : ℕ) : Config m n := mk3 ⟨(1, x), .K⟩ ⟨(0, x - 1), .W⟩ ⟨(0, x), .W⟩

end Phases

/-! ## The rounds -/

section Rounds
variable {m n : ℕ}

theorem start_eq : start m n = d0 2 :=
  config_ext3 rfl rfl rfl

theorem step_d0 (r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hr : 2 ≤ r) (hrm : r + 3 ≤ m) :
    step m n (d0 r) = d0 (r + 1) := by
  unfold d0
  refine config_ext3 ?_ ?_ ?_
  · bot .K none
  · bot .W (some 2)
  · bot .K (some 2)

theorem step_d0_bottom (r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hr : 2 ≤ r) (hrm : r + 2 = m) :
    step m n (d0 r) = a0 r := by
  unfold d0 a0
  refine config_ext3 ?_ ?_ ?_
  · bot .K none
  · bot .W (some 2)
  · bot .K (some 0)

theorem step_a0 (r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hr : 1 ≤ r) (hrm : r + 3 ≤ m) :
    step m n (a0 (r + 1)) = a0 r := by
  unfold a0
  obtain h | h : r + 3 = m ∨ r + 3 < m := by omega
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot .K none; bot .W (some 0); bot .K (some 0)]

theorem step_a0_one (hm : 4 ≤ m) (hn : 3 ≤ n) : step m n (a0 1) = h1 := by
  unfold a0 h1
  refine config_ext3 ?_ ?_ ?_
  · bot .K none
  · bot .W (some 0)
  · bot .W (some 1)

theorem step_h1 (hm : 4 ≤ m) (hn : 3 ≤ n) : step m n h1 = h2 := by
  unfold h1 h2
  refine config_ext3 ?_ ?_ ?_
  · bot .K (some 2)
  · bot .K (some 0)
  · bot .K none

theorem step_h2 (hm : 4 ≤ m) (hn : 3 ≤ n) : step m n h2 = h3 := by
  unfold h2 h3
  refine config_ext3 ?_ ?_ ?_
  · bot .W (some 2)
  · bot .K none
  · bot .W none

theorem step_h3 (hm : 4 ≤ m) (hn : 3 ≤ n) : step m n h3 = desc 1 1 := by
  unfold h3 desc
  refine config_ext3 ?_ ?_ ?_
  · bot .K (some 1)
  · bot .K none
  · bot .W none

/-- The two cases of the marker's column and of the pair's column. -/
lemma col_cases (x n : ℕ) (hx : 1 ≤ x) (hxn : x < n) :
    (x = 1 ∨ 2 ≤ x) ∧ (x + 1 = n ∨ x + 1 < n) := by omega

theorem step_desc (x r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x < n)
    (hr : 1 ≤ r) (hrm : r + 3 ≤ m) : step m n (desc x r) = desc x (r + 1) := by
  unfold desc
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx hxn
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot .K (some 2); bot .K none; bot .W (some 2)]

theorem step_desc_bottom (x r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x < n)
    (hr : 1 ≤ r) (hrm : r + 2 = m) : step m n (desc x r) = asc x r := by
  unfold desc asc
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx hxn
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot .K (some 0); bot .K none; bot .W (some 2)]

theorem step_asc (x r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x < n)
    (hrm : r + 3 ≤ m) : step m n (asc x (r + 1)) = asc x r := by
  unfold asc
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx hxn
  all_goals obtain h3 | h3 : r + 3 = m ∨ r + 3 < m := by omega
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot .K (some 0); bot .K none; bot .W (some 0)]

theorem step_asc_top (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x < n) :
    step m n (asc x 0) = tower x := by
  unfold asc tower
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx hxn
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot .K none; bot .K none; bot .W (some 0)]

theorem step_tower (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x + 1 < n) :
    step m n (tower x) = shift (x + 1) := by
  unfold tower shift
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx (by omega)
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot .K (some 1); bot .W (some 1); bot .W (some 1)]

theorem step_shift (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 2 ≤ x) (hxn : x < n) :
    step m n (shift x) = split x := by
  unfold shift split
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n (by omega) hxn
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot .K (some 2); bot .W none; bot .W none]

theorem step_split (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 2 ≤ x) (hxn : x < n) :
    step m n (split x) = desc x 1 := by
  unfold split desc
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n (by omega) hxn
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot .K (some 2); bot .K none; bot .W (some 2)]

/-- The final tower, with the three robots at `(0,x)`. -/
def fin3 (x : ℕ) : Config m n := mk3 ⟨(0, x), .K⟩ ⟨(0, x), .W⟩ ⟨(0, x), .W⟩

theorem step_tower_last (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hxn : x + 1 = n) :
    step m n (tower x) = fin3 x := by
  unfold tower fin3
  refine config_ext3 ?_ ?_ ?_ <;> [bot .K none; bot .W (some 1); bot .W none]

theorem step_fin3 (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hxn : x + 1 = n) :
    step m n (fin3 x) = fin3 x := by
  unfold fin3
  refine config_ext3 ?_ ?_ ?_ <;> [bot .K none; bot .W none; bot .W none]

theorem fin3_eq (hn : 3 ≤ n) : (fin3 (n - 1) : Config m n) = finalConfig m n :=
  config_ext3 rfl rfl rfl

end Rounds

/-! ## The run, phase by phase -/

section Run
variable {m n : ℕ}

/-- The nodes visited during the first `t` rounds. -/
abbrev vis (m n : ℕ) (t : ℕ) : Finset (ℕ × ℕ) := (runVisited m n (start m n) t).2.1

lemma run_succ_of {t : ℕ} {X Y : Config m n} (h : run m n (start m n) t = X)
    (hs : step m n X = Y) : run m n (start m n) (t + 1) = Y := by
  show step m n (run m n (start m n) t) = Y
  rw [h, hs]

lemma mem_vis (t : ℕ) (i : Fin 3) : (run m n (start m n) t i).pos ∈ vis m n t := by
  cases t with
  | zero => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  | succ t =>
    show (run m n (start m n) (t + 1) i).pos ∈
      (runVisited m n (start m n) t).2.1 ∪ (Finset.univ : Finset (Fin 3)).image
        fun j => (step m n (runVisited m n (start m n) t).1 j).pos
    rw [runVisited_run]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma vis_succ (t : ℕ) : vis m n t ⊆ vis m n (t + 1) := by
  intro q hq
  exact Finset.mem_union_left _ hq

lemma vis_mono {t t' : ℕ} (h : t ≤ t') : vis m n t ⊆ vis m n t' := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (vis_succ _)

/-- A node held by a robot at time `t ≤ t'` is visited by time `t'`. -/
lemma visited_of {t t' : ℕ} (h : t ≤ t') {X : Config m n} (hX : run m n (start m n) t = X)
    (i : Fin 3) {q : ℕ × ℕ} (hq : (X i).pos = q) : q ∈ vis m n t' := by
  apply vis_mono h
  rw [← hq, ← hX]
  exact mem_vis t i

/-- Column 0, descent. -/
lemma run_d0 (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ∀ k, k + 4 ≤ m → run m n (start m n) k = d0 (2 + k) := by
  intro k
  induction k with
  | zero => intro _; exact start_eq
  | succ k ih =>
    intro hk
    exact run_succ_of (ih (by omega)) (step_d0 _ hm hn (by omega) (by omega))

/-- Column 0, ascent. -/
lemma run_a0 (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ∀ k, k + 3 ≤ m → run m n (start m n) (m - 3 + k) = a0 (m - 2 - k) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h1 := run_d0 hm hn (m - 4) (by omega)
    have h2 := run_succ_of h1 (step_d0_bottom (2 + (m - 4)) hm hn (by omega) (by omega))
    rw [show m - 4 + 1 = m - 3 + 0 by omega, show 2 + (m - 4) = m - 2 - 0 by omega] at h2
    exact h2
  | succ k ih =>
    intro hk
    have h := run_succ_of (ih (by omega))
      (show step m n (a0 (m - 2 - k)) = a0 (m - 2 - (k + 1)) by
        rw [show m - 2 - k = (m - 2 - (k + 1)) + 1 by omega]
        exact step_a0 _ hm hn (by omega) (by omega))
    rw [show m - 3 + k + 1 = m - 3 + (k + 1) by omega] at h
    exact h

/-- The hand-over: at time `2m - 2` the pair starts the descent of column 1. -/
lemma run_handover (hm : 4 ≤ m) (hn : 3 ≤ n) :
    run m n (start m n) (2 * m - 2) = desc 1 1 := by
  have h0 := run_a0 hm hn (m - 3) (by omega)
  rw [show m - 2 - (m - 3) = 1 by omega] at h0
  have h1 := run_succ_of h0 (step_a0_one hm hn)
  have h2 := run_succ_of h1 (step_h1 hm hn)
  have h3 := run_succ_of h2 (step_h2 hm hn)
  have h4 := run_succ_of h3 (step_h3 hm hn)
  rw [show m - 3 + (m - 3) + 1 + 1 + 1 + 1 = 2 * m - 2 by omega] at h4
  exact h4

/-- Column 0 is visited by time `2m - 2`. -/
lemma column0_visited (hm : 4 ≤ m) (hn : 3 ≤ n) (r : ℕ) (hr : r < m) :
    (r, 0) ∈ vis m n (2 * m - 2) := by
  rcases (show r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r + 2 ≤ m) ∨ r + 1 = m by omega) with
    h | h | h | h
  · subst h
    exact visited_of (Nat.zero_le _) (run_d0 hm hn 0 (by omega)) 0 rfl
  · subst h
    have h0 := run_a0 hm hn (m - 3) (by omega)
    rw [show m - 2 - (m - 3) = 1 by omega] at h0
    have h1 := run_succ_of h0 (step_a0_one hm hn)
    exact visited_of (by omega) h1 1 rfl
  · exact visited_of (t := r - 2) (by omega) (run_d0 hm hn (r - 2) (by omega)) 1
      (by simp [d0]; omega)
  · exact visited_of (t := m - 4) (by omega) (run_d0 hm hn (m - 4) (by omega)) 2
      (by simp [d0]; omega)

/-- Column `x`, descent. -/
lemma run_desc (hm : 4 ≤ m) (hn : 3 ≤ n) (x s : ℕ) (hx : 1 ≤ x) (hxn : x < n)
    (hs : run m n (start m n) s = desc x 1) :
    ∀ k, k + 3 ≤ m → run m n (start m n) (s + k) = desc x (1 + k) := by
  intro k
  induction k with
  | zero => intro _; exact hs
  | succ k ih =>
    intro hk
    exact run_succ_of (ih (by omega)) (step_desc x _ hm hn hx hxn (by omega) (by omega))

/-- Column `x`, ascent. -/
lemma run_asc (hm : 4 ≤ m) (hn : 3 ≤ n) (x s : ℕ) (hx : 1 ≤ x) (hxn : x < n)
    (hs : run m n (start m n) s = desc x 1) :
    ∀ k, k + 2 ≤ m → run m n (start m n) (s + (m - 2) + k) = asc x (m - 2 - k) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h1 := run_desc hm hn x s hx hxn hs (m - 3) (by omega)
    have h2 := run_succ_of h1 (step_desc_bottom x (1 + (m - 3)) hm hn hx hxn (by omega) (by omega))
    rw [show s + (m - 3) + 1 = s + (m - 2) + 0 by omega,
      show 1 + (m - 3) = m - 2 - 0 by omega] at h2
    exact h2
  | succ k ih =>
    intro hk
    have h := run_succ_of (ih (by omega))
      (show step m n (asc x (m - 2 - k)) = asc x (m - 2 - (k + 1)) by
        rw [show m - 2 - k = (m - 2 - (k + 1)) + 1 by omega]
        exact step_asc x _ hm hn hx hxn (by omega))
    rw [show s + (m - 2) + k + 1 = s + (m - 2) + (k + 1) by omega] at h
    exact h

/-- **One column.**  If the pair starts the descent of column `x` at time `s`, then at time
`s + 2m - 3` it is in the tower at the top of column `x`, and column `x` has been visited. -/
lemma column (hm : 4 ≤ m) (hn : 3 ≤ n) (x s : ℕ) (hx : 1 ≤ x) (hxn : x < n)
    (hs : run m n (start m n) s = desc x 1) :
    run m n (start m n) (s + (2 * m - 3)) = tower x ∧
      ∀ r < m, (r, x) ∈ vis m n (s + (2 * m - 3)) := by
  have htop := run_asc hm hn x s hx hxn hs (m - 2) (by omega)
  rw [show m - 2 - (m - 2) = 0 by omega] at htop
  have htower := run_succ_of htop (step_asc_top x hm hn hx hxn)
  rw [show s + (m - 2) + (m - 2) + 1 = s + (2 * m - 3) by omega] at htower
  refine ⟨htower, ?_⟩
  intro r hr
  rcases (show r = 0 ∨ (1 ≤ r ∧ r + 2 ≤ m) ∨ r + 1 = m by omega) with h | h | h
  · subst h
    exact visited_of (le_refl _) htower 0 rfl
  · exact visited_of (t := s + (r - 1)) (by omega)
      (run_desc hm hn x s hx hxn hs (r - 1) (by omega)) 2 (by simp [desc]; omega)
  · exact visited_of (t := s + (m - 3)) (by omega)
      (run_desc hm hn x s hx hxn hs (m - 3) (by omega)) 0 (by simp [desc]; omega)

/-- **The induction over the columns.**  For every column `x` with `1 ≤ x < n` there is a time
at which the pair starts the descent of column `x`, and by which every column `y < x` has been
visited. -/
lemma columns (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ∀ x, 1 ≤ x → x < n → ∃ s, run m n (start m n) s = desc x 1 ∧
      ∀ y < x, ∀ r < m, (r, y) ∈ vis m n s := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base =>
    intro _
    refine ⟨2 * m - 2, run_handover hm hn, ?_⟩
    intro y hy r hr
    obtain rfl : y = 0 := by omega
    exact column0_visited hm hn r hr
  | succ x hx ih =>
    intro hxn
    obtain ⟨s, hs, hvis⟩ := ih (by omega)
    obtain ⟨htower, hcol⟩ := column hm hn x s hx (by omega) hs
    have h1 := run_succ_of htower (step_tower x hm hn hx hxn)
    have h2 := run_succ_of h1 (step_shift (x + 1) hm hn (by omega) hxn)
    have h3 := run_succ_of h2 (step_split (x + 1) hm hn (by omega) hxn)
    refine ⟨s + (2 * m - 3) + 1 + 1 + 1, h3, ?_⟩
    intro y hy r hr
    rcases (show y < x ∨ y = x by omega) with h | h
    · exact vis_mono (by omega) (hvis y h r hr)
    · subst h
      exact vis_mono (by omega) (hcol r hr)

/-- **The whole run.**  There is a time `T` at which the robots are in the final tower at the
north-east corner, the configuration is a fixed point, and every node has been visited. -/
theorem run_final (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ∃ T, run m n (start m n) T = finalConfig m n ∧
      step m n (finalConfig m n) = finalConfig m n ∧ allNodes m n ⊆ vis m n T := by
  obtain ⟨s, hs, hvis⟩ := columns hm hn (n - 1) (by omega) (by omega)
  obtain ⟨htower, hcol⟩ := column hm hn (n - 1) s (by omega) (by omega) hs
  have hfin := run_succ_of htower (step_tower_last (n - 1) hm hn (by omega))
  rw [fin3_eq hn] at hfin
  refine ⟨s + (2 * m - 3) + 1, hfin, ?_, ?_⟩
  · rw [← fin3_eq (m := m) hn]
    exact step_fin3 (n - 1) hm hn (by omega)
  · intro q hq
    obtain ⟨r, y⟩ := q
    have hq' : r ∈ Finset.range m ∧ y ∈ Finset.range n := Finset.mem_product.mp hq
    simp only [Finset.mem_range] at hq'
    clear hq
    have hq := hq'
    rcases (show y < n - 1 ∨ y = n - 1 by omega) with h | h
    · exact vis_mono (by omega) (hvis y h r hq.1)
    · subst h
      exact vis_mono (by omega) (hcol r hq.1)

end Run

/-! ## Result (B), on every grid -/

/-- **Result (B), with the end of the last phase, on every grid.**  On every grid with `m ≥ 4`
rows and `n ≥ 3` columns, the algorithm of `search/grid2/alg32.py` explores every node, the
robots stop for ever, and they end in the final tower at the north-east corner. -/
theorem explores_terminates_and_ends_at_corner_all (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ThreeRobotsTwoColoursEndAtCorner m n := by
  obtain ⟨T, hT, hfix, hvis⟩ := run_final hm hn
  refine ⟨T, ?_, hvis, hT⟩
  show step m n (run m n (start m n) T) = run m n (start m n) T
  rw [hT, hfix]

/-- **Result (B), on every grid.**  On every grid with `m ≥ 4` rows and `n ≥ 3` columns, the
algorithm explores every node of the grid and the robots stop for ever. -/
theorem explores_and_terminates_all (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ThreeRobotsTwoColoursExplore m n := by
  obtain ⟨T, h1, h2, _⟩ := explores_terminates_and_ends_at_corner_all m n hm hn
  exact ⟨T, h1, h2⟩

/-- The robots stop **for ever**: from the time `T` on, the configuration never changes. -/
theorem stops_forever_all (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ∃ T, (∀ t, T ≤ t → run m n (start m n) t = finalConfig m n) ∧
      allNodes m n ⊆ (runVisited m n (start m n) T).2.1 := by
  obtain ⟨T, hT, hfix, hvis⟩ := run_final hm hn
  refine ⟨T, ?_, hvis⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hT
  | succ t _ ih => exact run_succ_of ih hfix

/-- **Result (B), for every scheduler, on every grid.**  On every grid with `m ≥ 4` rows and
`n ≥ 3` columns, the algorithm explores every node of the grid and the robots stop for ever,
*whatever the scheduler does*: the scheduler only chooses the frames that realise the
canonical views of the robots, and the execution does not depend on those choices
(`runAdv_eq_run`). -/
theorem explores_and_terminates_for_every_scheduler_all (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n)
    (σ : ℕ → Fin 3 → (Dir → Dir))
    (h : ∀ t i, σ t i ∈ syms ∧
      ∀ j, (perm (σ t i) (neighbourhood (run m n (start m n) t) (run m n (start m n) t i).pos)) j
        = (canon (neighbourhood (run m n (start m n) t) (run m n (start m n) t i).pos)) j) :
    ∃ T, (runAdv m n σ (start m n) (T + 1) = runAdv m n σ (start m n) T) ∧
      (allNodes m n ⊆ (runVisited m n (start m n) T).2.1) := by
  obtain ⟨T, hstop, hvis⟩ := explores_and_terminates_all m n hm hn
  refine ⟨T, ?_, hvis⟩
  rw [runAdv_eq_run m n σ (start m n) h, runAdv_eq_run m n σ (start m n) h]
  exact hstop

/-- **Result (B), for every scheduler, stopping for ever, on every grid.**  For every admissible
scheduler, from some time `T` on the configuration is the final tower at the north-east corner
and never changes, and every node has been visited by time `T`. -/
theorem stops_forever_for_every_scheduler_all (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n)
    (σ : ℕ → Fin 3 → (Dir → Dir))
    (h : ∀ t i, σ t i ∈ syms ∧
      ∀ j, (perm (σ t i) (neighbourhood (run m n (start m n) t) (run m n (start m n) t i).pos)) j
        = (canon (neighbourhood (run m n (start m n) t) (run m n (start m n) t i).pos)) j) :
    ∃ T, (∀ t, T ≤ t → runAdv m n σ (start m n) t = finalConfig m n) ∧
      (allNodes m n ⊆ (runVisited m n (start m n) T).2.1) := by
  obtain ⟨T, hstop, hvis⟩ := stops_forever_all m n hm hn
  exact ⟨T, fun t ht => (runAdv_eq_run m n σ (start m n) h t).trans (hstop t ht), hvis⟩

end MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll

#print axioms MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll.explores_and_terminates_all
#print axioms MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll.explores_terminates_and_ends_at_corner_all
#print axioms MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll.explores_and_terminates_for_every_scheduler_all
#print axioms MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll.stops_forever_for_every_scheduler_all
