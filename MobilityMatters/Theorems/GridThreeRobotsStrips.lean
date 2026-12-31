module

public import MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Three robots with two colours: the grids and the strips of width two

Linkage (audit task 328): class (b), a supporting file of the grid rows of `grid-fsync-stop`.
Its users are `GridThreeRobotsThreeColours.lean` (`action2`, the strips; it feeds
`Assemble/LuminousGrid.lean` `threeAlgo_solves`) and `GridThreeRobotsTwoColoursEvery.lean`
(`GridPhase`, `StripPhase`, `action2`; it feeds `twoAlgo_solves` and
`Assemble/LuminousGridVariants.lean`).  Rows reached through them: `obligation_Nagahama2022Grid_grid_fsync_stop_0` (record `exploration-luminous/grid-fsync-stop/result/Nagahama2022Grid#5c0ffddcf6147ffcc32501d250b67a986a8ee772903ce1df3c82e6dca6c5982f`), `_stop_1` (record `exploration-luminous/grid-fsync-stop/result/Nagahama2022Grid#d8f9298caa494c87e1273a20399530fccca1b79b68e0e38f0b3b2cb180e526ce`), `_stop_chirality_1` (record `exploration-luminous/grid-fsync-stop-chirality/result/Nagahama2022Grid#93131907bb943607691e2982d70b212eba44153a008c5407e30fe100c55ff560`) and `_stop_phi2_0` (record `exploration-luminous/grid-fsync-stop-phi2/result/Nagahama2022Grid#b13ceb98e34b0971eba4005db70a7fbcf5da0c02c97835092e0d3c159b088ac8`).
Reachable (root import).

The algorithm of `GridThreeRobotsTwoColours.lean` (`search/grid2/alg32.py`) does not explore
the grids of width two.  The search `search/grid3/extend_strips.py` (the part before the `3 x 3`
search) extends its rule table by **eight new views** (`stripTable`, still two colours) and
designates the start "a tower `{W,K}` at `(0,0)` and a `W` at `(0,1)`" on the strips.  This file
formalises the extended algorithm in the model of the base file and proves:

* `stripTable_new`, `action2_viewTable`: the eight views are new, and the 37 views of the
  large grids keep their actions; `stripTable_valid`, `choice2_valid`: the new rules are
  determined by the view, so `stepAdv2_eq_step2`, `runAdv2_eq_run2`: the scheduler has no
  influence on the extended algorithm either.
* **(2) the large grids**: `run2_eq_run` — on every grid with `m ≥ 4`, `n ≥ 3`, the run of
  the extended algorithm from the old start is the old run (every configuration of the old
  run, `GridPhase`, makes the same round under both tables, `gridPhase_step`); hence
  `grid_explores_terminates` and `grid_explores_terminates_for_every_scheduler`, from the
  theorems of `GridThreeRobotsTwoColoursAll.lean`.
* **(3) the strips**: `strip_explores_terminates` and
  `strip_explores_terminates_for_every_scheduler` — on every `m × 2` strip with `m ≥ 3`, from
  `stripStart`, every node is visited and from time `4m - 5` on the robots stay for ever in
  the 3-tower `sfin (m-2)` at the south-west corner `(m-1,0)`.

## The phases on the strip

Robots `0, 1, 2` start as `W(0,0)`, `K(0,0)`, `W(0,1)`.  After two rounds (`s1`) the
configuration is `sc4 0`, and for `r + 3 ≤ m` the cycle of four rounds

`sc4 r = W(r+1,0) K(r,0) K(r+1,0)` → `sq (r+1) = W(r+2,0) W(r+1,0) K(r+2,0)` →
`sc2 (r+1) = W(r+2,0) W(r+1,0) K(r+2,1)` → `sc3 (r+1) = W(r+2,1) K(r+1,0) K(r+2,0)` →
`sc4 (r+1)`

moves the group one row south (`run2_strip`: `sc4 r` at time `4r + 2`), visiting `(r+2,0)` and
`(r+2,1)`.  At the south wall, `sc4 (m-2)` becomes the terminal 3-tower `sfin (m-2)`.  Only three
of the eight new views occur in these runs (in the first two rounds); the other five are
transcribed as the search found them.

Every round is evaluated symbolically, as in `GridThreeRobotsTwoColoursAll.lean`, by the tactic
`bot2` (the tactic `bot` of that file for the extended table).
-/

namespace MobilityMatters.Theorems.GridThreeRobotsStrips

open MobilityMatters.Theorems.GridThreeRobotsTwoColours
open MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll

/-! ## The extended algorithm -/

/-- The eight new views of the extension for the strips of width two, found by
`search/grid3/extend_strips.py` (the part before the `3 x 3` search).  A view is written
`(own colour, content of the own node, north, east, south, west)` in the canonical frame, as in
`extraTable`; the Python encoding of each is given in the comment. -/
def stripTable : List (View × (Colour × DirChoice)) :=
  [ -- (0, (1,0), (0,0), (1,1), X, X) -> (1, 1)
    ((⟨.W, .w1, nb4 .empty .wk .wall .wall⟩ : View), (.K, .towards .empty)),
    -- (0, (1,0), (0,0), (1,0), X, X) -> (1, 2)
    ((⟨.W, .w1, nb4 .empty .w1 .wall .wall⟩ : View), (.K, .towards .w1)),
    -- (0, (1,0), (0,0), (0,0), X, X) -> (1, 0)
    ((⟨.W, .w1, nb4 .empty .empty .wall .wall⟩ : View), (.K, .stay)),
    -- (1, (0,1), (1,0), (1,0), X, X) -> (1, 0)
    ((⟨.K, .k1, nb4 .w1 .w1 .wall .wall⟩ : View), (.K, .stay)),
    -- (0, (3,0), (0,0), (0,0), X, X) -> (1, 0)
    ((⟨.W, .w3, nb4 .empty .empty .wall .wall⟩ : View), (.K, .stay)),
    -- (1, (0,3), (0,0), (0,0), X, X) -> (1, 0)
    ((⟨.K, .k3, nb4 .empty .empty .wall .wall⟩ : View), (.K, .stay)),
    -- (1, (0,1), (0,0), (0,1), (1,0), X) -> (1, 3)
    ((⟨.K, .k1, nb4 .empty .k1 .w1 .wall⟩ : View), (.K, .towards .w1)),
    -- (1, (0,1), (0,0), (0,1), (0,0), X) -> (1, 2)
    ((⟨.K, .k1, nb4 .empty .k1 .empty .wall⟩ : View), (.K, .towards .k1))]

/-- The rule table of the extended algorithm: the eight new views first, then the rule table
`choice` of the base file. -/
def choice2 (v : View) : Option (Colour × DirChoice) :=
  match stripTable.find? fun e => e.1 == v with
  | some e => some (e.2.1, e.2.2)
  | none => choice v

/-- The action of the extended algorithm. -/
def action2 (v : View) : Colour × Move :=
  match choice2 v with
  | some (col, ch) => (col, match ch.dirIn v with | none => .stay | some d => .step d)
  | none => (v.own, .stay)

/-- The eight views are new: none of them is one of the 37 views of `viewTable`. -/
theorem stripTable_new :
    (stripTable.all fun e => !(memView e.1 viewTableViews)) = true := by decide +kernel

/-- **The 37 views of the large grids keep their actions.** -/
theorem action2_viewTable :
    (viewTable.all fun e => decide (action2 e.1 = (e.2.1, e.2.2))) = true := by decide +kernel

/-- The new views are deterministic: their directions are determined by the view. -/
theorem stripTable_valid :
    (stripTable.all fun e => decide (DirChoice.Valid e.1 e.2.2)) = true := by decide

/-- The choice of the extended algorithm is determined by the view. -/
theorem choice2_valid (v : View) (col : Colour) (ch : DirChoice)
    (h : choice2 v = some (col, ch)) : DirChoice.Valid v ch := by
  unfold choice2 at h
  split at h
  · rename_i e he
    have hev : e.1 = v := of_decide_eq_true (find?_spec' _ _ he).2
    have hh : (e.2.1, e.2.2) = (col, ch) := Option.some.inj h
    have hch : e.2.2 = ch := congrArg Prod.snd hh
    have hmem : e ∈ stripTable := mem_of_find?_eq_some _ _ he
    have hall := List.all_eq_true.mp stripTable_valid
    rw [← hev, ← hch]
    exact of_decide_eq_true (hall e hmem)
  · exact choice_valid v col ch h

/-! ## The model with the extended algorithm -/

/-- The new robot of robot `i` under the extended algorithm. -/
def newBot2 (m n : ℕ) (c : Config m n) (i : Fin 3) (dirf : Option Dir → Option Dir) : Bot :=
  let a := action2 (viewOf c i)
  match a.2 with
  | .stay => moveBot m n (c i) a.1 none
  | .step d => moveBot m n (c i) a.1 (dirf (some d))

/-- One FSYNC round of the extended algorithm, in the canonical frames. -/
def step2 (m n : ℕ) (c : Config m n) : Config m n := fun i =>
  newBot2 m n c i fun d => d.map (canonFrame (neighbourhood c (c i).pos))

/-- One FSYNC round of the extended algorithm, the scheduler choosing the frames. -/
def stepAdv2 (m n : ℕ) (σ : Fin 3 → (Dir → Dir)) (c : Config m n) : Config m n := fun i =>
  newBot2 m n c i fun d => d.map (σ i)

/-- The configuration after `t` rounds. -/
def run2 (m n : ℕ) (c₀ : Config m n) : ℕ → Config m n
  | 0 => c₀
  | t + 1 => step2 m n (run2 m n c₀ t)

/-- The execution with the scheduler's frames. -/
def runAdv2 (m n : ℕ) (σ : ℕ → Fin 3 → (Dir → Dir)) (c₀ : Config m n) : ℕ → Config m n
  | 0 => c₀
  | t + 1 => stepAdv2 m n (σ t) (runAdv2 m n σ c₀ t)

/-- The nodes visited during the first `T` rounds. -/
def visited2 (m n : ℕ) (c₀ : Config m n) (T : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (T + 1)).biUnion fun t =>
    (Finset.univ : Finset (Fin 3)).image fun i => (run2 m n c₀ t i).pos

lemma mem_visited2 {m n : ℕ} {c₀ : Config m n} {T t : ℕ} (ht : t ≤ T) (i : Fin 3)
    {q : ℕ × ℕ} (hq : (run2 m n c₀ t i).pos = q) : q ∈ visited2 m n c₀ T := by
  rw [visited2, Finset.mem_biUnion]
  exact ⟨t, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hq⟩⟩

/-- **No move is ever decided by the scheduler** (the extended algorithm). -/
theorem stepAdv2_eq_step2 {m n : ℕ} (c : Config m n) (σ : Fin 3 → (Dir → Dir))
    (hσ : ∀ i, σ i ∈ syms)
    (hσ' : ∀ i j, (perm (σ i) (neighbourhood c (c i).pos)) j
      = (canon (neighbourhood c (c i).pos)) j) :
    stepAdv2 m n σ c = step2 m n c := by
  funext i
  unfold step2 stepAdv2 newBot2
  generalize hac : action2 (viewOf c i) = a
  cases a with
  | mk col mv =>
    cases mv with
    | stay => simp
    | step d =>
      have ha : action2 (viewOf c i) = (col, .step d) := by rw [← hac]
      have hex : ∃ ch, choice2 (viewOf c i) = some (col, ch) ∧
          ch.dirIn (viewOf c i) = some d := by
        cases hc : choice2 (viewOf c i) with
        | none => simp [hc, action2] at ha
        | some p =>
          obtain ⟨col', ch⟩ := p
          have h2 : action2 (viewOf c i) = (col', match ch.dirIn (viewOf c i) with
              | none => Move.stay | some d' => Move.step d') := by
            simp only [hc, action2]
          have h3 : (match ch.dirIn (viewOf c i) with
              | none => Move.stay | some d' => Move.step d') = Move.step d := by
            rw [ha] at h2
            exact (congrArg Prod.snd h2).symm
          have hcol : col' = col := by
            rw [ha] at h2
            exact (congrArg Prod.fst h2).symm
          refine ⟨ch, ?_, ?_⟩
          · rw [hcol]
          · cases hdir : ch.dirIn (viewOf c i) with
            | none => simp [hdir] at h3
            | some d' =>
              simp only [hdir, Move.step.injEq] at h3
              exact congrArg some h3
      obtain ⟨ch, hchoice, hdir'⟩ := hex
      have hvalid : DirChoice.Valid (viewOf c i) ch := choice2_valid (viewOf c i) col ch hchoice
      have hagree : σ i d = canonFrame (neighbourhood c (c i).pos) d :=
        frames_agree (neighbourhood c (c i).pos) (viewOf c i) (by rfl) col ch hvalid (σ i)
          (hσ i) (hσ' i) d hdir'
      dsimp only
      rw [show Option.map (σ i) (some d) = some (σ i d) from rfl]
      rw [show Option.map (canonFrame (neighbourhood c (c i).pos)) (some d) =
        some (canonFrame (neighbourhood c (c i).pos) d) from rfl]
      rw [hagree]

/-- **For every choice of the scheduler, the execution is the same** (the extended
algorithm). -/
theorem runAdv2_eq_run2 (m n : ℕ) (σ : ℕ → Fin 3 → (Dir → Dir)) (c₀ : Config m n)
    (h : ∀ t i, σ t i ∈ syms ∧
      ∀ j, (perm (σ t i) (neighbourhood (run2 m n c₀ t) (run2 m n c₀ t i).pos)) j
        = (canon (neighbourhood (run2 m n c₀ t) (run2 m n c₀ t i).pos)) j) :
    ∀ t, runAdv2 m n σ c₀ t = run2 m n c₀ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have h' : ∀ i, σ t i ∈ syms ∧
        ∀ j, (perm (σ t i) (neighbourhood (runAdv2 m n σ c₀ t) (runAdv2 m n σ c₀ t i).pos)) j
          = (canon (neighbourhood (runAdv2 m n σ c₀ t) (runAdv2 m n σ c₀ t i).pos)) j := by
      intro i
      rw [ih]
      exact h t i
    show stepAdv2 m n (σ t) (runAdv2 m n σ c₀ t) = step2 m n (run2 m n c₀ (t))
    rw [stepAdv2_eq_step2 (runAdv2 m n σ c₀ t) (σ t) (fun i => (h' i).1) (fun i j => (h' i).2 j), ih]

/-! ## Evaluating a round of the extended algorithm symbolically -/

/-- The colour a robot takes under the extended algorithm. -/
def actCol2 (own : Colour) (s a1 a2 a3 a4 : Cell) : Colour :=
  (action2 ⟨own, s, canon (nb4 a1 a2 a3 a4)⟩).1

/-- The world direction a robot moves in under the extended algorithm. -/
def actDir2 (own : Colour) (s a1 a2 a3 a4 : Cell) : Option Dir :=
  match (action2 ⟨own, s, canon (nb4 a1 a2 a3 a4)⟩).2 with
  | .stay => none
  | .step d => some (canonFrame (nb4 a1 a2 a3 a4) d)

lemma step2_eq {m n : ℕ} (c : Config m n) (i : Fin 3) :
    step2 m n c i = moveRes m n (c i)
      (actCol2 (c i).col (contentAt c (c i).pos) (nbAt c (c i).pos 0) (nbAt c (c i).pos 1)
        (nbAt c (c i).pos 2) (nbAt c (c i).pos 3))
      (actDir2 (c i).col (contentAt c (c i).pos) (nbAt c (c i).pos 0) (nbAt c (c i).pos 1)
        (nbAt c (c i).pos 2) (nbAt c (c i).pos 3)) := by
  unfold step2 newBot2 viewOf actCol2 actDir2
  rw [← neighbourhood_eq]
  generalize action2 _ = a
  obtain ⟨col, mv⟩ := a
  cases mv <;> rfl

lemma step2_of {m n : ℕ} (c : Config m n) (i : Fin 3) (col : Colour) (d : Option Dir)
    (h : actCol2 (c i).col (contentAt c (c i).pos) (nbAt c (c i).pos 0) (nbAt c (c i).pos 1)
        (nbAt c (c i).pos 2) (nbAt c (c i).pos 3) = col ∧
      actDir2 (c i).col (contentAt c (c i).pos) (nbAt c (c i).pos 0) (nbAt c (c i).pos 1)
        (nbAt c (c i).pos 2) (nbAt c (c i).pos 3) = d) :
    step2 m n c i = moveRes m n (c i) col d := by
  rw [step2_eq, h.1, h.2]

/-- One robot's round under the extended algorithm. -/
syntax "bot2 " term:max term:max : tactic
macro_rules
  | `(tactic| bot2 $col $d) => `(tactic| (
      rw [step2_of _ _ $col $d (by
        simp (disch := omega) only [mk3_0, mk3_1, mk3_2, nbAt, contentAt_mk3, nN_some, nE_some,
          nS_some, nW_some, nN_none, nE_none, nS_none, nW_none, Prod.mk.injEq, natEq_false,
          natEq_true, Nat.add_sub_cancel, false_and, and_false, true_and, and_true, ite_false,
          ite_true]
        decide)]
      simp (disch := omega) only [moveRes, mk3_0, mk3_1, mk3_2, nN_some, nE_some, nS_some,
        nW_some, Nat.add_sub_cancel]
      try (simp only [Bot.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega)))

/-! ## The large grids: the rounds of the old run under the extended algorithm -/

section Grids
variable {m n : ℕ}

theorem step2_d0 (r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hr : 2 ≤ r) (hrm : r + 3 ≤ m) :
    step2 m n (d0 r) = d0 (r + 1) := by
  unfold d0
  refine config_ext3 ?_ ?_ ?_
  · bot2 .K none
  · bot2 .W (some 2)
  · bot2 .K (some 2)

theorem step2_d0_bottom (r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hr : 2 ≤ r) (hrm : r + 2 = m) :
    step2 m n (d0 r) = a0 r := by
  unfold d0 a0
  refine config_ext3 ?_ ?_ ?_
  · bot2 .K none
  · bot2 .W (some 2)
  · bot2 .K (some 0)

theorem step2_a0 (r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hr : 1 ≤ r) (hrm : r + 3 ≤ m) :
    step2 m n (a0 (r + 1)) = a0 r := by
  unfold a0
  obtain h | h : r + 3 = m ∨ r + 3 < m := by omega
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .K none; bot2 .W (some 0); bot2 .K (some 0)]

theorem step2_a0_one (hm : 4 ≤ m) (hn : 3 ≤ n) : step2 m n (a0 1) = h1 := by
  unfold a0 h1
  refine config_ext3 ?_ ?_ ?_
  · bot2 .K none
  · bot2 .W (some 0)
  · bot2 .W (some 1)

theorem step2_h1 (hm : 4 ≤ m) (hn : 3 ≤ n) : step2 m n h1 = h2 := by
  unfold h1 h2
  refine config_ext3 ?_ ?_ ?_
  · bot2 .K (some 2)
  · bot2 .K (some 0)
  · bot2 .K none

theorem step2_h2 (hm : 4 ≤ m) (hn : 3 ≤ n) : step2 m n h2 = h3 := by
  unfold h2 h3
  refine config_ext3 ?_ ?_ ?_
  · bot2 .W (some 2)
  · bot2 .K none
  · bot2 .W none

theorem step2_h3 (hm : 4 ≤ m) (hn : 3 ≤ n) : step2 m n h3 = desc 1 1 := by
  unfold h3 desc
  refine config_ext3 ?_ ?_ ?_
  · bot2 .K (some 1)
  · bot2 .K none
  · bot2 .W none


theorem step2_desc (x r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x < n)
    (hr : 1 ≤ r) (hrm : r + 3 ≤ m) : step2 m n (desc x r) = desc x (r + 1) := by
  unfold desc
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx hxn
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .K (some 2); bot2 .K none; bot2 .W (some 2)]

theorem step2_desc_bottom (x r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x < n)
    (hr : 1 ≤ r) (hrm : r + 2 = m) : step2 m n (desc x r) = asc x r := by
  unfold desc asc
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx hxn
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .K (some 0); bot2 .K none; bot2 .W (some 2)]

theorem step2_asc (x r : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x < n)
    (hrm : r + 3 ≤ m) : step2 m n (asc x (r + 1)) = asc x r := by
  unfold asc
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx hxn
  all_goals obtain h3 | h3 : r + 3 = m ∨ r + 3 < m := by omega
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .K (some 0); bot2 .K none; bot2 .W (some 0)]

theorem step2_asc_top (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x < n) :
    step2 m n (asc x 0) = tower x := by
  unfold asc tower
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx hxn
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .K none; bot2 .K none; bot2 .W (some 0)]

theorem step2_tower (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x + 1 < n) :
    step2 m n (tower x) = shift (x + 1) := by
  unfold tower shift
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n hx (by omega)
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .K (some 1); bot2 .W (some 1); bot2 .W (some 1)]

theorem step2_shift (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 2 ≤ x) (hxn : x < n) :
    step2 m n (shift x) = split x := by
  unfold shift split
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n (by omega) hxn
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .K (some 2); bot2 .W none; bot2 .W none]

theorem step2_split (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hx : 2 ≤ x) (hxn : x < n) :
    step2 m n (split x) = desc x 1 := by
  unfold split desc
  obtain ⟨h1 | h1, h2 | h2⟩ := col_cases x n (by omega) hxn
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .K (some 2); bot2 .K none; bot2 .W (some 2)]

theorem step2_tower_last (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hxn : x + 1 = n) :
    step2 m n (tower x) = fin3 x := by
  unfold tower fin3
  refine config_ext3 ?_ ?_ ?_ <;> [bot2 .K none; bot2 .W (some 1); bot2 .W none]

theorem step2_fin3 (x : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (hxn : x + 1 = n) :
    step2 m n (fin3 x) = fin3 x := by
  unfold fin3
  refine config_ext3 ?_ ?_ ?_ <;> [bot2 .K none; bot2 .W none; bot2 .W none]


/-- The configurations of the old run on the large grids, with the conditions under which
they occur (the phases of `GridThreeRobotsTwoColoursAll`). -/
def GridPhase (m n : ℕ) (c : Config m n) : Prop :=
  (∃ r, 2 ≤ r ∧ r + 2 ≤ m ∧ c = d0 r) ∨ (∃ r, 1 ≤ r ∧ r + 2 ≤ m ∧ c = a0 r) ∨
  c = h1 ∨ c = h2 ∨ c = h3 ∨
  (∃ x r, 1 ≤ x ∧ x < n ∧ 1 ≤ r ∧ r + 2 ≤ m ∧ c = desc x r) ∨
  (∃ x r, 1 ≤ x ∧ x < n ∧ r + 2 ≤ m ∧ c = asc x r) ∨
  (∃ x, 1 ≤ x ∧ x < n ∧ c = tower x) ∨ (∃ x, 2 ≤ x ∧ x < n ∧ c = shift x) ∨
  (∃ x, 2 ≤ x ∧ x < n ∧ c = split x) ∨ (∃ x, x + 1 = n ∧ c = fin3 x)

/-- On the configurations of the old run, the extended algorithm makes the same round as the
old one, and the old round leads to a configuration of the old run. -/
lemma gridPhase_step (hm : 4 ≤ m) (hn : 3 ≤ n) (c : Config m n) (h : GridPhase m n c) :
    step2 m n c = step m n c ∧ GridPhase m n (step m n c) := by
  unfold GridPhase at h ⊢
  rcases h with ⟨r, h1, h2, rfl⟩ | ⟨r, h1, h2, rfl⟩ | rfl | rfl | rfl |
    ⟨x, r, h1, h2, h3, h4, rfl⟩ | ⟨x, r, h1, h2, h3, rfl⟩ | ⟨x, h1, h2, rfl⟩ |
    ⟨x, h1, h2, rfl⟩ | ⟨x, h1, h2, rfl⟩ | ⟨x, h1, rfl⟩
  · rcases (show r + 3 ≤ m ∨ r + 2 = m by omega) with h | h
    · rw [step2_d0 r hm hn h1 h, step_d0 r hm hn h1 h]
      exact ⟨rfl, Or.inl ⟨r + 1, by omega, by omega, rfl⟩⟩
    · rw [step2_d0_bottom r hm hn h1 h, step_d0_bottom r hm hn h1 h]
      exact ⟨rfl, Or.inr (Or.inl ⟨r, by omega, by omega, rfl⟩)⟩
  · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rcases (show r = 0 ∨ 1 ≤ r by omega) with h | h
    · subst h
      rw [step2_a0_one hm hn, step_a0_one hm hn]
      exact ⟨rfl, by simp⟩
    · rw [step2_a0 r hm hn h (by omega), step_a0 r hm hn h (by omega)]
      exact ⟨rfl, Or.inr (Or.inl ⟨r, h, by omega, rfl⟩)⟩
  · rw [step2_h1 hm hn, step_h1 hm hn]; exact ⟨rfl, by simp⟩
  · rw [step2_h2 hm hn, step_h2 hm hn]; exact ⟨rfl, by simp⟩
  · rw [step2_h3 hm hn, step_h3 hm hn]
    refine ⟨rfl, ?_⟩
    right; right; right; right; right; left
    exact ⟨1, 1, le_refl _, by omega, le_refl _, by omega, rfl⟩
  · rcases (show r + 3 ≤ m ∨ r + 2 = m by omega) with h | h
    · rw [step2_desc x r hm hn h1 h2 h3 h, step_desc x r hm hn h1 h2 h3 h]
      refine ⟨rfl, ?_⟩
      right; right; right; right; right; left
      exact ⟨x, r + 1, h1, h2, by omega, by omega, rfl⟩
    · rw [step2_desc_bottom x r hm hn h1 h2 h3 h, step_desc_bottom x r hm hn h1 h2 h3 h]
      refine ⟨rfl, ?_⟩
      right; right; right; right; right; right; left
      exact ⟨x, r, h1, h2, by omega, rfl⟩
  · rcases (show r = 0 ∨ 1 ≤ r by omega) with h | h
    · subst h
      rw [step2_asc_top x hm hn h1 h2, step_asc_top x hm hn h1 h2]
      refine ⟨rfl, ?_⟩
      right; right; right; right; right; right; right; left
      exact ⟨x, h1, h2, rfl⟩
    · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [step2_asc x r hm hn h1 h2 (by omega), step_asc x r hm hn h1 h2 (by omega)]
      refine ⟨rfl, ?_⟩
      right; right; right; right; right; right; left
      exact ⟨x, r, h1, h2, by omega, rfl⟩
  · rcases (show x + 1 < n ∨ x + 1 = n by omega) with h | h
    · rw [step2_tower x hm hn h1 h, step_tower x hm hn h1 h]
      refine ⟨rfl, ?_⟩
      right; right; right; right; right; right; right; right; left
      exact ⟨x + 1, by omega, h, rfl⟩
    · rw [step2_tower_last x hm hn h, step_tower_last x hm hn h]
      refine ⟨rfl, ?_⟩
      right; right; right; right; right; right; right; right; right; right
      exact ⟨x, h, rfl⟩
  · rw [step2_shift x hm hn h1 h2, step_shift x hm hn h1 h2]
    refine ⟨rfl, ?_⟩
    right; right; right; right; right; right; right; right; right; left
    exact ⟨x, h1, h2, rfl⟩
  · rw [step2_split x hm hn h1 h2, step_split x hm hn h1 h2]
    refine ⟨rfl, ?_⟩
    right; right; right; right; right; left
    exact ⟨x, 1, by omega, h2, le_refl _, by omega, rfl⟩
  · rw [step2_fin3 x hm hn h1, step_fin3 x hm hn h1]
    refine ⟨rfl, ?_⟩
    right; right; right; right; right; right; right; right; right; right
    exact ⟨x, h1, rfl⟩

/-- **On the large grids, the run of the extended algorithm from the old start is the old
run**: the eight new views never occur there. -/
theorem run2_eq_run (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ∀ t, run2 m n (start m n) t = run m n (start m n) t := by
  have key : ∀ t, run2 m n (start m n) t = run m n (start m n) t ∧
      GridPhase m n (run m n (start m n) t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨rfl, Or.inl ⟨2, le_refl _, by omega, start_eq⟩⟩
    | succ t ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨h3, h4⟩ := gridPhase_step hm hn _ h2
      refine ⟨?_, h4⟩
      show step2 m n (run2 m n (start m n) t) = step m n (run m n (start m n) t)
      rw [h1, h3]
  exact fun t => (key t).1

/-- The nodes recorded by `runVisited` are held by a robot at some time. -/
lemma runVisited_sub (c₀ : Config m n) :
    ∀ T q, q ∈ (runVisited m n c₀ T).2.1 → ∃ t ≤ T, ∃ i, (run m n c₀ t i).pos = q := by
  intro T
  induction T with
  | zero =>
    intro q hq
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hq
    exact ⟨0, le_refl _, i, hi⟩
  | succ T ih =>
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · obtain ⟨t, ht, i, hi⟩ := ih q h
      exact ⟨t, by omega, i, hi⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      refine ⟨T + 1, le_refl _, i, ?_⟩
      rw [← hi, runVisited_run]
      rfl

end Grids

/-- **(2) The large grids.**  On every grid with `m ≥ 4` rows and `n ≥ 3` columns, the
extended algorithm, from the old start, explores every node and the robots stop for ever in
the final tower at the north-east corner. -/
theorem grid_explores_terminates (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ∃ T, (∀ t, T ≤ t → run2 m n (start m n) t = finalConfig m n) ∧
      allNodes m n ⊆ visited2 m n (start m n) T := by
  obtain ⟨T, hstop, hvis⟩ := stops_forever_all m n hm hn
  refine ⟨T, fun t ht => (run2_eq_run hm hn t).trans (hstop t ht), ?_⟩
  intro q hq
  obtain ⟨t, ht, i, hi⟩ := runVisited_sub (start m n) T q (hvis hq)
  exact mem_visited2 ht i (by rw [run2_eq_run hm hn]; exact hi)

/-- **(2), for every scheduler.** -/
theorem grid_explores_terminates_for_every_scheduler (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n)
    (σ : ℕ → Fin 3 → (Dir → Dir))
    (h : ∀ t i, σ t i ∈ syms ∧
      ∀ j, (perm (σ t i) (neighbourhood (run2 m n (start m n) t) (run2 m n (start m n) t i).pos)) j
        = (canon (neighbourhood (run2 m n (start m n) t) (run2 m n (start m n) t i).pos)) j) :
    ∃ T, (∀ t, T ≤ t → runAdv2 m n σ (start m n) t = finalConfig m n) ∧
      allNodes m n ⊆ visited2 m n (start m n) T := by
  obtain ⟨T, hstop, hvis⟩ := grid_explores_terminates m n hm hn
  exact ⟨T, fun t ht => (runAdv2_eq_run2 m n σ (start m n) h t).trans (hstop t ht), hvis⟩

/-! ## The strips of width two -/

section Strips
variable {m : ℕ}

/-- The start on the strips: a tower `{W,K}` at `(0,0)` and a `W` at `(0,1)` (in the Python
encoding `[(0,0,W),(0,0,K),(0,1,W)]`, robots `0, 1, 2` in this order). -/
def stripStart (m n : ℕ) : Config m n := mk3 ⟨(0, 0), .W⟩ ⟨(0, 0), .K⟩ ⟨(0, 1), .W⟩
/-- After the first round. -/
def s1 : Config m 2 := mk3 ⟨(0, 0), .W⟩ ⟨(1, 0), .K⟩ ⟨(1, 1), .K⟩
/-- The four configurations of the cycle of rows `r` and `r+1`. -/
def sq (r : ℕ) : Config m 2 := mk3 ⟨(r + 1, 0), .W⟩ ⟨(r, 0), .W⟩ ⟨(r + 1, 0), .K⟩
def sc2 (r : ℕ) : Config m 2 := mk3 ⟨(r + 1, 0), .W⟩ ⟨(r, 0), .W⟩ ⟨(r + 1, 1), .K⟩
def sc3 (r : ℕ) : Config m 2 := mk3 ⟨(r + 1, 1), .W⟩ ⟨(r, 0), .K⟩ ⟨(r + 1, 0), .K⟩
def sc4 (r : ℕ) : Config m 2 := mk3 ⟨(r + 1, 0), .W⟩ ⟨(r, 0), .K⟩ ⟨(r + 1, 0), .K⟩
/-- The final 3-tower at the south-west corner `(r+1,0)`, `r + 2 = m`. -/
def sfin (r : ℕ) : Config m 2 := mk3 ⟨(r + 1, 0), .W⟩ ⟨(r + 1, 0), .W⟩ ⟨(r + 1, 0), .K⟩

theorem step2_stripStart (hm : 3 ≤ m) : step2 m 2 (stripStart m 2) = s1 := by
  unfold stripStart s1
  refine config_ext3 ?_ ?_ ?_ <;> [bot2 .W none; bot2 .K (some 2); bot2 .K (some 2)]

theorem step2_s1 (hm : 3 ≤ m) : step2 m 2 s1 = sc4 0 := by
  unfold s1 sc4
  refine config_ext3 ?_ ?_ ?_ <;> [bot2 .W (some 2); bot2 .K (some 0); bot2 .K (some 3)]

theorem step2_sc4 (r : ℕ) (hm : 3 ≤ m) (hr : r + 3 ≤ m) : step2 m 2 (sc4 r) = sq (r + 1) := by
  unfold sc4 sq
  obtain h | h : r = 0 ∨ 1 ≤ r := by omega
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .W (some 2); bot2 .W (some 2); bot2 .K (some 2)]

theorem step2_sc4_last (r : ℕ) (hm : 3 ≤ m) (hr : r + 2 = m) : step2 m 2 (sc4 r) = sfin r := by
  unfold sc4 sfin
  obtain h | h : r = 0 ∨ 1 ≤ r := by omega
  all_goals try (exfalso; omega)
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .W none; bot2 .W (some 2); bot2 .K none]

theorem step2_sq (r : ℕ) (hm : 3 ≤ m) (hr : 1 ≤ r) (hrm : r + 2 ≤ m) :
    step2 m 2 (sq r) = sc2 r := by
  unfold sq sc2
  obtain h | h : r + 2 = m ∨ r + 3 ≤ m := by omega
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .W none; bot2 .W none; bot2 .K (some 1)]

theorem step2_sc2 (r : ℕ) (hm : 3 ≤ m) (hr : 1 ≤ r) (hrm : r + 2 ≤ m) :
    step2 m 2 (sc2 r) = sc3 r := by
  unfold sc2 sc3
  obtain h | h : r + 2 = m ∨ r + 3 ≤ m := by omega
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .W (some 1); bot2 .K none; bot2 .K (some 3)]

theorem step2_sc3 (r : ℕ) (hm : 3 ≤ m) (hr : 1 ≤ r) (hrm : r + 2 ≤ m) :
    step2 m 2 (sc3 r) = sc4 r := by
  unfold sc3 sc4
  obtain h | h : r + 2 = m ∨ r + 3 ≤ m := by omega
  all_goals refine config_ext3 ?_ ?_ ?_ <;> [bot2 .W (some 3); bot2 .K none; bot2 .K none]

theorem step2_sfin (r : ℕ) (hm : 3 ≤ m) (hr : r + 2 = m) : step2 m 2 (sfin r) = sfin r := by
  unfold sfin
  refine config_ext3 ?_ ?_ ?_ <;> [bot2 .W none; bot2 .W none; bot2 .K none]

lemma run2_succ_of {t : ℕ} {X Y : Config m 2} (h : run2 m 2 (stripStart m 2) t = X)
    (hs : step2 m 2 X = Y) : run2 m 2 (stripStart m 2) (t + 1) = Y := by
  show step2 m 2 (run2 m 2 (stripStart m 2) t) = Y
  rw [h, hs]

/-- The cycle: at time `4r + 2` the configuration is `sc4 r`. -/
lemma run2_strip (hm : 3 ≤ m) : ∀ r, r + 2 ≤ m → run2 m 2 (stripStart m 2) (4 * r + 2) = sc4 r := by
  intro r
  induction r with
  | zero =>
    intro _
    exact run2_succ_of (run2_succ_of rfl (step2_stripStart hm)) (step2_s1 hm)
  | succ r ih =>
    intro hr
    have h1 := run2_succ_of (ih (by omega)) (step2_sc4 r hm (by omega))
    have h2 := run2_succ_of h1 (step2_sq (r + 1) hm (by omega) hr)
    have h3 := run2_succ_of h2 (step2_sc2 (r + 1) hm (by omega) hr)
    have h4 := run2_succ_of h3 (step2_sc3 (r + 1) hm (by omega) hr)
    rw [show 4 * r + 2 + 1 + 1 + 1 + 1 = 4 * (r + 1) + 2 by omega] at h4
    exact h4

/-- The rows `r + 1` of the strip are visited in the cycle of `sq r` and `sc2 r`. -/
lemma run2_strip_rows (hm : 3 ≤ m) (r : ℕ) (hr : r + 3 ≤ m) :
    run2 m 2 (stripStart m 2) (4 * r + 3) = sq (r + 1) ∧
      run2 m 2 (stripStart m 2) (4 * r + 4) = sc2 (r + 1) := by
  have h1 := run2_succ_of (run2_strip hm r (by omega)) (step2_sc4 r hm (by omega))
  exact ⟨h1, run2_succ_of h1 (step2_sq (r + 1) hm (by omega) (by omega))⟩

/-- **(3) The strips.**  On every strip with `m ≥ 3` rows and two columns, the extended
algorithm, from the strip start, explores every node, and the robots stop for ever in the
3-tower at the south-west corner. -/
theorem strip_explores_terminates (m : ℕ) (hm : 3 ≤ m) :
    ∃ T, (∀ t, T ≤ t → run2 m 2 (stripStart m 2) t = sfin (m - 2)) ∧
      allNodes m 2 ⊆ visited2 m 2 (stripStart m 2) T := by
  have hlast := run2_succ_of (run2_strip hm (m - 2) (by omega))
    (step2_sc4_last (m - 2) hm (by omega))
  refine ⟨4 * (m - 2) + 2 + 1, ?_, ?_⟩
  · intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hlast
    | succ t _ ih => exact run2_succ_of ih (step2_sfin (m - 2) hm (by omega))
  · intro q hq
    obtain ⟨r, y⟩ := q
    have hq' : r ∈ Finset.range m ∧ y ∈ Finset.range 2 := Finset.mem_product.mp hq
    simp only [Finset.mem_range] at hq'
    obtain ⟨hr, hy⟩ := hq'
    rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with h | h | h
    · subst h
      rcases (show y = 0 ∨ y = 1 by omega) with h | h <;> subst h
      · exact mem_visited2 (t := 0) (by omega) 0 rfl
      · exact mem_visited2 (t := 0) (by omega) 2 rfl
    · subst h
      have h1 : run2 m 2 (stripStart m 2) (0 + 1) = s1 :=
        run2_succ_of (t := 0) (X := stripStart m 2) rfl (step2_stripStart hm)
      rcases (show y = 0 ∨ y = 1 by omega) with h | h <;> subst h
      · exact mem_visited2 (t := 1) (by omega) 1 (by rw [h1]; rfl)
      · exact mem_visited2 (t := 1) (by omega) 2 (by rw [h1]; rfl)
    · obtain ⟨hq1, hq2⟩ := run2_strip_rows hm (r - 2) (by omega)
      rcases (show y = 0 ∨ y = 1 by omega) with h' | h' <;> subst h'
      · exact mem_visited2 (t := 4 * (r - 2) + 3) (by omega) 0
          (by rw [hq1]; simp [sq]; omega)
      · exact mem_visited2 (t := 4 * (r - 2) + 4) (by omega) 2
          (by rw [hq2]; simp [sc2]; omega)

/-- **(3), for every scheduler.** -/
theorem strip_explores_terminates_for_every_scheduler (m : ℕ) (hm : 3 ≤ m)
    (σ : ℕ → Fin 3 → (Dir → Dir))
    (h : ∀ t i, σ t i ∈ syms ∧
      ∀ j, (perm (σ t i) (neighbourhood (run2 m 2 (stripStart m 2) t)
          (run2 m 2 (stripStart m 2) t i).pos)) j
        = (canon (neighbourhood (run2 m 2 (stripStart m 2) t)
          (run2 m 2 (stripStart m 2) t i).pos)) j) :
    ∃ T, (∀ t, T ≤ t → runAdv2 m 2 σ (stripStart m 2) t = sfin (m - 2)) ∧
      allNodes m 2 ⊆ visited2 m 2 (stripStart m 2) T := by
  obtain ⟨T, hstop, hvis⟩ := strip_explores_terminates m hm
  exact ⟨T, fun t ht => (runAdv2_eq_run2 m 2 σ (stripStart m 2) h t).trans (hstop t ht), hvis⟩

end Strips

#print axioms grid_explores_terminates_for_every_scheduler
#print axioms strip_explores_terminates_for_every_scheduler
#print axioms action2_viewTable
#print axioms grid_explores_terminates
#print axioms strip_explores_terminates
#print axioms run2_eq_run

end MobilityMatters.Theorems.GridThreeRobotsStrips
