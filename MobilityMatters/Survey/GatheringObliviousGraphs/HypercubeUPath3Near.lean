module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HframeSq
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3SquareShared

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, endpoint rule inside the square

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9 ("all P3 are
equivalent"), §3 p.4 (an occupancy is gatherable if one algorithm gathers all its placements).
Subtask of #1170 (`cube_path3_bad`, `HypercubeUPath3.lean`), which proves the case where the rule
does not move a robot of two adjacent occupied nodes onto the other one.

Case: the endpoint of the path moves to the centre (`some a`) or to the fourth corner of the
square spanned by the path (`some b`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_near` | PROVED (stub filled; table below) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3Near

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3Far

/-! ## Status (hub task #1191)

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, endpoint rule to the centre or the fourth corner | `path3_bad_near` | PROVED |
| the fourth-corner case (three robots circling the square, period 12) | `near_b` | PROVED |
| the centre case (four robots on two adjacent nodes, period 8) | `near_a` | PROVED |

**Proof.**  The square spanned at `y` by the coordinates `a, b` is encoded by `Bool × Bool`
(`sqN`); the adversary uses only the frames `1` and `swap a b` (`frS`).  Through such a frame the
view of a robot at a corner reads only the corners' differences `relS` (`view_sq`), so two views
agree as soon as the finite sets of differences agree (`view_sq_eq`), which `decide` checks on
the tables of the two periodic runs (`tab1`, `tab0`, `tab2`).  The positions of each run stay on
at least two corners, so no round is gathered.
-/

/-! ## 4. To the fourth corner: three robots circling the square (period 12) -/

/-- The twelve configurations; robot `t mod 3` is active in round `t`. -/
def orb1 : Fin 12 → Fin 3 → Bool × Bool :=
  ![![(true, false), (false, false), (false, true)],
    ![(true, true), (false, false), (false, true)],
    ![(true, true), (true, false), (false, true)],
    ![(true, true), (true, false), (false, false)],
    ![(false, true), (true, false), (false, false)],
    ![(false, true), (true, true), (false, false)],
    ![(false, true), (true, true), (true, false)],
    ![(false, false), (true, true), (true, false)],
    ![(false, false), (false, true), (true, false)],
    ![(false, false), (false, true), (true, true)],
    ![(true, false), (false, true), (true, true)],
    ![(true, false), (false, false), (true, true)]]

/-- The index of round `t` in the period `12` of the fourth-corner run: `t mod 12`. -/
def i1 (t : ℕ) : Fin 12 := ⟨t % 12, Nat.mod_lt _ (by norm_num)⟩
/-- The robot active at the index `i` of the period `12`: `i mod 3` (this is `t mod 3` for
`i = i1 t`, since `3` divides `12`). -/
def a3 (i : Fin 12) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩
/-- The next index of the period `12`. -/
def n12 (i : Fin 12) : Fin 12 := ⟨(i.val + 1) % 12, Nat.mod_lt _ (by norm_num)⟩
/-- The frame: `1` in even rounds, `swap a b` in odd rounds. -/
def flI (i : Fin 12) : Bool := decide (i.val % 2 = 1)

/-- The run of the fourth-corner case. -/
def S1 (t : ℕ) : Fin 3 → Bool × Bool := orb1 (i1 t)

/-- **The table of the fourth-corner run**, checked by `decide` for each of the twelve indices `i`:
(1) the active robot `a3 i`, in the frame `frS a b (flI i)`, sees the same set of differences as
the canonical endpoint view (`cE` at `(true, false)`), so the rule answers it as in `hE`, `some b`;
(2) that answer, read in its frame, takes it to its corner at the index `n12 i`;
(3) no other robot changes between the indices `i` and `n12 i`;
(4) the robots `0` and `1` stand on different corners. -/
theorem tab1 : ∀ i : Fin 12,
    (∀ q, (∃ r, relS (flI i) (orb1 i (a3 i)) (orb1 i r) = q) ↔
      (∃ r, relS false (true, false) (cE r) = q)) ∧
    relS (flI i) (orb1 i (a3 i)) (orb1 (n12 i) (a3 i)) = (!true, true) ∧
    Function.update (orb1 i) (a3 i) (orb1 (n12 i) (a3 i)) = orb1 (n12 i) ∧
    orb1 i 0 ≠ orb1 i 1 := by decide

/-- The configuration after round `t` of the fourth-corner run is `S1 (t + 1)` (by `tab1` (3)
and `(t mod 12 + 1) mod 12 = (t + 1) mod 12`). -/
theorem S1_succ (t : ℕ) :
    Function.update (orb1 (i1 t)) (a3 (i1 t)) (orb1 (n12 (i1 t)) (a3 (i1 t))) = S1 (t + 1) := by
  rw [(tab1 _).2.2.1]
  show orb1 (n12 (i1 t)) = orb1 (i1 (t + 1))
  exact congrArg orb1 (Fin.ext (show (t % 12 + 1) % 12 = (t + 1) % 12 by omega))

/-- **The endpoint moves to the fourth corner**: three single robots on the path circle the
square and stay on three distinct corners. -/
theorem near_b (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Wd d) {a b : Fin d} (hab : a ≠ b)
    (hE : u.move d (hview .none (fun r => sqN y a b (cE r)) (sqN y a b (true, false))
      (frS a b false)) = some (if true then b else a)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by norm_num, fun r => sqN y a b (S1 0 r)⟩ := by
  refine not_solves_of (mkExec hd (by norm_num) _ u (fun t r => sqN y a b (S1 t r))
    (fun t _ => frS a b (flI (i1 t))) rfl (fun t => ?_)) (fun t hg => ?_)
  · have hact : actId 3 (by norm_num) t = a3 (i1 t) :=
      Fin.ext (show t % 3 = t % 12 % 3 by omega)
    rw [hact]
    exact step_sq u y hab cE (true, false) true hE (orb1 (i1 t)) (a3 (i1 t)) (flI (i1 t))
      (orb1 (n12 (i1 t)) (a3 (i1 t))) (S1 (t + 1)) (tab1 _).1 (tab1 _).2.1 (S1_succ t)
  · exact (tab1 (i1 t)).2.2.2 (sq_inj y hab (v := S1 t 0) (w := S1 t 1) (hg 0 1))

/-! ## 5. To the centre: four robots on two adjacent nodes (period 8) -/

/-- The start: `r0` on `flipR y a`, `r2` on `y`, `r1` and `r3` on `flipR y b`. -/
def st2 : Fin 4 → Bool × Bool := ![(true, false), (false, true), (false, false), (false, true)]

/-- The eight configurations from round `1` on (`false`: `y`, `true`: `flipR y b`). -/
def orb2 : Fin 8 → Fin 4 → Bool × Bool :=
  ![![(false, false), (false, true), (false, false), (false, true)],
    ![(false, false), (false, false), (false, false), (false, true)],
    ![(false, false), (false, false), (false, true), (false, true)],
    ![(false, false), (false, false), (false, true), (false, false)],
    ![(false, true), (false, false), (false, true), (false, false)],
    ![(false, true), (false, true), (false, true), (false, false)],
    ![(false, true), (false, true), (false, false), (false, false)],
    ![(false, true), (false, true), (false, false), (false, true)]]

/-- The index of round `t` in the period `8` of the centre run: `t mod 8`, so that
`S2 (t + 1) = orb2 (i2 t)`. -/
def i2 (t : ℕ) : Fin 8 := ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩
/-- The robot active in round `t + 1` of the centre run, for `j = i2 t`: `(j + 1) mod 4` (this is
`(t + 1) mod 4`, since `4` divides `8`). -/
def a4 (j : Fin 8) : Fin 4 := ⟨(j.val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩
/-- The next index of the period `8`. -/
def n8 (j : Fin 8) : Fin 8 := ⟨(j.val + 1) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- The run of the centre case. -/
def S2 : ℕ → Fin 4 → Bool × Bool
  | 0 => st2
  | t + 1 => orb2 (i2 t)

/-- The frame: `1` in round `0`, `swap a b` afterwards. -/
def fl2 : ℕ → Bool
  | 0 => false
  | _ + 1 => true

/-- **Round `0` of the centre run**, checked by `decide`: robot `0` at `(true, false)`
(`flipR y a`), in the frame `1`, sees the same set of differences as the canonical endpoint view
(`cE` at `(true, false)`), so the rule answers it as in `hE`, `some a`; that move takes it to `y`
(`orb2 0 0`), which gives `S2 1`; and in `S2 0` the robots `0` and `1` stand on different
corners. -/
theorem tab0 :
    (∀ q, (∃ r, relS false (S2 0 0) (S2 0 r) = q) ↔
      (∃ r, relS false (true, false) (cE r) = q)) ∧
    relS false (S2 0 0) (orb2 0 0) = (!false, false) ∧
    Function.update (S2 0) 0 (orb2 0 0) = S2 1 ∧ S2 0 0 ≠ S2 0 1 := by decide

/-- **The table of the centre run from round `1` on**, checked by `decide` for each of the eight
indices `j`: (1) the active robot `a4 j`, in the frame `frS a b true` (`swap a b`), sees the same
set of differences as the canonical pair view (`cA` at `(false, false)`), so the rule answers it
as in `hA`, `some a`; (2) read in the frame `swap a b`, that answer moves it along `b`, to its
corner at the index `n8 j` (`y` or `flipR y b`); (3) no other robot changes between the indices
`j` and `n8 j`; (4) some robot stands on a corner other than robot `0`'s. -/
theorem tab2 : ∀ j : Fin 8,
    (∀ q, (∃ r, relS true (orb2 j (a4 j)) (orb2 j r) = q) ↔
      (∃ r, relS false (false, false) (cA r) = q)) ∧
    relS true (orb2 j (a4 j)) (orb2 (n8 j) (a4 j)) = (!false, false) ∧
    Function.update (orb2 j) (a4 j) (orb2 (n8 j) (a4 j)) = orb2 (n8 j) ∧
    ∃ r, orb2 j r ≠ orb2 j 0 := by decide

/-- The configuration after round `t + 1` of the centre run is `S2 (t + 2)` (by `tab2` (3)
and `(t mod 8 + 1) mod 8 = (t + 1) mod 8`). -/
theorem S2_succ (t : ℕ) :
    Function.update (orb2 (i2 t)) (a4 (i2 t)) (orb2 (n8 (i2 t)) (a4 (i2 t))) = S2 (t + 2) := by
  rw [(tab2 _).2.2.1]
  show orb2 (n8 (i2 t)) = orb2 (i2 (t + 1))
  exact congrArg orb2 (Fin.ext (show (t % 8 + 1) % 8 = (t + 1) % 8 by omega))

/-- **The endpoint moves onto the centre**: four robots; after round `0` they stand on two
adjacent nodes, and every active robot moves onto the other one (`hA`, frame `swap a b`). -/
theorem near_a (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Wd d) {a b : Fin d} (hab : a ≠ b)
    (hA : u.move d (hview .none (fun r => sqN y a b (cA r)) (sqN y a b (false, false))
      (frS a b false)) = some (if false then b else a))
    (hE : u.move d (hview .none (fun r => sqN y a b (cE r)) (sqN y a b (true, false))
      (frS a b false)) = some (if false then b else a)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 4, by norm_num, fun r => sqN y a b (S2 0 r)⟩ := by
  refine not_solves_of (mkExec hd (by norm_num) _ u (fun t r => sqN y a b (S2 t r))
    (fun t _ => frS a b (fl2 t)) rfl (fun t => ?_)) (fun t hg => ?_)
  · cases t with
    | zero =>
      have hact : actId 4 (by norm_num) 0 = 0 := rfl
      rw [hact]
      exact step_sq u y hab cE (true, false) false hE (S2 0) 0 false (orb2 0 0) (S2 1)
        tab0.1 tab0.2.1 tab0.2.2.1
    | succ t =>
      have hact : actId 4 (by norm_num) (t + 1) = a4 (i2 t) :=
        Fin.ext (show (t + 1) % 4 = (t % 8 + 1) % 4 by omega)
      rw [hact]
      exact step_sq u y hab cA (false, false) false hA (orb2 (i2 t)) (a4 (i2 t)) true
        (orb2 (n8 (i2 t)) (a4 (i2 t))) (S2 (t + 2)) (tab2 _).1 (tab2 _).2.1 (S2_succ t)
  · cases t with
    | zero => exact tab0.2.2.2 (sq_inj y hab (v := S2 0 0) (w := S2 0 1) (hg 0 1))
    | succ t =>
      obtain ⟨r, hr⟩ := (tab2 (i2 t)).2.2.2
      exact hr (sq_inj y hab (v := S2 (t + 1) r) (w := S2 (t + 1) 0) (hg r 0))

/-- The path `flipR y a – y – flipR y b`.  `hA`: in the frame `1`, a robot at `y` whose only
other occupied node is `flipR y a` moves onto it.  `hE`: the answer of the rule for the
endpoint `flipR y a` of the path, in the frame `1`. -/
theorem path3_bad_near (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b : Fin d)
    (hab : a ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some a ∨
      u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some b) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  rw [canE y a b] at hE
  rcases hE with hE | hE
  · rw [canA y a b] at hA
    obtain ⟨m1, m2, m3, m4⟩ := memb y a b (S2 0) (by decide) (by decide) (by decide) (by decide)
    exact ⟨4, by norm_num, fun r => sqN y a b (S2 0 r), m1, m2, m3, m4, near_a u hd y hab hA hE⟩
  · obtain ⟨m1, m2, m3, m4⟩ := memb y a b (S1 0) (by decide) (by decide) (by decide) (by decide)
    exact ⟨3, by norm_num, fun r => sqN y a b (S1 0 r), m1, m2, m3, m4, near_b u hd y hab hE⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3Near
