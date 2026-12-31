module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Exclusive perpetual ring exploration without chirality
# (Blin, Milani, Potop-Butucaru, Tixeuil, 2010)

Lélia Blin, Alessia Milani, Maria Potop-Butucaru, Sébastien Tixeuil.
*Exclusive perpetual ring exploration without chirality.*  Research report
inria-00464206, Université d'Évry Val d'Essonne, 2010 (published as
DISC 2010, LNCS 6343, pp. 312–327).  The PDF read here is the HAL research
report `papers/Blin2010Exclusive.report.pdf`.

This file formalises the paper's model for at most three robots and the
impossibility results of its Appendix B: Observation 1, Lemma 12 (one robot),
Corollary 1 on the odd rings (two robots), and Theorem 1 (three robots) for the
rings of 3, 4 and 5 nodes.

## The model (paper, Section 2 and Appendix B)

* **The ring.**  `n` nodes, anonymous and unoriented (`ZMod n`; the orientation is
  used only to describe configurations, never given to the robots).
* **The robots.**  `k` identical, anonymous, oblivious robots without chirality;
  they see the positions of the other robots.
* **Configurations** (Definition 1): the gaps `gaps i` (empty nodes between robot `i`
  and robot `i+1`, clockwise) and the node of robot `0`.  At most one robot per node
  (the gaps are natural numbers).
* **The view** (Appendix B): the unordered pair of the two adjacent gaps.  For
  `k ≤ 3` this determines everything a robot sees up to its unknown orientation, so
  it is the paper's view; for `k ≥ 4` it is coarser than the paper's (full
  visibility), so **the model is faithful only for `k ≤ 3`**, which is the range of
  every theorem below.
* **Moves.**  A protocol maps a view to "stay" or "move towards the side whose gap
  is `e`"; when the two gaps are equal the robot cannot tell its sides apart and the
  scheduler chooses the direction.
* **The scheduler.**  The paper uses CORDA with instantaneous moves.  The executions
  here activate a nonempty set of robots that look and move atomically; they are
  CORDA executions, so the impossibilities proved against them hold in the paper's
  model.  Fairness: every robot is activated infinitely often.
* **Exclusivity** (`AlwaysExclusive`) is a requirement on the protocol: from every
  reachable configuration, any activation keeps all gaps non-negative (no two robots
  on a node, no two robots crossing an edge).
* **The task** (`Solves`): exclusivity, and every fair execution makes every robot
  visit every node infinitely often.  The adversary chooses the start, so an
  impossibility reads `∀ P, ∃ c₀, ¬ Solves hk P c₀` (the theorems below give the
  start, or hold for every start).

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| Model (Section 2, p. 3), Definition 1 (p. 15), the view (p. 15) | `Cfg`, `posOf`, `view`, `Dec`, `Proto`, `dirOf`, `newGaps`, `newBase`, `Step`, `Exec`, `Reach`, `AlwaysExclusive`, `ExploresPerpetually`, `Solves` | DEFINED (faithful for `k ≤ 3`; CORDA restricted to atomic activations, sound for impossibilities) |
| Observation 1 (p. 14): in every configuration some robot must move | `observation1` | PROVED (`n ≥ 2`, for the configuration the execution starts in; every configuration is a possible start) |
| Lemma 12 (p. 15): one robot cannot explore a ring of size `n ≥ 3` | `lemma12_one_robot` | PROVED (every start) |
| Corollary 1 (p. 16): two robots cannot explore a ring | `corollary1_odd` | PROVED for odd `n` (every start), which is what the paper's one-line proof covers; even `n`: NOT STATED |
| Theorem 1 (p. 16): three robots cannot explore a ring with `n < 10` | `theorem1_three`, `theorem1_four`, `theorem1_five` | PROVED for `n = 3` (every start), `n = 4` (start `(0,0,1)`), `n = 5` (start `(0,0,2)`); `n = 6, 7, 8, 9`: NOT STATED |
| Lemma 14 (p. 15): a solving protocol moves `R` in some semi-symmetric configuration where `R` has a symmetric view | — | NOT STATED (the proof of Theorem 1 for `n = 5` here does a direct case split instead) |
| Lemma 10 (p. 14): one robot cannot explore a chain | — | NOT STATED (no chains in this model) |
| Lemma 11 (p. 14): a chain cannot be explored exclusively | — | NOT STATED |
| Lemma 13 (p. 15): Flocchini et al.'s algorithm, `gcd(n,k) = 1` | — | NOT STATED (a cited result of another paper) |
| Lemma 1 (p. 5): from a legitimate configuration the robots shift by one | — | NOT STATED (the three-robot protocol is not formalised) |
| Lemma 2 (p. 5): the service time is `kn` | — | NOT STATED |
| Lemma 3 (p. 5): convergence to a legitimate configuration | — | NOT STATED |
| Lemma 4 (p. 6): `n-2` robots cannot explore | — | NOT STATED (`k ≥ 4`: the view of this model is not the paper's) |
| Lemma 5 (p. 7): `n-k` robots cannot explore when `k ∣ n` | — | NOT STATED (as Lemma 4) |
| Lemma 6 (p. 7): `n-3` robots cannot explore | — | NOT STATED (as Lemma 4) |
| Lemma 7 (p. 8): `n-4` robots cannot explore | — | NOT STATED (as Lemma 4) |
| Lemma 8 (p. 11): the `n-5` protocol converges | — | NOT STATED |
| Lemma 9 (p. 12): the `n-5` protocol explores | — | NOT STATED |

Genuinely proved: Observation 1, Lemma 12, and the parts of Corollary 1 (odd `n`)
and Theorem 1 (`n = 3, 4, 5`) that the paper proves; no hypothesis carries any part
of these arguments.

## Remarks on the paper (each checked against the PDF)

* **Theorem 1, `n = 3, 6, 9`.**  The report dismisses them with "these numbers of
  nodes are multiple of the number of robots, in which case perpetual exploration
  is impossible (cf., Lemma 13)".  Lemma 13 is a *possibility* result of Flocchini
  et al. under `gcd(n, k) = 1`, so it does not by itself give the impossibility.
  The case `n = 3` is immediate (the ring is full; `theorem1_three`), and `n = 6`
  is an instance of the paper's own Lemma 5 (`n - 3` robots, `3 ∣ 6`).
* **Theorem 1, `n = 7, 8`.**  The report says these "lead to tedious case-by-case
  analyses, which are skipped in this extended abstract".
* **Corollary 1.**  The proof is one sentence about `n` "coprime with 2"; the even
  rings are not argued.
* **Definition 1** says "a triple of positive integers", but the paper's own
  configurations, e.g. `(0, 0, 1)`, have zero entries: non-negative is meant.
-/

namespace MobilityMatters.Papers.Blin2010Exclusive

open Finset

variable {n k : ℕ}

/-! ## The ring -/

/-- The ring of `n` nodes: `ZMod n` (paper, Section 2). -/
abbrev Ring (n : ℕ) := ZMod n

/-! ## Configurations -/

/-- **A configuration of `k` anonymous robots on a ring of `n` nodes** (paper, Section 2
and Appendix B, Definition 1).

The robots are numbered in clockwise order; `gaps i` is the number of *empty*
nodes between robot `i` and robot `i+1` (cyclically) — the paper's "distance
between two consecutive robots" — and `base` is the node of robot `0`.  The
robots and the gaps fill the ring.

The labels are in *cyclic* clockwise order: robot `i+1` is the next robot
clockwise after robot `i`.  A configuration therefore records the shape of the
ring *and* where robot `0` is; the paper's configurations `(x, y, z)` are the
shapes, that is the arrays `gaps` up to the cyclic shift of the labels.

The gaps are indexed by a natural number (and not by `Fin k`) so that the
position of a robot, which is a prefix sum of the gaps, is a plain sum over an
interval. -/
structure Cfg (n k : ℕ) where
  /-- the number of empty nodes between robot `i` and robot `i+1` (cyclically) -/
  gaps : ℕ → ℕ
  /-- the robots and the gaps fill the ring -/
  hsum : (∑ i ∈ Finset.range k, ((gaps i + 1 : ℕ) : ℤ)) = (n : ℤ)
  /-- the node of robot `0` -/
  base : ZMod n

/-- The robot just before `i` in the clockwise order. -/
def prevFin (k : ℕ) (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩

/-- The robot just after `i` in the clockwise order. -/
def succFin (k : ℕ) (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩

@[simp] theorem prevFin_succFin {k : ℕ} (hk : 0 < k) (i : Fin k) :
    prevFin k hk (succFin k hk i) = i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases h : i.val + 1 < k
  · have h1 : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt h
    have h2 : i.val + 1 + k - 1 = i.val + k := by omega
    have h3 : (i.val + k) % k = i.val := by
      rw [Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hi
    simp [prevFin, succFin, h1, h2, h3]
  · have h1 : (i.val + 1) % k = 0 := by
      have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self]
    have h2 : (0 + k - 1) % k = k - 1 := by
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have h3 : k - 1 = i.val := by omega
    simp [prevFin, succFin, h1, h2, h3]
    exact Nat.mod_eq_of_lt hi

@[simp] theorem succFin_prevFin {k : ℕ} (hk : 0 < k) (i : Fin k) :
    succFin k hk (prevFin k hk i) = i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases h : i.val = 0
  · have h1 : (0 + k - 1) % k = k - 1 := by
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (k - 1 + 1) % k = 0 := by
      have : k - 1 + 1 = k := by omega
      rw [this, Nat.mod_self]
    simp [prevFin, succFin, h1, h2, h]
  · have h1 : (i.val + k - 1) % k = i.val - 1 := by
      have h2 : i.val + k - 1 = (i.val - 1) + k := by omega
      rw [h2, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (i.val - 1 + 1) % k = i.val := by
      have : i.val - 1 + 1 = i.val := by omega
      rw [this, Nat.mod_eq_of_lt hi]
    simp [prevFin, succFin, h1, h2, h]

/-- The node of robot `i`: the node of robot `0` plus the lengths of the gaps
before it. -/
def posOf {n k : ℕ} (c : Cfg n k) (i : Fin k) : ZMod n :=
  c.base + ∑ j ∈ Finset.range i.val, (((c.gaps j + 1 : ℕ) : ℤ) : ZMod n)

@[simp] theorem posOf_zero {n k : ℕ} (c : Cfg n k) (hk : 0 < k) :
    posOf c ⟨0, hk⟩ = c.base := by
  simp [posOf]

/-! ## The view of a robot -/

/-- The two gaps adjacent to robot `i`: the empty stretch on its clockwise side and
the one on its counterclockwise side. -/
def adjGaps {n k : ℕ} (hk : 0 < k) (c : Cfg n k) (i : Fin k) : ℕ × ℕ :=
  (c.gaps i.val, c.gaps (prevFin k hk i).val)

/-- **The view of robot `i`** (paper, Appendix B): the two gaps adjacent to it, in
increasing order.

Two robots that see the same view make the same decision, because the protocol
is a function of the view (the robots are anonymous and identical). -/
def view {n k : ℕ} (hk : 0 < k) (c : Cfg n k) (i : Fin k) : ℕ × ℕ :=
  let a := c.gaps i.val
  let b := c.gaps (prevFin k hk i).val
  if a ≤ b then (a, b) else (b, a)

/-- The view of robot `i` is **symmetric**: the robot cannot tell its two sides
apart. -/
def SymmetricView {n k : ℕ} (hk : 0 < k) (c : Cfg n k) (i : Fin k) : Prop :=
  c.gaps i.val = c.gaps (prevFin k hk i).val

/-- Two robots see the same view. -/
theorem view_eq {n k : ℕ} (hk : 0 < k) (c : Cfg n k) (i j : Fin k)
    (h : (c.gaps i.val = c.gaps j.val ∧ c.gaps (prevFin k hk i).val = c.gaps (prevFin k hk j).val)
       ∨ (c.gaps i.val = c.gaps (prevFin k hk j).val
         ∧ c.gaps (prevFin k hk i).val = c.gaps j.val)) :
    view hk c i = view hk c j := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [view]
    by_cases h3 : c.gaps i.val ≤ c.gaps (prevFin k hk i).val
    · rw [if_pos h3, if_pos (by omega)]
      congr 1 <;> omega
    · rw [if_neg h3, if_neg (by omega)]
      congr 1 <;> omega
  · simp only [view]
    by_cases h3 : c.gaps i.val = c.gaps (prevFin k hk i).val
    · rw [if_pos (le_of_eq h3), if_pos (by omega)]
      congr 1 <;> omega
    · by_cases h4 : c.gaps i.val ≤ c.gaps (prevFin k hk i).val
      · rw [if_pos h4, if_neg (by omega)]
        congr 1 <;> omega
      · rw [if_neg h4, if_pos (by omega)]
        congr 1 <;> omega

/-! ## Protocols -/

/-- What the protocol decides after looking: it stays, or it moves towards the
side whose adjacent gap is `d`. -/
inductive Dec where
  /-- stay put -/
  | stay
  /-- move towards the side whose adjacent gap is `d` -/
  | towards : ℕ → Dec
  deriving DecidableEq, BEq

/-- **A protocol** for oblivious robots on a ring: it maps the (unordered) view to
a decision.  Since the view is the sorted pair of the adjacent gaps, the decision
does not depend on the order in which the two sides are presented: this is the
"no chirality" requirement of the paper.

*Scope of the view.*  The paper's robots see the positions of all the robots.  For
`k ≤ 3` robots the two adjacent gaps determine the whole configuration up to the
robot's (unknown) orientation (the third gap is `n - 3 - a - b`), so this view *is*
the paper's view, which the paper itself writes as the unordered pair of
distances (Appendix B).  For `k ≥ 4` it is a restriction of the paper's view; the
theorems of this file are all about `k ≤ 3`. -/
abbrev Proto := ℕ × ℕ → Dec

/-- The direction of a move: clockwise (towards the clockwise successor) or
counterclockwise. -/
inductive Dir where
  /-- clockwise -/
  | cw
  /-- counterclockwise -/
  | ccw
  deriving DecidableEq, BEq

/-- **The direction of the move of robot `i`** in the configuration `c`, given its
decision and the scheduler's choice `sched` for the robots whose view is
symmetric.

When the two gaps adjacent to `i` differ, the content of the view determines the
direction: the robot moves towards the side whose gap is `d`.  When they are
equal the robot cannot tell its two sides apart, and the scheduler decides (the
paper: "the scheduler can decide about left and right"). -/
def dirOf {n k : ℕ} (hk : 0 < k) (c : Cfg n k) (i : Fin k) (sched : Bool) (d : Dec) :
    Option Dir :=
  match d with
  | .stay => none
  | .towards e =>
    if c.gaps i.val = c.gaps (prevFin k hk i).val then
      if e = c.gaps i.val then (if sched then some .cw else some .ccw) else none
    else if e = c.gaps i.val then some .cw
    else if e = c.gaps (prevFin k hk i).val then some .ccw
    else none

/-- The protocol moves robot `i` in the configuration `c` (for some choice of the
scheduler). -/
def Moves {n k : ℕ} (hk : 0 < k) (P : Proto) (c : Cfg n k) (i : Fin k) : Prop :=
  ∃ b, dirOf hk c i b (P (view hk c i)) ≠ none

/-! ## One step -/

/-- **The change of the gap `j` caused by the move of robot `i`.**

A clockwise move of robot `i` shortens the gap between `i` and its clockwise
successor by one and lengthens the gap between its counterclockwise predecessor
and `i` by one; a counterclockwise move does the opposite.  For one robot the
two contributions cancel, as they must. -/
def gapChg {k : ℕ} (hk : 0 < k) (i : Fin k) (j : ℕ) (d : Option Dir) : ℤ :=
  match d with
  | none => 0
  | some .cw => (if j = i.val then -1 else 0) + (if j = (prevFin k hk i).val then 1 else 0)
  | some .ccw => (if j = (prevFin k hk i).val then -1 else 0) + (if j = i.val then 1 else 0)

/-- The sum of the contributions of the robots whose number is `i.val`. -/
lemma sum_val_eq {k : ℕ} (i : Fin k) (v : ℤ) :
    (∑ j : Fin k, (if j.val = i.val then v else 0)) = v := by
  have h := Finset.sum_eq_single (s := (Finset.univ : Finset (Fin k)))
    (f := fun j : Fin k => if j.val = i.val then v else 0) i
    (fun b _ hb => by
      have hvb : b.val ≠ i.val := by
        intro h
        exact hb (Fin.ext h)
      simp [hvb])
    (by intro h; exact absurd (Finset.mem_univ i) h)
  simpa using h

/-- The sum of the contributions of the robots whose number is `i.val`, over the gaps
of the ring. -/
lemma sum_range_val_eq {k : ℕ} (i : Fin k) (v : ℤ) :
    (∑ j ∈ Finset.range k, (if j = i.val then v else 0)) = v := by
  have h := Finset.sum_eq_single (s := (Finset.range k))
    (f := fun j : ℕ => if j = i.val then v else 0) i.val
    (fun b _ hb => by simp [hb])
    (by intro h; exact absurd (Finset.mem_range.mpr i.isLt) h)
  simpa using h

@[simp] theorem sum_gapChg {k : ℕ} (hk : 0 < k) (i : Fin k) (d : Option Dir) :
    (∑ j : Fin k, gapChg hk i j.val d) = 0 := by
  cases d with
  | none => simp [gapChg]
  | some dir =>
    cases dir with
    | cw =>
      simp [gapChg, Finset.sum_add_distrib, sum_val_eq i (-1),
        sum_val_eq (prevFin k hk i) 1]
    | ccw =>
      simp [gapChg, Finset.sum_add_distrib, sum_val_eq (prevFin k hk i) (-1),
        sum_val_eq i 1]

/-- **The change of the gap `j` caused by the move of robot `i`**, summed over the
gaps of the ring: it is zero, the ring does not grow. -/
lemma sum_gapChg_range {k : ℕ} (hk : 0 < k) (i : Fin k) (d : Option Dir) :
    (∑ j ∈ Finset.range k, gapChg hk i j d) = 0 := by
  cases d with
  | none => simp [gapChg]
  | some dir =>
    cases dir with
    | cw =>
      simp [gapChg, Finset.sum_add_distrib, sum_range_val_eq i (-1),
        sum_range_val_eq (prevFin k hk i) 1]
    | ccw =>
      simp [gapChg, Finset.sum_add_distrib, sum_range_val_eq (prevFin k hk i) (-1),
        sum_range_val_eq i 1]

/-- **The gaps after the robots of `S` have moved.** -/
def newGaps {n k : ℕ} (hk : 0 < k) (c : Cfg n k) (S : Finset (Fin k))
    (sched : Fin k → Bool) (P : Proto) : ℕ → ℤ :=
  fun j => (c.gaps j : ℤ) + ∑ i ∈ S, gapChg hk i j (dirOf hk c i (sched i) (P (view hk c i)))

/-- The gaps do not change in total: the sum of the gaps is preserved by a
step. -/
lemma sum_newGaps {n k : ℕ} (hk : 0 < k) (c : Cfg n k) (S : Finset (Fin k))
    (sched : Fin k → Bool) (P : Proto) :
    (∑ j ∈ Finset.range k, newGaps hk c S sched P j) = (∑ j ∈ Finset.range k, ((c.gaps j : ℕ) : ℤ)) := by
  unfold newGaps
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have h2 : (∑ i ∈ S, ∑ j ∈ Finset.range k,
      gapChg hk i j (dirOf hk c i (sched i) (P (view hk c i)))) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    exact sum_gapChg_range hk i _
  rw [h2]
  simp

/-- **The node of robot `0` after the robots of `S` have moved.** -/
def newBase {n k : ℕ} (hk : 0 < k) (c : Cfg n k) (S : Finset (Fin k))
    (sched : Fin k → Bool) (P : Proto) : ZMod n :=
  if h : (⟨0, hk⟩ : Fin k) ∈ S then
    match dirOf hk c ⟨0, hk⟩ (sched ⟨0, hk⟩) (P (view hk c ⟨0, hk⟩)) with
    | some .cw => c.base + 1
    | some .ccw => c.base - 1
    | none => c.base
  else c.base

/-- The displacement of robot `0`, as a number. -/
def baseDelta {k : ℕ} (hk : 0 < k) (d : Option Dir) : ℤ :=
  match d with
  | some .cw => 1
  | some .ccw => -1
  | none => 0

/-- **One step of an execution** (paper, Section 2): the robots of `S` are
activated, they look at `c`, the scheduler fixes the direction of the ones whose
view is symmetric, and they move.

The step is *exclusive* when no gap becomes negative: a negative gap is exactly
a violation of exclusivity, that is two robots on the same node or two robots
crossing the same edge. -/
def Step {n k : ℕ} (hk : 0 < k) (P : Proto) (c c' : Cfg n k) (S : Finset (Fin k))
    (sched : Fin k → Bool) : Prop :=
  S.Nonempty ∧
    (∀ j, 0 ≤ newGaps hk c S sched P j) ∧
    (c'.gaps = fun j => (newGaps hk c S sched P j).toNat) ∧
    (c'.base = newBase hk c S sched P)

/-- The configuration reached by an exclusive step. -/
def nextCfg {n k : ℕ} (hk : 0 < k) (P : Proto) (c : Cfg n k) (S : Finset (Fin k))
    (sched : Fin k → Bool) (h : ∀ j, 0 ≤ newGaps hk c S sched P j) : Cfg n k where
  gaps := fun j => (newGaps hk c S sched P j).toNat
  hsum := by
    have h1 : ∀ j ∈ Finset.range k, (((newGaps hk c S sched P j).toNat : ℕ) : ℤ)
        = newGaps hk c S sched P j :=
      fun j _ => Int.toNat_of_nonneg (h j)
    have h3 : ∀ j ∈ Finset.range k, (((c.gaps j + 1 : ℕ) : ℤ))
        = ((c.gaps j : ℕ) : ℤ) + 1 := by
      intro j _
      push_cast
      ring
    calc (∑ j ∈ Finset.range k, (((newGaps hk c S sched P j).toNat + 1 : ℕ) : ℤ))
        = ∑ j ∈ Finset.range k, ((newGaps hk c S sched P j + 1 : ℤ)) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hx := h1 j hj
          push_cast
          omega
      _ = (∑ j ∈ Finset.range k, (newGaps hk c S sched P j : ℤ)) + (k : ℤ) := by
          rw [Finset.sum_add_distrib]
          simp
      _ = (∑ j ∈ Finset.range k, ((c.gaps j : ℕ) : ℤ)) + (k : ℤ) := by
          rw [sum_newGaps hk c S sched P]
      _ = (n : ℤ) := by
          have h4 : (∑ j ∈ Finset.range k, (((c.gaps j + 1 : ℕ) : ℤ)))
              = (∑ j ∈ Finset.range k, ((c.gaps j : ℕ) : ℤ)) + (k : ℤ) := by
            rw [Finset.sum_congr rfl (fun j hj => h3 j hj)]
            rw [Finset.sum_add_distrib]
            simp
          rw [← h4, c.hsum]
  base := newBase hk c S sched P

/-! ## Executions -/

/-- **An execution of the protocol `P`** from the configuration `c₀`: a sequence of
configurations, each obtained from the previous one by an exclusive step that
activates a nonempty set of robots.  The activated robots look and move
atomically, and the scheduler's choice for the symmetric views is a function of
the configuration; these executions are executions of the paper's CORDA model
(with instantaneous moves), so an impossibility proved against them holds in the
paper's model.  (A *possibility* result would need the full CORDA adversary; none
is formalised here.) -/
structure Exec (n k : ℕ) (hk : 0 < k) (P : Proto) (c₀ : Cfg n k) where
  /-- the configuration at each time -/
  conf : ℕ → Cfg n k
  /-- the set of robots activated at each time -/
  act : ℕ → Finset (Fin k)
  /-- the scheduler's choice, for the robots whose view is symmetric -/
  sched : Cfg n k → Fin k → Bool
  /-- the initial configuration -/
  start : conf 0 = c₀
  /-- every step is exclusive and follows the protocol -/
  step : ∀ t, Step hk P (conf t) (conf (t + 1)) (act t) (sched (conf t))
  /-- the scheduler is fair: every robot is activated infinitely often -/
  fair : ∀ i t, ∃ t' ≥ t, i ∈ act t'

/-- **Perpetual exploration by every robot** (paper, Section 1): every node is
visited infinitely often by every robot. -/
def ExploresPerpetually {n k : ℕ} {hk : 0 < k} {P : Proto} {c₀ : Cfg n k}
    (e : Exec n k hk P c₀) : Prop :=
  ∀ i : Fin k, ∀ x : ZMod n, ∀ t, ∃ t' ≥ t, posOf (e.conf t') i = x

/-- The configurations **reachable** from `c₀` by exclusive steps of `P` (any
nonempty set of activated robots, any choice for the symmetric views). -/
inductive Reach {n k : ℕ} (hk : 0 < k) (P : Proto) (c₀ : Cfg n k) : Cfg n k → Prop
  | refl : Reach hk P c₀ c₀
  | step {c : Cfg n k} (S : Finset (Fin k)) (sched : Fin k → Bool)
      (h : ∀ j, 0 ≤ newGaps hk c S sched P j) :
      Reach hk P c₀ c → S.Nonempty → Reach hk P c₀ (nextCfg hk P c S sched h)

/-- **Exclusivity of the protocol** (paper, Section 1): from every reachable
configuration, whatever robots the scheduler activates and however it orients the
symmetric views, no two robots end on one node and no two robots cross one edge
(no gap becomes negative). -/
def AlwaysExclusive {n k : ℕ} (hk : 0 < k) (P : Proto) (c₀ : Cfg n k) : Prop :=
  ∀ c, Reach hk P c₀ c → ∀ (S : Finset (Fin k)) (sched : Fin k → Bool), S.Nonempty →
    ∀ j, 0 ≤ newGaps hk c S sched P j

/-- The protocol `P` **solves exclusive perpetual exploration** of the ring of `n`
nodes with `k` robots from `c₀`: it is exclusive, and every fair execution
explores the ring perpetually by every robot.  The adversary chooses the start, so
an impossibility is `∀ P, ∃ c₀, ¬ Solves hk P c₀`. -/
def Solves {n k : ℕ} (hk : 0 < k) (P : Proto) (c₀ : Cfg n k) : Prop :=
  AlwaysExclusive hk P c₀ ∧ ∀ e : Exec n k hk P c₀, ExploresPerpetually e

/-! ## The executions the adversary builds -/

open Classical in
/-- One step of the adversary's run: the step when it is exclusive (it always is
when the protocol is exclusive), the same configuration otherwise. -/
noncomputable def stepCfg {n k : ℕ} (hk : 0 < k) (P : Proto) (c : Cfg n k)
    (S : Finset (Fin k)) (sched : Fin k → Bool) : Cfg n k :=
  if h : ∀ j, 0 ≤ newGaps hk c S sched P j then nextCfg hk P c S sched h else c

/-- The run in which the adversary activates `act t` at time `t` and orients the
symmetric views by `sched`. -/
noncomputable def run {n k : ℕ} (hk : 0 < k) (P : Proto) (c₀ : Cfg n k)
    (act : ℕ → Finset (Fin k)) (sched : Cfg n k → Fin k → Bool) : ℕ → Cfg n k
  | 0 => c₀
  | t + 1 => stepCfg hk P (run hk P c₀ act sched t) (act t) (sched (run hk P c₀ act sched t))

lemma stepCfg_eq {n k : ℕ} {hk : 0 < k} {P : Proto} {c : Cfg n k} {S : Finset (Fin k)}
    {sched : Fin k → Bool} (h : ∀ j, 0 ≤ newGaps hk c S sched P j) :
    stepCfg hk P c S sched = nextCfg hk P c S sched h := by
  simp [stepCfg, h]

/-- Every configuration of the adversary's run is reachable, and every step of it is
exclusive, when the protocol is exclusive. -/
lemma run_reach {n k : ℕ} {hk : 0 < k} {P : Proto} {c₀ : Cfg n k}
    {act : ℕ → Finset (Fin k)} {sched : Cfg n k → Fin k → Bool}
    (hex : AlwaysExclusive hk P c₀) (hne : ∀ t, (act t).Nonempty) :
    ∀ t, Reach hk P c₀ (run hk P c₀ act sched t) := by
  intro t
  induction t with
  | zero => exact Reach.refl
  | succ t ih =>
    have h := hex _ ih (act t) (sched (run hk P c₀ act sched t)) (hne t)
    show Reach hk P c₀ (stepCfg hk P _ _ _)
    rw [stepCfg_eq h]
    exact Reach.step _ _ h ih (hne t)

/-- The adversary's run, as an execution. -/
noncomputable def execOfRun {n k : ℕ} {hk : 0 < k} {P : Proto} {c₀ : Cfg n k}
    {act : ℕ → Finset (Fin k)} {sched : Cfg n k → Fin k → Bool}
    (hex : AlwaysExclusive hk P c₀) (hne : ∀ t, (act t).Nonempty)
    (hfair : ∀ i t, ∃ t' ≥ t, i ∈ act t') : Exec n k hk P c₀ where
  conf := run hk P c₀ act sched
  act := act
  sched := sched
  start := rfl
  step := fun t => by
    have h := hex _ (run_reach (sched := sched) hex hne t) (act t) (sched (run hk P c₀ act sched t)) (hne t)
    refine ⟨hne t, h, ?_, ?_⟩
    · show (stepCfg hk P _ _ _).gaps = _
      rw [stepCfg_eq h]; rfl
    · show (stepCfg hk P _ _ _).base = _
      rw [stepCfg_eq h]; rfl
  fair := hfair

/-- **The adversary's argument**: if, when the protocol is exclusive, the fair run
keeps some robot away from some node, the protocol does not solve. -/
theorem not_solves_of_run {n k : ℕ} {hk : 0 < k} {P : Proto} {c₀ : Cfg n k}
    (act : ℕ → Finset (Fin k)) (sched : Cfg n k → Fin k → Bool)
    (hne : ∀ t, (act t).Nonempty) (hfair : ∀ i t, ∃ t' ≥ t, i ∈ act t')
    (hmiss : AlwaysExclusive hk P c₀ →
      ∃ i x, ∀ t, posOf (run hk P c₀ act sched t) i ≠ x) :
    ¬ Solves hk P c₀ := by
  rintro ⟨hex, hexp⟩
  obtain ⟨i, x, hx⟩ := hmiss hex
  obtain ⟨t, -, ht⟩ := hexp (execOfRun (sched := sched) hex hne hfair) i x 0
  exact hx t ht

/-- **A collision**: if some activation from a reachable configuration makes a gap
negative, the protocol is not exclusive. -/
theorem not_solves_of_collision {n k : ℕ} {hk : 0 < k} {P : Proto} {c₀ c : Cfg n k}
    (hr : Reach hk P c₀ c) (S : Finset (Fin k)) (sched : Fin k → Bool)
    (hS : S.Nonempty) (j : ℕ) (hj : newGaps hk c S sched P j < 0) :
    ¬ Solves hk P c₀ := fun h => absurd (h.1 c hr S sched hS j) (not_le.mpr hj)

/-! ## Two small arithmetic facts -/

/-- On a ring of at least three nodes, `b + 2` is neither `b` nor `b + 1`. -/
lemma two_away {n : ℕ} (hn : 3 ≤ n) (b : ZMod n) : b + 2 ≠ b ∧ b + 2 ≠ b + 1 := by
  constructor
  · intro h
    have hz : ((2 : ℤ) : ZMod n) = 0 := by
        calc ((2 : ℤ) : ZMod n) = b + 2 - b := by push_cast; ring
        _ = 0 := by rw [h]; ring
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a := (2 : ℤ)) (b := n)).mp hz
    obtain ⟨q, hq⟩ := h2
    have hq' : (2 : ℤ) = (n : ℤ) * q := hq
    rcases Int.lt_trichotomy q 0 with hq0 | hq0 | hq0
    · have : (n : ℤ) * q ≤ 0 := by nlinarith
      nlinarith
    · nlinarith
    · have : (n : ℤ) * q ≥ 3 := by nlinarith
      nlinarith
  · intro h
    have hz : ((1 : ℤ) : ZMod n) = 0 := by
        calc ((1 : ℤ) : ZMod n) = b + 2 - b - 1 := by push_cast; ring
        _ = 0 := by rw [h]; ring
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a := (1 : ℤ)) (b := n)).mp hz
    obtain ⟨q, hq⟩ := h2
    have hq' : (1 : ℤ) = (n : ℤ) * q := hq
    rcases Int.lt_trichotomy q 0 with hq0 | hq0 | hq0
    · have : (n : ℤ) * q ≤ 0 := by nlinarith
      nlinarith
    · nlinarith
    · have : (n : ℤ) * q ≥ 3 := by nlinarith
      nlinarith

/-- With one robot, the single gap of the ring is `n-1`. -/
lemma one_gap {n : ℕ} (c : Cfg n 1) : c.gaps 0 = n - 1 := by
  have h := c.hsum
  rw [Finset.sum_range_succ] at h
  simp only [Finset.sum_range_zero, Finset.sum_empty, add_zero] at h
  push_cast at h
  omega

/-! ## Observation 1: there is no terminal configuration -/

/-- In a configuration in which no robot moves, whatever the scheduler chooses, the
step that activates every robot leaves the configuration unchanged. -/
lemma step_frozen {n k : ℕ} (hk : 0 < k) (P : Proto) (c : Cfg n k)
    (h : ∀ i b, dirOf hk c i b (P (view hk c i)) = none) :
    Step hk P c c Finset.univ (fun _ => false) := by
  refine ⟨⟨⟨0, hk⟩, Finset.mem_univ _⟩, ?_, ?_, ?_⟩
  · intro j
    simp [newGaps, h, gapChg]
  · funext j
    simp [newGaps, h, gapChg]
  · simp [newBase, h]

/-- **Observation 1 of the paper** (p. 14): in every configuration, at least one
robot must move.  If a solving protocol is started in a configuration in which no
robot moves (whatever the scheduler chooses), the scheduler activates every robot
forever, nothing changes, and robot `0` never visits the node next to it. -/
theorem observation1 {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (P : Proto) (c : Cfg n k)
    (hsol : Solves hk P c) : ∃ i b, dirOf hk c i b (P (view hk c i)) ≠ none := by
  by_contra hcon
  push_neg at hcon
  haveI : Fact (1 < n) := ⟨by omega⟩
  let e : Exec n k hk P c :=
    { conf := fun _ => c, act := fun _ => Finset.univ, sched := fun _ _ => false,
      start := rfl, step := fun _ => step_frozen hk P c hcon,
      fair := fun i t => ⟨t, le_rfl, Finset.mem_univ i⟩ }
  obtain ⟨t, -, ht⟩ := hsol.2 e ⟨0, hk⟩ (c.base + 1) 0
  have h1 : posOf c ⟨0, hk⟩ = c.base := posOf_zero c hk
  simp only [e] at ht
  rw [h1] at ht
  have : (1 : ZMod n) = 0 := by
    calc (1 : ZMod n) = c.base + 1 - c.base := by ring
      _ = 0 := by rw [← ht]; ring
  exact one_ne_zero this

/-! ## Lemma 12: one robot -/

/-- **Lemma 12 of the paper** (p. 15): one robot cannot perpetually explore a ring
of `n ≥ 3` nodes, from any start.

The paper's proof: the view of a lone robot is symmetric, so the scheduler chooses
its direction; it sends the robot one way from its start node `b₀` and back from
`b₀ + 1`, and the node `b₀ + 2` is never visited.  If the protocol does not move
the robot at all, it stays at `b₀` (Observation 1). -/
theorem lemma12_one_robot {n : ℕ} (hn : 3 ≤ n) (P : Proto) (c₀ : Cfg n 1) :
    ¬ Solves Nat.one_pos P c₀ := by
  set b₀ := c₀.base
  have hprev : prevFin 1 Nat.one_pos ⟨0, Nat.one_pos⟩ = ⟨0, Nat.one_pos⟩ :=
    Subsingleton.elim _ _
  have hne1 : b₀ + 1 ≠ b₀ := by
    intro h
    haveI : Fact (1 < n) := ⟨by omega⟩
    have : (1 : ZMod n) = 0 := by
      calc (1 : ZMod n) = b₀ + 1 - b₀ := by ring
        _ = 0 := by rw [h]; ring
    exact one_ne_zero this
  let sched : Cfg n 1 → Fin 1 → Bool := fun c _ => decide (c.base = b₀)
  apply not_solves_of_run (fun _ => Finset.univ) sched
    (fun _ => Finset.univ_nonempty) (fun i t => ⟨t, le_rfl, Finset.mem_univ i⟩)
  intro hex
  refine ⟨⟨0, Nat.one_pos⟩, b₀ + 2, ?_⟩
  -- the robot stays on `b₀` and `b₀ + 1`
  have key : ∀ t, (run Nat.one_pos P c₀ (fun _ => Finset.univ) sched t).base = b₀ ∨
      (run Nat.one_pos P c₀ (fun _ => Finset.univ) sched t).base = b₀ + 1 := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      set c := run Nat.one_pos P c₀ (fun _ => Finset.univ) sched t
      have h := hex _ (run_reach (sched := sched) hex (fun _ => Finset.univ_nonempty) t)
        Finset.univ (sched c) Finset.univ_nonempty
      show (stepCfg Nat.one_pos P c _ _).base = _ ∨ (stepCfg Nat.one_pos P c _ _).base = _
      rw [stepCfg_eq h]
      change newBase Nat.one_pos c Finset.univ (sched c) P = b₀ ∨
        newBase Nat.one_pos c Finset.univ (sched c) P = b₀ + 1
      have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) ∈ (Finset.univ : Finset (Fin 1)) :=
        Finset.mem_univ _
      unfold newBase
      rw [dif_pos h0]
      rcases ih with hb | hb
      · have hs : sched c ⟨0, Nat.one_pos⟩ = true := by simp [sched, hb]
        rw [hs]
        cases P (view Nat.one_pos c ⟨0, Nat.one_pos⟩) with
        | stay => simp [dirOf, hb]
        | towards e =>
          simp only [dirOf, hprev, if_true]
          split_ifs <;> first | contradiction | simp [hb]
      · have hs : sched c ⟨0, Nat.one_pos⟩ = false := by simp [sched, hb, hne1]
        rw [hs]
        cases P (view Nat.one_pos c ⟨0, Nat.one_pos⟩) with
        | stay => simp [dirOf, hb]
        | towards e =>
          simp only [dirOf, hprev, if_true]
          split_ifs <;> first | contradiction | simp [hb]
  intro t ht
  rw [posOf_zero _ Nat.one_pos] at ht
  rcases key t with hb | hb <;> rw [hb] at ht
  · exact (two_away hn b₀).1 ht.symm
  · exact (two_away hn b₀).2 ht.symm

/-! ## Theorem 1, `n = 3`: a full ring -/

/-- With at least two robots the predecessor of a robot is another robot. -/
lemma prevFin_ne {k : ℕ} (hk2 : 2 ≤ k) (i : Fin k) : (prevFin k (by omega) i).val ≠ i.val := by
  simp only [prevFin]
  have hi := i.isLt
  intro h
  by_cases h0 : i.val = 0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · have : (i.val + k - 1) % k = i.val - 1 := by
      rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    omega

/-- **A ring with no empty node** (`k = n`, at least two robots): a moving robot
always collides, and a protocol that moves nobody fails by Observation 1. -/
theorem full_ring_impossible {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) (P : Proto)
    (c₀ : Cfg n k) (hfull : ∀ j < k, c₀.gaps j = 0) :
    ¬ Solves (by omega) P c₀ := by
  intro hsol
  obtain ⟨i, b, hb⟩ := observation1 hn (by omega) P c₀ hsol
  have hpi := prevFin_ne hk2 i
  set hk : 0 < k := (by omega)
  have hi0 := hfull i.val i.isLt
  have hp0 := hfull (prevFin k hk i).val (prevFin k hk i).isLt
  rcases hD : dirOf hk c₀ i b (P (view hk c₀ i)) with _ | d
  · exact hb hD
  · cases d with
    | cw =>
      refine not_solves_of_collision Reach.refl {i} (fun _ => b)
        (Finset.singleton_nonempty i) i.val ?_ hsol
      simp [newGaps, hD, gapChg, hi0, Ne.symm hpi]
    | ccw =>
      refine not_solves_of_collision Reach.refl {i} (fun _ => b)
        (Finset.singleton_nonempty i) (prevFin k hk i).val ?_ hsol
      simp [newGaps, hD, gapChg, hp0, hpi]

/-- **Theorem 1 of the paper, `n = 3`** (p. 16): three robots cannot explore the ring
of three nodes, from any start.  (The paper dismisses this case by a citation of
Lemma 13; the direct reason is that the ring is full.) -/
theorem theorem1_three (P : Proto) (c₀ : Cfg 3 3) : ¬ Solves (by norm_num) P c₀ := by
  apply full_ring_impossible (k := 3) (by norm_num) (by norm_num) P c₀
  have h := c₀.hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  push_cast at h
  intro j hj
  interval_cases j <;> omega


/-! ## Theorem 1, `n = 4` -/

/-- The configuration `(0, 0, 1)` of three robots on the ring of four nodes: robots
`0` and `2` see `{0, 1}`, robot `1` sees `{0, 0}`. -/
def cfg4 : Cfg 4 3 where
  gaps := fun j => if j = 2 then 1 else 0
  hsum := by simp [Finset.sum_range_succ]
  base := 0

/-- **Theorem 1 of the paper, `n = 4`** (p. 16): three robots cannot explore the
ring of four nodes.

The paper's proof: in `(0, 0, 1)` robots `0` and `2` have the same view; moving
towards their empty side they both enter the single empty node; moving towards
the other side, robot `0` enters the node of robot `1`.  Robot `1` (symmetric view)
cannot move without a collision either, and if nobody moves the ring is not
explored (Observation 1). -/
theorem theorem1_four (P : Proto) : ¬ Solves (by norm_num : 0 < 3) P cfg4 := by
  intro hsol
  have hv0 : view (by norm_num : 0 < 3) cfg4 0 = (0, 1) := by
    simp [view, cfg4, prevFin]
  have hv1 : view (by norm_num : 0 < 3) cfg4 1 = (0, 0) := by
    simp [view, cfg4, prevFin]
  have hv2 : view (by norm_num : 0 < 3) cfg4 2 = (0, 1) := by
    simp [view, cfg4, prevFin]
  obtain ⟨i, b, hb⟩ := observation1 (by norm_num) _ P cfg4 hsol
  rcases h01 : P (0, 1) with _ | e
  · rcases h00 : P (0, 0) with _ | f
    · fin_cases i <;> simp_all [dirOf]
    · by_cases hf : f = 0
      · subst hf
        refine not_solves_of_collision Reach.refl {1} (fun _ => true)
          (Finset.singleton_nonempty _) 1 ?_ hsol
        simp only [newGaps, Finset.sum_singleton, hv1, h00]
        simp [gapChg, dirOf, cfg4, prevFin]
      · fin_cases i <;> simp_all [dirOf, cfg4, prevFin]
  · by_cases he0 : e = 0
    · subst he0
      refine not_solves_of_collision Reach.refl {0} (fun _ => true)
        (Finset.singleton_nonempty _) 0 ?_ hsol
      simp only [newGaps, Finset.sum_singleton, hv0, h01]
      simp [gapChg, dirOf, cfg4, prevFin]
    · by_cases he1 : e = 1
      · subst he1
        refine not_solves_of_collision Reach.refl {0, 2} (fun _ => true)
          (Finset.insert_nonempty _ _) 2 ?_ hsol
        rw [show ({0, 2} : Finset (Fin 3)) = insert 0 {2} from rfl]
        simp only [newGaps, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
          Finset.sum_singleton, hv0, hv2, h01]
        simp [gapChg, dirOf, cfg4, prevFin]
      · rcases h00 : P (0, 0) with _ | f
        · fin_cases i <;> simp_all [dirOf, cfg4, prevFin]
        · by_cases hf : f = 0
          · subst hf
            refine not_solves_of_collision Reach.refl {1} (fun _ => true)
              (Finset.singleton_nonempty _) 1 ?_ hsol
            simp only [newGaps, Finset.sum_singleton, hv1, h00]
            simp [gapChg, dirOf, cfg4, prevFin]
          · fin_cases i <;> simp_all [dirOf, cfg4, prevFin]

/-! ## Corollary 1: two robots, odd rings -/

section TwoRobots

variable {n : ℕ}

lemma hk2 : 0 < 2 := by norm_num

private lemma prev0 : prevFin 2 hk2 0 = 1 := by decide
private lemma prev1 : prevFin 2 hk2 1 = 0 := by decide

/-- With two robots, the two gaps sum to `n - 2`. -/
lemma two_gaps (c : Cfg n 2) : c.gaps 0 + c.gaps 1 + 2 = n := by
  have h := c.hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  push_cast at h
  omega

/-- The two robots of a configuration are on distinct nodes. -/
lemma pos_ne (c : Cfg n 2) : posOf c 0 ≠ posOf c 1 := by
  have hg := two_gaps c
  intro h
  have h1 : ((c.gaps 0 + 1 : ℕ) : ZMod n) = 0 := by
    have : posOf c 1 = posOf c 0 + ((c.gaps 0 + 1 : ℕ) : ZMod n) := by
      simp [posOf]
    rw [this] at h
    calc ((c.gaps 0 + 1 : ℕ) : ZMod n) = posOf c 0 + ((c.gaps 0 + 1 : ℕ) : ZMod n) - posOf c 0 := by ring
      _ = 0 := by rw [← h]; ring
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd (by omega) h1
  omega

/-- The gap change of gap `0`, caused by robot `0`, is minus its displacement. -/
lemma gapChg00 (d : Option Dir) : gapChg hk2 0 0 d = - baseDelta hk2 d := by
  rcases d with _ | _ | _ <;> simp [gapChg, baseDelta, prev0]

/-- The gap change of gap `0`, caused by robot `1`, is its displacement. -/
lemma gapChg10 (d : Option Dir) : gapChg hk2 1 0 d = baseDelta hk2 d := by
  rcases d with _ | _ | _ <;> simp [gapChg, baseDelta, prev1]

/-- The node of robot `0` after a step that activates both robots. -/
lemma newBase_univ (c : Cfg n 2) (sched : Fin 2 → Bool) (P : Proto) :
    newBase hk2 c Finset.univ sched P
      = c.base + ((baseDelta hk2 (dirOf hk2 c 0 (sched 0) (P (view hk2 c 0))) : ℤ) : ZMod n) := by
  unfold newBase
  rw [dif_pos (Finset.mem_univ _)]
  have e : (⟨0, hk2⟩ : Fin 2) = 0 := rfl
  simp only [e]
  generalize dirOf hk2 c 0 (sched 0) (P (view hk2 c 0)) = D
  rcases D with _ | _ | _ <;> simp [baseDelta] <;> ring

/-- **The two robots move in mirror image.**  Both robots have the same view; when
the two gaps differ, a robot moving towards the gap `e` moves clockwise if it is
robot `0` exactly when it moves counterclockwise if it is robot `1`. -/
lemma mirror (c : Cfg n 2) (b₀ b₁ : Bool) (P : Proto) (hne : c.gaps 0 ≠ c.gaps 1) :
    baseDelta hk2 (dirOf hk2 c 1 b₁ (P (view hk2 c 1)))
      = - baseDelta hk2 (dirOf hk2 c 0 b₀ (P (view hk2 c 0))) := by
  have hv : view hk2 c 1 = view hk2 c 0 :=
    view_eq hk2 c 1 0 (Or.inr ⟨by simp [prev0], by simp [prev1]⟩)
  rw [hv]
  cases P (view hk2 c 0) with
  | stay => simp [dirOf, baseDelta]
  | towards e =>
    simp only [dirOf, prev0, prev1, Fin.val_zero, Fin.val_one]
    rw [if_neg hne, if_neg (Ne.symm hne)]
    by_cases h0 : e = c.gaps 0
    · have h1 : e ≠ c.gaps 1 := by omega
      simp [h0, h1, hne, Ne.symm hne, baseDelta]
    · by_cases h1 : e = c.gaps 1
      · simp [h0, h1, hne, Ne.symm hne, baseDelta]
      · simp [h0, h1, baseDelta]

/-- **The sum of the two positions is invariant** under the synchronous step, on an
odd ring. -/
lemma sum_pos_step (hodd : Odd n) (P : Proto) (c : Cfg n 2) (sched : Fin 2 → Bool)
    (h : ∀ j, 0 ≤ newGaps hk2 c Finset.univ sched P j) :
    posOf (nextCfg hk2 P c Finset.univ sched h) 0 + posOf (nextCfg hk2 P c Finset.univ sched h) 1
      = posOf c 0 + posOf c 1 := by
  have hg := two_gaps c
  have hne : c.gaps 0 ≠ c.gaps 1 := by
    intro he
    obtain ⟨m, hm⟩ := hodd
    omega
  have hm := mirror c (sched 0) (sched 1) P hne
  set δ := baseDelta hk2 (dirOf hk2 c 0 (sched 0) (P (view hk2 c 0)))
  have hgap : newGaps hk2 c Finset.univ sched P 0 = (c.gaps 0 : ℤ) - 2 * δ := by
    simp only [newGaps, Fin.sum_univ_two, gapChg00, gapChg10]
    rw [hm]; ring
  have hnn := h 0
  have hb : (nextCfg hk2 P c Finset.univ sched h).base = c.base + ((δ : ℤ) : ZMod n) :=
    newBase_univ c sched P
  have hg0 : (((nextCfg hk2 P c Finset.univ sched h).gaps 0 : ℕ) : ℤ) = (c.gaps 0 : ℤ) - 2 * δ := by
    show (((newGaps hk2 c Finset.univ sched P 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg hnn, hgap]
  have e0 : ∀ c' : Cfg n 2, posOf c' 0 = c'.base := fun c' => posOf_zero c' hk2
  have e1 : ∀ c' : Cfg n 2, posOf c' 1 = c'.base + ((((c'.gaps 0 : ℕ) : ℤ) + 1 : ℤ) : ZMod n) := by
    intro c'; simp [posOf]
  rw [e0, e1, e0, e1, hb, hg0]
  push_cast
  ring

/-- **Corollary 1 of the paper, for the odd rings** (p. 16): two robots cannot
explore a ring with an odd number of nodes, from any start.

The paper's one-line proof says that on an odd ring no robot can have a symmetric
view.  The argument made precise: the scheduler activates both robots at every
step; their views are equal and asymmetric, so they move in mirror image and the
sum `s` of their positions never changes.  The node `v` with `2v = s` (which exists
because `n` is odd) can then be reached by robot `0` only together with robot `1`,
which exclusivity forbids: robot `0` never visits `v`. -/
theorem corollary1_odd (hodd : Odd n) (P : Proto) (c₀ : Cfg n 2) : ¬ Solves hk2 P c₀ := by
  have hn : 2 ≤ n := by have := two_gaps c₀; omega
  let sched : Cfg n 2 → Fin 2 → Bool := fun _ _ => false
  apply not_solves_of_run (fun _ => Finset.univ) sched
    (fun _ => Finset.univ_nonempty) (fun i t => ⟨t, le_rfl, Finset.mem_univ i⟩)
  intro hex
  set s := posOf c₀ 0 + posOf c₀ 1
  have hinv : ∀ t, posOf (run hk2 P c₀ (fun _ => Finset.univ) sched t) 0
      + posOf (run hk2 P c₀ (fun _ => Finset.univ) sched t) 1 = s := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      set c := run hk2 P c₀ (fun _ => Finset.univ) sched t
      have h := hex _ (run_reach (sched := sched) hex (fun _ => Finset.univ_nonempty) t)
        Finset.univ (sched c) Finset.univ_nonempty
      show posOf (stepCfg hk2 P c _ _) 0 + posOf (stepCfg hk2 P c _ _) 1 = s
      rw [stepCfg_eq h, sum_pos_step hodd P c (sched c) h, ih]
  obtain ⟨m, hm⟩ := hodd
  refine ⟨0, s * ((m + 1 : ℕ) : ZMod n), fun t ht => ?_⟩
  have h2 : (2 : ZMod n) * ((m + 1 : ℕ) : ZMod n) = 1 := by
    have : ((2 * (m + 1) : ℕ) : ZMod n) = ((n + 1 : ℕ) : ZMod n) := by congr 1; omega
    push_cast at this ⊢
    rw [this, ZMod.natCast_self, zero_add]
  apply pos_ne (run hk2 P c₀ (fun _ => Finset.univ) sched t)
  have := hinv t
  rw [ht] at this ⊢
  linear_combination -this + s * h2

end TwoRobots

/-! ## Theorem 1, `n = 5` -/

section FiveNodes

lemma hk3 : 0 < 3 := by norm_num

private lemma p30 : prevFin 3 hk3 0 = 2 := by decide
private lemma p31 : prevFin 3 hk3 1 = 0 := by decide
private lemma p32 : prevFin 3 hk3 2 = 1 := by decide

/-- The configuration of three robots on five nodes with gaps `(a, b, d)` and robot
`0` on node `x`. -/
def IsCfg (c : Cfg 5 3) (a b d : ℕ) (x : ZMod 5) : Prop :=
  c.gaps 0 = a ∧ c.gaps 1 = b ∧ c.gaps 2 = d ∧ c.base = x

/-- The start of the paper's argument: robots on nodes `0, 1, 2`, gaps `(0, 0, 2)`. -/
def cfgA : Cfg 5 3 where
  gaps := fun j => if j = 2 then 2 else 0
  hsum := by simp [Finset.sum_range_succ]
  base := 0

lemma isA : IsCfg cfgA 0 0 2 0 := by simp [IsCfg, cfgA]

/-- The step of the adversary's run, when the protocol is exclusive. -/
lemma run_succ {n k : ℕ} {hk : 0 < k} {P : Proto} {c₀ : Cfg n k}
    {act : ℕ → Finset (Fin k)} {sched : Cfg n k → Fin k → Bool}
    (hex : AlwaysExclusive hk P c₀) (hne : ∀ t, (act t).Nonempty) (t : ℕ) :
    ∃ h, run hk P c₀ act sched (t + 1)
      = nextCfg hk P (run hk P c₀ act sched t) (act t) (sched (run hk P c₀ act sched t)) h :=
  ⟨_, stepCfg_eq (hex _ (run_reach hex hne t) _ _ (hne t))⟩

/-- Unfolding a step of a configuration given by its gaps. -/
lemma isCfg_next {P : Proto} {c : Cfg 5 3} {S : Finset (Fin 3)} {sched : Fin 3 → Bool}
    {h : ∀ j, 0 ≤ newGaps hk3 c S sched P j} {a b d : ℕ} {x : ZMod 5}
    (h0 : newGaps hk3 c S sched P 0 = a) (h1 : newGaps hk3 c S sched P 1 = b)
    (h2 : newGaps hk3 c S sched P 2 = d) (hx : newBase hk3 c S sched P = x) :
    IsCfg (nextCfg hk3 P c S sched h) a b d x := by
  refine ⟨?_, ?_, ?_, hx⟩
  · show (newGaps hk3 c S sched P 0).toNat = a; rw [h0]; simp
  · show (newGaps hk3 c S sched P 1).toNat = b; rw [h1]; simp
  · show (newGaps hk3 c S sched P 2).toNat = d; rw [h2]; simp

/-- `A → B`: robots `0` and `2` (view `{0, 2}`) move into the gap of length `2`. -/
lemma tAB {P : Proto} (hP : P (0, 2) = .towards 2) {c : Cfg 5 3} (hc : IsCfg c 0 0 2 0)
    (S : Finset (Fin 3)) (hS : S = {0, 2})
    (sched : Fin 3 → Bool) (h : ∀ j, 0 ≤ newGaps hk3 c S sched P j) :
    IsCfg (nextCfg hk3 P c S sched h) 1 1 0 4 := by
  subst hS
  obtain ⟨h0, h1, h2, hx⟩ := hc
  have hv0 : view hk3 c 0 = (0, 2) := by simp [view, p30, h0, h2]
  have hv2 : view hk3 c 2 = (0, 2) := by simp [view, p32, h1, h2]
  apply isCfg_next
  all_goals simp [newGaps, newBase, hv0, hv2, hP, dirOf, gapChg, p30, p31, p32, h0, h1, h2, hx]
  all_goals decide

/-- `B → C`: robot `1` (symmetric view `{1, 1}`) moves, and the scheduler sends it
towards robot `0`. -/
lemma tBC {P : Proto} (hP : P (1, 1) = .towards 1) {c : Cfg 5 3} (hc : IsCfg c 1 1 0 4)
    (S : Finset (Fin 3)) (hS : S = {1})
    (sched : Fin 3 → Bool) (hs : sched 1 = false) (h : ∀ j, 0 ≤ newGaps hk3 c S sched P j) :
    IsCfg (nextCfg hk3 P c S sched h) 0 2 0 4 := by
  subst hS
  obtain ⟨h0, h1, h2, hx⟩ := hc
  have hv1 : view hk3 c 1 = (1, 1) := by simp [view, p31, h0, h1]
  apply isCfg_next
  all_goals simp [newGaps, newBase, hv1, hP, hs, dirOf, gapChg, p30, p31, p32, h0, h1, h2, hx]

/-- `C → D`: robots `1` and `2` (view `{0, 2}`) move into the gap of length `2`. -/
lemma tCD {P : Proto} (hP : P (0, 2) = .towards 2) {c : Cfg 5 3} (hc : IsCfg c 0 2 0 4)
    (S : Finset (Fin 3)) (hS : S = {1, 2})
    (sched : Fin 3 → Bool) (h : ∀ j, 0 ≤ newGaps hk3 c S sched P j) :
    IsCfg (nextCfg hk3 P c S sched h) 1 0 1 4 := by
  subst hS
  obtain ⟨h0, h1, h2, hx⟩ := hc
  have hv1 : view hk3 c 1 = (0, 2) := by simp [view, p31, h0, h1]
  have hv2 : view hk3 c 2 = (0, 2) := by simp [view, p32, h1, h2]
  apply isCfg_next
  all_goals simp [newGaps, newBase, hv1, hv2, hP, dirOf, gapChg, p30, p31, p32, h0, h1, h2, hx]

/-- `D → A`: robot `0` (symmetric view `{1, 1}`) moves, and the scheduler sends it
towards robot `1`: the robots are back on their initial nodes. -/
lemma tDA {P : Proto} (hP : P (1, 1) = .towards 1) {c : Cfg 5 3} (hc : IsCfg c 1 0 1 4)
    (S : Finset (Fin 3)) (hS : S = {0})
    (sched : Fin 3 → Bool) (hs : sched 0 = true) (h : ∀ j, 0 ≤ newGaps hk3 c S sched P j) :
    IsCfg (nextCfg hk3 P c S sched h) 0 0 2 0 := by
  subst hS
  obtain ⟨h0, h1, h2, hx⟩ := hc
  have hv0 : view hk3 c 0 = (1, 1) := by simp [view, p30, h0, h2]
  apply isCfg_next
  all_goals simp [newGaps, newBase, hv0, hP, hs, dirOf, gapChg, p30, p31, p32, h0, h1, h2, hx]
  all_goals decide

/-- `A → B` when every robot is activated and robot `1` does not move. -/
lemma tAB' {P : Proto} (hP : P (0, 2) = .towards 2) (hP00 : P (0, 0) ≠ .towards 0)
    {c : Cfg 5 3} (hc : IsCfg c 0 0 2 0)
    (sched : Fin 3 → Bool) (h : ∀ j, 0 ≤ newGaps hk3 c Finset.univ sched P j) :
    IsCfg (nextCfg hk3 P c Finset.univ sched h) 1 1 0 4 := by
  obtain ⟨h0, h1, h2, hx⟩ := hc
  have hv0 : view hk3 c 0 = (0, 2) := by simp [view, p30, h0, h2]
  have hv1 : view hk3 c 1 = (0, 0) := by simp [view, p31, h0, h1]
  have hv2 : view hk3 c 2 = (0, 2) := by simp [view, p32, h1, h2]
  have hd : dirOf hk3 c 1 (sched 1) (P (0, 0)) = none := by
    rcases hq : P (0, 0) with _ | e
    · rfl
    · have he : e ≠ 0 := fun he => hP00 (by rw [hq, he])
      simp [dirOf, p31, h0, h1, he]
  apply isCfg_next
  all_goals simp only [newGaps, newBase, Fin.zero_eta, Fin.sum_univ_three, hv0, hv1, hv2, hP, hd]
  all_goals simp [dirOf, gapChg, p30, p31, p32, h0, h1, h2, hx]
  all_goals decide

/-- `B → A or B` when every robot is activated and robot `1` does not move: robots
`0` and `2` (view `{0, 1}`) either move back towards robot `1`, or stay. -/
lemma tBAB {P : Proto} (hP01 : P (0, 1) ≠ .towards 0) (hP11 : P (1, 1) ≠ .towards 1)
    {c : Cfg 5 3} (hc : IsCfg c 1 1 0 4)
    (sched : Fin 3 → Bool) (h : ∀ j, 0 ≤ newGaps hk3 c Finset.univ sched P j) :
    IsCfg (nextCfg hk3 P c Finset.univ sched h) 0 0 2 0 ∨
      IsCfg (nextCfg hk3 P c Finset.univ sched h) 1 1 0 4 := by
  obtain ⟨h0, h1, h2, hx⟩ := hc
  have hv0 : view hk3 c 0 = (0, 1) := by simp [view, p30, h0, h2]
  have hv1 : view hk3 c 1 = (1, 1) := by simp [view, p31, h0, h1]
  have hv2 : view hk3 c 2 = (0, 1) := by simp [view, p32, h1, h2]
  have hd : dirOf hk3 c 1 (sched 1) (P (1, 1)) = none := by
    rcases hq : P (1, 1) with _ | e
    · rfl
    · have he : e ≠ 1 := fun he => hP11 (by rw [hq, he])
      simp [dirOf, p31, h0, h1, he]
  by_cases h01 : P (0, 1) = .towards 1
  · left
    apply isCfg_next
    all_goals simp only [newGaps, newBase, Fin.zero_eta, Fin.sum_univ_three, hv0, hv1, hv2, h01, hd]
    all_goals simp [dirOf, gapChg, p30, p31, p32, h0, h1, h2, hx]
    all_goals decide
  · right
    have hd0 : ∀ b, dirOf hk3 c 0 b (P (0, 1)) = none := by
      intro b
      rcases hq : P (0, 1) with _ | e
      · rfl
      · have he0 : e ≠ 0 := fun he => hP01 (by rw [hq, he])
        have he1 : e ≠ 1 := fun he => h01 (by rw [hq, he])
        simp [dirOf, p30, h0, h2, he0, he1]
    have hd2 : ∀ b, dirOf hk3 c 2 b (P (0, 1)) = none := by
      intro b
      rcases hq : P (0, 1) with _ | e
      · rfl
      · have he0 : e ≠ 0 := fun he => hP01 (by rw [hq, he])
        have he1 : e ≠ 1 := fun he => h01 (by rw [hq, he])
        simp [dirOf, p32, h1, h2, he0, he1]
    apply isCfg_next
    all_goals simp [newGaps, newBase, Fin.sum_univ_three, hv0, hv1, hv2, hd0, hd2, hd, gapChg,
      h0, h1, h2, hx]

/-- **Theorem 1 of the paper, `n = 5`** (p. 16): three robots cannot explore the
ring of five nodes.

The paper's proof, from the start `(0, 0, 2)` (robots on nodes `0, 1, 2`):
* robot `1` (view `{0, 0}`) cannot move without a collision, and robots `0` and `2`
  (view `{0, 2}`) cannot move towards robot `1`; if they do not move at all, nobody
  moves (Observation 1); so they move into the gap of length `2`, and the
  scheduler moves them together: configuration `(1, 1, 0)`;
* there robots `0` and `2` (view `{0, 1}`) cannot move towards each other (a
  collision);
* if robot `1` (view `{1, 1}`) moves, the scheduler sends it towards robot `0`, then
  moves robots `1` and `2` together, then sends robot `0` towards robot `1`: the
  robots are back on their initial nodes after four steps, and robot `0` only ever
  visits the nodes `0` and `4`;
* if robot `1` does not move there, the scheduler activates every robot at every
  step; the configuration alternates between `(0, 0, 2)` and `(1, 1, 0)`, or stays at
  `(1, 1, 0)`, and again robot `0` only visits `0` and `4`.
In every case robot `0` never visits node `2`.  (The paper invokes its Lemma 14
for "robot `R2` must move"; the case split above replaces that appeal.) -/
theorem theorem1_five (P : Proto) : ¬ Solves hk3 P cfgA := by
  intro hsol
  obtain ⟨h0, h1, h2, hx⟩ := isA
  have hv0 : view hk3 cfgA 0 = (0, 2) := by simp [view, p30, h0, h2]
  have hv1 : view hk3 cfgA 1 = (0, 0) := by simp [view, p31, h0, h1]
  have hv2 : view hk3 cfgA 2 = (0, 2) := by simp [view, p32, h1, h2]
  -- robot `1` cannot move at the start
  by_cases c00 : P (0, 0) = .towards 0
  · refine not_solves_of_collision Reach.refl {1} (fun _ => true)
      (Finset.singleton_nonempty _) 1 ?_ hsol
    simp only [newGaps, Finset.sum_singleton, hv1, c00]
    simp [dirOf, gapChg, p31, h0, h1]
  -- robots `0` and `2` cannot move towards robot `1`
  by_cases c020 : P (0, 2) = .towards 0
  · refine not_solves_of_collision Reach.refl {0} (fun _ => true)
      (Finset.singleton_nonempty _) 0 ?_ hsol
    simp only [newGaps, Finset.sum_singleton, hv0, c020]
    simp [dirOf, gapChg, p30, h0, h2]
  -- if robots `0` and `2` do not move, nobody moves
  by_cases c022 : P (0, 2) = .towards 2
  swap
  · obtain ⟨i, b, hb⟩ := observation1 (by norm_num) hk3 P cfgA hsol
    apply hb
    have hd02 : ∀ (i : Fin 3) (b : Bool), i ≠ 1 → dirOf hk3 cfgA i b (P (0, 2)) = none := by
      intro i b hi
      rcases hq : P (0, 2) with _ | e
      · rfl
      · have e0 : e ≠ 0 := fun he => c020 (by rw [hq, he])
        have e2 : e ≠ 2 := fun he => c022 (by rw [hq, he])
        fin_cases i
        · simp [dirOf, p30, h0, h2, e0, e2]
        · exact absurd rfl hi
        · simp [dirOf, p32, h1, h2, e0, e2]
    have hd00 : dirOf hk3 cfgA 1 b (P (0, 0)) = none := by
      rcases hq : P (0, 0) with _ | e
      · rfl
      · have e0 : e ≠ 0 := fun he => c00 (by rw [hq, he])
        simp [dirOf, p31, e0, h0, h1]
    fin_cases i
    · change dirOf hk3 cfgA 0 b (P (view hk3 cfgA 0)) = none
      rw [hv0]; exact hd02 0 b (by decide)
    · change dirOf hk3 cfgA 1 b (P (view hk3 cfgA 1)) = none
      rw [hv1]; exact hd00
    · change dirOf hk3 cfgA 2 b (P (view hk3 cfgA 2)) = none
      rw [hv2]; exact hd02 2 b (by decide)
  -- the configuration `(1, 1, 0)` is reachable
  have hAB := hsol.1 cfgA Reach.refl {0, 2} (fun _ => true) (Finset.insert_nonempty _ _)
  have hB := tAB c022 isA {0, 2} rfl (fun _ => true) hAB
  have hrB : Reach hk3 P cfgA (nextCfg hk3 P cfgA {0, 2} (fun _ => true) hAB) :=
    Reach.step _ _ hAB Reach.refl (Finset.insert_nonempty _ _)
  -- there robots `0` and `2` cannot move towards each other
  by_cases c010 : P (0, 1) = .towards 0
  · obtain ⟨g0, g1, g2, gx⟩ := hB
    have hw0 : view hk3 (nextCfg hk3 P cfgA {0, 2} (fun _ => true) hAB) 0 = (0, 1) := by
      simp [view, p30, g0, g2]
    refine not_solves_of_collision hrB {0} (fun _ => true)
      (Finset.singleton_nonempty _) 2 ?_ hsol
    simp only [newGaps, Finset.sum_singleton, hw0, c010]
    simp [dirOf, gapChg, p30, g0, g2]
  have hpos : ∀ c : Cfg 5 3, posOf c 0 = c.base := fun c => posOf_zero c hk3
  by_cases c111 : P (1, 1) = .towards 1
  · -- robot `1` moves in `(1, 1, 0)`: the four-step cycle
    let act : ℕ → Finset (Fin 3) := fun t =>
      if t % 4 = 0 then {0, 2} else if t % 4 = 1 then {1} else if t % 4 = 2 then {1, 2} else {0}
    let sched : Cfg 5 3 → Fin 3 → Bool := fun c _ => decide (c.gaps 1 = 0)
    have hne : ∀ t, (act t).Nonempty := by
      intro t; simp only [act]; split_ifs <;> simp
    have hfair : ∀ i t, ∃ t' ≥ t, i ∈ act t' := by
      intro i t
      fin_cases i
      · exact ⟨4 * t, by omega, by simp [act, Nat.mul_mod_right]⟩
      · refine ⟨4 * t + 1, by omega, ?_⟩
        have : (4 * t + 1) % 4 = 1 := by omega
        simp [act, this]
      · exact ⟨4 * t, by omega, by simp [act, Nat.mul_mod_right]⟩
    refine not_solves_of_run act sched hne hfair ?_ hsol
    intro hex
    have key : ∀ m, IsCfg (run hk3 P cfgA act sched (4 * m)) 0 0 2 0 ∧
        IsCfg (run hk3 P cfgA act sched (4 * m + 1)) 1 1 0 4 ∧
        IsCfg (run hk3 P cfgA act sched (4 * m + 2)) 0 2 0 4 ∧
        IsCfg (run hk3 P cfgA act sched (4 * m + 3)) 1 0 1 4 := by
      have stepA : ∀ m, IsCfg (run hk3 P cfgA act sched (4 * m)) 0 0 2 0 →
          IsCfg (run hk3 P cfgA act sched (4 * m + 1)) 1 1 0 4 := by
        intro m hA
        obtain ⟨h, e⟩ := run_succ (sched := sched) hex hne (4 * m)
        rw [e]
        exact tAB c022 hA _ (by simp [act, Nat.mul_mod_right]) _ h
      have stepB : ∀ m, IsCfg (run hk3 P cfgA act sched (4 * m + 1)) 1 1 0 4 →
          IsCfg (run hk3 P cfgA act sched (4 * m + 2)) 0 2 0 4 := by
        intro m hBm
        obtain ⟨h, e⟩ := run_succ (sched := sched) hex hne (4 * m + 1)
        rw [e]
        have hm : (4 * m + 1) % 4 = 1 := by omega
        exact tBC c111 hBm _ (by simp [act, hm]) _ (by simp [sched, hBm.2.1]) h
      have stepC : ∀ m, IsCfg (run hk3 P cfgA act sched (4 * m + 2)) 0 2 0 4 →
          IsCfg (run hk3 P cfgA act sched (4 * m + 3)) 1 0 1 4 := by
        intro m hC
        obtain ⟨h, e⟩ := run_succ (sched := sched) hex hne (4 * m + 2)
        rw [e]
        have hm : (4 * m + 2) % 4 = 2 := by omega
        exact tCD c022 hC _ (by simp [act, hm]) _ h
      have stepD : ∀ m, IsCfg (run hk3 P cfgA act sched (4 * m + 3)) 1 0 1 4 →
          IsCfg (run hk3 P cfgA act sched (4 * (m + 1))) 0 0 2 0 := by
        intro m hD
        obtain ⟨h, e⟩ := run_succ (sched := sched) hex hne (4 * m + 3)
        rw [show 4 * (m + 1) = 4 * m + 3 + 1 by ring, e]
        have hm : (4 * m + 3) % 4 = 3 := by omega
        exact tDA c111 hD _ (by simp [act, hm]) _ (by simp [sched, hD.2.1]) h
      intro m
      induction m with
      | zero =>
        have hA0 : IsCfg (run hk3 P cfgA act sched (4 * 0)) 0 0 2 0 := isA
        exact ⟨hA0, stepA 0 hA0, stepB 0 (stepA 0 hA0), stepC 0 (stepB 0 (stepA 0 hA0))⟩
      | succ m ih =>
        have hA := stepD m ih.2.2.2
        exact ⟨hA, stepA _ hA, stepB _ (stepA _ hA), stepC _ (stepB _ (stepA _ hA))⟩
    refine ⟨0, 2, fun t ht => ?_⟩
    rw [hpos] at ht
    obtain ⟨k0, k1, k2, k3⟩ := key (t / 4)
    have ht4 : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
    have hr : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : t % 4
    · rw [ht4, add_zero, k0.2.2.2] at ht; exact absurd ht (by decide)
    · rw [ht4, k1.2.2.2] at ht; exact absurd ht (by decide)
    · rw [ht4, k2.2.2.2] at ht; exact absurd ht (by decide)
    · rw [ht4, k3.2.2.2] at ht; exact absurd ht (by decide)
  · -- robot `1` does not move in `(1, 1, 0)`: every robot is activated at every step
    let sched : Cfg 5 3 → Fin 3 → Bool := fun _ _ => true
    refine not_solves_of_run (fun _ => Finset.univ) sched
      (fun _ => Finset.univ_nonempty) (fun i t => ⟨t, le_rfl, Finset.mem_univ i⟩) ?_ hsol
    intro hex
    have key : ∀ t, IsCfg (run hk3 P cfgA (fun _ => Finset.univ) sched t) 0 0 2 0 ∨
        IsCfg (run hk3 P cfgA (fun _ => Finset.univ) sched t) 1 1 0 4 := by
      intro t
      induction t with
      | zero => exact Or.inl isA
      | succ t ih =>
        obtain ⟨h, e⟩ := run_succ (sched := sched) hex (fun _ => Finset.univ_nonempty) t
        rw [e]
        rcases ih with hA | hBt
        · exact Or.inr (tAB' c022 c00 hA _ h)
        · exact tBAB c010 c111 hBt _ h
    refine ⟨0, 2, fun t ht => ?_⟩
    rw [hpos] at ht
    rcases key t with k | k <;> rw [k.2.2.2] at ht <;> exact absurd ht (by decide)

end FiveNodes

end MobilityMatters.Papers.Blin2010Exclusive
