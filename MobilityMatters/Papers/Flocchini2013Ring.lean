module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic

@[expose] public section

/-!
# Ring exploration by asynchronous oblivious robots (Flocchini, Ilcinkas, Pelc, Santoro)

Paola Flocchini, David Ilcinkas, Andrzej Pelc, Nicola Santoro.  *Computing without
communicating: ring exploration by asynchronous oblivious robots.*  Algorithmica 65(3):562–583,
2013 (preliminary version OPODIS 2007).  Read: the HAL version `papers/Flocchini2013Ring.pdf`
(hal-00912499); the OPODIS version `papers/Flocchini2013Ring.opodis.pdf` was compared for the
numbering (its Lemma 1 = Lemma 2.1, its Theorem 3 = Theorem 4.1).

This file formalises the paper's model (§2.1) and its impossibility results: the remark of §2.1
(the start must be tower-free), Lemma 2.1 (`k ∣ n`), and part 2 of Theorem 4.1 (`ρ(n) ≥ c log n`
for infinitely many `n`).  The 17-robot algorithm of §3 is not formalised.

## The model (§2.1)

* **Ring.**  `n` anonymous nodes, `ZMod n`; the ring is unoriented (the robots never see the
  orientation of `ZMod n`).
* **Robots.**  `k` identical, oblivious robots (`Config n k = Fin k → ZMod n`; the algorithm never
  sees the index of a robot).  Initially at most one robot per node (`Function.Injective`).
* **View** (multiplicity detection).  `d_y ∈ {0, 1, 2}` (`mult`, `2` = tower); the view of a
  robot on `x` is the unordered pair of readings `δ⁺_x = (d_{x+j})_j` and `δ⁻_x = (d_{x-j})_j`
  (`readF`, `readB`, indexed by `j : ℕ`, periodic of period `n`).
* **Algorithm** (`Algo`).  A function of the ordered pair of readings, required to be invariant
  under exchanging them (`consistent`), which is how the unordered pair is modelled.  If the two
  readings are equal (the robot is on an axis of symmetry), "move" means that the **adversary**
  picks the edge (§2.1, last paragraph of p. 6).  The algorithm may depend on `n` and `k`.
* **Exploration** (`Explores`, `Explorable`): every node is visited, and the robots reach a
  configuration in which they all remain idle (`Terminal`: every robot decides to stay).
* **Scheduler — the one difference.**  The paper's adversary is asynchronous (ASYNC/CORDA with
  instantaneous moves).  Here `Explorable` quantifies over **synchronous** executions only
  (`FsyncExec`: all robots look at the same configuration and move; the adversary chooses the
  edge of each robot with a symmetric view).  A synchronous execution is one particular
  behaviour of the paper's adversary (the proof of Lemma 2.1 uses exactly this), so each
  impossibility below is *stronger* than the paper's; the inclusion "FSYNC ⊆ ASYNC" itself is by
  definition of the paper's adversary and is not formalised (there is no ASYNC model in this
  file).
* **Non-degeneracy.**  `explorable_four_three`: three robots explore the 4-node ring in this
  model (with `3 ∤ 4`), so the lower bounds are proved in a model in which some algorithm meets
  the goal.  This is a sanity check, not a statement of the paper.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §2.1 model: ring, robots, multiplicity, views, symmetric choice, exploration with termination (pp. 5–7) | `Dec`, `Algo`, `Config`, `cnt`, `mult`, `readF`, `readB`, `decOf`, `moveOf`, `FsyncExec`, `Terminal`, `Explores`, `Explorable` | DEFINED (synchronous adversary only, see above) |
| §2.1 remark (p. 5): if towers were allowed initially, no terminating algorithm for `k < n` | `remark_towers_initial` | PROVED |
| Lemma 2.1 (p. 7): if `k < n` and `k ∣ n`, exploration is impossible | `lemma2_1` | PROVED |
| Lemma 2.1, step: the equidistant placement, all views identical and symmetric | `equi`, `equi_injective`, `cnt_equi`, `readF_equi`, `readB_equi`, `decOf_equi_add` | PROVED |
| Lemma 2.1, step: the synchronous adversary with consistent orientation | `rotExec`, `idleExec` | DEFINED (executions), their `step` fields PROVED |
| §2.2 remark: if `gcd(n,k) = 1`, at most two robots share a view | — | NOT STATED |
| Lemmas 3.1–3.6, Theorems 3.1–3.3 (Set-Up, Tower-Creation, Exploration phases) | — | NOT STATED (the algorithm is not formalised) |
| Theorem 3.4 (p. 18): `17 ≤ k < n`, `gcd(n,k) = 1` ⇒ exploration possible | — | NOT STATED |
| Theorem 4.1, part 1 (p. 19): `ρ(n) ∈ O(log n)` | — | NOT STATED (it rests on Theorem 3.4) |
| Theorem 4.1, part 2, step "`ρ(n) ≥ g(n)` by Lemma 2.1" | `g`, `g_le_of_explorable` | PROVED |
| Theorem 4.1, part 2, step "`g(lcm(1..m)) ≥ m + 1`" | `lt_of_explorable_of_dvd` | PROVED |
| Theorem 4.1, part 2 (p. 19): `ρ(n) ≥ c log n` for infinitely many `n` | `theorem4_1_part2` | PROVED, with `c = 1/(log 4 + 4)` |
| Remark after Theorem 4.1: `ρ(n) ≤ 17` for prime `n > 17` | — | NOT STATED (Theorem 3.4) |
| (not in the paper) three robots explore the 4-node ring synchronously | `explorable_four_three` | PROVED (non-degeneracy witness) |

Genuinely proved statements of the paper: the §2.1 remark, Lemma 2.1, and Theorem 4.1 part 2;
no hypothesis carries part of these arguments.  `ρ(n)` itself is not defined as a minimum: the
lower bounds are stated as "every `k < n` with `Explorable n k` satisfies …", which is what
`ρ(n) ≥ …` means (the paper also assumes `k < n`).

## Remarks on the paper

* Part 2 of Theorem 4.1 uses the Prime Number Theorem (`ln lcm(1..m) / m → 1`).  Chebyshev's
  bound `ψ(m) ≤ (log 4 + 4) m` (Mathlib's `Chebyshev.psi_le_const_mul_self`) suffices and is
  what is used here.  No error was found in the parts formalised.
-/

namespace MobilityMatters.Papers.Flocchini2013Ring

open Finset

/-! ## §2.1 The model -/

/-- What a robot decides after a Look, in terms of the two readings of its view: stay, move
towards the side read by the first sequence, or towards the side read by the second. -/
inductive Dec
  | stay
  | fst
  | snd
  deriving DecidableEq

/-- Exchanging the two readings exchanges the two sides. -/
def Dec.swap : Dec → Dec
  | .stay => .stay
  | .fst => .snd
  | .snd => .fst

/-- One reading of the ring from a node: `j ↦ d_{x ± j}`, the multiplicity (`0`, `1`, or `2` for
a tower) of the node at distance `j` in one direction.  It is periodic of period `n`, so it
carries exactly the information of the paper's sequence `δ±_x = ⟨d_x d_{x±1} … d_{x±(n-1)}⟩`. -/
abbrev Reading := ℕ → ℕ

/-- An algorithm (protocol) for an `n`-node ring.  The view of a robot is the *unordered* pair
`{δ⁺, δ⁻}` of its two readings; the algorithm is given the pair in some order and must not
depend on the order (`consistent`).  When the two readings are equal the view is symmetric:
`fst` and `snd` then both mean "move", and the adversary picks the edge (§2.1, last paragraph).
The algorithm may depend on `n` and on `k` (this only strengthens an impossibility). -/
structure Algo (n : ℕ) where
  dec : Reading → Reading → Dec
  consistent : ∀ a b, a ≠ b → dec b a = (dec a b).swap

/-- A configuration of `k` robots on the ring `ZMod n`: the node of each robot.  The robots are
anonymous: the algorithm never sees the index `i`. -/
abbrev Config (n k : ℕ) := Fin k → ZMod n

variable {n k : ℕ}

/-- The number of robots on node `y`. -/
def cnt (c : Config n k) (y : ZMod n) : ℕ := (univ.filter fun i => c i = y).card

/-- The multiplicity `d_y` of the paper: `0` (empty), `1` (one robot), `2` (a tower).  This is
multiplicity detection (§2.1). -/
def mult (c : Config n k) (y : ZMod n) : ℕ := min (cnt c y) 2

/-- The reading `δ⁺_x`. -/
def readF (c : Config n k) (x : ZMod n) : Reading := fun j => mult c (x + (j : ZMod n))

/-- The reading `δ⁻_x`. -/
def readB (c : Config n k) (x : ZMod n) : Reading := fun j => mult c (x - (j : ZMod n))

/-- The decision of robot `i` after a Look at `c`. -/
def decOf (A : Algo n) (c : Config n k) (i : Fin k) : Dec :=
  A.dec (readF c (c i)) (readB c (c i))

/-- Where robot `i` goes when it looked at `c`: `d ∈ {1, -1}` is the adversary's choice of edge,
used only when the view is symmetric. -/
noncomputable def moveOf (A : Algo n) (c : Config n k) (i : Fin k) (d : ZMod n) : ZMod n := by
  classical
  exact match decOf A c i with
  | .stay => c i
  | .fst => if readF c (c i) = readB c (c i) then c i + d else c i + 1
  | .snd => if readF c (c i) = readB c (c i) then c i + d else c i - 1

/-- A **synchronous** (FSYNC) execution: in every round every robot looks at the same
configuration and then moves.  The adversary chooses, for each robot and round, the edge `dir`
taken in case of a symmetric view.  This is the scheduler used in the proof of Lemma 2.1; every
such execution is an execution of the paper's asynchronous model, so an impossibility against
these executions is an impossibility in the paper's model (that inclusion is by the definition
of the paper's adversary and is not itself formalised here). -/
structure FsyncExec (A : Algo n) (k : ℕ) where
  pos : ℕ → Config n k
  dir : ℕ → Fin k → ZMod n
  dir_unit : ∀ t i, dir t i = 1 ∨ dir t i = -1
  step : ∀ t i, pos (t + 1) i = moveOf A (pos t) i (dir t i)

/-- A configuration in which every robot decides to stay: all robots remain idle. -/
def Terminal (A : Algo n) (c : Config n k) : Prop := ∀ i, decOf A c i = .stay

/-- The execution explores the ring and terminates: every node is visited, and a configuration
in which all robots remain idle is reached. -/
def Explores {A : Algo n} (e : FsyncExec A k) : Prop :=
  (∀ x : ZMod n, ∃ t i, e.pos t i = x) ∧ ∃ T, Terminal A (e.pos T)

/-- *Exploration of an `n`-node ring is possible with `k` robots* (§2.1): some algorithm
explores and terminates from every initial configuration without towers (at most one robot per
node), here against every synchronous adversary. -/
def Explorable (n k : ℕ) : Prop :=
  ∃ A : Algo n, ∀ e : FsyncExec A k, Function.Injective (e.pos 0) → Explores e

/-! ### Basic facts of the model -/

lemma moveOf_stay {A : Algo n} {c : Config n k} {i : Fin k} (h : decOf A c i = .stay) (d) :
    moveOf A c i d = c i := by
  unfold moveOf; simp [h]

/-- Once the configuration is terminal, nobody ever moves again. -/
lemma pos_const_of_terminal {A : Algo n} (e : FsyncExec A k) {T : ℕ}
    (hT : Terminal A (e.pos T)) : ∀ t, T ≤ t → e.pos t = e.pos T := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    funext i
    rw [e.step, ih, moveOf_stay (hT i)]

/-- Translating every robot by `s` translates the counts. -/
lemma cnt_add (c : Config n k) (s y : ZMod n) :
    cnt (fun i => c i + s) y = cnt c (y - s) := by
  unfold cnt; congr 1; ext i; simp [eq_sub_iff_add_eq]

lemma mult_add (c : Config n k) (s y : ZMod n) :
    mult (fun i => c i + s) y = mult c (y - s) := by
  unfold mult; rw [cnt_add]

lemma readF_add (c : Config n k) (s x : ZMod n) :
    readF (fun i => c i + s) (x + s) = readF c x := by
  funext j; simp only [readF, mult_add]; congr 1; ring

lemma readB_add (c : Config n k) (s x : ZMod n) :
    readB (fun i => c i + s) (x + s) = readB c x := by
  funext j; simp only [readB, mult_add]; congr 1; ring

/-- Robots translated together keep their decisions. -/
lemma decOf_add (A : Algo n) (c : Config n k) (s : ZMod n) (i : Fin k) :
    decOf A (fun i => c i + s) i = decOf A c i := by
  unfold decOf; simp only; rw [readF_add, readB_add]

/-! ## §2.2 Lemma 2.1: if `k ∣ n` and `k < n`, exploration is impossible -/

section Lemma21

variable {m : ℕ}

/-- The equidistant placement: robot `i` on node `i·m`, where `n = k·m`. -/
def equi (k m : ℕ) (n : ℕ) : Config n k := fun i => (((i : ℕ) * m : ℕ) : ZMod n)

lemma equi_injective (hn : n = k * m) (hm : 0 < m) : Function.Injective (equi k m n) := by
  intro i j hij
  have hnz : NeZero n := ⟨by
    have := i.pos; subst hn; exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) hm)⟩
  have hi : (i : ℕ) * m < n := by subst hn; exact Nat.mul_lt_mul_of_pos_right i.isLt hm
  have hj : (j : ℕ) * m < n := by subst hn; exact Nat.mul_lt_mul_of_pos_right j.isLt hm
  have := congrArg ZMod.val hij
  simp only [equi, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm this)

/-- In the equidistant placement there is one robot on every multiple of `m` and none
elsewhere. -/
lemma cnt_equi (hn : n = k * m) (hk : 0 < k) (hm : 0 < m) (y : ZMod n) :
    cnt (equi k m n) y = if m ∣ y.val then 1 else 0 := by
  classical
  have hnpos : 0 < n := by subst hn; exact Nat.mul_pos hk hm
  have hnz : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hnpos⟩
  have key : ∀ i : Fin k, equi k m n i = y ↔ (i : ℕ) * m = y.val := by
    intro i
    have hi : (i : ℕ) * m < n := by subst hn; exact Nat.mul_lt_mul_of_pos_right i.isLt hm
    constructor
    · intro h; rw [← h, equi, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
    · intro h; rw [equi, h, ZMod.natCast_zmod_val]
  unfold cnt
  split_ifs with hy
  · obtain ⟨q, hq⟩ := hy
    have hqk : q < k := by
      have := y.val_lt; rw [hq] at this; subst hn
      rw [mul_comm k m] at this
      exact Nat.lt_of_mul_lt_mul_left this
    rw [Finset.card_eq_one]
    refine ⟨⟨q, hqk⟩, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton, key]
    constructor
    · intro h; apply Fin.ext; simp only
      rw [hq, mul_comm m q] at h; exact Nat.eq_of_mul_eq_mul_right hm h
    · intro h; rw [h, hq]; simp [mul_comm]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    rw [key] at h
    exact hy ⟨i, by rw [← h, mul_comm]⟩

/-- "`y` is a multiple of `m`", read through the ring map `ZMod n → ZMod m`. -/
lemma dvd_val_iff (hmn : m ∣ n) [NeZero n] (y : ZMod n) :
    m ∣ y.val ↔ ZMod.castHom hmn (ZMod m) y = 0 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

/-- The common reading of every robot of the equidistant placement. -/
def equiReading (m : ℕ) : Reading := fun j => if ((j : ℕ) : ZMod m) = 0 then 1 else 0

lemma mult_equi (hn : n = k * m) (hk : 0 < k) (hm : 0 < m) [NeZero n] (y : ZMod n) :
    mult (equi k m n) y =
      if ZMod.castHom (Dvd.intro_left k hn.symm) (ZMod m) y = 0 then 1 else 0 := by
  unfold mult
  rw [cnt_equi hn hk hm]
  by_cases h : m ∣ y.val
  · rw [ite_eq_left h, ite_eq_left ((dvd_val_iff (Dvd.intro_left k hn.symm) y).mp h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((dvd_val_iff (Dvd.intro_left k hn.symm) y).mpr h'))]; rfl

lemma castHom_equi (hn : n = k * m) (i : Fin k) :
    ZMod.castHom (Dvd.intro_left k hn.symm) (ZMod m) (equi k m n i) = 0 := by
  rw [equi, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]

/-- **Every robot of the equidistant placement reads `equiReading m` in the first
direction.** -/
lemma readF_equi (hn : n = k * m) (hk : 0 < k) (hm : 0 < m) [NeZero n] (i : Fin k) :
    readF (equi k m n) (equi k m n i) = equiReading m := by
  funext j
  simp only [readF, mult_equi hn hk hm, map_add, castHom_equi hn, zero_add, map_natCast,
    equiReading]

/-- **… and the same in the other direction: the view is symmetric** (the placement is
symmetric about every robot). -/
lemma readB_equi (hn : n = k * m) (hk : 0 < k) (hm : 0 < m) [NeZero n] (i : Fin k) :
    readB (equi k m n) (equi k m n i) = equiReading m := by
  funext j
  simp only [readB, mult_equi hn hk hm, map_sub, castHom_equi hn, zero_sub, map_natCast,
    neg_eq_zero, equiReading]

/-- The decision every robot takes in the equidistant placement, rotated by any `s`: "the
states of all robots are identical" (proof of Lemma 2.1). -/
lemma decOf_equi_add (A : Algo n) (hn : n = k * m) (hk : 0 < k) (hm : 0 < m) [NeZero n]
    (s : ZMod n) (i : Fin k) :
    decOf A (fun j => equi k m n j + s) i = A.dec (equiReading m) (equiReading m) := by
  rw [decOf_add]
  unfold decOf
  rw [readF_equi hn hk hm, readB_equi hn hk hm]

/-- If the common decision is "move", the synchronous adversary with a consistent orientation
(every robot takes the edge `+1`) rotates the placement by one node per round. -/
noncomputable def rotExec (A : Algo n) (hn : n = k * m) (hk : 0 < k) (hm : 0 < m) [NeZero n]
    (hmove : A.dec (equiReading m) (equiReading m) ≠ .stay) : FsyncExec A k where
  pos t i := equi k m n i + (t : ZMod n)
  dir _ _ := 1
  dir_unit _ _ := Or.inl rfl
  step t i := by
    have hd := decOf_equi_add A hn hk hm (t : ZMod n) i
    have hsym : readF (fun j => equi k m n j + (t : ZMod n)) (equi k m n i + (t : ZMod n)) =
        readB (fun j => equi k m n j + (t : ZMod n)) (equi k m n i + (t : ZMod n)) := by
      rw [readF_add, readB_add, readF_equi hn hk hm, readB_equi hn hk hm]
    unfold moveOf
    simp only at hd hsym ⊢
    rw [hd]
    cases h : A.dec (equiReading m) (equiReading m) with
    | stay => exact absurd h hmove
    | fst => simp only [hsym, ite_true]; push_cast; ring
    | snd => simp only [hsym, ite_true]; push_cast; ring

/-- If the common decision is "stay", nobody ever moves. -/
noncomputable def idleExec (A : Algo n) (hn : n = k * m) (hk : 0 < k) (hm : 0 < m) [NeZero n]
    (hstay : A.dec (equiReading m) (equiReading m) = .stay) : FsyncExec A k where
  pos _ := equi k m n
  dir _ _ := 1
  dir_unit _ _ := Or.inl rfl
  step t i := by
    have hd := decOf_equi_add A hn hk hm 0 i
    simp only [add_zero] at hd
    rw [moveOf_stay (hd.trans hstay)]

end Lemma21

/-- **Lemma 2.1** (p. 7).  *Let `k < n`.  If `k ∣ n` then the exploration of an `n`-node ring
with `k` robots is not possible.*

The paper's proof: start from the equidistant placement; all robots have the same view, which is
not terminal (else nothing is explored, as `k < n`); a synchronous adversary with a consistent
orientation keeps all views identical forever, so the robots never become idle.  Here the
impossibility holds already against synchronous adversaries (`Explorable` quantifies over FSYNC
executions only). -/
theorem lemma2_1 (hkn : k < n) (hdvd : k ∣ n) : ¬ Explorable n k := by
  rintro ⟨A, hA⟩
  obtain ⟨m, hm⟩ := hdvd
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hm; omega
    · exact h
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm; omega
    · exact h
  have : NeZero n := ⟨by omega⟩
  by_cases hstay : A.dec (equiReading m) (equiReading m) = .stay
  · -- the initial state is terminal: only `k < n` nodes are ever visited
    have hex := (hA (idleExec A hm hk hmpos hstay) (equi_injective hm hmpos)).1
    have hsurj : Function.Surjective (equi k m n) := by
      intro x
      obtain ⟨t, i, h⟩ := hex x
      exact ⟨i, h⟩
    have := Fintype.card_le_of_surjective _ hsurj
    simp [ZMod.card] at this
    omega
  · -- every robot moves forever: no configuration is ever terminal
    obtain ⟨_, T, hT⟩ := hA (rotExec A hm hk hmpos hstay)
      (by
        intro i j hij
        exact equi_injective hm hmpos (by simpa [rotExec] using hij))
    have := hT ⟨0, hk⟩
    simp only [rotExec] at this
    rw [decOf_equi_add A hm hk hmpos] at this
    exact hstay this


/-! ## Counting lemmas -/

lemma cnt_eq_zero {c : Config n k} {y : ZMod n} (h : ∀ i, c i ≠ y) : cnt c y = 0 := by
  unfold cnt; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; exact h i

lemma cnt_le_one {c : Config n k} (hc : Function.Injective c) (y : ZMod n) : cnt c y ≤ 1 := by
  unfold cnt
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact hc (ha.trans hb.symm)

lemma cnt_pos {c : Config n k} {y : ZMod n} {i : Fin k} (h : c i = y) : 0 < cnt c y := by
  unfold cnt; exact Finset.card_pos.mpr ⟨i, by simp [h]⟩

/-! ## The model is not degenerate: three robots explore the 4-node ring synchronously

This is not a statement of the paper.  It shows that `Explorable` can hold, with `3 ∤ 4`, so
that the lower bounds below are proved in a model in which some algorithm meets the goal.  The
algorithm: a robot with exactly one occupied neighbour moves to its other (empty) neighbour. -/

section Witness

/-- The witness algorithm on the 4-node ring. -/
def gapAlgo : Algo 4 where
  dec a b := if a 1 = 1 ∧ b 1 = 0 then .snd else if a 1 = 0 ∧ b 1 = 1 then .fst else .stay
  consistent a b _ := by
    by_cases h1 : a 1 = 1 ∧ b 1 = 0
    · simp [h1, Dec.swap]
    · by_cases h2 : a 1 = 0 ∧ b 1 = 1
      · simp [h2, Dec.swap]
      · have h3 : ¬ (b 1 = 1 ∧ a 1 = 0) := by omega
        have h4 : ¬ (b 1 = 0 ∧ a 1 = 1) := by omega
        simp [h1, h2, h3, h4, Dec.swap]

/-- Three robots on distinct nodes of the 4-node ring leave exactly one node `h` empty. -/
lemma exists_hole (c : Config 4 3) (hc : Function.Injective c) :
    ∃ h, (∀ i, c i ≠ h) ∧ ∀ y, y ≠ h → ∃ i, c i = y := by
  classical
  have himg : (univ.image c).card = 3 := by rw [card_image_of_injective _ hc]; simp
  obtain ⟨h, hh⟩ : ∃ h, h ∉ univ.image c := by
    by_contra H
    push Not at H
    have := congrArg card (eq_univ_of_forall H)
    rw [himg, card_univ, ZMod.card] at this
    omega
  refine ⟨h, fun i hi => hh (mem_image.mpr ⟨i, mem_univ _, hi⟩), ?_⟩
  intro y hy
  by_contra hne
  push Not at hne
  have hsub : univ.image c ⊆ (univ.erase h).erase y := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨hne i, fun e => hh (by rw [← e]; exact mem_image_of_mem c (mem_univ i))⟩
  have := card_le_card hsub
  rw [himg, card_erase_of_mem (by simp [hy]), card_erase_of_mem (mem_univ _), card_univ,
    ZMod.card] at this
  omega

lemma mult_hole {c : Config 4 3} (hc : Function.Injective c) {h : ZMod 4}
    (hh : ∀ i, c i ≠ h) (hall : ∀ y, y ≠ h → ∃ i, c i = y) (y : ZMod 4) :
    mult c y = if y = h then 0 else 1 := by
  unfold mult
  split_ifs with hy
  · subst hy; rw [cnt_eq_zero hh]; rfl
  · obtain ⟨i, hi⟩ := hall y hy
    have h1 := cnt_le_one hc y
    have h2 := cnt_pos hi
    have : cnt c y = 1 := by omega
    rw [this]; rfl

lemma zmod4_cases (s : ZMod 4) (hs : s ≠ 0) : s = 1 ∨ s = 2 ∨ s = 3 := by
  revert s; decide

lemma add_ne_self' (h a : ZMod 4) (ha : a ≠ 0) : h + a ≠ h := by
  intro H; apply ha; linear_combination H

/-- First round of the witness: the two robots next to the hole move into it, the middle
robot stays. -/
lemma gap_step (c : Config 4 3) (hc : Function.Injective c) {h : ZMod 4}
    (hh : ∀ i, c i ≠ h) (hall : ∀ y, y ≠ h → ∃ i, c i = y) (i : Fin 3) (d : ZMod 4) :
    moveOf gapAlgo c i d = if c i = h + 2 then h + 2 else h := by
  have hm := mult_hole hc hh hall
  obtain ⟨s, hs⟩ : ∃ s, c i = h + s := ⟨c i - h, by ring⟩
  have hs0 : s ≠ 0 := by intro e; apply hh i; rw [hs, e, add_zero]
  have hF : readF c (c i) 1 = mult c (c i + 1) := by simp [readF]
  have hB : readB c (c i) 1 = mult c (c i - 1) := by simp [readB]
  unfold moveOf decOf
  rcases zmod4_cases s hs0 with rfl | rfl | rfl
  · have e1 : c i + 1 ≠ h := by rw [hs, add_assoc]; exact add_ne_self' _ _ (by decide)
    have e2 : c i - 1 = h := by rw [hs]; ring
    have hne : readF c (c i) ≠ readB c (c i) := by
      intro e; have := congrFun e 1; rw [hF, hB, hm, hm, ite_eq_right e1, ite_eq_left e2] at this
      exact one_ne_zero this
    have hd : gapAlgo.dec (readF c (c i)) (readB c (c i)) = .snd := by
      simp only [gapAlgo, hF, hB, hm, ite_eq_right e1, ite_eq_left e2]; simp
    have : c i ≠ h + 2 := by rw [hs]; intro H; have := add_left_cancel H; revert this; decide
    simp only [hd, hne, ite_false, this]
    exact e2
  · have e1 : c i + 1 ≠ h := by rw [hs, add_assoc]; exact add_ne_self' _ _ (by decide)
    have e2 : c i - 1 ≠ h := by
      rw [hs, show h + 2 - 1 = h + 1 by ring]; exact add_ne_self' _ _ (by decide)
    have hd : gapAlgo.dec (readF c (c i)) (readB c (c i)) = .stay := by
      simp only [gapAlgo, hF, hB, hm, ite_eq_right e1, ite_eq_right e2]; simp
    simp only [hd]
    rw [ite_eq_left hs, hs]
  · have e1 : c i + 1 = h := by rw [hs, add_assoc]; norm_num; rfl
    have e2 : c i - 1 ≠ h := by
      rw [hs, show h + 3 - 1 = h + 2 by ring]; exact add_ne_self' _ _ (by decide)
    have hne : readF c (c i) ≠ readB c (c i) := by
      intro e; have := congrFun e 1; rw [hF, hB, hm, hm, ite_eq_left e1, ite_eq_right e2] at this
      exact zero_ne_one this
    have hd : gapAlgo.dec (readF c (c i)) (readB c (c i)) = .fst := by
      simp only [gapAlgo, hF, hB, hm, ite_eq_left e1, ite_eq_right e2]; simp
    have : c i ≠ h + 2 := by rw [hs]; intro H; have := add_left_cancel H; revert this; decide
    simp only [hd, hne, ite_false, this]
    exact e1

/-- **Non-degeneracy witness.**  Three robots explore the 4-node ring and terminate, against
every synchronous adversary, from every placement without towers.  (Consistent with Lemma 2.1,
since `3 ∤ 4`.) -/
theorem explorable_four_three : Explorable 4 3 := by
  refine ⟨gapAlgo, fun e he => ?_⟩
  obtain ⟨h, hh, hall⟩ := exists_hole (e.pos 0) he
  have h1 : ∀ i, e.pos 1 i = if e.pos 0 i = h + 2 then h + 2 else h := fun i => by
    rw [e.step]; exact gap_step _ he hh hall i _
  refine ⟨fun x => ?_, 1, fun i => ?_⟩
  · by_cases hx : x = h
    · obtain ⟨j, hj⟩ := hall (h + 1) (add_ne_self' _ _ (by decide))
      refine ⟨1, j, ?_⟩
      rw [h1, hj, ite_eq_right (fun H => by have := add_left_cancel H; revert this; decide), hx]
    · obtain ⟨j, hj⟩ := hall x hx
      exact ⟨0, j, hj⟩
  · -- in the new configuration the robots are on `h` and `h + 2`; the nodes `h ± 1` are empty
    have hpos : ∀ j, e.pos 1 j = h ∨ e.pos 1 j = h + 2 := fun j => by
      rw [h1]; split_ifs <;> simp
    have hempty : ∀ y, (y = h + 1 ∨ y = h + 3) → mult (e.pos 1) y = 0 := by
      intro y hy
      unfold mult
      rw [cnt_eq_zero]; · rfl
      intro j hj
      rcases hpos j with h' | h' <;> rcases hy with rfl | rfl <;> rw [h'] at hj
      · exact add_ne_self' h 1 (by decide) hj.symm
      · exact add_ne_self' h 3 (by decide) hj.symm
      · have := add_left_cancel hj; revert this; decide
      · have := add_left_cancel hj; revert this; decide
    have hF : readF (e.pos 1) (e.pos 1 i) 1 = 0 := by
      simp only [readF, Nat.cast_one]
      apply hempty
      rcases hpos i with h' | h' <;> rw [h']
      · left; rfl
      · right; ring
    have hB : readB (e.pos 1) (e.pos 1 i) 1 = 0 := by
      simp only [readB, Nat.cast_one]
      apply hempty
      rcases hpos i with h' | h' <;> rw [h']
      · right; ring_nf; rfl
      · left; ring
    simp [decOf, gapAlgo, hF, hB]

end Witness

/-! ## The canonical synchronous execution -/

/-- The synchronous execution from `c` in which the adversary always takes the edge `+1`. -/
noncomputable def runPos (A : Algo n) (c : Config n k) : ℕ → Config n k
  | 0 => c
  | t + 1 => fun i => moveOf A (runPos A c t) i 1

noncomputable def run (A : Algo n) (c : Config n k) : FsyncExec A k where
  pos := runPos A c
  dir _ _ := 1
  dir_unit _ _ := Or.inl rfl
  step _ _ := rfl

/-- Visiting every node with fewer robots than nodes is impossible from a configuration that
never changes. -/
lemma not_surjective_of_lt (hkn : k < n) (c : Config n k) : ¬ Function.Surjective c := by
  intro hs
  have : NeZero n := ⟨by omega⟩
  have := Fintype.card_le_of_surjective _ hs
  simp [ZMod.card] at this
  omega

/-! ## §2.1 Remark: the initial configuration must be tower-free -/

/-- **Remark of §2.1** (p. 5).  *If towers were allowed in the initial configuration, no
terminating exploration algorithm for `k < n` would be possible.*  The paper's argument: run the
algorithm until it stops in `I'`; started from `I'`, nobody moves.  Here: no algorithm explores
from **every** initial configuration (towers allowed), even against synchronous adversaries. -/
theorem remark_towers_initial (hkn : k < n) :
    ¬ ∃ A : Algo n, ∀ e : FsyncExec A k, Explores e := by
  rintro ⟨A, hA⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨_, T, hT⟩ := hA (run A (fun _ => 0))
  obtain ⟨hvis, _⟩ := hA (run A ((run A (fun _ => 0)).pos T))
  apply not_surjective_of_lt hkn ((run A (fun _ => 0)).pos T)
  intro x
  obtain ⟨t, i, hi⟩ := hvis x
  refine ⟨i, ?_⟩
  have hT' : Terminal A ((run A ((run A (fun _ => 0)).pos T)).pos 0) := hT
  rw [pos_const_of_terminal _ hT' t (Nat.zero_le t)] at hi
  exact hi

/-! ## §4 Theorem 4.1, part 2: `ρ(n) ≥ c log n` for infinitely many `n` -/

/-- With no robot, nothing is visited. -/
lemma not_explorable_zero (hn : 0 < n) : ¬ Explorable n 0 := by
  rintro ⟨A, hA⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hvis, _⟩ := hA (run A Fin.elim0) (fun i => i.elim0)
  obtain ⟨_, i, _⟩ := hvis 0
  exact i.elim0

/-- The paper's `g(n)`: the smallest positive integer that does not divide `n` (it exists:
`n + 1 ∤ n` for `n > 0`). -/
noncomputable def g (n : ℕ) (hn : 0 < n) : ℕ := by
  classical
  exact Nat.find (⟨n + 1, by
    refine ⟨by omega, fun h => ?_⟩
    exact absurd (Nat.le_of_dvd hn h) (by omega)⟩ : ∃ j, 0 < j ∧ ¬ j ∣ n)

/-- **Theorem 4.1, part 2, first step** (p. 19): *by Lemma 2.1, `ρ(n) ≥ g(n)`.*  Every team size
`k < n` that can explore an `n`-node ring is at least the smallest non-divisor of `n`. -/
theorem g_le_of_explorable (hn : 0 < n) (hkn : k < n) (h : Explorable n k) : g n hn ≤ k := by
  classical
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact absurd h (not_explorable_zero hn)
    · exact hk
  unfold g
  exact Nat.find_min' _ ⟨hk, fun hd => lemma2_1 hkn hd h⟩

/-- **Theorem 4.1, part 2, second step**: *if `n` is a multiple of `1, …, m` then `g(n) ≥ m+1`*,
so every team that explores has more than `m` robots. -/
theorem lt_of_explorable_of_dvd {m : ℕ} (hdiv : ∀ i, 1 ≤ i → i ≤ m → i ∣ n) (hn : 0 < n)
    (hkn : k < n) (h : Explorable n k) : m < k := by
  by_contra hle
  push Not at hle
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; exact not_explorable_zero hn h
  · exact lemma2_1 hkn (hdiv k hk hle) h

/-- **Theorem 4.1, part 2** (p. 19).  *There is a constant `c` such that, for infinitely many
`n`, `ρ(n) ≥ c log n`.*  Here with the explicit constant `c = 1 / (log 4 + 4)` (natural
logarithm): for every `N` there is `n ≥ N` (namely `n = lcm(1, …, m)`) such that every team of
`k < n` robots that explores the `n`-node ring has `k > log n / (log 4 + 4)`.

The paper uses the Prime Number Theorem for `ln lcm(1..m) ≤ 2m`; we use Chebyshev's bound
`ψ(m) ≤ (log 4 + 4) m` (`Chebyshev.psi_le_const_mul_self`, with `ψ(m) = log lcm(1..m)`). -/
theorem theorem4_1_part2 :
    ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
      ∀ k < n, Explorable n k → Real.log n / (Real.log 4 + 4) < k := by
  intro N
  set m := N + 1
  have hpos : 0 < Nat.lcmUpto m := Nat.lcmUpto_pos m
  have hdiv : ∀ i, 1 ≤ i → i ≤ m → i ∣ Nat.lcmUpto m := fun i h1 h2 =>
    Finset.dvd_lcm (s := Finset.Icc 1 m) (f := id) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  refine ⟨Nat.lcmUpto m, ?_, hpos, fun k hkn h => ?_⟩
  · exact le_trans (by omega) (Nat.le_of_dvd hpos (hdiv m (by omega) le_rfl))
  · have hmk := lt_of_explorable_of_dvd hdiv hpos hkn h
    have hc : (0 : ℝ) < Real.log 4 + 4 := by positivity
    rw [div_lt_iff₀ hc]
    have hpsi := Chebyshev.psi_le_const_mul_self (x := (m : ℝ)) (by positivity)
    rw [Chebyshev.psi_eq_log_lcmUpto] at hpsi
    have : (m : ℝ) < k := by exact_mod_cast hmk
    nlinarith

end MobilityMatters.Papers.Flocchini2013Ring
