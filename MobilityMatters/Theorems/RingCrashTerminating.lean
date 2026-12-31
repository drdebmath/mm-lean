module

public import MobilityMatters.Theorems.RingOblivious

@[expose] public section

/-!
# Crash-tolerant terminating exploration of a ring: `f + 2` robots are not enough

**Linkage to the survey (artifact audit, hub task 330).**  Class: a result in its own model
(Theorem A of `proof/crash-terminating.md`) and a supporting lemma file.  `not_solves` is read in
the library's own obligation models of `Formalization/ObligationsRing.lean` (not the generated
models); no generated row is discharged from it directly.  Its lemmas `cast_eq_iff` and
`exists_unvisited` are used by the row files `Survey/ExplorationLuminous/RingThreeStop.lean`,
`RingStopOneColour.lean`, `Datta2013BlockCast.lean` and by `Papers/Ooshita2022Ring.lean`,
`Papers/Nagahama2023Ring.lean`; `Theorems/RingStarts.lean` and
`Theorems/CrashTerminatingColours.lean` build on its model.  Reachable (root import).

This file formalises the main theorem of `proof/crash-terminating.md` (the report
"Crash-tolerant terminating ring exploration: the extra robot is necessary", which
answers the question left open at the end of Ooshita et al., OPODIS 2024):

> **Theorem A.** Fix `f`, the visibility `φ`, any number of colours, an algorithm `A` for
> `f + 2` robots and an initial pattern `P` on the line. There are a time `T` and a size `N₀`
> such that on every ring of `n ≥ N₀` nodes, either some fault-free execution from `P` is not a
> terminating exploration, or some execution in which at most `f` robots crash, all at time `T`,
> never visits some node.

The setting is the survey's *Rings, FSYNC, perpetual and terminating, up to `f` crashes*:

* an anonymous, unoriented ring of `n` nodes; `k` identical robots with lights of `c` colours;
* visibility `φ`: a robot sees the nodes at distance at most `φ`, with multiplicity detection;
* at most `f` robots crash. A crashed robot never moves again, keeps its colour, and looks
  exactly like a correct robot;
* the algorithm chooses the initial positions and colours (a fixed pattern `P`);
* **terminating exploration** means that every node is visited and that from some time on no
  correct robot moves or changes colour.

## The proof, in outline

1. **Fact 1.** A run on the line, whose robots stay within distance `n - φ` of each other, is
   the same run taken mod `n`. So it is enough to work on the line.
   (`act_cast`, `toRing`.)

2. **The line execution.** Let `L` be the line run in which the adversary always resolves a
   symmetric view to the right (`σ₁`). If the diameter of `L` stays bounded by `D`, then on
   every ring with `n > D + φ` the fault-free ring execution is `L` mod `n` forever. If `L`
   stops, some node is never visited; if it does not stop, the execution does not terminate.
   Either way the algorithm fails. So the diameter of `L` is unbounded.

3. **A gap.** At some time `T` two robots are more than `(g - 1) (k - 1)` apart, with
   `g = 3 φ + 3`. At time `T` the `k` robots therefore leave a gap of at least `g` empty nodes
   between two consecutive occupied nodes (`exists_gap`).

4. **The crashes.** The adversary crashes every robot but one on each side of the gap, all at
   time `T`: that is `k - 2 = f` crashes.

5. **Confinement.** The two correct robots are kept apart by the adversary, each inside the
   region of its own side of the gap (`lemmaC_step`, the report's Lemma C). A robot that is
   alone has a symmetric view, and the adversary sends it inwards.

6. **Counting.** All the robots stay within `W + φ + 1` of the origin, so on a ring with
   `n ≥ 2 W + 3 φ + 4` nodes some node is never visited (`exists_unvisited`).

The corollary `not_solves` says that no algorithm for `f + 2` robots solves crash-tolerant
terminating exploration from a fixed pattern on all large rings, whatever the visibility and
the colours. The proof is by hand in `proof/crash-terminating.md`; the perpetual version of the
same argument is in `MobilityMatters/Theorems/RingCrash.lean`.
-/

namespace MobilityMatters.Theorems.RingCrashTerminating

open MobilityMatters.Theorems.RingOblivious (Act)

universe u

/-! ## The model -/

/-- A configuration of `k` robots on the nodes of `G`: each robot has a node and a colour.
Several robots may share a node. `G` is `ZMod n` for the ring and `ℤ` for the line. -/
abbrev Config (G : Type) (Col : Type u) (k : ℕ) := Fin k → G × Col

/-- An algorithm for robots with lights: from the robot's own colour and its view, a new colour
and a move (stay, or go to the neighbour it calls "first" or "second"). The view maps an offset
`j` (in the robot's own orientation) to the multiset of colours of the robots on the node at
offset `j`; it is `0` for `|j| > φ`. -/
abbrev Algo (Col : Type u) := Col → (ℤ → Multiset Col) → Col × Act

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ}

/-- The multiset of colours of the robots on node `x` (crashed robots included). -/
def occ (c : Config G Col k) (x : G) : Multiset Col :=
  (Finset.univ.filter fun i => (c i).1 = x).val.map fun i => (c i).2

/-- The view of robot `i` with visibility `φ` when it calls `+ε` its first direction: offset `j`
is the node `(c i).1 + ε j`, for `|j| ≤ φ`. -/
def view (φ : ℕ) (c : Config G Col k) (i : Fin k) (ε : ℤ) : ℤ → Multiset Col := fun j =>
  if j.natAbs ≤ φ then occ c ((c i).1 + ((ε * j : ℤ) : G)) else 0

/-- The node reached from `x` by a move, when `+ε` is the first direction. -/
def move (x : G) (ε : ℤ) : Act → G
  | .stay => x
  | .fst => x + (ε : G)
  | .snd => x - (ε : G)

/-- What robot `i` becomes (node, colour) after acting with orientation `ε`. -/
def act (A : Algo Col) (φ : ℕ) (c : Config G Col k) (i : Fin k) (ε : ℤ) : G × Col :=
  (move (c i).1 ε (A (c i).2 (view φ c i ε)).2, (A (c i).2 (view φ c i ε)).1)

/-- An FSYNC execution from `c₀` in which the robots of `C` crash at time `T`: in round `t`
(from `conf t` to `conf (t + 1)`) a robot of `C` with `T ≤ t` keeps its node and colour, and
every other robot acts, with an orientation `ε = ±1` chosen by the adversary. -/
structure Execution (A : Algo Col) (φ : ℕ) (C : Finset (Fin k)) (T : ℕ)
    (c₀ : Config G Col k) where
  conf : ℕ → Config G Col k
  start : conf 0 = c₀
  step : ∀ t i, (i ∈ C ∧ T ≤ t → conf (t + 1) i = conf t i) ∧
    (¬ (i ∈ C ∧ T ≤ t) → ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ conf (t + 1) i = act A φ (conf t) i ε)

variable {A : Algo Col} {φ : ℕ} {C : Finset (Fin k)} {T : ℕ} {c₀ : Config G Col k}

/-- Every node is visited (by some robot, at some time). -/
def Visits (e : Execution A φ C T c₀) : Prop := ∀ x : G, ∃ t i, (e.conf t i).1 = x

/-- From some time on the configuration (nodes and colours) never changes. -/
def Terminates (e : Execution A φ C T c₀) : Prop := ∃ t₀, ∀ t ≥ t₀, e.conf t = e.conf t₀

/-- Terminating exploration. -/
def TerminatingExploration (e : Execution A φ C T c₀) : Prop := Visits e ∧ Terminates e

/-- A pattern on the line, placed on the ring of `n` nodes. -/
def castC (n : ℕ) (c : Config ℤ Col k) : Config (ZMod n) Col k :=
  fun i => (((c i).1 : ZMod n), (c i).2)

/-! ## Runs on the line -/

/-- One FSYNC round on the line with crash set `C` and crash time `T`, the orientations being
given by the strategy `σ`. -/
def stepL (A : Algo Col) (φ : ℕ) (C : Finset (Fin k)) (T : ℕ)
    (σ : ℕ → Config ℤ Col k → Fin k → ℤ) (t : ℕ) (c : Config ℤ Col k) : Config ℤ Col k :=
  fun i => if i ∈ C ∧ T ≤ t then c i else act A φ c i (σ t c i)

/-- The run on the line. -/
def runL (A : Algo Col) (φ : ℕ) (C : Finset (Fin k)) (T : ℕ)
    (σ : ℕ → Config ℤ Col k → Fin k → ℤ) (c₀ : Config ℤ Col k) : ℕ → Config ℤ Col k
  | 0 => c₀
  | t + 1 => stepL A φ C T σ t (runL A φ C T σ c₀ t)

/-- For an orientation `ε = ±1`, any move `a` lands on `x`, `x + 1` or `x - 1`. Used by
`runL_close` and `lemmaC_step` (and `CrashTerminatingColours`). -/
lemma move_cases (x ε : ℤ) (hε : ε = 1 ∨ ε = -1) (a : Act) :
    move x ε a = x ∨ move x ε a = x + 1 ∨ move x ε a = x - 1 := by
  rcases hε with rfl | rfl <;> cases a <;> (simp [move]; try omega)

/-- A robot moves at most one step per round. -/
lemma runL_close (A : Algo Col) (φ : ℕ) (C : Finset (Fin k)) (T : ℕ)
    {σ : ℕ → Config ℤ Col k → Fin k → ℤ} (hσ : ∀ t c i, σ t c i = 1 ∨ σ t c i = -1)
    (c₀ : Config ℤ Col k) (t : ℕ) (i : Fin k) :
    ((runL A φ C T σ c₀ (t + 1) i).1 - (runL A φ C T σ c₀ t i).1).natAbs ≤ 1 := by
  show ((stepL A φ C T σ t (runL A φ C T σ c₀ t) i).1 - _).natAbs ≤ 1
  unfold stepL
  split_ifs
  · simp
  · unfold act
    rcases move_cases (runL A φ C T σ c₀ t i).1 _ (hσ t (runL A φ C T σ c₀ t) i)
      ((A (runL A φ C T σ c₀ t i).2 (view φ (runL A φ C T σ c₀ t) i
        (σ t (runL A φ C T σ c₀ t) i))).2) with h | h | h <;> rw [h] <;> omega

/-- After `t` rounds a robot is within `t` of where it started. -/
lemma runL_speed (A : Algo Col) (φ : ℕ) (C : Finset (Fin k)) (T : ℕ)
    {σ : ℕ → Config ℤ Col k → Fin k → ℤ} (hσ : ∀ t c i, σ t c i = 1 ∨ σ t c i = -1)
    (c₀ : Config ℤ Col k) (t : ℕ) (i : Fin k) :
    ((runL A φ C T σ c₀ t i).1 - (c₀ i).1).natAbs ≤ t := by
  induction t with
  | zero => simp [runL]
  | succ t ih => have := runL_close A φ C T hσ c₀ t i; omega

/-! ## Fact 1: the ring execution is the line execution mod `n` -/

/-- If two integers differ by less than `n` in absolute value, they are equal in `ZMod n`
iff they are equal in `ℤ`: casting is injective on a window narrower than `n`.
Used by `occ_cast` and `theoremA`, and by `Ooshita2022Ring`, `Nagahama2023Ring`,
`RingThreeStop` and `RingStopOneColour`. -/
lemma cast_eq_iff {n : ℕ} {a b : ℤ} (h : (a - b).natAbs < n) : ((a : ZMod n) = b) ↔ a = b := by
  constructor
  · intro e
    have h0 : ((a - b : ℤ) : ZMod n) = 0 := by push_cast; rw [e, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have := Int.eq_zero_of_abs_lt_dvd h0 (by rw [Int.abs_eq_natAbs]; exact_mod_cast h)
    omega
  · rintro rfl; rfl

/-- Near a robot, the ring and the line hold the same robots, when no two robots are `n - φ`
apart. -/
lemma occ_cast {n : ℕ} {c : Config ℤ Col k} (hc : ∀ i j, (c i).1 - (c j).1 + φ < n)
    {r : Fin k} {y : ℤ} (hy : (y - (c r).1).natAbs ≤ φ) :
    occ (castC n c) (y : ZMod n) = occ c y := by
  have h : (Finset.univ.filter fun i => ((c i).1 : ZMod n) = (y : ZMod n)) =
      Finset.univ.filter fun i => (c i).1 = y := by
    apply Finset.filter_congr
    intro i _
    apply cast_eq_iff
    have h1 := hc i r
    have h2 := hc r i
    omega
  show Multiset.map (fun i => (c i).2)
    (Finset.univ.filter fun i => ((c i).1 : ZMod n) = (y : ZMod n)).val = _
  rw [h]; rfl

/-- **Fact 1.** If no two robots are `n - φ` apart on the line, a robot acts on the ring as on
the line. -/
lemma act_cast {n : ℕ} (A : Algo Col) {c : Config ℤ Col k}
    (hc : ∀ i j, (c i).1 - (c j).1 + φ < n) (i : Fin k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    act A φ (castC n c) i ε = ((((act A φ c i ε).1 : ℤ) : ZMod n), (act A φ c i ε).2) := by
  have hv : view φ (castC n c) i ε = view φ c i ε := by
    funext j
    unfold view
    split_ifs with hj
    · have e : (castC n c i).1 + ((ε * j : ℤ) : ZMod n) =
          (((c i).1 + ((ε * j : ℤ) : ℤ) : ℤ) : ZMod n) := by
        simp [castC]
      rw [e]
      apply occ_cast hc (r := i)
      rcases hε with rfl | rfl <;> simp <;> omega
    · rfl
  unfold act
  rw [hv]
  simp only [castC]
  generalize A (c i).2 (view φ c i ε) = o
  obtain ⟨col, a⟩ := o
  cases a <;> simp [move]

/-- A run on the line whose robots stay close together (no two robots `n - φ` apart) is,
mod `n`, an execution on the ring with the same crashes. -/
def toRing (n : ℕ) (A : Algo Col) (φ : ℕ) (C : Finset (Fin k)) (T : ℕ)
    (σ : ℕ → Config ℤ Col k → Fin k → ℤ) (P : Config ℤ Col k)
    (hσ : ∀ t c i, σ t c i = 1 ∨ σ t c i = -1)
    (hw : ∀ t i j, (runL A φ C T σ P t i).1 - (runL A φ C T σ P t j).1 + φ < n) :
    Execution A φ C T (castC n P) where
  conf t := castC n (runL A φ C T σ P t)
  start := rfl
  step t i := by
    constructor
    · intro h
      show castC n (stepL A φ C T σ t (runL A φ C T σ P t)) i = _
      simp [castC, stepL, h]
    · intro h
      refine ⟨σ t (runL A φ C T σ P t) i, hσ _ _ _, ?_⟩
      rw [act_cast A (hw t) i (hσ _ _ _)]
      show castC n (stepL A φ C T σ t (runL A φ C T σ P t)) i = _
      simp [castC, stepL, h]

/-- **Counting.** If every robot stays within `W` of `0` on the line and `2 W + 1 < n`, some node
of the ring is never visited. -/
lemma exists_unvisited {n W : ℕ} (hn : 2 * W + 1 < n) (p : ℕ → Fin k → ℤ)
    (h : ∀ t i, (p t i).natAbs ≤ W) : ∃ x : ZMod n, ∀ t i, ((p t i : ℤ) : ZMod n) ≠ x := by
  have : NeZero n := ⟨by omega⟩
  let S : Finset (ZMod n) := (Finset.Icc (-(W : ℤ)) W).image fun z : ℤ => (z : ZMod n)
  have hS : S.card < n := by
    calc S.card ≤ (Finset.Icc (-(W : ℤ)) W).card := Finset.card_image_le
      _ = 2 * W + 1 := by simp only [Int.card_Icc]; omega
      _ < n := hn
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card (fun x _ => hc x : (Finset.univ : Finset (ZMod n)) ⊆ S)
    rw [Finset.card_univ, ZMod.card] at this
    omega
  refine ⟨x, fun t i he => hx ?_⟩
  rw [← he]
  exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr (by have := h t i; omega))

/-! ## Lemma C: a lone correct robot can be confined -/

/-- The distance from `v` to the interval `[lo, hi]`. -/
def dist (lo hi v : ℤ) : ℤ := max (max (lo - v) (v - hi)) 0

/-- The adversary's rule for robot `r`: the orientation whose target is nearer `[lo, hi]`. -/
def orient (A : Algo Col) (φ : ℕ) (lo hi : ℤ) (c : Config ℤ Col k) (r : Fin k) : ℤ :=
  if dist lo hi (act A φ c r 1).1 ≤ dist lo hi (act A φ c r (-1)).1 then 1 else -1

/-- The orientation chosen by `orient` is `1` or `-1`, so it is admissible.
Used by `lemmaC_step` and by `hσ` in `theoremA`. -/
lemma orient_pm (A : Algo Col) (φ : ℕ) (lo hi : ℤ) (c : Config ℤ Col k) (r : Fin k) :
    orient A φ lo hi c r = 1 ∨ orient A φ lo hi c r = -1 := by
  unfold orient; split_ifs <;> simp

/-- If no robot is on node `y` of the line, the multiset of colours there is empty.
Used by `view_symm` and `CrashTerminatingColours`. -/
lemma occ_empty {c : Config ℤ Col k} {y : ℤ} (h : ∀ i, (c i).1 ≠ y) : occ c y = 0 := by
  unfold occ
  rw [Finset.filter_false_of_mem (fun i _ => h i)]
  rfl

/-- A robot that sees no other robot has a symmetric view, whatever its colour. -/
lemma view_symm {c : Config ℤ Col k} {r : Fin k}
    (hfar : ∀ i, i ≠ r → φ < ((c i).1 - (c r).1).natAbs) :
    view φ c r 1 = view φ c r (-1) := by
  funext j
  unfold view
  split_ifs with hj
  · rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · simp only [Int.cast_id]
      rw [occ_empty, occ_empty]
      · intro i hi
        by_cases hir : i = r
        · subst hir; omega
        · have := hfar i hir; rw [hi] at this; omega
      · intro i hi
        by_cases hir : i = r
        · subst hir; omega
        · have := hfar i hir; rw [hi] at this; omega
  · rfl

/-- **Lemma C, one round.** Let `[lo, hi]` be an interval at distance at most `φ + 1` from
robot `r`, and suppose that `r` sees no robot whenever it is at distance `φ + 1` (for instance
because the other robots it might see lie in `[lo, hi]`). Under the rule `orient`, `r` is again
at distance at most `φ + 1` after one round. -/
lemma lemmaC_step (A : Algo Col) (φ : ℕ) {c : Config ℤ Col k} {r : Fin k} {lo hi : ℤ}
    (hlh : lo ≤ hi) (hδ : dist lo hi (c r).1 ≤ φ + 1)
    (hfar : φ + 1 ≤ dist lo hi (c r).1 → ∀ i, i ≠ r → φ < ((c i).1 - (c r).1).natAbs) :
    dist lo hi (act A φ c r (orient A φ lo hi c r)).1 ≤ φ + 1 := by
  by_cases hd : dist lo hi (c r).1 ≤ φ
  · -- one step changes the distance by at most one
    have hm := move_cases (c r).1 _ (orient_pm A φ lo hi c r)
      (A (c r).2 (view φ c r (orient A φ lo hi c r))).2
    unfold act
    unfold dist at *
    rcases hm with h | h | h <;> rw [h] <;> omega
  · -- the robot is alone: its view is symmetric and the adversary sends it inwards
    have hsym := view_symm (hfar (by omega))
    have key : dist lo hi (act A φ c r (orient A φ lo hi c r)).1 =
        min (dist lo hi (act A φ c r 1).1) (dist lo hi (act A φ c r (-1)).1) := by
      unfold orient
      split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (le_of_lt (not_le.mp h))).symm
    rw [key]
    unfold act
    rw [hsym]
    generalize A (c r).2 (view φ c r (-1)) = o
    obtain ⟨col, a⟩ := o
    cases a <;> simp only [move, Int.cast_id] <;> unfold dist at * <;> omega

/-! ## Step 3: a gap -/

/-- **The gap.** If two robots are more than `(g - 1) (k - 1)` apart, then some robot `a` has no
robot strictly between `p a` and `p a + g`, and some robot at or beyond `p a + g`. -/
lemma exists_gap (p : Fin k → ℤ) (g : ℤ) (hg : 1 ≤ g) {i₀ j₀ : Fin k}
    (h : (g - 1) * ((k : ℤ) - 1) < p j₀ - p i₀) :
    ∃ a, (∀ i, p i ≤ p a ∨ p a + g ≤ p i) ∧ p a + g ≤ p j₀ := by
  by_contra hno
  push Not at hno
  let S := Finset.univ.image p
  have claim : ∀ m : ℕ, ∀ a, (S.filter fun y => p a < y).card ≤ m →
      p j₀ - p a ≤ (g - 1) * m := by
    intro m
    induction m with
    | zero =>
      intro a ha
      have : p j₀ ≤ p a := by
        by_contra hlt
        push Not at hlt
        have hmem : p j₀ ∈ S.filter fun y => p a < y := by simp [S, hlt]
        rw [Finset.card_eq_zero.mp (Nat.le_zero.mp ha)] at hmem
        simp at hmem
      simp; linarith
    | succ m ih =>
      intro a ha
      by_cases hlt : p j₀ ≤ p a
      · have : (0 : ℤ) ≤ (g - 1) * ((m + 1 : ℕ) : ℤ) := by positivity
        linarith
      · push Not at hlt
        obtain ⟨i, hi1, hi2⟩ : ∃ i, p a < p i ∧ p i < p a + g := by
          by_contra hc
          push Not at hc
          have h1 := hno a (fun i => by
            by_cases h1 : p i ≤ p a
            · exact Or.inl h1
            · exact Or.inr (hc i (by push Not at h1; exact h1)))
          linarith [hc j₀ hlt]
        have hsub : (S.filter fun y => p i < y) ⊂ S.filter fun y => p a < y := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨p i, by simp [S, hi1], by simp⟩
          · intro y
            simp only [Finset.mem_filter]
            exact fun ⟨hy, hiy⟩ => ⟨hy, by linarith⟩
        have := ih i (by have := Finset.card_lt_card hsub; omega)
        have e : (g - 1) * ((m + 1 : ℕ) : ℤ) = (g - 1) * (m : ℤ) + (g - 1) := by push_cast; ring
        rw [e]; linarith
  have hcard : (S.filter fun y => p i₀ < y).card ≤ k - 1 := by
    have h1 : (S.filter fun y => p i₀ < y) ⊂ S := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨p i₀, by simp [S], by simp⟩
    have h2 := Finset.card_lt_card h1
    have h3 : S.card ≤ k := by
      calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
    omega
  have := claim (k - 1) i₀ hcard
  have hk : 1 ≤ k := by have := i₀.isLt; omega
  have e : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by push_cast [Nat.cast_sub hk]; ring
  rw [e] at this
  linarith

/-! ## Theorem A -/

/-- Crash-tolerant terminating exploration on the ring of `n` nodes from the pattern `P`, in a
weak form: every fault-free execution terminates, and every execution with at most `f` crashes
(all at one time `T`) visits every node. -/
def Solves (A : Algo Col) (φ f n : ℕ) (P : Config ℤ Col (f + 2)) : Prop :=
  (∀ e : Execution A φ (∅ : Finset (Fin (f + 2))) 0 (castC n P), Terminates e) ∧
  ∀ C : Finset (Fin (f + 2)), C.card ≤ f → ∀ T, ∀ e : Execution A φ C T (castC n P), Visits e

/-- **Theorem A.** Fix `f`, the visibility `φ`, any type of colours, an algorithm `A` for
`f + 2` robots and an initial pattern `P` on the line. There are a time `T` and a size `N₀`
such that on every ring of `n ≥ N₀` nodes, either some fault-free execution from `P` is not a
terminating exploration, or some execution in which at most `f` robots crash, all at time `T`,
never visits some node. -/
theorem theoremA (f φ : ℕ) (A : Algo Col) (P : Config ℤ Col (f + 2)) :
    ∃ T N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∃ e : Execution A φ (∅ : Finset (Fin (f + 2))) 0 (castC n P),
          ¬ TerminatingExploration e) ∨
      (∃ C : Finset (Fin (f + 2)), C.card ≤ f ∧
        ∃ e : Execution A φ C T (castC n P), ∃ x : ZMod n, ∀ t i, (e.conf t i).1 ≠ x) := by
  -- Step 1: the line execution `L`, every orientation `+1`
  let σ₁ : ℕ → Config ℤ Col (f + 2) → Fin (f + 2) → ℤ := fun _ _ _ => 1
  have hσ₁ : ∀ t c i, σ₁ t c i = 1 ∨ σ₁ t c i = -1 := fun _ _ _ => Or.inl rfl
  let L := runL A φ ∅ 0 σ₁ P
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i, (P i).1.natAbs ≤ B :=
    ⟨∑ i, (P i).1.natAbs, fun i => Finset.single_le_sum (f := fun i => (P i).1.natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  have hL : ∀ t i, (L t i).1.natAbs ≤ B + t := fun t i => by
    have h1 : ((L t i).1 - (P i).1).natAbs ≤ t := runL_speed A φ ∅ 0 hσ₁ P t i
    have := hB i; omega
  by_cases hbd : ∃ D : ℕ, ∀ t i j, (L t i).1 - (L t j).1 ≤ D
  · -- Step 2: if the diameter of `L` stays bounded, the fault-free execution fails
    obtain ⟨D, hD⟩ := hbd
    have hw : ∀ n, D + φ < n → ∀ t i j, (L t i).1 - (L t j).1 + φ < n := fun n hn t i j => by
      have := hD t i j; omega
    by_cases hfr : ∃ t₀, ∀ t ≥ t₀, L t = L t₀
    · -- `L` stops at `t₀`: it visits too few nodes
      obtain ⟨t₀, ht₀⟩ := hfr
      refine ⟨0, D + φ + 2 * B + 2 * t₀ + 2, fun n hn => Or.inl
        ⟨toRing n A φ ∅ 0 σ₁ P hσ₁ (hw n (by omega)), ?_⟩⟩
      rintro ⟨hvis, -⟩
      obtain ⟨x, hx⟩ := exists_unvisited (n := n) (W := B + t₀) (by omega)
        (fun t i => (L t i).1) (fun t i => by
          by_cases ht : t ≤ t₀
          · have := hL t i; omega
          · show (L t i).1.natAbs ≤ B + t₀
            rw [ht₀ t (by omega)]; exact hL t₀ i)
      obtain ⟨t, i, hti⟩ := hvis x
      exact hx t i hti
    · -- `L` never stops: neither does the ring execution
      refine ⟨0, D + φ + 3, fun n hn => Or.inl
        ⟨toRing n A φ ∅ 0 σ₁ P hσ₁ (hw n (by omega)), ?_⟩⟩
      rintro ⟨-, t₀, ht₀⟩
      apply hfr ⟨t₀, fun t ht => ?_⟩
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t ht ih =>
        rw [← ih]
        funext i
        have e := congrFun ((ht₀ (t + 1) (by omega)).trans (ht₀ t ht).symm) i
        change castC n (L (t + 1)) i = castC n (L t) i at e
        simp only [castC, Prod.mk.injEq] at e
        have hc : ((L (t + 1) i).1 - (L t i).1).natAbs ≤ 1 := runL_close A φ ∅ 0 hσ₁ P t i
        exact Prod.ext ((cast_eq_iff (by omega)).mp e.1) e.2
  · -- Step 3: a time `T` with two robots more than `(g - 1) (k - 1)` apart, `g = 3 φ + 3`
    push Not at hbd
    obtain ⟨T, i₀, j₀, hT⟩ := hbd ((3 * φ + 2) * (f + 1))
    have e : ((3 * (φ : ℤ) + 3) - 1) * (((f + 2 : ℕ) : ℤ) - 1) =
        (((3 * φ + 2) * (f + 1) : ℕ) : ℤ) := by push_cast; ring
    obtain ⟨a, hgap, hab⟩ := exists_gap (fun i => (L T i).1) (3 * (φ : ℤ) + 3) (by omega)
      (i₀ := j₀) (j₀ := i₀) (by rw [e]; exact hT)
    obtain ⟨x, hx⟩ : ∃ x, x = (L T a).1 := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : ℕ, W = B + T := ⟨_, rfl⟩
    have hLT : ∀ i, -(W : ℤ) ≤ (L T i).1 ∧ (L T i).1 ≤ W := fun i => by
      have := hL T i; omega
    have hne : a ≠ i₀ := by intro h; rw [h] at hab; omega
    -- Step 4: crash every robot but `a` (left of the gap) and `i₀` (right of it), at time `T`
    let C : Finset (Fin (f + 2)) := Finset.univ \ {a, i₀}
    have hC : C.card ≤ f := by
      simp only [C]
      rw [Finset.card_univ_sdiff, Fintype.card_fin, Finset.card_pair hne]
      omega
    have memC : ∀ i, i ∈ C ↔ i ≠ a ∧ i ≠ i₀ := by simp [C]
    -- Step 5: the adversary confines `a` near `[-W, x]` and `i₀` near `[x + g, W]` (Lemma C)
    let σ : ℕ → Config ℤ Col (f + 2) → Fin (f + 2) → ℤ := fun t c i =>
      if t < T then 1 else if i = a then orient A φ (-(W : ℤ)) x c a
      else if i = i₀ then orient A φ (x + (3 * φ + 3)) W c i₀ else 1
    have hσ : ∀ t c i, σ t c i = 1 ∨ σ t c i = -1 := by
      intro t c i
      simp only [σ]
      split_ifs
      · exact Or.inl rfl
      · exact orient_pm _ _ _ _ _ _
      · exact orient_pm _ _ _ _ _ _
      · exact Or.inl rfl
    let R := runL A φ C T σ P
    have hRs : ∀ t i, R (t + 1) i =
        if i ∈ C ∧ T ≤ t then R t i else act A φ (R t) i (σ t (R t) i) := fun _ _ => rfl
    have hLs : ∀ t i, L (t + 1) i = act A φ (L t) i 1 := fun t i => by
      show stepL A φ ∅ 0 σ₁ t (L t) i = _
      simp [stepL, σ₁]
    -- up to time `T` the execution is the line execution
    have hRL : ∀ t ≤ T, R t = L t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        funext i
        rw [hRs, hLs, ih (by omega)]
        have h1 : ¬ (i ∈ C ∧ T ≤ t) := fun h => by omega
        have h2 : σ t (L t) i = 1 := by simp [σ, show t < T by omega]
        simp only [h1, h2, ite_false]
    have hRT : R T = L T := hRL T le_rfl
    -- the joint induction
    have inv : ∀ t, T ≤ t → (∀ i ∈ C, R t i = R T i) ∧
        dist (-(W : ℤ)) x (R t a).1 ≤ φ + 1 ∧
        dist (x + (3 * φ + 3)) W (R t i₀).1 ≤ φ + 1 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        refine ⟨fun i _ => rfl, ?_, ?_⟩ <;> rw [hRT] <;> unfold dist
        · have := hLT a; omega
        · have := hLT i₀; omega
      | succ t ht ih =>
        obtain ⟨hCi, ha, hb⟩ := ih
        have hcr : ∀ i, i ≠ a → i ≠ i₀ → R t i = L T i := fun i h1 h2 => by
          rw [hCi i ((memC i).2 ⟨h1, h2⟩), hRT]
        refine ⟨fun i hi => ?_, ?_, ?_⟩
        · rw [hRs]; simp [hi, ht, hCi i hi]
        · have hσa : σ t (R t) a = orient A φ (-(W : ℤ)) x (R t) a := by
            simp [σ, show ¬ t < T by omega]
          have hna : ¬ (a ∈ C ∧ T ≤ t) := fun h => ((memC a).1 h.1).1 rfl
          rw [hRs]; simp only [hna, ite_false, hσa]
          apply lemmaC_step A φ (by have := hLT a; omega) ha
          intro hfar i hi
          by_cases hib : i = i₀
          · subst hib; unfold dist at ha hb hfar; omega
          · rw [hcr i hi hib]
            have := hgap i; have := hLT i
            unfold dist at ha hfar; omega
        · have hσb : σ t (R t) i₀ = orient A φ (x + (3 * φ + 3)) W (R t) i₀ := by
            simp [σ, show ¬ t < T by omega, Ne.symm hne]
          have hnb : ¬ (i₀ ∈ C ∧ T ≤ t) := fun h => ((memC i₀).1 h.1).2 rfl
          rw [hRs]; simp only [hnb, ite_false, hσb]
          apply lemmaC_step A φ (by have := hLT i₀; omega) hb
          intro hfar i hi
          by_cases hia : i = a
          · subst hia; unfold dist at ha hb hfar; omega
          · rw [hcr i hia hi]
            have := hgap i; have := hLT i
            unfold dist at hb hfar; omega
    -- every robot stays within `W + φ + 1` of `0`
    have hwin : ∀ t i, (R t i).1.natAbs ≤ W + φ + 1 := by
      intro t i
      by_cases ht : t ≤ T
      · rw [hRL t ht]; have := hL t i; omega
      · obtain ⟨hCi, ha, hb⟩ := inv t (by omega)
        by_cases hia : i = a
        · subst hia; have := hLT i; unfold dist at ha; omega
        · by_cases hib : i = i₀
          · subst hib; have := hLT a; unfold dist at hb; omega
          · rw [hCi i ((memC i).2 ⟨hia, hib⟩), hRT]; have := hLT i; omega
    -- the same bound, two-sided, in the form `toRing` asks for it
    have hwin2 : ∀ t i, -(W + φ + 1) ≤ (runL A φ C T σ P t i).1 ∧
        (runL A φ C T σ P t i).1 ≤ W + φ + 1 := by
      intro t i
      have h : (runL A φ C T σ P t i).1.natAbs ≤ W + φ + 1 := hwin t i
      omega
    -- Fact 1 and Step 6: the ring execution, and an unvisited node
    refine ⟨T, 2 * W + 3 * φ + 4, fun n hn => Or.inr ⟨C, hC, toRing n A φ C T σ P hσ
      (fun t i j => by
        have h1 := hwin2 t i
        have h2 := hwin2 t j
        omega), ?_⟩⟩
    obtain ⟨y, hy⟩ := exists_unvisited (n := n) (W := W + φ + 1) (by omega)
      (fun t i => (R t i).1) hwin
    exact ⟨y, fun t i => hy t i⟩

/-- **Corollary.** No algorithm for `f + 2` robots solves crash-tolerant terminating exploration
from a fixed pattern on all large rings, whatever the visibility and the colours. -/
theorem not_solves (f φ : ℕ) (A : Algo Col) (P : Config ℤ Col (f + 2)) :
    ¬ ∃ n₀, ∀ n, n₀ ≤ n → Solves A φ f n P := by
  rintro ⟨n₀, h⟩
  obtain ⟨T, N₀, hN⟩ := theoremA f φ A P
  have hs := h (max n₀ N₀) (le_max_left _ _)
  rcases hN (max n₀ N₀) (le_max_right _ _) with ⟨e, he⟩ | ⟨C, hC, e, x, hx⟩
  · exact he ⟨hs.2 ∅ (by simp) 0 e, hs.1 e⟩
  · obtain ⟨t, i, hti⟩ := hs.2 C hC T e x
    exact hx t i hti

end MobilityMatters.Theorems.RingCrashTerminating

#print axioms MobilityMatters.Theorems.RingCrashTerminating.theoremA
#print axioms MobilityMatters.Theorems.RingCrashTerminating.not_solves
