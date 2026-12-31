module

public import MobilityMatters.Theorems.RingCrashTerminating

@[expose] public section

/-!
# Crash-tolerant terminating ring exploration: how many colours do the `f + 3` robots need?

This file formalises part of the main theorem of the report
`proof/crash-terminating-colours.md` (*Crash-tolerant terminating ring exploration: how many
colours do the `f + 3` robots need?*), that is

> **Theorem C.** Let `f ≥ 0`, `κ ≥ 1`, `k = f + 3`.  Fix an algorithm `A` with `k` robots that
> uses at most `κ` colours, started from a fixed pattern `P`, and suppose `A` is meant to solve
> crash-tolerant **terminating** exploration under FSYNC with `φ = 1` on every ring with
> `n ≥ n₀`.  If `2 κ + 1 ≤ f + 3`, then there is `N₀` such that on every ring with `n ≥ N₀`
> some node is never visited (or the robots never stop).

The setting is the survey's *Rings, FSYNC, perpetual and terminating, up to `f` crashes*:

* an anonymous, unoriented ring of `n` nodes; `k` identical robots with lights of `κ` colours;
* visibility `φ`: a robot sees the nodes at distance at most `φ`, with multiplicity detection;
* at most `f` robots crash; a crashed robot never moves again, keeps its colour, and looks
  exactly like a correct robot;
* the algorithm chooses the initial positions and colours (a fixed pattern `P`);
* **terminating exploration** means that every node is visited and that from some time on no
  correct robot moves or changes colour.

## Linkage (audit task 327)

Class (c): partial results in its own model (the model of `RingCrashTerminating.lean`), with
no bridge to a generated row and no catalogue record linked. Its only user is
`crash_terminating_colours_ingredient` (`Survey/ExplorationLuminous/Proofs/Library.lean`),
which restates `pigeonhole_side`; `Survey/ExplorationLuminous/Proofs.lean` imports the file.
What is missing: Theorem C itself, the depth induction and Lemma E(ii) are NOT formalised (see
the table below), and nothing is stated over the generated model.

## The model

The model is the one of `MobilityMatters/Theorems/RingCrashTerminating.lean`, which is imported
and reused unchanged: `Config`, `Algo`, `occ`, `view`, `move`, `act`, `Execution`, `Visits`,
`Terminates`, `TerminatingExploration`, `castC`, `runL`, `toRing`, `exists_gap`,
`exists_unvisited`, `dist`, `orient` and `lemmaC_step` are used as they are.  On top of them
this file adds

* `ReflectConsistent`, the *reflection consistency* of the report's §1: the algorithm's table is
  indexed by the views **up to reflection**, so that a robot seeing a view `v` and a robot seeing
  the mirror `v*` get the same new colour and mirror-image movements.  This is the convention of
  [Ooshita2022Ring] that the report assumes; it is what makes the movement of a robot
  independent of the frame in which the adversary shows it the view (`act_pos_frame_indep`);
* `dep`, the **depth** of a node with respect to an arc: its distance to the nearer end of the
  arc plus one (so the ends of the arc have depth 1), and `0` outside the arc.  This is the
  report's depth (the distance to the nearest node *outside* the arc);
* `Solves3`, the notion of solving crash-tolerant terminating exploration with `f + 3` robots.

## The proof, in outline

1. **The depth calculus** (`dep` and its lemmas): the depth of a node, the fact that a node of
   depth at least two has both neighbours inside the arc (`dep_ge_two`), so its view of radius
   one shows no robot outside the arc, the shape of the depth profile along the arc
   (`dep_shape_left`, `dep_shape_right`, `dep_shape_flat`, which are the three cases the report's
   analysis of the deep views is built on), and the fact that one of the two neighbours of a node
   is exactly one step shallower (`dep_min_neighbours`), which is the adversary's rule.
2. **The reflection consistency** (`act_pos_frame_indep`, `act_pos_frame`): the node a robot moves
   to does not depend on the frame in which the adversary shows it the view.
3. **The behaviour of a pair** (`pair_occupancy`, `pair_behaviour`): two adjacent robots of the
   same colour, which see nothing but one another, either both stay, or swap places, or separate
   by two nodes.  This is the report's Lemma E(i).
4. **Depth arithmetic for the deep adjacent case** (`separate_right`): if the depth invariant (J)
   holds for two adjacent nodes `v`, `v + 1` of depth at least two, it holds for `v - 1`, `v + 2`.
   This is the arithmetic part of items 1 to 4 of the report's analysis; the lemma mentions no
   robot or colour, and the step "the pair separates to `v - 1`, `v + 2`" is not derived from
   `pair_behaviour`.
5. **The pigeonhole** (`pigeonhole_in`, `pigeonhole_side`): if `2 κ + 1 ≤ k` robots are split into
   two sides, one side carries two robots of the *same* colour.  This is the report's Step 4.

## What is *not* formalised here

* The **assembly** of the depth lemma: the induction over the rounds that combines the three
  items above into "the invariant (J) holds at all times".  Only the depth arithmetic of one
  round is formalised (`separate_right`); its link to the robots' moves and the induction have not
  been carried out.
* **Theorem C** itself: the adversary's construction (Steps 1–6 of the report), the counting, and the
  conclusion `2 κ + 1 > f + 3`.
* **Proposition D** of the report (the residue for `f = 1`).

There is also a subtlety in the report's Lemma D that the formalisation makes explicit: the two
robots of the pair must keep the *same colour* throughout the execution, otherwise they may
travel together as a differently coloured pair would (this is the report's Lemma E(ii), and it is
the reason why the report's Theorem C cannot be obtained from Lemma D verbatim).

## Correspondence

| human proof (report `proof/crash-terminating-colours.md`) | Lean declaration | status |
|---|---|---|
| §1, the model: ring, robots with lights, crashes, FSYNC, terminating exploration | the model of `RingCrashTerminating.lean`, reused | proved |
| §1, the model: the algorithm's table is indexed by the views up to reflection | `mview`, `mact`, `ReflectConsistent`, `act_pos_frame_indep`, `act_pos_frame` | proved |
| §1, the model: `Solves` for `f + 3` robots | `Solves3` | defined |
| §1, the model: the adversary resolves a symmetric view | `act_pos_frame_indep`, `dep_min_neighbours` | proved |
| §3.1, Lemma C: a lone robot can be confined | `lemmaC_step` of `RingCrashTerminating.lean`, reused | proved |
| §3.2, Lemma D: the depth of a node, and its shape along the arc | `dep`, `dep_ge_two`, `dep_le_four`, `dep_shape_left`, `dep_shape_right`, `dep_shape_flat` | proved |
| §3.2, Lemma D: the depth invariant (J) | `DepthInv` (definition), `depthInv_comm` | defined; symmetry proved |
| §3.2, Lemma D: items 1 to 4, the analysis of the deep adjacent case | `separate_right` (depth arithmetic only: (J) at `v`, `v + 1`, both of depth `≥ 2`, gives (J) at `v - 1`, `v + 2`) | arithmetic step proved; the link to the robots (that a same-coloured pair is moved to `v - 1`, `v + 2`, from `pair_behaviour`) and the case analysis of the views: not formalised |
| §3.2, Lemma D: the induction over the rounds | — | not formalised |
| §3.3, Lemma E(i): two same-coloured robots behave alike | `pair_occupancy`, `pair_behaviour` | proved |
| §3.3, Lemma E(ii): a differently coloured pair may travel | — | not formalised |
| §4.1, Step 4: the pigeonhole on the two sides of the gap | `pigeonhole_in`, `pigeonhole_side` | proved |
| §4.1, Steps 1–3: the line execution, the unbounded diameter, the long gap | `toRing`, `exists_gap` of `RingCrashTerminating.lean`, reused | proved |
| §4.1, Step 5: the joint invariant `(H1)`, `(H2)`, `(H3)` | — | not formalised |
| §4.1, Step 6: the counting | `exists_unvisited` of `RingCrashTerminating.lean`, reused | proved |
| §4, Theorem C | — | not formalised |
| §5, Proposition D: the residue for `f = 1` | — | not formalised |
-/

namespace MobilityMatters.Theorems.CrashTerminatingColours

open MobilityMatters.Theorems.RingOblivious (Act)
open MobilityMatters.Theorems.RingCrashTerminating

universe u

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ}

/-! ## The model -/

/-- The **mirror of a view**: the view a robot sees in the frame opposite to the one in which it
sees `v`.  Offsets are exchanged, so `mview v j = v (-j)`. -/
def mview {Col : Type u} (v : ℤ → Multiset Col) : ℤ → Multiset Col := fun j => v (-j)

/-- The **mirror of a movement**: "go to the first neighbour" and "go to the second neighbour" are
exchanged, and "stay" is kept. -/
def mact : Act → Act
  | .stay => .stay
  | .fst => .snd
  | .snd => .fst

/-- **Reflection consistency.**  The algorithm's table is indexed by the views *up to reflection*:
a robot that sees the view `v` and a robot that sees the mirror `v*` of the same view get the
same new colour and mirror-image movements.

This is the convention of [Ooshita2022Ring] that the report assumes (its §1: "the algorithm is a
deterministic table indexed by views up to reflection … a robot whose actual view is the mirror of
a guard obeys the mirrored movement").  It is what makes the *absolute* movement of a robot
independent of the frame in which the adversary shows it its view, and hence what makes the
report's Lemma E(i) (two robots of the same colour behave alike) true. -/
def ReflectConsistent {Col : Type u} (A : Algo Col) : Prop :=
  ∀ (col : Col) (v : ℤ → Multiset Col),
    (A col v).1 = (A col (mview v)).1 ∧ mact (A col v).2 = (A col (mview v)).2

/-- **Crash-tolerant terminating exploration on the ring of `n` nodes from the pattern `P`, with
`f + 3` robots**: every fault-free execution terminates, and every execution in which at most
`f` robots crash (all at one time `T`) visits every node.  This is the report's `Solves`, for
`f + 3` robots instead of `f + 2`. -/
def Solves3 {Col : Type u} (A : Algo Col) (φ f n : ℕ) (P : Config ℤ Col (f + 3)) : Prop :=
  (∀ e : Execution A φ (∅ : Finset (Fin (f + 3))) 0 (castC n P), Terminates e) ∧
  ∀ C : Finset (Fin (f + 3)), C.card ≤ f → ∀ T, ∀ e : Execution A φ C T (castC n P), Visits e

/-! ## The depth of a node with respect to an arc -/

/-- The **inner distance** of the node `v` to the arc `[lo, hi]`: the distance to the nearer end
of the arc, negative if `v` lies outside the arc. -/
def inner (lo hi v : ℤ) : ℤ := min (v - lo) (hi - v)

/-- The **depth** of the node `v` with respect to the arc `[lo, hi]`: its distance to the nearer
end of the arc plus one (so that the ends of the arc have depth `1` and the middle of an arc of
`9` nodes has depth `5`), and `0` if `v` lies outside the arc.

This is the report's depth (the distance to the nearest node *outside* the arc), §3.2 of
`proof/crash-terminating-colours.md` and §"Proof" of `proof/crash-colours.md`. -/
def dep (lo hi v : ℤ) : ℤ := max (inner lo hi v + 1) 0

/-- The depth of a node inside the arc: the distance to the nearer end, plus one. -/
lemma dep_inside {lo hi v : ℤ} (h1 : lo ≤ v) (h2 : v ≤ hi) :
    dep lo hi v = min (v - lo) (hi - v) + 1 := by
  have h : 0 ≤ min (v - lo) (hi - v) := by omega
  rw [dep, inner, max_eq_left (by omega)]

/-- The depth of a node outside the arc is `0`. -/
lemma dep_outside {lo hi v : ℤ} (h : v < lo ∨ hi < v) : dep lo hi v = 0 := by
  rcases h with h | h
  · rw [dep, inner, min_def]
    split_ifs with h1
    · rw [max_eq_right (by omega)]
    · rw [max_eq_right (by omega)]
  · rw [dep, inner, min_def]
    split_ifs with h1
    · rw [max_eq_right (by omega)]
    · rw [max_eq_right (by omega)]

/-- The first end of the arc has depth `1`. -/
lemma dep_lo {lo hi : ℤ} (h : lo ≤ hi) : dep lo hi lo = 1 := by
  rw [dep_inside (by omega) h, min_eq_left (by omega)]
  omega

/-- The second end of the arc has depth `1`. -/
lemma dep_hi {lo hi : ℤ} (h : lo ≤ hi) : dep lo hi hi = 1 := by
  rw [dep_inside h (by omega), min_eq_right (by omega)]
  omega

/-- The depth is not a computable function (it involves a `min` and a `max` on the integers), so
the comparisons between depths are decided classically.  Without this, the kernel would try to
evaluate `dep` whenever it looks for a decidable instance, which is both slow and, for the
`Int` order, unsuccessful. -/
noncomputable local instance depthLeDecidable (lo hi v n : ℤ) : Decidable (dep lo hi v ≤ n) :=
  Classical.propDecidable _

/-- Likewise for the equalities between depths. -/
noncomputable local instance depthEqDecidable (lo hi v n : ℤ) : Decidable (dep lo hi v = n) :=
  Classical.propDecidable _

/-- A node has depth at least `1` exactly when it lies in the arc. -/
lemma dep_ge_one {lo hi v : ℤ} : 1 ≤ dep lo hi v ↔ lo ≤ v ∧ v ≤ hi := by
  constructor
  · intro h
    rw [dep] at h
    have h2 : 1 ≤ inner lo hi v + 1 := by
      rcases le_max_iff.mp h with h2 | h2
      · exact h2
      · omega
    have h3 : 0 ≤ inner lo hi v := by omega
    rw [inner, min_def] at h3
    split_ifs at h3 with h4 <;> omega
  · rintro ⟨h1, h2⟩
    have h3 : 0 ≤ inner lo hi v := by
      rw [inner, min_def]; split_ifs <;> omega
    rw [dep, max_eq_left (by omega)]
    omega

/-- A node has depth at least `2` exactly when it lies strictly inside the arc
(`lo + 1 ≤ v ≤ hi - 1`).  Such a node sees no robot outside the arc. -/
lemma dep_ge_two {lo hi v : ℤ} : 2 ≤ dep lo hi v ↔ lo + 1 ≤ v ∧ v ≤ hi - 1 := by
  constructor
  · intro h
    rw [dep] at h
    have h2 : 2 ≤ inner lo hi v + 1 := by
      rcases le_max_iff.mp h with h2 | h2
      · exact h2
      · omega
    have h3 : 1 ≤ inner lo hi v := by omega
    rw [inner, min_def] at h3
    split_ifs at h3 with h4 <;> omega
  · rintro ⟨h1, h2⟩
    have h3 : 1 ≤ inner lo hi v := by
      rw [inner, min_def]; split_ifs <;> omega
    rw [dep, max_eq_left (by omega)]
    omega

/-- A node has depth at most `4` exactly when it is not in the middle of the arc.
No user yet: it is kept as the formalisation of the bound `≤ 4` of the invariant (J) cited in the
correspondence table (§3.2, Lemma D), for the induction over the rounds that is not formalised. -/
lemma dep_le_four {lo hi v : ℤ} : dep lo hi v ≤ 4 ↔ ¬ (lo + 4 ≤ v ∧ v ≤ hi - 4) := by
  constructor
  · intro h h2
    rcases h2 with ⟨h1, h3⟩
    rw [dep] at h
    have h5 : 4 ≤ min (v - lo) (hi - v) := by omega
    have h5' : 4 ≤ inner lo hi v := by rw [inner]; exact h5
    have h6 : inner lo hi v + 1 ≤ max (inner lo hi v + 1) 0 := le_max_left _ _
    omega
  · intro h
    by_cases hc : lo ≤ v ∧ v ≤ hi
    · rw [dep_inside hc.1 hc.2]
      rw [min_def]
      split_ifs with h4 <;> omega
    · rw [dep_outside (by omega)]; omega

/-- In the left half of the arc, the depth of `v` is its distance to the left end, plus one. -/
lemma dep_left_half {lo hi v : ℤ} (h1 : lo ≤ v) (h2 : v - lo ≤ hi - v) :
    dep lo hi v = v - lo + 1 := by
  rw [dep_inside h1 (by omega), min_eq_left h2]

/-- In the right half of the arc, the depth of `v` is its distance to the right end, plus one. -/
lemma dep_right_half {lo hi v : ℤ} (h1 : v ≤ hi) (h2 : hi - v ≤ v - lo) :
    dep lo hi v = hi - v + 1 := by
  rw [dep_inside (by omega) h1, min_eq_right h2]

/-- The inner distance changes by at most one when a robot moves one step. -/
lemma inner_step (lo hi v : ℤ) :
    inner lo hi (v + 1) ≤ inner lo hi v + 1 ∧ inner lo hi v ≤ inner lo hi (v + 1) + 1 := by
  have h1 : min (v + 1 - lo) (hi - (v + 1)) ≤ min (v - lo) (hi - v) + 1 := by
    rw [min_def, min_def]
    split_ifs <;> omega
  have h2 : min (v - lo) (hi - v) ≤ min (v + 1 - lo) (hi - (v + 1)) + 1 := by
    rw [min_def, min_def]
    split_ifs <;> omega
  rw [inner, inner]
  exact ⟨h1, h2⟩

/-- The depth changes by at most one when a robot moves one step to the right. -/
lemma dep_step (lo hi v : ℤ) :
    dep lo hi (v + 1) ≤ dep lo hi v + 1 ∧ dep lo hi v ≤ dep lo hi (v + 1) + 1 := by
  have h := inner_step lo hi v
  constructor
  · rw [dep, dep]
    refine max_le ?_ ?_
    · calc inner lo hi (v + 1) + 1 ≤ inner lo hi v + 2 := by omega
      _ ≤ max (inner lo hi v + 1) 0 + 1 := by
        have := le_max_left (inner lo hi v + 1) 0
        omega
    · have := le_max_right (inner lo hi v + 1) 0
      omega
  · rw [dep, dep]
    refine max_le ?_ ?_
    · calc inner lo hi v + 1 ≤ inner lo hi (v + 1) + 2 := by omega
      _ ≤ max (inner lo hi (v + 1) + 1) 0 + 1 := by
        have := le_max_left (inner lo hi (v + 1) + 1) 0
        omega
    · have := le_max_right (inner lo hi (v + 1) + 1) 0
      omega

/-- The depth changes by at most one when a robot moves one step to the left. -/
lemma dep_step_left (lo hi v : ℤ) :
    dep lo hi (v - 1) ≤ dep lo hi v + 1 ∧ dep lo hi v ≤ dep lo hi (v - 1) + 1 := by
  have h := dep_step lo hi (v - 1)
  simp only [sub_add_cancel] at h
  exact ⟨h.2, h.1⟩

/-- The depth of the left neighbour of `v`, when `v` lies in the left half of the arc. -/
lemma dep_prev_left {lo hi v : ℤ} (h1 : lo ≤ v) (h2 : v - lo ≤ hi - v) :
    dep lo hi (v - 1) = v - lo := by
  by_cases hlo : lo ≤ v - 1
  · rw [dep_inside hlo (by omega : v - 1 ≤ hi), min_eq_left (by omega)]
    omega
  · rw [dep_outside (by omega)]
    omega

/-- For a node inside the arc, one of the two neighbours is exactly one step shallower.  This is
the fact used by the adversary's rule "a robot with a symmetric view is moved one step
shallower". -/
lemma dep_min_neighbours {lo hi v : ℤ} (h : lo ≤ v ∧ v ≤ hi) :
    min (dep lo hi (v - 1)) (dep lo hi (v + 1)) = dep lo hi v - 1 := by
  by_cases hl : v - lo ≤ hi - v
  · -- the left neighbour is the shallower one
    have hprev : dep lo hi (v - 1) = v - lo := dep_prev_left h.1 hl
    have hv : dep lo hi v = v - lo + 1 := dep_left_half h.1 hl
    have hnext : v - lo ≤ dep lo hi (v + 1) := by
      by_cases hhi : v + 1 ≤ hi
      · rw [dep_inside (by omega) hhi]
        rw [min_def]
        split_ifs <;> omega
      · rw [dep_outside (by omega)]
        omega
    rw [hprev, min_eq_left (by omega)]
    omega
  · -- the right neighbour is the shallower one
    have hnext : dep lo hi (v + 1) = hi - v := by
      by_cases hhi : v + 1 ≤ hi
      · rw [dep_inside (by omega) hhi, min_eq_right (by omega)]
        omega
      · rw [dep_outside (by omega)]
        omega
    have hv : dep lo hi v = hi - v + 1 := dep_right_half h.2 (by omega)
    have hprev : hi - v ≤ dep lo hi (v - 1) := by
      by_cases hlo : lo ≤ v - 1
      · rw [dep_inside hlo (by omega)]
        rw [min_def]
        split_ifs <;> omega
      · rw [dep_outside (by omega)]
        omega
    rw [hnext, min_eq_right (by omega)]
    omega

/-- **The shape of the depth profile, left step.**  If the depth *increases* when one steps to
the right, then one step to the left decreases it.  This is the first step of the report's
analysis of the deep views (`proof/crash-terminating-colours.md`, §3.2). -/
lemma dep_shape_left {lo hi v : ℤ} (h : lo ≤ v ∧ v ≤ hi) (h1 : v + 1 ≤ hi)
    (h' : dep lo hi (v + 1) = dep lo hi v + 1) : dep lo hi (v - 1) = dep lo hi v - 1 := by
  by_cases hl : v - lo ≤ hi - v
  · have hd : dep lo hi v = v - lo + 1 := dep_left_half h.1 hl
    have hd1 : dep lo hi (v - 1) = v - lo := dep_prev_left h.1 hl
    omega
  · have hd : dep lo hi v = hi - v + 1 := dep_right_half h.2 (by omega)
    have hd1 : dep lo hi (v + 1) ≤ hi - v := by
      rw [dep_inside (by omega) h1, min_eq_right (by omega)]
      omega
    omega

/-- **The shape of the depth profile, right step.**  If the depth *decreases* when one steps to
the right, then two steps to the right decrease it by two.  This is the second step of the
report's analysis of the deep views. -/
lemma dep_shape_right {lo hi v : ℤ} (h : lo ≤ v ∧ v ≤ hi) (h1 : v + 1 ≤ hi)
    (h' : dep lo hi (v + 1) = dep lo hi v - 1) : dep lo hi (v + 2) = dep lo hi v - 2 := by
  by_cases hl : v - lo ≤ hi - v
  · have hd : dep lo hi v = v - lo + 1 := dep_left_half h.1 hl
    have key : hi - v = v - lo := by
      rw [dep_inside (by omega) h1] at h'
      rw [min_def] at h'
      split_ifs at h' with hx
      · omega
      · omega
    by_cases hhi : v + 2 ≤ hi
    · rw [dep_inside (by omega) hhi, min_eq_right (by omega)]
      omega
    · rw [dep_outside (by omega)]
      omega
  · have hd : dep lo hi v = hi - v + 1 := dep_right_half h.2 (by omega)
    by_cases hhi : v + 2 ≤ hi
    · rw [dep_inside (by omega) hhi, min_eq_right (by omega)]
      omega
    · rw [dep_outside (by omega)]
      omega

/-- **The shape of the depth profile, plateau.**  If the depth does not change when one steps to
the right, then one step to the left and two steps to the right both decrease it by one.  This
is the third step of the report's analysis of the deep views. -/
lemma dep_shape_flat {lo hi v : ℤ} (h : lo ≤ v ∧ v ≤ hi) (h1 : v + 1 ≤ hi)
    (h' : dep lo hi (v + 1) = dep lo hi v) :
    dep lo hi (v - 1) = dep lo hi v - 1 ∧ dep lo hi (v + 2) = dep lo hi v - 1 := by
  by_cases hl : v - lo ≤ hi - v
  · have hd : dep lo hi v = v - lo + 1 := dep_left_half h.1 hl
    have key : hi - v - 1 = v - lo := by
      rw [dep_inside (by omega) h1] at h'
      rw [min_def] at h'
      split_ifs at h' with hx
      · omega
      · omega
    have hd1 : dep lo hi (v - 1) = v - lo := dep_prev_left h.1 hl
    constructor
    · omega
    · by_cases hhi : v + 2 ≤ hi
      · rw [dep_inside (by omega) hhi, min_eq_right (by omega)]
        omega
      · rw [dep_outside (by omega)]
        omega
  · have hd : dep lo hi v = hi - v + 1 := dep_right_half h.2 (by omega)
    have hd1 : dep lo hi (v + 1) ≤ hi - v := by
      rw [dep_inside (by omega) h1, min_eq_right (by omega)]
      omega
    omega

/-! ## The model facts used by the depth lemma -/

/-- The colours on the node `x`, when `i` is the only robot on that node. -/
lemma occ_single {c : Config ℤ Col k} {i : Fin k} {x : ℤ} (h1 : (c i).1 = x)
    (h2 : ∀ j, j ≠ i → (c j).1 ≠ x) : occ c x = {(c i).2} := by
  have hfilter : (Finset.univ : Finset (Fin k)).filter fun j => (c j).1 = x = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hji
      exact h2 j hji hj
    · intro rfl
      exact h1
  show Multiset.map (fun j => (c j).2) (Finset.univ.filter fun j => (c j).1 = x).val = _
  rw [hfilter]
  simp

/-- A robot that acts moves at most one step. -/
lemma act_close {A : Algo Col} (φ : ℕ) (c : Config ℤ Col k) (i : Fin k) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) :
    -1 ≤ (act A φ c i ε).1 - (c i).1 ∧ (act A φ c i ε).1 - (c i).1 ≤ 1 := by
  unfold act
  rcases move_cases (c i).1 _ hε (A (c i).2 (view φ c i ε)).2 with h | h | h <;> rw [h] <;>
    omega

/-- **Frame independence.**  If the algorithm is reflection-consistent, the node a robot moves to
does not depend on the frame in which the adversary shows it the view.  This is what makes the
report's Lemma E(i) true: the two robots of a same-coloured pair, which see mirror images of one
another, move in mirror-image ways, and hence swap places or separate. -/
lemma act_pos_frame_indep {A : Algo Col} (hA : ReflectConsistent A) (φ : ℕ) {c : Config ℤ Col k}
    {i : Fin k} : (act A φ c i 1).1 = (act A φ c i (-1)).1 := by
  have hvm : view φ c i (-1) = mview (view φ c i 1) := by
    funext j
    simp [mview, view]
  have hc2 : mact (A (c i).2 (view φ c i 1)).2 = (A (c i).2 (mview (view φ c i 1))).2 :=
    (hA (c i).2 (view φ c i 1)).2
  unfold act
  rw [hvm, ← hc2]
  generalize hA1 : A (c i).2 (view φ c i 1) = o
  cases o with
  | mk col' a0 =>
    simp only [Prod.fst, Prod.snd] at *
    cases a0 <;> simp [mact, move] <;> omega

/-- **Frame independence, for any frame.**  The node a robot moves to is the same in the two
frames `+1` and `-1`; this is the version of `act_pos_frame_indep` used below. -/
lemma act_pos_frame {A : Algo Col} (hA : ReflectConsistent A) (φ : ℕ) {c : Config ℤ Col k}
    {i : Fin k} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (act A φ c i ε).1 = (act A φ c i 1).1 := by
  rcases hε with rfl | rfl
  · rfl
  · exact (act_pos_frame_indep hA φ).symm

/-- Two nodes of the line are at distance at least two.  The definition is a disjunction so that
unfolding it never asks the kernel to evaluate a `natAbs`. -/
def Far2 (x y : ℤ) : Prop := 2 ≤ x - y ∨ x - y ≤ -2

/-- `Far2 x y` is the same as "`x - y ≥ 2` or `x - y ≤ -2`". -/
theorem far2_iff {x y : ℤ} : Far2 x y ↔ 2 ≤ x - y ∨ x - y ≤ -2 := Iff.rfl

/-- If the two nodes are at distance at least two, their `natAbs` distance is at least two.
(This was duplicated as `natAbs_ge_two`, stated with the unfolded disjunction; that copy had no
user and was removed in hub task 689.) -/
lemma far2_natAbs {x y : ℤ} (h : Far2 x y) : 2 ≤ (x - y).natAbs := by
  cases h with
  | inl h =>
    have h1 : (0 : ℤ) ≤ x - y := by omega
    have h2 : ((x - y).natAbs : ℤ) = x - y := Int.natAbs_of_nonneg h1
    have h3 : (2 : ℤ) ≤ ((x - y).natAbs : ℤ) := by omega
    exact_mod_cast h3
  | inr h =>
    have h1 : (0 : ℤ) ≤ -(x - y) := by omega
    have h2 : ((-(x - y)).natAbs : ℤ) = -(x - y) := Int.natAbs_of_nonneg h1
    have h3 : (x - y).natAbs = (-(x - y)).natAbs := (Int.natAbs_neg (x - y)).symm
    have h4 : (2 : ℤ) ≤ ((x - y).natAbs : ℤ) := by omega
    exact_mod_cast h4

/-- Two nodes at distance at least two are different nodes. -/
lemma far2_ne {x y : ℤ} (h : Far2 x y) : x ≠ y := by
  rcases h with h' | h'
  · intro hc
    subst hc
    omega
  · intro hc
    subst hc
    omega

/-- Two nodes at distance at least two differ by more than one step. -/
lemma far2_ne_succ {x y : ℤ} (h : Far2 x y) : x ≠ y + 1 ∧ x ≠ y - 1 := by
  constructor
  · intro hc
    subst hc
    rcases h with h' | h'
    · omega
    · omega
  · intro hc
    subst hc
    rcases h with h' | h'
    · omega
    · omega

/-- The view of a robot of colour `col` that sees nobody but a robot of the same colour on its
"first" neighbour. -/
def partnerView {Col : Type u} (col : Col) : ℤ → Multiset Col :=
  fun j => if j = 0 then {col} else if j = 1 then {col} else 0

/-- **The occupancy facts of an isolated adjacent pair.**  If `b` and `c₂` are adjacent, have
the same colour, and every other robot is at distance at least two from both of them, then the
two robots are alone on their nodes and the two nodes just outside the pair are empty. -/
lemma pair_occupancy {conf : Config ℤ Col k} {b c₂ : Fin k} (hne : b ≠ c₂)
    (hv : (conf b).1 + 1 = (conf c₂).1) (hcol : (conf b).2 = (conf c₂).2)
    (hnear : ∀ i, i ≠ b → i ≠ c₂ → Far2 (conf i).1 (conf b).1 ∧ Far2 (conf i).1 (conf c₂).1) :
    occ conf (conf b).1 = {(conf b).2} ∧ occ conf (conf c₂).1 = {(conf b).2} ∧
      occ conf ((conf b).1 + (-1 : ℤ)) = 0 ∧
      occ conf ((conf c₂).1 + (-1 : ℤ)) = {(conf b).2} ∧
      occ conf ((conf c₂).1 + 1) = 0 := by
  have hoccb : occ conf (conf b).1 = {(conf b).2} := by
    refine occ_single (i := b) rfl ?_
    intro j hj
    by_cases hic : j = c₂
    · subst hic
      omega
    · obtain ⟨h1, h2⟩ := hnear j hj hic
      exact far2_ne h1
  have hoccb' : occ conf (conf c₂).1 = {(conf c₂).2} := by
    refine occ_single (i := c₂) rfl ?_
    intro j hj
    by_cases hib : j = b
    · subst hib
      omega
    · obtain ⟨h1, h2⟩ := hnear j hib hj
      exact far2_ne h2
  have hneighL : occ conf ((conf b).1 + (-1 : ℤ)) = 0 := by
    refine occ_empty ?_
    intro j hj
    by_cases hib : j = b
    · subst hib
      omega
    · by_cases hic : j = c₂
      · subst hic
        omega
      · obtain ⟨h1, h2⟩ := hnear j hib hic
        have hne : (conf j).1 ≠ (conf b).1 + (-1 : ℤ) := by
          intro hc
          have h3 : (conf j).1 = (conf b).1 - 1 := by omega
          exact (far2_ne_succ h1).2 h3
        exact hne hj
  have hneighR : occ conf ((conf c₂).1 + 1) = 0 := by
    refine occ_empty ?_
    intro j hj
    by_cases hib : j = b
    · subst hib
      omega
    · by_cases hic : j = c₂
      · subst hic
        omega
      · obtain ⟨h1, h2⟩ := hnear j hib hic
        have hne : (conf j).1 ≠ (conf c₂).1 + 1 := by
          intro hc
          have h3 : (conf j).1 = (conf c₂).1 + 1 := by omega
          exact (far2_ne_succ h2).1 h3
        exact hne hj
  have hneighL' : occ conf ((conf c₂).1 + (-1 : ℤ)) = {(conf b).2} := by
    refine occ_single (i := b) ?_ ?_
    · omega
    · intro j hj
      by_cases hib : j = b
      · subst hib
        omega
      · by_cases hic : j = c₂
        · subst hic
          omega
        · obtain ⟨h1, h2⟩ := hnear j hib hic
          have hne : (conf j).1 ≠ (conf c₂).1 + (-1 : ℤ) := by
            intro hc
            have h3 : (conf j).1 = (conf c₂).1 - 1 := by omega
            exact (far2_ne_succ h2).2 h3
          exact hne
  refine ⟨hoccb, ?_, hneighL, hneighL', hneighR⟩
  rw [hoccb', hcol]

/-- **The behaviour of an adjacent pair of the same colour.**  Suppose `b` and `c₂` are adjacent
(the second one to the right of the first), have the same colour, and neither of them sees any
robot but the other one.  Then in one round the two robots either both stay, or they swap places,
or they separate by two nodes.

This is the report's Lemma E(i) (`proof/crash-terminating-colours.md`, §3.3): "If they are
adjacent and isolated, their views are mirror images of one another; since the table is
reflection-consistent they receive mirror-image movements, so in each round they either both
stay, or they move towards each other and swap, or they move apart." -/
lemma pair_behaviour {A : Algo Col} (hA : ReflectConsistent A)
    {conf : Config ℤ Col k} {b c₂ : Fin k}
    (hcol : (conf b).2 = (conf c₂).2)
    (hv : (conf b).1 + 1 = (conf c₂).1)
    (hocc : occ conf (conf b).1 = {(conf b).2} ∧ occ conf (conf c₂).1 = {(conf b).2} ∧
      occ conf ((conf b).1 + (-1 : ℤ)) = 0 ∧
      occ conf ((conf c₂).1 + (-1 : ℤ)) = {(conf b).2} ∧
      occ conf ((conf c₂).1 + 1) = 0)
    (εb εc : ℤ) (hεb : εb = 1 ∨ εb = -1) (hεc : εc = 1 ∨ εc = -1) :
    ((act A 1 conf b εb).1 = (conf b).1 ∧ (act A 1 conf c₂ εc).1 = (conf c₂).1) ∨
    ((act A 1 conf b εb).1 = (conf c₂).1 ∧ (act A 1 conf c₂ εc).1 = (conf b).1) ∨
    ((act A 1 conf b εb).1 = (conf b).1 - 1 ∧ (act A 1 conf c₂ εc).1 = (conf c₂).1 + 1) := by
  obtain ⟨hoccb, hoccb', hneighL, hneighL', hneighR⟩ := hocc
  -- the two robots see the same view
  have hvb : view 1 conf b 1 = partnerView (conf b).2 := by
    funext j
    simp only [partnerView, view]
    by_cases hj : j = 0
    · subst hj
      simp [hoccb]
    · by_cases hj' : j = 1
      · subst hj'
        simp [hoccb', hv]
      · by_cases hj'' : j.natAbs ≤ 1
        · have hjneg : j = -1 := by omega
          subst hjneg
          simp [hneighL]
        · rw [ite_eq_right hj'', ite_eq_right hj, ite_eq_right hj']
  have hvc : view 1 conf c₂ (-1) = partnerView (conf b).2 := by
    funext j
    simp only [partnerView, view]
    by_cases hj : j = 0
    · subst hj
      simp [hoccb']
    · by_cases hj' : j = 1
      · subst hj'
        simp [hneighL']
      · by_cases hj'' : j.natAbs ≤ 1
        · have hjneg : j = -1 := by omega
          subst hjneg
          simp [hneighR]
        · rw [ite_eq_right hj'', ite_eq_right hj, ite_eq_right hj']
  -- the action of the algorithm on that view
  have hsame : A (conf b).2 (view 1 conf b 1) = A (conf b).2 (view 1 conf c₂ (-1)) := by
    rw [hvb, hvc]
  have hbpos : (act A 1 conf b 1).1 = (act A 1 conf b εb).1 :=
    (act_pos_frame hA 1 (c := conf) (i := b) hεb).symm
  have hcpos : (act A 1 conf c₂ (-1)).1 = (act A 1 conf c₂ εc).1 := by
    calc (act A 1 conf c₂ (-1)).1 = (act A 1 conf c₂ 1).1 :=
        (act_pos_frame_indep hA 1 (c := conf) (i := c₂)).symm
      _ = (act A 1 conf c₂ εc).1 :=
        (act_pos_frame hA 1 (c := conf) (i := c₂) hεc).symm
  have hbact : act A 1 conf b 1 =
      (move (conf b).1 1 (A (conf b).2 (partnerView (conf b).2)).2,
        (A (conf b).2 (partnerView (conf b).2)).1) := by
    simp [act, hvb]
  have hcact : act A 1 conf c₂ (-1) =
      (move (conf c₂).1 (-1) (A (conf b).2 (partnerView (conf b).2)).2,
        (A (conf b).2 (partnerView (conf b).2)).1) := by
    simp [act, hvc, hsame, hcol]
  rw [← hbpos, ← hcpos, hbact, hcact]
  generalize ha0 : (A (conf b).2 (partnerView (conf b).2)).2 = a0
  generalize hcol' : (A (conf b).2 (partnerView (conf b).2)).1 = col'
  cases a0 with
  | stay => exact Or.inl ⟨rfl, rfl⟩
  | fst => exact Or.inr (Or.inl ⟨by simp [move, hv], by simp only [move]; show (conf c₂).1 - 1 = (conf b).1; omega⟩)
  | snd => exact Or.inr (Or.inr ⟨by simp [move], by simp [move]⟩)

/-! ## Lemma D: the depth lemma -/

/-- The **depth invariant (J)** of the report: both robots are at depth at most `4` in the arc,
and at most one of them is at depth `3` or more.  This is the invariant of the proof of the
report's Lemma D (`proof/crash-terminating-colours.md`, §3.2). -/
def DepthInv (lo hi : ℤ) (v w : ℤ) : Prop :=
  dep lo hi v ≤ 4 ∧ dep lo hi w ≤ 4 ∧ (dep lo hi v ≤ 2 ∨ dep lo hi w ≤ 2)

/-- The depth invariant is symmetric in the two robots. -/
lemma depthInv_comm {lo hi v w : ℤ} : DepthInv lo hi v w ↔ DepthInv lo hi w v := by
  constructor <;> intro h <;> rcases h with ⟨h1, h2, h3⟩
  · refine ⟨h2, h1, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inr h3
    · exact Or.inl h3
  · refine ⟨h2, h1, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inr h3
    · exact Or.inl h3

/-- If a robot moves from `v` to a node at distance at most one, its depth increases by at most
one. -/
lemma dep_step_bound {lo hi v p : ℤ} (h : -1 ≤ p - v ∧ p - v ≤ 1) :
    dep lo hi p ≤ dep lo hi v + 1 := by
  classical
  have h' : p = v - 1 ∨ p = v ∨ p = v + 1 := by omega
  rcases h' with h' | h' | h'
  · rw [h']
    exact (dep_step_left lo hi v).1
  · rw [h']
    omega
  · rw [h']
    exact (dep_step lo hi v).1

/-- **Depth arithmetic for the deep adjacent case.**  For two adjacent nodes `v`, `v + 1` of the
arc, both at depth at least two, if the invariant (J) holds for the positions `v`, `v + 1`, then
it holds for the positions `v - 1`, `v + 2`.

This is a statement about positions and `dep` only: it mentions no robot, colour, view or
execution.  It is the arithmetic step that the report's analysis of the deep views
(`proof/crash-terminating-colours.md`, §3.2, Lemma D, items 1 to 4) needs once it is known that the
pair separates to `v - 1` and `v + 2`.  What is missing: that in this case the two robots of the
same colour are in fact moved to `v - 1` and `v + 2` (nothing links `pair_behaviour` to this
lemma), the other outcomes of `pair_behaviour` (both stay, swap), and the case analysis of the
views in items 1 to 4. -/
lemma separate_right (lo hi : ℤ) (v : ℤ)
    (hinv : DepthInv lo hi v (v + 1))
    (hv2 : 2 ≤ dep lo hi v) (hw2 : 2 ≤ dep lo hi (v + 1)) :
    DepthInv lo hi (v - 1) (v + 2) := by
  classical
  have hins : lo ≤ v ∧ v ≤ hi := by
    rcases dep_ge_two.mp hv2 with ⟨h1, h2⟩
    omega
  have hins' : lo ≤ v + 1 ∧ v + 1 ≤ hi := by
    rcases dep_ge_two.mp hw2 with ⟨h1, h2⟩
    omega
  have hins1 : lo ≤ v := hins.1
  have hins2 : v ≤ hi := hins.2
  have hv4 : dep lo hi v ≤ 4 := hinv.1
  have hw4 : dep lo hi (v + 1) ≤ 4 := hinv.2.1
  have h3 : dep lo hi v ≤ 2 ∨ dep lo hi (v + 1) ≤ 2 := hinv.2.2
  have hstep1 : dep lo hi (v + 1) ≤ dep lo hi v + 1 := (dep_step lo hi v).1
  have hstep2 : dep lo hi v ≤ dep lo hi (v + 1) + 1 := (dep_step lo hi v).2
  have hcases : dep lo hi (v + 1) = dep lo hi v + 1 ∨ dep lo hi (v + 1) = dep lo hi v ∨
      dep lo hi (v + 1) = dep lo hi v - 1 := by
    cases Classical.em (dep lo hi (v + 1) ≤ dep lo hi v) with
    | inl hle =>
      cases Classical.em (dep lo hi (v + 1) = dep lo hi v) with
      | inl heq =>
        exact Or.inr (Or.inl heq)
      | inr hne =>
        right
        right
        omega
    | inr hgt =>
      left
      omega
  rcases hcases with h1 | h1 | h1
  · -- the depth increases to the right: the right robot is pushed one step deeper
    have h2 : dep lo hi (v - 1) = dep lo hi v - 1 := dep_shape_left (lo := lo) (hi := hi) (v := v) hins hins'.2 h1
    have h4 : dep lo hi (v + 2) ≤ dep lo hi (v + 1) + 1 := by
      exact dep_step_bound (lo := lo) (hi := hi) (v := v + 1) (p := v + 2) (by omega)
    have hvle : dep lo hi v ≤ 2 := by
      rcases h3 with h3 | h3
      · exact h3
      · omega
    have h5 : dep lo hi (v - 1) ≤ 2 := by omega
    refine ⟨?_, ?_, Or.inl h5⟩
    · omega
    · omega
  · -- the depth is the same on the two nodes
    have h4 : dep lo hi (v - 1) = dep lo hi v - 1 ∧ dep lo hi (v + 2) = dep lo hi v - 1 :=
      dep_shape_flat (lo := lo) (hi := hi) (v := v) hins hins'.2 h1
    have hvle : dep lo hi v ≤ 2 := by
      rcases h3 with h3 | h3
      · exact h3
      · omega
    have h5 : dep lo hi (v - 1) ≤ 2 := by omega
    refine ⟨?_, ?_, Or.inl h5⟩
    · omega
    · omega
  · -- the depth decreases to the right: the left robot is pushed one step deeper
    have h2 : dep lo hi (v + 2) = dep lo hi v - 2 := dep_shape_right (lo := lo) (hi := hi) (v := v) hins hins'.2 h1
    have h4 : dep lo hi (v - 1) ≤ dep lo hi v + 1 := by
      exact dep_step_bound (lo := lo) (hi := hi) (v := v) (p := v - 1) (by omega)
    have hvle : dep lo hi v ≤ 3 := by
      rcases h3 with h3 | h3
      · omega
      · omega
    have h5 : dep lo hi (v + 2) ≤ 2 := by omega
    refine ⟨?_, ?_, Or.inr h5⟩
    · omega
    · omega

/-! ## The pigeonhole -/

/-- **The pigeonhole.**  If more than `κ` robots are given colours among `κ` possible colours, two
of them have the same colour. -/
theorem pigeonhole_in {κ k : ℕ} (c : Fin k → Fin κ) (S : Finset (Fin k))
    (hS : κ < S.card) : ∃ i j : Fin k, i ∈ S ∧ j ∈ S ∧ i ≠ j ∧ c i = c j := by
  classical
  by_contra h
  have hinj : Set.InjOn c S := by
    intro i hi j hj hij
    by_contra hcon
    exact h ⟨i, j, hi, hj, hcon, hij⟩
  have hmaps : Set.MapsTo c S (Finset.image c S) := by
    intro x hx
    exact Finset.mem_coe.mpr ((Finset.mem_image).mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)
  have h1 : S.card ≤ (Finset.image c S).card :=
    Finset.card_le_card_of_injOn c hmaps hinj
  have h2 : (Finset.image c S).card ≤ (Finset.univ : Finset (Fin κ)).card :=
    Finset.card_le_card (by intro x hx; simp)
  have h3 : (Finset.univ : Finset (Fin κ)).card = κ := Fintype.card_fin κ
  omega

/-- **The pigeonhole, on the two sides of a gap (the report's Step 4).**  Suppose the `k = f + 3`
robots are split by a gap into two non-empty sides of `L.card + R.card = k` robots, and
`2 κ + 1 ≤ k`.  Then one of the two sides carries two robots of the *same* colour, which is
the pair the report's Lemma D needs. -/
theorem pigeonhole_side {κ k : ℕ} (h : 2 * κ + 1 ≤ k) (c : Fin k → Fin κ)
    (L R : Finset (Fin k)) (hcard : L.card + R.card = k)
    (hL : L.Nonempty) (hR : R.Nonempty) :
    (∃ i j : Fin k, i ∈ L ∧ j ∈ L ∧ i ≠ j ∧ c i = c j) ∨
    (∃ i j : Fin k, i ∈ R ∧ j ∈ R ∧ i ≠ j ∧ c i = c j) := by
  classical
  rcases Nat.le_total (L.card) (R.card) with h' | h'
  · right
    have h4 : κ < R.card := by omega
    exact pigeonhole_in c R h4
  · left
    have h4 : κ < L.card := by omega
    exact pigeonhole_in c L h4

end MobilityMatters.Theorems.CrashTerminatingColours

#print axioms MobilityMatters.Theorems.CrashTerminatingColours.pair_behaviour
#print axioms MobilityMatters.Theorems.CrashTerminatingColours.separate_right
#print axioms MobilityMatters.Theorems.CrashTerminatingColours.pigeonhole_side
