module

public import MobilityMatters.Survey.Separation.Async.SevenOddLevelLost

/-!
# Seventh revision, odd teams, five colours or more: the first last signal shows the right level

Hub task 7620, continues task 7618.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**The question.**  Up to the first time in the final phase (`SevenOddWrongCalls.LastPhase`) the level is known.  Which states can this first time show, and can a robot read a wrong level there?  With three colours the answer uses "three unpaid followers besides any one", from the
prices of the calls (`SevenOddFinal.last_rows`).  With five colours the prices do not give three.

**The answer** (`entry_lastRows`; `eleven_five` is the team with `n = 11` and five colours): the prices are not needed.  Let `Z` be the common height of the followers (`SevenLossBound.run_floor`), at most `1/10` below the row.  At the first time in the final phase, for a leader of *any* rank:
1. every pattern of last signals, whatever robot `i` it leaves out, is that of `Z`, that is `M = Z - 1/2`;
2. all followers but `i` and the two next to the middle column *rest on their right rows* for `Z`; those two are not above their rows;
3. a target can be too low only for the two followers next to the middle, so at most two are.  Such a target is not below the row of the last rank, and the follower has not the last rank itself;
4. the leader is at the height `Z` and does not go more than `1/3` below it, or it goes out on one height that is not below `Z`, and then some follower is off its row;
5. whatever robot is left out, good views and patterns of last signals have the level `Z` only (`LastRows.levels`).

## Why this holds

* **The first phase of `SevenColumnHeight` is over.**  While it lasts, no follower at distance `3` or more was called, so all of them are at most `1/10` below `Z`.  A pattern puts followers of different ranks on heights that differ by `3/4` or more.  So all these followers but `i` had one colour.  With five colours at most `n - 8` robots have the same
colour, and there are at least `n - 6` such followers (`NoBig`, `noBig_five`).
* **In the second phase** the followers at distance `2` rest on their rows for `Z`, and those next to the middle are not above theirs.  One of each kind is not `i`.  In a pattern for `M > Z - 1/2` both are off the rows of the pattern, but then they have the same distance from the middle.  So `M = Z - 1/2`.  The followers farther out have no
target below their rows and are not above them, so they rest there.
* **Two levels need one colour.**  If all followers but one robot fit to `Ξ ≠ Z`, then the followers at rest on their rows for `Z` are all at the height `Ξ`, so they have one rank.  At most six robots are left out (the leader, one robot, and up to four followers that are off their rows), and besides any six there are two ranks.  This is
`view_one` and `pattern_one`, for *every* state in which at most four followers are off their rows, not only for the first one.  This replaces "three unpaid besides any one", and no case for a leader of the last rank is needed.

## Status

All theorems are about states or runs; none is about prices, and none uses a computed number.  `Run` below: `0 < δ`, an admitted run, odd `n ≥ 7`, two colours, a frame at `t₀` and `Dropped` at `t₀`, the leader on the middle base at `t₀`, `t₀ ≤ t`.

| Statement | Status | Hypotheses |
|---|---|---|
| `NoBig.out`, `NoBig.two` | PROVED | `NoBig` (besides the robots of any one colour there are seven more), at most six robots left out |
| `noBig_five`: `NoBig` for five colours or more | PROVED | at least two robots of each colour, at least five colours |
| `mem_atDist`, `atDist_two` | PROVED | `SevenOddHeld.Fix` for the second |
| `LastRows.rank`, `LastRows.few` | PROVED | the state `LastRows`; `Fix` for the second |
| `LastRows.rest`: besides any two robots two followers of different ranks at rest | PROVED | `LastRows`, `Fix`, `NoBig` |
| `view_one` (item (2), good views) | PROVED | `NoBig`; all followers outside a set of at most four rest on their rows for `Z` |
| `pattern_one` (item (2), last signals) | PROVED | the same, and `Fix` |
| `LastRows.levels` (item (2), at the first last signal) | PROVED | `LastRows`, `Fix`, `NoBig` |
| `first_lastRows` (item (1)) | PROVED | `Run`, `NoBig`, `SevenOddLevelLost.Early` up to `t`, `LastPhase` at `t` |
| `entry_lastRows` (items (1) and (2) from an `Entry`) | PROVED | `0 < δ`, an admitted run, odd `n ≥ 7`, two colours, `NoBig`, an `Entry` at `s`, `Held` from `s` to `t₁`; the conclusion at `t` is for `Early` up to `t` and `LastPhase` at `t` |
| `eleven_five` (the team of the task) | PROVED | as `entry_lastRows`, with `n = 11` and five colours in place of `NoBig` |
| that later events of the final phase keep at most four followers off their rows | PROVED in `SevenOddFiveStay` (`five_persist`) | five colours or more, odd `n ≥ 11` |
| item (3): `PerSizeEnds 11 5`, and five colours for every odd `n ≥ 11` | PROVED in `SevenOddFiveEnds`: `eleven_five_ends`, `five_per_size`, `five_solved` | |

## Limits

`LastRows` is derived for the first time in the final phase only.  Later times are proved in `SevenOddFiveStay` (the level persists) and the end in `SevenOddFiveEnds` (`five_ends`, `five_solved`), for five colours or more and odd `n ≥ 11`.  `Early`, `Entry` and `Held` are hypotheses on the run, and `LastPhase` may never come.  `NoBig` is a condition on the team: it holds for all teams with five colours or more, and for some with three or four colours
(for `n = 11` and four colours when no colour has five robots); for the others nothing is said here.  For `n = 7`, `NoBig` is impossible: some colour has a robot, so `1 + 7 ≤ 7` fails, and the statements that assume `NoBig` are vacuous there; the real range of `NoBig` starts at `n = 9` for odd `n`.  No example run is given.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenOddFiveLast

open SevenSpan (plc tgt)
open SevenSpanMid (rr row_eq rr_one rr_col Pat Gd)
open SevenOddHeld (Fix Dn)
open SevenOddEnter (Entry Held)
open SevenOddWrongCalls (LastPhase)
open SevenRowRest (Dropped)
open SevenColumnHeight (Geo Team' geo hts Under under_of fixed_of col_dist)
open SevenOddLevelLost (Early quiet fixed rests)

/-! ## Colours: no colour has nearly all robots -/

section colours

variable {n m : ℕ} {col : Fin n → Fin m}

/-- **No colour is too large**: besides the robots of any one colour there are at least seven. -/
def NoBig (col : Fin n → Fin m) : Prop := ∀ c, (Finset.univ.filter fun j => col j = c).card + 7 ≤ n

/-- Outside any set of at most six robots there is a robot that has not the colour `c`. -/
theorem NoBig.out (h : NoBig col) (S : Finset (Fin n)) (hS : S.card ≤ 6) (c : Fin m) : ∃ g, g ∉ S ∧ col g ≠ c := by
  by_contra hno
  push Not at hno
  have h1 : (Finset.univ : Finset (Fin n)) ⊆ S ∪ Finset.univ.filter fun j => col j = c := fun g _ => by
    by_cases hg : g ∈ S
    · exact Finset.mem_union_left _ hg
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hno g hg⟩)
  have h3 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  have := h c
  omega

/-- Outside any set of at most six robots there are two robots of different ranks. -/
theorem NoBig.two (h : NoBig col) (S : Finset (Fin n)) (hS : S.card ≤ 6) (l : Fin n) : ∃ f g, f ∉ S ∧ g ∉ S ∧ rr col f ≠ rr col g := by
  obtain ⟨f, hf, -⟩ := h.out S hS (col l)
  obtain ⟨g, hg, hc⟩ := h.out S hS (col f)
  exact ⟨f, g, hf, hg, fun e => hc (rr_col e).symm⟩

/-- **Five colours or more**, at least two robots of each: no colour is too large. -/
theorem noBig_five (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h5 : 5 ≤ (palette col).card) : NoBig col := fun c => by
  have h1 : 8 ≤ (Finset.univ.filter fun j => ¬ col j = c).card := by
    by_contra hno
    have h4 : 4 ≤ ((palette col).erase c).card := by
      have := Finset.pred_card_le_card_erase (s := palette col) (a := c)
      omega
    obtain ⟨d, hd, hlt⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (s := Finset.univ.filter fun j => ¬ col j = c) (t := (palette col).erase c)
      (f := col) (n := 2) (by omega)
    obtain ⟨hdc, hd⟩ := Finset.mem_erase.1 hd
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨j', hj, e⟩ := tw j
    refine absurd hlt (not_lt.2 (Finset.one_lt_card.2 ⟨j, ?_, j', ?_, hj.symm⟩))
    · simp [hdc]
    · simp [e, hdc]
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun j => col j = c)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  omega

end colours

/-! ## One state -/

section state

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i l : Fin n} {Z Ξ M : ℝ}

/-- The followers at distance `d` from the middle column. -/
def atDist (x : Fin n → ℝ × ℝ) (l : Fin n) (d : ℝ) : Finset (Fin n) := Finset.univ.filter fun j => j ≠ l ∧ |(x j).1| = d

theorem mem_atDist {d : ℝ} {j : Fin n} : j ∈ atDist x l d ↔ j ≠ l ∧ |(x j).1| = d := by simp [atDist]

/-- At most two followers have the same distance from the middle column. -/
theorem atDist_two (C : Fix col x y e l) (d : ℝ) : (atDist x l d).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (t := {d, -d}) (fun f => (x f).1) (fun f hf => ?_) fun f hf g hg hfg => ?_).trans Finset.card_le_two
  · have h := (mem_atDist.1 (Finset.mem_coe.1 hf)).2
    have hd : 0 ≤ d := h ▸ abs_nonneg _
    rcases (abs_eq hd).1 h with h | h <;> simp [h]
  · exact SevenSpanOdd.same_col C.hc (C.inn (mem_atDist.1 (Finset.mem_coe.1 hf)).1) (C.inn (mem_atDist.1 (Finset.mem_coe.1 hg)).1) hfg

/-- **The state at the first last signal**, places `x` and targets `y`, the robot `i` left out: `Z` is the level.  Only the two followers next to the middle, and `i`, can be off their rows. -/
structure LastRows (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l i : Fin n) (Z : ℝ) : Prop where
  /-- no follower but `i` is above its right row or more than `1/4` below it -/
  lo : ∀ j, j ≠ l → j ≠ i → rowOf col Z j - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ rowOf col Z j
  /-- all followers but `i` and the two next to the middle rest on their right rows -/
  dn : ∀ j, j ≠ l → j ≠ i → |(x j).1| ≠ 1 → Dn col x y Z j
  /-- the two next to the middle are not above their right rows, also if one of them is `i` -/
  one : ∀ j, j ≠ l → |(x j).1| = 1 → (x j).2 ≤ rowOf col Z j
  /-- a target that is too low is that of a follower next to the middle -/
  low : ∀ j, j ≠ l → (y j).2 < rowOf col Z j → |(x j).1| = 1
  /-- no target is below the row of the last rank, or above the place -/
  bot : ∀ j, j ≠ l → Z - (palette col).card - 1 / 2 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2
  /-- the leader is at the level and does not go more than `1/3` below it, or it goes out on one height and some follower is off its row -/
  lead : ((x l).2 = Z ∧ Z - 1 / 3 ≤ (y l).2 ∧ ((y l).1 = 0 → (y l).2 = Z)) ∨
    (Z ≤ (x l).2 ∧ (y l).2 = (x l).2 ∧ ∃ a, a ≠ l ∧ ((x a).2 < rowOf col Z a ∨ 3 ≤ |(x a).1| ∧ (x a).2 < Z ∧ rowOf col Z a < (y a).2))

/-- A follower with a target that is too low has not the last rank. -/
theorem LastRows.rank (R : LastRows col x y l i Z) {j : Fin n} (hj : j ≠ l) (h : (y j).2 < rowOf col Z j) : rr col j < (palette col).card := by
  have h1 := (R.bot j hj).1
  rw [row_eq] at h
  have : (rr col j : ℝ) < (palette col).card := by linarith
  exact_mod_cast this

/-- At most two targets are too low. -/
theorem LastRows.few (R : LastRows col x y l i Z) (C : Fix col x y e l) : (Finset.univ.filter fun j => j ≠ l ∧ (y j).2 < rowOf col Z j).card ≤ 2 :=
  (Finset.card_le_card fun j hj => by
    obtain ⟨-, h1, h3⟩ := Finset.mem_filter.1 hj
    exact mem_atDist.2 ⟨h1, R.low j h1 h3⟩).trans (atDist_two C 1)

/-- **Besides any two robots two followers of different ranks rest on their rows.**  This replaces "three unpaid followers besides any one" (`SevenOddFinal.Last.tr`). -/
theorem LastRows.rest (R : LastRows col x y l i Z) (C : Fix col x y e l) (H : NoBig col) (a b : Fin n) :
    ∃ f g, (f ≠ l ∧ f ≠ i ∧ f ≠ a ∧ f ≠ b ∧ Dn col x y Z f) ∧ (g ≠ l ∧ g ≠ i ∧ g ≠ a ∧ g ≠ b ∧ Dn col x y Z g) ∧ rr col f ≠ rr col g := by
  have hS : (({l, i, a, b} : Finset (Fin n)) ∪ atDist x l 1).card ≤ 6 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_four (atDist_two C 1))
  obtain ⟨f, g, hf, hg, hr⟩ := H.two _ hS l
  have key : ∀ f, f ∉ ({l, i, a, b} : Finset (Fin n)) ∪ atDist x l 1 → f ≠ l ∧ f ≠ i ∧ f ≠ a ∧ f ≠ b ∧ Dn col x y Z f := fun f hf => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_atDist, not_or, not_and] at hf
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hf
    exact ⟨h1, h2, h3, h4, R.dn f h1 h2 (h5 h1)⟩
  exact ⟨f, g, key f hf, key g hg, hr⟩

/-- **A good view has one level only**, if at most four followers are off their rows: a level `Ξ` that fits to all followers but any one robot `a` is `Z`.  The rank of the leader does not matter. -/
theorem view_one (H : NoBig col) {B : Finset (Fin n)} (hB : B.card ≤ 4) (hD : ∀ j, j ≠ l → j ∉ B → Dn col x y Z j) (a : Fin n)
    (hG : ∀ j, j ≠ l → j ≠ a → Gd col x Ξ j) : Ξ = Z := by
  obtain ⟨f, g, hf, hg, hr⟩ := H.two (({l, a} : Finset (Fin n)) ∪ B) ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two hB)) l
  have key : ∀ f, f ∉ ({l, a} : Finset (Fin n)) ∪ B → Z - rr col f - 1 / 2 = Ξ ∨ Z = Ξ := fun f hf => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hf
    have h1 := hG f hf.1.1 hf.1.2
    have h2 := (hD f hf.1.1 hf.2).2
    simp only [Gd, row_eq] at h1 h2
    rw [h2] at h1
    exact h1.imp id fun h => by linarith
  rcases key f hf with h | h
  · rcases key g hg with h' | h'
    · exact absurd (by exact_mod_cast (by linarith : (rr col f : ℝ) = rr col g)) hr
    · exact h'.symm
  · exact h.symm

/-- **A last signal has one level only**, if at most four followers are off their rows: a pattern of all followers but any one robot `a` is that of `Z`. -/
theorem pattern_one (C : Fix col x y e l) (H : NoBig col) {B : Finset (Fin n)} (hB : B.card ≤ 4) (hD : ∀ j, j ≠ l → j ∉ B → Dn col x y Z j) (a : Fin n)
    (hP : Pat col x (fun j => j ≠ l ∧ j ≠ a) M) : M = Z - 1 / 2 := by
  by_contra hM
  have key : ∀ f, f ∉ ({l, a} : Finset (Fin n)) ∪ B → (f ≠ l ∧ f ≠ a) ∧ (x f).2 ≠ M - rr col f := fun f hf => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hf
    have h2 := (hD f hf.1.1 hf.2).2
    rw [row_eq] at h2
    exact ⟨hf.1, fun h => hM (by linarith)⟩
  have h1 : (({l, a} : Finset (Fin n)) ∪ B).card ≤ 6 := (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two hB)
  obtain ⟨f, hf, -⟩ := H.out _ h1 (col l)
  -- all followers outside have the distance of `f`
  have h3 : (Finset.univ : Finset (Fin n)) ⊆ ({l, a} ∪ B) ∪ atDist x l |(x f).1| := fun g _ => by
    by_cases hg : g ∈ ({l, a} : Finset (Fin n)) ∪ B
    · exact Finset.mem_union_left _ hg
    · exact Finset.mem_union_right _ (mem_atDist.2 ⟨(key g hg).1.1, hP.2 g f (key g hg).1 (key f hf).1 (key g hg).2 (key f hf).2⟩)
  have h4 := (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 (atDist_two C _)))
  rw [Finset.card_univ, Fintype.card_fin] at h4
  have c1 := H (col l)
  obtain ⟨j, hj, e1⟩ := C.tw l
  have c2 : 2 ≤ (Finset.univ.filter fun j => col j = col l).card := Finset.one_lt_card.2 ⟨l, by simp, j, by simp [e1], hj.symm⟩
  omega

/-- The two levels at a state `LastRows`: whatever robot `a` is left out, a good view and a last signal have the level `Z`. -/
theorem LastRows.levels (R : LastRows col x y l i Z) (C : Fix col x y e l) (H : NoBig col) (a : Fin n) :
    (∀ Ξ, (∀ j, j ≠ l → j ≠ a → Gd col x Ξ j) → Ξ = Z) ∧ ∀ M, Pat col x (fun j => j ≠ l ∧ j ≠ a) M → M = Z - 1 / 2 := by
  have hB : (insert i (atDist x l 1)).card ≤ 4 := (Finset.card_insert_le _ _).trans (by have := atDist_two C 1; omega)
  have hD : ∀ j, j ≠ l → j ∉ insert i (atDist x l 1) → Dn col x y Z j := fun j hj h => by
    simp only [Finset.mem_insert, mem_atDist, not_or, not_and] at h
    exact R.dn j hj h.1 (h.2 hj)
  exact ⟨fun Ξ => view_one H hB hD a, fun M => pattern_one C H hB hD a⟩

end state

/-! ## Runs -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ M : ℝ} {i l : Fin w.1.n} {s t₀ t t₁ : ℕ}

/-- **The first last signal shows the level**: at the first time `t` in the final phase there is a level `Z`, at most `1/10` below the row, such that each pattern of all followers but one robot `i` is that of `Z`, and the state is `LastRows` for this `i`. -/
theorem first_lastRows (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (H : NoBig w.1.col)
    (hFr : Framed α c (r.posAt t₀) (aimAt r t₀)) (hD : Dropped r α c ρ t₀) (hl : Leads (plc r α c t₀) 0 l) (ht : t₀ ≤ t) (hE : Early r α c l t₀ t)
    (hL : LastPhase w.1.col (plc r α c t) l) :
    ∃ Z, Under r α c ρ Z t ∧ ∀ i M, Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ i) M →
      M = Z - 1 / 2 ∧ LastRows w.1.col (plc r α c t) (tgt r α c t) l i Z := by
  have h5 : 5 ≤ w.1.n := by omega
  have hQ := quiet hδ hr ho hn h2 hFr hD hl ht hE
  obtain ⟨e₁, fx⟩ := fixed hr ho h5 h2 hFr hl
  obtain ⟨-, C⟩ := fx t ht
  obtain ⟨e, l', hle, h1, h3⟩ := SevenLossBound.run_floor hδ hr ho hn h2 hFr hD
  obtain rfl : l' = l := Settle.lead_one h5 (h1 t₀ le_rfl).1 (h1 t₀ le_rfl).2.1 hl
  obtain ⟨hc, hl', -⟩ := h1 t ht
  obtain ⟨ζ, hζ, -⟩ := h3 t ht hQ
  obtain ⟨hI, hfl⟩ := hζ t ht le_rfl
  generalize ζ t = Z at hI hfl
  have hU := under_of ho hn hle hc hl' hI
  have cd : ∀ {j} (hj : j ≠ l'), |(plc r α c t j).1| = |(geo ho hn w.1.col hle).u ⟨j, hj⟩| := fun hj => col_dist ho hn w.1.col hle hc (C.inn hj) hj
  have yx : ∀ {j}, j ≠ l' → (tgt r α c t j).2 ≤ (plc r α c t j).2 := fun {j} hj => hI.1.yx ⟨j, hj⟩
  have xZ : ∀ {j}, j ≠ l' → (plc r α c t j).2 ≤ Z := fun {j} hj => hI.1.xZ ⟨j, hj⟩
  have far : ∀ {j}, j ≠ l' → |(plc r α c t j).1| ≠ 1 → 2 ≤ |(plc r α c t j).1| := fun {j} hj h => by
    rcases (geo ho hn w.1.col hle).cols ⟨j, hj⟩ with h' | h' | h' <;> rw [← cd hj] at h'
    · exact absurd h' h
    · exact h'.ge
    · linarith
  have low : ∀ {j}, j ≠ l' → |(plc r α c t j).1| ≠ 1 → rowOf w.1.col Z j ≤ (tgt r α c t j).2 := fun {j} hj h =>
    hU.row j (C.inn hj) (lt_of_lt_of_le one_lt_two (far hj h))
  refine ⟨Z, hU, fun i M hP => ?_⟩
  rcases hI.2 with hO | hT
  · -- no follower at distance 3 or more was called: they would all have one colour
    exfalso
    have hS : ((({l', i} : Finset (Fin w.1.n)) ∪ atDist (plc r α c t) l' 1) ∪ atDist (plc r α c t) l' 2).card ≤ 6 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two (atDist_two C 1))) (atDist_two C 2))
    obtain ⟨f, g, hf, hg, hr⟩ := H.two _ hS l'
    have key : ∀ f, f ∉ (({l', i} : Finset (Fin w.1.n)) ∪ atDist (plc r α c t) l' 1) ∪ atDist (plc r α c t) l' 2 →
        Z - 1 / 10 ≤ M - rr w.1.col f ∧ M - rr w.1.col f - 1 / 4 ≤ Z := fun f hf => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_atDist, not_or, not_and] at hf
      obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := hf
      obtain ⟨p1, p2⟩ := hP.1 f ⟨f1, f2⟩
      have h3 : 3 ≤ |(geo ho hn w.1.col hle).u ⟨f, f1⟩| := by
        rcases (geo ho hn w.1.col hle).cols ⟨f, f1⟩ with h | h | h
        · exact absurd ((cd f1).trans h) (f3 f1)
        · exact absurd ((cd f1).trans h) (f4 f1)
        · exact h
      have hy : ρ - 1 / 10 ≤ (tgt r α c t f).2 := hO.1 ⟨f, f1⟩ h3
      exact ⟨by linarith [yx f1, hU.high], by linarith [xZ f1]⟩
    obtain ⟨a1, a2⟩ := key f hf
    obtain ⟨b1, b2⟩ := key g hg
    have q1 : (rr w.1.col f : ℝ) < rr w.1.col g + 1 := by linarith
    have q2 : (rr w.1.col g : ℝ) < rr w.1.col f + 1 := by linarith
    have q1' : rr w.1.col f < rr w.1.col g + 1 := by exact_mod_cast q1
    have q2' : rr w.1.col g < rr w.1.col f + 1 := by exact_mod_cast q2
    omega
  -- the followers at distance 2 rest on their rows
  have hF := fixed_of ho hn hle hc hl' hI hT
  have two : ∀ d : ℝ, d = 1 ∨ d = 2 → ∃ j, j ≠ l' ∧ j ≠ i ∧ |(plc r α c t j).1| = d := fun d hd => by
    have hd' : d = 1 ∨ d = 2 ∨ d = 3 := hd.imp id .inl
    obtain ⟨f, f1, f2⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) d hd'
    obtain ⟨g, g1, g2⟩ := (geo ho hn w.1.col hle).ex (-1) (.inr rfl) d hd'
    by_cases hf : f.1 = i
    · refine ⟨g.1, g.2, fun hg => ?_, (cd g.2).trans g2⟩
      have : f = g := Subtype.ext (hf.trans hg.symm)
      rw [this, g1] at f1; norm_num at f1
    · exact ⟨f.1, f.2, hf, (cd f.2).trans f2⟩
  have hM : M = Z - 1 / 2 := by
    obtain ⟨f, f1, f2, f3⟩ := two 2 (.inr rfl)
    obtain ⟨g, g1, g2, g3⟩ := two 1 (.inl rfl)
    have ef : (plc r α c t f).2 = rowOf w.1.col Z f := (hF.two f (C.inn f1) f3).1
    have eg : (plc r α c t g).2 ≤ rowOf w.1.col Z g := hF.one g (C.inn g1) g3
    rw [row_eq] at ef eg
    have p := (hP.1 f ⟨f1, f2⟩).2
    by_contra hM
    have := hP.2 f g ⟨f1, f2⟩ ⟨g1, g2⟩ (fun h => hM (by linarith)) fun h => hM (by linarith)
    rw [f3, g3] at this
    norm_num at this
  refine ⟨hM, ?_⟩
  subst hM
  have lo : ∀ j, j ≠ l' → j ≠ i → rowOf w.1.col Z j - 1 / 4 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ rowOf w.1.col Z j := fun j hj hi => by
    obtain ⟨p1, p2⟩ := hP.1 j ⟨hj, hi⟩
    rw [row_eq]; constructor <;> linarith
  refine ⟨lo, fun j hj hi h1 => ?_, fun j hj h1 => hF.one j (C.inn hj) h1, fun j hj h => by_contra fun h1 => absurd (low hj h1) (not_le.2 h), fun j hj => ⟨?_, yx hj⟩, ?_⟩
  · have a := (lo j hj hi).2
    have b := low hj h1
    have d := yx hj
    exact rests C hj (le_antisymm a (b.trans d)) (le_antisymm (d.trans a) b)
  · have a : row Z (palette w.1.col).card ≤ (tgt r α c t j).2 := hfl ⟨j, hj⟩
    unfold row at a; linarith
  · have h0 : (plc r α c t l').1 = 0 := hL.1
    have ray : ∀ {p : ℝ × ℝ} {g : Team' l'} {a : ℝ}, (geo ho hn w.1.col hle).Ray p Z g ((geo ho hn w.1.col hle).r g) a → p.1 = 0 → p.2 = Z := fun {p g a} h hp => by
      obtain ⟨k1, k2⟩ := (geo ho hn w.1.col hle).rank g
      obtain ⟨a1, -, -⟩ := (geo ho hn w.1.col hle).pos g _ k1 k2
      obtain ⟨e1, e2⟩ := h
      rw [hp] at e1
      have hs : (geo ho hn w.1.col hle).sg g ≠ 0 := by
        rcases (geo ho hn w.1.col hle).side g with h | h <;> rw [h] <;> norm_num
      have ha : a = 0 := (mul_eq_zero.1 e1.symm).resolve_right (mul_ne_zero hs a1.ne')
      rw [e2, ha]; ring
    rcases hT.2.2 with ⟨g, a, a', -, -, ha', r1, r2, -⟩ | ⟨a, hB, τ, -, ⟨h, -⟩ | ⟨-, hq, -, hz, -⟩⟩
    · obtain ⟨k1, k2⟩ := (geo ho hn w.1.col hle).rank g
      exact .inl ⟨ray r1 h0, (r2.box k1 k2 ha'.1 ha'.2).2.1, ray r2⟩
    · have h : 2 / 5 ≤ τ * (plc r α c t l').1 := h
      rw [h0, mul_zero] at h; norm_num at h
    · refine .inr ⟨hz h0, hq, a.1, a.2, ?_⟩
      rcases hB with h | ⟨h1, h3, h4⟩
      · exact .inl h
      · exact .inr ⟨by rw [cd a.2]; exact h1, h3, h4⟩

/-- **From an `Entry` and `Held`: items (1) and (2)**, every odd `n ≥ 7`, no colour too large (`NoBig`).  At the first time in the final phase there are a level `Z`, at most `1/10` below the row, and a robot `i` left out, with the state `LastRows`; at most two
targets are too low; and whatever robot `a` is left out, good views and last signals have the level `Z` only.  The rank of the leader does not matter. -/
theorem entry_lastRows (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (H : NoBig w.1.col)
    (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) :
    ∃ t₀, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ ∀ t ≥ t₀, Early r α c l t₀ t → LastPhase w.1.col (plc r α c t) l → ∃ Z i, (ρ - 1 / 10 ≤ Z ∧ Z ≤ ρ) ∧
      Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ i) (Z - 1 / 2) ∧ LastRows w.1.col (plc r α c t) (tgt r α c t) l i Z ∧
      (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col Z j).card ≤ 2 ∧
      ∀ a, (∀ Ξ, (∀ j, j ≠ l → j ≠ a → Gd w.1.col (plc r α c t) Ξ j) → Ξ = Z) ∧ ∀ M, Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ a) M → M = Z - 1 / 2 := by
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  have hFr := p2_frame δ hδ w r hr (by omega) h2 α c s hEn.framed t₀ h1
  obtain ⟨e₁, fx⟩ := fixed hr ho (by omega) h2 hEn.framed hH.lead
  refine ⟨t₀, h1, h3, fun t ht hE hL => ?_⟩
  have C := (fx t (h1.trans ht)).2
  obtain ⟨Z, hU, hZ⟩ := first_lastRows hδ hr ho hn h2 H hFr hD (fx t₀ h1).2.hl ht hE hL
  obtain ⟨-, i, M, hP⟩ := id hL
  obtain ⟨rfl, R⟩ := hZ i M hP
  exact ⟨Z, i, ⟨hU.low, hU.high⟩, hP, R, R.few C, R.levels C H⟩

/-- **The team of the task**: eleven robots, five colours. -/
theorem eleven_five (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h11 : w.1.n = 11) (c5 : (palette w.1.col).card = 5) (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) :
    ∃ t₀, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ ∀ t ≥ t₀, Early r α c l t₀ t → LastPhase w.1.col (plc r α c t) l → ∃ Z i, (ρ - 1 / 10 ≤ Z ∧ Z ≤ ρ) ∧
      Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ i) (Z - 1 / 2) ∧ LastRows w.1.col (plc r α c t) (tgt r α c t) l i Z ∧
      (Finset.univ.filter fun j => j ≠ l ∧ (tgt r α c t j).2 < rowOf w.1.col Z j).card ≤ 2 ∧
      ∀ a, (∀ Ξ, (∀ j, j ≠ l → j ≠ a → Gd w.1.col (plc r α c t) Ξ j) → Ξ = Z) ∧ ∀ M, Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ a) M → M = Z - 1 / 2 :=
  entry_lastRows hδ hr (by rw [h11]; decide) (by omega) (SevenOddSink.two_of_three (by omega)) (noBig_five w.2.2.2 c5.ge) hEn hH

end run

end SevenOddFiveLast

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
