module

public import MobilityMatters.Survey.Separation.Async.SevenLateLow

@[expose] public section

/-!
# Even teams that are not `Rich`: where the common height is read all the time, and where it is not (our revised program, seventh revision)

Hub task 7401, after task 7396 (`SevenLateLow`).  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals, p. 188), never about the printed program: nothing here says
that the paper is right or wrong.  No survey row is booked.

## Results (even `n`)

`SevenLateLow.reads_open` and `SevenLateLow.over_from_frame` ask for `Rich`: in each half two colours with three far followers each (so `n ≥ 18`).

* `Mixed`, a larger class: in each half, for every colour `c`, at least four followers and at least two far followers have another colour than `c`, and at
  least four followers are far.  `mixed_of_rich`: every `Rich` team is `Mixed`.  `mixed16`: a team of 16 robots with three colours is `Mixed`, not `Rich`.
* `reads_open` (item 1): for `Mixed` teams, in an admitted run from a frame with an `OnRows` start, as long as the start is open every sound view, signal,
  pattern and homecoming gives the height `Ξ` (`SevenRowsNear.Reads`), and the followers are between the lowest row and `Ξ`.
* `over_from_frame` (item 2): for these runs the start is over within `SevenLateLow.openEpochs n N size` epochs from the frame.
* `poor_fails`, **the counterexample**: if in one half at most two followers have another colour than some colour `c` (`Poor`), there is an `OnRows` start,
  a frame with all robots idle, such that in every admitted run from it the start is open at time `0` and `Reads` fails there; and an admitted run exists.
* `poor_eight`: with at most 8 robots every half is `Poor`, whatever the colours are.  `Poor.not_mixed`: the two classes are disjoint.

`poor_fails` refutes the predicate `Reads`, through its field `own`.  That field asks only that the leader is inside its base with a height in
`[X - 1/3, X)`, not that it stands on a signal point.  In `trap` the leader is `1/6` below `X` and on no signal point under `X`, so no robot is shown to
read a wrong height: whether the program ever acts on one for `Poor` teams, and whether `Reads` with exact signal points holds for them, is open.  It does
**not** say that the start never gets over either: in the search below all runs from such starts got over.

## Why

**`Mixed`** (`reads_spare`).  In an open run at most three followers of a half are out of place, that is, not on `Ξ` and not at their rows: the one on its
way, the one called to a wrong row, and the nearest one `q`, which is not far (`Spare`).  A view that fits another height `X` must fit all followers
of a half but one.
* Of four followers with another colour than `c` one is in place, for each `c`.  So two followers of different colours are in place, and both fit `X`
  only if `X` is within `1/4` of `Ξ` (`near_two`).
* If a robot was called wrongly and another one is on its way, one of the two may be the robot that looks or descends.  Then the leader is in its
  `Band`, which gives `X` within `1/3` of `Ξ`.
* Of four far followers one is in place, so it is exactly on `Ξ` or on its row, and `X = Ξ` (`spot_pin`).
* In the final phase one colour may be off its rows by up to `1/4`.  Two far followers in place are off by the same height, so they have one colour and
  call one base; only the closest of its colour calls, so they are one robot, a contradiction (`off_fix`).

**`Poor`** (`trap`).  Put all followers of the half on the row `X` of `c`, but one robot `i` on `Ξ = 0`, and the leader inside its base, `1/6` below `X`.
The followers of colour `c` are on their rows, and one more follower `g` is out of place, which `OnRows` allows.  All followers but `i` are at `X`, so for
`i` the hypotheses of `Reads.own` hold with `X`, which is not `Ξ`.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| `reads_spare` (`hn`, `hodd` (`n` even), `hc : Cells`, `hM : Mixed`, `h : Spare` for each half) | PROVED here; places only, no run |
| `reads_open`, `over_from_frame` | PROVED here, for our revised program |
| `D : Even` (even `n ≥ 5`, admitted run, two colours), `hFr : IsFrame`, `hM : Mixed`, `h0 : OnRows` at time `0` | hypotheses of both |
| `hOv` (open up to `T`) | hypothesis of `reads_open` only |
| `hH` (heights of the frame within `H`), `hN` (size of `N`), `hE` (epochs) | hypotheses of `over_from_frame` only |
| `mixed_of_rich`, `mixed16`, `Poor.not_mixed`, `poor_eight` | PROVED here; statements on teams, no run |
| `poor_fails` (`hn : 5 ≤ n`, `hodd` (`n` even), `h2` (two colours), `ht` (each colour on two robots, a rule of the model), `hb : Base`, `hc` (`c` is present), `hP : Poor`, `hδ : 0 < δ`) | PROVED here: a counterexample to `Reads`, for our revised program |
| Teams neither `Mixed` nor `Poor` | NOT PROVED, see below |
| Theorem 2 of the paper | NOT STATED here |

**Search** before the proof (C++, all rules of our program literally, idle `OnRows` starts, random schedulers, 200 CPU-seconds).  "Others" is the
least number of followers of a half outside one colour.
* Others at most 2 (`n = 6, 8, 10, 12` with two colours): `Reads` fails at time `0` in some starts of each setting, for `n = 6` also later.
* Others at least 3 (`n = 10` with four colours, `12` and `14` with three, `14, 16, 18` with two): no failure in 11146 runs.
* All runs that were followed to the end got over within 8 epochs.
The theorems do not use the search.

## What still separates this from the row

* Even teams that are neither `Mixed` nor `Poor`: a half with exactly three followers outside some colour (two colours, `n = 14, 16`), or with fewer than
  four far followers, or fewer than two far ones outside a colour.  The search found no failure with others at least 3.
* `Poor` teams, in particular all of 6 and 8 robots: `Reads` as defined fails, so the way to the end of the start needs a weaker predicate
  (for example exact signal points in `own`) or another proof.  Not decided here.
* Odd `n`.
* Starts that are not `OnRows`.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
-/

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

namespace SevenNotRich

open Settle (Cells)
open SevenReturns (offs_out sign_sq)
open SevenOver (HomeX WaitX Looking)
open SevenCalls (Even even_of)
open SevenRowGroups (Fol Far Ex Rich Varied colOf Shows fol_iff at_col on_col dist_inj half_pos offs_base ne_zero)
open SevenRowCalm (AtRow)
open SevenRowsNear (Spot Reads Held OnRows at_row rowOf_eq foll_of shown desc_one)
open SevenAfterWrong (Band Free AfterCall desc_lead other_half after_run)
open SevenLateLow (Later Off first_ex Going)

/-! ## The class of teams -/

section grid

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b Ξ v X : ℝ} {i q : Fin n}
  {S R : GridView m} {W : Finset (Fin n)}

/-- **Mixed teams.**  In each half at least four followers have another colour than `c`, for every colour `c`; at least four followers are far; and at
least two far ones have another colour than `c`. -/
structure Mixed (e : Fin n ≃ Fin n) (col : Fin n → Fin m) : Prop where
  other : ∀ b, Base n b → ∀ c, 4 ≤ (Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ col f ≠ c).card
  far : ∀ b, Base n b → 4 ≤ (Finset.univ.filter fun f => Ex e col b f).card
  varied : Varied e col

/-- Every `Rich` team is `Mixed`. -/
theorem mixed_of_rich (hn : 5 ≤ n) (hodd : ¬ Odd n) (h : Rich e col) : Mixed e col := by
  refine ⟨fun b hb c => ?_, fun b hb => ?_, h.varied⟩
  · obtain ⟨a, a', hne, h1, h2⟩ := h b hb
    have key : ∀ a, a ≠ c → 3 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = a).card →
        4 ≤ (Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ col f ≠ c).card := fun a ha h3 =>
      (SevenNotFull.one_more hn hodd hb (by norm_num) h3).trans (Finset.card_le_card fun f hf => by
        obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 hf
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a1, by rw [a2]; exact ha⟩)
    by_cases hc : a = c
    · exact key a' (fun h => hne (hc.trans h.symm)) h2
    · exact key a hc h1
  · obtain ⟨a, a', hne, h1, h2⟩ := h b hb
    have hd : Disjoint (Finset.univ.filter fun f => Ex e col b f ∧ col f = a) (Finset.univ.filter fun f => Ex e col b f ∧ col f = a') :=
      Finset.disjoint_left.2 fun f h3 h4 => hne ((Finset.mem_filter.1 h3).2.2.symm.trans (Finset.mem_filter.1 h4).2.2)
    have h3 := Finset.card_le_card (s := (Finset.univ.filter fun f => Ex e col b f ∧ col f = a) ∪ Finset.univ.filter fun f => Ex e col b f ∧ col f = a')
      (t := Finset.univ.filter fun f => Ex e col b f) fun f hf => by
        rcases Finset.mem_union.1 hf with hf | hf <;> exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hf).2.1⟩
    rw [Finset.card_union_of_disjoint hd] at h3
    omega

/-! ## Heights that fit two followers -/

/-- Two followers of different ranks, each on `Ξ` or within `1/4` of its row, are both good only for heights within `1/4` of `Ξ`. -/
theorem near_two {h h' : ℝ} {k k' : ℕ} (hk : k ≠ k') (h1 : h = Ξ ∨ |h - (Ξ - ((k : ℝ) + 1 / 2))| ≤ 1 / 4)
    (h2 : h' = Ξ ∨ |h' - (Ξ - ((k' : ℝ) + 1 / 2))| ≤ 1 / 4) (a : h = X ∨ h = X - ((k : ℝ) + 1 / 2))
    (a' : h' = X ∨ h' = X - ((k' : ℝ) + 1 / 2)) : X ≤ Ξ + 1 / 4 ∧ Ξ ≤ X + 1 / 4 := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have k0' : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  rcases Nat.lt_or_gt_of_ne hk with hlt | hlt <;>
  · have hlt := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hlt)
    push_cast at hlt
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases a with a | a <;> rcases a' with a' | a' <;>
      (try simp only [abs_le] at h1 h2) <;> constructor <;> linarith

/-- The same for heights whose rows are within `1/4` of both followers. -/
theorem near_four {h h' : ℝ} {k k' : ℕ} (hk : k ≠ k') (h1 : h = Ξ ∨ |h - (Ξ - ((k : ℝ) + 1 / 2))| ≤ 1 / 4)
    (h2 : h' = Ξ ∨ |h' - (Ξ - ((k' : ℝ) + 1 / 2))| ≤ 1 / 4) (a : |h - (X - ((k : ℝ) + 1 / 2))| ≤ 1 / 4)
    (a' : |h' - (X - ((k' : ℝ) + 1 / 2))| ≤ 1 / 4) : X ≤ Ξ + 1 / 2 ∧ Ξ ≤ X + 1 / 2 := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have k0' : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  rcases Nat.lt_or_gt_of_ne hk with hlt | hlt <;>
  · have hlt := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hlt)
    push_cast at hlt
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp only [abs_le] at h1 h2 a a' <;> constructor <;> linarith

/-! ## The places: few followers of a half are out of place -/

/-- The follower `f` is on `Ξ` or at its row. -/
def Put (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) (f : Fin n) : Prop := (x f).2 = Ξ ∨ AtRow e col Ξ x f

/-- **At most two followers `W` of the half of `b`, and one more `q` that is not far, are neither on `Ξ` nor at their rows**; and if there are two in
`W`, the leader of the half is in its `Band`. -/
structure Spare (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) (b : ℝ) (W : Finset (Fin n)) (q : Fin n) : Prop where
  put : ∀ f, Fol e f → Own b (colOf e f) → f ∉ W → f ≠ q → Put e col Ξ x f
  size : W.card ≤ 2
  near : ¬ Ex e col b q
  band : 2 ≤ W.card → ∀ l, Leads x b l → Band b Ξ (x l)

theorem Put.low {f : Fin n} (h : Put e col Ξ x f) (v : ℝ) :
    (x f).2 - v = Ξ - v ∨ |(x f).2 - v - (Ξ - v - ((rk (palette col) (col f) : ℝ) + 1 / 2))| ≤ 1 / 4 := by
  rcases h with h | h
  · exact .inl (by linarith)
  · have h := h.1
    rw [rowOf_eq] at h
    exact .inr (by rw [show (x f).2 - v - (Ξ - v - ((rk (palette col) (col f) : ℝ) + 1 / 2)) =
      (x f).2 - (Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2)) by ring]; exact h)

theorem Put.spot {f : Fin n} (h : Put e col Ξ x f) (hf : Ex e col b f) : Spot e col Ξ x b f := ⟨hf, h.imp_right fun h => h.2 hf.1⟩

/-- Two followers of different colours in place, without those of `U`. -/
theorem Spare.two (hM : Mixed e col) (hb : Base n b) (P : Spare e col Ξ x b W q) (U : Finset (Fin n)) (hU : W.card + U.card ≤ 2) :
    ∃ g g', (g ∉ U ∧ g' ∉ U) ∧ col g ≠ col g' ∧ ((Fol e g ∧ Own b (colOf e g)) ∧ Put e col Ξ x g) ∧ (Fol e g' ∧ Own b (colOf e g')) ∧ Put e col Ξ x g' := by
  have one : ∀ c, ∃ g, g ∉ U ∧ col g ≠ c ∧ (Fol e g ∧ Own b (colOf e g)) ∧ Put e col Ξ x g := fun c => by
    have h1 := hM.other b hb c
    have h2 : (insert q (W ∪ U)).card ≤ 3 := by
      have := Finset.card_insert_le q (W ∪ U)
      have := Finset.card_union_le W U
      omega
    obtain ⟨g, hg, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt h2 h1)
    obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 hg
    rw [Finset.mem_insert, Finset.mem_union, not_or, not_or] at hn
    exact ⟨g, hn.2.2, a2, a1, P.put g a1.1 a1.2 hn.2.1 hn.1⟩
  obtain ⟨g, a1, -, a3⟩ := one (col q)
  obtain ⟨g', b1, b2, b3⟩ := one (col g)
  exact ⟨g, g', ⟨a1, b1⟩, fun h => b2 h.symm, a3, b3⟩

/-- A far follower in place, not `i`. -/
theorem Spare.exact (hM : Mixed e col) (hb : Base n b) (P : Spare e col Ξ x b W q) (i : Fin n) : ∃ g, g ≠ i ∧ Spot e col Ξ x b g := by
  have h1 := hM.far b hb
  have h2 : (insert i W).card ≤ 3 := (Finset.card_insert_le i W).trans (by have := P.size; omega)
  obtain ⟨g, hg, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt h2 h1)
  obtain ⟨-, a1⟩ := Finset.mem_filter.1 hg
  rw [Finset.mem_insert, not_or] at hn
  exact ⟨g, hn.1, (P.put g a1.1.1 a1.2 hn.2 fun h => P.near (h ▸ a1)).spot a1⟩

/-- Two far followers in place. -/
theorem Spare.pair (hM : Mixed e col) (hb : Base n b) (P : Spare e col Ξ x b W q) : ∃ g g', g ≠ g' ∧ Spot e col Ξ x b g ∧ Spot e col Ξ x b g' := by
  have h1 := hM.far b hb
  have h2 := Finset.card_le_card_sdiff_add_card (s := Finset.univ.filter fun f => Ex e col b f) (t := W)
  have h3 := P.size
  obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (show 1 < ((Finset.univ.filter fun f => Ex e col b f) \ W).card by omega)
  have st : ∀ g ∈ (Finset.univ.filter fun f => Ex e col b f) \ W, Spot e col Ξ x b g := fun g hg => by
    obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hg
    obtain ⟨-, a1⟩ := Finset.mem_filter.1 a1
    exact (P.put g a1.1.1 a1.2 a2 fun h => P.near (h ▸ a1)).spot a1
  exact ⟨g, g', hne, st g hg, st g' hg'⟩

/-- A height within `1/3` of `Ξ` that is good for an exact follower is `Ξ`. -/
theorem spot_pin {g : Fin n} (hg : Spot e col Ξ x b g) (h : Good (palette col) X (((x g).1, (x g).2 - v), col g)) (a : X ≤ Ξ - v + 1 / 3)
    (a' : Ξ - v ≤ X + 1 / 3) : X = Ξ - v := SevenAfterWrong.pin (hg.low v) h a a'

/-- **A pattern in which only callers of one colour are off their rows reads `Ξ`**: `R` contains the robots other than `i`, which is not in this half. -/
theorem off_fix (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hM : Mixed e col) (hb : Base n b) (P : Spare e col Ξ x b W q)
    (hi : ∀ g, Own b (colOf e g) → g ≠ i) (hH : ∀ g, g ≠ i → Fol e g → (((x g).1, (x g).2 - v), col g) ∈ R)
    (h1 : ∀ p ∈ R, Foll n p.1.1 → |off (palette col) X p| ≤ 1 / 4 ∧ (off (palette col) X p ≠ 0 → ∃ b, Calls n (palette col) R X p b))
    (h2 : ∀ p ∈ R, ∀ p' ∈ R, Foll n p.1.1 → Foll n p'.1.1 → off (palette col) X p ≠ 0 → off (palette col) X p' ≠ 0 → p.2 = p'.2) :
    X = Ξ - v := by
  have near : X ≤ Ξ - v + 1 / 2 ∧ Ξ - v ≤ X + 1 / 2 := by
    obtain ⟨g, g', -, hne, ⟨a1, a2⟩, b1, b2⟩ := P.two hM hb ∅ (by simpa using P.size)
    exact near_four (SevenRowsNear.rk_ne hne) (a2.low v) (b2.low v) (h1 _ (hH g (hi g a1.2) a1.1) (foll_of hn hc a1.1)).1
      (h1 _ (hH g' (hi g' b1.2) b1.1) (foll_of hn hc b1.1)).1
  by_contra hX
  obtain ⟨g, g', hne, s1, s2⟩ := P.pair hM hb
  -- the exact followers are off their rows by the same height
  have key : ∀ {g}, Spot e col Ξ x b g → off (palette col) X (((x g).1, (x g).2 - v), col g) = Ξ - v - X := fun {g} hg => by
    have k1 : (1 : ℝ) ≤ rk (palette col) (col g) := by exact_mod_cast rk_pos (mem_palette col g)
    have h3 := (h1 _ (hH g (hi g hg.1.2) hg.1.1.1) (foll_of hn hc hg.1.1.1)).1
    have e1 : off (palette col) X (((x g).1, (x g).2 - v), col g) = (x g).2 - v - (X - ((rk (palette col) (col g) : ℝ) + 1 / 2)) := rfl
    rw [e1] at h3 ⊢
    rcases hg.low v with h | h
    · rw [h, abs_le] at h3
      linarith [h3.2]
    · rw [h]; ring
  have no : Ξ - v - X ≠ 0 := fun h => hX (by linarith)
  have m1 := hH g (hi g s1.1.2) s1.1.1.1
  have m2 := hH g' (hi g' s2.1.2) s2.1.1.1
  have f1 := foll_of hn hc s1.1.1.1
  have f2 := foll_of hn hc s2.1.1.1
  have o1 : off (palette col) X (((x g).1, (x g).2 - v), col g) ≠ 0 := by rw [key s1]; exact no
  have o2 : off (palette col) X (((x g').1, (x g').2 - v), col g') ≠ 0 := by rw [key s2]; exact no
  have ec : col g = col g' := h2 _ m1 _ m2 f1 f2 o1 o2
  obtain ⟨β, hβ, c1, d1⟩ := (h1 _ m1 f1).2 o1
  obtain ⟨β', hβ', c2, d2⟩ := (h1 _ m2 f2).2 o2
  rw [key s1] at d1
  rw [key s2] at d2
  have d1 : (Ξ - v - X < 0 ∧ Own β (x g).1) ∨ (0 < Ξ - v - X ∧ ¬ Own β (x g).1) := d1
  have d2 : (Ξ - v - X < 0 ∧ Own β' (x g').1) ∨ (0 < Ξ - v - X ∧ ¬ Own β' (x g').1) := d2
  rw [at_col hn hc s1.1.1.1] at d1
  rw [at_col hn hc s2.1.1.1] at d2
  -- both call the same base
  have eb : β = β' := by
    rcases d1 with ⟨d0, d1⟩ | ⟨d0, d1⟩ <;> rcases d2 with ⟨d0', d2⟩ | ⟨d0', d2⟩
    · exact (own_unique hβ hb (on_col g) d1 s1.1.2).trans (own_unique hβ' hb (on_col g') d2 s2.1.2).symm
    · linarith
    · linarith
    · have n1 : β ≠ b := fun h => d1 (h ▸ s1.1.2)
      have n2 : β' ≠ b := fun h => d2 (h ▸ s2.1.2)
      rcases (base_even hodd).1 hb with h | h <;> rcases (base_even hodd).1 hβ with h' | h' <;> rcases (base_even hodd).1 hβ' with h'' | h'' <;>
        first | exact h'.trans h''.symm | exact absurd (h'.trans h.symm) n1 | exact absurd (h''.trans h.symm) n2
  subst eb
  have l1 : |(x g).1 - β| ≤ |(x g').1 - β| := c1 _ m2 f2 ec.symm
  have l2 : |(x g').1 - β| ≤ |(x g).1 - β| := c2 _ m1 f1 ec
  rw [at_col hn hc s1.1.1.1, at_col hn hc s2.1.1.1] at l1 l2
  exact hne (dist_inj hn hodd hβ (le_antisymm l1 l2))

/-- **In a `Mixed` team these places read `Ξ` only.** -/
theorem reads_spare (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hM : Mixed e col) (h : ∀ b, Base n b → ∃ W q, Spare e col Ξ x b W q) :
    Reads e col Ξ x := by
  refine ⟨fun {i v X S} hV hX => ?_, fun {b i v X} hb hl hG => ?_, fun {i v X R} hH hP => ?_, fun {H} hH => ?_⟩
  · obtain ⟨b, hb, hi⟩ := other_half (e := e) hn hodd i
    obtain ⟨W, q, P⟩ := h b hb
    rcases hX with hX | ⟨hf, -⟩
    · by_cases hall : ∀ g, Fol e g → Own b (colOf e g) → Good (palette col) X (((x g).1, (x g).2 - v), col g)
      · obtain ⟨g, g', -, hne, ⟨a1, a2⟩, b1, b2⟩ := P.two hM hb ∅ (by simpa using P.size)
        obtain ⟨k1, k2⟩ := near_two (SevenRowsNear.rk_ne hne) (a2.low v) (b2.low v) (hall g a1.1 a1.2) (hall g' b1.1 b1.2)
        obtain ⟨j, -, hj⟩ := P.exact hM hb i
        exact spot_pin hj (hall j hj.1.1.1 hj.1.2) (by linarith) (by linarith)
      · push Not at hall
        obtain ⟨d, d1, d2, d3⟩ := hall
        have good : ∀ {g}, g ≠ d → Fol e g → Own b (colOf e g) → Good (palette col) X (((x g).1, (x g).2 - v), col g) := fun {g} hgd g1 g2 =>
          by_contra fun hno => hgd (desc_one hn hc hb hV hX g1 (hi g g2) g2 hno d1 (hi d d2) d2 d3)
        obtain ⟨j, hjd, hj⟩ := P.exact hM hb d
        have hjG := good hjd hj.1.1.1 hj.1.2
        by_cases hW : W.card ≤ 1
        · obtain ⟨g, g', ⟨n1, n2⟩, hne, ⟨a1, a2⟩, b1, b2⟩ := P.two hM hb {d} (by rw [Finset.card_singleton]; omega)
          obtain ⟨k1, k2⟩ := near_two (SevenRowsNear.rk_ne hne) (a2.low v) (b2.low v) (good (fun h => n1 (Finset.mem_singleton.2 h)) a1.1 a1.2)
            (good (fun h => n2 (Finset.mem_singleton.2 h)) b1.1 b1.2)
          exact spot_pin hj hjG (by linarith) (by linarith)
        · obtain ⟨l, hl, a0, a1, a2⟩ := desc_lead hn hodd hc hb hV hX d1 (hi d d2) d2 d3
          obtain ⟨k1, k2⟩ := (P.band (by omega) l hl).near a0 a1 a2
          exact spot_pin hj hjG k1 k2
    · refine off_fix hn hodd hc hM hb P hi (fun g hgi hg => shown hn hc hV hg hgi) (fun p hp hF => ⟨(hf p hp hF).1, fun h => ?_⟩)
        fun p hp p' hp' hF hF' h h' => ((hf p' hp' hF').2 h').1 p hp hF h
      obtain ⟨b, -, -, -, -, hC⟩ := ((hf p hp hF).2 h).2.1
      exact ⟨b, hC⟩
  · obtain ⟨W, q, P⟩ := h b hb
    have good : ∀ {g}, g ≠ i → Fol e g → Own b (colOf e g) → Good (palette col) X (((x g).1, (x g).2 - v), col g) := fun {g} hgi g1 g2 =>
      hG g hgi g1 (foll_of hn hc g1) (by rw [at_col hn hc g1]; exact g2)
    obtain ⟨j, hji, hj⟩ := P.exact hM hb i
    have hjG := good hji hj.1.1.1 hj.1.2
    by_cases hW : W.card ≤ 1
    · obtain ⟨g, g', ⟨n1, n2⟩, hne, ⟨a1, a2⟩, b1, b2⟩ := P.two hM hb {i} (by rw [Finset.card_singleton]; omega)
      obtain ⟨k1, k2⟩ := near_two (SevenRowsNear.rk_ne hne) (a2.low v) (b2.low v) (good (fun h => n1 (Finset.mem_singleton.2 h)) a1.1 a1.2)
        (good (fun h => n2 (Finset.mem_singleton.2 h)) b1.1 b1.2)
      exact spot_pin hj hjG (by linarith) (by linarith)
    by_cases hF : Fol e i
    · obtain ⟨l, h3, a0, a1, a2⟩ := hl hF
      obtain ⟨k1, k2⟩ := (P.band (by omega) l h3).near a0 a1 a2
      exact spot_pin hj hjG k1 k2
    · have ni : ∀ {g}, Fol e g → g ≠ i := fun hg h => hF (h ▸ hg)
      obtain ⟨g, g', -, hne, ⟨a1, a2⟩, b1, b2⟩ := P.two hM hb ∅ (by simpa using P.size)
      obtain ⟨k1, k2⟩ := near_two (SevenRowsNear.rk_ne hne) (a2.low v) (b2.low v) (good (ni a1.1) a1.1 a1.2) (good (ni b1.1) b1.1 b1.2)
      exact spot_pin hj hjG (by linarith) (by linarith)
  · obtain ⟨b, hb, hi⟩ := other_half (e := e) hn hodd i
    obtain ⟨W, q, P⟩ := h b hb
    exact off_fix hn hodd hc hM hb P hi (fun g hgi _ => hH g hgi) (fun p hp hF => hP.1.2.1 p hp hF)
      fun p hp p' hp' hF hF' => hP.2 p hp p' hp' hF hF'
  · obtain ⟨b, hb⟩ := exists_base n
    obtain ⟨W, q, P⟩ := h b hb
    have hh : ∀ {g}, Fol e g → (x g).2 = H := fun hg => hH.1 _ ((fol_iff hn hc).1 hg)
    obtain ⟨g, g', -, hne, ⟨a1, a2⟩, b1, b2⟩ := P.two hM hb ∅ (by simpa using P.size)
    obtain ⟨k1, k2⟩ := near_two (X := H - 0) (SevenRowsNear.rk_ne hne) (a2.low 0) (b2.low 0) (.inl (by rw [hh a1.1])) (.inl (by rw [hh b1.1]))
    obtain ⟨j, -, hj⟩ := P.exact hM hb ⟨0, by omega⟩
    have := spot_pin (v := 0) (X := H) hj (.inl (by show (x j).2 - 0 = H; rw [hh hj.1.1.1, sub_zero])) (by linarith) (by linarith)
    linarith

/-- The nearest follower of a half is unique. -/
theorem first_eq {q' : Fin n} (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (h : SevenLateLow.First e b q) (h' : SevenLateLow.First e b q') : q = q' :=
  dist_inj hn hodd hb (le_antisymm (h.2 q' h'.1.1 h'.1.2) (h'.2 q h.1.1 h.1.2))

end grid

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H b : ℝ}
  {s t T : ℕ} {Y : ℝ → ℝ} {G : ℝ → Option (Fin w.1.n)}

/-- Before a follower is low. -/
theorem reads_high (D : Even r α c e) (hM : Mixed e w.1.col) (h : SevenLateLow.High e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)) :
    Reads e w.1.col Ξ (placesAt r α c t) := by
  refine reads_spare D.n5 D.even (D.cells t) hM fun b hb => ?_
  obtain ⟨q, hq⟩ := first_ex hM.varied hb ⟨0, by have := D.n5; omega⟩
  set W := Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ Off Ξ (placesAt r α c t) (aimsAt r α c t) f with hW
  have cW : W.card ≤ 1 := Finset.card_le_one.2 fun f hf g hg =>
    h.most b f g hb (Finset.mem_filter.1 hf).2.1 (Finset.mem_filter.1 hg).2.1 (Finset.mem_filter.1 hf).2.2 (Finset.mem_filter.1 hg).2.2
  exact ⟨W, q, fun f h1 h2 h3 _ => .inl (by_contra fun h4 => h3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨h1, h2⟩, .inl h4⟩)), by omega,
    hq.not_far D.n5 D.even hb, fun h => by omega⟩

/-- The exceptions of a half in the states after a follower is low: one on its way, and one called to a wrong row. -/
theorem spare_low {L : Fin w.1.n → Prop} {q : Fin w.1.n} (hq : ¬ Ex e w.1.col b q)
    (hone : ∀ f g, (Fol e f ∧ Own b (colOf e f) ∧ L f) → (Fol e g ∧ Own b (colOf e g) ∧ L g) →
      SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f → SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) g → f = g)
    (hL : ∀ f, Fol e f → Own b (colOf e f) → G b ≠ some f → f ≠ q → L f)
    (hband : ∀ l, Leads (placesAt r α c t) b l → G b ≠ none → Band b Ξ (placesAt r α c t l)) :
    ∃ W, Spare e w.1.col Ξ (placesAt r α c t) b W q := by
  set M := Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f) ∧ L f) ∧ SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f with hM
  set A := Finset.univ.filter fun f => G b = some f with hA
  have cM : M.card ≤ 1 := Finset.card_le_one.2 fun f hf g hg =>
    hone f g (Finset.mem_filter.1 hf).2.1 (Finset.mem_filter.1 hg).2.1 (Finset.mem_filter.1 hf).2.2 (Finset.mem_filter.1 hg).2.2
  have cA : A.card ≤ 1 := Finset.card_le_one.2 fun f hf g hg =>
    Option.some.inj ((Finset.mem_filter.1 hf).2.symm.trans (Finset.mem_filter.1 hg).2)
  have cU := Finset.card_union_le M A
  refine ⟨M ∪ A, fun f h1 h2 hW hfq => ?_, by omega, hq, fun h2 l hl => hband l hl fun hG => ?_⟩
  · rw [Finset.mem_union, not_or] at hW
    have hf := hL f h1 h2 (fun h => hW.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) hfq
    by_cases h3 : (placesAt r α c t f).2 = Ξ ∧ (aimsAt r α c t f).2 = Ξ
    · exact .inl h3.1
    · by_cases h4 : AtRow e w.1.col Ξ (placesAt r α c t) f
      · exact .inr h4
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨h1, h2, hf⟩, h3, h4⟩) hW.1
  · have : A = ∅ := Finset.filter_eq_empty_iff.2 fun f _ h => by rw [hG] at h; exact absurd h.symm (Option.some_ne_none _)
    rw [this, Finset.union_empty] at h2
    omega

/-- After a follower is low, from a start without a low follower. -/
theorem reads_later (D : Even r α c e) (hM : Mixed e w.1.col) (L : Later r α c e Ξ G t) : Reads e w.1.col Ξ (placesAt r α c t) := by
  refine reads_spare D.n5 D.even (D.cells t) hM fun b hb => ?_
  obtain ⟨q, hq⟩ := first_ex hM.varied hb ⟨0, by have := D.n5; omega⟩
  have loose : ∀ f, Fol e f → Own b (colOf e f) → G b ≠ some f → f ≠ q → SevenLateLow.Loose e G f := fun f _ h2 h3 h4 => ⟨fun b' h => by
      obtain ⟨a1, a2⟩ := L.once b' f h
      obtain rfl := own_unique a1 hb (on_col f) a2 h2
      exact h3 h, fun b' hb' h => by
      obtain rfl := own_unique hb' hb (on_col f) h.1.2 h2
      exact h4 (first_eq D.n5 D.even hb h hq)⟩
  obtain ⟨W, h⟩ := spare_low (hq.not_far D.n5 D.even hb) (fun f g => L.one b f g hb) loose fun l hl h => (L.band b l hl h).start
  exact ⟨W, q, h⟩

/-- From a start with a low follower. -/
theorem reads_after (D : Even r α c e) (hM : Mixed e w.1.col) (L : AfterCall r α c e Ξ Y G t) : Reads e w.1.col Ξ (placesAt r α c t) := by
  refine reads_spare D.n5 D.even (D.cells t) hM fun b hb => ?_
  obtain ⟨q, hq⟩ := first_ex hM.varied hb ⟨0, by have := D.n5; omega⟩
  have free : ∀ f, Fol e f → Own b (colOf e f) → G b ≠ some f → f ≠ q → Free G f := fun f _ h2 h3 _ b' h => by
    obtain ⟨a1, p, a2, -⟩ := L.once b' f h
    obtain rfl := own_unique a1 hb (on_col f) a2.2.1 h2
    exact h3 h
  obtain ⟨W, h⟩ := spare_low (hq.not_far D.n5 D.even hb) (fun f g => L.one b f g hb) free fun l hl h => (L.band b l hl h).start
  exact ⟨W, q, h⟩

/-- **Item (1).**  `Mixed` teams, even `n`, an admitted run from a frame, any idle `OnRows` start: as long as the start is open, every view reads `Ξ`,
and the followers are between the lowest row and `Ξ`. -/
theorem reads_open (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hM : Mixed e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) : ∀ t ≤ T,
    Reads e w.1.col Ξ (placesAt r α c t) ∧ Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) := by
  have noW : ∀ t ≤ T, ¬ ∃ h, WaitX (placesAt r α c t) h := fun t ht => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv ht
  by_cases hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4
  · obtain ⟨Y, L₀⟩ := AfterCall.init D h0 hlow
    have key : ∀ t ≤ T, ∃ G, AfterCall r α c e Ξ Y G t := fun t => by
      induction t with
      | zero => exact fun _ => ⟨_, L₀⟩
      | succ t ih =>
        intro ht
        obtain ⟨G, L⟩ := ih (by omega)
        exact L.next_reads D (reads_after D hM L) (noW t (by omega))
    intro t ht
    obtain ⟨G, L⟩ := key t ht
    exact ⟨reads_after D hM L, L.held⟩
  · have hhigh : ∀ f, Fol e f → Ξ - 5 / 4 < (placesAt r α c 0 f).2 := fun f hf => not_le.1 fun h => hlow ⟨f, hf, h⟩
    have key : ∀ t ≤ T, Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) ∧
        ((SevenLateLow.High e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) ∧ ∀ f, Fol e f → Ξ - 5 / 4 < (placesAt r α c t f).2) ∨ ∃ G, Later r α c e Ξ G t) := fun t => by
      induction t with
      | zero =>
        rw [SevenRowsNear.aims_start D]
        exact fun _ => ⟨fun f hf => ⟨h0.span f hf, h0.span f hf, .inl le_rfl⟩, .inl ⟨.init h0 hhigh, hhigh⟩⟩
      | succ t ih =>
        intro ht
        have hW := noW t (by omega)
        obtain ⟨hH, ⟨h, high⟩ | ⟨G, L⟩⟩ := ih (by omega)
        · have hA := reads_high D hM h
          have hH' := hH.next_reads D hA hW
          have h' := h.next_reads D hM.varied hA hW hH high
          refine ⟨hH', ?_⟩
          by_cases hlow : ∃ f, Fol e f ∧ (placesAt r α c (t + 1) f).2 ≤ Ξ - 5 / 4
          · exact .inr ⟨_, h'.later D hM.varied hH' hlow⟩
          · exact .inl ⟨h', fun f hf => not_le.1 fun h => hlow ⟨f, hf, h⟩⟩
        · obtain ⟨G', L'⟩ := L.next_reads D (reads_later D hM L) hW
          exact ⟨L'.held, .inr ⟨G', L'⟩⟩
    intro t ht
    obtain ⟨hH, ⟨h, -⟩ | ⟨G, L⟩⟩ := key t ht
    · exact ⟨reads_high D hM h, hH⟩
    · exact ⟨reads_later D hM L, hH⟩

/-- **Item (2)**: even `n`, a `Mixed` team, an admitted run from a frame, any idle `OnRows` start.  Within `SevenLateLow.openEpochs n N size` epochs from
the frame the start of our revised program is over. -/
theorem over_from_frame {N : ℕ} (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hM : Mixed e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLateLow.openEpochs w.1.n N (SevenStartEnds.size δ w.1)) 0 T) : ∃ t ≤ T, Over r α c t :=
  SevenLateLow.over_of_going (fun hOv => ⟨D, hFr, hM.varied, hOv, fun t ht => (reads_open D hFr hM hOv h0 t ht).1,
    fun t ht => (reads_open D hFr hM hOv h0 t ht).2, hH⟩) hN hE

end runs

/-! ## The class is larger: 16 robots -/

/-- Sixteen robots of three colours: from each base to the middle the followers have the colours `0, 1, 2, 0, 1, 2, 0`; the leaders have colour `0`. -/
def tint (j : Fin 16) : Fin 3 :=
  if (j : ℕ) = 0 ∨ (j : ℕ) = 15 then 0 else if (j : ℕ) ≤ 7 then ⟨((j : ℕ) + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ else ⟨(17 - (j : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩

theorem half16 : half 16 = 15 / 2 := by unfold half; norm_num

theorem even16 : ¬ Odd 16 := by decide

theorem base16 (b : ℝ) : Base 16 b ↔ b = 15 / 2 ∨ b = -(15 / 2) := by rw [base_even even16, half16]

theorem seat16 (j : Fin 16) : colOf (Equiv.refl _) j = ((j : ℕ) : ℝ) - 15 / 2 := by
  show ((j : ℕ) : ℝ) - half 16 = _; rw [half16]

theorem fol16 {j : Fin 16} : Fol (Equiv.refl _) j ↔ (j : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 15 := by
  unfold Fol
  rw [seat16, base16, not_or, and_comm]
  refine and_congr (not_congr ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩) (not_congr ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩)
  · have : ((j : ℕ) : ℝ) = (0 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((j : ℕ) : ℝ) = (15 : ℕ) := by push_cast; linarith
    exact_mod_cast this

theorem own16_l {j : Fin 16} (h : (j : ℕ) ≤ 7) : Own (-(15 / 2)) (colOf (Equiv.refl _) j) := by
  have : ((j : ℕ) : ℝ) ≤ 7 := by exact_mod_cast h
  rw [seat16]; unfold Own; nlinarith

theorem own16_r {j : Fin 16} (h : 8 ≤ (j : ℕ)) : Own (15 / 2) (colOf (Equiv.refl _) j) := by
  have : (8 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
  rw [seat16]; unfold Own; nlinarith

theorem far16 {j : Fin 16} (h : 4 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 11) : Far (Equiv.refl _) tint j := by
  have key : ∀ j : Fin 16, 4 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 11 → ((j : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 15) ∧
      (∃ g : Fin 16, ((g : ℕ) ≠ 0 ∧ (g : ℕ) ≠ 15) ∧ tint g = tint j ∧ (g : ℕ) < j) ∧
        ∃ g : Fin 16, ((g : ℕ) ≠ 0 ∧ (g : ℕ) ≠ 15) ∧ tint g = tint j ∧ (j : ℕ) < g := by decide
  obtain ⟨h0, ⟨g, g1, g2, g3⟩, g', k1, k2, k3⟩ := key j h
  refine ⟨fol16.2 h0, fun b hb => ?_⟩
  rcases (base16 b).1 hb with rfl | rfl
  · refine ⟨g', fol16.2 k1, k2, ?_⟩
    have a1 : ((j : ℕ) : ℝ) < ((g' : ℕ) : ℝ) := by exact_mod_cast k3
    have a2 : ((g' : ℕ) : ℝ) ≤ 15 := by exact_mod_cast (show (g' : ℕ) ≤ 15 by omega)
    rw [seat16, seat16, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · refine ⟨g, fol16.2 g1, g2, ?_⟩
    have a1 : ((g : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast g3
    have a2 : (0 : ℝ) ≤ ((g : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [seat16, seat16, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- **This team is `Mixed` and not `Rich`**: 16 robots are too few for `Rich` (`SevenNotFull.rich_eighteen`). -/
theorem mixed16 : Mixed (Equiv.refl _) tint ∧ ¬ Rich (Equiv.refl _) tint := by
  refine ⟨?_, fun h => absurd (SevenNotFull.rich_eighteen (by norm_num) even16 h) (by norm_num)⟩
  have big : ∀ {b : ℝ}, Base 16 b → ∃ S : Finset (Fin 16), (∀ f ∈ S, Fol (Equiv.refl _) f ∧ Own b (colOf (Equiv.refl _) f)) ∧
      (∀ c, 4 ≤ (S.filter fun f => tint f ≠ c).card) ∧ ∃ R : Finset (Fin 16), (∀ f ∈ R, Ex (Equiv.refl _) tint b f) ∧ R.card = 4 ∧
        ∀ c, 2 ≤ (R.filter fun f => tint f ≠ c).card := fun {b} hb => by
    rcases (base16 b).1 hb with rfl | rfl
    · have k1 : ∀ f ∈ ({8, 9, 10, 11, 12, 13, 14} : Finset (Fin 16)), ((f : ℕ) ≠ 0 ∧ (f : ℕ) ≠ 15) ∧ 8 ≤ (f : ℕ) := by decide
      have k2 : ∀ f ∈ ({8, 9, 10, 11} : Finset (Fin 16)), (4 ≤ (f : ℕ) ∧ (f : ℕ) ≤ 11) ∧ 8 ≤ (f : ℕ) := by decide
      exact ⟨_, fun f hf => ⟨fol16.2 (k1 f hf).1, own16_r (k1 f hf).2⟩, by decide, _, fun f hf => ⟨far16 (k2 f hf).1, own16_r (k2 f hf).2⟩, by decide, by decide⟩
    · have k1 : ∀ f ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 16)), ((f : ℕ) ≠ 0 ∧ (f : ℕ) ≠ 15) ∧ (f : ℕ) ≤ 7 := by decide
      have k2 : ∀ f ∈ ({4, 5, 6, 7} : Finset (Fin 16)), (4 ≤ (f : ℕ) ∧ (f : ℕ) ≤ 11) ∧ (f : ℕ) ≤ 7 := by decide
      exact ⟨_, fun f hf => ⟨fol16.2 (k1 f hf).1, own16_l (k1 f hf).2⟩, by decide, _, fun f hf => ⟨far16 (k2 f hf).1, own16_l (k2 f hf).2⟩, by decide, by decide⟩
  refine ⟨fun b hb c => ?_, fun b hb => ?_, fun b hb c => ?_⟩ <;> obtain ⟨S, s1, s2, R, r1, r2, r3⟩ := big hb
  · exact (s2 c).trans (Finset.card_le_card fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ _, s1 f (Finset.mem_filter.1 hf).1, (Finset.mem_filter.1 hf).2⟩)
  · exact r2.symm.le.trans (Finset.card_le_card fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ _, r1 f hf⟩)
  · exact (r3 c).trans (Finset.card_le_card fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ _, r1 f (Finset.mem_filter.1 hf).1, (Finset.mem_filter.1 hf).2⟩)

/-! ## The other side: a half with at most two followers outside one colour -/

section poor

variable {n m : ℕ}

/-- **A poor half**: at most two followers of the half of `b` have another colour than `c`. -/
def Poor (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b : ℝ) (c : Fin m) : Prop :=
  (Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ col f ≠ c).card ≤ 2

/-- Folded grid places as points of the plane, with spacing `1` about the line `x = 0`. -/
def points (x : Fin n → ℝ × ℝ) (i : Fin n) : P := pt (unfold n (x i).1) (x i).2

theorem fold_points (hn : 5 ≤ n) {x : Fin n → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) (i : Fin n) : fold n ((points x i 0 - 0) / 1) = (x i).1 := by
  rw [sub_zero, div_one]; unfold points; rw [pt_zero]; exact fold_unfold hn i.isLt (hc i)

theorem shape_points (hn : 5 ≤ n) {x : Fin n → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) : shape n 1 0 (points x) = x := funext fun j => by
  show (fold n ((points x j 0 - 0) / 1), (points x j 1 - 0) / 1) = _
  rw [fold_points hn hc, sub_zero, div_one]; unfold points; rw [pt_one]

theorem framed_points (hn : 5 ≤ n) {x : Fin n → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) : Framed 1 0 (points x) (points x) :=
  ⟨one_pos, Equiv.refl _, fun i => by rw [fold_points hn hc]; exact ⟨hc i, hc i⟩⟩

theorem points_inj (hn : 5 ≤ n) {x : Fin n → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) : Function.Injective (points x) := fun _ _ h =>
  (framed_points hn hc).inj hn (congrArg (fun q : P => q 0) h)

/-- The world of the team `col` that starts at the grid places `x`. -/
abbrev team (hn : 5 ≤ n) (col : Fin n → Fin m) (ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (x : Fin n → ℝ × ℝ) (hc : Cells x (Equiv.refl _)) : SepWorld :=
  ⟨⟨n, m, col, points x⟩, ⟨by show 0 < n; omega, points_inj hn hc, ht⟩⟩

/-- **The start**: `X` is the row of `c`.  In the half of `b` all followers but `i` are at `X`, and the leader is inside, `1/6` below `X`; all others
are on `0`, and the other leader is outside its base. -/
def trap (b X : ℝ) (i j : Fin n) : ℝ × ℝ :=
  if Base n (colOf (Equiv.refl _) j) then
    (colOf (Equiv.refl _) j + Real.sign (colOf (Equiv.refl _) j) * (if colOf (Equiv.refl _) j = b then -(1 / 6) else 1 / 4),
      if colOf (Equiv.refl _) j = b then X - 1 / 6 else 0)
  else (colOf (Equiv.refl _) j, if j ≠ i ∧ Own b (colOf (Equiv.refl _) j) then X else 0)

variable {b X : ℝ} {i : Fin n}

theorem trap_foll {j : Fin n} (h : Fol (Equiv.refl _) j) :
    trap b X i j = (colOf (Equiv.refl _) j, if j ≠ i ∧ Own b (colOf (Equiv.refl _) j) then X else 0) := ite_eq_right h

theorem trap_cells (hn : 5 ≤ n) (hodd : ¬ Odd n) : Cells (trap (n := n) b X i) (Equiv.refl _) := fun j => by
  show Sel (Base n (colOf (Equiv.refl _) j)) (Wide (trap b X i j).1 (colOf (Equiv.refl _) j)) ((trap b X i j).1 = colOf (Equiv.refl _) j)
  by_cases h : Base n (colOf (Equiv.refl _) j)
  · refine .inl ⟨h, ?_⟩
    have h0 : colOf (Equiv.refl _) j ≠ 0 := ne_zero hn hodd h
    unfold trap Wide
    rw [ite_eq_left h, ite_eq_right h0]
    have hs := sign_sq h0
    have e : ∀ z : ℝ, Real.sign (colOf (Equiv.refl _) j) * (colOf (Equiv.refl _) j + Real.sign (colOf (Equiv.refl _) j) * z - colOf (Equiv.refl _) j) = z :=
      fun z => by linear_combination z * hs
    simp only [e]
    split_ifs <;> norm_num
  · exact .inr ⟨h, by rw [trap_foll h]⟩

/-- The column of a base is the column of a robot. -/
theorem lead_at (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) : ∃ l : Fin n, colOf (Equiv.refl _) l = b := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  rcases (base_even hodd).1 hb with rfl | rfl
  · refine ⟨⟨n - 1, by omega⟩, ?_⟩
    show (((n - 1 : ℕ) : ℝ)) - half n = half n
    rw [Nat.cast_sub (by omega), hh]; push_cast; ring
  · refine ⟨⟨0, by omega⟩, ?_⟩
    show (((0 : ℕ) : ℝ)) - half n = -half n
    push_cast; ring

theorem trap_leads (hn : 5 ≤ n) (hodd : ¬ Odd n) {b' : ℝ} (hb : Base n b') {l : Fin n} (hl : colOf (Equiv.refl _) l = b') :
    Leads (trap (n := n) b X i) b' l ∧ offs b' (trap b X i l).1 = (if b' = b then -(1 / 6) else 1 / 4) ∧
      (trap b X i l).2 = if b' = b then X - 1 / 6 else 0 := by
  have h0 := ne_zero hn hodd hb
  subst hl
  have e : trap b X i l = (colOf (Equiv.refl _) l + Real.sign (colOf (Equiv.refl _) l) * (if colOf (Equiv.refl _) l = b then -(1 / 6) else 1 / 4),
      if colOf (Equiv.refl _) l = b then X - 1 / 6 else 0) := ite_eq_left hb
  refine ⟨(Settle.lead_iff hn (trap_cells hn hodd)).2 ⟨hb, rfl⟩, ?_, by rw [e]⟩
  rw [e]
  unfold offs
  rw [ite_eq_right h0]
  linear_combination (if colOf (Equiv.refl _) l = b then -(1 / 6 : ℝ) else 1 / 4) * sign_sq h0

/-- Two robots cover a set of at most two. -/
theorem cover_two (hn : 5 ≤ n) {S : Finset (Fin n)} (h : S.card ≤ 2) : ∃ g i, ∀ f ∈ S, f = g ∨ f = i := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
  · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, fun f hf => absurd hf (Finset.notMem_empty f)⟩
  have h1 : (S.erase g).card ≤ 1 := by rw [Finset.card_erase_of_mem hg]; omega
  rcases (S.erase g).eq_empty_or_nonempty with h2 | ⟨i, hi⟩
  · exact ⟨g, g, fun f hf => .inl (by_contra fun h3 => Finset.notMem_empty f (h2 ▸ Finset.mem_erase.2 ⟨h3, hf⟩))⟩
  · exact ⟨g, i, fun f hf => or_iff_not_imp_left.2 fun h3 => Finset.card_le_one.1 h1 f (Finset.mem_erase.2 ⟨h3, hf⟩) i hi⟩

/-- **The counterexample.**  Every even team with a poor half has a start, a frame of the model with all robots idle and the followers `OnRows`, such
that in every admitted run of the program from it the start is open at time `0` and `Reads` fails there: for one robot the
hypotheses of the field `own` hold with the row of `c` in place of `Ξ`.  No signal and no wrong move is claimed.  (And there is an admitted run.) -/
theorem poor_fails (hn : 5 ≤ n) (hodd : ¬ Odd n) {col : Fin n → Fin m} (h2 : ∃ i j, col i ≠ col j) (ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hb : Base n b) {c : Fin m} (hc : c ∈ palette col) (hP : Poor (Equiv.refl _) col b c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : Fin n → ℝ × ℝ) (hx : Cells x (Equiv.refl _)),
      (∃ r : SepERun (axesAt δ) program (team hn col ht x hx).1 (team hn col ht x hx).junk, EAdmitted (axesAt δ) (team hn col ht x hx).1 r) ∧
      ∀ r : SepERun (axesAt δ) program (team hn col ht x hx).1 (team hn col ht x hx).junk, EAdmitted (axesAt δ) (team hn col ht x hx).1 r →
        Even r 1 0 (Equiv.refl _) ∧ IsFrame n 1 0 (Finset.univ.image (points x)) ∧ OnRows (Equiv.refl _) col 0 (placesAt r 1 0 0) ∧
          ¬ Over r 1 0 0 ∧ ¬ Reads (Equiv.refl _) col 0 (placesAt r 1 0 0) := by
  obtain ⟨g, i, hgi⟩ := cover_two hn hP
  set X : ℝ := 0 - ((rk (palette col) c : ℝ) + 1 / 2) with hX
  have k1 : (1 : ℝ) ≤ rk (palette col) c := by exact_mod_cast rk_pos hc
  have k2 : (rk (palette col) c : ℝ) ≤ (palette col).card := by exact_mod_cast Finset.card_filter_le _ _
  have hx : Cells (trap (n := n) b X i) (Equiv.refl _) := trap_cells hn hodd
  refine ⟨trap b X i, hx, exists_admitted (axesAt δ) program _ _ (by show 0 < n; omega), fun r hr => ?_⟩
  have hF : IsFrame n 1 0 (Finset.univ.image (points (trap (n := n) b X i))) := (framed_points hn hx).isFrame
  have e0 : placesAt r 1 0 0 = trap b X i := by
    show shape n 1 0 (r.posAt 0) = _
    rw [start_at hr]; exact shape_points hn hx
  have D : Even r 1 0 (Equiv.refl _) := by
    obtain ⟨e, D⟩ := even_of (w := team hn col ht _ hx) hδ hr hn h2 hodd hF
    have : e = Equiv.refl _ := Equiv.ext fun j => Fin.ext (by
      have h1 : FCol n (e j) (placesAt r 1 0 0 j).1 := D.cells 0 j
      rw [e0] at h1
      exact h1.index hn (hx j))
    rwa [this] at D
  have ea : shape n 1 0 (aimAt r 0) = trap b X i := (SevenRowsNear.aims_start D).trans e0
  have ep : shape n 1 0 (r.posAt 0) = trap b X i := e0
  obtain ⟨l, hl⟩ := lead_at hn hodd hb
  obtain ⟨l1, l2, l3⟩ := trap_leads (X := X) (i := i) (b := b) hn hodd hb hl
  rw [ite_eq_left rfl] at l2 l3
  refine ⟨D, hF, ?_, ?_, ?_⟩
  · rw [e0]
    refine ⟨fun b' hb' => ⟨g, fun f hf ho hfg => ?_⟩, fun f hf => ?_⟩
    · by_cases h : f ≠ i ∧ Own b (colOf (Equiv.refl _) f)
      · refine .inr (at_row ?_)
        have hcf : col f = c := by_contra fun h' => (hgi f (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hf, h.2⟩, h'⟩)).elim hfg h.1
        rw [trap_foll hf, rowOf_eq, hcf]
        exact ite_eq_left h
      · left
        rw [trap_foll hf]
        exact ite_eq_right h
    · rw [trap_foll hf]
      show 0 - _ - 1 ≤ (if _ then X else 0) ∧ (if _ then X else 0) ≤ (0 : ℝ)
      split_ifs <;> constructor <;> linarith
  · obtain ⟨b', hb', hne⟩ : ∃ b', Base n b' ∧ b' ≠ b := by
      have h0 := half_pos hn
      rcases (base_even hodd).1 hb with rfl | rfl
      · exact ⟨-half n, (base_even hodd).2 (.inr rfl), by intro h'; linarith⟩
      · exact ⟨half n, (base_even hodd).2 (.inl rfl), by intro h'; linarith⟩
    obtain ⟨l', hl'⟩ := lead_at hn hodd hb'
    obtain ⟨m1, m2, -⟩ := trap_leads (X := X) (i := i) (b := b) hn hodd hb' hl'
    rw [ite_eq_right hne] at m2
    rintro (h | h | ⟨H, -, -, h⟩)
    · have h := (h.2 (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩).1 b' hb' _ (Finset.mem_image_of_mem _ (Finset.mem_univ l'))
      simp only [zero_mul, add_zero] at h
      rw [show shape (team hn col ht _ hx).1.n 1 0 (r.posAt 0) = trap b X i from ep] at h
      refine (h m1.2).2 ?_
      have h0 := ne_zero hn hodd hb'
      unfold offs at m2
      rw [ite_eq_right h0] at m2
      unfold Outside
      rw [ite_eq_right h0, m2]; norm_num
    · have h := (h b l (by rw [show shape (team hn col ht _ hx).1.n 1 0 (r.posAt 0) = trap b X i from ep]; exact l1)).1.1
      rw [show shape (team hn col ht _ hx).1.n 1 0 (r.posAt 0) = trap b X i from ep, l2] at h
      norm_num at h
    · have h := (h b l (by rw [show shape (team hn col ht _ hx).1.n 1 0 (r.posAt 0) = trap b X i from ep]; exact l1)).1
      rw [show shape (team hn col ht _ hx).1.n 1 0 (r.posAt 0) = trap b X i from ep, l2] at h
      linarith [h.1, h.2]
  · rw [e0]
    intro hA
    have h := hA.own (i := i) (v := 0) (X := X) hb (fun _ => ⟨l, l1, by rw [l2]; norm_num, by rw [l3]; linarith, by rw [l3]; linarith⟩) fun f hfi hf _ ho => by
      left
      rw [trap_foll hf] at ho ⊢
      show (if _ then X else 0) - 0 = X
      rw [ite_eq_left ⟨hfi, ho⟩, sub_zero]
    linarith

/-- With at most eight robots every half is poor: the counterexample holds for **every** team of 6 or 8 robots. -/
theorem poor_eight (hn : 5 ≤ n) (hodd : ¬ Odd n) (h8 : n ≤ 8) (col : Fin n → Fin m) (hb : Base n b) : ∃ c ∈ palette col, Poor (Equiv.refl _) col b c := by
  set S := Finset.univ.filter fun f => Fol (Equiv.refl _) f ∧ Own b (colOf (Equiv.refl (Fin n)) f) with hS
  have cS : S.card ≤ 3 := by
    have hh : half n = ((n : ℝ) - 1) / 2 := rfl
    have inj : ∀ (φ : Fin n → ℕ), (∀ f ∈ S, φ f ∈ Finset.Icc 1 3) → (∀ f ∈ S, ∀ g ∈ S, φ f = φ g → f = g) → S.card ≤ 3 := fun φ h1 h2 =>
      (Finset.card_le_card_of_injOn φ h1 h2).trans (by decide)
    have fol : ∀ f ∈ S, (f : ℕ) ≠ 0 ∧ (f : ℕ) ≠ n - 1 := fun f hf => by
      have h1 := (Finset.mem_filter.1 hf).2.1
      refine ⟨fun h => h1 ((base_even hodd).2 (.inr ?_)), fun h => h1 ((base_even hodd).2 (.inl ?_))⟩
      · show ((f : ℕ) : ℝ) - half n = _; rw [h]; push_cast; ring
      · show ((f : ℕ) : ℝ) - half n = _; rw [h, Nat.cast_sub (by omega), hh]; push_cast; ring
    have ev : n % 2 = 0 := by rw [Nat.not_odd_iff_even] at hodd; exact Nat.even_iff.1 hodd
    rcases (base_even hodd).1 hb with rfl | rfl
    · refine inj (fun f => n - 1 - (f : ℕ)) (fun f hf => ?_) fun f _ g _ h => Fin.ext (by have h : n - 1 - (f : ℕ) = n - 1 - (g : ℕ) := h; omega)
      have h1 := fol f hf
      have h2 : 0 ≤ (((f : ℕ) : ℝ) - half n) * half n := (Finset.mem_filter.1 hf).2.2
      have h3 : half n ≤ ((f : ℕ) : ℝ) := by nlinarith [half_pos hn]
      have h4 : n ≤ 2 * (f : ℕ) + 1 := by exact_mod_cast (show (n : ℝ) ≤ 2 * ((f : ℕ) : ℝ) + 1 by rw [hh] at h3; linarith)
      exact Finset.mem_Icc.2 (by show 1 ≤ n - 1 - (f : ℕ) ∧ n - 1 - (f : ℕ) ≤ 3; omega)
    · refine inj (fun f => (f : ℕ)) (fun f hf => ?_) fun f _ g _ h => Fin.ext h
      have h1 := fol f hf
      have h2 : 0 ≤ (((f : ℕ) : ℝ) - half n) * -half n := (Finset.mem_filter.1 hf).2.2
      have h3 : ((f : ℕ) : ℝ) ≤ half n := by nlinarith [half_pos hn]
      have h4 : 2 * (f : ℕ) + 1 ≤ n := by exact_mod_cast (show 2 * ((f : ℕ) : ℝ) + 1 ≤ (n : ℝ) by rw [hh] at h3; linarith)
      exact Finset.mem_Icc.2 (by show 1 ≤ (f : ℕ) ∧ (f : ℕ) ≤ 3; omega)
  rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · refine ⟨col ⟨0, by omega⟩, mem_palette col _, ?_⟩
    refine (Finset.card_le_card (t := S) fun f hf => ?_).trans (by rw [h]; exact Nat.zero_le 2)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hf).2.1⟩
  · refine ⟨col a, mem_palette col a, (Finset.card_le_card (t := S.erase a) fun f hf => ?_).trans (by rw [Finset.card_erase_of_mem ha]; omega)⟩
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hf
    exact Finset.mem_erase.2 ⟨fun h => h2 (by rw [h]), Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩

/-- A poor team is not `Mixed`, so the two results do not meet. -/
theorem Poor.not_mixed {e : Fin n ≃ Fin n} {col : Fin n → Fin m} (hb : Base n b) {c : Fin m} (h : Poor e col b c) : ¬ Mixed e col := fun hM => by
  have h1 := hM.other b hb c
  unfold Poor at h
  omega

end poor

end SevenNotRich

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
