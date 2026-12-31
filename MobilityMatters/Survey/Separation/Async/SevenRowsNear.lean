module

public import MobilityMatters.Survey.Separation.Async.SevenHeightReach

@[expose] public section

/-!
# From which frames the followers come near their rows (our revised program, seventh revision)

Hub task 7311, after task 7277.  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189), never about the printed program.  `SevenHeightReach.rests_or_over` starts at a time `s`
at which the followers are near the rows of `Ξ` (`Close`) and the leaders at most `R₀` from `Ξ`.  Here `Ξ` and `R₀` come from the frame.

## Results (even `n`, `Full` teams, runs from a frame, as long as the start is open)

`κ` is the number of colours, `H` a bound on the height differences of the frame.

* `close_start` (item 1): if the places are `Close` under `Ξ` at some time, then the start was `OnRows` under the same `Ξ`: all followers are
  on `Ξ` or at their rows, but for at most one in each half, and all are between `Ξ - κ - 1` and `Ξ`.
* `lead_heights`, `rows_near` (item 1): then all leaders, places and targets, are within `R₀ = H + 3 κ + 3` of `Ξ`, at `s` and all along.
* `never_near` (item 2, the other starts): from a frame that is `OnRows` for no `Ξ`, the followers are never `Close`; no follower leaves its
  height, but for one at most, which stays within `1/2` of it.
* `rests_from_frame` (item 3): `rests_or_over` with `N` from `H`, `κ` and `δ / α` only.
* `Reads` (added for task 7390): what the lemmas on one *Look* use of `Fixed`, namely that only `Ξ` can be read.  `Fixed.reads` gives it, and
  `reads_spot`, `reads_good`, `reads_low`, `reads_call`, `reads_event`, `Held.next_reads` are the lemmas for it; those for `Fixed` follow.

## Why

The first event that matters is the first *Look* that gives a follower a new target (`free_look`).  If a leader calls it, its view shows all
others of its half on `Ξ` or on their rows, and of the other half all but one (`served_of`).  If it is in the final phase, all others are near
their rows; and if it takes itself for a robot of another colour, then nobody else ever moves before the first call (`Loose`, `free_run`).

From an `OnRows` start `Ξ` stays the only reading.  Whom a leader calls sees all nearer followers of its half on their rows
(`call_nearer`), so from `Ξ` one follower of a half at a time is on its way.  Until a follower is low, only one follower of each half is
called (`Early`).  From then on (`Late`) an old way of a leader is calm or parallel to an axis, so it has one wrong call at most (`Thin`), and the
height of the first *Look* after it gives one more (`called_two`).  So a half has at most four exceptions: `Full` leaves two followers of each
of two colours, and that fixes the reading (`fixed_of`, `fixed_xi`).

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| `close_start`, `lead_heights`, `rows_near`, `never_near`, `rests_from_frame` | proved here |
| Even `n` and an admitted run (`Even`), `IsFrame`, `Full` teams (six far followers of two colours in each half) | hypotheses, by name |
| The start is open up to `T` (no `Over`) | hypothesis; in `rests_from_frame` the other case is a conclusion |
| `Close` at `s` (places; in `rests_from_frame` also targets) | hypothesis |
| That an `OnRows` start does reach `Close`, and in how many epochs | not proved |
| `SevenSeen.InsideEnds`, odd `n`, teams that are not `Full` | not treated |

A search came first (exact arithmetic, nine runs and two control runs, small `n`, so the teams there are not `Full`; all starts idle frames, none planted): in
about 2.3 million starts the followers came near their rows after the start in about 510 runs, always from an `OnRows` start and under its
`Ξ`.  The control, the homecomings of #7160, was found 22557 times in 308976 runs.  The theorems do not use the search.

`fixed_spot`, `fixed_good`, `fixed_low`, `foll_call` and the ways in `Late.next` follow the proofs of `anch_spot`, `anch_good`, `anch_look`,
`foll_dest` and `Old.next` (`SevenRowCalm.lean`, `SevenHeightReach.lean`) under the weaker premise `Fixed`.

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

namespace SevenRowsNear

open Settle (Cells le_mix mix_le)
open SevenReturns (offs_mix offs_end offs_inj sign_sq offs_out unsound_goes)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd Looking Toward)
open SevenCalls (Even)
open SevenRowGroups (colOf Fol Far Ex Close Shows Calm fol_iff at_col on_col sig_shift col_inj dist_inj shows_gate shows_lead foll_far
  sg sg_point sig_point two_ranks fol_of signal_calm break_flat calm_home calm_self calm_col calm_out quiet_ray offs_base ne_zero
  half_pos part_zero)
open SevenRowCalm (AtRow Wrong Called CalledAt called_mono)
open SevenHeightReach (Dest Tame row_anti row_lt row_near mix_near)

/-! ## Numbers -/

section numbers

variable {X X' h h' : ℝ} {k k' : ℕ}

/-- Two heights on `X` or on the rows of two ranks under `X` are so for one `X` only. -/
theorem two_good (hk : k ≠ k') (h1 : h = X ∨ h = X - ((k : ℝ) + 1 / 2)) (h2 : h' = X ∨ h' = X - ((k' : ℝ) + 1 / 2))
    (a : h = X' ∨ h = X' - ((k : ℝ) + 1 / 2)) (a' : h' = X' ∨ h' = X' - ((k' : ℝ) + 1 / 2)) : X' = X := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have k0' : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  have hne : (k : ℝ) ≠ k' := by exact_mod_cast hk
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases a with a | a <;> rcases a' with a' | a' <;>
    first | linarith | exact absurd (by linarith) hne

/-- The same if the second condition is: within `1/4` of the rows, and one of the two on its row. -/
theorem near_good (hk : k ≠ k') (h1 : h = X ∨ h = X - ((k : ℝ) + 1 / 2)) (h2 : h' = X ∨ h' = X - ((k' : ℝ) + 1 / 2))
    (a : |h - (X' - ((k : ℝ) + 1 / 2))| ≤ 1 / 4) (a' : |h' - (X' - ((k' : ℝ) + 1 / 2))| ≤ 1 / 4)
    (hl : h - (X' - ((k : ℝ) + 1 / 2)) ≠ 0 → h' - (X' - ((k' : ℝ) + 1 / 2)) ≠ 0 → False) : X' = X := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have k0' : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  obtain ⟨a1, a2⟩ := abs_le.1 a
  obtain ⟨a3, a4⟩ := abs_le.1 a'
  have K : (k : ℝ) + 1 ≤ k' ∨ (k' : ℝ) + 1 ≤ k := by
    rcases Nat.lt_or_gt_of_ne hk with h | h
    · exact .inl (by exact_mod_cast h)
    · exact .inr (by exact_mod_cast h)
  have E : h - (X' - ((k : ℝ) + 1 / 2)) = 0 ∨ h' - (X' - ((k' : ℝ) + 1 / 2)) = 0 := by
    by_contra hcon
    rw [not_or] at hcon
    exact hl hcon.1 hcon.2
  rcases E with E | E <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases K with K | K <;> linarith

end numbers

/-! ## Views, with no assumption on the places -/

section grid

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ b b₁ Ξ X v p q T β : ℝ} {i l f g : Fin n}
  {Q S R : GridView m} {s z : ℝ × ℝ} {a : Fin m} {k : ℕ}

theorem rowOf_eq (f : Fin n) : rowOf col Ξ f = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := rfl

theorem shown (hn : 5 ≤ n) (hc : Cells x e) (hV : Shows col x i v S) (hf : Fol e f) (hfi : f ≠ i) :
    (((x f).1, (x f).2 - v), col f) ∈ S := by
  obtain ⟨c, h, hcc⟩ := hV.all f
  rwa [hcc ((fol_iff hn hc).1 hf) hfi] at h

theorem foll_of (hn : 5 ≤ n) (hc : Cells x e) (hf : Fol e f) : Foll n (x f).1 := ((fol_iff hn hc).1 hf).foll

theorem good_iff : Good (palette col) (Ξ - v) (((x f).1, (x f).2 - v), col f) ↔ (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f := by
  rw [rowOf_eq]
  show ((x f).2 - v = Ξ - v ∨ (x f).2 - v = Ξ - v - ((rk (palette col) (col f) : ℝ) + 1 / 2)) ↔ _
  constructor <;> rintro (h | h)
  · exact .inl (by linarith)
  · exact .inr (by linarith)
  · exact .inl (by linarith)
  · exact .inr (by linarith)

/-- **A leader calls one follower down at a time**: at most one other follower of a half is not on `X` or its row. -/
theorem desc_one (hn : 5 ≤ n) (hc : Cells x e) (hb : Base n b) (hV : Shows col x i v S) (hX : InService n (palette col) S X)
    (hf : Fol e f) (hfi : f ≠ i) (hfo : Own b (colOf e f)) (hf' : ¬ Good (palette col) X (((x f).1, (x f).2 - v), col f))
    (hg : Fol e g) (hgi : g ≠ i) (hgo : Own b (colOf e g)) (hg' : ¬ Good (palette col) X (((x g).1, (x g).2 - v), col g)) : f = g := by
  have desc : ∀ {g}, Fol e g → g ≠ i → Own b (colOf e g) → ¬ Good (palette col) X (((x g).1, (x g).2 - v), col g) →
      ∃ l, Leads x b l ∧ ((x l).1, (x l).2 - v) = sig n (palette col).card b X (colOf e g) (rk (palette col) (col g)) :=
    fun {g} hg hgi hgo hno => by
      obtain ⟨b₁, hb₁, ho, -, p, hp, hw, hs⟩ := (hX.2.1 _ (shown hn hc hV hg hgi) (foll_of hn hc hg)).resolve_left hno
      have ho : Own b₁ (x g).1 := ho
      have hs : p.1 = sig n (palette col).card b₁ X (x g).1 (rk (palette col) (col g)) := hs
      rw [at_col hn hc hg] at ho hs
      obtain rfl := own_unique hb₁ hb (on_col g) ho hgo
      obtain ⟨j, hj, -⟩ := hV.back p hp
      rw [hj] at hw hs
      exact ⟨j, ⟨hb₁, hw⟩, hs⟩
  obtain ⟨l, hl, e1⟩ := desc hf hfi hfo hf'
  obtain ⟨l', hl', e2⟩ := desc hg hgi hgo hg'
  obtain rfl := Settle.lead_one hn hc hl hl'
  obtain ⟨-, h, -⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := (colOf e f, 0)) (T' := (colOf e g, 0)) hb
    (on_col f) (on_col g) ⟨e1, rk_pos (mem_palette col f), rk_le _ _, hfo, foll_far hf hb, by simp⟩
    ⟨e2, rk_pos (mem_palette col g), rk_le _ _, hgo, foll_far hg hb, by simp⟩
  exact col_inj h

/-- With a leader on a signal point the final phase has all followers on their rows. -/
theorem sig_right (hb0 : b ≠ 0) (hV : Shows col x i v S) (hX : InFinal n (palette col) S X) (hl : Leads x b l)
    (h0 : offs b (x l).1 < 0) : ∀ q ∈ S, Foll n q.1.1 → Right (palette col) X q := by
  obtain ⟨c, hcS, -⟩ := hV.all l
  have hne : (x l).1 ≠ b := fun h => by rw [h, offs_base hb0] at h0; exact lt_irrefl _ h0
  rcases hX.2 b hl.1 _ hcS hl.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h hne
  · exact absurd (congrArg Prod.fst h) hne
  · exact absurd h hne
  · exact h

/-- **Who is nearer to the leader than the called follower is on its row.** -/
theorem call_nearer (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hV : Shows col x i v S) (hS : Sound n (palette col) S)
    (hX : InService n (palette col) S (Ξ - v) ∨ InFinal n (palette col) S (Ξ - v)) (hl : Leads x b l) (hi : Fol e i)
    (ho : Own b (colOf e i)) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hxl : x l = sig n (palette col).card b Ξ (colOf e i) k)
    (hf : Fol e f) (hfi : f ≠ i) (hfo : Own b (colOf e f)) (hlt : |colOf e f - b| < |colOf e i - b|) :
    (x f).2 = rowOf col Ξ f := by
  have hb0 := ne_zero hn hodd hl.1
  obtain ⟨a1, -, -, a4⟩ := sig_point (Ξ := Ξ) hn hodd hl.1 (on_col i) ho (foll_far hi hl.1) k1 k2
  rw [← hxl] at a1 a4
  have right : Right (palette col) (Ξ - v) (((x f).1, (x f).2 - v), col f) → (x f).2 = rowOf col Ξ f := fun h => by
    have h : (x f).2 - v = Ξ - v - ((rk (palette col) (col f) : ℝ) + 1 / 2) := h
    rw [rowOf_eq]; linarith
  have mf := shown hn hc hV hf hfi
  have ff := foll_of hn hc hf
  rcases hX with ⟨-, -, hr⟩ | hX
  swap
  · exact right (sig_right hb0 hV hX hl a1 _ mf ff)
  obtain ⟨c, hcS, -⟩ := hV.all l
  rcases hr b hl.1 _ hcS hl.2 with h | ⟨p, hp, q1, q2, ⟨t, t0, t1, e1, e2⟩, hnear⟩
  · have : (x l).1 = b := congrArg Prod.fst h
    rw [this, offs_base hb0] at a1
    exact absurd a1 (lt_irrefl _)
  obtain ⟨j, hj, hcj⟩ := hV.back p hp
  rw [hj] at q1 q2
  have hjF := fol_of hn hc hV hS q1
  have q2 : Own b (x j).1 := q2
  rw [at_col hn hc hjF] at q2
  have hji : j = i := by
    by_contra hji
    have hsg : sigOf n (palette col) b (Ξ - v) p = ((sg e col b Ξ j).1, (sg e col b Ξ j).2 - v) := by
      unfold sigOf sg
      rw [hcj ((fol_iff hn hc).1 hjF) hji, hj, sig_shift]
      simp only
      rw [at_col hn hc hjF]
    rw [hsg] at e1 e2
    have hx : x l = partWay (b, Ξ) (sg e col b Ξ j) t := by
      refine Prod.ext ?_ ?_
      · rw [part_fst]
        have e1 : (x l).1 - b = t * ((sg e col b Ξ j).1 - b) := e1
        show (x l).1 = b + t * ((sg e col b Ξ j).1 - b)
        linarith
      · rw [part_snd]
        have e2 : (x l).2 - v - (Ξ - v) = t * ((sg e col b Ξ j).2 - v - (Ξ - v)) := e2
        show (x l).2 = Ξ + t * ((sg e col b Ξ j).2 - Ξ)
        linear_combination e2
    have h1 := (quiet_ray (col := col) (Ξ := Ξ) hn hodd hl.1 hjF q2 t0 t1).2
    rw [← hx, a4] at h1
    have ht : t = 1 := by nlinarith
    have hx1 : x l = sg e col b Ξ j := by
      rw [hx, ht]; exact Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)
    obtain ⟨-, h2, -⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := (colOf e j, 0)) (T' := (colOf e i, 0)) hl.1
      (on_col j) (on_col i) ⟨hx1, rk_pos (mem_palette col j), rk_le _ _, q2, foll_far hjF hl.1, by simp⟩
      ⟨hxl, k1, k2, ho, foll_far hi hl.1, by simp⟩
    exact hji (col_inj h2)
  subst hji
  refine right (hnear _ mf ff (by show Own b (x f).1; rw [at_col hn hc hf]; exact hfo) ?_)
  rw [hj]
  show |(x f).1 - b| < |(x j).1 - b|
  rw [at_col hn hc hf, at_col hn hc hi]
  exact hlt

/-- **The state at the first call**: the followers are on `X` or on their rows, but for one in each half (in the half of `i` it is `i`),
and all are between the lowest row and `X`. -/
structure Served (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (X : ℝ) (x : Fin n → ℝ × ℝ) (i : Fin n) : Prop where
  most : ∀ b, Base n b → ∃ g, (Own b (colOf e i) → g = i) ∧ ∀ f, Fol e f → Own b (colOf e f) → f ≠ g →
    (x f).2 = X ∨ (x f).2 = rowOf col X f
  span : ∀ f, Fol e f → X - (palette col).card - 1 ≤ (x f).2 ∧ (x f).2 ≤ X

/-- In the half of `b` at most two far followers of a colour other than `i` have the property `P`. -/
def Few (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b : ℝ) (i : Fin n) (P : Fin n → Prop) : Prop :=
  ∀ c, (Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ f ≠ i ∧ P f).card ≤ 2

theorem Few.of {P : Fin n → Prop} (h : ∀ c, ∃ U : Finset (Fin n), U.card ≤ 2 ∧ ∀ f, Ex e col b f → col f = c → f ≠ i → P f → f ∈ U) :
    Few e col b i P := fun c => by
  obtain ⟨U, h1, h2⟩ := h c
  refine (Finset.card_le_card fun f hf => ?_).trans h1
  obtain ⟨-, ⟨a1, a2⟩, a3, a4⟩ := Finset.mem_filter.1 hf
  exact h2 f a1 a2 a3 a4

theorem Few.mono {P P' : Fin n → Prop} (h : Few e col b i P') (hP : ∀ f, Fol e f → f ≠ i → P f → P' f) : Few e col b i P :=
  Few.of fun c => ⟨_, h c, fun f a1 a2 a3 a4 => Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨a1, a2⟩, a3, hP f a1.1.1 a3 a4⟩⟩

/-- **The state at a *Look* of the final phase** of a follower `i` that takes itself for a robot of rank `k`: all others are near
their rows, and of a colour in a half at most two of them are not on it. -/
structure Last (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (X : ℝ) (x : Fin n → ℝ × ℝ) (i : Fin n) (k : ℕ) : Prop where
  rank : 1 ≤ k ∧ k ≤ (palette col).card
  own : |(x i).2 - row X k| ≤ 1 / 4
  near : ∀ f, Fol e f → f ≠ i → |(x f).2 - rowOf col X f| ≤ 1 / 4
  far : k = rk (palette col) (col i) → ∀ f, Far e col f → f ≠ i → (x f).2 = rowOf col X f
  few : ∀ b, Base n b → Few e col b i fun f => (x f).2 ≠ rowOf col X f

/-- In a half with six far followers of two colours, five exceptions leave one of each. -/
theorem pick (hF : SevenRowCalm.Full e col) (hb : Base n b) {W : Fin n → Prop}
    (hW : ∀ c, (Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ W f).card ≤ 5) :
    ∃ g g', col g ≠ col g' ∧ (Ex e col b g ∧ ¬ W g) ∧ Ex e col b g' ∧ ¬ W g' := by
  obtain ⟨c, c', hne, h1, h2⟩ := hF b hb
  have one : ∀ c, 6 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card → ∃ g, col g = c ∧ Ex e col b g ∧ ¬ W g := fun c h => by
    by_contra hcon
    have : (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card ≤ (Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ W f).card :=
      Finset.card_le_card fun f hf => by
        have hf := (Finset.mem_filter.1 hf).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hf, by_contra fun h => hcon ⟨f, hf.2, hf.1, h⟩⟩
    have := hW c
    omega
  obtain ⟨g, e1, g1⟩ := one c h1
  obtain ⟨g', e2, g2⟩ := one c' h2
  exact ⟨g, g', by rw [e1, e2]; exact hne, g1, g2⟩

theorem served_of (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hF : SevenRowCalm.Full e col) (hV : Shows col x i v S)
    (hS : Sound n (palette col) S) (hl : Leads x b l) (hi : Fol e i) (ho : Own b (colOf e i)) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hxl : x l = sig n (palette col).card b Ξ (colOf e i) k)
    (hg : ∀ f, Fol e f → f ≠ i → Own b (colOf e f) → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f) : Served e col Ξ x i := by
  have hb0 := ne_zero hn hodd hl.1
  have a1 := (sig_point (Ξ := Ξ) hn hodd hl.1 (on_col i) ho (foll_far hi hl.1) k1 k2).1
  rw [← hxl] at a1
  obtain ⟨X, hX⟩ := id hS.2
  have rkne : ∀ {f g}, col f ≠ col g → rk (palette col) (col f) ≠ rk (palette col) (col g) := fun {f g} h h' =>
    h (rk_inj (mem_palette col f) (mem_palette col g) h')
  obtain ⟨g₁, g₂, g₃, g₄, ⟨n1, n2, n3, n4⟩, ⟨n12, n34⟩, ⟨c12, c34, hne⟩, h1, h2, h3, h4⟩ := hF.rich.pick hl.1 i
  have gd : ∀ {g}, Ex e col b g → g ≠ i → (x g).2 - v = Ξ - v ∨ (x g).2 - v = Ξ - v - ((rk (palette col) (col g) : ℝ) + 1 / 2) :=
    fun {g} h hgi => by
      rcases hg g h.1.1 hgi h.2 with h | h
      · exact .inl (by linarith)
      · rw [rowOf_eq] at h; exact .inr (by linarith)
  obtain rfl : X = Ξ - v := by
    rcases hX with hX | hX
    · have two : ∀ {g g'}, g ≠ i → g' ≠ i → g ≠ g' → Ex e col b g → Ex e col b g' →
          Good (palette col) X (((x g).1, (x g).2 - v), col g) ∨ Good (palette col) X (((x g').1, (x g').2 - v), col g') :=
        fun {g g'} hgi hgi' hgg hg hg' => by
          by_contra hcon
          rw [not_or] at hcon
          exact hgg (desc_one hn hc hl.1 hV hX hg.1.1 hgi hg.2 hcon.1 hg'.1.1 hgi' hg'.2 hcon.2)
      rcases two n1 n2 n12 h1 h2 with a | a <;> rcases two n3 n4 n34 h3 h4 with a' | a'
      · exact two_good (rkne hne) (gd h1 n1) (gd h3 n3) a a'
      · exact two_good (rkne (by rw [c34]; exact hne)) (gd h1 n1) (gd h4 n4) a a'
      · exact two_good (rkne (by rw [c12]; exact hne)) (gd h2 n2) (gd h3 n3) a a'
      · exact two_good (rkne (by rw [c12, c34]; exact hne)) (gd h2 n2) (gd h4 n4) a a'
    · have r := sig_right hb0 hV hX hl a1
      exact two_good (rkne hne) (gd h1 n1) (gd h3 n3) (.inr (r _ (shown hn hc hV h1.1.1 n1) (foll_of hn hc h1.1.1)))
        (.inr (r _ (shown hn hc hV h3.1.1 n3) (foll_of hn hc h3.1.1)))
  refine ⟨fun b₁ hb₁ => ?_, fun f hf => ?_⟩
  · by_cases hob : Own b₁ (colOf e i)
    · obtain rfl := own_unique hb₁ hl.1 (on_col i) hob ho
      exact ⟨i, fun _ => rfl, fun f hf hfo hfi => hg f hf hfi hfo⟩
    have hni : ∀ f, Own b₁ (colOf e f) → f ≠ i := fun f h h' => hob (h' ▸ h)
    rcases hX with hX | hX
    · by_cases hex : ∃ g, Fol e g ∧ Own b₁ (colOf e g) ∧ ¬ Good (palette col) (Ξ - v) (((x g).1, (x g).2 - v), col g)
      · obtain ⟨g, g1, g2, g3⟩ := hex
        refine ⟨g, fun h => absurd h hob, fun f hf hfo hfg => (good_iff (v := v)).1 ?_⟩
        by_contra hno
        exact hfg (desc_one hn hc hb₁ hV hX hf (hni f hfo) hfo hno g1 (hni g g2) g2 g3)
      · exact ⟨i, fun _ => rfl, fun f hf hfo _ => (good_iff (v := v)).1 (by_contra fun hno => hex ⟨f, hf, hfo, hno⟩)⟩
    · exact ⟨i, fun _ => rfl, fun f hf hfo hfi =>
        (good_iff (v := v)).1 (.inr (sig_right hb0 hV hX hl a1 _ (shown hn hc hV hf hfi) (foll_of hn hc hf)))⟩
  · obtain ⟨c, hcS, -⟩ := hV.all f
    have h5 : (rk (palette col) c : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    have h6 : (0 : ℝ) ≤ (rk (palette col) c : ℕ) := Nat.cast_nonneg _
    have onrow : (x f).2 - v = Ξ - v - ((rk (palette col) c : ℝ) + 1 / 2) →
        Ξ - (palette col).card - 1 ≤ (x f).2 ∧ (x f).2 ≤ Ξ := fun h => ⟨by linarith, by linarith⟩
    rcases hX with hX | hX
    · rcases hX.2.1 _ hcS (foll_of hn hc hf) with (h | h) | ⟨-, -, -, ⟨h, h'⟩, -⟩
      · have h : (x f).2 - v = Ξ - v := h
        exact ⟨by linarith, by linarith⟩
      · exact onrow h
      · have h : Ξ - v - ((rk (palette col) c : ℝ) + 1 / 2) < (x f).2 - v := h
        have h' : (x f).2 - v < Ξ - v := h'
        exact ⟨by linarith, by linarith⟩
    · exact onrow (sig_right hb0 hV hX hl a1 _ hcS (foll_of hn hc hf))

/-- **One *Look* of a follower in any places** of a `Full` team, before a complete break: it stays, or it is called in a served state, or
it is in the final phase. -/
theorem free_look (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hF : SevenRowCalm.Full e col) (hi : Fol e i) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    s.2 = 0 ∨ (∃ X, Served e col X x i) ∨ ∃ X k, Last e col X x i k ∧ |s.2 + (x i).2 - row X k| ≤ 1 / 4 := by
  have hv := view_pts hQ
  have hu : Inner n (x i).1 := (fol_iff hn hc).1 hi
  have eu := at_col hn hc hi
  have stay : s = ((x i).1, 0) → s.2 = 0 := fun h => by rw [h]
  rcases hs with ⟨-, H, -, ⟨-, h⟩ | ⟨h, -⟩⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h, -⟩⟩⟩
  · exact .inl (stay h)
  · exact absurd hu h
  · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
  swap
  · exact absurd hu h
  rcases hs with ⟨hg, ht⟩ | ⟨-, h⟩
  swap
  · exact .inl (stay h)
  obtain ⟨S, hV, hS⟩ := shows_gate hQ hg
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨c, hcS, -⟩ := hV.all j
    exact (hS.1 b hb _ hcS hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hqQ, hnq, X, k, ⟨hs1, k1, k2, ho, -, hgood⟩, -, -, h⟩ | ⟨-, h⟩⟩ |
    ⟨-, ⟨-, h⟩ | ⟨-, ⟨-, c, hcK, X, hRd, hRp⟩ | ⟨-, h⟩⟩⟩
  · obtain ⟨l, -, rfl⟩ := (hQ q).1 hqQ
    have hl : Leads x b l := ⟨hb, wide_of_near hnq⟩
    have ho : Own b (x i).1 := ho
    have hs1 : ((x l).1, (x l).2 - (x i).2) = sig n (palette col).card b X (x i).1 k := hs1
    rw [eu] at ho hs1
    obtain ⟨Ξ, rfl⟩ : ∃ Ξ, X = Ξ - (x i).2 := ⟨X + (x i).2, by ring⟩
    rw [sig_shift] at hs1
    have hxl : x l = sig n (palette col).card b Ξ (colOf e i) k :=
      Prod.ext (Prod.mk.inj hs1).1 (by
        have h : (x l).2 - (x i).2 = (sig n (palette col).card b Ξ (colOf e i) k).2 - (x i).2 := congrArg Prod.snd hs1
        linarith)
    refine .inr (.inl ⟨Ξ, served_of hn hodd hc hF hV hS hl hi ho k1 k2 hxl fun f hf hfi hfo => (good_iff (v := (x i).2)).1 ?_⟩)
    exact hgood _ (hQ.mem hfi) (foll_of hn hc hf) (by show Own b (x f).1; rw [at_col hn hc hf]; exact hfo) fun h => hfi (by
      have h : (x f).1 = (x i).1 := (Prod.mk.inj h).1
      rw [at_col hn hc hf, eu] at h
      exact col_inj h)
  · exact .inl (stay h)
  · exact .inl (stay h)
  swap
  · exact .inl (stay h)
  -- the final phase
  obtain ⟨Ξ, rfl⟩ : ∃ Ξ, X = Ξ - (x i).2 := ⟨X + (x i).2, by ring⟩
  have pat := hRd.1.1.2.1
  have memi := Finset.mem_insert_self (((x i).1, (0 : ℝ)), c) Q
  have memf : ∀ {f}, f ≠ i → (((x f).1, (x f).2 - (x i).2), col f) ∈ insert (((x i).1, (0 : ℝ)), c) Q := fun h =>
    Finset.mem_insert_of_mem (hQ.mem h)
  have offf : ∀ f, off (palette col) (Ξ - (x i).2) (((x f).1, (x f).2 - (x i).2), col f) = (x f).2 - rowOf col Ξ f := fun f => by
    rw [rowOf_eq]
    show (x f).2 - (x i).2 - (Ξ - (x i).2 - ((rk (palette col) (col f) : ℝ) + 1 / 2)) = _
    ring
  have eT : ∀ d : ℝ, row (Ξ - (x i).2) (rk (palette col) c) + d + (x i).2 - row Ξ (rk (palette col) c) = d := fun d => by
    unfold row; ring
  have own : |(x i).2 - row Ξ (rk (palette col) c)| ≤ 1 / 4 := by
    have h : |0 - row (Ξ - (x i).2) (rk (palette col) c)| ≤ 1 / 4 := (pat _ memi hu.foll).1
    rwa [show (0 : ℝ) - row (Ξ - (x i).2) (rk (palette col) c) = (x i).2 - row Ξ (rk (palette col) c) by unfold row; ring] at h
  have closest : ∀ f, Fol e f → f ≠ i → (x f).2 ≠ rowOf col Ξ f → ∃ b, Base n b ∧
      (∀ g, Fol e g → g ≠ i → col g = col f → |colOf e f - b| ≤ |colOf e g - b|) ∧
      (c = col f → |colOf e f - b| ≤ |colOf e i - b|) := fun f hf hfi hne => by
    obtain ⟨b, hb, hcl, -⟩ := (pat _ (memf hfi) (foll_of hn hc hf)).2 (by rw [offf]; exact sub_ne_zero.2 hne)
    refine ⟨b, hb, fun g hg hgi hgc => ?_, fun hcc => ?_⟩
    · have h : |(x f).1 - b| ≤ |(x g).1 - b| := hcl _ (memf hgi) (foll_of hn hc hg) hgc
      rwa [at_col hn hc hf, at_col hn hc hg] at h
    · have h : |(x f).1 - b| ≤ |(x i).1 - b| := hcl _ memi hu.foll hcc
      rwa [at_col hn hc hf, eu] at h
  have L : Last e col Ξ x i (rk (palette col) c) := by
    refine ⟨⟨rk_pos hcK, rk_le _ _⟩, own, fun f hf hfi => ?_, fun hk f hfF hfi => ?_, fun b hb => Few.of fun c₀ => ?_⟩
    · have h := (pat _ (memf hfi) (foll_of hn hc hf)).1
      rwa [offf] at h
    · by_contra hne
      have hci : c = col i := rk_inj hcK (mem_palette col i) hk
      obtain ⟨b, hb, h1, h2⟩ := closest f hfF.1 hfi hne
      obtain ⟨g, hg, hgc, hlt⟩ := hfF.2 b hb
      by_cases hgi : g = i
      · subst hgi; exact absurd hlt (not_lt.2 (h2 (hci.trans hgc)))
      · exact absurd hlt (not_lt.2 (h1 g hg hgi hgc))
    · set A : ℝ → Finset (Fin n) := fun b₀ => Finset.univ.filter fun f => (Fol e f ∧ col f = c₀ ∧ f ≠ i) ∧
        ∀ g, Fol e g → g ≠ i → col g = c₀ → |colOf e f - b₀| ≤ |colOf e g - b₀| with hA
      have one : ∀ b₀, Base n b₀ → (A b₀).card ≤ 1 := fun b₀ hb₀ => by
        refine Finset.card_le_one.2 fun f hf g hg => ?_
        rw [hA] at hf hg
        have hf := (Finset.mem_filter.1 hf).2
        have hg := (Finset.mem_filter.1 hg).2
        exact dist_inj hn hodd hb₀ (le_antisymm (hf.2 g hg.1.1 hg.1.2.2 hg.1.2.1) (hg.2 f hf.1.1 hf.1.2.2 hf.1.2.1))
      have h1 := one _ ((base_even hodd).2 (.inl rfl))
      have h2 := one _ ((base_even hodd).2 (.inr rfl))
      have h3 := Finset.card_union_le (A (half n)) (A (-half n))
      refine ⟨A (half n) ∪ A (-half n), by omega, fun f f1 f2 f3 f4 => ?_⟩
      obtain ⟨b₀, hb₀, h5, -⟩ := closest f f1.1.1 f3 f4
      have h6 : f ∈ A b₀ := by
        rw [hA]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨f1.1.1, f2, f3⟩, fun g g1 g2 g3 => h5 g g1 g2 (g3.trans f2.symm)⟩
      rcases (base_even hodd).1 hb₀ with rfl | rfl
      · exact Finset.mem_union_left _ h6
      · exact Finset.mem_union_right _ h6
  have fin : ∀ d : ℝ, |d| ≤ 1 / 4 → s.2 = row (Ξ - (x i).2) (rk (palette col) c) + d →
      ∃ X k, Last e col X x i k ∧ |s.2 + (x i).2 - row X k| ≤ 1 / 4 := fun d hd h => ⟨Ξ, _, L, by rw [h, eT]; exact hd⟩
  rcases hRp with ⟨-, h⟩ | ⟨-, ⟨-, ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩
  · exact .inl (stay h)
  · exact .inr (.inr (fin (-(1 / 4)) (by norm_num [abs_of_pos]) (by rw [h]; simp only; ring)))
  · exact .inr (.inr (fin (1 / 4) (by norm_num [abs_of_pos]) (by rw [h])))
  · exact .inl (stay h)
  · exact .inr (.inr (fin 0 (by norm_num) (by rw [h]; simp only; ring)))

/-! ## The reading is fixed by followers on `Ξ` or on their rows -/

/-- The far follower `g` of the half of `b` is on `Ξ` or on its row. -/
def Spot (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) (b : ℝ) (g : Fin n) : Prop :=
  Ex e col b g ∧ ((x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g)

/-- **Enough followers on `Ξ` or on their rows**, whichever robot `i` is left out: two of different colours in each half, and two of
each of two colours in one half. -/
structure Fixed (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) : Prop where
  each : ∀ b, Base n b → ∀ i : Fin n, ∃ g g', (g ≠ i ∧ g' ≠ i) ∧ col g ≠ col g' ∧ Spot e col Ξ x b g ∧ Spot e col Ξ x b g'
  pairs : ∀ i : Fin n, ∃ b, Base n b ∧ ∃ g₁ g₂ g₃ g₄, (g₁ ≠ i ∧ g₂ ≠ i ∧ g₃ ≠ i ∧ g₄ ≠ i) ∧
    (g₁ ≠ g₂ ∧ g₃ ≠ g₄) ∧ (col g₂ = col g₁ ∧ col g₄ = col g₃ ∧ col g₁ ≠ col g₃) ∧
    Spot e col Ξ x b g₁ ∧ Spot e col Ξ x b g₂ ∧ Spot e col Ξ x b g₃ ∧ Spot e col Ξ x b g₄

theorem Spot.low (h : Spot e col Ξ x b g) (v : ℝ) :
    (x g).2 - v = Ξ - v ∨ (x g).2 - v = Ξ - v - ((rk (palette col) (col g) : ℝ) + 1 / 2) := by
  rcases h.2 with h | h
  · exact .inl (by linarith)
  · rw [rowOf_eq] at h; exact .inr (by linarith)

theorem rk_ne (h : col f ≠ col g) : rk (palette col) (col f) ≠ rk (palette col) (col g) := fun h' =>
  h (rk_inj (mem_palette col f) (mem_palette col g) h')

/-- **Four exceptions in a half of a `Full` team leave the reading fixed.** -/
theorem fixed_of (hn : 5 ≤ n) (hodd : ¬ Odd n) (hF : SevenRowCalm.Full e col) {C : Fin n → Prop}
    (hC : ∀ b, Base n b → (Finset.univ.filter fun f => Own b (colOf e f) ∧ C f).card ≤ 4)
    (hx : ∀ f, Far e col f → ¬ C f → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f) : Fixed e col Ξ x := by
  have two : ∀ b, Base n b → ∀ c, 6 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card →
      ∃ g g', g ≠ g' ∧ (Spot e col Ξ x b g ∧ col g = c) ∧ Spot e col Ξ x b g' ∧ col g' = c := fun b hb c h => by
    set F := Finset.univ.filter fun f => Ex e col b f ∧ col f = c with hFd
    set W := Finset.univ.filter fun f => Own b (colOf e f) ∧ C f with hWd
    have h3 : F.card ≤ (F \ W).card + W.card := Finset.card_le_card_sdiff_add_card
    have h4 : W.card ≤ 4 := by convert hC b hb
    have h5 : 1 < (F \ W).card := by omega
    have st : ∀ g ∈ F \ W, Spot e col Ξ x b g ∧ col g = c := fun g hg => by
      obtain ⟨a3, a4⟩ := Finset.mem_sdiff.1 hg
      obtain ⟨-, a5, a6⟩ := Finset.mem_filter.1 a3
      exact ⟨⟨a5, hx g a5.1 fun h => a4 (Finset.mem_filter.2 ⟨Finset.mem_univ _, a5.2, h⟩)⟩, a6⟩
    obtain ⟨g, hg, g', hg', hgg⟩ := Finset.one_lt_card.1 h5
    exact ⟨g, g', hgg, st g hg, st g' hg'⟩
  refine ⟨fun b hb i => ?_, fun i => ?_⟩
  · obtain ⟨c, c', hne, h1, h2⟩ := hF b hb
    have one : ∀ c, 6 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card → ∃ g, g ≠ i ∧ Spot e col Ξ x b g ∧ col g = c :=
      fun c h => by
        obtain ⟨g, g', hgg, a1, a2⟩ := two b hb c h
        by_cases hgi : g = i
        · exact ⟨g', fun h => hgg (hgi.trans h.symm), a2⟩
        · exact ⟨g, hgi, a1⟩
    obtain ⟨g, a1, a2, a3⟩ := one c h1
    obtain ⟨g', b1, b2, b3⟩ := one c' h2
    exact ⟨g, g', ⟨a1, b1⟩, by rw [a3, b3]; exact hne, a2, b2⟩
  · obtain ⟨b, hb, hbi⟩ : ∃ b, Base n b ∧ ¬ Own b (colOf e i) := by
      by_contra hcon
      push Not at hcon
      have h1 := (base_even hodd (b := half n)).2 (.inl rfl)
      have h2 := (base_even hodd (b := -half n)).2 (.inr rfl)
      have := own_unique h1 h2 (on_col i) (hcon _ h1) (hcon _ h2)
      have := half_pos hn
      linarith
    obtain ⟨c, c', hne, h1, h2⟩ := hF b hb
    obtain ⟨g₁, g₂, a3, ⟨a4, a5⟩, a6, a7⟩ := two b hb c h1
    obtain ⟨g₃, g₄, b3, ⟨b4, b5⟩, b6, b7⟩ := two b hb c' h2
    have ni : ∀ {g}, Spot e col Ξ x b g → g ≠ i := fun h h' => hbi (h' ▸ h.1.2)
    exact ⟨b, hb, g₁, g₂, g₃, g₄, ⟨ni a4, ni a6, ni b4, ni b6⟩, ⟨a3, b3⟩, ⟨a7.trans a5.symm, b7.trans b5.symm, by rw [a5, b5]; exact hne⟩,
      a4, a6, b4, b6⟩

theorem fixed_pattern (hn : 5 ≤ n) (hc : Cells x e) (hA : Fixed e col Ξ x)
    (hH : ∀ g, g ≠ i → (((x g).1, (x g).2 - v), col g) ∈ R) (hP : OnePattern n (palette col) R X) : X = Ξ - v := by
  obtain ⟨b, hb⟩ := exists_base n
  obtain ⟨g, g', ⟨n1, n2⟩, hne, h1, h2⟩ := hA.each b hb i
  have f1 := foll_of hn hc h1.1.1.1
  have f2 := foll_of hn hc h2.1.1.1
  exact near_good (rk_ne hne) (h1.low v) (h2.low v) (hP.1.2.1 _ (hH _ n1) f1).1 (hP.1.2.1 _ (hH _ n2) f2).1 fun a a' =>
    hne (hP.2 _ (hH _ n1) _ (hH _ n2) f1 f2 a a')

theorem fixed_own (hn : 5 ≤ n) (hc : Cells x e) (hA : Fixed e col Ξ x) (hb : Base n b)
    (h : ∀ g, g ≠ i → Fol e g → Foll n (x g).1 → Own b (x g).1 → Good (palette col) X (((x g).1, (x g).2 - v), col g)) :
    X = Ξ - v := by
  obtain ⟨g, g', ⟨n1, n2⟩, hne, h1, h2⟩ := hA.each b hb i
  have key : ∀ {g}, g ≠ i → Spot e col Ξ x b g → Good (palette col) X (((x g).1, (x g).2 - v), col g) := fun {g} hgi hg =>
    h g hgi hg.1.1.1 (foll_of hn hc hg.1.1.1) (by rw [at_col hn hc hg.1.1.1]; exact hg.1.2)
  exact two_good (rk_ne hne) (h1.low v) (h2.low v) (key n1 h1) (key n2 h2)

/-- **Every sound view reads `Ξ`.** -/
theorem fixed_xi (hn : 5 ≤ n) (hc : Cells x e) (hA : Fixed e col Ξ x) (hV : Shows col x i v S)
    (hX : InService n (palette col) S X ∨ InFinal n (palette col) S X) : X = Ξ - v := by
  obtain ⟨b, hb, g₁, g₂, g₃, g₄, ⟨n1, n2, n3, n4⟩, ⟨n12, n34⟩, ⟨c12, c34, hne⟩, h1, h2, h3, h4⟩ := hA.pairs i
  rcases hX with hX | ⟨hf, -⟩
  · have two : ∀ {g g'}, g ≠ i → g' ≠ i → g ≠ g' → Spot e col Ξ x b g → Spot e col Ξ x b g' →
        Good (palette col) X (((x g).1, (x g).2 - v), col g) ∨ Good (palette col) X (((x g').1, (x g').2 - v), col g') :=
      fun {g g'} hgi hgi' hgg hg hg' => by
        by_contra hcon
        rw [not_or] at hcon
        exact hgg (desc_one hn hc hb hV hX hg.1.1.1 hgi hg.1.2 hcon.1 hg'.1.1.1 hgi' hg'.1.2 hcon.2)
    rcases two n1 n2 n12 h1 h2 with a | a <;> rcases two n3 n4 n34 h3 h4 with a' | a'
    · exact two_good (rk_ne hne) (h1.low v) (h3.low v) a a'
    · exact two_good (rk_ne (by rw [c34]; exact hne)) (h1.low v) (h4.low v) a a'
    · exact two_good (rk_ne (by rw [c12]; exact hne)) (h2.low v) (h3.low v) a a'
    · exact two_good (rk_ne (by rw [c12, c34]; exact hne)) (h2.low v) (h4.low v) a a'
  · have m1 := shown hn hc hV h1.1.1.1 n1
    have m3 := shown hn hc hV h3.1.1.1 n3
    have f1 := foll_of hn hc h1.1.1.1
    have f3 := foll_of hn hc h3.1.1.1
    exact near_good (rk_ne hne) (h1.low v) (h3.low v) (hf _ m1 f1).1 (hf _ m3 f3).1 fun a a' =>
      hne (((hf _ m3 f3).2 a').1 _ m1 f1 a)

theorem fixed_home (hn : 5 ≤ n) (hc : Cells x e) (hA : Fixed e col Ξ x) {H : ℝ} (hH : HomeX x H) : H = Ξ := by
  obtain ⟨b, hb⟩ := exists_base n
  obtain ⟨g, g', -, hne, h1, h2⟩ := hA.each b hb ⟨0, by omega⟩
  have a1 := hH.1 _ ((fol_iff hn hc).1 h1.1.1.1)
  have a2 := hH.1 _ ((fol_iff hn hc).1 h2.1.1.1)
  exact two_good (rk_ne hne) h1.2 h2.2 (.inl a1) (.inl a2)

/-- **What the views read**, without a condition on how many followers are in place: every sound view, every signal, every pattern of the final
phase and every homecoming give `Ξ`.  For a signal that a follower sees, its leader stands on a signal point.  `Fixed` gives this
(`Fixed.reads`); the lemmas on one *Look* below need only this. -/
structure Reads (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) : Prop where
  xi : ∀ {i : Fin n} {v X : ℝ} {S : GridView m}, Shows col x i v S →
    InService n (palette col) S X ∨ InFinal n (palette col) S X → X = Ξ - v
  own : ∀ {b : ℝ} {i : Fin n} {v X : ℝ}, Base n b →
    (Fol e i → ∃ l, Leads x b l ∧ offs b (x l).1 < 0 ∧ X - 1 / 3 ≤ (x l).2 - v ∧ (x l).2 - v < X) →
    (∀ g, g ≠ i → Fol e g → Foll n (x g).1 → Own b (x g).1 → Good (palette col) X (((x g).1, (x g).2 - v), col g)) → X = Ξ - v
  pattern : ∀ {i : Fin n} {v X : ℝ} {R : GridView m}, (∀ g, g ≠ i → (((x g).1, (x g).2 - v), col g) ∈ R) →
    OnePattern n (palette col) R X → X = Ξ - v
  home : ∀ {H : ℝ}, HomeX x H → H = Ξ

theorem Fixed.reads (hn : 5 ≤ n) (hc : Cells x e) (hA : Fixed e col Ξ x) : Reads e col Ξ x :=
  ⟨fun hV hX => fixed_xi hn hc hA hV hX, fun hb _ h => fixed_own hn hc hA hb h, fun hH hP => fixed_pattern hn hc hA hH hP,
    fun hH => fixed_home hn hc hA hH⟩

/-- Where a leader is in a view that is sound for it (`SevenRowCalm.anch_spot`, with the weaker `Fixed`). -/
theorem reads_spot (hn : 5 ≤ n) (hc : Cells x e) (hA : Reads e col Ξ x)
    (hl : Leads x b i) (hV : Shows col x i v S) (hS : Sound n (palette col) S) :
    (x i).1 = b ∨ ∃ t f, (0 ≤ t ∧ t ≤ 1) ∧ (Fol e f ∧ Own b (colOf e f)) ∧ x i = partWay (b, Ξ) (sg e col b Ξ f) t := by
  obtain ⟨c, hcS, -⟩ := hV.all i
  obtain ⟨X, hX⟩ := id hS.2
  have eX := hA.xi hV hX
  have arms : Reach n (palette col) S b X ((x i).1, (x i).2 - v) → ((x i).1 = b ∨
      ∃ t f, (0 ≤ t ∧ t ≤ 1) ∧ (Fol e f ∧ Own b (colOf e f)) ∧ x i = partWay (b, Ξ) (sg e col b Ξ f) t) := by
    rintro (h | ⟨p, hp, q1, q2, ⟨t, t0, t1, e1, e2⟩, -⟩)
    · exact .inl (congrArg Prod.fst h)
    · obtain ⟨f, hf, hcf⟩ := hV.back p hp
      rw [hf] at q1 q2
      have h1 := fol_of hn hc hV hS q1
      have hfi : f ≠ i := fun h => by rw [h] at h1; exact (fol_iff hn hc).1 h1 b hl.1 hl.2
      have q2 : Own b (x f).1 := q2
      rw [at_col hn hc h1] at q2
      have hsg : sigOf n (palette col) b X p = ((sg e col b Ξ f).1, (sg e col b Ξ f).2 - v) := by
        unfold sigOf sg
        rw [hcf ((fol_iff hn hc).1 h1) hfi, hf, eX, sig_shift]
        simp only
        rw [at_col hn hc h1]
      rw [hsg] at e1 e2
      refine .inr ⟨t, f, ⟨t0, t1⟩, ⟨h1, q2⟩, Prod.ext ?_ ?_⟩
      · rw [part_fst]
        have e1 : (x i).1 - b = t * ((sg e col b Ξ f).1 - b) := e1
        show (x i).1 = b + t * ((sg e col b Ξ f).1 - b)
        linarith
      · rw [part_snd]
        have e2 : (x i).2 - v - X = t * ((sg e col b Ξ f).2 - v - X) := e2
        show (x i).2 = Ξ + t * ((sg e col b Ξ f).2 - Ξ)
        rw [eX] at e2
        linear_combination e2
  rcases hX with ⟨-, -, hr⟩ | ⟨-, hr⟩
  · exact arms (hr b hl.1 _ hcS hl.2)
  · rcases hr b hl.1 _ hcS hl.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
    · exact .inl h
    · exact .inl (congrArg Prod.fst h)
    · exact .inl h
    · exact arms h
    · exact .inl h

/-- `reads_spot` for `Fixed`. -/
theorem fixed_spot (hn : 5 ≤ n) (hc : Cells x e) (hA : Fixed e col Ξ x)
    (hl : Leads x b i) (hV : Shows col x i v S) (hS : Sound n (palette col) S) :
    (x i).1 = b ∨ ∃ t f, (0 ≤ t ∧ t ≤ 1) ∧ (Fol e f ∧ Own b (colOf e f)) ∧ x i = partWay (b, Ξ) (sg e col b Ξ f) t :=
  reads_spot hn hc (hA.reads hn hc) hl hV hS

/-- **In a good view a leader goes on a calm way** (`SevenRowCalm.anch_good`, with the weaker `Fixed`). -/
theorem reads_good (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Reads e col Ξ x) (hl : Leads x b i)
    (hQ : Sight (lower (x i).2 x) col i Q) (hS : Sound n (palette col) (insert (((x i).1, 0), a) Q))
    (hs : Three.LeaderStep σ n (palette col) Q b (x i).1 s) : Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) := by
  have hb0 := ne_zero hn hodd hl.1
  have hV := shows_lead hQ a
  have hsp := reads_spot hn hc hA hl hV hS
  have hq : SevenRowGroups.Quiet e col b Ξ (x i) := by
    rcases hsp with h | ⟨t, f, ⟨t0, t1⟩, ⟨f1, f2⟩, h⟩
    · exact .inl (by rw [h, offs_base hb0])
    · rw [h]; exact (quiet_ray hn hodd hl.1 f1 f2 t0 t1).1
  have hdisc : (x i).1 = b ∨ (offs b (x i).1) ^ 2 + (Ξ - (x i).2) ^ 2 ≤ 1 / 9 := by
    refine hsp.imp_right ?_
    rintro ⟨t, f, ⟨t0, t1⟩, ⟨f1, f2⟩, h⟩
    have := (quiet_ray (col := col) (Ξ := Ξ) hn hodd hl.1 f1 f2 t0 t1).2
    rw [← h] at this
    rw [this]; nlinarith
  have home : ∀ X, X = Ξ - (x i).2 → s = (b, X) → Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) := fun X hX h => by
    rw [h, hX]; simp only [sub_add_cancel]; exact calm_home hb0 hq hdisc
  have stay : s = ((x i).1, 0) → Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) := fun h => by
    rw [h, show (((x i).1, (0 : ℝ) + (x i).2) : ℝ × ℝ) = x i from Prod.ext rfl (zero_add _)]
    exact calm_self hq
  have hno : ¬ Outside b (x i).1 := (hS.1 b hl.1 _ (Finset.mem_insert_self _ _) hl.2).2
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb q (Finset.mem_insert_of_mem hq) hw).1
  have ownxi : ∀ {X}, (∀ q ∈ Q, Foll n q.1.1 → Own b q.1.1 → Good (palette col) X q) → X = Ξ - (x i).2 := fun {X} h =>
    hA.own hl.1 (fun h => absurd hl.2 ((fol_iff hn hc).1 h b hl.1)) fun g hgi _ h1 h2 => h _ (hQ.mem hgi) h1 h2
  unfold Three.LeaderStep at hs
  rw [hT] at hs
  rcases hs with ⟨-, h⟩ | ⟨-, ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨-, ⟨-, X, hj, ht⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, X, hX, ht⟩ |
    ⟨-, ⟨-, X, hX, ht⟩ | ⟨-, w, -, hB⟩⟩⟩⟩⟩
  · exact stay h
  · exfalso
    rcases hB with hB | ⟨l, hlQ, b₁, hb₁, -, hw₁, hB⟩
    · exact hno hB
    · exact (hS.1 b₁ hb₁ l (Finset.mem_insert_of_mem hlQ) hw₁).2 hB
  · obtain rfl := ownxi hj.2.1
    exact signal_calm hn hodd hc hl hq hV hS hQ hj.2 ht
  · exact stay h
  · have eX := hA.pattern (fun g hgi => hQ.mem hgi) hX.1.1
    rcases ht with ⟨-, h⟩ | ⟨h0, ⟨-, k, -, h⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩⟩
    · exact home X eX h
    · rw [h]
      exact calm_col hb0 (not_not.1 fun h => h0 (.inl h)) rfl
    · exact home X eX h
    · exact stay h
  · have eX := ownxi fun q hq hf _ => hX.1 q hq hf
    rcases ht with ⟨hr, ht⟩ | ⟨-, h⟩
    · subst eX
      have hr1 := hr.1
      rw [hT] at hr1
      exact signal_calm hn hodd hc hl hq hV hS hQ hr1 ht
    · exact home X eX h
  · rcases hB with ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd h hno
    · rw [h]
      refine calm_out hb0 hq ?_ fun _ => .inl (zero_add _)
      show _ ≤ offs b (b + outward σ b (x i).1 * (2 / 5))
      rw [offs_out hb0]; exact min_le_left _ _
    · exact absurd (not_not.1 h).1 hno

/-- `reads_good` for `Fixed`. -/
theorem fixed_good (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Fixed e col Ξ x) (hl : Leads x b i)
    (hQ : Sight (lower (x i).2 x) col i Q) (hS : Sound n (palette col) (insert (((x i).1, 0), a) Q))
    (hs : Three.LeaderStep σ n (palette col) Q b (x i).1 s) : Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) :=
  reads_good hn hodd hc (hA.reads hn hc) hl hQ hS hs

/-- **One *Look* of a leader**: a calm way, or a way along an axis. -/
theorem fixed_axis (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Fixed e col Ξ x) (hl : Leads x b i) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) ∨ s.2 = 0 ∨ s.1 = (x i).1 := by
  have hb0 := ne_zero hn hodd hl.1
  have hv := view_pts hQ
  rcases hs with ⟨-, H, hH, ⟨h, -⟩ | ⟨-, b₁, hb₁, hw₁, rfl⟩⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · exact absurd hl.2 (h b hl.1)
  · obtain rfl := wide_unique hn hb₁ hl.1 hw₁ hl.2
    have h0 := ((homeAt_iff hv).1 hH).2.1 _ i hl
    refine .inl fun γ g0 g1 => .inl ?_
    rw [part_fst, offs_mix hb0, offs_base hb0]
    exact le_mix g0 g1 h0.1.1 le_rfl
  · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
  · exact absurd hl.2 (h' b hl.1)
  obtain rfl := wide_unique hn hb₁ hl.1 hw₁ hl.2
  rcases hs with ⟨⟨a, -, hS⟩, hs⟩ | ⟨-, w, -, hB⟩
  · exact .inl (fixed_good hn hodd hc hA hl hQ hS hs)
  rcases hB with ⟨-, ⟨-, l, -, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩ <;>
    first | exact .inr (.inl rfl) | exact .inr (.inr rfl)

/-- **The same with a follower that is low**: a calm way, or from a point that is not quiet a way at one height
(`SevenRowCalm.anch_look`, with the weaker `Fixed`). -/
theorem reads_low (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Reads e col Ξ x) (hl : Leads x b i)
    (hlow : ∃ f, Fol e f ∧ (x f).2 ≤ Ξ - 5 / 4)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) ∨ (¬ SevenRowGroups.Quiet e col b Ξ (x i) ∧ s.2 = 0) := by
  have hb0 := ne_zero hn hodd hl.1
  obtain ⟨g, g1, g2⟩ := hlow
  have hH : ∀ H, ¬ HomeX x H := fun H hH => by
    have h1 := hA.home hH
    have h2 := hH.1 g ((fol_iff hn hc).1 g1)
    linarith
  by_cases hG : ∃ a ∈ palette col, Sound n (palette col) (insert (((x i).1, 0), a) Q)
  · have hv := view_pts hQ
    rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, -, ⟨h', -⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · exact absurd ((homeAt_iff hv).1 h) (hH _)
    · exact absurd hl.2 (h' b hl.1)
    · by_cases hq : SevenRowGroups.Quiet e col b Ξ (x i)
      · left
        rw [h, show (((x i).1, (0 : ℝ) + (x i).2) : ℝ × ℝ) = x i from Prod.ext rfl (zero_add _)]
        exact calm_self hq
      · exact .inr ⟨hq, by rw [h]⟩
    · exact absurd hl.2 (h' b hl.1)
    obtain rfl := wide_unique hn hb₁ hl.1 hw₁ hl.2
    rcases hs with ⟨⟨a, -, hS⟩, hs⟩ | ⟨hno, -⟩
    · exact .inl (reads_good hn hodd hc hA hl hQ hS hs)
    · exact absurd hG hno
  · have flat : Ξ - 1 / 2 < (x i).2 → offs b (x i).1 < 0 → s.2 = 0 := fun h3 h0 =>
      break_flat hn hl hQ hs hH hG h0 ((fol_iff hn hc).1 g1) (by linarith)
    obtain ⟨h1, h2, -⟩ := unsound_goes hn hl hb0 hQ rfl hs
      (fun ⟨H, h⟩ => hH H (by
        have := (homeAt_iff (n := n) (H := H) (v := 0) (SevenSpan.image_iff x)).1 h
        rwa [add_zero] at this))
      (fun ⟨a, ha, hS⟩ => hG ⟨a, ha, by rw [Length.sight_insert _ hQ rfl]; exact Length.sound_down _ hS⟩)
    by_cases hq : SevenRowGroups.Quiet e col b Ξ (x i)
    · left
      rcases lt_or_ge (Ξ - 1 / 2) (x i).2 with h3 | h3
      · exact calm_out hb0 hq h1 fun h0 => .inl (by show s.2 + (x i).2 = _; rw [flat h3 h0, zero_add])
      · refine fun γ g0 g1 => .inr (.inr (.inl ?_))
        have : (partWay (x i) (s.1, s.2 + (x i).2) γ).2 ≤ (x i).2 := by
          rw [part_snd]; exact mix_le g0 g1 le_rfl (by show s.2 + (x i).2 ≤ _; linarith)
        linarith
    · have hq' := hq
      simp only [SevenRowGroups.Quiet, not_or] at hq'
      exact .inr ⟨hq, flat (by linarith [not_lt.1 hq'.2.2.1]) (not_le.1 hq'.1)⟩

/-- `reads_low` for `Fixed`. -/
theorem fixed_low (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Fixed e col Ξ x) (hl : Leads x b i)
    (hlow : ∃ f, Fol e f ∧ (x f).2 ≤ Ξ - 5 / 4)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) ∨ (¬ SevenRowGroups.Quiet e col b Ξ (x i) ∧ s.2 = 0) :=
  reads_low hn hodd hc (hA.reads hn hc) hl hlow hQ hs

/-- A way with at most one wrong call. -/
def Thin (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (p z : ℝ × ℝ) : Prop :=
  ∀ f g β γ, 0 ≤ β → β ≤ 1 → 0 ≤ γ → γ ≤ 1 → Wrong e col b Ξ f (partWay p z β) → Wrong e col b Ξ g (partWay p z γ) → f = g

theorem wrong_low (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (h : Wrong e col b Ξ f z) : z.2 < Ξ := by
  obtain ⟨h1, h2, k, k1, k2, -, rfl⟩ := h
  exact (sig_point (Ξ := Ξ) hn hodd hb (on_col f) h2 (foll_far h1 hb) k1 k2).2.1

theorem Thin.of (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) {p z : ℝ × ℝ} (h : Calm e col b Ξ p z ∨ z.2 = p.2 ∨ z.1 = p.1) :
    Thin e col b Ξ p z := fun f g β γ b0 b1 _ _ h1 h2 => by
  have hb0 := ne_zero hn hodd hb
  rcases h with h | h | h
  · exact absurd (h β b0 b1) (h1.loud hn hodd hb)
  · have e1 : ∀ β, (partWay p z β).2 = p.2 := fun β => by rw [part_snd, h]; ring
    obtain ⟨a1, a2⟩ := h1.circle hn hodd hb
    obtain ⟨c1, c2⟩ := h2.circle hn hodd hb
    rw [e1] at a2 c2
    have h3 : (offs b (partWay p z β).1 - offs b (partWay p z γ).1) * (offs b (partWay p z β).1 + offs b (partWay p z γ).1) = 0 := by
      linear_combination a2 - c2
    have h4 := (mul_eq_zero.1 h3).resolve_right (by intro h; linarith)
    have h5 : partWay p z β = partWay p z γ := Prod.ext (offs_inj hb0 (sub_eq_zero.1 h4)) (by rw [e1, e1])
    rw [h5] at h1
    exact h1.one hb h2
  · have e1 : ∀ β, (partWay p z β).1 = p.1 := fun β => by rw [part_fst, h]; ring
    have a2 := (h1.circle hn hodd hb).2
    have c2 := (h2.circle hn hodd hb).2
    have a1 := wrong_low hn hodd hb h1
    have c1 := wrong_low hn hodd hb h2
    rw [e1] at a2 c2
    have h3 : ((partWay p z β).2 - (partWay p z γ).2) * ((Ξ - (partWay p z β).2) + (Ξ - (partWay p z γ).2)) = 0 := by
      linear_combination c2 - a2
    have h4 := (mul_eq_zero.1 h3).resolve_right (by intro h; linarith)
    have h5 : partWay p z β = partWay p z γ := Prod.ext (by rw [e1, e1]) (sub_eq_zero.1 h4)
    rw [h5] at h1
    exact h1.one hb h2

theorem part_part {p z : ℝ × ℝ} {γ : ℝ} : partWay (partWay p z β) z γ = partWay p z (β + γ * (1 - β)) :=
  Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)

theorem Thin.move {p z : ℝ × ℝ} (h : Thin e col b Ξ p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Thin e col b Ξ (partWay p z β) z :=
  fun f g γ γ' g0 g1 g0' g1' h1 h2 => by
    rw [part_part] at h1 h2
    exact h f g _ _ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) h1 h2

theorem Thin.toward {p z D : ℝ × ℝ} (h : Thin e col b Ξ p D) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hz : z = partWay p D β) :
    Thin e col b Ξ p z := fun f g γ γ' g0 g1 g0' g1' h1 h2 => by
  have e1 : ∀ γ, partWay p (partWay p D β) γ = partWay p D (γ * β) := fun γ =>
    Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)
  rw [hz, e1] at h1 h2
  exact h f g _ _ (mul_nonneg g0 b0) (by nlinarith) (mul_nonneg g0' b0) (by nlinarith) h1 h2

/-- **Two wrong calls in a half**: one from the old way, one from the height of the first *Look*. -/
theorem called_two (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hb : Base n b) (hT : ∀ l, Leads x b l → Thin e col b Ξ (x l) (y l))
    (h : ℝ → Option ℝ) : (Finset.univ.filter fun f => Own b (colOf e f) ∧ SevenRowCalm.Called e col Ξ x y h f).card ≤ 2 := by
  have hb0 := ne_zero hn hodd hb
  set A := Finset.univ.filter fun f => ∃ l β, 0 ≤ β ∧ β ≤ 1 ∧ Leads x b l ∧ Wrong e col b Ξ f (partWay (x l) (y l) β) with hA
  set B := Finset.univ.filter fun f => ∃ p, Wrong e col b Ξ f p ∧ h b = some p.2 with hB
  have hsub : (Finset.univ.filter fun f => Own b (colOf e f) ∧ SevenRowCalm.Called e col Ξ x y h f) ⊆ A ∪ B := fun f hf => by
    obtain ⟨-, ho, b₁, l, p, hl, hW, hh⟩ := Finset.mem_filter.1 hf
    obtain rfl := own_unique hl.1 hb (on_col f) hW.2.1 ho
    rcases hh with ⟨β, b0, b1, rfl⟩ | hh
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, l, β, b0, b1, hl, hW⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hW, hh⟩)
  have cA : A.card ≤ 1 := Finset.card_le_one.2 fun f hf g hg => by
    obtain ⟨-, l, β, b0, b1, k1, w1⟩ := Finset.mem_filter.1 hf
    obtain ⟨-, l', γ, c0, c1, k2, w2⟩ := Finset.mem_filter.1 hg
    obtain rfl := Settle.lead_one hn hc k1 k2
    exact hT l k1 f g β γ b0 b1 c0 c1 w1 w2
  have cB : B.card ≤ 1 := Finset.card_le_one.2 fun f hf g hg => by
    obtain ⟨-, p, w1, h1⟩ := Finset.mem_filter.1 hf
    obtain ⟨-, q, w2, h2⟩ := Finset.mem_filter.1 hg
    have e1 : q.2 = p.2 := Option.some.inj (h2.symm.trans h1)
    refine Thin.of (e := e) (col := col) (Ξ := Ξ) hn hodd hb (.inr (.inl e1)) f g 0 1 le_rfl zero_le_one zero_le_one le_rfl ?_ ?_
    · rwa [part_zero]
    · rwa [show partWay p q 1 = q from Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le A B
  omega

/-- A leader calls the follower `i` down to the height `T`; then all others of the half are on `Ξ` or on their rows, the nearer ones on
their rows. -/
def Down (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) (i : Fin n) (T : ℝ) : Prop :=
  ∃ b l k, (Leads x b l ∧ Own b (colOf e i) ∧ 1 ≤ k ∧ k ≤ (palette col).card ∧
    x l = sig n (palette col).card b Ξ (colOf e i) k ∧ T = row Ξ k ∧ T ≤ (x i).2) ∧
    ∀ f, Fol e f → f ≠ i → Own b (colOf e f) → ((x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f) ∧
      (|colOf e f - b| < |colOf e i - b| → (x f).2 = rowOf col Ξ f)

/-- The follower `i` is near a row and `T` is on it or near it. -/
def Beside (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) (i : Fin n) (T : ℝ) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ |(x i).2 - row Ξ k| ≤ 1 / 4 ∧ |T - row Ξ k| ≤ 1 / 4 ∧
    (Far e col i → k = rk (palette col) (col i) → T = row Ξ k ∨ T = (x i).2)

/-- **One *Look* of a follower under a fixed reading.**  It stays; or a leader calls it down, and then all others of its half are on `Ξ`
or on their rows, the nearer ones on their rows; or it is near a row and goes there or `1/4` beside it. -/
theorem reads_call (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Reads e col Ξ x) (hi : Fol e i) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    s.2 + (x i).2 = (x i).2 ∨ Down e col Ξ x i (s.2 + (x i).2) ∨ Beside e col Ξ x i (s.2 + (x i).2) := by
  have hv := view_pts hQ
  have hu : Inner n (x i).1 := (fol_iff hn hc).1 hi
  have eu := at_col hn hc hi
  have stay : s = ((x i).1, 0) → s.2 + (x i).2 = (x i).2 := fun h => by rw [h]; exact zero_add _
  have hrow : ∀ {X : ℝ} {k : ℕ}, X = Ξ - (x i).2 → row X k + (x i).2 = row Ξ k := fun {X k} h => by
    rw [h]; unfold row; ring
  rcases hs with ⟨-, H, -, ⟨-, h⟩ | ⟨h, -⟩⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h, -⟩⟩⟩
  · exact .inl (stay h)
  · exact absurd hu h
  · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
  swap
  · exact absurd hu h
  rcases hs with ⟨hg, ht⟩ | ⟨-, h⟩
  swap
  · exact .inl (stay h)
  obtain ⟨S, hV, hS⟩ := shows_gate hQ hg
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨c, hcS, -⟩ := hV.all j
    exact (hS.1 b hb _ hcS hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hqQ, hnq, X, k, ⟨hs1, k1, k2, ho, -, hgood⟩, hk0, -, h⟩ | ⟨-, h⟩⟩ |
    ⟨-, ⟨-, h⟩ | ⟨-, ⟨-, c, hcK, X, hRd, hRp⟩ | ⟨-, h⟩⟩⟩
  · obtain ⟨l, -, rfl⟩ := (hQ q).1 hqQ
    have hl : Leads x b l := ⟨hb, wide_of_near hnq⟩
    have own : ∀ f, Fol e f → f ≠ i → Own b (x f).1 → Good (palette col) X (((x f).1, (x f).2 - (x i).2), col f) := fun f hf hfi h2 =>
      hgood _ (hQ.mem hfi) (foll_of hn hc hf) h2 fun h => hfi (by
        have h : (x f).1 = (x i).1 := (Prod.mk.inj h).1
        rw [at_col hn hc hf, eu] at h
        exact col_inj h)
    have ho : Own b (x i).1 := ho
    have hp := sig_point (Ξ := X) hn hodd hb (on_col i) (by rw [← eu]; exact ho) (foll_far hi hb) k1 k2
    rw [← eu] at hp
    have hs2 : ((x l).1, (x l).2 - (x i).2) = sig n (palette col).card b X (x i).1 k := hs1
    obtain rfl : X = Ξ - (x i).2 := hA.own hb (fun _ => ⟨l, hl, by
      have h1 : (x l).1 = (sig n (palette col).card b X (x i).1 k).1 := (Prod.mk.inj hs2).1
      have h2 : (x l).2 - (x i).2 = (sig n (palette col).card b X (x i).1 k).2 := congrArg Prod.snd hs2
      rw [h1, h2]; exact ⟨hp.1, hp.2.2.1, hp.2.1⟩⟩) fun g hgi hg _ h2 => own g hg hgi h2
    have hs1 : ((x l).1, (x l).2 - (x i).2) = sig n (palette col).card b (Ξ - (x i).2) (x i).1 k := hs1
    rw [eu] at ho hs1
    rw [sig_shift] at hs1
    have hxl : x l = sig n (palette col).card b Ξ (colOf e i) k :=
      Prod.ext (Prod.mk.inj hs1).1 (by
        have h : (x l).2 - (x i).2 = (sig n (palette col).card b Ξ (colOf e i) k).2 - (x i).2 := congrArg Prod.snd hs1
        linarith)
    have e1 : s.2 + (x i).2 = row Ξ k := by rw [h]; exact hrow rfl
    refine .inr (.inl ⟨b, l, k, ⟨hl, ho, k1, k2, hxl, e1, ?_⟩, fun f hf hfi hfo => ⟨(good_iff (v := (x i).2)).1 (own f hf hfi ?_), ?_⟩⟩)
    · rw [h]; show row (Ξ - (x i).2) k + (x i).2 ≤ (x i).2; linarith
    · rw [at_col hn hc hf]; exact hfo
    · obtain ⟨X, hX⟩ := id hS.2
      have eX := hA.xi hV hX
      rw [eX] at hX
      exact call_nearer hn hodd hc hV hS hX hl hi ho k1 k2 hxl hf hfi hfo
  · exact .inl (stay h)
  · exact .inl (stay h)
  · -- the final phase
    have eX := hA.pattern (fun g hgi => Finset.mem_insert_of_mem (hQ.mem hgi)) hRd.1
    have h1 := (hRd.1.1.2.1 _ (Finset.mem_insert_self _ _) hu.foll).1
    have h1 : |0 - row X (rk (palette col) c)| ≤ 1 / 4 := h1
    have hr := hrow (k := rk (palette col) c) eX
    have near : |(x i).2 - row Ξ (rk (palette col) c)| ≤ 1 / 4 := by
      rw [← hr]
      have : (x i).2 - (row X (rk (palette col) c) + (x i).2) = 0 - row X (rk (palette col) c) := by ring
      rw [this]; exact h1
    have far : Far e col i → c = col i → ¬ ∃ b, Needs n (palette col) (insert (((x i).1, 0), c) Q) X (x i).1 c b := by
      rintro ⟨-, hF⟩ rfl ⟨b, hb, hcl, -⟩
      obtain ⟨g, hg, hgc, hlt⟩ := hF b hb
      have hgi : g ≠ i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      have h1 : |(x i).1 - b| ≤ |(x g).1 - b| :=
        hcl _ (Finset.mem_insert_of_mem (hQ.mem hgi)) ((fol_iff hn hc).1 hg).foll hgc
      rw [eu, at_col hn hc hg] at h1
      exact absurd hlt (not_lt.2 h1)
    have same : rk (palette col) c = rk (palette col) (col i) → c = col i := fun h => rk_inj hcK (mem_palette col i) h
    have fin := fun (a : |s.2 + (x i).2 - row Ξ (rk (palette col) c)| ≤ 1 / 4)
        (b : Far e col i → c = col i → s.2 + (x i).2 = row Ξ (rk (palette col) c)) =>
      (⟨_, rk_pos hcK, rk_le _ _, near, a, fun hF hk => .inl (b hF (same hk))⟩ : ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧
        |(x i).2 - row Ξ k| ≤ 1 / 4 ∧ |s.2 + (x i).2 - row Ξ k| ≤ 1 / 4 ∧
        (Far e col i → k = rk (palette col) (col i) → s.2 + (x i).2 = row Ξ k ∨ s.2 + (x i).2 = (x i).2))
    rcases hRp with ⟨-, h⟩ | ⟨-, ⟨⟨hN, -⟩, ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩
    · exact .inl (stay h)
    · refine .inr (.inr (fin ?_ fun hF hk => absurd hN (far hF hk)))
      rw [h, abs_le]
      simp only
      constructor <;> linarith
    · refine .inr (.inr (fin ?_ fun hF hk => absurd hN (far hF hk)))
      rw [h, abs_le]
      simp only
      constructor <;> linarith
    · exact .inl (stay h)
    · have e1 : s.2 + (x i).2 = row Ξ (rk (palette col) c) := by rw [h]; exact hr
      exact .inr (.inr (fin (by rw [e1, sub_self, abs_zero]; norm_num) fun _ _ => e1))
  · exact .inl (stay h)

/-- `reads_call` for `Fixed`. -/
theorem foll_call (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Fixed e col Ξ x) (hi : Fol e i) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    s.2 + (x i).2 = (x i).2 ∨ Down e col Ξ x i (s.2 + (x i).2) ∨ Beside e col Ξ x i (s.2 + (x i).2) :=
  reads_call hn hodd hc (hA.reads hn hc) hi hW hQ hs

theorem dest_of (h : T = (x i).2 ∨ Down e col Ξ x i T ∨ Beside e col Ξ x i T) : Dest e col Ξ x i (x i).2 T :=
  h.imp_right (Or.imp_left fun ⟨b, l, k, h, _⟩ => ⟨b, l, k, h⟩)

/-- The heights that a destination keeps: between the lowest row less `1/4` and `Ξ`; and it is not above the place, or at most `Ξ - 5/4`. -/
theorem dest_span (hT : Dest e col Ξ x f p T) (h : Ξ - (palette col).card - 1 ≤ p ∧ p ≤ Ξ) :
    (Ξ - (palette col).card - 1 ≤ T ∧ T ≤ Ξ) ∧ (T ≤ p ∨ T ≤ Ξ - 5 / 4) := by
  rcases hT with rfl | ⟨-, -, k, -, -, k1, k2, -, rfl, h4⟩ | ⟨k, k1, k2, -, h5, -⟩
  · exact ⟨h, .inl le_rfl⟩
  · have h2 : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    exact ⟨⟨by unfold row; linarith, h4.trans h.2⟩, .inl h4⟩
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
    have h2 : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    have h5 := abs_le.1 h5
    unfold row at h5
    exact ⟨⟨by linarith, by linarith⟩, .inr (by linarith)⟩

/-- `SevenHeightReach.Tame.look` at any height. -/
theorem tame_look (hf : Fol e f) (hT : Dest e col Ξ x f p T) (hno : ∀ b l, Leads x b l → ¬ Wrong e col b Ξ f (x l))
    (b0 : 0 ≤ β) (b1 : β ≤ 1) : Tame e col Ξ f p (p + β * (T - p)) := by
  rcases hT with rfl | ⟨b, l, k, hl, ho, k1, k2, h1, rfl, h4⟩ | ⟨k, -, -, h4, h5, h6⟩
  · exact .inr (.inl (by ring))
  · have hk : k = rk (palette col) (col f) := by
      by_contra hk
      exact hno b l hl ⟨hf, ho, k, k1, k2, hk, h1⟩
    have er : rowOf col Ξ f = row Ξ k := by rw [hk]; rfl
    exact .inl ⟨le_mix b0 b1 (by rw [er]; exact h4) (by rw [er]), mix_le b0 b1 le_rfl h4⟩
  · by_cases hTp : T = p
    · exact .inr (.inl (by rw [hTp]; ring))
    by_cases hd : Far e col f ∧ k = rk (palette col) (col f) ∧ T = row Ξ k ∧ T ≤ p
    · obtain ⟨-, hk, h7, h8⟩ := hd
      have er : rowOf col Ξ f = T := by rw [h7, hk]; rfl
      exact .inl ⟨by rw [er]; exact le_mix b0 b1 h8 le_rfl, mix_le b0 b1 le_rfl h8⟩
    refine .inr (.inr ⟨k, h4, mix_near b0 b1 h4 h5, fun hF hk => ?_⟩)
    rcases h6 hF hk with h' | h'
    · have h7 : p ≤ T := (not_le.1 fun h => hd ⟨hF, hk, h', h⟩).le
      have er : rowOf col Ξ f = T := by rw [h', hk]; rfl
      exact ⟨le_mix b0 b1 le_rfl h7, mix_le b0 b1 (by rw [er]; exact h7) er.ge⟩
    · exact absurd h' hTp

theorem at_row (h : (x f).2 = rowOf col Ξ f) : AtRow e col Ξ x f := ⟨by rw [h, sub_self, abs_zero]; norm_num, fun _ => h⟩

theorem row_low (f : Fin n) : rowOf col Ξ f ≤ Ξ - 3 / 2 := by
  have : (1 : ℝ) ≤ (rk (palette col) (col f) : ℕ) := by exact_mod_cast rk_pos (mem_palette col f)
  rw [rowOf_eq]; linarith

theorem AtRow.low (h : AtRow e col Ξ x f) : (x f).2 ≤ Ξ - 5 / 4 := by
  have := (abs_le.1 h.1).2
  have := row_low (col := col) (Ξ := Ξ) f
  linarith

/-- Every robot belongs to a half. -/
theorem own_base (hn : 5 ≤ n) (hodd : ¬ Odd n) (f : Fin n) : ∃ b, Base n b ∧ Own b (colOf e f) := by
  have h0 : 0 < half n := SevenRowGroups.half_pos hn
  rcases le_total 0 (colOf e f) with h | h
  · exact ⟨_, (base_even hodd).2 (.inl rfl), mul_nonneg h h0.le⟩
  · exact ⟨_, (base_even hodd).2 (.inr rfl), mul_nonneg_of_nonpos_of_nonpos h (by linarith)⟩

/-! ## The states before and after the first follower is low -/

/-- `f` is neither resting on `Ξ` nor near its row. -/
def Mid (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x y : Fin n → ℝ × ℝ) (f : Fin n) : Prop :=
  ¬ ((x f).2 = Ξ ∧ (y f).2 = Ξ) ∧ ¬ AtRow e col Ξ x f

/-- The heights of the followers, places `x` and targets `y`. -/
def Held (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x y : Fin n → ℝ × ℝ) : Prop := ∀ f, Fol e f →
  (Ξ - (palette col).card - 1 ≤ (x f).2 ∧ (x f).2 ≤ Ξ) ∧ (Ξ - (palette col).card - 1 ≤ (y f).2 ∧ (y f).2 ≤ Ξ) ∧
    ((y f).2 ≤ (x f).2 ∨ (y f).2 ≤ Ξ - 5 / 4)

/-- **Before a follower is low**: in each half all followers but one rest on `Ξ`, and the one is the nearest to its leader, or it has left
`Ξ`; the ways of the leaders are thin. -/
structure Early (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x y : Fin n → ℝ × ℝ) : Prop where
  half : ∀ b, Base n b → ∃ g, (Fol e g ∧ Own b (colOf e g)) ∧
    (∀ f, Fol e f → Own b (colOf e f) → f ≠ g → (x f).2 = Ξ ∧ (y f).2 = Ξ) ∧ ((y g).2 = Ξ → (x g).2 = Ξ) ∧
    ((x g).2 = Ξ → ∀ f, Fol e f → Own b (colOf e f) → |colOf e g - b| ≤ |colOf e f - b|)
  thin : ∀ b l, Leads x b l → Thin e col b Ξ (x l) (y l)

theorem Early.fixed (hn : 5 ≤ n) (hodd : ¬ Odd n) (hF : SevenRowCalm.Full e col) (h : Early e col Ξ x y) : Fixed e col Ξ x := by
  refine fixed_of hn hodd hF (C := fun f => Fol e f ∧ (x f).2 ≠ Ξ) (fun b hb => ?_) fun f hf hC =>
    .inl (by_contra fun h => hC ⟨hf.1, h⟩)
  obtain ⟨g, -, h1, -⟩ := h.half b hb
  suffices k : (Finset.univ.filter fun f => Own b (colOf e f) ∧ (Fol e f ∧ (x f).2 ≠ Ξ)).card ≤ 4 by convert k
  refine (Finset.card_le_card (t := {g}) fun f hf => ?_).trans (by rw [Finset.card_singleton]; norm_num)
  obtain ⟨-, a1, a2, a3⟩ := Finset.mem_filter.1 hf
  exact Finset.mem_singleton.2 (by_contra fun hfg => a3 (h1 f a2 a1 hfg).1)

theorem AtRow.move (h : AtRow e col Ξ x f) (h' : AtRow e col Ξ y f) (b0 : 0 ≤ β) (b1 : β ≤ 1) {x' : Fin n → ℝ × ℝ}
    (hx : (x' f).2 = (x f).2 + β * ((y f).2 - (x f).2)) : AtRow e col Ξ x' f :=
  ⟨by rw [hx]; exact mix_near b0 b1 h.1 h'.1, fun hF => by rw [hx, h.2 hF, h'.2 hF]; ring⟩

end grid

/-! ## The run after the followers are on `Ξ` and on their rows -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H : ℝ}
  {f g : Fin w.1.n} {s t T : ℕ}

/-- One event of a follower under a fixed reading. -/
theorem reads_event (D : Even r α c e) (hA : Reads e w.1.col Ξ (placesAt r α c t)) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) (hf : Fol e f) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 + β * ((aimsAt r α c t f).2 - (placesAt r α c t f).2) ∧
      (aimsAt r α c (t + 1) f).2 = (aimsAt r α c t f).2) ∨
    ((placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 ∧ ∃ β Z, 0 ≤ β ∧ β ≤ 1 ∧
      (aimsAt r α c (t + 1) f).2 = (placesAt r α c t f).2 + β * (Z - (placesAt r α c t f).2) ∧
      (Z = (placesAt r α c t f).2 ∨ Down e w.1.col Ξ (placesAt r α c t) f Z ∨ Beside e w.1.col Ξ (placesAt r α c t) f Z)) := by
  rcases D.event t f with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
  · exact .inl ⟨β, b0, b1, by rw [e1, part_snd], by rw [e2]⟩
  · exact .inr ⟨by rw [e1], β, _, b0, b1, by rw [hz, part_snd], reads_call D.n5 D.even (D.cells t) hA hf hW hQ hd⟩

/-- `reads_event` for `Fixed`. -/
theorem foll_event (D : Even r α c e) (hA : Fixed e w.1.col Ξ (placesAt r α c t)) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) (hf : Fol e f) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 + β * ((aimsAt r α c t f).2 - (placesAt r α c t f).2) ∧
      (aimsAt r α c (t + 1) f).2 = (aimsAt r α c t f).2) ∨
    ((placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 ∧ ∃ β Z, 0 ≤ β ∧ β ≤ 1 ∧
      (aimsAt r α c (t + 1) f).2 = (placesAt r α c t f).2 + β * (Z - (placesAt r α c t f).2) ∧
      (Z = (placesAt r α c t f).2 ∨ Down e w.1.col Ξ (placesAt r α c t) f Z ∨ Beside e w.1.col Ξ (placesAt r α c t) f Z)) :=
  reads_event D (hA.reads D.n5 (D.cells t)) hW hf

theorem Held.next_reads (D : Even r α c e) (hA : Reads e w.1.col Ξ (placesAt r α c t)) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h)
    (h : Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)) :
    Held e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) := fun f hf => by
  obtain ⟨h1, h2, h3⟩ := h f hf
  rcases reads_event D hA hW hf with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, β, Z, b0, b1, e2, hZ⟩
  · rw [e1, e2]
    exact ⟨⟨le_mix b0 b1 h1.1 h2.1, mix_le b0 b1 h1.2 h2.2⟩, h2, h3.imp_left fun h => le_mix b0 b1 h le_rfl⟩
  · obtain ⟨h4, h5⟩ := dest_span (dest_of hZ) h1
    rw [e1, e2]
    refine ⟨h1, ⟨le_mix b0 b1 h1.1 h4.1, mix_le b0 b1 h1.2 h4.2⟩, ?_⟩
    rcases h5 with h5 | h5
    · exact .inl (mix_le b0 b1 le_rfl h5)
    · rcases le_total Z (placesAt r α c t f).2 with h6 | h6
      · exact .inl (mix_le b0 b1 le_rfl h6)
      · exact .inr (mix_le b0 b1 (h6.trans h5) h5)

/-- `Held.next_reads` for `Fixed`. -/
theorem Held.next (D : Even r α c e) (hA : Fixed e w.1.col Ξ (placesAt r α c t)) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h)
    (h : Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)) :
    Held e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) :=
  h.next_reads D (hA.reads D.n5 (D.cells t)) hW

theorem not_beside {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {i : Fin n} {Z : ℝ}
    (h : Beside e col Ξ x i Z) : (x i).2 ≠ Ξ := fun h0 => by
  obtain ⟨k, k1, -, h1, -⟩ := h
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have h1 := abs_le.1 h1
  unfold row at h1
  linarith

theorem Early.next (D : Even r α c e) (hF : SevenRowCalm.Full e w.1.col) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h)
    (h : Early e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)) (hH : Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t))
    (high : ∀ f, Fol e f → Ξ - 5 / 4 < (placesAt r α c t f).2) :
    Early e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) := by
  have hA := h.fixed D.n5 D.even hF
  refine ⟨fun b hb => ?_, fun b l hl => ?_⟩
  · obtain ⟨g, ⟨g1, g2⟩, h1, h2, h3⟩ := h.half b hb
    refine ⟨g, ⟨g1, g2⟩, fun f hf hfo hfg => ?_, ?_⟩
    · obtain ⟨a1, a2⟩ := h1 f hf hfo hfg
      rcases foll_event D hA hW hf with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, β, Z, b0, b1, e2, hZ⟩
      · exact ⟨by rw [e1, a1, a2]; ring, by rw [e2, a2]⟩
      · refine ⟨e1.trans a1, ?_⟩
        rcases hZ with hZ | ⟨b', l, k, ⟨hl, ho, -⟩, hd⟩ | hZ
        · rw [e2, hZ, a1]; ring
        · exfalso
          obtain rfl := own_unique hl.1 hb (on_col f) ho hfo
          obtain ⟨d1, d2⟩ := hd g g1 (Ne.symm hfg) g2
          have h4 := high g g1
          have h5 := row_low (col := w.1.col) (Ξ := Ξ) g
          have d3 := d1.resolve_right fun h => by linarith
          rcases (h3 d3 f hf hfo).lt_or_eq with h6 | h6
          · have := d2 h6; linarith
          · exact hfg (dist_inj D.n5 D.even hb h6).symm
        · exact absurd a1 (not_beside hZ)
    · obtain ⟨k1, k2, k3⟩ := hH g g1
      rcases foll_event D hA hW g1 with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, β, Z, b0, b1, e2, hZ⟩
      · rw [e1, e2]
        refine ⟨fun h => by rw [h2 h, h]; ring, fun h => h3 (by_contra fun h4 => ?_)⟩
        have h5 := lt_of_le_of_ne k1.2 h4
        have h6 := lt_of_le_of_ne k2.2 fun h => h4 (h2 h)
        have := mix_le b0 b1 (le_max_left (placesAt r α c t g).2 (aimsAt r α c t g).2) (le_max_right (placesAt r α c t g).2 (aimsAt r α c t g).2)
        have := max_lt h5 h6
        linarith
      · rw [e1, e2]
        refine ⟨fun h => by_contra fun h4 => ?_, h3⟩
        have h5 := lt_of_le_of_ne k1.2 h4
        have h6 : Z < Ξ := by
          rcases (dest_span (dest_of hZ) k1).2 with h | h <;> linarith
        have := mix_le b0 b1 (le_max_left (placesAt r α c t g).2 Z) (le_max_right (placesAt r α c t g).2 Z)
        have := max_lt h5 h6
        linarith
  · have hlt := D.lead t hl
    have ht := h.thin b l hlt
    rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
    · rw [e1, e2]; exact ht.move b0 b1
    · rw [e1]
      refine (Thin.of D.n5 D.even hl.1 ?_).toward b0 b1 hz
      exact (fixed_axis D.n5 D.even (D.cells t) hA hlt hW hQ hd).imp_right (Or.imp_left fun h => by
        show d.2 + _ = _; rw [h, zero_add])

/-- The exceptions of the second state: one follower `G b` of each half, and those that can be called to a wrong row from `s` on. -/
def Exc (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (s : ℕ) (G : ℝ → Fin w.1.n)
    (h : ℝ → Option ℝ) (f : Fin w.1.n) : Prop :=
  (∃ b, Base w.1.n b ∧ Own b (colOf e f) ∧ f = G b) ∨ CalledAt r α c e Ξ s h f

/-- **From the time `s` on at which a follower is low.**  Without the exceptions, in each half at most one follower is on its way from `Ξ`
to its row, and the nearer ones are at their rows. -/
structure Late (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (s : ℕ) (G : ℝ → Fin w.1.n)
    (h : ℝ → Option ℝ) (t : ℕ) : Prop where
  thin : ∀ b l, Leads (placesAt r α c s) b l → Thin e w.1.col b Ξ (placesAt r α c s l) (aimsAt r α c s l)
  way : ∀ b l, Leads (placesAt r α c t) b l →
    (h b = none → ∀ β, 0 ≤ β → β ≤ 1 → ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧
      partWay (placesAt r α c t l) (aimsAt r α c t l) β = partWay (placesAt r α c s l) (aimsAt r α c s l) γ) ∧
    ∀ y, h b = some y → ∀ β, 0 ≤ β → β ≤ 1 →
      ¬ SevenRowGroups.Quiet e w.1.col b Ξ (partWay (placesAt r α c t l) (aimsAt r α c t l) β) →
      (partWay (placesAt r α c t l) (aimsAt r α c t l) β).2 = y
  tame : ∀ f, Fol e f → ¬ Exc r α c e Ξ s G h f → Tame e w.1.col Ξ f (placesAt r α c t f).2 (aimsAt r α c t f).2
  one : ∀ b f g, Base w.1.n b → (Fol e f ∧ Own b (colOf e f) ∧ ¬ Exc r α c e Ξ s G h f) →
    (Fol e g ∧ Own b (colOf e g) ∧ ¬ Exc r α c e Ξ s G h g) → Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f →
    Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) g → f = g
  near : ∀ b f g, Base w.1.n b → (Fol e f ∧ Own b (colOf e f) ∧ ¬ Exc r α c e Ξ s G h f) →
    (Fol e g ∧ Own b (colOf e g) ∧ ¬ Exc r α c e Ξ s G h g) → Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f →
    |colOf e g - b| < |colOf e f - b| → AtRow e w.1.col Ξ (placesAt r α c t) g
  low : ∃ f, Fol e f ∧ (placesAt r α c t f).2 ≤ Ξ - 5 / 4

/-- **At most four exceptions in a half**, so the reading is fixed. -/
theorem Late.fixed (D : Even r α c e) (hF : SevenRowCalm.Full e w.1.col) {G : ℝ → Fin w.1.n} {h : ℝ → Option ℝ}
    (L : Late r α c e Ξ s G h t) : Fixed e w.1.col Ξ (placesAt r α c t) := by
  set M : Fin w.1.n → Prop := Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) with hM
  refine fixed_of D.n5 D.even hF (C := fun f => Fol e f ∧ (Exc r α c e Ξ s G h f ∨ M f)) (fun b hb => ?_) fun f hf hC => ?_
  · set A := Finset.univ.filter fun f => Own b (colOf e f) ∧ CalledAt r α c e Ξ s h f with hA
    set B := Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f) ∧ ¬ Exc r α c e Ξ s G h f) ∧ M f with hB
    have cA : A.card ≤ 2 := by
      convert called_two D.n5 D.even (D.cells s) hb (L.thin b) h
    have cB : B.card ≤ 1 := Finset.card_le_one.2 fun f hf g hg =>
      L.one b f g hb (Finset.mem_filter.1 hf).2.1 (Finset.mem_filter.1 hg).2.1 (Finset.mem_filter.1 hf).2.2 (Finset.mem_filter.1 hg).2.2
    have h1 := Finset.card_union_le A B
    have h2 := Finset.card_insert_le (G b) (A ∪ B)
    suffices k : (Finset.univ.filter fun f => Own b (colOf e f) ∧ (Fol e f ∧ (Exc r α c e Ξ s G h f ∨ M f))).card ≤ 4 by convert k
    refine (Finset.card_le_card (t := insert (G b) (A ∪ B)) fun f hf => ?_).trans (by omega)
    obtain ⟨-, ho, hf, hfC⟩ := Finset.mem_filter.1 hf
    by_cases hE : Exc r α c e Ξ s G h f
    · rcases id hE with ⟨b', hb', ho', hG⟩ | hC
      · obtain rfl := own_unique hb' hb (on_col f) ho' ho
        rw [hG]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ho, hC⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hf, ho, hE⟩, hfC.resolve_left hE⟩))
  · by_cases h1 : (placesAt r α c t f).2 = Ξ ∧ (aimsAt r α c t f).2 = Ξ
    · exact .inl h1.1
    · by_cases h2 : AtRow e w.1.col Ξ (placesAt r α c t) f
      · exact .inr (h2.2 hf)
      · exact absurd ⟨hf.1, .inr ⟨h1, h2⟩⟩ hC

theorem Late.called (D : Even r α c e) {G : ℝ → Fin w.1.n} {h : ℝ → Option ℝ} (L : Late r α c e Ξ s G h t) {b : ℝ} {l : Fin w.1.n}
    (hl : Leads (placesAt r α c t) b l) (hW : Wrong e w.1.col b Ξ f (placesAt r α c t l)) : CalledAt r α c e Ξ s h f := by
  obtain ⟨h1, h2⟩ := L.way b l hl
  have hz : partWay (placesAt r α c t l) (aimsAt r α c t l) 0 = placesAt r α c t l := part_zero
  refine ⟨b, l, placesAt r α c t l, D.lead s hl, hW, ?_⟩
  cases hh : h b with
  | none =>
    obtain ⟨γ, g0, g1, hg⟩ := h1 hh 0 le_rfl zero_le_one
    exact .inl ⟨γ, g0, g1, by rw [← hg, hz]⟩
  | some y =>
    have := h2 y hh 0 le_rfl zero_le_one (by rw [hz]; exact hW.loud D.n5 D.even hl.1)
    rw [hz] at this
    exact .inr (by rw [this])

/-- One event of a follower that is no exception. -/
theorem Late.foll (D : Even r α c e) (hF : SevenRowCalm.Full e w.1.col) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) {G : ℝ → Fin w.1.n}
    {h : ℝ → Option ℝ} (L : Late r α c e Ξ s G h t) (hf : Fol e f) (hE : ¬ Exc r α c e Ξ s G h f) :
    Tame e w.1.col Ξ f (placesAt r α c (t + 1) f).2 (aimsAt r α c (t + 1) f).2 ∧
    (AtRow e w.1.col Ξ (placesAt r α c t) f → AtRow e w.1.col Ξ (placesAt r α c (t + 1)) f) ∧
    (Mid e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) f → Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f ∨
      ((placesAt r α c t f).2 = Ξ ∧ ∀ b, Base w.1.n b → Own b (colOf e f) → ∀ g, Fol e g → g ≠ f → Own b (colOf e g) →
        ((placesAt r α c t g).2 = Ξ ∨ (placesAt r α c t g).2 = rowOf w.1.col Ξ g) ∧
        (|colOf e g - b| < |colOf e f - b| → (placesAt r α c t g).2 = rowOf w.1.col Ξ g))) := by
  have hA := L.fixed D hF
  have ht := L.tame f hf hE
  have hev := foll_event D hA hW hf
  have a2 : AtRow e w.1.col Ξ (placesAt r α c t) f → AtRow e w.1.col Ξ (placesAt r α c (t + 1)) f := fun h => by
    rcases hev with ⟨β, b0, b1, e1, -⟩ | ⟨e1, -⟩
    · exact AtRow.move h (ht.at_row h) b0 b1 e1
    · unfold AtRow; rw [e1]; exact h
  refine ⟨?_, a2, fun hM => ?_⟩
  · rcases hev with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, β, Z, b0, b1, e2, hZ⟩
    · rw [e1, e2]; exact ht.move b0 b1
    · rw [e1, e2]
      exact tame_look hf (dest_of hZ) (fun b l hl hw => hE (.inr (L.called D hl hw))) b0 b1
  · by_cases hM0 : Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f
    · exact .inl hM0
    right
    have h1 : (placesAt r α c t f).2 = Ξ ∧ (aimsAt r α c t f).2 = Ξ := by
      by_contra h1
      exact hM0 ⟨h1, fun h2 => hM.2 (a2 h2)⟩
    refine ⟨h1.1, ?_⟩
    rcases hev with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, β, Z, b0, b1, e2, hZ⟩
    · exact absurd ⟨by rw [e1, h1.1, h1.2]; ring, by rw [e2, h1.2]⟩ hM.1
    · rcases hZ with hZ | ⟨b', l, k, ⟨hl, ho, -⟩, hd⟩ | hZ
      · exact absurd ⟨by rw [e1, h1.1], by rw [e2, hZ, h1.1]; ring⟩ hM.1
      · intro b hb hbo g hg hgf hgo
        obtain rfl := own_unique hl.1 hb (on_col f) ho hbo
        exact hd g hg hgf hgo
      · exact absurd h1.1 (not_beside hZ)

/-- **One event keeps the second state.** -/
theorem Late.next (D : Even r α c e) (hF : SevenRowCalm.Full e w.1.col) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h)
    (hH : Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)) {G : ℝ → Fin w.1.n} {h : ℝ → Option ℝ} (L : Late r α c e Ξ s G h t) :
    ∃ h', Late r α c e Ξ s G h' (t + 1) := by
  have hA := L.fixed D hF
  have ways : ∀ b, ∃ o : Option ℝ, (h b ≠ none → o = h b) ∧ ∀ l, Leads (placesAt r α c (t + 1)) b l →
      (o = none → ∀ β, 0 ≤ β → β ≤ 1 → ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧
        partWay (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) β = partWay (placesAt r α c s l) (aimsAt r α c s l) γ) ∧
      ∀ y, o = some y → ∀ β, 0 ≤ β → β ≤ 1 →
        ¬ SevenRowGroups.Quiet e w.1.col b Ξ (partWay (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) β) →
        (partWay (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) β).2 = y := by
    intro b
    by_cases hex : ∃ l, Leads (placesAt r α c (t + 1)) b l
    swap
    · exact ⟨h b, fun _ => rfl, fun l hl => absurd ⟨l, hl⟩ hex⟩
    obtain ⟨l, hl⟩ := hex
    have hlt := D.lead t hl
    obtain ⟨w1, w2⟩ := L.way b l hlt
    have hz : partWay (placesAt r α c t l) (aimsAt r α c t l) 0 = placesAt r α c t l := part_zero
    rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, hT⟩
    · refine ⟨h b, fun _ => rfl, fun l' hl' => ?_⟩
      obtain rfl := Settle.lead_one D.n5 (D.cells (t + 1)) hl hl'
      have hp : ∀ γ, partWay (partWay (placesAt r α c t l) (aimsAt r α c t l) β) (aimsAt r α c t l) γ =
          partWay (placesAt r α c t l) (aimsAt r α c t l) (β + γ * (1 - β)) := fun γ =>
        Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)
      rw [e1, e2]
      refine ⟨fun hn γ g0 g1 => ?_, fun y hy γ g0 g1 => ?_⟩
      · rw [hp]; exact w1 hn _ (by nlinarith) (by nlinarith)
      · rw [hp]; exact w2 y hy _ (by nlinarith) (by nlinarith)
    · have key : ∀ γ, 0 ≤ γ → γ ≤ 1 → ¬ SevenRowGroups.Quiet e w.1.col b Ξ (partWay (placesAt r α c t l) (aimsAt r α c (t + 1) l) γ) →
          ¬ SevenRowGroups.Quiet e w.1.col b Ξ (placesAt r α c t l) ∧
            (partWay (placesAt r α c t l) (aimsAt r α c (t + 1) l) γ).2 = (placesAt r α c t l).2 := fun γ g0 g1 hq => by
        rcases fixed_low D.n5 D.even (D.cells t) hA hlt L.low hQ hd with h1 | ⟨h1, h2⟩
        · exact absurd (h1.toward hT γ g0 g1) hq
        · obtain ⟨β, -, -, hz, -⟩ := hT
          refine ⟨h1, ?_⟩
          rw [hz]
          simp only [part_snd, h2]
          ring
      cases hh : h b with
      | none =>
        refine ⟨some (placesAt r α c t l).2, fun h => absurd rfl h, fun l' hl' => ?_⟩
        obtain rfl := Settle.lead_one D.n5 (D.cells (t + 1)) hl hl'
        refine ⟨fun h => absurd h (Option.some_ne_none _), fun y hy γ g0 g1 hq => ?_⟩
        rw [e1] at hq ⊢
        rw [(key γ g0 g1 hq).2]
        exact Option.some.inj hy
      | some y₀ =>
        refine ⟨some y₀, fun _ => rfl, fun l' hl' => ?_⟩
        obtain rfl := Settle.lead_one D.n5 (D.cells (t + 1)) hl hl'
        refine ⟨fun h => absurd h (Option.some_ne_none _), fun y hy γ g0 g1 hq => ?_⟩
        rw [e1] at hq ⊢
        obtain ⟨k1, k2⟩ := key γ g0 g1 hq
        have := w2 y₀ hh 0 le_rfl zero_le_one (by rw [hz]; exact k1)
        rw [hz] at this
        rw [k2, this]
        exact Option.some.inj hy
  choose h' h1 h2 using ways
  have exc : ∀ {f}, ¬ Exc r α c e Ξ s G h' f → ¬ Exc r α c e Ξ s G h f := fun h3 h4 => h3 (h4.imp_right (called_mono h1))
  have step := fun (f : Fin w.1.n) (hf : Fol e f) (hE : ¬ Exc r α c e Ξ s G h' f) => L.foll D hF hW hf (exc hE)
  -- a follower that has just been called is the only one on its way
  have new : ∀ b f g, Base w.1.n b → (Fol e f ∧ Own b (colOf e f) ∧ ¬ Exc r α c e Ξ s G h' f) →
      (Fol e g ∧ Own b (colOf e g) ∧ ¬ Exc r α c e Ξ s G h' g) → Mid e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) f →
      ¬ Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f →
      Mid e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) g → f = g := fun b f g hb ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩ hf hf0 hg => by
    by_contra hfg
    obtain ⟨p1, p2⟩ := ((step f f1 f3).2.2 hf).resolve_left hf0
    obtain ⟨q1, q2⟩ := p2 b hb f2 g g1 (Ne.symm hfg) g2
    have nr : (placesAt r α c t g).2 ≠ rowOf w.1.col Ξ g := fun h => hg.2 ((step g g1 g3).2.1 (at_row h))
    have hlt : |colOf e f - b| < |colOf e g - b| := by
      rcases lt_trichotomy |colOf e f - b| |colOf e g - b| with h | h | h
      · exact h
      · exact absurd (dist_inj D.n5 D.even hb h) hfg
      · exact absurd (q2 h) nr
    rcases (step g g1 g3).2.2 hg with h | ⟨-, h⟩
    · have := AtRow.low (L.near b g f hb ⟨g1, g2, exc g3⟩ ⟨f1, f2, exc f3⟩ h hlt)
      linarith
    · have := (h b hb g2 f f1 hfg f2).2 hlt
      have := row_low (col := w.1.col) (Ξ := Ξ) f
      linarith
  refine ⟨h', L.thin, h2, fun f hf hE => (step f hf hE).1, fun b f g hb hf hg mf mg => ?_, fun b f g hb hf hg mf hlt => ?_, ?_⟩
  · by_cases hf0 : Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f
    · by_cases hg0 : Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) g
      · exact L.one b f g hb ⟨hf.1, hf.2.1, exc hf.2.2⟩ ⟨hg.1, hg.2.1, exc hg.2.2⟩ hf0 hg0
      · exact (new b g f hb hg hf mg hg0 mf).symm
    · exact new b f g hb hf hg mf hf0 mg
  · refine (step g hg.1 hg.2.2).2.1 ?_
    rcases (step f hf.1 hf.2.2).2.2 mf with h | ⟨-, h⟩
    · exact L.near b f g hb ⟨hf.1, hf.2.1, exc hf.2.2⟩ ⟨hg.1, hg.2.1, exc hg.2.2⟩ h hlt
    · exact at_row ((h b hb hf.2.1 g hg.1 (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt) hg.2.1).2 hlt)
  · obtain ⟨f, hf, hlo⟩ := L.low
    refine ⟨f, hf, ?_⟩
    rcases foll_event D hA hW hf with ⟨β, b0, b1, e1, -⟩ | ⟨e1, -⟩
    · rw [e1]
      exact mix_le b0 b1 hlo ((hH f hf).2.2.elim (fun h => h.trans hlo) id)
    · rw [e1]; exact hlo

theorem Late.init (D : Even r α c e) {x y : Fin w.1.n → ℝ × ℝ} (hx : placesAt r α c t = x) (hy : aimsAt r α c t = y)
    (h : ∀ b, Base w.1.n b → ∃ g, ∀ f, Fol e f → Own b (colOf e f) → f ≠ g → ((x f).2 = Ξ ∧ (y f).2 = Ξ) ∨
      (AtRow e w.1.col Ξ x f ∧ Tame e w.1.col Ξ f (x f).2 (y f).2))
    (thin : ∀ b l, Leads x b l → Thin e w.1.col b Ξ (x l) (y l)) (low : ∃ f, Fol e f ∧ (x f).2 ≤ Ξ - 5 / 4) :
    ∃ G h, Late r α c e Ξ t G h t := by
  subst hx hy
  obtain ⟨f₀, -⟩ := id low
  have : ∀ b, ∃ g, Base w.1.n b → ∀ f, Fol e f → Own b (colOf e f) → f ≠ g →
      ((placesAt r α c t f).2 = Ξ ∧ (aimsAt r α c t f).2 = Ξ) ∨
      (AtRow e w.1.col Ξ (placesAt r α c t) f ∧ Tame e w.1.col Ξ f (placesAt r α c t f).2 (aimsAt r α c t f).2) := fun b => by
    by_cases hb : Base w.1.n b
    · obtain ⟨g, hg⟩ := h b hb; exact ⟨g, fun _ => hg⟩
    · exact ⟨f₀, fun h => absurd h hb⟩
  choose G hG using this
  have key : ∀ b f, Base w.1.n b → Own b (colOf e f) → Fol e f → ¬ Exc r α c e Ξ t G (fun _ => none) f →
      ((placesAt r α c t f).2 = Ξ ∧ (aimsAt r α c t f).2 = Ξ) ∨
      (AtRow e w.1.col Ξ (placesAt r α c t) f ∧ Tame e w.1.col Ξ f (placesAt r α c t f).2 (aimsAt r α c t f).2) := fun b f hb ho hf hE =>
    hG b hb f hf ho fun h => hE (.inl ⟨b, hb, ho, h⟩)
  have noMid : ∀ b f, Base w.1.n b → Own b (colOf e f) → Fol e f → ¬ Exc r α c e Ξ t G (fun _ => none) f →
      ¬ Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f := fun b f hb ho hf hE hM =>
    (key b f hb ho hf hE).elim hM.1 fun h => hM.2 h.1
  refine ⟨G, fun _ => none, thin, fun b l _ => ⟨fun _ β b0 b1 => ⟨β, b0, b1, rfl⟩, fun y hy => absurd hy.symm (Option.some_ne_none _)⟩,
    fun f hf hE => ?_, fun b f g hb hf _ mf _ => absurd mf (noMid b f hb hf.2.1 hf.1 hf.2.2),
    fun b f g hb hf _ mf _ => absurd mf (noMid b f hb hf.2.1 hf.1 hf.2.2), low⟩
  obtain ⟨b, hb, ho⟩ := own_base (e := e) D.n5 D.even f
  rcases key b f hb ho hf hE with h | h
  · exact .inr (.inl (h.1.trans h.2.symm))
  · exact h.2

/-- **The state of the start**: the followers are on `Ξ` or at their rows, but for one in each half, and all are between the lowest row and
`Ξ`. -/
structure OnRows {n m : ℕ} (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) : Prop where
  most : ∀ b, Base n b → ∃ g, ∀ f, Fol e f → Own b (colOf e f) → f ≠ g → (x f).2 = Ξ ∨ AtRow e col Ξ x f
  span : ∀ f, Fol e f → Ξ - (palette col).card - 1 ≤ (x f).2 ∧ (x f).2 ≤ Ξ

/-- **The run from such a start**, as long as the start is open. -/
theorem states (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (ha : aimsAt r α c 0 = placesAt r α c 0) : ∀ t ≤ T,
    Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) ∧
      ((Early e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) ∧ ∀ f, Fol e f → Ξ - 5 / 4 < (placesAt r α c t f).2) ∨
        ∃ s G h, Late r α c e Ξ s G h t) := by
  have noW : ∀ t ≤ T, ¬ ∃ h, WaitX (placesAt r α c t) h := fun t ht =>
    SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv ht
  intro t
  induction t with
  | zero =>
    refine fun _ => ⟨fun f hf => by rw [ha]; exact ⟨h0.span f hf, h0.span f hf, .inl le_rfl⟩, ?_⟩
    have thin : ∀ b l, Leads (placesAt r α c 0) b l → Thin e w.1.col b Ξ (placesAt r α c 0 l) (placesAt r α c 0 l) := fun b l hl =>
      Thin.of D.n5 D.even hl.1 (.inr (.inl rfl))
    by_cases hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4
    · exact .inr ⟨0, Late.init D rfl ha (fun b hb => (h0.most b hb).imp fun g hg f hf ho hfg =>
        (hg f hf ho hfg).imp (fun h => ⟨h, h⟩) fun h => ⟨h, .inr (.inl rfl)⟩) thin hlow⟩
    have high : ∀ f, Fol e f → Ξ - 5 / 4 < (placesAt r α c 0 f).2 := fun f hf => not_le.1 fun h => hlow ⟨f, hf, h⟩
    refine .inl ⟨⟨fun b hb => ?_, by rw [ha]; exact thin⟩, high⟩
    rw [ha]
    obtain ⟨g, hg⟩ := h0.most b hb
    have hg : ∀ f, Fol e f → Own b (colOf e f) → f ≠ g → (placesAt r α c 0 f).2 = Ξ := fun f hf ho hfg =>
      (hg f hf ho hfg).resolve_right fun h => absurd (AtRow.low h) (not_le.2 (high f hf))
    by_cases hx : (Fol e g ∧ Own b (colOf e g)) ∧ (placesAt r α c 0 g).2 ≠ Ξ
    · exact ⟨g, hx.1, fun f hf ho hfg => ⟨hg f hf ho hfg, hg f hf ho hfg⟩, id, fun h => absurd h hx.2⟩
    have all : ∀ f, Fol e f → Own b (colOf e f) → (placesAt r α c 0 f).2 = Ξ := fun f hf ho => by
      by_cases hfg : f = g
      · subst hfg; exact by_contra fun h => hx ⟨⟨hf, ho⟩, h⟩
      · exact hg f hf ho hfg
    obtain ⟨g₁, -, -, -, -, -, -, h1, -⟩ := hF.rich.pick hb ⟨0, by have := D.n5; omega⟩
    obtain ⟨g', h2, h3⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Fol e f ∧ Own b (colOf e f)) (fun f => |colOf e f - b|)
      ⟨g₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.1.1, h1.2⟩⟩
    exact ⟨g', (Finset.mem_filter.1 h2).2, fun f hf ho _ => ⟨all f hf ho, all f hf ho⟩, id, fun _ f hf ho =>
      h3 f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf, ho⟩)⟩
  | succ t ih =>
    intro ht
    obtain ⟨hH, ⟨hE, high⟩ | ⟨s, G, h, L⟩⟩ := ih (by omega)
    · have hA := hE.fixed D.n5 D.even hF
      have hE' := hE.next D hF (noW t (by omega)) hH high
      refine ⟨hH.next D hA (noW t (by omega)), ?_⟩
      by_cases hlow : ∃ f, Fol e f ∧ (placesAt r α c (t + 1) f).2 ≤ Ξ - 5 / 4
      · refine .inr ⟨t + 1, Late.init D rfl rfl (fun b hb => ?_) hE'.thin hlow⟩
        obtain ⟨g, -, h1, -⟩ := hE'.half b hb
        exact ⟨g, fun f hf ho hfg => .inl (h1 f hf ho hfg)⟩
      · exact .inl ⟨hE', fun f hf => not_le.1 fun h => hlow ⟨f, hf, h⟩⟩
    · obtain ⟨h', L'⟩ := L.next D hF (noW t (by omega)) hH
      exact ⟨hH.next D (L.fixed D hF) (noW t (by omega)), .inr ⟨s, G, h', L'⟩⟩

/-! ## From the frame: the first follower that is called -/

section first

variable {n m : ℕ} {x x₀ y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b X X' h : ℝ} {i j : Fin n} {k : ℕ}

theorem pick_two (hF : SevenRowCalm.Full e col) (hb : Base n b) {P : Fin n → Prop}
    (h : Few e col b i P) (j : Fin n) :
    ∃ g g', col g ≠ col g' ∧ (Ex e col b g ∧ g ≠ i ∧ g ≠ j ∧ ¬ P g) ∧ Ex e col b g' ∧ g' ≠ i ∧ g' ≠ j ∧ ¬ P g' := by
  obtain ⟨g, g', h1, ⟨h2, h3⟩, h4, h5⟩ := pick hF hb (W := fun f => f = i ∨ f = j ∨ P f) fun c => by
    have h1 := Finset.card_insert_le i (insert j (Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ f ≠ i ∧ P f))
    have h2 := Finset.card_insert_le j (Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ f ≠ i ∧ P f)
    have h3 := h c
    suffices k : (Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ (f = i ∨ f = j ∨ P f)).card ≤ 5 by convert k
    refine (Finset.card_le_card (t := insert i (insert j (Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ f ≠ i ∧ P f)))
      fun f hf => ?_).trans (by omega)
    obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 hf
    by_cases hi : f = i
    · rw [hi]; exact Finset.mem_insert_self _ _
    refine Finset.mem_insert_of_mem ?_
    rcases a2 with a2 | a2 | a2
    · exact absurd a2 hi
    · rw [a2]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, a1, hi, a2⟩)
  simp only [not_or] at h3 h5
  exact ⟨g, g', h1, ⟨h2, h3⟩, h4, h5⟩

theorem pick_three (hF : SevenRowCalm.Full e col) (hb : Base n b) {P P' : Fin n → Prop}
    (h : Few e col b i P)
    (h' : Few e col b i P') :
    ∃ g, Ex e col b g ∧ g ≠ i ∧ ¬ P g ∧ ¬ P' g := by
  obtain ⟨g, -, -, ⟨h2, h3⟩, -⟩ := pick hF hb (W := fun f => f = i ∨ P f ∨ P' f) fun c => by
    have h1 := Finset.card_insert_le i ((Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ f ≠ i ∧ P f) ∪
      (Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ f ≠ i ∧ P' f))
    have h2 := Finset.card_union_le (Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ f ≠ i ∧ P f)
      (Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ f ≠ i ∧ P' f)
    have h3 := h c
    have h4 := h' c
    suffices k : (Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ (f = i ∨ P f ∨ P' f)).card ≤ 5 by convert k
    refine (Finset.card_le_card (t := insert i ((Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ f ≠ i ∧ P f) ∪
      (Finset.univ.filter fun f => (Ex e col b f ∧ col f = c) ∧ f ≠ i ∧ P' f))) fun f hf => ?_).trans (by omega)
    obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 hf
    by_cases hi : f = i
    · rw [hi]; exact Finset.mem_insert_self _ _
    refine Finset.mem_insert_of_mem ?_
    rcases a2 with a2 | a2 | a2
    · exact absurd a2 hi
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, a1, hi, a2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, a1, hi, a2⟩)
  simp only [not_or] at h3
  exact ⟨g, h2, h3⟩

theorem near_span (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (h1 : |h - row X k| ≤ 1 / 4) : X - (palette col).card - 1 ≤ h ∧ h ≤ X := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k2 : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  have h1 := abs_le.1 h1
  unfold row at h1
  constructor <;> linarith

/-- **One follower `i` near a row that is not its own**, and all others have not moved since the start `x₀`. -/
structure Loose (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (X : ℝ) (x₀ x y : Fin n → ℝ × ℝ) (i : Fin n) (k : ℕ) : Prop where
  foll : Fol e i
  rank : 1 ≤ k ∧ k ≤ (palette col).card
  ne : k ≠ rk (palette col) (col i)
  start : |(x₀ i).2 - row X k| ≤ 1 / 4
  place : |(x i).2 - row X k| ≤ 1 / 4
  aim : |(y i).2 - row X k| ≤ 1 / 4
  few : ∀ b, Base n b → Few e col b i fun f => (x₀ f).2 ≠ rowOf col X f
  rest : ∀ f, Fol e f → f ≠ i → (x f).2 = (x₀ f).2 ∧ (y f).2 = (x₀ f).2

/-- The follower `i` of a loose state is neither on `X` nor on its row. -/
theorem Loose.off (L : Loose e col X x₀ x y i k) : (x i).2 ≠ X ∧ (x i).2 ≠ rowOf col X i := by
  have h1 := abs_le.1 L.place
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast L.rank.1
  have e1 : rowOf col X i = row X (rk (palette col) (col i)) := rfl
  refine ⟨fun h => ?_, fun h => L.ne (row_near (Ξ := X) ?_ ?_)⟩
  · rw [h] at h1; unfold row at h1; linarith
  · rw [← e1]; linarith
  · rw [← e1]; linarith

theorem Served.onRows (S : Served e col X x j) (h : ∀ f, Fol e f → f ≠ i → (x f).2 = (x₀ f).2)
    (hi : (x i).2 = (x₀ i).2 ∨ ((x i).2 ≠ X ∧ (x i).2 ≠ rowOf col X i) ∧ X - (palette col).card - 1 ≤ (x₀ i).2 ∧ (x₀ i).2 ≤ X) :
    OnRows e col X x₀ := by
  refine ⟨fun b hb => ?_, fun f hf => ?_⟩
  · obtain ⟨g, -, hg⟩ := S.most b hb
    refine ⟨g, fun f hf ho hfg => ?_⟩
    have h1 := hg f hf ho hfg
    have h2 : (x f).2 = (x₀ f).2 := by
      by_cases hfi : f = i
      · subst hfi
        exact hi.resolve_right fun h2 => h1.elim h2.1.1 h2.1.2
      · exact h f hf hfi
    rw [h2] at h1
    exact h1.imp_right at_row
  · by_cases hfi : f = i
    · subst hfi
      rcases hi with hi | hi
      · rw [← hi]; exact S.span f hf
      · exact hi.2
    · rw [← h f hf hfi]; exact S.span f hf

theorem Last.onRows (hc : Fol e i) (L : Last e col X x i k) (hk : k = rk (palette col) (col i)) : OnRows e col X x := by
  refine ⟨fun b _ => ⟨i, fun f hf _ hfi => .inr ⟨L.near f hf hfi, fun hF => L.far hk f hF hfi⟩⟩, fun f hf => ?_⟩
  by_cases hfi : f = i
  · subst hfi; exact near_span L.rank.1 L.rank.2 L.own
  · exact near_span (rk_pos (mem_palette col f)) (rk_le _ _) (L.near f hf hfi)

theorem OnRows.congr (h : OnRows e col X x) (hx : ∀ f, Fol e f → (x f).2 = (x₀ f).2) : OnRows e col X x₀ :=
  ⟨fun b hb => (h.most b hb).imp fun g hg f hf ho hfg => by
    have := hg f hf ho hfg
    unfold AtRow at this ⊢
    rwa [hx f hf] at this, fun f hf => by rw [← hx f hf]; exact h.span f hf⟩

end first

/-- **From any frame**: no follower has got a new target; or one follower near a wrong row moves by less than `1/2`; or the start was
served. -/
theorem free_run (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (ha : aimsAt r α c 0 = placesAt r α c 0) : ∀ t ≤ T,
    (∀ f, Fol e f → (placesAt r α c t f).2 = (placesAt r α c 0 f).2 ∧ (aimsAt r α c t f).2 = (placesAt r α c 0 f).2) ∨
    (∃ X i k, Loose e w.1.col X (placesAt r α c 0) (placesAt r α c t) (aimsAt r α c t) i k) ∨
    ∃ X, OnRows e w.1.col X (placesAt r α c 0) := by
  intro t
  induction t with
  | zero => exact fun _ => .inl fun f _ => ⟨rfl, by rw [ha]⟩
  | succ t ih =>
    intro ht
    by_cases hP : ∃ i, Fol e i ∧ Looking r α c t i ∧ (aimsAt r α c (t + 1) i).2 ≠ (aimsAt r α c t i).2
    swap
    · -- no new target
      have ev : ∀ f, Fol e f → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧
          (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 + β * ((aimsAt r α c t f).2 - (placesAt r α c t f).2) ∧
          (aimsAt r α c (t + 1) f).2 = (aimsAt r α c t f).2 := fun f hf => by
        rcases D.event t f with ⟨β, b0, b1, e1, e2⟩ | hL
        · exact ⟨β, b0, b1, by rw [e1, part_snd], by rw [e2]⟩
        · exact ⟨0, le_rfl, zero_le_one, by rw [hL.1]; ring, by_contra fun h => hP ⟨f, hf, hL, h⟩⟩
      rcases ih (by omega) with h | ⟨X, i, k, L⟩ | h
      · refine .inl fun f hf => ?_
        obtain ⟨β, -, -, e1, e2⟩ := ev f hf
        obtain ⟨a1, a2⟩ := h f hf
        exact ⟨by rw [e1, a1, a2]; ring, e2.trans a2⟩
      · refine .inr (.inl ⟨X, i, k, L.foll, L.rank, L.ne, L.start, ?_, ?_, L.few, fun f hf hfi => ?_⟩)
        · obtain ⟨β, b0, b1, e1, -⟩ := ev i L.foll
          rw [e1]; exact mix_near b0 b1 L.place L.aim
        · obtain ⟨-, -, -, -, e2⟩ := ev i L.foll
          rw [e2]; exact L.aim
        · obtain ⟨β, -, -, e1, e2⟩ := ev f hf
          obtain ⟨a1, a2⟩ := L.rest f hf hfi
          exact ⟨by rw [e1, a1, a2]; ring, e2.trans a2⟩
      · exact .inr (.inr h)
    -- the follower `j` gets a new target
    obtain ⟨j, hj, ⟨e1, e2, e3, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩, hne⟩ := hP
    have hW : ¬ ∃ h, WaitX (placesAt r α c t) h := SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv (by omega : t ≤ T)
    have ez : (aimsAt r α c (t + 1) j).2 = (placesAt r α c t j).2 + β * (d.2 + (placesAt r α c t j).2 - (placesAt r α c t j).2) := by
      rw [hz, part_snd]
    have hd0 : d.2 ≠ 0 := fun h => hne (by rw [ez, e2, h]; ring)
    have look := (free_look D.n5 D.even (D.cells t) hF hj hW hQ hd).resolve_left hd0
    rcases ih (by omega) with h | ⟨X, i, k, L⟩ | h
    · -- it is the first one
      rcases look with ⟨X, S⟩ | ⟨X, k, L, hT⟩
      · exact .inr (.inr ⟨X, S.onRows (i := j) (fun f hf _ => (h f hf).1) (.inl (h j hj).1)⟩)
      · by_cases hk : k = rk (palette w.1.col) (w.1.col j)
        · exact .inr (.inr ⟨X, (L.onRows hj hk).congr fun f hf => (h f hf).1⟩)
        · refine .inr (.inl ⟨X, j, k, hj, L.rank, hk, by rw [← (h j hj).1]; exact L.own, by rw [e1]; exact L.own, ?_, fun b hb => ?_,
            fun f hf hfj => ⟨by rw [e1]; exact (h f hf).1, by rw [e3 f hfj]; exact (h f hf).2⟩⟩)
          · rw [ez]; exact mix_near b0 b1 L.own hT
          · exact (L.few b hb).mono fun f hf _ h1 => by rw [(h f hf).1]; exact h1
    · rcases look with ⟨X', S⟩ | ⟨X', k', L', hT⟩
      · -- a call: the same reading
        obtain ⟨b, hb, ho⟩ := own_base (e := e) D.n5 D.even j
        obtain ⟨g, hg, hS⟩ := S.most b hb
        obtain rfl := hg ho
        obtain ⟨g₁, g₂, hc, ⟨p1, p2, p3, p4⟩, q1, q2, q3, q4⟩ := pick_two hF hb (L.few b hb) g
        have m1 := hS g₁ p1.1.1 p1.2 p3
        have m2 := hS g₂ q1.1.1 q1.2 q3
        rw [(L.rest _ p1.1.1 p2).1] at m1
        rw [(L.rest _ q1.1.1 q2).1] at m2
        obtain rfl : X' = X := two_ranks (rk_ne hc) (not_not.1 p4) (not_not.1 q4) m1 m2
        exact .inr (.inr ⟨X', S.onRows (fun f hf hfi => (L.rest f hf hfi).1) (.inr ⟨L.off, near_span L.rank.1 L.rank.2 L.start⟩)⟩)
      · obtain ⟨b, hb⟩ := exists_base w.1.n
        by_cases hji : j = i
        · subst hji
          have few' : Few e w.1.col b j fun f => (placesAt r α c 0 f).2 ≠ rowOf w.1.col X' f :=
            (L'.few b hb).mono fun f hf hfj h1 => by rw [(L.rest f hf hfj).1]; exact h1
          obtain ⟨g, -, -, p3, p4⟩ := pick_three hF hb (L.few b hb) few'
          obtain rfl : X' = X := by
            have h1 := not_not.1 p3
            have h2 := not_not.1 p4
            rw [rowOf_eq] at h1 h2
            linarith
          have h1 := abs_le.1 L.place
          have h2 := abs_le.1 L'.own
          obtain rfl : k' = k := row_near (Ξ := X') (by linarith) (by linarith)
          refine .inr (.inl ⟨X', j, k', hj, L.rank, L.ne, L.start, by rw [e1]; exact L.place, by rw [ez]; exact mix_near b0 b1 L.place hT,
            L.few, fun f hf hfj => ⟨by rw [e1]; exact (L.rest f hf hfj).1, by rw [e3 f hfj]; exact (L.rest f hf hfj).2⟩⟩)
        · -- another follower sees `i` near a wrong row
          exfalso
          obtain ⟨g, -, -, ⟨p1, p2, p3, p4⟩, -⟩ := pick_two hF hb (L.few b hb) j
          have h1 := abs_le.1 (L'.near g p1.1.1 p3)
          have h2 := abs_le.1 (L'.near i L.foll (Ne.symm hji))
          have h3 := abs_le.1 L.place
          have h4 := not_not.1 p4
          rw [(L.rest g p1.1.1 p2).1, h4, rowOf_eq, rowOf_eq] at h1
          have e4 : rowOf w.1.col X' i = row X (rk (palette w.1.col) (w.1.col i)) + (X' - X) := by unfold rowOf row; ring
          rw [e4] at h2
          exact L.ne (row_near (Ξ := X) (by linarith) (by linarith))
    · exact .inr (.inr h)

/-! ## Item (1): the start, and the bound `R₀` -/

/-- In an admitted run all targets are the places at the start. -/
theorem aims_start (D : Even r α c e) : aimsAt r α c 0 = placesAt r α c 0 := by
  have hp : r.posAt 0 = w.1.start := start_at D.adm
  have hg : aimAt r 0 = w.1.start := by rw [← hp]; rfl
  unfold aimsAt placesAt
  rw [hg, hp]

/-- **Item (1), the start.**  Even `n`, a `Full` team, an admitted run from a frame.  If the start is open up to `T` and at some `s ≤ T` the
places of all followers are near the rows of `Ξ`, then at the start already all followers are on `Ξ` or at their rows, but for one in
each half, and all are between `Ξ - κ - 1` and `Ξ`. -/
theorem close_start (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (hs : s ≤ T) (h1 : Close e w.1.col Ξ (placesAt r α c s)) : OnRows e w.1.col Ξ (placesAt r α c 0) := by
  have ha := aims_start D
  obtain ⟨b, hb⟩ := exists_base w.1.n
  rcases free_run D hFr hF hOv ha s hs with h | ⟨X, i, k, L⟩ | ⟨X, h⟩
  · have h2 : OnRows e w.1.col Ξ (placesAt r α c s) := ⟨fun _ _ => ⟨⟨0, by have := D.n5; omega⟩, fun f hf _ _ => .inr ⟨h1.near f hf, h1.far f⟩⟩,
      fun f hf => near_span (rk_pos (mem_palette w.1.col f)) (rk_le _ _) (h1.near f hf)⟩
    exact h2.congr fun f hf => (h f hf).1
  · exfalso
    obtain ⟨g, -, -, ⟨p1, p2, -, p4⟩, -⟩ := pick_two hF hb (L.few b hb) i
    have e1 := h1.far g p1.1
    rw [(L.rest g p1.1.1 p2).1, not_not.1 p4, rowOf_eq, rowOf_eq] at e1
    obtain rfl : X = Ξ := by linarith
    have h2 := abs_le.1 (h1.near i L.foll)
    have h3 := abs_le.1 L.place
    have e2 : rowOf w.1.col X i = row X (rk (palette w.1.col) (w.1.col i)) := rfl
    rw [e2] at h2
    exact L.ne (row_near (Ξ := X) (by linarith) (by linarith))
  · have hA : Fixed e w.1.col X (placesAt r α c s) := by
      rcases (states D hFr hF hOv h ha s hs).2 with ⟨hE, -⟩ | ⟨_, _, _, L⟩
      · exact hE.fixed D.n5 D.even hF
      · exact L.fixed D hF
    obtain ⟨g, g', -, hne, p1, p2⟩ := hA.each b hb ⟨0, by have := D.n5; omega⟩
    obtain rfl : Ξ = X := two_good (rk_ne hne) p1.2 p2.2 (.inr (h1.far g p1.1.1)) (.inr (h1.far g' p2.1.1))
    exact h

/-- **Item (1), the bound.**  From such a start, and with `H` the greatest difference of two heights of the frame, all leaders stay within
`H + 3 κ + 3` of `Ξ`, places and targets, as long as the start is open; the followers stay between `Ξ - κ - 1` and `Ξ`. -/
theorem lead_heights (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H) : ∀ t ≤ T, ∀ b l, Leads (placesAt r α c t) b l →
      |(placesAt r α c t l).2 - Ξ| ≤ H + 3 * (palette w.1.col).card + 3 ∧ |(aimsAt r α c t l).2 - Ξ| ≤ H + 3 * (palette w.1.col).card + 3 := by
  have ha := aims_start D
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨κ, eκ⟩ : ∃ κ : ℝ, κ = (palette w.1.col).card := ⟨_, rfl⟩
  have st := states D hFr hF hOv h0 ha
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH ⟨0, by have := D.n5; omega⟩ ⟨0, by have := D.n5; omega⟩)
  obtain ⟨b₀, hb₀⟩ := exists_base w.1.n
  obtain ⟨f₀, -, -, -, -, -, -, h1, -⟩ := hF.rich.pick hb₀ ⟨0, by have := D.n5; omega⟩
  have key : ∀ t ≤ T, ∀ b l, Leads (placesAt r α c t) b l →
      (Ξ - κ - 1 - H - 2 * κ - 2 ≤ (placesAt r α c t l).2 ∧ (placesAt r α c t l).2 ≤ Ξ + H + κ + 1 / 2) ∧
      Ξ - κ - 1 - H - 2 * κ - 2 ≤ (aimsAt r α c t l).2 ∧ (aimsAt r α c t l).2 ≤ Ξ + H + κ + 1 / 2 := by
    rw [← eκ] at hκ
    intro t
    induction t with
    | zero =>
      intro _ b l _
      have h2 := abs_le.1 (hH l f₀)
      have h3 := h0.span f₀ h1.1.1
      rw [← eκ] at h3
      rw [ha]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    | succ t ih =>
      intro ht b l hl
      have hlt := D.lead t hl
      obtain ⟨a1, a2⟩ := ih (by omega) b l hlt
      rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
      · rw [e1, e2, part_snd]
        exact ⟨⟨le_mix b0 b1 a1.1 a2.1, mix_le b0 b1 a1.2 a2.2⟩, a2⟩
      · rw [e1]
        refine ⟨a1, ?_⟩
        have key := SevenSpan.look_leader D.n5 (D.cells t) (lo := Ξ - κ - 1 - H) (hi := Ξ + H) ⟨Q, σ, β, d, hQ, hd, b0, b1, hz⟩ hlt
          (fun f hf => by
            have := ((st t (by omega)).1 f ((fol_iff D.n5 (D.cells t)).2 hf)).1
            rw [← eκ] at this
            exact ⟨by linarith, by linarith⟩) fun b l hl => by
            rw [← eκ]; exact (ih (by omega) b l hl).1
        rw [← eκ] at key
        exact key
  intro t ht b l hl
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := key t ht b l hl
  rw [← eκ] at hκ ⊢
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **Item (1).**  The start and the bound together: `R₀ = H + 3 κ + 3` for every time `s` at which the followers are near the rows. -/
theorem rows_near (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (hs : s ≤ T) (h1 : Close e w.1.col Ξ (placesAt r α c s))
    (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H) : OnRows e w.1.col Ξ (placesAt r α c 0) ∧
      ∀ b l, Leads (placesAt r α c s) b l → |(placesAt r α c s l).2 - Ξ| ≤ H + 3 * (palette w.1.col).card + 3 ∧
        |(aimsAt r α c s l).2 - Ξ| ≤ H + 3 * (palette w.1.col).card + 3 :=
  have h0 := close_start D hFr hF hOv hs h1
  ⟨h0, fun b l hl => lead_heights D hFr hF hOv h0 hH s hs b l hl⟩

/-! ## Items (2) and (3): the other starts, and `Rests` with a bound from the frame -/

/-- **Item (2), the other starts.**  If the start is not of this kind for any `Ξ`, then as long as it is open no follower ever leaves its
height, but for one at most, which stays within `1/2` of its height (stated for each time `t`: that it is the same follower at all times is
not part of the statement); and the followers are never near the rows of any `Ξ`. -/
theorem never_near (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (hno : ∀ Ξ, ¬ OnRows e w.1.col Ξ (placesAt r α c 0)) : ∀ t ≤ T,
    (∀ Ξ, ¬ Close e w.1.col Ξ (placesAt r α c t)) ∧ ∃ i, ∀ f, Fol e f →
      (f ≠ i → (placesAt r α c t f).2 = (placesAt r α c 0 f).2) ∧ |(placesAt r α c t f).2 - (placesAt r α c 0 f).2| ≤ 1 / 2 := by
  refine fun t ht => ⟨fun Ξ h => hno Ξ (close_start D hFr hF hOv ht h), ?_⟩
  rcases free_run D hFr hF hOv (aims_start D) t ht with h | ⟨X, i, k, L⟩ | ⟨X, h⟩
  · exact ⟨⟨0, by have := D.n5; omega⟩, fun f hf => ⟨fun _ => (h f hf).1, by rw [(h f hf).1, sub_self, abs_zero]; norm_num⟩⟩
  · refine ⟨i, fun f hf => ⟨fun hfi => (L.rest f hf hfi).1, ?_⟩⟩
    by_cases hfi : f = i
    · subst hfi
      have h1 := abs_le.1 L.start
      have h2 := abs_le.1 L.place
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [(L.rest f hf hfi).1, sub_self, abs_zero]; norm_num
  · exact absurd h (hno X)

/-- **Item (3): `SevenHeightReach.rests_or_over` with a number from the frame.**  `H` is the greatest difference of two heights of the
frame, and `N` depends on `H`, the number `κ` of colours and `δ / α` only.  If the followers are near the rows of some `Ξ`, places and
targets, at some time `s`, then `2 (2 N + 3) + 1` epochs later the start is over or `Rests` holds and lasts as long as the start is open. -/
theorem rests_from_frame (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    {T₁ N : ℕ} (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 3 * (palette w.1.col).card + 3) + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α))
    (h1 : Close e w.1.col Ξ (placesAt r α c s)) (h2 : Close e w.1.col Ξ (aimsAt r α c s))
    (hE : r.EpochsBetween ((2 * N + 3) + ((2 * N + 3) + 1)) s T₁) (hT : T₁ ≤ T) :
    (∃ t ≤ T, Over r α c t) ∨ ∀ t, T₁ ≤ t → t ≤ T → SevenRowGroups.Rests r α c e Ξ t := by
  by_cases hOv : ∃ t ≤ T, Over r α c t
  · exact .inl hOv
  have hs : s ≤ T := (epochs_le hE).trans hT
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH ⟨0, by have := D.n5; omega⟩ ⟨0, by have := D.n5; omega⟩)
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  exact SevenHeightReach.rests_or_over D hFr hF h1 h2 (by linarith)
    (rows_near D hFr hF (fun t h h' => hOv ⟨t, h, h'⟩) hs h1 hH).2 hN hE hT

end runs

end SevenRowsNear

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
