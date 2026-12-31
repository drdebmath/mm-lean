module

public import MobilityMatters.Survey.Separation.Async.SevenWrongCall

@[expose] public section

/-!
# `Rich` teams after a wrong call: the common height is still read, and the start gets over (our revised program, seventh revision)

Hub task 7390, after task 7385 (`SevenWrongCall`).  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals, p. 188), never about the printed program: nothing here says
that the paper is right or wrong.  No survey row is booked.

## Results (even `n`, `Rich` teams, admitted runs from a frame, `OnRows` starts with a follower at least `5/4` below `Ξ`)

The leaders may be anywhere at the start; `Clear` of `SevenRichRests` is not assumed.

* `firm_run` (item 1): as long as the start is open the places are `Firm`, an invariant that holds also where `Fixed` fails
  (that `Fixed` implies `Firm` is not proved; what both imply is `Reads`).  In each half two followers of each
  of two colours are on `Ξ` or on their rows; or one of each of two colours is, and then the leader of the half is in the `Band`: on the outer
  side of its base line, or at a height between `Ξ - 1/3` and `Ξ`.
* `Firm.reads`, `reads_run` (item 1): so every sound view, signal, pattern and homecoming gives the height `Ξ` (`SevenRowsNear.Reads`).
* `firm_not_fixed`: in the run of `SevenWrongCall.fixed_fails` the places are `Firm` at the time at which they are not `Fixed`.
* `wrong_one`, `wrong_two` (item 2): all *Looks* at wrong signals in one half are *Looks* of one and the same follower, so at most two followers
  are ever called by a wrong signal, one in each half.
* `no_sunk`: a follower with a target below its row (`SevenPendingClose.Sunk`) ends the start within `2 N + 4` epochs.
* `over_or_rests` (item 3): after `restEpochs n N = (2 n - 3) (2 N + 3) + (2 N + 3) + (2 N + 4)` epochs from the frame the start is over, or
  `Rests` holds from then on.
* `over_from_frame` (item 3): within `wrongEpochs n N size` epochs from the frame the start is over.
* `first_over`: this applies to every admitted run from the start `SevenWrongCall.first`, where a wrong signal is there at time `0`.

## Why

While a follower is low, a leader without a good view keeps its height, and a leader with a good view goes through quiet points only
(`SevenRowsNear.reads_low`).  So a leader can be on a wrong signal point only at the height `Y b` that it has at the start.  At one height a half has
one signal point, and a signal point calls one follower (`wrong_height`).  Hence at most one follower `G b` of a half is called to a wrong row.
All others are as in `SevenRichRests.Tidy`: at most one of them is on its way.  That makes two exceptions in a half, and `Rich` leaves one
follower of each of two colours in place (`rich_spots`).

One follower of each of two colours does not fix the height alone: if one of them is not in place for another height `X`, or is the robot that
*Looks*, then only one is left.  But then the leader of the half is on a signal point under `X`, at a height in `[X - 1/3, X)`.  The leader that has made
the wrong call stays in the `Band` for good (`look_band`), so `X` and `Ξ` differ by at most `1/3`, and one follower in place is enough (`pin`).

For item 3, the followers reach the rows as in `SevenRichRests.Kept.close`.  If a target is then not near the rows, or later stops to be, it is below
its row, and `no_sunk` applies.  Otherwise the rows are kept, one good view of each leader gives `Rests`, and `SevenNotFull.over_of_rests` ends it.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| All statements named above | PROVED here, for our revised program |
| `Even` (even `n ≥ 5`, admitted run), `IsFrame`, `Rich` (so `n ≥ 18`) | hypotheses of the theorems about runs, by name |
| `h0` (`OnRows` start), `hlow` (a follower `5/4` below `Ξ` at the start) | hypotheses of `after_run`, `firm_run`, `reads_run`, `wrong_one`, `wrong_two`, `kept`, `over_or_rests`, `over_from_frame` |
| `hOv` (open up to `T`) | hypothesis of `after_run`, `firm_run`, `reads_run`, `wrong_one`, `wrong_two`, `kept`; not of item 3 |
| `hH` (heights of the frame within `H`), `hN` (size of `N`), `hE`, `hT` (epochs) | hypotheses of item 3, by name |
| `AfterCall` | the state, a structure proved along the run (`AfterCall.init`, `AfterCall.next`), not an assumption of a result |
| `SevenRichRests.Kept` | hypothesis of `no_sunk`, `close_on`; proved by `kept` |
| `0 < δ ≤ 1/10`, spacing `1` | hypothesis of `firm_not_fixed`; `first_over` asks for `0 < δ` |
| How often the one follower of a half *Looks* at the wrong signal | not bounded here |
| `OnRows` starts of `Rich` teams with no follower `5/4` below `Ξ` | OPEN, nothing is claimed |
| Theorem 2 of the paper | NOT STATED here |

**Search** before the proof (C++, all rules literally, `n = 18`, two colours, idle `OnRows` starts with a low follower, three runs with different
schedulers, 5 CPU-minutes): 136051 runs, 1708 with a wrong call.  No half had a second follower called wrongly, at most two far followers of a half
were out of place, the leader of such a half was never out of its `Band`, and all runs were over within 7 epochs.  The theorems do not use it.

## What still separates this from the row

* `Rich` teams, `OnRows` starts in which no follower is `5/4` below `Ξ`.  Then all followers but one in each half are on `Ξ`, and a leader may
  leave its height before the first follower is low, so a half may have more than one wrong call; the proof here does not cover that.
* Teams that are not `Rich`, in particular all even `n ≤ 16`.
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

namespace SevenAfterWrong

open Settle (Cells le_mix mix_le)
open SevenReturns (offs_mix offs_inj offs_out unsound_goes)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd Looking)
open SevenCalls (Even)
open SevenRowGroups (Fol Far Ex Rich colOf Calm Shows fol_iff at_col on_col dist_inj half_pos part_zero shows_lead foll_far sig_point sig_shift
  sg sg_point fol_of break_flat offs_base ne_zero Close)
open SevenRowCalm (AtRow Wrong)
open SevenHeightReach (Tame)
open SevenRowsNear
open SevenRichRests (WrongLook Tidy Kept)

/-! ## A weaker condition on the places -/

section grid

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ b Ξ v X β : ℝ} {f g i l : Fin n}
  {Q S : GridView m} {p q s z : ℝ × ℝ} {a : Fin m}

/-- **The band** of the leader of `b`: on the outer side of its base line, or at a height of the signal points under `Ξ`. -/
def Band (b Ξ : ℝ) (p : ℝ × ℝ) : Prop := 0 ≤ offs b p.1 ∨ (Ξ - 1 / 3 ≤ p.2 ∧ p.2 ≤ Ξ)

/-- Two followers on `Ξ` or on their rows of each of two colours, in the half of `b`. -/
def Pairs (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) (b : ℝ) : Prop :=
  ∃ g₁ g₂ g₃ g₄, (g₁ ≠ g₂ ∧ g₃ ≠ g₄) ∧ (col g₂ = col g₁ ∧ col g₄ = col g₃ ∧ col g₁ ≠ col g₃) ∧
    Spot e col Ξ x b g₁ ∧ Spot e col Ξ x b g₂ ∧ Spot e col Ξ x b g₃ ∧ Spot e col Ξ x b g₄

/-- **The invariant**, which can hold where `Fixed` fails (`firm_not_fixed`); that `Fixed` implies it is not proved.  Each half has two followers on `Ξ` or on their rows of each of two colours; or it has only one of
each of two colours, and then its leader is in the `Band`. -/
def Firm (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) : Prop :=
  ∀ b, Base n b → Pairs e col Ξ x b ∨
    ((∃ g g', col g ≠ col g' ∧ Spot e col Ξ x b g ∧ Spot e col Ξ x b g') ∧ ∀ l, Leads x b l → Band b Ξ (x l))

/-- A height on `X` or on a row under `X`, and the same for `X'` within `1/3` of `X`. -/
theorem pin {X X' h : ℝ} {k : ℕ} (h1 : h = X ∨ h = X - ((k : ℝ) + 1 / 2)) (h2 : h = X' ∨ h = X' - ((k : ℝ) + 1 / 2))
    (a : X' ≤ X + 1 / 3) (a' : X ≤ X' + 1 / 3) : X' = X := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

theorem Pairs.avoid (h : Pairs e col Ξ x b) (i : Fin n) :
    ∃ g g', (g ≠ i ∧ g' ≠ i) ∧ col g ≠ col g' ∧ Spot e col Ξ x b g ∧ Spot e col Ξ x b g' := by
  obtain ⟨g₁, g₂, g₃, g₄, ⟨n12, n34⟩, ⟨c2, c4, hne⟩, h1, h2, h3, h4⟩ := h
  have one : ∀ {g g'}, g ≠ g' → col g' = col g → Spot e col Ξ x b g → Spot e col Ξ x b g' → ∃ j, j ≠ i ∧ col j = col g ∧ Spot e col Ξ x b j :=
    fun {g g'} hgg hc a a' => by
      by_cases h : g = i
      · exact ⟨g', fun h' => hgg (h.trans h'.symm), hc, a'⟩
      · exact ⟨g, h, rfl, a⟩
  obtain ⟨j, j1, j2, j3⟩ := one n12 c2 h1 h2
  obtain ⟨j', k1, k2, k3⟩ := one n34 c4 h3 h4
  exact ⟨j, j', ⟨j1, k1⟩, by rw [j2, k2]; exact hne, j3, k3⟩

theorem Firm.two (hA : Firm e col Ξ x) (hb : Base n b) : ∃ g g', col g ≠ col g' ∧ Spot e col Ξ x b g ∧ Spot e col Ξ x b g' := by
  rcases hA b hb with ⟨g₁, -, g₃, -, -, ⟨-, -, hne⟩, h1, -, h3, -⟩ | ⟨h, -⟩
  · exact ⟨g₁, g₃, hne, h1, h3⟩
  · exact h

/-- For every robot there is a half to which it does not belong. -/
theorem other_half (hn : 5 ≤ n) (hodd : ¬ Odd n) (i : Fin n) : ∃ b, Base n b ∧ ∀ g, Own b (colOf e g) → g ≠ i := by
  by_contra hcon
  push Not at hcon
  have h1 := (base_even hodd (b := half n)).2 (.inl rfl)
  have h2 := (base_even hodd (b := -half n)).2 (.inr rfl)
  obtain ⟨g, a1, rfl⟩ := hcon _ h1
  obtain ⟨g', a2, h⟩ := hcon _ h2
  subst h
  have := own_unique h1 h2 (on_col g') a1 a2
  have := half_pos hn
  linarith

/-- **A sound view in service of a follower that is on neither height** shows the leader of its half on its signal point. -/
theorem desc_lead (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hb : Base n b) (hV : Shows col x i v S) (hX : InService n (palette col) S X)
    (hg : Fol e g) (hgi : g ≠ i) (hgo : Own b (colOf e g)) (hno : ¬ Good (palette col) X (((x g).1, (x g).2 - v), col g)) :
    ∃ l, Leads x b l ∧ offs b (x l).1 < 0 ∧ X - 1 / 3 ≤ (x l).2 - v ∧ (x l).2 - v < X := by
  obtain ⟨b₁, hb₁, ho, -, p, hp, hw, hs⟩ := (hX.2.1 _ (shown hn hc hV hg hgi) (foll_of hn hc hg)).resolve_left hno
  have ho : Own b₁ (x g).1 := ho
  have hs : p.1 = sig n (palette col).card b₁ X (x g).1 (rk (palette col) (col g)) := hs
  rw [at_col hn hc hg] at ho hs
  obtain rfl := own_unique hb₁ hb (on_col g) ho hgo
  obtain ⟨j, hj, -⟩ := hV.back p hp
  rw [hj] at hw hs
  obtain ⟨a1, a2, a3, -⟩ := sig_point (Ξ := X) hn hodd hb₁ (on_col g) hgo (foll_far hg hb₁) (rk_pos (mem_palette col g)) (rk_le _ _)
  rw [← hs] at a1 a2 a3
  exact ⟨j, ⟨hb₁, hw⟩, a1, a3, a2⟩

theorem Band.near (h : Band b Ξ p) (h0 : offs b p.1 < 0) (h1 : X - 1 / 3 ≤ p.2 - v) (h2 : p.2 - v < X) :
    X ≤ Ξ - v + 1 / 3 ∧ Ξ - v ≤ X + 1 / 3 := by
  obtain ⟨a1, a2⟩ := h.resolve_left (not_le.2 h0)
  constructor <;> linarith

/-- **In a `Firm` state every view reads `Ξ`.** -/
theorem Firm.reads (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Firm e col Ξ x) : Reads e col Ξ x := by
  have key : ∀ {b X v g}, Spot e col Ξ x b g → Good (palette col) X (((x g).1, (x g).2 - v), col g) → X ≤ Ξ - v + 1 / 3 → Ξ - v ≤ X + 1 / 3 →
      X = Ξ - v := fun {b X v g} hg h a a' => pin (hg.low v) h a a'
  refine ⟨fun {i v X S} hV hX => ?_, fun {b i v X} hb hl h => ?_, fun {i v X R} hH hP => ?_, fun {H} hH => ?_⟩
  · obtain ⟨b, hb, hi⟩ := other_half (e := e) hn hodd i
    have ni : ∀ {g}, Spot e col Ξ x b g → g ≠ i := fun h => hi _ h.1.2
    rcases hX with hX | ⟨hf, -⟩
    · rcases hA b hb with ⟨g₁, g₂, g₃, g₄, ⟨n12, n34⟩, ⟨c12, c34, hne⟩, h1, h2, h3, h4⟩ | ⟨⟨g, g', hne, h1, h2⟩, hB⟩
      · have two : ∀ {g g'}, g ≠ g' → Spot e col Ξ x b g → Spot e col Ξ x b g' →
            Good (palette col) X (((x g).1, (x g).2 - v), col g) ∨ Good (palette col) X (((x g').1, (x g').2 - v), col g') :=
          fun {g g'} hgg hg hg' => by
            by_contra hcon
            rw [not_or] at hcon
            exact hgg (desc_one hn hc hb hV hX hg.1.1.1 (ni hg) hg.1.2 hcon.1 hg'.1.1.1 (ni hg') hg'.1.2 hcon.2)
        rcases two n12 h1 h2 with a | a <;> rcases two n34 h3 h4 with a' | a'
        · exact two_good (rk_ne hne) (h1.low v) (h3.low v) a a'
        · exact two_good (rk_ne (by rw [c34]; exact hne)) (h1.low v) (h4.low v) a a'
        · exact two_good (rk_ne (by rw [c12]; exact hne)) (h2.low v) (h3.low v) a a'
        · exact two_good (rk_ne (by rw [c12, c34]; exact hne)) (h2.low v) (h4.low v) a a'
      · have far : ∀ {g}, Spot e col Ξ x b g → ¬ Good (palette col) X (((x g).1, (x g).2 - v), col g) →
            X ≤ Ξ - v + 1 / 3 ∧ Ξ - v ≤ X + 1 / 3 := fun hg hno => by
          obtain ⟨l, hl, a0, a1, a2⟩ := desc_lead hn hodd hc hb hV hX hg.1.1.1 (ni hg) hg.1.2 hno
          exact (hB l hl).near a0 a1 a2
        by_cases a : Good (palette col) X (((x g).1, (x g).2 - v), col g)
        · by_cases a' : Good (palette col) X (((x g').1, (x g').2 - v), col g')
          · exact two_good (rk_ne hne) (h1.low v) (h2.low v) a a'
          · exact key h1 a (far h2 a').1 (far h2 a').2
        · by_cases a' : Good (palette col) X (((x g').1, (x g').2 - v), col g')
          · exact key h2 a' (far h1 a).1 (far h1 a).2
          · exact absurd (congrArg col (desc_one hn hc hb hV hX h1.1.1.1 (ni h1) h1.1.2 a h2.1.1.1 (ni h2) h2.1.2 a')) hne
    · obtain ⟨g, g', hne, h1, h2⟩ := hA.two hb
      have m1 := shown hn hc hV h1.1.1.1 (ni h1)
      have m2 := shown hn hc hV h2.1.1.1 (ni h2)
      have f1 := foll_of hn hc h1.1.1.1
      have f2 := foll_of hn hc h2.1.1.1
      exact near_good (rk_ne hne) (h1.low v) (h2.low v) (hf _ m1 f1).1 (hf _ m2 f2).1 fun a a' =>
        hne (((hf _ m2 f2).2 a').1 _ m1 f1 a)
  · have good : ∀ {g}, g ≠ i → Spot e col Ξ x b g → Good (palette col) X (((x g).1, (x g).2 - v), col g) := fun {g} hgi hg =>
      h g hgi hg.1.1.1 (foll_of hn hc hg.1.1.1) (by rw [at_col hn hc hg.1.1.1]; exact hg.1.2)
    rcases hA b hb with hP | ⟨⟨g, g', hne, h1, h2⟩, hB⟩
    · obtain ⟨g, g', ⟨n1, n2⟩, hne, h1, h2⟩ := hP.avoid i
      exact two_good (rk_ne hne) (h1.low v) (h2.low v) (good n1 h1) (good n2 h2)
    · have near : Fol e i → X ≤ Ξ - v + 1 / 3 ∧ Ξ - v ≤ X + 1 / 3 := fun hi => by
        obtain ⟨l, h3, a0, a1, a2⟩ := hl hi
        exact (hB l h3).near a0 a1 a2
      by_cases n1 : g = i
      · subst n1
        have n2 : g' ≠ g := fun h => hne (congrArg col h).symm
        exact key h2 (good n2 h2) (near h1.1.1.1).1 (near h1.1.1.1).2
      · by_cases n2 : g' = i
        · subst n2
          exact key h1 (good n1 h1) (near h2.1.1.1).1 (near h2.1.1.1).2
        · exact two_good (rk_ne hne) (h1.low v) (h2.low v) (good n1 h1) (good n2 h2)
  · obtain ⟨b, hb, hi⟩ := other_half (e := e) hn hodd i
    obtain ⟨g, g', hne, h1, h2⟩ := hA.two hb
    have f1 := foll_of hn hc h1.1.1.1
    have f2 := foll_of hn hc h2.1.1.1
    have m1 := hH _ (hi _ h1.1.2)
    have m2 := hH _ (hi _ h2.1.2)
    exact near_good (rk_ne hne) (h1.low v) (h2.low v) (hP.1.2.1 _ m1 f1).1 (hP.1.2.1 _ m2 f2).1 fun a a' => hne (hP.2 _ m1 _ m2 f1 f2 a a')
  · obtain ⟨b, hb⟩ := exists_base n
    obtain ⟨g, g', hne, h1, h2⟩ := hA.two hb
    have a1 := hH.1 _ ((fol_iff hn hc).1 h1.1.1.1)
    have a2 := hH.1 _ ((fol_iff hn hc).1 h2.1.1.1)
    exact two_good (rk_ne hne) h1.2 h2.2 (.inl a1) (.inl a2)

/-- **Counting**: in a half of a `Rich` team without the followers of `W`, all others being on `Ξ` or on their rows. -/
theorem rich_spots (hR : Rich e col) (hb : Base n b) {W : Finset (Fin n)} (hx : ∀ f, Ex e col b f → f ∉ W → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f) :
    (W.card ≤ 1 → Pairs e col Ξ x b) ∧ (W.card ≤ 2 → ∃ g g', col g ≠ col g' ∧ Spot e col Ξ x b g ∧ Spot e col Ξ x b g') := by
  obtain ⟨c, c', hne, h1, h2⟩ := hR b hb
  have st : ∀ c, ∀ g ∈ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c) \ W, Spot e col Ξ x b g ∧ col g = c := fun c g hg => by
    obtain ⟨a3, a4⟩ := Finset.mem_sdiff.1 hg
    obtain ⟨-, a5, a6⟩ := Finset.mem_filter.1 a3
    exact ⟨⟨a5, hx g a5 a4⟩, a6⟩
  have sz := fun c => Finset.card_le_card_sdiff_add_card (s := Finset.univ.filter fun f => Ex e col b f ∧ col f = c) (t := W)
  have s1 := sz c
  have s2 := sz c'
  refine ⟨fun hW => ?_, fun hW => ?_⟩
  · obtain ⟨g₁, a1, g₂, a2, n12⟩ := Finset.one_lt_card.1 (show 1 < ((Finset.univ.filter fun f => Ex e col b f ∧ col f = c) \ W).card by omega)
    obtain ⟨g₃, a3, g₄, a4, n34⟩ := Finset.one_lt_card.1 (show 1 < ((Finset.univ.filter fun f => Ex e col b f ∧ col f = c') \ W).card by omega)
    have a1 := st c _ a1
    have a2 := st c _ a2
    have a3 := st c' _ a3
    have a4 := st c' _ a4
    exact ⟨g₁, g₂, g₃, g₄, ⟨n12, n34⟩, ⟨a2.2.trans a1.2.symm, a4.2.trans a3.2.symm, by rw [a1.2, a3.2]; exact hne⟩, a1.1, a2.1, a3.1, a4.1⟩
  · obtain ⟨g, a1⟩ := Finset.card_pos.1 (show 0 < ((Finset.univ.filter fun f => Ex e col b f ∧ col f = c) \ W).card by omega)
    obtain ⟨g', a2⟩ := Finset.card_pos.1 (show 0 < ((Finset.univ.filter fun f => Ex e col b f ∧ col f = c') \ W).card by omega)
    have a1 := st c _ a1
    have a2 := st c' _ a2
    exact ⟨g, g', by rw [a1.2, a2.2]; exact hne, a1.1, a2.1⟩

/-! ## A leader stays in the band -/

/-- All points of the way from `p` to `z` are in the band. -/
def Along (b Ξ : ℝ) (p z : ℝ × ℝ) : Prop := ∀ β, 0 ≤ β → β ≤ 1 → Band b Ξ (partWay p z β)

theorem Along.start (h : Along b Ξ p z) : Band b Ξ p := by
  have := h 0 le_rfl zero_le_one
  rwa [part_zero] at this

theorem Along.move (h : Along b Ξ p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Along b Ξ (partWay p z β) z := fun γ g0 g1 => by
  rw [part_part]; exact h _ (by nlinarith) (by nlinarith)

theorem Along.toward (h : Along b Ξ p q) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Along b Ξ p (partWay p q β) := fun γ g0 g1 => by
  rw [show partWay p (partWay p q β) γ = partWay p q (γ * β) from
    Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)]
  exact h _ (mul_nonneg g0 b0) (by nlinarith)

/-- A way between two heights of the band. -/
theorem along_flat (h1 : Ξ - 1 / 3 ≤ p.2 ∧ p.2 ≤ Ξ) (h2 : Ξ - 1 / 3 ≤ z.2 ∧ z.2 ≤ Ξ) : Along b Ξ p z := fun γ g0 g1 => .inr (by
  rw [part_snd]; exact ⟨le_mix g0 g1 h1.1 h2.1, mix_le g0 g1 h1.2 h2.2⟩)

/-- A way on the outer side of the base line. -/
theorem along_out (hb : b ≠ 0) (h1 : 0 ≤ offs b p.1) (h2 : 0 ≤ offs b z.1) : Along b Ξ p z := fun γ g0 g1 => .inl (by
  rw [part_fst, offs_mix hb]; exact le_mix g0 g1 h1 h2)

theorem along_home (hb : b ≠ 0) (h : Band b Ξ p) : Along b Ξ p (b, Ξ) := by
  rcases h with h | h
  · exact along_out hb h (offs_base hb).ge
  · exact along_flat h ⟨by norm_num, le_rfl⟩

/-- A way outwards from the band, at one height if it starts on the inner side. -/
theorem along_break (hb : b ≠ 0) (h : Band b Ξ p) (h1 : min (2 / 5) (offs b p.1) ≤ offs b z.1) (h2 : offs b p.1 < 0 → z.2 = p.2) :
    Along b Ξ p z := by
  rcases le_or_gt 0 (offs b p.1) with h0 | h0
  · exact along_out hb h0 ((le_min (by norm_num) h0).trans h1)
  · have h := h.resolve_left (not_le.2 h0)
    exact along_flat h (by rw [h2 h0]; exact h)

/-- The rule SIGNAL keeps a leader in the band (compare `SevenRowGroups.signal_calm`). -/
theorem signal_band (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hl : Leads x b i) (hB : Band b Ξ (x i))
    (hV : Shows col x i (x i).2 (insert (((x i).1, 0), a) Q)) (hS : Sound n (palette col) (insert (((x i).1, 0), a) Q))
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : SignalStep σ n (palette col) Q b (x i).1 (Ξ - (x i).2) s) :
    Along b Ξ (x i) (s.1, s.2 + (x i).2) := by
  have hb0 := ne_zero hn hodd hl.1
  have targ : ∀ q ∈ Q, Todo n (palette col) b (Ξ - (x i).2) q → ∃ f, (Fol e f ∧ Own b (colOf e f)) ∧
      sigOf n (palette col) b (Ξ - (x i).2) q = ((sg e col b Ξ f).1, (sg e col b Ξ f).2 - (x i).2) := fun q hq hd => by
    obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
    have h1 := fol_of hn hc hV hS hd.1
    have q2 : Own b (x f).1 := hd.2.1
    rw [at_col hn hc h1] at q2
    refine ⟨f, ⟨h1, q2⟩, ?_⟩
    unfold sigOf sg
    rw [sig_shift]
    show ((sig n (palette col).card b Ξ (x f).1 (rk (palette col) (col f))).1,
      (sig n (palette col).card b Ξ (x f).1 (rk (palette col) (col f))).2 - (x i).2) = _
    rw [at_col hn hc h1]
  have stay : s = ((x i).1, 0) → Along b Ξ (x i) (s.1, s.2 + (x i).2) := fun h β _ _ => by
    rw [h, show partWay (x i) (((x i).1, (0 : ℝ) + (x i).2) : ℝ × ℝ) β = x i from Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)]
    exact hB
  rcases hs with ⟨⟨h1, h2⟩, ⟨-, q, hqQ, hd, -, rfl⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, q, hqQ, hd, ⟨t, t0, e1, e2⟩, rfl⟩ | ⟨-, rfl⟩⟩
  · obtain ⟨f, ⟨f1, f2⟩, hsg⟩ := targ q hqQ hd
    obtain ⟨-, a2, a3, -⟩ := sg_point (col := col) (Ξ := Ξ) hn hodd hl.1 f1 f2
    rw [hsg]
    simp only [sub_add_cancel]
    exact along_flat ⟨by linarith, by linarith⟩ ⟨a3, a2.le⟩
  · exact stay h
  · obtain ⟨f, ⟨f1, f2⟩, hsg⟩ := targ q hqQ hd
    obtain ⟨a1, a2, a3, -⟩ := sg_point (col := col) (Ξ := Ξ) hn hodd hl.1 f1 f2
    rw [hsg] at e1 e2 ⊢
    simp only [sub_add_cancel] at e1 e2 ⊢
    have hx : x i = partWay (b, Ξ) (sg e col b Ξ f) t := Prod.ext (by rw [part_fst]; show _ = b + _; linarith)
      (by rw [part_snd]; show _ = Ξ + t * ((sg e col b Ξ f).2 - Ξ); linear_combination e2)
    have h0 : offs b (x i).1 < 0 := by
      rw [hx, part_fst, offs_mix hb0, offs_base hb0]
      have := mul_neg_of_pos_of_neg t0 a1
      linarith
    exact along_flat (hB.resolve_left (not_le.2 h0)) ⟨a3, a2.le⟩
  · simp only [sub_add_cancel]
    exact along_home hb0 hB

/-- In a good view (compare `SevenRowsNear.reads_good`). -/
theorem good_band (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Reads e col Ξ x) (hl : Leads x b i) (hB : Band b Ξ (x i))
    (hQ : Sight (lower (x i).2 x) col i Q) (hS : Sound n (palette col) (insert (((x i).1, 0), a) Q))
    (hs : Three.LeaderStep σ n (palette col) Q b (x i).1 s) : Along b Ξ (x i) (s.1, s.2 + (x i).2) := by
  have hb0 := ne_zero hn hodd hl.1
  have hV := shows_lead hQ a
  have home : ∀ X, X = Ξ - (x i).2 → s = (b, X) → Along b Ξ (x i) (s.1, s.2 + (x i).2) := fun X hX h => by
    rw [h, hX]; simp only [sub_add_cancel]; exact along_home hb0 hB
  have stay : s = ((x i).1, 0) → Along b Ξ (x i) (s.1, s.2 + (x i).2) := fun h => by
    rw [h]
    exact along_break hb0 hB (min_le_right _ _) fun _ => zero_add _
  have hno : ¬ Outside b (x i).1 := (hS.1 b hl.1 _ (Finset.mem_insert_self _ _) hl.2).2
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb q (Finset.mem_insert_of_mem hq) hw).1
  have ownxi : ∀ {X}, (∀ q ∈ Q, Foll n q.1.1 → Own b q.1.1 → Good (palette col) X q) → X = Ξ - (x i).2 := fun {X} h =>
    hA.own hl.1 (fun h => absurd hl.2 ((fol_iff hn hc).1 h b hl.1)) fun g hgi _ h1 h2 => h _ (hQ.mem hgi) h1 h2
  unfold Three.LeaderStep at hs
  rw [hT] at hs
  rcases hs with ⟨-, h⟩ | ⟨-, ⟨⟨-, h⟩, -⟩ | ⟨-, ⟨-, ⟨-, X, hj, ht⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, X, hX, ht⟩ |
    ⟨-, ⟨-, X, hX, ht⟩ | ⟨-, w, -, h⟩⟩⟩⟩⟩
  · exact stay h
  · exfalso
    rcases h with h | ⟨l, hlQ, b₁, hb₁, -, hw₁, h⟩
    · exact hno h
    · exact (hS.1 b₁ hb₁ l (Finset.mem_insert_of_mem hlQ) hw₁).2 h
  · obtain rfl := ownxi hj.2.1
    exact signal_band hn hodd hc hl hB hV hS hQ ht
  · exact stay h
  · have eX := hA.pattern (fun g hgi => hQ.mem hgi) hX.1.1
    rcases ht with ⟨-, h⟩ | ⟨h0, ⟨-, k, -, h⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩⟩
    · exact home X eX h
    · have h1 : (x i).1 = b := not_not.1 fun h => h0 (.inl h)
      rw [h]
      exact along_out hb0 (by rw [h1]; exact (offs_base hb0).ge) (offs_base hb0).ge
    · exact home X eX h
    · exact stay h
  · have eX := ownxi fun q hq hf _ => hX.1 q hq hf
    rcases ht with ⟨hr, ht⟩ | ⟨-, h⟩
    · subst eX
      exact signal_band hn hodd hc hl hB hV hS hQ ht
    · exact home X eX h
  · rcases h with ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd h hno
    · rw [h]
      refine along_break hb0 hB ?_ fun _ => zero_add _
      show _ ≤ offs b (b + outward σ b (x i).1 * (2 / 5))
      rw [offs_out hb0]; exact min_le_left _ _
    · exact absurd (not_not.1 h).1 hno

/-- **One *Look* of a leader in the band**, while some follower is low, gives a way in the band. -/
theorem look_band (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Reads e col Ξ x) (hl : Leads x b i) (hB : Band b Ξ (x i))
    (hlow : ∃ f, Fol e f ∧ (x f).2 ≤ Ξ - 5 / 4) (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    Along b Ξ (x i) (s.1, s.2 + (x i).2) := by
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
    · rw [h]; exact along_break hb0 hB (min_le_right _ _) fun _ => zero_add _
    · exact absurd hl.2 (h' b hl.1)
    obtain rfl := wide_unique hn hb₁ hl.1 hw₁ hl.2
    rcases hs with ⟨⟨a, -, hS⟩, hs⟩ | ⟨hno, -⟩
    · exact good_band hn hodd hc hA hl hB hQ hS hs
    · exact absurd hG hno
  · obtain ⟨h1, -, -⟩ := unsound_goes hn hl hb0 hQ rfl hs
      (fun ⟨H, h⟩ => hH H (by
        have := (homeAt_iff (n := n) (H := H) (v := 0) (SevenSpan.image_iff x)).1 h
        rwa [add_zero] at this))
      (fun ⟨a, ha, hS⟩ => hG ⟨a, ha, by rw [Length.sight_insert _ hQ rfl]; exact Length.sound_down _ hS⟩)
    refine along_break hb0 hB h1 fun h0 => ?_
    have h3 := (hB.resolve_left (not_le.2 h0)).1
    have := break_flat hn hl hQ hs hH hG h0 ((fol_iff hn hc).1 g1) (by linarith)
    show s.2 + (x i).2 = _
    rw [this, zero_add]

/-- **A half has only one wrong signal point at a height.** -/
theorem wrong_height (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (h : Wrong e col b Ξ f p) (h' : Wrong e col b Ξ g q) (hpq : p.2 = q.2) : f = g := by
  refine Thin.of (e := e) (col := col) (Ξ := Ξ) hn hodd hb (.inr (.inl hpq.symm)) f g 0 1 le_rfl zero_le_one zero_le_one le_rfl ?_ ?_
  · rwa [part_zero]
  · rwa [show partWay p q 1 = q from Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)]

/-- A wrong signal point is at a height of the band. -/
theorem wrong_band (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (h : Wrong e col b Ξ f p) : Ξ - 1 / 3 ≤ p.2 ∧ p.2 ≤ Ξ := by
  obtain ⟨h1, h2, k, k1, k2, -, rfl⟩ := h
  obtain ⟨-, a2, a3, -⟩ := sig_point (Ξ := Ξ) hn hodd hb (on_col f) h2 (foll_far h1 hb) k1 k2
  exact ⟨a3, a2.le⟩

end grid

/-! ## The state after a wrong call -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H b : ℝ}
  {f g l : Fin w.1.n} {s t T : ℕ} {Y : ℝ → ℝ} {G : ℝ → Option (Fin w.1.n)}

/-- The follower `f` is not one of the followers `G`, at most one in each half, that were called to a wrong row. -/
def Free (G : ℝ → Option (Fin w.1.n)) (f : Fin w.1.n) : Prop := ∀ b, G b ≠ some f

/-- **The state of a run with a low follower**: `Y b` is the height of the leader of `b` at the start, and `G b` the follower of this half that
was called to a wrong row, if there is one.  All other followers are as in `SevenRichRests.Tidy`. -/
structure AfterCall (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (Y : ℝ → ℝ)
    (G : ℝ → Option (Fin w.1.n)) (t : ℕ) : Prop where
  held : Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)
  low : ∃ f, Fol e f ∧ (placesAt r α c t f).2 ≤ Ξ - 5 / 4
  way : ∀ b l, Leads (placesAt r α c t) b l →
    Calm e w.1.col b Ξ (placesAt r α c t l) (aimsAt r α c t l) ∨ ((placesAt r α c t l).2 = Y b ∧ (aimsAt r α c t l).2 = Y b)
  band : ∀ b l, Leads (placesAt r α c t) b l → G b ≠ none → Along b Ξ (placesAt r α c t l) (aimsAt r α c t l)
  once : ∀ b f, G b = some f → Base w.1.n b ∧ ∃ p, Wrong e w.1.col b Ξ f p ∧ p.2 = Y b
  tame : ∀ f, Fol e f → Free G f → Tame e w.1.col Ξ f (placesAt r α c t f).2 (aimsAt r α c t f).2
  one : ∀ b f g, Base w.1.n b → (Fol e f ∧ Own b (colOf e f) ∧ Free G f) → (Fol e g ∧ Own b (colOf e g) ∧ Free G g) →
    SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f → SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) g → f = g
  near : ∀ b f g, Base w.1.n b → (Fol e f ∧ Own b (colOf e f) ∧ Free G f) → (Fol e g ∧ Own b (colOf e g) ∧ Free G g) →
    SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f → (placesAt r α c t f).2 = Ξ →
    |colOf e g - b| < |colOf e f - b| → AtRow e w.1.col Ξ (placesAt r α c t) g

/-- **In this state the places are `Firm`**: at most two exceptions in a half, and two only after a wrong call. -/
theorem AfterCall.firm (hR : Rich e w.1.col) (L : AfterCall r α c e Ξ Y G t) : Firm e w.1.col Ξ (placesAt r α c t) := fun b hb => by
  set M := Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f) ∧ Free G f) ∧ SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f with hM
  set A := Finset.univ.filter fun f => G b = some f with hA
  have cM : M.card ≤ 1 := Finset.card_le_one.2 fun f hf g hg =>
    L.one b f g hb (Finset.mem_filter.1 hf).2.1 (Finset.mem_filter.1 hg).2.1 (Finset.mem_filter.1 hf).2.2 (Finset.mem_filter.1 hg).2.2
  have cA : A.card ≤ 1 := Finset.card_le_one.2 fun f hf g hg =>
    Option.some.inj ((Finset.mem_filter.1 hf).2.symm.trans (Finset.mem_filter.1 hg).2)
  have cU := Finset.card_union_le M A
  have hx : ∀ f, Ex e w.1.col b f → f ∉ M ∪ A → (placesAt r α c t f).2 = Ξ ∨ (placesAt r α c t f).2 = rowOf w.1.col Ξ f := fun f hf hW => by
    rw [Finset.mem_union, not_or] at hW
    have hfr : Free G f := fun b' h => by
      obtain ⟨hb', p, hp, -⟩ := L.once b' f h
      obtain rfl := own_unique hb' hb (on_col f) hp.2.1 hf.2
      exact hW.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    by_cases h1 : (placesAt r α c t f).2 = Ξ ∧ (aimsAt r α c t f).2 = Ξ
    · exact .inl h1.1
    · by_cases h2 : AtRow e w.1.col Ξ (placesAt r α c t) f
      · exact .inr (h2.2 hf.1)
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hf.1.1, hf.2, hfr⟩, h1, h2⟩) hW.1
  obtain ⟨k1, k2⟩ := rich_spots hR hb hx
  cases hG : G b with
  | none =>
    refine .inl (k1 ?_)
    have : A = ∅ := Finset.filter_eq_empty_iff.2 fun f _ h => by rw [hG] at h; exact absurd h.symm (Option.some_ne_none _)
    rw [this, Finset.union_empty]; exact cM
  | some g => exact .inr ⟨k2 (by omega), fun l hl => (L.band b l hl (by rw [hG]; exact Option.some_ne_none _)).start⟩

theorem AfterCall.reads (D : Even r α c e) (hR : Rich e w.1.col) (L : AfterCall r α c e Ξ Y G t) : Reads e w.1.col Ξ (placesAt r α c t) :=
  (L.firm hR).reads D.n5 D.even (D.cells t)

/-- A leader on a wrong signal point is at its height at the start. -/
theorem AfterCall.height (D : Even r α c e) (L : AfterCall r α c e Ξ Y G t) (hl : Leads (placesAt r α c t) b l)
    (hw : Wrong e w.1.col b Ξ f (placesAt r α c t l)) : (placesAt r α c t l).2 = Y b ∧ (aimsAt r α c t l).2 = Y b :=
  (L.way b l hl).resolve_left fun h => hw.loud D.n5 D.even hl.1 h.start

/-- An idle `OnRows` start with a low follower. -/
theorem AfterCall.init (D : Even r α c e) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4) :
    ∃ Y, AfterCall r α c e Ξ Y (fun _ => none) 0 := by
  have L := Tidy.init h0 (aims_start D)
  refine ⟨fun b => if h : ∃ l, Leads (placesAt r α c 0) b l then (placesAt r α c 0 h.choose).2 else 0, L.held, hlow, fun b l hl => .inr ?_,
    fun _ _ _ h => absurd rfl h, fun _ _ h => absurd h.symm (Option.some_ne_none _), fun f hf _ => L.tame f hf,
    fun b f g hb hf hg => L.one b f g hb ⟨hf.1, hf.2.1⟩ ⟨hg.1, hg.2.1⟩, fun b f g hb hf hg => L.near b f g hb ⟨hf.1, hf.2.1⟩ ⟨hg.1, hg.2.1⟩⟩
  have h : ∃ l, Leads (placesAt r α c 0) b l := ⟨l, hl⟩
  rw [aims_start D, dite_eq_left h, Settle.lead_one D.n5 (D.cells 0) hl h.choose_spec]
  exact ⟨rfl, rfl⟩

/-- **One event keeps the state**; a *Look* at a wrong signal in a half without a `G b` gives its `G b`. -/
theorem AfterCall.next_reads (D : Even r α c e) (hA : Reads e w.1.col Ξ (placesAt r α c t)) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h)
    (L : AfterCall r α c e Ξ Y G t) : ∃ G', AfterCall r α c e Ξ Y G' (t + 1) := by
  -- the follower of a half that looks at a wrong signal now
  set P : ℝ → Fin w.1.n → Prop := fun b f => Looking r α c t f ∧ ∃ l, Leads (placesAt r α c t) b l ∧ Wrong e w.1.col b Ξ f (placesAt r α c t l) with hP
  set G' : ℝ → Option (Fin w.1.n) := fun b => if h : ∃ f, P b f then some h.choose else G b with hG'
  have uniq : ∀ {b f f'}, P b f → P b f' → f = f' := fun {b f f'} ⟨_, l, hl, hw⟩ ⟨_, l', hl', hw'⟩ => by
    obtain rfl := Settle.lead_one D.n5 (D.cells t) hl hl'
    exact hw.one hl.1 hw'
  have g1 : ∀ {b f}, P b f → G' b = some f := fun {b f} h => by
    have h' : ∃ f, P b f := ⟨f, h⟩
    rw [hG']; simp only
    rw [dite_eq_left h', uniq h'.choose_spec h]
  have g2 : ∀ {b f}, G b = some f → G' b = some f := fun {b f} h => by
    by_cases h' : ∃ f, P b f
    · obtain ⟨f', h1⟩ := h'
      obtain ⟨-, l, hl, hw⟩ := id h1
      obtain ⟨hb, p, hp, hpY⟩ := L.once b f h
      rw [g1 h1, wrong_height D.n5 D.even hb hw hp ((L.height D hl hw).1.trans hpY.symm)]
    · rw [hG']; simp only
      rw [dite_eq_right h']; exact h
  have g3 : ∀ {b f}, G' b = some f → P b f ∨ G b = some f := fun {b f} h => by
    by_cases h' : ∃ f, P b f
    · obtain ⟨f', h1⟩ := h'
      rw [g1 h1] at h
      obtain rfl := Option.some.inj h
      exact .inl h1
    · rw [hG'] at h; simp only at h
      rw [dite_eq_right h'] at h; exact .inr h
  have fr : ∀ {f}, Free G' f → Free G f := fun h b h' => h b (g2 h')
  have ev := fun (f : Fin w.1.n) (hf : Fol e f) => reads_event D hA hW hf
  -- the ways of the leaders before the event
  have band0 : ∀ b l, Leads (placesAt r α c t) b l → G' b ≠ none → Along b Ξ (placesAt r α c t l) (aimsAt r α c t l) := fun b l hl hne => by
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hne
    rcases g3 hf with ⟨-, l', hl', hw⟩ | h
    · obtain rfl := Settle.lead_one D.n5 (D.cells t) hl hl'
      obtain ⟨h1, h2⟩ := L.height D hl hw
      have := wrong_band D.n5 D.even hl.1 hw
      exact along_flat this (by rw [h2, ← h1]; exact this)
    · exact L.band b l hl (by rw [h]; exact Option.some_ne_none _)
  have step : ∀ f, Fol e f → Free G' f → Tame e w.1.col Ξ f (placesAt r α c (t + 1) f).2 (aimsAt r α c (t + 1) f).2 ∧
      (AtRow e w.1.col Ξ (placesAt r α c t) f → AtRow e w.1.col Ξ (placesAt r α c (t + 1)) f) ∧
      ((placesAt r α c (t + 1) f).2 = Ξ → (placesAt r α c t f).2 = Ξ) ∧
      (SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) f → SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f ∨
        ((placesAt r α c t f).2 = Ξ ∧ ∀ b, Base w.1.n b → Own b (colOf e f) → ∀ g, Fol e g → g ≠ f → Own b (colOf e g) →
          ((placesAt r α c t g).2 = Ξ ∨ (placesAt r α c t g).2 = rowOf w.1.col Ξ g) ∧
          (|colOf e g - b| < |colOf e f - b| → (placesAt r α c t g).2 = rowOf w.1.col Ξ g))) := fun f hf hfr => by
    have ht := L.tame f hf (fr hfr)
    have hev : (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 + β * ((aimsAt r α c t f).2 - (placesAt r α c t f).2) ∧
          (aimsAt r α c (t + 1) f).2 = (aimsAt r α c t f).2) ∨
        (Looking r α c t f ∧ (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 ∧ ∃ β Z, 0 ≤ β ∧ β ≤ 1 ∧
          (aimsAt r α c (t + 1) f).2 = (placesAt r α c t f).2 + β * (Z - (placesAt r α c t f).2) ∧
          (Z = (placesAt r α c t f).2 ∨ SevenRowsNear.Down e w.1.col Ξ (placesAt r α c t) f Z ∨ Beside e w.1.col Ξ (placesAt r α c t) f Z)) := by
      rcases D.event t f with ⟨β, b0, b1, e1, e2⟩ | hL
      · exact .inl ⟨β, b0, b1, by rw [e1, part_snd], by rw [e2]⟩
      · obtain ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩ := id hL
        exact .inr ⟨hL, by rw [e1], β, _, b0, b1, by rw [hz, part_snd], reads_call D.n5 D.even (D.cells t) hA hf hW hQ hd⟩
    have a2 : AtRow e w.1.col Ξ (placesAt r α c t) f → AtRow e w.1.col Ξ (placesAt r α c (t + 1)) f := fun h => by
      rcases hev with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
      · exact AtRow.move h (ht.at_row h) b0 b1 e1
      · unfold AtRow; rw [e1]; exact h
    refine ⟨?_, a2, fun h => ?_, fun hM => ?_⟩
    · rcases hev with ⟨β, b0, b1, e1, e2⟩ | ⟨hL, e1, β, Z, b0, b1, e2, hZ⟩
      · rw [e1, e2]; exact ht.move b0 b1
      · rw [e1, e2]
        exact tame_look hf (SevenRowsNear.dest_of hZ) (fun b l hl hw => hfr b (g1 ⟨hL, l, hl, hw⟩)) b0 b1
    · rcases hev with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, -⟩
      · by_contra hne
        obtain ⟨h1, -, h3⟩ := L.held f hf
        have h4 := lt_of_le_of_ne h1.2 hne
        have h5 : (aimsAt r α c t f).2 ≤ max (placesAt r α c t f).2 (Ξ - 5 / 4) := h3.elim (fun h => h.trans (le_max_left _ _)) fun h => h.trans (le_max_right _ _)
        have h6 := mix_le b0 b1 (le_max_left (placesAt r α c t f).2 (Ξ - 5 / 4)) h5
        have h7 : max (placesAt r α c t f).2 (Ξ - 5 / 4) < Ξ := max_lt h4 (by linarith)
        rw [e1] at h
        linarith
      · exact e1.symm.trans h
    · by_cases hM0 : SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f
      · exact .inl hM0
      right
      have h1 : (placesAt r α c t f).2 = Ξ ∧ (aimsAt r α c t f).2 = Ξ := by
        by_contra h1
        exact hM0 ⟨h1, fun h2 => hM.2 (a2 h2)⟩
      refine ⟨h1.1, ?_⟩
      rcases hev with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, β, Z, b0, b1, e2, hZ⟩
      · exact absurd ⟨by rw [e1, h1.1, h1.2]; ring, by rw [e2, h1.2]⟩ hM.1
      · rcases hZ with hZ | ⟨b', l, k, ⟨hl, ho, -⟩, hd⟩ | hZ
        · exact absurd ⟨by rw [e1, h1.1], by rw [e2, hZ, h1.1]; ring⟩ hM.1
        · intro b hb hbo g hg hgf hgo
          obtain rfl := own_unique hl.1 hb (on_col f) ho hbo
          exact hd g hg hgf hgo
        · exact absurd h1.1 (not_beside hZ)
  -- a follower that has just been called is the only one on its way
  have new : ∀ b f g, Base w.1.n b → (Fol e f ∧ Own b (colOf e f) ∧ Free G' f) → (Fol e g ∧ Own b (colOf e g) ∧ Free G' g) →
      SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) f → ¬ SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f →
      SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) g → f = g := fun b f g hb ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩ hf hf0 hg => by
    by_contra hfg
    obtain ⟨p1, p2⟩ := ((step f f1 f3).2.2.2 hf).resolve_left hf0
    obtain ⟨q1, q2⟩ := p2 b hb f2 g g1 (Ne.symm hfg) g2
    have nr : (placesAt r α c t g).2 ≠ rowOf w.1.col Ξ g := fun h => hg.2 ((step g g1 g3).2.1 (at_row h))
    have hlt : |colOf e f - b| < |colOf e g - b| := by
      rcases lt_trichotomy |colOf e f - b| |colOf e g - b| with h | h | h
      · exact h
      · exact absurd (dist_inj D.n5 D.even hb h) hfg
      · exact absurd (q2 h) nr
    rcases (step g g1 g3).2.2.2 hg with h | ⟨-, h⟩
    · have := AtRow.low (L.near b g f hb ⟨g1, g2, fr g3⟩ ⟨f1, f2, fr f3⟩ h (q1.resolve_right nr) hlt)
      linarith
    · have := (h b hb g2 f f1 hfg f2).2 hlt
      have := row_low (col := w.1.col) (Ξ := Ξ) f
      linarith
  refine ⟨G', L.held.next_reads D hA hW, ?_, fun b l hl => ?_, fun b l hl hne => ?_, fun b f h => ?_, fun f hf hfr => (step f hf hfr).1,
    fun b f g hb hf hg mf mg => ?_, fun b f g hb hf hg mf hΞ hlt => ?_⟩
  · obtain ⟨f, hf, hlo⟩ := L.low
    refine ⟨f, hf, ?_⟩
    rcases ev f hf with ⟨β, b0, b1, e1, -⟩ | ⟨e1, -⟩
    · rw [e1]
      exact mix_le b0 b1 hlo ((L.held f hf).2.2.elim (fun h => h.trans hlo) id)
    · rw [e1]; exact hlo
  · have hlt := D.lead t hl
    have w0 := L.way b l hlt
    rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, hT⟩
    · rw [e1, e2]
      refine w0.imp (fun h => h.move b0 b1) fun ⟨h1, h2⟩ => ⟨?_, h2⟩
      rw [part_snd, h1, h2]; ring
    · rw [e1]
      rcases reads_low D.n5 D.even (D.cells t) hA hlt L.low hQ hd with h1 | ⟨h1, h2⟩
      · exact .inl (h1.toward hT)
      · have h3 := (w0.resolve_left fun h => h1 h.start).1
        obtain ⟨β, -, -, hz, -⟩ := hT
        refine .inr ⟨h3, ?_⟩
        rw [← h3, hz]
        simp only [part_snd, h2]
        ring
  · have hlt := D.lead t hl
    have w0 := band0 b l hlt hne
    rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
    · rw [e1, e2]; exact w0.move b0 b1
    · rw [e1, hz]
      exact (look_band D.n5 D.even (D.cells t) hA hlt w0.start L.low hQ hd).toward b0 b1
  · rcases g3 h with ⟨-, l, hl, hw⟩ | h
    · exact ⟨hl.1, _, hw, (L.height D hl hw).1⟩
    · exact L.once b f h
  · by_cases hf0 : SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f
    · by_cases hg0 : SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) g
      · exact L.one b f g hb ⟨hf.1, hf.2.1, fr hf.2.2⟩ ⟨hg.1, hg.2.1, fr hg.2.2⟩ hf0 hg0
      · exact (new b g f hb hg hf mg hg0 mf).symm
    · exact new b f g hb hf hg mf hf0 mg
  · refine (step g hg.1 hg.2.2).2.1 ?_
    rcases (step f hf.1 hf.2.2).2.2.2 mf with h | ⟨-, h⟩
    · exact L.near b f g hb ⟨hf.1, hf.2.1, fr hf.2.2⟩ ⟨hg.1, hg.2.1, fr hg.2.2⟩ h ((step f hf.1 hf.2.2).2.2.1 hΞ) hlt
    · exact at_row ((h b hb hf.2.1 g hg.1 (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt) hg.2.1).2 hlt)

/-- `AfterCall.next_reads` for `Rich` teams. -/
theorem AfterCall.next (D : Even r α c e) (hR : Rich e w.1.col) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) (L : AfterCall r α c e Ξ Y G t) :
    ∃ G', AfterCall r α c e Ξ Y G' (t + 1) := L.next_reads D (L.reads D hR) hW

/-- **The state holds as long as the start is open**, with the same heights `Y` all the time. -/
theorem after_run (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4) : ∃ Y, ∀ t ≤ T, ∃ G, AfterCall r α c e Ξ Y G t := by
  obtain ⟨Y, L₀⟩ := AfterCall.init D h0 hlow
  refine ⟨Y, fun t => ?_⟩
  induction t with
  | zero => exact fun _ => ⟨_, L₀⟩
  | succ t ih =>
    intro ht
    obtain ⟨G, L⟩ := ih (by omega)
    exact L.next D hR (SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv (by omega : t ≤ T))

/-- **Item (1).**  `Rich` teams, even `n`, an admitted run from a frame, an `OnRows` start with a follower at least `5/4` below `Ξ`, whatever the
leaders do and however many wrong signals are seen: as long as the start is open the places are `Firm`. -/
theorem firm_run (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4) (ht : t ≤ T) : Firm e w.1.col Ξ (placesAt r α c t) := by
  obtain ⟨Y, h⟩ := after_run D hFr hR hOv h0 hlow
  obtain ⟨G, L⟩ := h t ht
  exact L.firm hR

/-- **So the common height never changes**: every sound view, signal, pattern and homecoming gives `Ξ`. -/
theorem reads_run (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4) (ht : t ≤ T) : Reads e w.1.col Ξ (placesAt r α c t) :=
  (firm_run D hFr hR hOv h0 hlow ht).reads D.n5 D.even (D.cells t)

/-- At the time `t` the follower `f` of the half of `b` *Looks* while the leader of `b` stands on a signal point for it with a wrong rank. -/
def WrongAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (t : ℕ) (b : ℝ) (f : Fin w.1.n) : Prop :=
  Looking r α c t f ∧ ∃ l, Leads (placesAt r α c t) b l ∧ Wrong e w.1.col b Ξ f (placesAt r α c t l)

theorem wrong_look_iff : WrongLook r α c e Ξ t ↔ ∃ b f, WrongAt r α c e Ξ t b f :=
  ⟨fun ⟨f, b, l, _, h2, h3, h4⟩ => ⟨b, f, h2, l, h3, h4⟩, fun ⟨b, f, h2, l, h3, h4⟩ => ⟨f, b, l, h4.1, h2, h3, h4⟩⟩

/-- **Item (2).**  All *Looks* at wrong signals in one half, at any times as long as the start is open, are *Looks* of one follower. -/
theorem wrong_one (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4) (hs : s ≤ T) (ht : t ≤ T) (h : WrongAt r α c e Ξ s b f)
    (h' : WrongAt r α c e Ξ t b g) : f = g := by
  obtain ⟨Y, hY⟩ := after_run D hFr hR hOv h0 hlow
  obtain ⟨-, l, hl, hw⟩ := h
  obtain ⟨-, l', hl', hw'⟩ := h'
  obtain ⟨G, L⟩ := hY s hs
  obtain ⟨G', L'⟩ := hY t ht
  exact wrong_height D.n5 D.even hl.1 hw hw' ((L.height D hl hw).1.trans (L'.height D hl' hw').1.symm)

/-- **At most two followers are ever called by a wrong signal**, one in each half, as long as the start is open. -/
theorem wrong_two (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4) :
    (Finset.univ.filter fun f => ∃ t ≤ T, ∃ b, WrongAt r α c e Ξ t b f).card ≤ 2 := by
  set A : ℝ → Finset (Fin w.1.n) := fun b => Finset.univ.filter fun f => ∃ t ≤ T, WrongAt r α c e Ξ t b f with hA
  have one : ∀ b, (A b).card ≤ 1 := fun b => Finset.card_le_one.2 fun f hf g hg => by
    obtain ⟨-, s, hs, h⟩ := Finset.mem_filter.1 hf
    obtain ⟨-, t, ht, h'⟩ := Finset.mem_filter.1 hg
    exact wrong_one D hFr hR hOv h0 hlow hs ht h h'
  refine (Finset.card_le_card (t := A (half w.1.n) ∪ A (-half w.1.n)) fun f hf => ?_).trans
    ((Finset.card_union_le _ _).trans (by linarith [one (half w.1.n), one (-half w.1.n)]))
  obtain ⟨-, t, ht, b, h⟩ := Finset.mem_filter.1 hf
  have h1 : f ∈ A b := Finset.mem_filter.2 ⟨Finset.mem_univ _, t, ht, h⟩
  obtain ⟨-, l, hl, -⟩ := h
  rcases (base_even D.even).1 hl.1 with rfl | rfl
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ h1

/-! ## The end of the start -/

/-- `SevenRichRests.Kept` for these runs. -/
theorem kept (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4)
    (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H) : Kept r α c e Ξ H T := by
  obtain ⟨Y, h⟩ := after_run D hFr hR hOv h0 hlow
  exact ⟨D, hFr, hR, hOv, fun t ht => reads_run D hFr hR hOv h0 hlow ht, fun t ht => (h t ht).elim fun _ L => L.held,
    fun t ht => (h t ht).elim fun _ L => L.low, hH⟩

section ends

variable {N m : ℕ} (K : Kept r α c e Ξ H T)

include K

/-- **A follower with a target below its row ends the start** within `2 N + 4` epochs. -/
theorem no_sunk (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hf : Fol e f) (hE : r.EpochsBetween (1 + (N + (N + 2) + 1)) s T) : ¬ SevenPendingClose.Sunk e w.1.col Ξ f (aimsAt r α c s f).2 := fun hs => by
  have D := K.even
  obtain ⟨m, ⟨m', E₁, E₂⟩, E₃⟩ := epochs_add 1 hE
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells m)
  obtain ⟨t, h1, h2, -, h3⟩ := K.view hN E₃ hl
  have hS := SevenPendingClose.reads_sunk_places D K.reads (fun _ => K.noWait) hf hs E₁ ((show m' ≤ m from E₂).trans h1) h2.le
  exact SevenPendingClose.sunk_no_view D.n5 (D.cells t) D.two w.2.2.2 (K.reads t h2.le) hf hS (D.lead t hl) h3

/-- **The rows are kept once they are reached**, up to `2 N + 4` epochs before the end of the open time: places and targets are near them. -/
theorem close_on (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hK : Close e w.1.col Ξ (placesAt r α c s)) (hE : r.EpochsBetween (1 + (N + (N + 2) + 1)) m T) : ∀ t, s ≤ t → t ≤ m →
    Close e w.1.col Ξ (placesAt r α c t) ∧ Close e w.1.col Ξ (aimsAt r α c t) := by
  have D := K.even
  have hmT := epochs_le hE
  have aim : ∀ t ≤ m, Close e w.1.col Ξ (placesAt r α c t) → Close e w.1.col Ξ (aimsAt r α c t) := fun t ht h => by
    by_contra h'
    obtain ⟨f, hf, hS⟩ := SevenPendingClose.reads_pending_sunk D K.reads (fun _ => K.noWait) (ht.trans hmT) h h'
    exact no_sunk K hN hf (epochs_earlier ht hE) hS
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun h => ⟨hK, aim s h hK⟩
  | succ t _ ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (by omega)
    have key : ∀ f, Fol e f → AtRow e w.1.col Ξ (placesAt r α c (t + 1)) f := fun f hf => by
      have a : AtRow e w.1.col Ξ (placesAt r α c t) f := ⟨h1.near f hf, h1.far f⟩
      rcases reads_event D (K.reads t (by omega)) (K.noWait (by omega)) hf with ⟨β, b0, b1, e1, -⟩ | ⟨e1, -⟩
      · exact AtRow.move a ⟨h2.near f hf, h2.far f⟩ b0 b1 e1
      · unfold AtRow; rw [e1]; exact a
    have h3 : Close e w.1.col Ξ (placesAt r α c (t + 1)) := ⟨fun f hf => (key f hf).1, fun f hf => (key f hf.1).2 hf⟩
    exact ⟨h3, aim _ h h3⟩

end ends

/-- The epochs up to the rest. -/
def restEpochs (n N : ℕ) : ℕ := ((2 * n - 3) * (N + (N + 2) + 1) + (N + (N + 2) + 1)) + (1 + (N + (N + 2) + 1))

/-- **Item (3), the rest.**  Even `n`, a `Rich` team, an admitted run from a frame, an `OnRows` start with a follower at least `5/4` below `Ξ`,
the leaders anywhere.  With `restEpochs n N` epochs from the frame up to `T₁`: the start is over at some time up to `T`, or `Rests` holds from
`T₁` on up to `T`. -/
theorem over_or_rests {N T₁ : ℕ} (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4)
    (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (restEpochs w.1.n N) 0 T₁) (hT : T₁ ≤ T) :
    (∃ t ≤ T, Over r α c t) ∨ ∀ t, T₁ ≤ t → t ≤ T → SevenRowGroups.Rests r α c e Ξ t := by
  by_cases hO : ∃ t ≤ T, Over r α c t
  · exact .inl hO
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hO ⟨t, h, h'⟩
  have K := kept D hFr hR hOv h0 hlow hH
  have K₁ := K.sub hT
  obtain ⟨m, E, E₃⟩ := epochs_add _ hE
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add _ E
  have h1 := epochs_le E₂
  have h2 := epochs_le E₃
  obtain ⟨s, hs, hK⟩ := (K.sub ((h1.trans h2).trans hT)).close hN E₁
  have hsm := hs.trans h1
  have on := close_on K₁ hN hK E₃
  have hr : SevenRowGroups.Rests r α c e Ξ m := by
    refine SevenRowGroups.rests_of_looks D hFr hR (s₀ := s) hOv (h2.trans hT) (fun t a1 a2 => (on t a1 a2).1) (on m hsm le_rfl).2 hsm fun b l hl => ?_
    obtain ⟨u, u0, u1, u2, u3⟩ := (K.sub (h2.trans hT)).view hN (epochs_earlier hs E₂) (D.lead s hl)
    exact ⟨u, u0, u1, SevenGoodForever.looking D u2, SevenMixed.Duo.sees_iff.2 (.inr u3)⟩
  exact .inr fun t a1 a2 => SevenRowGroups.rests_on D hFr hR hOv hr t (h2.trans a1) a2

/-- The epochs from the frame for these starts. -/
def wrongEpochs (n N S : ℕ) : ℕ := restEpochs n N + SevenRestsShared.allEpochs n N S

/-- **Item (3)**: within `wrongEpochs n N size` epochs from the frame the start of our revised program is over. -/
theorem over_from_frame {N : ℕ} (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4)
    (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (wrongEpochs w.1.n N (SevenStartEnds.size δ w.1)) 0 T) : ∃ t ≤ T, Over r α c t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  by_contra hO
  have K := kept D hFr hR (fun t h h' => hO ⟨t, h, h'⟩) h0 hlow hH
  obtain ⟨m, E₁, E₂⟩ := epochs_add _ hE
  have hm := epochs_le E₂
  rcases over_or_rests D hFr hR h0 hlow hH (by linarith) E₁ hm with h | h
  · exact hO h
  · exact hO (SevenNotFull.over_of_rests D hFr hR (R₀ := H + 3 * (palette w.1.col).card + 3) (fun b l hl => K.heights hm hl) (by linarith)
      (h m le_rfl hm) E₂)

end runs

/-! ## The run in which `Fixed` fails -/

section example18

open SevenWrongCall

/-- **The invariant holds where `Fixed` fails.**  For `0 < δ ≤ 1/10` there is an admitted run from the start `SevenWrongCall.first` of 18 robots
and a time `T`, up to which the start is open, with a wrong call before `T`; at `T` the places are not `Fixed`, and they are `Firm`. -/
theorem firm_not_fixed {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10) : ∃ (r : Run δ first (cells_pos mid_bad)) (T : ℕ),
    EAdmitted (axesAt δ) (World first (cells_pos mid_bad)).1 r ∧ (∀ t ≤ T, ¬ Over r 1 0 t) ∧ (∃ u < T, WrongLook r 1 0 (Equiv.refl _) 0 u) ∧
      ¬ Fixed (Equiv.refl _) hue 0 (placesAt r 1 0 T) ∧ Firm (Equiv.refl _) hue 0 (placesAt r 1 0 T) := by
  obtain ⟨r, T, D, hF, hR, -, h0, hO, -, hno, u, hu, hw, -⟩ := fixed_fails hδ hδ'
  refine ⟨r, T, D.adm, hO, ⟨u, hu, hw⟩, hno, firm_run D hF hR hO h0 ⟨3, fol18.2 ⟨by decide, by decide⟩, ?_⟩ le_rfl⟩
  rw [(even18 hδ D.adm).2]
  show (SevenWrongCall.pos bad (-(3 / 2)) 0 3).2 ≤ _
  rw [pos_f]; norm_num

/-- **From this start, too, every admitted run gets over**, though a wrong signal is there at time `0`. -/
theorem first_over {δ : ℝ} (hδ : 0 < δ) {r : Run δ first (cells_pos mid_bad)} (hr : EAdmitted (axesAt δ) (World first (cells_pos mid_bad)).1 r) :
    ∃ t, Over r 1 0 t := by
  obtain ⟨D, e0⟩ := even18 hδ hr
  have hH : ∀ i j, |(placesAt r 1 0 0 i).2 - (placesAt r 1 0 0 j).2| ≤ 5 / 2 := by
    have h : ∀ i, -(5 / 2) ≤ (first i).2 ∧ (first i).2 ≤ 0 := fun i => by
      by_cases h0 : i = 0
      · subst h0
        rw [show first 0 = bad from pos_l]; unfold bad; norm_num
      rcases start_good (p := bad) h0 with h | h
      · rw [h]; norm_num
      · rw [h]; rcases row_or i with h | h <;> rw [h] <;> norm_num
    intro i j
    rw [e0, abs_le]
    constructor <;> linarith [(h i).1, (h i).2, (h j).1, (h j).2]
  have hlow : ∃ f, Fol (Equiv.refl _) f ∧ (placesAt r 1 0 0 f).2 ≤ 0 - 5 / 4 := by
    refine ⟨3, fol18.2 ⟨by decide, by decide⟩, ?_⟩
    rw [e0]
    show (SevenWrongCall.pos bad (-(3 / 2)) 0 3).2 ≤ _
    rw [pos_f]; norm_num
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * (5 / 2 + 4 * ((palette hue).card : ℝ) + 4) + 8 * (palette hue).card + 10 + 2 * (δ / 1)) / (δ / 1))
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 (wrongEpochs 18 N (SevenStartEnds.size δ (World first (cells_pos mid_bad)).1)) 0
  obtain ⟨t, -, h⟩ := over_from_frame D (frame18 (cells_pos (a := -(3 / 2)) (c := 0) mid_bad)) rich18 (by rw [e0]; exact start_rows bad) hlow hH
    ((div_le_iff₀ (by rw [div_one]; exact hδ)).1 hN) hT
  exact ⟨t, h⟩

end example18

end SevenAfterWrong

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
