module

public import MobilityMatters.Survey.Separation.Async.SevenNotFull

@[expose] public section

/-!
# `Rich` teams that are not `Full`: when the common height stays fixed (our revised program, seventh revision)

Hub task 7381, after task 7374.  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189), never about the printed program.  No survey row is booked.
`Full`: in each half two colours with six far followers each.  `Rich`: three each.

## Results (even `n`, admitted runs from a frame, `Rich` teams)

**The common height** (item 1).
* `fixed_of_one`: the reading is `Fixed` if at most one far follower of each half is neither on `Ξ` nor on its row.
* `not_fixed_of_two`: two such followers in one half can be too many (two colours, three far followers of one colour in this half).
* `tidy_or_wrong`: from every `OnRows` start, as long as it is open, at most one follower of each half is on its way (`Tidy`, so `Fixed`), or some
  follower has *Looked* before while its leader stood on a signal point of it with a wrong rank (`WrongLook`), and up to then the state was `Tidy`.
* `tidy_of_clear`, `fixed_of_clear`: no such *Look* happens if at the start some follower is at least `5/4` below `Ξ` and the leaders are `Clear`:
  each is on a quiet place, or at a height at which its half has no wrong signal point.  Then the height is `Fixed` as long as the start is open.

**The end of the start** (items 2 and 3), for these `Clear` starts only.
* `over_or_rests`: after `(2 n - 3) (2 N + 3) + (2 N + 3)` epochs from the frame the start is over or `Rests` holds from then on.
* `over_from_frame`: within `clearEpochs n N size` epochs from the frame the start is over.
* `Kept` (added for task 7390): the part of `Setting` that the counts of epochs use, with `SevenRowsNear.Reads` in place of `Clear`;
  `Kept.heights`, `Kept.view`, `Kept.close` are proved for it, and `Setting.kept` gives it.

## Why

A `Full` team keeps its height with four exceptions in a half, a `Rich` team with one.  A right call goes to a follower on `Ξ` only when all others
of its half are on `Ξ` or on their rows, and the nearer ones on their rows; so right calls never give two exceptions.  Only a wrong call can.  While
a follower is low, a leader without a good view keeps its height, and a leader with a good view goes through quiet points; so a wrong signal can come
only from the first place of a leader, and `Clear` excludes that.  In this state followers at their rows have targets at their rows, so one good view
of each leader after `Close` gives `Rests`, and `SevenNotFull.over_of_rests` ends it.  The count of good views is that of `SevenGoodViews.Stretch`,
which asks for `Rich` now, not `Full`.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| All statements named above | PROVED here, for our revised program |
| `Even` (even `n ≥ 5`, admitted run), `IsFrame`, `Rich` (so `n ≥ 18`) | hypotheses of the theorems about runs, by name |
| `h0` (`OnRows` start), `hOv` (open up to `T`) | hypotheses of `tidy_or_wrong`, `tidy_of_clear`, `fixed_of_clear`; `h0` of items 2 and 3 |
| `hlow` (a follower `5/4` below `Ξ` at the start), `hC` (`Clear`) | hypotheses of `tidy_of_clear`, `fixed_of_clear`, items 2 and 3 |
| `hH` (heights of the frame within `H`), `hN` (size of `N`), `hE`, `hT` (epochs) | hypotheses of items 2 and 3, by name |
| `Setting` | these hypotheses in one structure, for the lemmas in its namespace |
| `Kept` | a structure of hypotheses (open run, `Reads`, `Held`, a low follower) for the lemmas in its namespace; proved from `Setting` |
| `Fixed` for every `OnRows` start of a `Rich` team (item 1 in full) | OPEN: neither a proof nor a run that breaks it is given here |
| `over_or_rests`, `over_from_frame` for all `OnRows` starts of `Rich` teams | NOT STATED |
| Theorem 2 of the paper | NOT STATED here |

No search was run for this file.  `not_fixed_of_two` is about places, not about a run: that a run reaches such places is not proved.

## What still separates this from the row

* `Rich` teams, `OnRows` starts in which no follower is `5/4` below `Ξ`.  (Starts that are not `Clear` but have such a follower:
  proved in `SevenAfterWrong.lean`, hub task 7390.)
* Teams that are not `Rich`, in particular all even `n ≤ 16`.
* Odd `n`.
* Starts that are not `OnRows`.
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

namespace SevenRichRests

open Settle (Cells le_mix mix_le)
open SevenOver (WaitX part_fst part_snd Looking)
open SevenCalls (Even)
open SevenRowGroups (Fol Far Ex Rich colOf fol_iff on_col dist_inj half_pos part_zero)
open SevenRowCalm (AtRow Wrong)
open SevenHeightReach (Tame mix_near)
open SevenRowsNear

/-! ## How many exceptions a `Rich` team survives -/

section grid

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b Ξ : ℝ} {f g i : Fin n}

/-- **One exception in each half of a `Rich` team leaves the reading fixed** (`SevenRowsNear.fixed_of` has four, for `Full` teams). -/
theorem fixed_of_one (hn : 5 ≤ n) (hodd : ¬ Odd n) (hR : Rich e col) {C : Fin n → Prop}
    (hC : ∀ b, Base n b → ∀ f g, Own b (colOf e f) → Own b (colOf e g) → C f → C g → f = g)
    (hx : ∀ f, Far e col f → ¬ C f → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f) : Fixed e col Ξ x := by
  have two : ∀ b, Base n b → ∀ c, 3 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card →
      ∃ g g', g ≠ g' ∧ (Spot e col Ξ x b g ∧ col g = c) ∧ Spot e col Ξ x b g' ∧ col g' = c := fun b hb c h => by
    set F := Finset.univ.filter fun f => Ex e col b f ∧ col f = c with hFd
    set W := Finset.univ.filter fun f => Own b (colOf e f) ∧ C f with hWd
    have h3 : F.card ≤ (F \ W).card + W.card := Finset.card_le_card_sdiff_add_card
    have h4 : W.card ≤ 1 := Finset.card_le_one.2 fun f hf g hg =>
      hC b hb f g (Finset.mem_filter.1 hf).2.1 (Finset.mem_filter.1 hg).2.1 (Finset.mem_filter.1 hf).2.2 (Finset.mem_filter.1 hg).2.2
    have h5 : 1 < (F \ W).card := by omega
    have st : ∀ g ∈ F \ W, Spot e col Ξ x b g ∧ col g = c := fun g hg => by
      obtain ⟨a3, a4⟩ := Finset.mem_sdiff.1 hg
      obtain ⟨-, a5, a6⟩ := Finset.mem_filter.1 a3
      exact ⟨⟨a5, hx g a5.1 fun h => a4 (Finset.mem_filter.2 ⟨Finset.mem_univ _, a5.2, h⟩)⟩, a6⟩
    obtain ⟨g, hg, g', hg', hgg⟩ := Finset.one_lt_card.1 h5
    exact ⟨g, g', hgg, st g hg, st g' hg'⟩
  refine ⟨fun b hb i => ?_, fun i => ?_⟩
  · obtain ⟨c, c', hne, h1, h2⟩ := hR b hb
    have one : ∀ c, 3 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card → ∃ g, g ≠ i ∧ Spot e col Ξ x b g ∧ col g = c :=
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
    obtain ⟨c, c', hne, h1, h2⟩ := hR b hb
    obtain ⟨g₁, g₂, a3, ⟨a4, a5⟩, a6, a7⟩ := two b hb c h1
    obtain ⟨g₃, g₄, b3, ⟨b4, b5⟩, b6, b7⟩ := two b hb c' h2
    have ni : ∀ {g}, Spot e col Ξ x b g → g ≠ i := fun h h' => hbi (h' ▸ h.1.2)
    exact ⟨b, hb, g₁, g₂, g₃, g₄, ⟨ni a4, ni a6, ni b4, ni b6⟩, ⟨a3, b3⟩, ⟨a7.trans a5.symm, b7.trans b5.symm, by rw [a5, b5]; exact hne⟩,
      a4, a6, b4, b6⟩

/-- **Two exceptions can be too many**: in a team of two colours, if a half has only three far followers `f`, `g`, `i` of the colour `c`, and
neither `f` nor `g` is on `Ξ` or on its row, then the reading is not `Fixed`. -/
theorem not_fixed_of_two (hb : Base n b) {c c' : Fin m} (hcol : ∀ j, col j = c ∨ col j = c')
    (h3 : ∀ j, Ex e col b j → col j = c → j = f ∨ j = g ∨ j = i) (hf : (x f).2 ≠ Ξ ∧ (x f).2 ≠ rowOf col Ξ f)
    (hg : (x g).2 ≠ Ξ ∧ (x g).2 ≠ rowOf col Ξ g) : ¬ Fixed e col Ξ x := fun hA => by
  have no : ∀ j, j ≠ i → Spot e col Ξ x b j → col j ≠ c := fun j hj hs hc => by
    rcases h3 j hs.1 hc with rfl | rfl | h
    · exact hs.2.elim hf.1 hf.2
    · exact hs.2.elim hg.1 hg.2
    · exact hj h
  obtain ⟨j, j', ⟨n1, n2⟩, hne, h1, h2⟩ := hA.each b hb i
  exact hne (((hcol j).resolve_left (no j n1 h1)).trans ((hcol j').resolve_left (no j' n2 h2)).symm)

end grid

/-! ## The state with one follower of each half on its way -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ : ℝ}
  {f g : Fin w.1.n} {s t T : ℕ}

/-- **At most one follower of each half is on its way**, all ways are `Tame`, and while the one on its way is still on `Ξ` the nearer ones are
at their rows.  This is `SevenRowsNear.Late` without exceptions, and it does not ask for a low follower. -/
structure Tidy (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (t : ℕ) : Prop where
  held : Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)
  tame : ∀ f, Fol e f → Tame e w.1.col Ξ f (placesAt r α c t f).2 (aimsAt r α c t f).2
  one : ∀ b f g, Base w.1.n b → (Fol e f ∧ Own b (colOf e f)) → (Fol e g ∧ Own b (colOf e g)) →
    SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f → SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) g → f = g
  near : ∀ b f g, Base w.1.n b → (Fol e f ∧ Own b (colOf e f)) → (Fol e g ∧ Own b (colOf e g)) →
    SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f → (placesAt r α c t f).2 = Ξ →
    |colOf e g - b| < |colOf e f - b| → AtRow e w.1.col Ξ (placesAt r α c t) g

theorem Tidy.fixed (D : Even r α c e) (hR : Rich e w.1.col) (L : Tidy r α c e Ξ t) : Fixed e w.1.col Ξ (placesAt r α c t) := by
  refine fixed_of_one D.n5 D.even hR (C := fun f => Fol e f ∧ SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f)
    (fun b hb f g hf hg h1 h2 => L.one b f g hb ⟨h1.1, hf⟩ ⟨h2.1, hg⟩ h1.2 h2.2) fun f hf hC => ?_
  by_cases h1 : (placesAt r α c t f).2 = Ξ ∧ (aimsAt r α c t f).2 = Ξ
  · exact .inl h1.1
  · by_cases h2 : AtRow e w.1.col Ξ (placesAt r α c t) f
    · exact .inr (h2.2 hf)
    · exact absurd ⟨hf.1, h1, h2⟩ hC

/-- An idle `OnRows` start is `Tidy`. -/
theorem Tidy.init (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (ha : aimsAt r α c 0 = placesAt r α c 0) : Tidy r α c e Ξ 0 := by
  refine ⟨fun f hf => by rw [ha]; exact ⟨h0.span f hf, h0.span f hf, .inl le_rfl⟩, fun f _ => by rw [ha]; exact .inr (.inl rfl),
    fun b f g hb hf hg mf mg => ?_, fun b f g _ _ _ mf h _ => absurd ⟨h, by rw [ha]; exact h⟩ mf.1⟩
  obtain ⟨g₀, h⟩ := h0.most b hb
  have key : ∀ f, Fol e f ∧ Own b (colOf e f) → SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c 0) (aimsAt r α c 0) f → f = g₀ := fun f hf mf => by
    by_contra hne
    exact (h f hf.1 hf.2 hne).elim (fun h => mf.1 ⟨h, by rw [ha]; exact h⟩) mf.2
  exact (key f hf mf).trans (key g hg mg).symm

/-- One event of a follower under a fixed reading: `SevenRowsNear.foll_event`, which also says that the second case is a *Look*. -/
theorem foll_event' (D : Even r α c e) (hA : Fixed e w.1.col Ξ (placesAt r α c t)) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) (hf : Fol e f) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 + β * ((aimsAt r α c t f).2 - (placesAt r α c t f).2) ∧
      (aimsAt r α c (t + 1) f).2 = (aimsAt r α c t f).2) ∨
    (Looking r α c t f ∧ (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 ∧ ∃ β Z, 0 ≤ β ∧ β ≤ 1 ∧
      (aimsAt r α c (t + 1) f).2 = (placesAt r α c t f).2 + β * (Z - (placesAt r α c t f).2) ∧
      (Z = (placesAt r α c t f).2 ∨ SevenRowsNear.Down e w.1.col Ξ (placesAt r α c t) f Z ∨ SevenRowsNear.Beside e w.1.col Ξ (placesAt r α c t) f Z)) := by
  rcases D.event t f with ⟨β, b0, b1, e1, e2⟩ | hL
  · exact .inl ⟨β, b0, b1, by rw [e1, part_snd], by rw [e2]⟩
  · obtain ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩ := id hL
    exact .inr ⟨hL, by rw [e1], β, _, b0, b1, by rw [hz, part_snd], foll_call D.n5 D.even (D.cells t) hA hf hW hQ hd⟩

/-- At the time `t` some follower *Looks* while its leader stands on a signal point for it with a wrong rank. -/
def WrongLook (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (t : ℕ) : Prop :=
  ∃ f b l, Fol e f ∧ Looking r α c t f ∧ Leads (placesAt r α c t) b l ∧ Wrong e w.1.col b Ξ f (placesAt r α c t l)

/-- **One event keeps the state**, in a `Rich` team, if it is no *Look* at a wrong signal. -/
theorem Tidy.next (D : Even r α c e) (hR : Rich e w.1.col) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) (L : Tidy r α c e Ξ t)
    (hno : ¬ WrongLook r α c e Ξ t) : Tidy r α c e Ξ (t + 1) := by
  have hA := L.fixed D hR
  have step : ∀ f, Fol e f → Tame e w.1.col Ξ f (placesAt r α c (t + 1) f).2 (aimsAt r α c (t + 1) f).2 ∧
      (AtRow e w.1.col Ξ (placesAt r α c t) f → AtRow e w.1.col Ξ (placesAt r α c (t + 1)) f) ∧
      ((placesAt r α c (t + 1) f).2 = Ξ → (placesAt r α c t f).2 = Ξ) ∧
      (SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) f → SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f ∨
        ((placesAt r α c t f).2 = Ξ ∧ ∀ b, Base w.1.n b → Own b (colOf e f) → ∀ g, Fol e g → g ≠ f → Own b (colOf e g) →
          ((placesAt r α c t g).2 = Ξ ∨ (placesAt r α c t g).2 = rowOf w.1.col Ξ g) ∧
          (|colOf e g - b| < |colOf e f - b| → (placesAt r α c t g).2 = rowOf w.1.col Ξ g))) := fun f hf => by
    have ht := L.tame f hf
    have hev := foll_event' D hA hW hf
    have a2 : AtRow e w.1.col Ξ (placesAt r α c t) f → AtRow e w.1.col Ξ (placesAt r α c (t + 1)) f := fun h => by
      rcases hev with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
      · exact AtRow.move h (ht.at_row h) b0 b1 e1
      · unfold AtRow; rw [e1]; exact h
    refine ⟨?_, a2, fun h => ?_, fun hM => ?_⟩
    · rcases hev with ⟨β, b0, b1, e1, e2⟩ | ⟨hL, e1, β, Z, b0, b1, e2, hZ⟩
      · rw [e1, e2]; exact ht.move b0 b1
      · rw [e1, e2]
        exact SevenRowsNear.tame_look hf (SevenRowsNear.dest_of hZ) (fun b l hl hw => hno ⟨f, b, l, hf, hL, hl, hw⟩) b0 b1
    · rcases hev with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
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
  have new : ∀ b f g, Base w.1.n b → (Fol e f ∧ Own b (colOf e f)) → (Fol e g ∧ Own b (colOf e g)) →
      SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) f → ¬ SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f →
      SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) g → f = g := fun b f g hb ⟨f1, f2⟩ ⟨g1, g2⟩ hf hf0 hg => by
    by_contra hfg
    obtain ⟨p1, p2⟩ := ((step f f1).2.2.2 hf).resolve_left hf0
    obtain ⟨q1, q2⟩ := p2 b hb f2 g g1 (Ne.symm hfg) g2
    have nr : (placesAt r α c t g).2 ≠ rowOf w.1.col Ξ g := fun h => hg.2 ((step g g1).2.1 (at_row h))
    have hlt : |colOf e f - b| < |colOf e g - b| := by
      rcases lt_trichotomy |colOf e f - b| |colOf e g - b| with h | h | h
      · exact h
      · exact absurd (dist_inj D.n5 D.even hb h) hfg
      · exact absurd (q2 h) nr
    rcases (step g g1).2.2.2 hg with h | ⟨-, h⟩
    · have := AtRow.low (L.near b g f hb ⟨g1, g2⟩ ⟨f1, f2⟩ h (q1.resolve_right nr) hlt)
      linarith
    · have := (h b hb g2 f f1 hfg f2).2 hlt
      have := row_low (col := w.1.col) (Ξ := Ξ) f
      linarith
  refine ⟨L.held.next D hA hW, fun f hf => (step f hf).1, fun b f g hb hf hg mf mg => ?_, fun b f g hb hf hg mf hΞ hlt => ?_⟩
  · by_cases hf0 : SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f
    · by_cases hg0 : SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) g
      · exact L.one b f g hb hf hg hf0 hg0
      · exact (new b g f hb hg hf mg hg0 mf).symm
    · exact new b f g hb hf hg mf hf0 mg
  · refine (step g hg.1).2.1 ?_
    rcases (step f hf.1).2.2.2 mf with h | ⟨-, h⟩
    · exact L.near b f g hb hf hg h ((step f hf.1).2.2.1 hΞ) hlt
    · exact at_row ((h b hb hf.2 g hg.1 (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt) hg.2).2 hlt)

/-- **Item (1), what can break the common height.**  `Rich` teams, even `n`, an `OnRows` start: as long as the start is open the state is
`Tidy`, or some follower has *Looked* before at a wrong signal, and up to the first such *Look* the state was `Tidy`. -/
theorem tidy_or_wrong (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) : ∀ t ≤ T,
    Tidy r α c e Ξ t ∨ ∃ u < t, WrongLook r α c e Ξ u ∧ ∀ v ≤ u, Tidy r α c e Ξ v := by
  have key : ∀ t ≤ T, (∀ v ≤ t, Tidy r α c e Ξ v) ∨ ∃ u < t, WrongLook r α c e Ξ u ∧ ∀ v ≤ u, Tidy r α c e Ξ v := by
    intro t
    induction t with
    | zero => exact fun _ => .inl fun v hv => by rw [Nat.le_zero.1 hv]; exact Tidy.init h0 (aims_start D)
    | succ t ih =>
      intro ht
      rcases ih (by omega) with h | ⟨u, hu, h⟩
      swap
      · exact .inr ⟨u, by omega, h⟩
      by_cases hw : WrongLook r α c e Ξ t
      · exact .inr ⟨t, by omega, hw, h⟩
      · refine .inl fun v hv => ?_
        rcases Nat.lt_or_ge v (t + 1) with h1 | h1
        · exact h v (by omega)
        · rw [show v = t + 1 by omega]
          exact (h t le_rfl).next D hR (SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv (by omega : t ≤ T)) hw
  exact fun t ht => (key t ht).imp_left fun h => h t le_rfl

/-! ## Starts from which no wrong signal is seen -/

/-- **Leaders clear of wrong signals at the start**: each stands on a quiet place, or at a height at which its half has no wrong signal point. -/
def Clear (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) : Prop :=
  ∀ b l, Leads (placesAt r α c 0) b l → SevenRowGroups.Quiet e w.1.col b Ξ (placesAt r α c 0 l) ∨
    ∀ f p, Wrong e w.1.col b Ξ f p → p.2 ≠ (placesAt r α c 0 l).2

/-- All points of the way of a leader are quiet, or at its height at the start, and there no point is wrong. -/
def Ways (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (t : ℕ) : Prop :=
  ∀ b l, Leads (placesAt r α c t) b l → ∀ β, 0 ≤ β → β ≤ 1 →
    SevenRowGroups.Quiet e w.1.col b Ξ (partWay (placesAt r α c t l) (aimsAt r α c t l) β) ∨
      ((∀ f p, Wrong e w.1.col b Ξ f p → p.2 ≠ (placesAt r α c 0 l).2) ∧
        (partWay (placesAt r α c t l) (aimsAt r α c t l) β).2 = (placesAt r α c 0 l).2)

theorem Ways.no_wrong (D : Even r α c e) (h : Ways r α c e Ξ t) : ¬ WrongLook r α c e Ξ t := by
  rintro ⟨f, b, l, -, -, hl, hw⟩
  have h1 := h b l hl 0 le_rfl zero_le_one
  rw [part_zero] at h1
  rcases h1 with h1 | ⟨h1, h2⟩
  · exact hw.loud D.n5 D.even hl.1 h1
  · exact h1 f _ hw h2

/-- One event keeps the ways, while a follower is low. -/
theorem Ways.next (D : Even r α c e) (hA : Fixed e w.1.col Ξ (placesAt r α c t))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c t f).2 ≤ Ξ - 5 / 4) (h : Ways r α c e Ξ t) : Ways r α c e Ξ (t + 1) := by
  intro b l hl γ g0 g1
  have hlt := D.lead t hl
  have w0 := h b l hlt
  rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, hT⟩
  · have hp : partWay (partWay (placesAt r α c t l) (aimsAt r α c t l) β) (aimsAt r α c t l) γ =
        partWay (placesAt r α c t l) (aimsAt r α c t l) (β + γ * (1 - β)) :=
      Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)
    rw [e1, e2, hp]
    exact w0 _ (by nlinarith) (by nlinarith)
  · rw [e1]
    by_cases hq : SevenRowGroups.Quiet e w.1.col b Ξ (partWay (placesAt r α c t l) (aimsAt r α c (t + 1) l) γ)
    · exact .inl hq
    right
    rcases fixed_low D.n5 D.even (D.cells t) hA hlt hlow hQ hd with h1 | ⟨h1, h2⟩
    · exact absurd (h1.toward hT γ g0 g1) hq
    · have h3 := w0 0 le_rfl zero_le_one
      rw [part_zero] at h3
      obtain ⟨h4, h5⟩ := h3.resolve_left h1
      refine ⟨h4, ?_⟩
      obtain ⟨β, -, -, hz, -⟩ := hT
      rw [← h5, hz]
      simp only [part_snd, h2]
      ring

/-- **Item (1), starts whose common height stays fixed.**  `Rich` teams, even `n`, an `OnRows` start with a follower at least `5/4` below `Ξ` and
with leaders that are `Clear`: as long as the start is open, the state is `Tidy` and no leader is on its way through a wrong signal. -/
theorem tidy_of_clear (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4) (hC : Clear r α c e Ξ) : ∀ t ≤ T,
    Tidy r α c e Ξ t ∧ Ways r α c e Ξ t ∧ ∃ f, Fol e f ∧ (placesAt r α c t f).2 ≤ Ξ - 5 / 4 := by
  intro t
  induction t with
  | zero =>
    refine fun _ => ⟨Tidy.init h0 (aims_start D), fun b l hl β _ _ => ?_, hlow⟩
    have hz : partWay (placesAt r α c 0 l) (aimsAt r α c 0 l) β = placesAt r α c 0 l := by
      rw [aims_start D]; exact Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)
    rw [hz]
    exact (hC b l hl).imp_right fun h => ⟨h, rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨L, W, f, hf, hlo⟩ := ih (by omega)
    have hW := SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv (by omega : t ≤ T)
    have hA := L.fixed D hR
    refine ⟨L.next D hR hW (W.no_wrong D), W.next D hA ⟨f, hf, hlo⟩, f, hf, ?_⟩
    rcases foll_event D hA hW hf with ⟨β, b0, b1, e1, -⟩ | ⟨e1, -⟩
    · rw [e1]
      exact mix_le b0 b1 hlo ((L.held f hf).2.2.elim (fun h => h.trans hlo) id)
    · rw [e1]; exact hlo

/-- **The common height of a `Rich` team stays fixed** from such a start. -/
theorem fixed_of_clear (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4) (hC : Clear r α c e Ξ) (ht : t ≤ T) :
    Fixed e w.1.col Ξ (placesAt r α c t) := (tidy_of_clear D hFr hR hOv h0 hlow hC t ht).1.fixed D hR

/-! ## Items (2) and (3) from such a start -/

/-- **A run whose reading is kept**: a `Rich` team of even size, an admitted run from a frame, open up to `T`; all that time every view reads `Ξ`
(`SevenRowsNear.Reads`), the followers are between the lowest row and `Ξ` (`Held`), and some follower is `5/4` below `Ξ`; all heights of the frame
are within `H` of each other. -/
structure Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ H : ℝ) (T : ℕ) : Prop where
  even : Even r α c e
  frame : IsFrame w.1.n α c (Finset.univ.image w.1.start)
  rich : Rich e w.1.col
  opened : ∀ t ≤ T, ¬ Over r α c t
  reads : ∀ t ≤ T, Reads e w.1.col Ξ (placesAt r α c t)
  held : ∀ t ≤ T, Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)
  low : ∀ t ≤ T, ∃ f, Fol e f ∧ (placesAt r α c t f).2 ≤ Ξ - 5 / 4
  spread : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H

namespace Kept

variable {H b : ℝ} {l : Fin w.1.n} {N : ℕ} (G : Kept r α c e Ξ H T)

include G

theorem sub {T' : ℕ} (h : T' ≤ T) : Kept r α c e Ξ H T' :=
  ⟨G.even, G.frame, G.rich, fun t ht => G.opened t (ht.trans h), fun t ht => G.reads t (ht.trans h), fun t ht => G.held t (ht.trans h),
    fun t ht => G.low t (ht.trans h), G.spread⟩

theorem noWait (ht : t ≤ T) : ¬ ∃ h, WaitX (placesAt r α c t) h :=
  SevenRowGroups.no_wait G.even.pos G.even.adm G.even.n5 G.even.two G.frame G.opened ht

theorem noHome (ht : t ≤ T) : ¬ ∃ X, SevenOver.HomeX (placesAt r α c t) X := by
  rintro ⟨X, h⟩
  obtain ⟨f, hf, h1⟩ := G.low t ht
  have h2 := (G.reads t ht).home h
  have h3 : (placesAt r α c t f).2 = X := h.1 f ((fol_iff G.even.n5 (G.even.cells t)).1 hf)
  linarith

/-- The heights of the leaders, places and targets: `SevenRowsNear.lead_heights` for such a run. -/
theorem heights (ht : t ≤ T) (hl : Leads (placesAt r α c t) b l) :
    |(placesAt r α c t l).2 - Ξ| ≤ H + 3 * (palette w.1.col).card + 3 ∧ |(aimsAt r α c t l).2 - Ξ| ≤ H + 3 * (palette w.1.col).card + 3 := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (G.spread l l)
  obtain ⟨f₀, hf₀, -⟩ := G.low 0 (Nat.zero_le _)
  have st : ∀ u, 0 ≤ u → u ≤ T → ∀ f, Fol e f → Ξ - (palette w.1.col).card - 1 - H ≤ (placesAt r α c u f).2 ∧ (placesAt r α c u f).2 ≤ Ξ + H :=
    fun u _ hu f hf => by
      have h1 := (G.held u hu f hf).1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have z : ∀ b l, Leads (placesAt r α c 0) b l →
      (Ξ - (palette w.1.col).card - 1 - H - 2 * (palette w.1.col).card - 2 ≤ (placesAt r α c 0 l).2 ∧
        (placesAt r α c 0 l).2 ≤ Ξ + H + (palette w.1.col).card + 1 / 2) ∧
      Ξ - (palette w.1.col).card - 1 - H - 2 * (palette w.1.col).card - 2 ≤ (aimsAt r α c 0 l).2 ∧
        (aimsAt r α c 0 l).2 ≤ Ξ + H + (palette w.1.col).card + 1 / 2 := fun _ l _ => by
    have h2 := abs_le.1 (G.spread l f₀)
    have h3 := (G.held 0 (Nat.zero_le _) f₀ hf₀).1
    rw [aims_start G.even]
    exact ⟨⟨by linarith [h2.1, h3.1], by linarith [h2.2, h3.2]⟩, by linarith [h2.1, h3.1], by linarith [h2.2, h3.2]⟩
  have key : (Ξ - (palette w.1.col).card - 1 - H - 2 * (palette w.1.col).card - 2 ≤ (placesAt r α c t l).2 ∧
        (placesAt r α c t l).2 ≤ Ξ + H + (palette w.1.col).card + 1 / 2) ∧
      Ξ - (palette w.1.col).card - 1 - H - 2 * (palette w.1.col).card - 2 ≤ (aimsAt r α c t l).2 ∧
        (aimsAt r α c t l).2 ≤ Ξ + H + (palette w.1.col).card + 1 / 2 :=
    SevenNotFull.lead_band G.even (s := 0) (T := T) (lo := Ξ - (palette w.1.col).card - 1 - H) (hi := Ξ + H) st z t (Nat.zero_le t) ht b l hl
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := key
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **A good view of each leader in every `2 N + 3` epochs.** -/
theorem view (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (N + (N + 2) + 1) s T) (hl : Leads (placesAt r α c s) b l) :
    ∃ t, s ≤ t ∧ t < T ∧ r.Looks t l ∧ SevenMixed.Snd w.1.col (placesAt r α c t) l := by
  have D := G.even
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (G.spread l l)
  obtain ⟨f₀, hf₀, -⟩ := G.low 0 (Nat.zero_le _)
  have band : ∀ t ≤ T, ∀ f, Fol e f → Ξ - (palette w.1.col).card - 1 ≤ (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 ≤ Ξ :=
    fun t ht f hf => (G.held t ht f hf).1
  have near : ∀ t, s ≤ t → t ≤ T → ∀ i,
      |(placesAt r α c t i).2 - (Ξ - (palette w.1.col).card - 1)| ≤ H + 4 * (palette w.1.col).card + 4 := fun t _ t2 i => by
    rcases SevenSpan.lead_or (placesAt r α c t) i with hi | ⟨β, hi⟩
    · obtain ⟨a1, a2⟩ := band t t2 i ((fol_iff D.n5 (D.cells t)).2 hi)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have h2 := abs_le.1 (G.heights t2 hi).1
      exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  rcases SevenRowsReach.look_or_over D G.frame ⟨f₀, hf₀⟩
    (fun t _ t2 f hf => ⟨(band t t2 f hf).1, by linarith [(band t t2 f hf).2]⟩) near hN hE hl with ⟨t, h1, h2⟩ | ⟨t, -, t2, h⟩ | h
  · exact absurd h2 (G.opened t h1)
  · exact absurd h (G.noHome t2)
  · exact h

/-- **The followers reach the rows** within `(2 n - 3) (2 N + 3)` epochs from the frame, as long as the start is open. -/
theorem close (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween ((2 * w.1.n - 3) * (N + (N + 2) + 1)) 0 T) : ∃ t ≤ T, SevenRowGroups.Close e w.1.col Ξ (placesAt r α c t) := by
  by_contra hno
  have D := G.even
  have hK : ∀ t ≤ T, ¬ SevenRowGroups.Close e w.1.col Ξ (placesAt r α c t) := fun t h h' => hno ⟨t, h, h'⟩
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells 0)
  obtain ⟨b', l', DD⟩ := SevenCalledBack.duo_of D hl
  have st : ∀ {b l}, Leads (placesAt r α c 0) b l → ∀ s' T', T' ≤ T → SevenGoodViews.Stretch r α c e Ξ b l s' T' := fun {b l} hl s' T' h2 =>
    ⟨D, G.rich, fun t ht => G.reads t (ht.trans h2), fun t ht => G.noWait (ht.trans h2), fun t ht => hK t (ht.trans h2),
      fun t _ a2 => G.noHome (a2.trans h2), fun t => D.lead t hl⟩
  obtain ⟨τ, t0, t1, t2⟩ := SevenGoodViews.blocks _ hE
  have step : ∀ j < 2 * w.1.n - 3, τ j ≤ τ (j + 1) := fun j hj => epochs_le (t1 j hj)
  have mono : ∀ i j, i ≤ j → j ≤ 2 * w.1.n - 3 → τ i ≤ τ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (step j (by omega))
  have count : ∀ {b l}, Leads (placesAt r α c 0) b l →
      ((Finset.range (2 * w.1.n - 3)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t l).card + 2 ≤ w.1.n :=
    fun {b l} hl => by
      refine (st hl 0 T le_rfl).bad_blocks (M := 2 * w.1.n - 3) (τ := τ) (Nat.zero_le _) step t2
        (fun j hj => ?_) fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩
      obtain ⟨t, a1, a2, a3, a4⟩ := (G.sub ((mono (j + 1) _ hj le_rfl).trans t2)).view hN (t1 j hj) (D.lead _ hl)
      exact ⟨t, a1, a2, a3, a4⟩
  have c1 := count hl
  have c2 := count (DD.lead 0)
  have hN2 : 2 ≤ N := by
    have hρ : 0 < δ / α := DD.step_pos
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have hH0 : 0 ≤ H := (abs_nonneg _).trans (G.spread l l)
    have : (2 : ℝ) ≤ N := by
      by_contra h
      have := mul_lt_mul_of_pos_right (not_le.1 h) hρ
      linarith
    exact_mod_cast this
  have hsub : Finset.range (2 * w.1.n - 3) ⊆
      ((Finset.range (2 * w.1.n - 3)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t l) ∪
      ((Finset.range (2 * w.1.n - 3)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t l') := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    by_contra hcon
    rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hcon
    have hT : τ (j + 1) ≤ T := (mono (j + 1) _ hj' le_rfl).trans t2
    refine G.opened _ hT (.inl (SevenGoodForever.good_clean DD.symm (st hl _ _ hT) (st (DD.lead 0) _ _ hT) (fun t a1 a2 β i hi hk => ?_)
      (epochs_fewer (t1 j hj') (by omega))))
    by_contra hS
    rcases DD.third hi with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hcon.2 ⟨hj, t, a1, a2, hk, hS⟩
    · exact hcon.1 ⟨hj, t, a1, a2, hk, hS⟩
  have h4 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at h4
  have := D.n5
  omega

end Kept

/-- **The setting**: a `Rich` team of even size, an admitted run from a frame, open up to `T`; an `OnRows` start with a follower at least `5/4`
below `Ξ` and `Clear` leaders; all heights of the frame are within `H` of each other. -/
structure Setting (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ H : ℝ) (T : ℕ) : Prop where
  even : Even r α c e
  frame : IsFrame w.1.n α c (Finset.univ.image w.1.start)
  rich : Rich e w.1.col
  opened : ∀ t ≤ T, ¬ Over r α c t
  rows : OnRows e w.1.col Ξ (placesAt r α c 0)
  low : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4
  clear : Clear r α c e Ξ
  spread : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H

namespace Setting

variable {H b : ℝ} {l : Fin w.1.n} {N : ℕ} (G : Setting r α c e Ξ H T)

include G

theorem sub {T' : ℕ} (h : T' ≤ T) : Setting r α c e Ξ H T' :=
  ⟨G.even, G.frame, G.rich, fun t ht => G.opened t (ht.trans h), G.rows, G.low, G.clear, G.spread⟩

theorem state (ht : t ≤ T) : Tidy r α c e Ξ t ∧ Ways r α c e Ξ t ∧ ∃ f, Fol e f ∧ (placesAt r α c t f).2 ≤ Ξ - 5 / 4 :=
  tidy_of_clear G.even G.frame G.rich G.opened G.rows G.low G.clear t ht

theorem fix (ht : t ≤ T) : Fixed e w.1.col Ξ (placesAt r α c t) := (G.state ht).1.fixed G.even G.rich

/-- In this setting the reading is kept. -/
theorem kept : Kept r α c e Ξ H T :=
  ⟨G.even, G.frame, G.rich, G.opened, fun t ht => (G.fix ht).reads G.even.n5 (G.even.cells t), fun _ ht => (G.state ht).1.held,
    fun _ ht => (G.state ht).2.2, G.spread⟩

theorem noWait (ht : t ≤ T) : ¬ ∃ h, WaitX (placesAt r α c t) h := G.kept.noWait ht

theorem noHome (ht : t ≤ T) : ¬ ∃ X, SevenOver.HomeX (placesAt r α c t) X := G.kept.noHome ht

/-- `Kept.heights`. -/
theorem heights (ht : t ≤ T) (hl : Leads (placesAt r α c t) b l) :
    |(placesAt r α c t l).2 - Ξ| ≤ H + 3 * (palette w.1.col).card + 3 ∧ |(aimsAt r α c t l).2 - Ξ| ≤ H + 3 * (palette w.1.col).card + 3 := G.kept.heights ht hl

/-- `Kept.view`. -/
theorem view (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (N + (N + 2) + 1) s T) (hl : Leads (placesAt r α c s) b l) :
    ∃ t, s ≤ t ∧ t < T ∧ r.Looks t l ∧ SevenMixed.Snd w.1.col (placesAt r α c t) l := G.kept.view hN hE hl

/-- `Kept.close`. -/
theorem close (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween ((2 * w.1.n - 3) * (N + (N + 2) + 1)) 0 T) : ∃ t ≤ T, SevenRowGroups.Close e w.1.col Ξ (placesAt r α c t) :=
  G.kept.close hN hE

/-- **Followers near the rows stay near them**, and their targets are near them too. -/
theorem close_on (hK : SevenRowGroups.Close e w.1.col Ξ (placesAt r α c s)) : ∀ t, s ≤ t → t ≤ T →
    SevenRowGroups.Close e w.1.col Ξ (placesAt r α c t) ∧ SevenRowGroups.Close e w.1.col Ξ (aimsAt r α c t) := by
  have key : ∀ t, s ≤ t → t ≤ T → ∀ f, Fol e f → AtRow e w.1.col Ξ (placesAt r α c t) f := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ f hf => ⟨hK.near f hf, hK.far f⟩
    | succ t _ ih =>
      intro h1 f hf
      have h := ih (by omega) f hf
      have h2 : t ≤ T := by omega
      rcases foll_event' G.even (G.fix h2) (G.noWait h2) hf with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
      · exact AtRow.move h (((G.state h2).1.tame f hf).at_row h) b0 b1 e1
      · unfold AtRow; rw [e1]; exact h
  refine fun t h1 h2 => ⟨⟨fun f hf => (key t h1 h2 f hf).1, fun f hf => (key t h1 h2 f hf.1).2 hf⟩, ?_⟩
  have aim : ∀ f, Fol e f → AtRow e w.1.col Ξ (aimsAt r α c t) f := fun f hf => ((G.state h2).1.tame f hf).at_row (key t h1 h2 f hf)
  exact ⟨fun f hf => (aim f hf).1, fun f hf => (aim f hf.1).2 hf⟩

/-- **`Rests` holds `2 N + 3` epochs after the rows are reached**, and lasts as long as the start is open. -/
theorem rests (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) {T₁ : ℕ}
    (hK : SevenRowGroups.Close e w.1.col Ξ (placesAt r α c s)) (hE : r.EpochsBetween (N + (N + 2) + 1) s T₁) (hT : T₁ ≤ T) :
    ∀ t, T₁ ≤ t → t ≤ T → SevenRowGroups.Rests r α c e Ξ t := by
  have hs := epochs_le hE
  refine SevenRowGroups.rests_on G.even G.frame G.rich G.opened (SevenRowGroups.rests_of_looks G.even G.frame G.rich (s₀ := s) G.opened hT
    (fun t h1 h2 => (G.close_on hK t h1 (h2.trans hT)).1) (G.close_on hK T₁ hs hT).2 hs fun b l hl => ?_)
  obtain ⟨u, u0, u1, u2, u3⟩ := (G.sub hT).view hN hE (G.even.lead s hl)
  exact ⟨u, u0, u1, SevenGoodForever.looking G.even u2, SevenMixed.Duo.sees_iff.2 (.inr u3)⟩

end Setting

/-- **Item (2) for these starts.**  Even `n`, a `Rich` team, an admitted run from a frame, an `OnRows` start with a follower at least `5/4` below
`Ξ` and `Clear` leaders.  With `(2 n - 3) (2 N + 3) + (2 N + 3)` epochs from the frame up to `T₁`: the start is over at some time up to `T`, or
`Rests` holds from `T₁` on up to `T`. -/
theorem over_or_rests {H : ℝ} {N T₁ : ℕ} (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4) (hC : Clear r α c e Ξ)
    (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween ((2 * w.1.n - 3) * (N + (N + 2) + 1) + (N + (N + 2) + 1)) 0 T₁) (hT : T₁ ≤ T) :
    (∃ t ≤ T, Over r α c t) ∨ ∀ t, T₁ ≤ t → t ≤ T → SevenRowGroups.Rests r α c e Ξ t := by
  by_cases hO : ∃ t ≤ T, Over r α c t
  · exact .inl hO
  have G : Setting r α c e Ξ H T := ⟨D, hFr, hR, fun t h h' => hO ⟨t, h, h'⟩, h0, hlow, hC, hH⟩
  obtain ⟨m, E₁, E₂⟩ := epochs_add _ hE
  obtain ⟨s, h1, h2⟩ := (G.sub ((epochs_le E₂).trans hT)).close hN E₁
  exact .inr (G.rests hN h2 (epochs_earlier h1 E₂) hT)

/-- The epochs from the frame for these starts. -/
def clearEpochs (n N S : ℕ) : ℕ := ((2 * n - 3) * (N + (N + 2) + 1) + (N + (N + 2) + 1)) + SevenRestsShared.allEpochs n N S

/-- **Item (3) for these starts**: within `clearEpochs n N size` epochs from the frame the start of our revised program is over. -/
theorem over_from_frame {H : ℝ} {N : ℕ} (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4) (hC : Clear r α c e Ξ)
    (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (clearEpochs w.1.n N (SevenStartEnds.size δ w.1)) 0 T) : ∃ t ≤ T, Over r α c t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  by_contra hO
  have G : Setting r α c e Ξ H T := ⟨D, hFr, hR, fun t h h' => hO ⟨t, h, h'⟩, h0, hlow, hC, hH⟩
  obtain ⟨m, E₁, E₂⟩ := epochs_add _ hE
  have hm := epochs_le E₂
  rcases over_or_rests D hFr hR h0 hlow hC hH (by linarith) E₁ hm with h | h
  · exact hO h
  · exact hO (SevenNotFull.over_of_rests D hFr hR (R₀ := H + 3 * (palette w.1.col).card + 3) (fun b l hl => G.heights hm hl) (by linarith)
      (h m le_rfl hm) E₂)

end runs

end SevenRichRests

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
