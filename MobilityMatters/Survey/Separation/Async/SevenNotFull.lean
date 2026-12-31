module

public import MobilityMatters.Survey.Separation.Async.SevenRestsShared
public import MobilityMatters.Survey.Separation.Async.SevenRiseEven
public import MobilityMatters.Survey.Separation.Async.SevenDrift

@[expose] public section

/-!
# Even teams that are not `Full` (our revised program, seventh revision)

Hub task 7374, after task 7371.  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189), never about the printed program.  No survey row is booked.
The chain of `SevenRestsShared.over_from_frame` treats even teams that are `Full`: in each half two colours with six far followers each.

## Results (even `n`, admitted runs from a frame)

**Which teams are not `Full`** (item 1).
* `full_thirty`: a `Full` team has at least `30` robots, so no even team with `n ≤ 28` is `Full`.  `rich_eighteen`: a `Rich` team has at least `18`.
* `not_full_world`: for every `n ≥ 4` the model has a team with two colours that is not `Full`, whatever its columns are: one colour on two robots
  only.  So the row, which speaks of every coloured team, needs teams that are not `Full` for every even `n`, not only for small `n`.
* `rich_not_full`: some colouring of `22` columns is `Rich` and not `Full`.

**A good view or the end** (item 2).  A view of a leader is good if the places are sound for some own colour (`SevenMixed.Snd`).
* `view_or_over_wide`: in **every even team**, from any time `s`: if all heights stay within `R` of some `V`, then within `wideEpochs N M` epochs the
  start is over, or there is a homecoming, or the given leader has a good view.  No `Full`, no `Rich`, no `OnRows`, no common height.
* `view_or_over_floor`: from the frame it is enough that no target of a follower is more than `F` below the frame.
* `view_or_over_or_turns`: **no hypothesis on the run**: the same three cases, or every follower got `k` new targets below its place.
  These `k` lowerings are counted from time `0`, not from `s`.
* `view_or_over_of_lowWide`: the three cases from the open statement `SevenDrift.LowWide`.

**`Rests` ends** (item 4, first half).
* `over_of_rests`: `SevenRestsShared.over_of_rests` for `Varied` teams (weaker than `Rich`), without `OnRows`.  Instead of the frame, `R₀` bounds the heights of the
  leaders at the time with `Rests`.  The number of epochs is the same, `allEpochs n N size`.

## Why

`Full` is used in the chain to fix the common height that the leaders read.  `view_or_over_wide` does not need this height.  Without a good view
a leader goes only down and outwards.  The new target of a follower needs a leader that is not outside and less than `κ + 1` below all
followers (`Lets`, `foll_lets`).  In a block of `N + 5` epochs there are two cases.  The leader comes nearer by `d` to the places where `Lets`
fails for good; this happens at most `M` times.  Or it sinks by less than `d`; then every *Look* puts it `2 κ + 2` below all followers, and
`Lets` fails in the whole middle of the block (`dark_of_slow`).  When `Lets` fails the followers rest, both leaders go down, and the start is over
(`over_of_dark`).  In `Rests` the followers are on the heights from `Ξ - κ - 1` to `Ξ`, so the leaders are bounded too (`lead_band`).

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| All statements named above | PROVED here, for our revised program |
| Even `n ≥ 5`, so `n ≥ 6` (`n = 4` is not covered by this file; teams of at most four robots are PROVED by `RevisedSeven.p6_small` (`P6_small`)), and an admitted run (`Even`), `IsFrame` | hypotheses of all theorems about runs, by name |
| `hR` (heights within `R` of `V` on `[s, T]`) | hypothesis of `view_or_over_wide` only |
| `hfl` (floor `F` for the followers' targets) | hypothesis of `view_or_over_floor` only |
| `SevenDrift.LowWide C₁ C₂` | OPEN; hypothesis `hL` of `view_or_over_of_lowWide` only |
| `h0` (heights of the frame from `lo` to `hi`), `hd0`, `hd1`, `hd2`, `hN`, `hM` (sizes), `hE` (epochs) | hypotheses, by name |
| `Varied`, `Rests` at `s`, `hL` (heights of the leaders at `s`) | hypotheses of `over_of_rests` |
| `Alone`, `Shown` | hypotheses of `over_of_alone`, `over_of_shown`; together they cover all colourings |
| `Blind` (a stretch without good views) | hypothesis of the lemmas in its namespace; derived in `view_or_over_wide` |
| `over_or_rests` and `over_from_frame` for teams that are not `Full` (item 3, second half of item 4) | NOT STATED |
| The bounds are sharp | not claimed |
| Theorem 2 of the paper | NOT STATED here |

An exact search came first (`n = 6, 8, 10`, two or three colours, teams too small to be `Full`): about 1.2 million `OnRows` starts and 0.4 million
starts with other heights, idle at the start and with random orders.  All were over within 8 epochs, and no leader was longer than 8 epochs
without a good view.  This is a test, not a proof.

## What still separates this from the row

* `over_or_rests` without `Full`.  Its proof needs one height `Ξ` that all robots read during the whole start (`SevenRowsNear.Fixed`).  In a team
  that is not `Full` nothing proved here keeps this height fixed.
* The floor of the followers for all runs (`SevenDrift.LowWide`), so that `view_or_over_wide` holds without the case of `k` lowerings.
* The homecoming, which `Rich` excludes near the rows (`SevenRowGroups.no_homing`), but a smaller team does not.
* `Rests` for teams that are not `Varied`.
* Odd `n`, and starts that are not `OnRows` (needed in `over_or_rests` for `Full` teams as well).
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

namespace SevenNotFull

open Settle (Cells le_mix mix_le)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix offs_end)
open SevenOver (HomeX WaitX part_fst part_snd)
open SevenMixed (Turn Snd Duo rule_lead rule_foll goes_far out_not_snd snd_low)
open SevenCalls (Even)
open SevenRowGroups (Fol Far Ex Rich Varied Close colOf fol_iff at_col on_col col_inj)
open SevenCalledBack (Gap gap_nonneg gap_zero gap_of gap_mono duo_of lead_offs)
open SevenRowsNear (OnRows row_low near_span)
open SevenSeenOver (Btw)
open SevenRestsOver (Shown Still)
open SevenRestsShared (Alone Held Tame viewEpochs sharedEpochs allEpochs)

/-! ## Which teams are `Full` -/

section teams

variable {n m : ℕ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b : ℝ} {a : Fin m} {k : ℕ}

/-- The followers of the half of `b` with the colour `a`. -/
def half_ (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b : ℝ) (a : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ col f = a

/-- **The closest follower of a colour is not far**: a half with `k ≥ 1` far followers of a colour has `k + 1` followers of it. -/
theorem one_more (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hk : 1 ≤ k)
    (h : k ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = a).card) : k + 1 ≤ (half_ e col b a).card := by
  obtain ⟨f₀, hf₀⟩ := Finset.card_pos.1 (lt_of_lt_of_le hk h)
  obtain ⟨-, ⟨f1, f2⟩, f3⟩ := Finset.mem_filter.1 hf₀
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Fol e f ∧ col f = a) (fun f => |colOf e f - b|)
    ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, f1.1, f3⟩⟩
  obtain ⟨-, g1, g2⟩ := Finset.mem_filter.1 hg
  have hmin : ∀ f, Fol e f → col f = a → |colOf e g - b| ≤ |colOf e f - b| := fun f h1 h2 =>
    hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)
  have h0 := SevenRowGroups.half_pos hn
  have range : ∀ f, -half n ≤ colOf e f ∧ colOf e f ≤ half n := fun f => by
    have h1 : ((e f : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (e f).isLt
    have h2 : (0 : ℝ) ≤ (e f : ℕ) := Nat.cast_nonneg _
    unfold colOf half
    constructor <;> linarith
  have own : Own b (colOf e g) := by
    have h1 := hmin f₀ f1.1 f3
    have r1 := range f₀
    have r2 := range g
    unfold Own at f2 ⊢
    rcases (base_even hodd).1 hb with rfl | rfl
    · have h2 : 0 ≤ colOf e f₀ := by
        by_contra hlt
        nlinarith [not_le.1 hlt]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h1
      exact mul_nonneg (by linarith) h0.le
    · have h2 : colOf e f₀ ≤ 0 := by
        by_contra hlt
        nlinarith [not_le.1 hlt]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
      nlinarith
  have hnot : g ∉ Finset.univ.filter fun f => Ex e col b f ∧ col f = a := fun hx => by
    obtain ⟨-, ⟨⟨-, h2⟩, -⟩, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨g', h3, h4, h5⟩ := h2 b hb
    exact absurd h5 (not_lt.2 (hmin g' h3 (h4.trans g2)))
  have h1 := Finset.card_insert_of_notMem hnot
  have h2 : insert g (Finset.univ.filter fun f => Ex e col b f ∧ col f = a) ⊆ half_ e col b a := fun f hf => by
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨g1, own⟩, g2⟩
    · obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hf
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨h3.1.1, h3.2⟩, h4⟩
  have h3 := Finset.card_le_card h2
  omega

/-- If in each half two colours have `k ≥ 1` far followers each, the team has at least `4 k + 6` robots. -/
theorem team_size (hn : 5 ≤ n) (hodd : ¬ Odd n) (hk : 1 ≤ k) (h : ∀ b, Base n b → ∃ c c', c ≠ c' ∧
    k ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card ∧
    k ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c').card) : 4 * k + 6 ≤ n := by
  have h0 := SevenRowGroups.half_pos hn
  have B1 : Base n (half n) := (base_even hodd).2 (.inl rfl)
  have B2 : Base n (-half n) := (base_even hodd).2 (.inr rfl)
  have two : ∀ b, Base n b → 2 * k + 2 ≤ (Finset.univ.filter fun f => Fol e f ∧ Own b (colOf e f)).card := fun b hb => by
    obtain ⟨c, c', hne, h1, h2⟩ := h b hb
    have h1 := one_more hn hodd hb hk h1
    have h2 := one_more hn hodd hb hk h2
    have hd : Disjoint (half_ e col b c) (half_ e col b c') := Finset.disjoint_left.2 fun f h3 h4 =>
      hne ((Finset.mem_filter.1 h3).2.2.symm.trans (Finset.mem_filter.1 h4).2.2)
    have h3 : half_ e col b c ∪ half_ e col b c' ⊆ Finset.univ.filter fun f => Fol e f ∧ Own b (colOf e f) := fun f hf => by
      rcases Finset.mem_union.1 hf with hf | hf <;>
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hf).2.1⟩
    have h4 := Finset.card_le_card h3
    rw [Finset.card_union_of_disjoint hd] at h4
    omega
  have t1 := two _ B1
  have t2 := two _ B2
  have hd : Disjoint (Finset.univ.filter fun f => Fol e f ∧ Own (half n) (colOf e f))
      (Finset.univ.filter fun f => Fol e f ∧ Own (-half n) (colOf e f)) := Finset.disjoint_left.2 fun f h3 h4 => by
    have := own_unique B1 B2 (on_col f) (Finset.mem_filter.1 h3).2.2 (Finset.mem_filter.1 h4).2.2
    linarith
  obtain ⟨p, hp⟩ : ∃ p : Fin n, p = e.symm ⟨0, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin n, q = e.symm ⟨n - 1, by omega⟩ := ⟨_, rfl⟩
  have hpq : p ≠ q := fun h => by
    rw [hp, hq] at h
    have := congrArg Fin.val (e.symm.injective h)
    simp only at this
    omega
  have ep : ¬ Fol e p := fun h => h (by
    have : colOf e p = -half n := by unfold colOf; rw [hp, Equiv.apply_symm_apply]; simp
    rw [this]; exact B2)
  have eq : ¬ Fol e q := fun h => h (by
    have : colOf e q = half n := by
      unfold colOf half; rw [hq, Equiv.apply_symm_apply]
      simp only
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; exact B1)
  have h5 : (({p, q} : Finset (Fin n)) ∪ ((Finset.univ.filter fun f => Fol e f ∧ Own (half n) (colOf e f)) ∪
      Finset.univ.filter fun f => Fol e f ∧ Own (-half n) (colOf e f))).card ≤ n := by
    simpa using Finset.card_le_univ (({p, q} : Finset (Fin n)) ∪ ((Finset.univ.filter fun f => Fol e f ∧ Own (half n) (colOf e f)) ∪
      Finset.univ.filter fun f => Fol e f ∧ Own (-half n) (colOf e f)))
  have hd' : Disjoint ({p, q} : Finset (Fin n)) ((Finset.univ.filter fun f => Fol e f ∧ Own (half n) (colOf e f)) ∪
      Finset.univ.filter fun f => Fol e f ∧ Own (-half n) (colOf e f)) := Finset.disjoint_left.2 fun f h3 h4 => by
    have h6 : Fol e f := by
      rcases Finset.mem_union.1 h4 with h4 | h4 <;> exact (Finset.mem_filter.1 h4).2.1
    rcases Finset.mem_insert.1 h3 with rfl | h3
    · exact ep h6
    · rw [Finset.mem_singleton.1 h3] at h6; exact eq h6
  rw [Finset.card_union_of_disjoint hd', Finset.card_union_of_disjoint hd, Finset.card_pair hpq] at h5
  omega

/-- **A `Full` team has at least `30` robots.** -/
theorem full_thirty (hn : 5 ≤ n) (hodd : ¬ Odd n) (h : SevenRowCalm.Full e col) : 30 ≤ n :=
  team_size (k := 6) hn hodd (by norm_num) h

/-- A `Rich` team has at least `18` robots. -/
theorem rich_eighteen (hn : 5 ≤ n) (hodd : ¬ Odd n) (h : Rich e col) : 18 ≤ n :=
  team_size (k := 3) hn hodd (by norm_num) h

/-- A `Varied` team has at least `10` robots. -/
theorem varied_ten (hn : 5 ≤ n) (hodd : ¬ Odd n) (h : Varied e col) : 10 ≤ n :=
  team_size (k := 1) hn hodd le_rfl fun b hb => by
    obtain ⟨g, g', -, hne, h1, h2⟩ := h.two hb ⟨0, by omega⟩
    exact ⟨col g, col g', hne, Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, rfl⟩⟩,
      Finset.card_pos.2 ⟨g', Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, rfl⟩⟩⟩

/-- **For every number of robots from `4` on some team of the row is not `Full`** (and not even `Rich`), whatever the columns are: a world of
the model with two colours, one of them on two robots only. -/
theorem not_full_world {n : ℕ} (h4 : 4 ≤ n) : ∃ w : SepWorld, w.1.n = n ∧ (∃ i j, w.1.col i ≠ w.1.col j) ∧
    ∀ e, ¬ Rich e w.1.col ∧ ¬ SevenRowCalm.Full e w.1.col := by
  set col : Fin n → Fin 2 := fun i => if (i : ℕ) < 2 then 1 else 0 with hcol
  have hrich : ∀ e, ¬ Rich e col := fun e hR => by
    obtain ⟨b, hb⟩ := exists_base n
    obtain ⟨a, a', hne, h1, h2⟩ := hR b hb
    have one : ∀ a : Fin 2, a = 1 → ¬ 3 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = a).card := fun a ha h3 => by
      have h5 : (Finset.univ.filter fun f => Ex e col b f ∧ col f = a) ⊆ {⟨0, by omega⟩, ⟨1, by omega⟩} := fun f hf => by
        have h6 := (Finset.mem_filter.1 hf).2.2
        rw [ha, hcol] at h6
        have h7 : (f : ℕ) < 2 := by
          by_contra h7
          change (if (f : ℕ) < 2 then (1 : Fin 2) else 0) = 1 at h6
          rw [ite_eq_right h7] at h6
          exact absurd h6 (by decide)
        rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
        simp only
        omega
      have h6 := (Finset.card_le_card h5).trans Finset.card_le_two
      omega
    have : a = 1 ∨ a' = 1 := by
      have k1 := a.isLt
      have k2 := a'.isLt
      have k3 : (a : ℕ) ≠ a' := fun h => hne (Fin.ext h)
      rw [Fin.ext_iff, Fin.ext_iff]
      show (a : ℕ) = 1 ∨ (a' : ℕ) = 1
      omega
    rcases this with h | h
    · exact one a h h1
    · exact one a' h h2
  have h0 : 0 < n := by omega
  have h1 : Function.Injective fun i : Fin n => (!₂[((i : ℕ) : ℝ), 0] : P) := fun i j h => by
    have h1 : ((i : ℕ) : ℝ) = (j : ℕ) := by simpa using congrArg (fun p : P => p 0) h
    exact Fin.ext (by exact_mod_cast h1)
  have h2 : ∀ i, ∃ j, j ≠ i ∧ col j = col i := fun i => by
    by_cases h : (i : ℕ) < 2
    · refine ⟨⟨1 - i, by omega⟩, fun h1 => ?_, ?_⟩
      · have := congrArg Fin.val h1; simp only at this; omega
      · show (if 1 - (i : ℕ) < 2 then (1 : Fin 2) else 0) = if (i : ℕ) < 2 then 1 else 0
        rw [ite_eq_left h, ite_eq_left (by omega)]
    · by_cases h2 : (i : ℕ) = 2
      · refine ⟨⟨3, by omega⟩, fun h1 => ?_, ?_⟩
        · have := congrArg Fin.val h1; simp only at this; omega
        · simp only [hcol]; rw [ite_eq_right h]; exact ite_eq_right (by norm_num)
      · refine ⟨⟨2, by omega⟩, fun h1 => ?_, ?_⟩
        · have := congrArg Fin.val h1; simp only at this; omega
        · simp only [hcol]; rw [ite_eq_right h]; exact ite_eq_right (by norm_num)
  have h3 : col ⟨0, by omega⟩ ≠ col ⟨2, by omega⟩ := by simp [hcol]
  have h4 : ∃ i j, col i ≠ col j := ⟨_, _, h3⟩
  exact ⟨⟨⟨n, 2, col, fun i => !₂[((i : ℕ) : ℝ), 0]⟩, h0, h1, h2⟩, rfl, h4, fun e => ⟨hrich e, fun hF => hrich e hF.rich⟩⟩

/-- Five followers of one colour in one half of `22` columns with alternating colours. -/
theorem five_of {b : ℝ} {c : Fin 2} (o : ℕ) (ho : 1 ≤ o ∧ o ≤ 12) (hc : o % 2 = (c : ℕ))
    (hb : ∀ i : Fin 5, 0 ≤ (((2 * (i : ℕ) + o : ℕ) : ℝ) - 21 / 2) * b) :
    5 ≤ (Finset.univ.filter fun f : Fin 22 => (Fol (Equiv.refl _) f ∧ Own b (colOf (Equiv.refl _) f)) ∧
      (⟨(f : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = c).card := by
  have hh : half 22 = 21 / 2 := by unfold half; norm_num
  have hinj : Function.Injective fun i : Fin 5 => (⟨2 * (i : ℕ) + o, by omega⟩ : Fin 22) := fun i k h => by
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)
  have h5 := Finset.card_image_of_injective (Finset.univ : Finset (Fin 5)) hinj
  rw [Finset.card_univ, Fintype.card_fin] at h5
  rw [← h5]
  refine Finset.card_le_card fun f hf => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨fun hB => ?_, ?_⟩, Fin.ext ?_⟩
  · have hB : Base 22 (((2 * (i : ℕ) + o : ℕ) : ℝ) - half 22) := hB
    rw [base_even (by decide), hh] at hB
    have a1 : (1 : ℝ) ≤ ((2 * (i : ℕ) + o : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * (i : ℕ) + o by omega)
    have a2 : ((2 * (i : ℕ) + o : ℕ) : ℝ) ≤ 20 := by exact_mod_cast (show 2 * (i : ℕ) + o ≤ 20 by omega)
    rcases hB with h | h <;> linarith
  · show 0 ≤ (((2 * (i : ℕ) + o : ℕ) : ℝ) - half 22) * b
    rw [hh]; exact hb i
  · show (2 * (i : ℕ) + o) % 2 = c
    omega

/-- **`Rich` is really weaker than `Full`**: `22` columns with alternating colours. -/
theorem rich_not_full : ∃ col : Fin 22 → Fin 2, Rich (Equiv.refl _) col ∧ ¬ SevenRowCalm.Full (Equiv.refl _) col := by
  have hh : half 22 = 21 / 2 := by unfold half; norm_num
  refine ⟨fun f => ⟨(f : ℕ) % 2, Nat.mod_lt _ two_pos⟩, SevenRowGroups.rich_of_five (by norm_num) (by decide) fun b hb =>
    ⟨0, 1, by decide, ?_⟩, fun h => absurd (full_thirty (by norm_num) (by decide) h) (by norm_num)⟩
  rw [base_even (by decide), hh] at hb
  rcases hb with rfl | rfl
  · have pos : ∀ o, 11 ≤ o → ∀ i : Fin 5, 0 ≤ (((2 * (i : ℕ) + o : ℕ) : ℝ) - 21 / 2) * (21 / 2) := fun o ho i => by
      have : (11 : ℝ) ≤ ((2 * (i : ℕ) + o : ℕ) : ℝ) := by exact_mod_cast (show 11 ≤ 2 * (i : ℕ) + o by omega)
      nlinarith
    exact ⟨five_of 12 (by norm_num) (by decide) (pos 12 (by norm_num)), five_of 11 (by norm_num) (by decide) (pos 11 le_rfl)⟩
  · have neg : ∀ o, o ≤ 2 → ∀ i : Fin 5, 0 ≤ (((2 * (i : ℕ) + o : ℕ) : ℝ) - 21 / 2) * -(21 / 2) := fun o ho i => by
      have : ((2 * (i : ℕ) + o : ℕ) : ℝ) ≤ 10 := by exact_mod_cast (show 2 * (i : ℕ) + o ≤ 10 by omega)
      nlinarith
    exact ⟨five_of 2 (by norm_num) (by decide) (neg 2 le_rfl), five_of 1 (by norm_num) (by decide) (neg 1 (by norm_num))⟩

end teams

/-! ## A leader without good views, in any team -/

section looks

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b ρ : ℝ} {i l : Fin n} {z : ℝ × ℝ}

/-- **The leader `l` lets views be good**: it is not outside, and it is less than `κ + 1` below every follower. -/
def Lets (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b : ℝ) (l : Fin n) : Prop :=
  offs b (x l).1 ≤ 0 ∧ ∀ g, Inner n (x g).1 → (x g).2 < (x l).2 + (palette col).card + 1

theorem lets_of_snd (hl : Leads x b l) (hb : b ≠ 0) (h : Snd col x i) : Lets col x b l :=
  ⟨not_lt.1 fun ho => out_not_snd hl ho hb i h, fun _ hg => snd_low h hl hg⟩

/-- **One *Look* of a follower**, any team, no complete break: it stays, or the leader lets views be good and the target is at most `1/2` above
the place. -/
theorem foll_lets (hn : 5 ≤ n) (hc : Cells x e) (hi : Inner n (x i).1) (hl : Leads x b l) (hb : b ≠ 0) (hW : ¬ ∃ h, WaitX x h)
    (hT : Turn col x i ρ z) : z = x i ∨ (Lets col x b l ∧ z.2 ≤ (x i).2 + 1 / 2) := by
  rcases rule_foll hn hc hi hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
  · exact .inl h
  · exact absurd ⟨h, h'⟩ hW
  · exact .inl h
  · obtain ⟨k1, k2⟩ := h.1 b l hl
    unfold Outside at k1
    rw [ite_eq_right hb, ← offs_end hb] at k1
    obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
    rcases SevenFirstTargets.follower_look hn hc hi ⟨Q, σ, β, t, hQ, hs, b0, b1, hz⟩ (fun h => hW (SevenMixed.wait_x.1 h)) with
      h | ⟨-, -, -, -, -, -, -, -, h⟩ | ⟨-, ⟨-, h⟩, -⟩
    · exact .inl h
    · exact .inr ⟨⟨not_lt.1 k1, k2⟩, by linarith⟩
    · exact .inr ⟨⟨not_lt.1 k1, k2⟩, h⟩

end looks

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H : ℝ}
  {b b' : ℝ} {l l' f : Fin w.1.n} {s t T u v : ℕ}

/-- **While the leader lets no view be good the followers come to rest** within one epoch. -/
theorem foll_rests (D : Duo r α c e b b' l l') (hW : ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h)
    (hq : ∀ t, u ≤ t → t ≤ T → ¬ Lets w.1.col (plc r α c t) b' l') (hf : Inner w.1.n (plc r α c u f).1) (hE : r.Epoch u v) (hv : v ≤ T) :
    ∀ t, v ≤ t → t ≤ T → tgt r α c t f = plc r α c t f ∧ plc r α c t f = plc r α c v f := by
  have hlook : ∀ t, u ≤ t → t < T → r.Looks t f → tgt r α c (t + 1) f = plc r α c (t + 1) f := fun t h1 h2 hl => by
    obtain ⟨-, e2, hT⟩ := D.look hl
    rw [e2]
    exact (foll_lets D.n5 (D.cells t) (D.inner t hf) (D.lead' t) D.b0' (hW t h2.le) hT).resolve_right fun h => hq t h1 h2.le h.1
  have hstep : ∀ t, u ≤ t → t < T → tgt r α c t f = plc r α c t f →
      tgt r α c (t + 1) f = plc r α c (t + 1) f ∧ plc r α c (t + 1) f = plc r α c t f := fun t h1 h2 h => by
    rcases D.one t f with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · have e3 : plc r α c (t + 1) f = plc r α c t f := by rw [e1, h]; exact Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)
      exact ⟨by rw [e2, h, e3], e3⟩
    · exact ⟨hlook t h1 h2 hl, by rw [e2]⟩
  have huv := hE.1
  have h0 := SevenSeenOver.settle (P := fun t => tgt r α c t f = plc r α c t f) hE f hv fun t h1 h2 h => by
    rcases h with h | h
    · exact (hstep t h1 h2 h).1
    · exact hlook t h1 h2 h
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun h3 => ⟨h0 v le_rfl h3, rfl⟩
  | succ t ht ih =>
    intro h3
    obtain ⟨k1, k2⟩ := ih (by omega)
    obtain ⟨k3, k4⟩ := hstep t (by omega) (by omega) k1
    exact ⟨k3, k4.trans k2⟩

/-- **A stretch in which the leader lets no view be good ends the start**: `N + 2` epochs, any team of even size, all heights within `R` of `V`. -/
theorem over_of_dark (D : Duo r α c e b b' l l') {N : ℕ} {V R : ℝ} (hg : ∃ g, Fol e g) (hW : ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h)
    (hH : ∀ t, u ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H) (hq : ∀ t, u ≤ t → t ≤ T → ¬ Lets w.1.col (plc r α c t) b' l')
    (hR : ∀ t, u ≤ t → t ≤ T → ∀ i, |(plc r α c t i).2 - V| ≤ R)
    (hN : 2 * R + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2) u T) : Over r α c T := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨u₂, E₂, u₃, E₃, H₃⟩ := hE
  have g2 := E₂.1
  have g3 := E₃.1
  have g4 := epochs_le H₃
  have hR' : ∀ t, u ≤ t → t ≤ T → ∀ i, V - R ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ V + R := fun t t1 t2 i => by
    have := abs_le.1 (hR t t1 t2 i)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR u le_rfl (by omega) l')
  have stop : ∀ f, Fol e f → ∀ t, u₂ ≤ t → t ≤ T → tgt r α c t f = plc r α c t f ∧ plc r α c t f = plc r α c u₂ f :=
    fun f hf => foll_rests D hW hq ((fol_iff D.n5 (D.cells u)).1 hf) E₂ (by omega)
  have hS : ∀ t, u₂ ≤ t → t ≤ T → ∀ i, ¬ Snd w.1.col (plc r α c t) i := fun t t1 t2 i h =>
    hq t (by omega) t2 (lets_of_snd (D.lead' t) D.b0' h)
  obtain ⟨g, hgF⟩ := hg
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Fol e f) (fun f => (plc r α c u₂ f).2)
    ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgF⟩⟩
  have hg₀F := (Finset.mem_filter.1 hg₀).2
  have hat : ∀ t, u₂ ≤ t → t ≤ T → ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = (plc r α c u₂ g₀).2 :=
    fun t t1 t2 => ⟨g₀, (fol_iff D.n5 (D.cells t)).1 hg₀F, by rw [(stop g₀ hg₀F t t1 t2).2]⟩
  have hlo : ∀ t, u₂ ≤ t → t ≤ T → ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c u₂ g₀).2 ≤ (plc r α c t f).2 :=
    fun t t1 t2 f hf => by
      have hf' := (fol_iff D.n5 (D.cells t)).2 hf
      rw [(stop f hf' t t1 t2).2]
      exact hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf'⟩)
  have hWl := (hR' u₂ (by omega) (by omega) g₀).1
  have hM : 0 ≤ 2 * R + 2 * ((palette w.1.col).card : ℝ) + 2 := by linarith
  have w1 := SevenCalledBack.Duo.leader_waits D hW (fun t t1 t2 => hH t (by omega) t2) (fun t t1 t2 => hS t (by omega) t2 l') hat hlo
    E₃ H₃ hM (by linarith [(hR' u₃ (by omega) g4 l').2]) (by linarith)
  have w2 := SevenCalledBack.Duo.leader_waits D.symm hW (fun t t1 t2 => hH t (by omega) t2) (fun t t1 t2 => hS t (by omega) t2 l) hat hlo
    E₃ H₃ hM (by linarith [(hR' u₃ (by omega) g4 l).2]) (by linarith)
  have foll : ∀ f, Inner w.1.n (plc r α c T f).1 →
      (plc r α c u₂ g₀).2 ≤ (plc r α c T f).2 ∧ (plc r α c u₂ g₀).2 ≤ (tgt r α c T f).2 := fun f hf => by
    have k1 := hlo T (by omega) le_rfl f hf
    refine ⟨k1, ?_⟩
    rw [(stop f ((fol_iff D.n5 (D.cells T)).2 hf) T (by omega) le_rfl).1]; exact k1
  refine .inr (.inl fun β j hj => ?_)
  rcases D.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨w2.1.1, w2.2⟩, fun f hf => ⟨by linarith [(foll f hf).1, w2.1.2], by linarith [(foll f hf).2, w2.1.2]⟩⟩
  · exact ⟨⟨w1.1.1, w1.2⟩, fun f hf => ⟨by linarith [(foll f hf).1, w1.1.2], by linarith [(foll f hf).2, w1.1.2]⟩⟩

/-- **If the leader hardly sinks, it lets no view be good.**  From `a` on its height is in `(A - d, A]`, and at each of its *Looks* all followers
are more than `2 κ + 2 - 2 d` above `A`.  Then between one epoch after `a` and the last epoch it lets no view be good. -/
theorem dark_of_slow (D : Duo r α c e b b' l l') (hg : ∃ g, Fol e g) (hW : ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h) {a : ℕ} {A d : ℝ}
    (hd : d ≤ 1 / 2) (hy : ∀ t, a ≤ t → t ≤ T → (plc r α c t l').2 ≤ A)
    (hlk : ∀ t, a ≤ t → t < T → r.Looks t l' → ∀ g, Inner w.1.n (plc r α c t g).1 → A + 2 * (palette w.1.col).card + 2 - 2 * d <
      (plc r α c t g).2) (hE : r.Epoch u v) (hau : a ≤ u) {v' : ℕ} (hvv : v ≤ v') (hE' : r.Epoch v' T) :
    ∀ t, v ≤ t → t ≤ v' → ¬ Lets w.1.col (plc r α c t) b' l' := by
  have hκ : (1 : ℝ) ≤ (palette w.1.col).card := by
    exact_mod_cast Finset.card_pos.2 ⟨_, mem_palette w.1.col l⟩
  have uv := hE.1
  have vT := hE'.1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = A + (palette w.1.col).card + 3 / 2 := ⟨_, rfl⟩
  -- one Look of a follower
  have look : ∀ {f t}, Fol e f → a ≤ t → t < T → r.Looks t f → tgt r α c (t + 1) f = plc r α c (t + 1) f ∨ (tgt r α c (t + 1) f).2 ≤ C :=
    fun {f t} hf h1 h2 hk => by
      obtain ⟨-, e2, hT⟩ := D.look hk
      rw [e2]
      have hi := (fol_iff D.n5 (D.cells t)).1 hf
      refine (foll_lets D.n5 (D.cells t) hi (D.lead' t) D.b0' (hW t h2.le) hT).imp_right fun ⟨h3, h4⟩ => ?_
      have := h3.2 f hi
      have := hy t h1 h2.le
      linarith
  have J : ∀ f, Fol e f → ∀ t, v ≤ t → t ≤ T → (tgt r α c t f).2 ≤ max (plc r α c t f).2 C := fun f hf =>
    SevenSeenOver.settle (P := fun t => (tgt r α c t f).2 ≤ max (plc r α c t f).2 C) hE f (by omega) fun t h1 h2 h => by
      by_cases hk : r.Looks t f
      · rcases look hf (by omega) h2 hk with h3 | h3
        · rw [h3]; exact le_max_left _ _
        · exact h3.trans (le_max_right _ _)
      · have h := h.resolve_right hk
        rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨h3, -⟩
        · rw [e2]
          rcases le_max_iff.1 h with h3 | h3
          · refine le_max_of_le_left ?_
            rw [e1, part_snd]; exact le_mix b0 b1 h3 le_rfl
          · exact le_max_of_le_right h3
        · exact absurd h3 hk
  intro g h1 h2 hL
  obtain ⟨f, hf⟩ := hg
  have low : ∀ t, g ≤ t → t ≤ T → (plc r α c t f).2 ≤ C ∧ (tgt r α c t f).2 ≤ C := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base =>
      intro h3
      have h4 := hL.2 f ((fol_iff D.n5 (D.cells g)).1 hf)
      have h5 := hy g (by omega) h3
      have h6 : (plc r α c g f).2 ≤ C := by linarith
      exact ⟨h6, (J f hf g h1 h3).trans (max_le h6 le_rfl)⟩
    | succ t ht ih =>
      intro h3
      obtain ⟨h4, h5⟩ := ih (by omega)
      by_cases hk : r.Looks t f
      · have e2 := (D.look hk).2.1
        have h6 : (plc r α c (t + 1) f).2 ≤ C := by rw [e2]; exact h4
        refine ⟨h6, ?_⟩
        rcases look hf (by omega) h3 hk with h7 | h7
        · rw [h7]; exact h6
        · exact h7
      · rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨h7, -⟩
        · rw [e2, e1, part_snd]; exact ⟨mix_le b0 b1 h4 h5, h5⟩
        · exact absurd h7 hk
  obtain ⟨a₂, d₂, k1, k2, k3, hk, -⟩ := hE'.2 l'
  have h3 := hlk a₂ (by omega) (by omega) hk f ((fol_iff D.n5 (D.cells a₂)).1 hf)
  have h4 := (low a₂ (by omega) (by omega)).1
  linarith

/-- How far the target of a leader is from the places at which no view is good, whatever the followers do above `G + κ + 1`. -/
def depth (r : SepERun (axesAt δ) program w.1 w.junk) (α c b G : ℝ) (l : Fin w.1.n) (t : ℕ) : ℝ :=
  Gap G (offs b (tgt r α c t l).1) (tgt r α c t l).2

/-- **An open stretch without a good view of `l'`**, all heights within `R` of `V`; `l'` has looked in it before the time `s`. -/
structure Blind (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (V R : ℝ)
    (s T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  foll : ∃ g, Fol e g
  noWait : ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h
  noHome : ∀ t, s ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H
  bad : ∀ t, s ≤ t → t < T → r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l'
  near : ∀ t, s ≤ t → t ≤ T → ∀ i, |(plc r α c t i).2 - V| ≤ R
  ahead : ∀ t, s ≤ t → t ≤ T → min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 ≤ (plc r α c t l').2

namespace Blind

variable {V R : ℝ} (O : Blind r α c e b b' l l' V R s T)

include O

theorem mono {s' T' : ℕ} (h1 : s ≤ s') (h2 : T' ≤ T) : Blind r α c e b b' l l' V R s' T' :=
  ⟨O.duo, O.foll, fun t h => O.noWait t (by omega), fun t a b => O.noHome t (by omega) (by omega), fun t a b => O.bad t (by omega) (by omega),
    fun t a b => O.near t (by omega) (by omega), fun t a b => O.ahead t (by omega) (by omega)⟩

/-- **From `a` on, inside the base: the leader goes only down and outwards**, places and targets. -/
theorem goes {a : ℕ} (h0 : s ≤ a) (ho : offs b' (plc r α c a l').1 ≤ 0) (h1 : tgt r α c a l' = plc r α c a l') : ∀ t, a ≤ t → t ≤ T →
    (offs b' (plc r α c a l').1 ≤ offs b' (plc r α c t l').1 ∧ offs b' (plc r α c a l').1 ≤ offs b' (tgt r α c t l').1) ∧
      (plc r α c t l').2 ≤ (plc r α c a l').2 ∧ (tgt r α c t l').2 ≤ (plc r α c a l').2 := by
  have D := O.duo
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => by rw [h1]; exact ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
  | succ t ht ih =>
    intro h2
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ih (by omega)
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hk, -, e2, -⟩
    · rw [e2, e1, part_fst, part_snd, offs_mix D.b0']
      exact ⟨⟨le_mix b0 b1 a1 a2, a2⟩, mix_le b0 b1 a3 a4, a4⟩
    · have h3 := D.bad_mono hk ⟨O.noHome t (by omega) (by omega), O.bad t (by omega) (by omega) hk⟩
      rw [e2]
      exact ⟨⟨a1, (le_min (by linarith) a1).trans h3.1⟩, a3, h3.2.trans a3⟩

/-- **One block**: within `N + 5` epochs the start is over, or the leader is nearer to the places at which no view is good. -/
theorem block {N : ℕ} {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ δ / α) (hd2 : d ≤ 1 / 2)
    (hN : 2 * R + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 5) s T) :
    (∃ t ≤ T, Over r α c t) ∨ (0 < depth r α c b' (V - R - (palette w.1.col).card - 1) l' s ∧
      depth r α c b' (V - R - (palette w.1.col).card - 1) l' T ≤ max 0 (depth r α c b' (V - R - (palette w.1.col).card - 1) l' s - d)) := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = V - R - (palette w.1.col).card - 1 := ⟨_, rfl⟩
  rw [← hG]
  obtain ⟨u₀, E₀, u₁, E₁, hE⟩ := hE
  obtain ⟨v, E₂, T', E₃, hT'⟩ := epochs_add (N + 2) (b := 1) hE
  have hT' : T' ≤ T := hT'
  have g0 := E₀.1
  have g1 := E₁.1
  have g2 := epochs_le E₂
  have g3 := E₃.1
  have Ylook : ∀ {t}, r.Looks t l' → depth r α c b' G l' t = Gap G (offs b' (plc r α c t l').1) (plc r α c t l').2 := fun {t} hk => by
    unfold depth; rw [(D.look hk).1]
  have YX : ∀ t, s ≤ t → t ≤ T → depth r α c b' G l' t ≤ Gap G (offs b' (plc r α c t l').1) (plc r α c t l').2 := fun t h1 h2 =>
    gap_mono (O.ahead t h1 h2).1 (O.ahead t h1 h2).2
  have Ystep : ∀ t, s ≤ t → t < T → depth r α c b' G l' (t + 1) ≤ depth r α c b' G l' t := fun t h1 h2 => by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hk, -, e2, -⟩
    · unfold depth; rw [e2]
    · rw [Ylook hk, ← e2]; exact YX (t + 1) (by omega) (by omega)
  have Ymono : ∀ t t', s ≤ t → t ≤ t' → t' ≤ T → depth r α c b' G l' t' ≤ depth r α c b' G l' t := fun t t' h1 h2 => by
    induction t', h2 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t' h2 ih => exact fun h3 => (Ystep t' (by omega) (by omega)).trans (ih (by omega))
  by_cases hY : depth r α c b' G l' s ≤ 0
  · -- the leader is there already
    left
    have X0 := SevenSeenOver.settle (P := fun t => Gap G (offs b' (plc r α c t l').1) (plc r α c t l').2 ≤ 0) E₀ l' (by omega : u₀ ≤ T)
        fun t h1 h2 h => by
      have hYt := (Ymono s t le_rfl h1 h2.le).trans hY
      by_cases hk : r.Looks t l'
      · rw [(D.look hk).2.1, ← Ylook hk]; exact hYt
      · have h := h.resolve_right hk
        rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨h3, -⟩
        · refine le_trans (gap_mono (o := offs b' (plc r α c t l').1) (h := (plc r α c t l').2) ?_ ?_) h
          · rw [e1, part_fst, offs_mix D.b0']; exact le_mix b0 b1 (min_le_right _ _) (O.ahead t h1 h2.le).1
          · rw [e1, part_snd]; exact mix_le b0 b1 le_rfl (O.ahead t h1 h2.le).2
        · exact absurd h3 hk
    have k1 := epochs_le hE
    refine ⟨v, by omega, over_of_dark D O.foll (fun t h => O.noWait t (by omega)) (fun t h1 h2 => O.noHome t (by omega) (by omega))
      (fun t h1 h2 hL => ?_) (fun t h1 h2 => O.near t (by omega) (by omega)) hN E₂⟩
    rcases gap_zero (X0 t (by omega) (by omega)) with h | h
    · exact absurd hL.1 (not_le.2 h)
    · obtain ⟨g, hg⟩ := O.foll
      have h3 := hL.2 g ((fol_iff D.n5 (D.cells t)).1 hg)
      have h4 := (abs_le.1 (O.near t (by omega) (by omega) g)).1
      linarith
  have hY := not_le.1 hY
  by_cases hP : depth r α c b' G l' T ≤ max 0 (depth r α c b' G l' s - d)
  · exact .inr ⟨hY, hP⟩
  left
  obtain ⟨p1, p2⟩ := max_lt_iff.1 (not_le.1 hP)
  -- all the time the leader is inside, and it sinks by less than `d`
  have pos : ∀ {o h}, 0 < Gap G o h → o ≤ 0 ∧ G < h ∧ Gap G o h = h - G + -o := fun {o h} h1 => by
    have h2 : ¬ (0 < o ∨ h ≤ G) := fun h2 => by rw [gap_of h2] at h1; exact lt_irrefl _ h1
    have h3 := not_or.1 h2
    exact ⟨not_lt.1 h3.1, not_le.1 h3.2, by unfold Gap; exact ite_eq_right h2⟩
  have Yt : ∀ t, s ≤ t → t ≤ T → 0 < depth r α c b' G l' t ∧ depth r α c b' G l' s - d < depth r α c b' G l' t ∧
      depth r α c b' G l' t ≤ depth r α c b' G l' s := fun t h1 h2 =>
    have h3 := Ymono t T h1 h2 le_rfl
    ⟨p1.trans_le h3, p2.trans_le h3, Ymono s t le_rfl h1 h2⟩
  obtain ⟨a, d₁, sa, ad, du, hka, -⟩ := E₀.2 l'
  have aT : a < T := by omega
  have ha := Yt a sa aT.le
  rw [Ylook hka] at ha
  obtain ⟨q1, q2, q3⟩ := pos ha.1
  have go := O.goes sa q1 (D.look hka).1
  have hsink : ∀ t, a ≤ t → t ≤ T → (plc r α c a l').2 - d < (plc r α c t l').2 := fun t h1 h2 => by
    have h3 := Yt t (by omega) h2
    have h4 := h3.1.trans_le (YX t (by omega) h2)
    obtain ⟨-, -, h5⟩ := pos h4
    have h6 := YX t (by omega) h2
    have h7 := (go t h1 h2).1.1
    rw [h5] at h6
    rw [q3] at ha
    linarith [ha.2.2, h3.2.1]
  have hlk : ∀ t, a ≤ t → t < T → r.Looks t l' → ∀ g, Inner w.1.n (plc r α c t g).1 →
      (plc r α c a l').2 + 2 * (palette w.1.col).card + 2 - 2 * d < (plc r α c t g).2 := fun t h1 h2 hk g hg => by
    have st : s ≤ t := by omega
    obtain ⟨-, -, hT⟩ := D.look hk
    have y0 := Yt t st h2.le
    have y1 := Yt (t + 1) (by omega) h2
    rw [Ylook hk] at y0
    obtain ⟨z1, z2, z3⟩ := pos y0.1
    obtain ⟨z4, z5, z6⟩ := pos y1.1
    have y1 := y1.2.1
    rw [show depth r α c b' G l' (t + 1) = _ from z6] at y1
    rw [z3] at y0
    rcases rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨-, -, q, -, hq, p, β, b0, b1, hz1, hz2, hGo⟩
    · exact absurd ⟨H, h⟩ (O.noHome t st h2.le)
    · exact absurd h (O.noWait t h2.le)
    · exact absurd h (O.bad t st h2 hk)
    rcases goes_far D.b0' D.step_pos hGo b0 b1 z1 hz1 hz2 with ⟨h, -⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
    · linarith
    · linarith [y0.2.2]
    · have h5 := hq g hg
      have h6 := hsink t h1 h2.le
      rw [h3, h4] at y1
      linarith [y0.2.2]
  have dark := dark_of_slow D O.foll (fun t h => O.noWait t (by omega)) hd2 (fun t h1 h2 => (go t h1 (by omega : t ≤ T)).2.1)
    (fun t h1 h2 => hlk t h1 (by omega)) E₁ (by omega : a ≤ u₀) g2 E₃
  exact ⟨v, by omega, over_of_dark D O.foll (fun t h => O.noWait t (by omega)) (fun t h1 h2 => O.noHome t (by omega) (by omega))
    dark (fun t h1 h2 => O.near t (by omega) (by omega)) hN E₂⟩

/-- **A blind stretch is over** within `(M + 1) (N + 5)` epochs. -/
theorem ends {N M : ℕ} {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ δ / α) (hd2 : d ≤ 1 / 2)
    (hN : 2 * R + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hM : 2 * R + (palette w.1.col).card + 4 / 3 ≤ M * d)
    (hE : r.EpochsBetween ((M + 1) * (N + 5)) s T) : ∃ t ≤ T, Over r α c t := by
  have D := O.duo
  by_contra hno
  obtain ⟨τ, t0, t1, t2⟩ := SevenGoodViews.blocks (M + 1) hE
  have up : ∀ i j, i ≤ j → j ≤ M + 1 → τ i ≤ τ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (epochs_le (t1 j (by omega)))
  have one : ∀ j < M + 1, 0 < depth r α c b' (V - R - (palette w.1.col).card - 1) l' (τ j) ∧
      depth r α c b' (V - R - (palette w.1.col).card - 1) l' (τ (j + 1)) ≤
        max 0 (depth r α c b' (V - R - (palette w.1.col).card - 1) l' (τ j) - d) := fun j hj => by
    have h1 := up 0 j (Nat.zero_le _) hj.le
    have h2 := up (j + 1) (M + 1) hj le_rfl
    refine ((O.mono (by omega) (by omega)).block hd0 hd1 hd2 hN (t1 j hj)).resolve_left ?_
    rintro ⟨t, h3, h4⟩
    exact hno ⟨t, by omega, h4⟩
  have sT : s ≤ T := epochs_le hE
  have start : depth r α c b' (V - R - (palette w.1.col).card - 1) l' s ≤ M * d := by
    unfold depth
    refine le_trans ?_ hM
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have hR0 := (abs_nonneg _).trans (O.near s le_rfl sT l')
    by_cases h : 0 < offs b' (tgt r α c s l').1 ∨ (tgt r α c s l').2 ≤ V - R - (palette w.1.col).card - 1
    · rw [gap_of h]; linarith
    · unfold Gap; rw [ite_eq_right h]
      have h1 := (O.ahead s le_rfl sT).2
      have h2 := (abs_le.1 (O.near s le_rfl sT l')).2
      have h3 := (lead_offs (SevenCalledBack.Duo.lead_tgt D s) D.b0').1
      linarith
  have down : ∀ j ≤ M, depth r α c b' (V - R - (palette w.1.col).card - 1) l' (τ j) ≤ max 0 ((M : ℝ) * d - j * d) := fun j => by
    induction j with
    | zero => intro _; rw [t0]; refine le_max_of_le_right ?_; push_cast; linarith
    | succ j ih =>
      intro hj
      refine (one j (by omega)).2.trans (max_le (le_max_left _ _) ?_)
      rcases le_max_iff.1 (ih (by omega)) with h | h
      · exact le_max_of_le_left (by linarith)
      · refine le_max_of_le_right ?_
        push_cast; linarith
  have h1 := down M le_rfl
  rw [sub_self, max_self] at h1
  exact absurd (one M (by omega)).1 (not_lt.2 h1)

end Blind

/-- The epochs of `view_or_over_wide`. -/
def wideEpochs (N M : ℕ) : ℕ := 1 + (M + 1) * (N + 5)

/-- **A good view of a leader, a homecoming, or the start is over: every even team.**  In `wideEpochs N M` epochs, if all heights stay within `R` of
some `V`.  Nothing is asked of the colours, of the start or of the common height. -/
theorem view_or_over_wide (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {N M : ℕ} {V R d : ℝ}
    (hR : ∀ t, s ≤ t → t ≤ T → ∀ i, |(placesAt r α c t i).2 - V| ≤ R) (hd0 : 0 < d) (hd1 : d ≤ δ / α) (hd2 : d ≤ 1 / 2)
    (hN : 2 * R + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hM : 2 * R + (palette w.1.col).card + 4 / 3 ≤ M * d)
    (hE : r.EpochsBetween (wideEpochs N M) s T) (hl : Leads (placesAt r α c s) b' l') :
    (∃ t ≤ T, Over r α c t) ∨ (∃ t, s ≤ t ∧ t ≤ T ∧ ∃ H, HomeX (placesAt r α c t) H) ∨
      ∃ t, s ≤ t ∧ t < T ∧ r.Looks t l' ∧ Snd w.1.col (placesAt r α c t) l' := by
  by_contra hno
  obtain ⟨hno1, hno⟩ := not_or.1 hno
  obtain ⟨hno3, hno2⟩ := not_or.1 hno
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hno1 ⟨t, h, h'⟩
  obtain ⟨b, l, DD⟩ := duo_of D hl
  obtain ⟨u, E₀, hE⟩ := epochs_add 1 hE
  obtain ⟨u', E₀, hu⟩ := E₀
  have hu : u' ≤ u := hu
  have su := E₀.1
  have uT := epochs_le hE
  obtain ⟨a, d₁, sa, ad, du, hka, -⟩ := E₀.2 l'
  have hB : ∀ t, s ≤ t → t < T → r.Looks t l' → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' :=
    fun t t1 t2 hk => ⟨fun h => hno3 ⟨t, t1, t2.le, h⟩, fun h => hno2 ⟨t, t1, t2, hk, h⟩⟩
  have hA := DD.ahead_run hB sa hka
  have O : Blind r α c e b b' l l' V R u T := ⟨DD, by
      by_contra hcon
      push Not at hcon
      have h5 := D.n5
      have h1 : ¬ Base w.1.n (colOf e (e.symm ⟨1, by omega⟩)) := fun h => by
        have e1 : colOf e (e.symm ⟨1, by omega⟩) = 1 - half w.1.n := by unfold colOf; rw [Equiv.apply_symm_apply]; simp
        have h6 : (5 : ℝ) ≤ w.1.n := by exact_mod_cast h5
        rw [e1] at h
        rcases (base_even D.even).1 h with h | h <;> unfold half at h <;> linarith
      exact hcon _ h1,
    fun t h => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv h, fun t h1 h2 h => hno3 ⟨t, by omega, h2, h⟩,
    fun t h1 h2 hk => (hB t (by omega) h2 hk).2, fun t h1 h2 => hR t (by omega) h2, fun t h1 h2 => hA t (by omega) h2⟩
  obtain ⟨t, h1, h2⟩ := O.ends hd0 hd1 hd2 hN hM hE
  exact hOv t h1 h2

/-! ## The heights: only a floor for the followers is needed -/

/-- **The leaders follow the heights of the followers.**  If on `[s, T]` all followers are between `lo` and `hi`, and at `s` the leaders are
between `lo - 2 κ - 2` and `hi + κ + 1/2`, places and targets, they stay there. -/
theorem lead_band (D : Even r α c e) {lo hi : ℝ} (hf : ∀ t, s ≤ t → t ≤ T → ∀ f, Fol e f → lo ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ hi)
    (h0 : ∀ b l, Leads (plc r α c s) b l →
      (lo - 2 * (palette w.1.col).card - 2 ≤ (plc r α c s l).2 ∧ (plc r α c s l).2 ≤ hi + (palette w.1.col).card + 1 / 2) ∧
        lo - 2 * (palette w.1.col).card - 2 ≤ (tgt r α c s l).2 ∧ (tgt r α c s l).2 ≤ hi + (palette w.1.col).card + 1 / 2) :
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l →
      (lo - 2 * (palette w.1.col).card - 2 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ hi + (palette w.1.col).card + 1 / 2) ∧
        lo - 2 * (palette w.1.col).card - 2 ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ hi + (palette w.1.col).card + 1 / 2 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h0
  | succ t ht ih =>
    intro h2 b l hl
    have ih := ih (by omega)
    have hlt : Leads (plc r α c t) b l := D.lead t hl
    obtain ⟨a1, a2⟩ := ih b l hlt
    rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
    · have e1 : plc r α c (t + 1) l = _ := e1
      have e2 : tgt r α c (t + 1) l = _ := e2
      rw [e1, e2, part_snd]
      exact ⟨⟨le_mix b0 b1 a1.1 a2.1, mix_le b0 b1 a1.2 a2.2⟩, a2⟩
    · have e1 : plc r α c (t + 1) = _ := e1
      rw [e1]
      exact ⟨a1, SevenSpan.look_leader D.n5 (D.cells t) (lo := lo) (hi := hi) ⟨Q, σ, β, d, hQ, hd, b0, b1, hz⟩ hlt
        (fun f h => hf t ht (by omega) f ((fol_iff D.n5 (D.cells t)).2 h)) fun b l hl => (ih b l hl).1⟩

/-- Heights of the frame between `lo` and `hi`, targets of the followers from `lo - F` on: then all heights are within
`hi - lo + F + 2 κ + 2` of `lo - F`. -/
theorem all_near (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {lo hi F : ℝ} (hF : 0 ≤ F)
    (h0 : ∀ i, lo ≤ (plc r α c 0 i).2 ∧ (plc r α c 0 i).2 ≤ hi) (hfl : ∀ t ≤ T, ∀ f, Fol e f → lo - F ≤ (tgt r α c t f).2) :
    ∀ t ≤ T, ∀ i, |(plc r α c t i).2 - (lo - F)| ≤ hi - lo + F + 2 * (palette w.1.col).card + 2 := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨hFr0, h00⟩ := SevenFirstTargets.start_framed D.adm D.n5 hFr
  have ta : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [h00]
  have low : ∀ t ≤ T, ∀ f, Fol e f → lo - F ≤ (plc r α c t f).2 := fun t => by
    induction t with
    | zero => intro _ f _; linarith [(h0 f).1]
    | succ t ih =>
      intro h f hf
      rcases D.event t f with ⟨β, b0, b1, e1, -⟩ | ⟨e1, -⟩
      · have e1 : plc r α c (t + 1) f = _ := e1
        rw [e1, part_snd]; exact le_mix b0 b1 (ih (by omega) f hf) (hfl t (by omega) f hf)
      · have e1 : plc r α c (t + 1) = _ := e1
        rw [e1]; exact ih (by omega) f hf
  have foll : ∀ t, 0 ≤ t → t ≤ T → ∀ f, Fol e f → lo - F ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ hi + (palette w.1.col).card :=
    fun t _ h f hf => by
      have := (SevenRiseEven.rise_every D.pos D.adm D.n5 D.two hFr0 (Ξ₀ := hi) (fun f _ => by rw [ta]; exact ⟨(h0 f).2, (h0 f).2⟩)
        (Nat.zero_le t) ((fol_iff D.n5 (D.cells t)).1 hf)).1
      exact ⟨low t h f hf, by linarith⟩
  have lead := lead_band D foll fun b l _ => by
    rw [ta]
    have := h0 l
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  intro t ht i
  have hlh : lo ≤ hi := (h0 i).1.trans (h0 i).2
  rcases Settle.inner_or D.n5 (D.cells t) i with h | ⟨b, h⟩
  · have := foll t (Nat.zero_le t) ht i ((fol_iff D.n5 (D.cells t)).2 h)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have := (lead t (Nat.zero_le t) ht b i h).1
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A good view or the end, from the frame, with a floor for the followers** as the only hypothesis on the run. -/
theorem view_or_over_floor (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {lo hi F d : ℝ} {N M : ℕ}
    (hF : 0 ≤ F) (h0 : ∀ i, lo ≤ (placesAt r α c 0 i).2 ∧ (placesAt r α c 0 i).2 ≤ hi)
    (hfl : (∀ t ≤ T, ¬ Over r α c t) → ∀ t ≤ T, ∀ f, Fol e f → lo - F ≤ (aimsAt r α c t f).2)
    (hd0 : 0 < d) (hd1 : d ≤ δ / α) (hd2 : d ≤ 1 / 2)
    (hN : 2 * (hi - lo + F + 2 * (palette w.1.col).card + 2) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hM : 2 * (hi - lo + F + 2 * (palette w.1.col).card + 2) + (palette w.1.col).card + 4 / 3 ≤ M * d)
    (hE : r.EpochsBetween (wideEpochs N M) s T) (hl : Leads (placesAt r α c s) b' l') :
    (∃ t ≤ T, Over r α c t) ∨ (∃ t, s ≤ t ∧ t ≤ T ∧ ∃ H, HomeX (placesAt r α c t) H) ∨
      ∃ t, s ≤ t ∧ t < T ∧ r.Looks t l' ∧ Snd w.1.col (placesAt r α c t) l' := by
  by_cases hO : ∃ t ≤ T, Over r α c t
  · exact .inl hO
  have near := all_near D hFr hF h0 (hfl fun t h h' => hO ⟨t, h, h'⟩)
  exact view_or_over_wide D hFr (fun t _ h => near t h) hd0 hd1 hd2 hN hM hE hl

/-- **Without any hypothesis on the run: a good view, a homecoming, the end, or everybody was lowered `k` times.**  Every even team, every
frame, every `k`: within `wideEpochs N M` epochs after `s` the start is over, or there is a homecoming, or the leader `l'` has a good view, or
every follower got, before `T`, at `k` different times a new target below its place. -/
theorem view_or_over_or_turns (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (k : ℕ) {lo hi d : ℝ} {N M : ℕ}
    (h0 : ∀ i, lo ≤ (placesAt r α c 0 i).2 ∧ (placesAt r α c 0 i).2 ≤ hi) (hd0 : 0 < d) (hd1 : d ≤ δ / α) (hd2 : d ≤ 1 / 2)
    (hN : 2 * (hi - lo + ((k : ℝ) + 1) * ((palette w.1.col).card + 1 / 2) + 2 * (palette w.1.col).card + 2) +
      2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hM : 2 * (hi - lo + ((k : ℝ) + 1) * ((palette w.1.col).card + 1 / 2) + 2 * (palette w.1.col).card + 2) +
      (palette w.1.col).card + 4 / 3 ≤ M * d)
    (hE : r.EpochsBetween (wideEpochs N M) s T) (hl : Leads (placesAt r α c s) b' l') :
    (∃ t ≤ T, Over r α c t) ∨ (∃ t, s ≤ t ∧ t ≤ T ∧ ∃ H, HomeX (placesAt r α c t) H) ∨
      (∃ t, s ≤ t ∧ t < T ∧ r.Looks t l' ∧ Snd w.1.col (placesAt r α c t) l') ∨
      ∀ f, Fol e f → ∃ τ : ℕ → ℕ, (∀ j < k, τ j < T ∧ aimsAt r α c (τ j + 1) f ≠ aimsAt r α c (τ j) f ∧
        (aimsAt r α c (τ j + 1) f).2 < (placesAt r α c (τ j) f).2) ∧ ∀ i j, i < j → j < k → τ i < τ j := by
  by_cases hT : ∀ f, Fol e f → ∃ τ : ℕ → ℕ, (∀ j < k, τ j < T ∧ aimsAt r α c (τ j + 1) f ≠ aimsAt r α c (τ j) f ∧
      (aimsAt r α c (τ j + 1) f).2 < (placesAt r α c (τ j) f).2) ∧ ∀ i j, i < j → j < k → τ i < τ j
  · exact .inr (.inr (.inr hT))
  push Not at hT
  obtain ⟨f, hf, hT⟩ := hT
  obtain ⟨hFr0, h00⟩ := SevenFirstTargets.start_framed D.adm D.n5 hFr
  have inn := fun {f} (hf : Fol e f) => (fol_iff D.n5 (D.cells 0)).1 hf
  refine (view_or_over_floor D hFr (F := ((k : ℝ) + 1) * ((palette w.1.col).card + 1 / 2)) (by positivity) h0
    (fun hOv t ht g hg => ?_) hd0 hd1 hd2 hN hM hE hl).imp_right (Or.imp_right .inl)
  by_contra hlt
  obtain ⟨τ, a1, a2⟩ := SevenDrift.turns D.pos D.adm D.n5 D.two hFr0 h00 (fun j => (h0 j).1) (T := t) (fun s hs hC =>
    SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv (hs.le.trans ht) (SevenMixed.wait_x.1 hC)) (k := k) (inn hg) (inn hf)
    (not_le.1 hlt)
  obtain ⟨i, j, h1, h2, h3⟩ := hT τ fun j hj => ⟨(a1 j hj).1.trans_le ht, (a1 j hj).2⟩
  exact absurd (a2 i j h1 h2) (not_lt.2 h3)

/-- **From the open floor `SevenDrift.LowWide`**: a bound for all frames of the height `hi - lo` that does not depend on the run. -/
theorem view_or_over_of_lowWide {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hL : SevenDrift.LowWide C₁ C₂) (D : Even r α c e)
    (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {lo hi d : ℝ} {N M : ℕ}
    (h0 : ∀ i, lo ≤ (placesAt r α c 0 i).2 ∧ (placesAt r α c 0 i).2 ≤ hi) (hd0 : 0 < d) (hd1 : d ≤ δ / α) (hd2 : d ≤ 1 / 2)
    (hN : 2 * (hi - lo + (C₁ * (palette w.1.col).card + C₂) + 2 * (palette w.1.col).card + 2) +
      2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hM : 2 * (hi - lo + (C₁ * (palette w.1.col).card + C₂) + 2 * (palette w.1.col).card + 2) +
      (palette w.1.col).card + 4 / 3 ≤ M * d)
    (hE : r.EpochsBetween (wideEpochs N M) s T) (hl : Leads (placesAt r α c s) b' l') :
    (∃ t ≤ T, Over r α c t) ∨ (∃ t, s ≤ t ∧ t ≤ T ∧ ∃ H, HomeX (placesAt r α c t) H) ∨
      ∃ t, s ≤ t ∧ t < T ∧ r.Looks t l' ∧ Snd w.1.col (placesAt r α c t) l' := by
  have hα := hFr.1
  refine view_or_over_floor D hFr (F := C₁ * (palette w.1.col).card + C₂) (by positivity) h0 (fun hOv t ht f hf => ?_)
    hd0 hd1 hd2 hN hM hE hl
  have h1 := hL δ D.pos w D.n5 D.two r D.adm α c hFr (lo * α) (fun i => by
    have h1 : lo ≤ (spot w.1.n α c 0 (r.posAt 0 i)).2 := (h0 i).1
    rwa [SevenDrift.unit_height, start_at D.adm, le_div_iff₀ hα] at h1) t (fun s hs => ⟨fun h => hOv s (hs.le.trans ht) (.inl h), fun hC =>
      SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv (hs.le.trans ht) (SevenMixed.wait_x.1 hC)⟩) f
    ((fol_iff D.n5 (D.cells t)).1 hf)
  show _ ≤ (spot w.1.n α c 0 (aimAt r t f)).2
  rw [SevenDrift.unit_height, le_div_iff₀ hα, sub_mul]
  exact h1

/-! ## `Rests` ends for `Varied` teams -/

/-- **While `Rests` holds, a leader has a good view in every `viewEpochs N` epochs**, or the start is over: `Varied` teams, no `Full`, any start.
`R₀` bounds the heights of the leaders at the time `s`. -/
theorem view_of_rests (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col) {N a d : ℕ} {R₀ : ℝ}
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (hS : SevenRowGroups.Rests r α c e Ξ s)
    (hL : ∀ b l, Leads (placesAt r α c s) b l →
      |(placesAt r α c s l).2 - Ξ| ≤ R₀ ∧ |(aimsAt r α c s l).2 - Ξ| ≤ R₀)
    (hN : 2 * (R₀ + 2 * (palette w.1.col).card + 2) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (h1 : s ≤ a) (h2 : d ≤ T) (h3 : r.EpochsBetween (viewEpochs N) a d) (hl : Leads (plc r α c a) b' l') :
    ∃ t, a ≤ t ∧ t < d ∧ SevenGoodViews.GoodLook r α c t l' := by
  have hrest := SevenRowGroups.rests_on D hFr hR hOv hS
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hR0 : 0 ≤ R₀ := by
    obtain ⟨b, l, h⟩ := Settle.lead_ex D.n5 (D.cells s)
    exact (abs_nonneg _).trans (hL b l h).1
  have span : ∀ t, s ≤ t → t ≤ T → ∀ f, Fol e f → Ξ - (palette w.1.col).card - 1 ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ Ξ :=
    fun t t1 t2 f hf => near_span (rk_pos (mem_palette w.1.col f)) (rk_le _ _) ((hrest t t1 t2).place.near f hf)
  have band := lead_band D (lo := Ξ - (palette w.1.col).card - 1 - R₀) (hi := Ξ + R₀) (fun t t1 t2 f hf => by
      have := span t t1 t2 f hf
      exact ⟨by linarith, by linarith⟩) fun b l h => by
    obtain ⟨k1, k2⟩ := hL b l h
    have k1 : -R₀ ≤ (plc r α c s l).2 - Ξ ∧ (plc r α c s l).2 - Ξ ≤ R₀ := abs_le.1 k1
    have k2 : -R₀ ≤ (tgt r α c s l).2 - Ξ ∧ (tgt r α c s l).2 - Ξ ≤ R₀ := abs_le.1 k2
    exact ⟨⟨by linarith [k1.1], by linarith [k1.2]⟩, by linarith [k2.1], by linarith [k2.2]⟩
  have ad := epochs_le h3
  obtain ⟨b, hb⟩ := exists_base w.1.n
  obtain ⟨g, -, -, -, hg, -⟩ := hR.two hb l'
  rcases SevenRowsReach.look_or_over D hFr (N := N) (V := Ξ - (palette w.1.col).card - 1) (R := R₀ + 2 * (palette w.1.col).card + 2)
      ⟨g, hg.1.1⟩ (fun t t1 t2 f hf => by
        have := span t (by omega) (by omega) f hf
        exact ⟨this.1, by have := this.2; change (plc r α c t f).2 ≤ _; linarith⟩) (fun t t1 t2 i => by
        change |(plc r α c t i).2 - _| ≤ _
        rcases Settle.inner_or D.n5 (D.cells t) i with h | ⟨b, h⟩
        · have := span t (by omega) (by omega) i ((fol_iff D.n5 (D.cells t)).2 h)
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · have := (band t (by omega) (by omega) b i h).1
          exact abs_le.2 ⟨by linarith, by linarith⟩) hN h3 hl with ⟨t, h4, h5⟩ | ⟨t, h4, h5, H, h6⟩ | ⟨t, h4, h5, h6, h7⟩
  · exact absurd h5 (hOv t (h4.trans h2))
  · exact absurd h6 (SevenRowGroups.no_homing D.n5 (D.cells t) (hrest t (by omega) (by omega)).place hR H)
  · exact ⟨t, h4, h5, h6, h7⟩

/-- **`Rests` ends when no follower has the colour of a leader**: `Varied` teams.  The steps are those of `SevenRestsShared.over_of_alone`, with the
view of `view_of_rests`. -/
theorem over_of_alone (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col)
    (hM : Alone e w.1.col) {R₀ : ℝ} {N : ℕ} (hL : ∀ b l, Leads (placesAt r α c s) b l →
      |(placesAt r α c s l).2 - Ξ| ≤ R₀ ∧ |(aimsAt r α c s l).2 - Ξ| ≤ R₀)
    (hN : 2 * (R₀ + 2 * (palette w.1.col).card + 2) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hS : SevenRowGroups.Rests r α c e Ξ s) (hE : r.EpochsBetween (sharedEpochs w.1.n N (SevenStartEnds.size δ w.1)) s T) :
    ∃ t ≤ T, Over r α c t := by
  by_contra hno
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hno ⟨t, h, h'⟩
  have hrest := SevenRowGroups.rests_on D hFr hR hOv hS
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells s)
  obtain ⟨b', l', DD⟩ := duo_of D hl
  have O : Held r α c e Ξ b' b l' l s T := ⟨DD, hR, hM, hrest,
    fun t h => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv h⟩
  have view : ∀ {a d : ℕ} {β p}, s ≤ a → d ≤ T → r.EpochsBetween (viewEpochs N) a d → (∀ t, Leads (plc r α c t) β p) →
      ∃ t, a ≤ t ∧ t < d ∧ SevenGoodViews.GoodLook r α c t p := fun h1 h2 h3 hp => view_of_rests D hFr hR hOv hS hL hN h1 h2 h3 (hp _)
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add _ hE
  obtain ⟨m₂, E₂, E₃⟩ := epochs_add _ E₂
  obtain ⟨m₃, E₃, E₄⟩ := epochs_add _ E₃
  have s1 := epochs_le E₁
  have s2 := epochs_le E₂
  have s3 := epochs_le E₃
  have s4 := epochs_le E₄
  obtain ⟨m, E₂, hm⟩ := E₂
  have hm : m ≤ m₂ := hm
  obtain ⟨t₀, a1, a2, a3⟩ := view le_rfl (by omega) E₁ DD.lead
  obtain ⟨t₀', a1', a2', a3'⟩ := view le_rfl (by omega) E₁ DD.lead'
  obtain ⟨u, c1, c2, c3⟩ := view (by omega) le_rfl E₄ DD.lead
  obtain ⟨u', c1', c2', c3'⟩ := view (by omega) le_rfl E₄ DD.lead'
  have k := O.lead_kept a1 a3 c2.le c3
  have k' := O.symm.lead_kept a1' a3' c2'.le c3'
  have Q : Tame r α c e Ξ b' b l' l m₂ m₃ := by
    refine ⟨⟨DD, hR, hM, fun t h1 h2 => hrest t (by omega) (by omega), fun t h => O.noWait t (by omega)⟩,
      fun t h1 h2 => k t (by omega) (by omega), fun t h1 h2 => k' t (by omega) (by omega), fun t h1 h2 f hf => ?_⟩
    exact SevenSeenOver.settle (P := fun t => Btw ((tgt r α c t f).2 - rowOf w.1.col Ξ f) (gap w.1.col (plc r α c t) Ξ f)) E₂ f
      (by omega : m ≤ m₃) (fun v b1 b2 hP => SevenRestsShared.foll_next O (by omega) (by omega)
        (SevenRestsShared.kept_inside DD (k v (by omega) (by omega)) (k' v (by omega) (by omega))) hf hP) t (by omega) h2
  have hR0 : 0 ≤ R₀ := (abs_nonneg _).trans (hL b l hl).1
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN' : 1 ≤ (N : ℝ) * (δ / α) := by
    have := DD.step_pos
    linarith
  obtain ⟨τ, t0, t1, t2⟩ := SevenGoodViews.blocks (N + w.1.n + 3) E₃
  have up : ∀ i j, i ≤ j → j ≤ N + w.1.n + 3 → τ i ≤ τ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (epochs_le (t1 j (by omega)))
  have hrange := SevenRestsShared.phi_range (Q.mono (T' := τ (N + w.1.n + 3)) le_rfl t2) (by have := up 0 _ (Nat.zero_le _) le_rfl; omega) hN'
  rw [← t0] at hrange
  obtain ⟨j, hj, hst⟩ := SevenRestsShared.small_step (F := fun j => SevenRestsShared.phi r α c e Ξ b' b l' l (τ j)) hrange
  have b1 : m₂ ≤ τ j := by have := up 0 j (Nat.zero_le _) hj.le; omega
  have b2 : τ (j + 1) ≤ m₃ := (up (j + 1) _ hj le_rfl).trans t2
  have P := SevenRestsShared.steady_of Q b1 (up j (j + 1) (by omega) hj) b2 hst
  obtain ⟨n₁, F₁, F₂⟩ := epochs_add _ (t1 j hj)
  obtain ⟨n₂, F₂, F₃⟩ := epochs_add _ F₂
  have r1 := epochs_le F₁
  have r2 := epochs_le F₂
  have r3 := epochs_le F₃
  obtain ⟨g, d1, d2, d3⟩ := view (by omega) (by omega) F₁ DD.lead
  obtain ⟨g', d1', d2', d3'⟩ := view (by omega) (by omega) F₁ DD.lead'
  obtain ⟨v, e1, e2, e3⟩ := view (by omega) (by omega) F₃ DD.lead
  obtain ⟨v', e1', e2', e3'⟩ := view (by omega) (by omega) F₃ DD.lead'
  obtain ⟨t, h1, h2⟩ := P.ends hFr (by have := varied_ten D.n5 D.even hR; omega) d1 d2.le d3 d1' d2'.le d3' e1 e2 e3 e1' e2' e3' F₂
  exact hOv t (by omega) h2

/-- **`Rests` ends when every colour is on a follower**: `Varied` teams.  The steps are those of `SevenRestsOver.over_of_rests`. -/
theorem over_of_shown (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col)
    (hM : Shown e w.1.col) {R₀ : ℝ} {N : ℕ} (hL : ∀ b l, Leads (placesAt r α c s) b l →
      |(placesAt r α c s l).2 - Ξ| ≤ R₀ ∧ |(aimsAt r α c s l).2 - Ξ| ≤ R₀)
    (hN : 2 * (R₀ + 2 * (palette w.1.col).card + 2) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hS : SevenRowGroups.Rests r α c e Ξ s) (hE : r.EpochsBetween (SevenRestsOver.restEpochs N (SevenStartEnds.size δ w.1)) s T) :
    ∃ t ≤ T, Over r α c t := by
  by_contra hno
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hno ⟨t, h, h'⟩
  have hrest := SevenRowGroups.rests_on D hFr hR hOv hS
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells s)
  obtain ⟨b', l', DD⟩ := duo_of D hl
  have O : Still r α c e Ξ b' b l' l s T := ⟨DD, hR, hM, fun t h1 h2 => (hrest t h1 h2).place,
    fun t h => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv h⟩
  have view : ∀ {a d : ℕ} {β p}, s ≤ a → d ≤ T → r.EpochsBetween (viewEpochs N) a d → Leads (plc r α c a) β p →
      ∃ t, a ≤ t ∧ t < d ∧ SevenGoodViews.GoodLook r α c t p := fun h1 h2 h3 hp => view_of_rests D hFr hR hOv hS hL hN h1 h2 h3 hp
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add _ hE
  obtain ⟨m₂, E₂, E₃⟩ := epochs_add _ E₂
  have s1 := epochs_le E₁
  have s2 := epochs_le E₂
  have s3 := epochs_le E₃
  obtain ⟨τ, t0, t1, t2⟩ := SevenGoodViews.blocks (2 * N + 1) E₂
  have step : ∀ j < 2 * N + 1, τ j ≤ τ (j + 1) := fun j hj => epochs_le (t1 j hj)
  have up : ∀ i j, i ≤ j → j ≤ 2 * N + 1 → τ i ≤ τ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (step j (by omega))
  have hR0 : 0 ≤ R₀ := (abs_nonneg _).trans (hL b l hl).1
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN' : ((palette w.1.col).card : ℝ) + 1 ≤ N * (δ / α) := by
    have := DD.step_pos
    linarith
  have count : ∀ {β β' p p'}, Still r α c e Ξ β β' p p' s T →
      ((Finset.range (2 * N + 1)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t p).card ≤ N := fun O' => by
    obtain ⟨t₀, a1, a2, a3⟩ := view le_rfl (by omega) E₁ (O'.duo.lead s)
    obtain ⟨u, a4, a5, a6⟩ := view (by omega) le_rfl E₃ (O'.duo.lead m₂)
    exact O'.bad_blocks a1 a3 a5.le a6 (by omega) step (t2.trans a4) hN'
  have c1 := count O
  have c2 := count O.symm
  have hsub : Finset.range (2 * N + 1) ⊆
      ((Finset.range (2 * N + 1)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t l') ∪
      ((Finset.range (2 * N + 1)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t l) := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    by_contra hcon
    rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hcon
    have b1 : s ≤ τ j := by have := up 0 j (Nat.zero_le _) hj'.le; omega
    have b2 : τ (j + 1) ≤ T := by have := up (j + 1) _ hj' le_rfl; omega
    obtain ⟨t, h1, h2⟩ := SevenRestsOver.over_of_clean (O.mono b1 b2) hFr (by have := varied_ten D.n5 D.even hR; omega) (t1 j hj')
        fun t a1 a2 β p hp hk => by
      by_contra hB
      rcases DD.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hcon.1 ⟨hj, t, a1, a2, hk, hB⟩
      · exact hcon.2 ⟨hj, t, a1, a2, hk, hB⟩
    exact hOv t (h1.trans b2) h2
  have h4 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at h4
  omega

/-- **`Rests` ends, for every `Varied` team of even size**, `Full` or not, from every frame: at most `allEpochs n N size` epochs after a time
with `Rests` the start is over.  `R₀` bounds the heights of the leaders above and below `Ξ` at that time. -/
theorem over_of_rests (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col)
    {R₀ : ℝ} {N : ℕ} (hL : ∀ b l, Leads (placesAt r α c s) b l →
      |(placesAt r α c s l).2 - Ξ| ≤ R₀ ∧ |(aimsAt r α c s l).2 - Ξ| ≤ R₀)
    (hN : 2 * (R₀ + 2 * (palette w.1.col).card + 2) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hS : SevenRowGroups.Rests r α c e Ξ s) (hE : r.EpochsBetween (allEpochs w.1.n N (SevenStartEnds.size δ w.1)) s T) :
    ∃ t ≤ T, Over r α c t := by
  by_cases hM : Shown e w.1.col
  · exact over_of_shown D hFr hR hM hL hN hS (epochs_fewer hE (le_max_left _ _))
  · exact over_of_alone D hFr hR (SevenRestsShared.alone_of_not_shown D hM) hL hN hS (epochs_fewer hE (le_max_right _ _))

end runs

end SevenNotFull

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
