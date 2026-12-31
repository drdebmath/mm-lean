module

public import MobilityMatters.Survey.Separation.Async.SevenInsideReturns
public import MobilityMatters.Survey.Separation.Async.SevenEvenClimb

@[expose] public section

/-!
# Seventh revision for `separation/async`: `Ξ` does not change while the start is not over

Hub task 7225, after 7220 (`Async/SevenColumnReturns.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of
Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision**
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey
row is booked.

`SevenColumnReturns.stretch_returns` bounds the returns of a leader by `K (3 n + 6)`, where `K` counts the stretches in which
the followers rest on the rows of one `Ξ`.  A stretch can end for three reasons: `Ξ` changes, a follower is served away from
its row, or a follower gives a last signal.  **Here the first two never happen**, under the hypotheses below, so they add
nothing to `K` (read off the theorems below; no theorem here puts this into `stretch_returns`).  **`K` itself is neither bounded
nor shown to be unbounded**: the last signals are not counted here.

| source | Lean | status |
|---|---|---|
| ours, S3 repaired, on pp. 187-189 | `SevenSlowReturns.SpacedReturns`, `SevenSlowReturns.SlowReturns` | STATED ONLY, **OPEN** |
| ours: every sound view reads the same `Ξ` | `SevenRowGroups.sound_xi`, `SevenRowGroups.varied_xi` | PROVED; `Close`, `Rich`; or `Close`, `Varied`, even `n` |
| ours, on the signal points of p. 188: from a quiet point every signal calls a follower to its own row | `SevenRowGroups.Quiet.right` | PROVED; even `n` |
| ours: a leader at a quiet point goes on a calm way, in good and in bad views | `SevenRowGroups.lead_calm` | PROVED; `Close`, `Varied`, even `n` |
| ours: a good view makes the leader calm, whatever its old target was | `SevenRowGroups.calm_after`, `SevenRowGroups.rests_of_looks` | PROVED; `Close`, `Varied`, even `n`, before `Over` |
| ours: a follower stays within `1/4` of its row, a far one on it | `SevenRowGroups.foll_close` | PROVED; `Close`, `Varied`, quiet leaders, even `n`, the break not complete |
| ours: `Ξ` never changes and nobody is served away from its row | `SevenRowGroups.xi_fixed`, `SevenRowGroups.rows_same` | PROVED; `Rests` at one time, `Varied`, even `n`, before `Over` |
| ours: who is off its row is the closest of its colour for some base | `SevenRowGroups.off_closest` | PROVED; the same |

**Hypotheses, all of them.**  The run theorems ask for `0 < δ`, an admitted run, `5 ≤ n`, two colours, even `n` and the frame of
the start (`IsFrame`; all in `SevenCalls.Even`, `SevenCalls.even_of`), and that the start is not over (`Over`) up to the time in
question.  Further:

* `Rich`: in each half two colours have three far followers each; `far` means not the closest one of its colour for any base.
* `Varied` (task 7401), weaker (`Rich.varied`): in each half at least two far followers have another colour than `c`, for every colour `c`.
  For `Rich`, five followers of each of two colours in a half are enough (`rich_of_five`).  `Rich` is much stronger than `TwoOwn` of task 7220 and
  needs `n ≥ 22` with five of each.
* `Rests`, at **one** time `s`: places and targets of the followers are within `1/4` of the rows of `Ξ`, those of the far ones
  on them, and the ways of both leaders are `Calm`: they meet no signal point that would call a follower to a wrong row.
  `Calm` is no restriction once each leader has had one good view while the followers are near the rows (`rests_of_looks`).
  That a run reaches such a time is not proved, and no example of a run with `Rich` and `Rests` before `Over` is given.

`Rich`, `Varied`, `Calm` and even `n` are gaps of our proof, not restrictions of the paper.  No open and no refuted statement is used: not
`PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `InsideEnds`, `CrossEnds`, `StartEnds`, `StartLength`.

## Why

1. A sound view under `Ξ'` leaves at most one follower of a half between its row and `Ξ'` (a signal point tells column and rank,
   `signals_decode`), or only one colour is off its rows.  Two far followers of each of two colours then fix `Ξ' = Ξ`.
2. A wrong signal needs the leader exactly on the inner lower quarter circle of radius `1/3` about `(b, Ξ)`.  In a good view it
   goes to `(b, Ξ)`, along the base column, along the ray of a follower, or out; in a bad view out at its own height, or down
   if it is `3/4` or more below `Ξ`.  None of these ways meets the circle, except at the true signal point of a follower.
3. So a signal calls a follower only to its own row, and in the final phase only the closest of a colour moves, by `1/4`.

**Search before the proof** (evidence, no proof): exact arithmetic, `(n, K) = (6, 2), (6, 3), (8, 2)` with `K` colours, 16 random
runs, about 11 million events.  No change of `Ξ` was found between two good views on rows before the start was over.  There were
about 25000 wrong calls from the rows by leaders with old targets: this is why `Calm` is asked.  These `n` are too small for `Rich`.

## What is left (a flat list)

1. Even `n`: a bound on the last signals between two returns, or a run in which they do not end.
2. Even `n`: a leader whose old target goes through a wrong signal point and that has had no good view yet (`Calm` fails).
3. Halves in which fewer than two colours have three far followers (`Rich` fails) and that are not `Varied`, so all small `n`.
4. Odd `n`.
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

namespace SevenRowGroups

open Settle (Cells le_mix mix_le)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd Toward)
open SevenReturns (offs_end offs_mix offs_inj sign_sq offs_half offs_out unsound_goes)

/-! ## Followers that never have to give a last signal -/

section groups

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b b' Ξ v : ℝ} {i l f g g' : Fin n}

/-- The column of the robot `f`. -/
def colOf (e : Fin n ≃ Fin n) (f : Fin n) : ℝ := ((e f : Fin n) : ℕ) - half n

/-- `f` is a follower, told from its column. -/
def Fol (e : Fin n ≃ Fin n) (f : Fin n) : Prop := ¬ Base n (colOf e f)

/-- The follower `f` is for no base the closest one of its colour. -/
def Far (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (f : Fin n) : Prop :=
  Fol e f ∧ ∀ b, Base n b → ∃ g, Fol e g ∧ col g = col f ∧ |colOf e g - b| < |colOf e f - b|

/-- `f` is far and in the half of `b`. -/
def Ex (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b : ℝ) (f : Fin n) : Prop := Far e col f ∧ Own b (colOf e f)

/-- **In each half two colours have at least three far followers each.** -/
def Rich (e : Fin n ≃ Fin n) (col : Fin n → Fin m) : Prop :=
  ∀ b, Base n b → ∃ c c', c ≠ c' ∧ 3 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card ∧
    3 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c').card

theorem Rich.pick (h : Rich e col) (hb : Base n b) (i : Fin n) : ∃ g₁ g₂ g₃ g₄, (g₁ ≠ i ∧ g₂ ≠ i ∧ g₃ ≠ i ∧ g₄ ≠ i) ∧
    (g₁ ≠ g₂ ∧ g₃ ≠ g₄) ∧ (col g₂ = col g₁ ∧ col g₄ = col g₃ ∧ col g₁ ≠ col g₃) ∧
    Ex e col b g₁ ∧ Ex e col b g₂ ∧ Ex e col b g₃ ∧ Ex e col b g₄ := by
  obtain ⟨c, c', hne, h1, h2⟩ := h b hb
  have two : ∀ c, 3 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card →
      ∃ g g', g ≠ i ∧ g' ≠ i ∧ g ≠ g' ∧ (Ex e col b g ∧ col g = c) ∧ Ex e col b g' ∧ col g' = c := fun c h => by
    have h1 : 1 < ((Finset.univ.filter fun f => Ex e col b f ∧ col f = c).erase i).card := by
      have := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun f => Ex e col b f ∧ col f = c) (a := i)
      omega
    obtain ⟨g, hg, g', hg', hgg⟩ := Finset.one_lt_card.1 h1
    rw [Finset.mem_erase, Finset.mem_filter] at hg hg'
    exact ⟨g, g', hg.1, hg'.1, hgg, hg.2.2, hg'.2.2⟩
  obtain ⟨g₁, g₂, a1, a2, a3, ⟨a4, a5⟩, a6, a7⟩ := two c h1
  obtain ⟨g₃, g₄, b1, b2, b3, ⟨b4, b5⟩, b6, b7⟩ := two c' h2
  exact ⟨g₁, g₂, g₃, g₄, ⟨a1, a2, b1, b2⟩, ⟨a3, b3⟩, ⟨a7.trans a5.symm, b7.trans b5.symm, by rw [a5, b5]; exact hne⟩,
    a4, a6, b4, b6⟩

/-- **In each half at least two far followers have another colour than `c`**, for every colour `c`: weaker than `Rich` (`Rich.varied`), and enough for
the lemmas on followers near their rows. -/
def Varied (e : Fin n ≃ Fin n) (col : Fin n → Fin m) : Prop :=
  ∀ b, Base n b → ∀ c, 2 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f ≠ c).card

theorem Rich.varied (h : Rich e col) : Varied e col := fun b hb c => by
  obtain ⟨a, a', hne, h1, h2⟩ := h b hb
  have key : ∀ a, a ≠ c → 3 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = a).card →
      2 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f ≠ c).card := fun a ha h3 => by
    refine le_trans (by omega) (Finset.card_le_card (s := Finset.univ.filter fun f => Ex e col b f ∧ col f = a) fun f hf => ?_)
    obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 hf
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a1, by rw [a2]; exact ha⟩
  by_cases hc : a = c
  · exact key a' (fun h => hne (hc.trans h.symm)) h2
  · exact key a hc h1

instance : Coe (Rich e col) (Varied e col) := ⟨Rich.varied⟩

/-- Two far followers of different colours in a half, neither of them `i`. -/
theorem Varied.two (h : Varied e col) (hb : Base n b) (i : Fin n) :
    ∃ g g', (g ≠ i ∧ g' ≠ i) ∧ col g ≠ col g' ∧ Ex e col b g ∧ Ex e col b g' := by
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (lt_of_lt_of_le zero_lt_two (h b hb (col i)))
  obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 hg
  have h1 : 0 < ((Finset.univ.filter fun f => Ex e col b f ∧ col f ≠ col g).erase i).card := by
    have := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun f => Ex e col b f ∧ col f ≠ col g) (a := i)
    have := h b hb (col g)
    omega
  obtain ⟨g', hg'⟩ := Finset.card_pos.1 h1
  obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hg'
  obtain ⟨-, b3, b4⟩ := Finset.mem_filter.1 b2
  exact ⟨g, g', ⟨fun h => a2 (congrArg col h), b1⟩, fun h => b4 h.symm, a1, b3⟩

theorem col_inj (h : colOf e f = colOf e g) : f = g := by
  unfold colOf at h
  have h : (((e f : Fin n) : ℕ) : ℝ) = ((e g : Fin n) : ℕ) := by linarith
  exact e.injective (Fin.ext (by exact_mod_cast h))

theorem on_col (f : Fin n) : OnCol n (colOf e f) := ⟨(e f : ℕ), (e f).isLt, rfl⟩

theorem half_pos (hn : 5 ≤ n) : 0 < half n := by
  have hr5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  rw [hh]; linarith

theorem ne_zero (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) : b ≠ 0 := by
  have := half_pos hn
  rcases (base_even hodd).1 hb with rfl | rfl <;> intro h <;> linarith

/-- For even `n` the distance to a base tells the follower. -/
theorem dist_inj (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb' : Base n b') (h : |colOf e f - b'| = |colOf e g - b'|) : f = g := by
  have h0 := half_pos hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have range : ∀ f, -half n ≤ colOf e f ∧ colOf e f ≤ half n := fun f => by
    have h1 : (0 : ℝ) ≤ ((e f : Fin n) : ℕ) := Nat.cast_nonneg _
    have h2 : (((e f : Fin n) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (e f).isLt
    unfold colOf
    constructor <;> linarith
  obtain ⟨f1, f2⟩ := range f
  obtain ⟨g1, g2⟩ := range g
  refine col_inj (e := e) ?_
  rcases (base_even hodd).1 hb' with rfl | rfl
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h; linarith

/-- **Five followers of a colour in a half are enough for three far ones**: at most one is the closest for each base. -/
theorem far_of_five (hn : 5 ≤ n) (hodd : ¬ Odd n) {c : Fin m}
    (h : 5 ≤ (Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ col f = c).card) :
    3 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card := by
  set F := Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ col f = c with hF
  set A : ℝ → Finset (Fin n) := fun b₀ => F.filter fun f => ∀ g, Fol e g → col g = c → |colOf e f - b₀| ≤ |colOf e g - b₀| with hA
  have one : ∀ b₀, Base n b₀ → (A b₀).card ≤ 1 := fun b₀ hb₀ => by
    refine Finset.card_le_one.2 fun f hf g hg => ?_
    rw [hA] at hf hg
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
    exact dist_inj hn hodd hb₀ (le_antisymm (hf.2 g hg.1.1.1 hg.1.2) (hg.2 f hf.1.1.1 hf.1.2))
  have hsub : F ⊆ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c) ∪ (A (half n) ∪ A (-half n)) := fun f hf => by
    by_cases h1 : f ∈ A (half n)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
    by_cases h2 : f ∈ A (-half n)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
    refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    have hf' := hf
    rw [hF, Finset.mem_filter] at hf'
    obtain ⟨-, ⟨f1, f2⟩, f3⟩ := hf'
    refine ⟨⟨⟨f1, fun b₀ hb₀ => ?_⟩, f2⟩, f3⟩
    have h3 : f ∉ A b₀ := by rcases (base_even hodd).1 hb₀ with rfl | rfl <;> assumption
    rw [hA, Finset.mem_filter] at h3
    by_contra hcon
    refine h3 ⟨hf, fun g hg hgc => ?_⟩
    by_contra hlt
    exact hcon ⟨g, hg, hgc.trans f3.symm, not_le.1 hlt⟩
  have h1 := one _ ((base_even hodd).2 (.inl rfl))
  have h2 := one _ ((base_even hodd).2 (.inr rfl))
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le (Finset.univ.filter fun f => Ex e col b f ∧ col f = c) (A (half n) ∪ A (-half n))
  have h5 := Finset.card_union_le (A (half n)) (A (-half n))
  omega

/-- **Two colours with five followers each, in each half, are enough.** -/
theorem rich_of_five (hn : 5 ≤ n) (hodd : ¬ Odd n) (h : ∀ b, Base n b → ∃ c c', c ≠ c' ∧
    5 ≤ (Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ col f = c).card ∧
    5 ≤ (Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ col f = c').card) : Rich e col := fun b hb => by
  obtain ⟨c, c', hne, h1, h2⟩ := h b hb
  exact ⟨c, c', hne, far_of_five hn hodd h1, far_of_five hn hodd h2⟩

theorem fol_iff (hn : 5 ≤ n) (hc : Cells x e) : Fol e f ↔ Inner n (x f).1 := (Settle.inner_iff hn hc).symm

theorem at_col (hn : 5 ≤ n) (hc : Cells x e) (h : Fol e f) : (x f).1 = colOf e f :=
  Settle.inner_at hn hc ((fol_iff hn hc).1 h)

end groups

/-! ## Quiet points: no wrong signal -/

section quiet

variable {n m : ℕ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ b Ξ u q β : ℝ} {f : Fin n} {k : ℕ} {p z s : ℝ × ℝ}

/-- The true signal point of the follower `f`. -/
def sg (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (f : Fin n) : ℝ × ℝ :=
  sig n (palette col).card b Ξ (colOf e f) (rk (palette col) (col f))

/-- **A quiet point** for the leader of `b` under `Ξ`: not on the quarter circle of the signal points, or a signal point that
calls a follower to its own row. -/
def Quiet (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (p : ℝ × ℝ) : Prop :=
  0 ≤ offs b p.1 ∨ Ξ < p.2 ∨ p.2 < Ξ - 1 / 3 ∨ (offs b p.1) ^ 2 + (Ξ - p.2) ^ 2 < 1 / 9 ∨
    ∃ f, Fol e f ∧ Own b (colOf e f) ∧ p = sg e col b Ξ f

/-- The way from `p` to `z` has only quiet points. -/
def Calm (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (p z : ℝ × ℝ) : Prop :=
  ∀ β, 0 ≤ β → β ≤ 1 → Quiet e col b Ξ (partWay p z β)

theorem foll_far (hf : Fol e f) (_ : Base n b) : Foll n (colOf e f) := by
  intro b' hb' hN
  by_cases hodd : Odd n
  · obtain ⟨p, hp⟩ := hodd
    have e1 := (base_odd ⟨p, hp⟩).1 hb'
    have e2 : half n = p := by unfold half; rw [hp]; push_cast; ring
    refine hf ((base_odd ⟨p, hp⟩).2 ?_)
    unfold Near colOf at hN
    unfold colOf
    rw [e1, e2, sub_zero, abs_lt] at hN
    rw [e2]
    have h1 : ((e f : Fin n) : ℕ) < p + 1 := by
      have : (((e f : Fin n) : ℕ) : ℝ) < p + 1 := by linarith
      exact_mod_cast this
    have h2 : p < ((e f : Fin n) : ℕ) + 1 := by
      have : (p : ℝ) < (((e f : Fin n) : ℕ) : ℝ) + 1 := by linarith
      exact_mod_cast this
    rw [show ((e f : Fin n) : ℕ) = p by omega, sub_self]
  · have hh : half n = ((n : ℝ) - 1) / 2 := rfl
    have h1 : (0 : ℝ) ≤ ((e f : Fin n) : ℕ) := Nat.cast_nonneg _
    have hlt := (e f).isLt
    unfold Near colOf at hN
    rw [abs_lt] at hN
    refine hf ((base_even hodd).2 ?_)
    unfold colOf
    rcases (base_even hodd).1 hb' with rfl | rfl
    · left
      have h2 : n < ((e f : Fin n) : ℕ) + 2 := by
        have : (n : ℝ) < (((e f : Fin n) : ℕ) : ℝ) + 2 := by linarith
        exact_mod_cast this
      have h3 : ((((e f : Fin n) : ℕ) + 1 : ℕ) : ℝ) = n := by exact_mod_cast (show ((e f : Fin n) : ℕ) + 1 = n by omega)
      push_cast at h3
      linarith
    · right
      have h2 : ((e f : Fin n) : ℕ) < 1 := by
        have : (((e f : Fin n) : ℕ) : ℝ) < 1 := by linarith
        exact_mod_cast this
      rw [show ((e f : Fin n) : ℕ) = 0 by omega]
      push_cast; ring

/-- A signal point is inside, below `Ξ`, and at distance `1/3`. -/
theorem sig_point (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (ho : Own b u) (hf : Foll n u) {κ : ℕ}
    (k1 : 1 ≤ k) (k2 : k ≤ κ) : offs b (sig n κ b Ξ u k).1 < 0 ∧ (sig n κ b Ξ u k).2 < Ξ ∧ Ξ - 1 / 3 ≤ (sig n κ b Ξ u k).2 ∧
      (offs b (sig n κ b Ξ u k).1) ^ 2 + (Ξ - (sig n κ b Ξ u k).2) ^ 2 = 1 / 9 := by
  obtain ⟨a, s, ha, ha2, hs, hv⟩ := col_offset hb hu ho hf
  have hb0 := ne_zero hn hodd hb
  have h0 := half_pos hn
  have hsb : Real.sign b * s = -1 := by
    obtain ⟨j, hj, hj'⟩ := hu
    have hh : half n = ((n : ℝ) - 1) / 2 := rfl
    have h1 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have h2 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have h3 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    rw [hj'] at hv
    rcases (base_even hodd).1 hb with h | h
    · rw [h, Real.sign_of_pos h0]
      rcases hs with rfl | rfl
      · rw [h, hh] at hv; linarith
      · norm_num
    · rw [h, Real.sign_of_neg (by linarith)]
      rcases hs with rfl | rfl
      · norm_num
      · rw [h, hh] at hv; linarith
  rw [hv, sig_eval n κ b Ξ k ha hs, offs_end hb0]
  simp only
  obtain ⟨t0, t1⟩ := theta_mem ha ha2 k1 k2
  have h4 := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  have h5 := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])
  have h6 := Real.sin_sq_add_cos_sq (theta n κ a k)
  have h7 := Real.sin_le_one (theta n κ a k)
  have h8 : Real.sign b * (b + s * (Real.cos (theta n κ a k) / 3) - b) = -(Real.cos (theta n κ a k) / 3) := by
    linear_combination (Real.cos (theta n κ a k) / 3) * hsb
  rw [h8]
  refine ⟨by linarith, by linarith, by linarith, by linear_combination h6 / 9⟩

theorem sg_point (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Fol e f) (ho : Own b (colOf e f)) :
    offs b (sg e col b Ξ f).1 < 0 ∧ (sg e col b Ξ f).2 < Ξ ∧ Ξ - 1 / 3 ≤ (sg e col b Ξ f).2 ∧
      (offs b (sg e col b Ξ f).1) ^ 2 + (Ξ - (sg e col b Ξ f).2) ^ 2 = 1 / 9 :=
  sig_point hn hodd hb (on_col f) ho (foll_far hf hb) (rk_pos (mem_palette col f)) (rk_le _ _)

/-- **From a quiet point every signal is right.** -/
theorem Quiet.right (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Fol e f) (ho : Own b (colOf e f)) (k1 : 1 ≤ k)
    (k2 : k ≤ (palette col).card) (h : Quiet e col b Ξ (sig n (palette col).card b Ξ (colOf e f) k)) :
    k = rk (palette col) (col f) := by
  obtain ⟨a1, a2, a3, a4⟩ := sig_point (Ξ := Ξ) hn hodd hb (on_col f) ho (foll_far hf hb) k1 k2
  rcases h with h | h | h | h | ⟨g, hg, hgo, h⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · obtain ⟨-, h1, h2⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := (colOf e f, 0)) (T' := (colOf e g, 0)) hb
      (on_col f) (on_col g) ⟨rfl, k1, k2, ho, foll_far hf hb, by simp⟩
      ⟨h, rk_pos (mem_palette col g), rk_le _ _, hgo, foll_far hg hb, by simp⟩
    rw [h2, col_inj h1]

theorem part_zero : partWay p z 0 = p := Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)

theorem Calm.start (h : Calm e col b Ξ p z) : Quiet e col b Ξ p := by
  have := h 0 le_rfl zero_le_one
  rwa [part_zero] at this

theorem calm_self (h : Quiet e col b Ξ p) : Calm e col b Ξ p p := fun β _ _ => by
  rwa [show partWay p p β = p from Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)]

/-- A pending move stays calm. -/
theorem Calm.move (h : Calm e col b Ξ p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Calm e col b Ξ (partWay p z β) z := fun γ g0 g1 => by
  have h1 := h (β + γ * (1 - β)) (by nlinarith) (by nlinarith)
  rwa [show partWay (partWay p z β) z γ = partWay p z (β + γ * (1 - β)) from
    Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)]

/-- A target on a calm way is calm. -/
theorem Calm.toward (h : Calm e col b Ξ p (s.1, s.2 + p.2)) (hT : Toward q p z s) : Calm e col b Ξ p z := fun γ g0 g1 => by
  obtain ⟨β, b0, b1, rfl, -⟩ := hT
  have h1 := h (γ * β) (mul_nonneg g0 b0) (by nlinarith)
  rwa [show partWay p (partWay p (s.1, s.2 + p.2) β) γ = partWay p (s.1, s.2 + p.2) (γ * β) from
    Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)]

theorem offs_base (hb : b ≠ 0) : offs b b = 0 := by rw [offs_end hb]; ring

/-- The way to `(b, Ξ)` from the closed disc, or along the base column. -/
theorem calm_home (hb : b ≠ 0) (hq : Quiet e col b Ξ p) (h : p.1 = b ∨ (offs b p.1) ^ 2 + (Ξ - p.2) ^ 2 ≤ 1 / 9) :
    Calm e col b Ξ p (b, Ξ) := fun γ g0 g1 => by
  rcases h with h | h
  · refine .inl ?_
    rw [part_fst, h]
    exact le_of_eq (by rw [show b + γ * (b - b) = b by ring, offs_base hb])
  · rcases eq_or_lt_of_le g0 with g0 | g0
    · rw [← g0, part_zero]; exact hq
    · refine .inr (.inr (.inr (.inl ?_)))
      rw [part_fst, part_snd, offs_mix hb, offs_base hb]
      have h1 : (offs b p.1 + γ * (0 - offs b p.1)) ^ 2 + (Ξ - (p.2 + γ * (Ξ - p.2))) ^ 2 =
          (1 - γ) ^ 2 * ((offs b p.1) ^ 2 + (Ξ - p.2) ^ 2) := by ring
      show (offs b p.1 + γ * (0 - offs b p.1)) ^ 2 + (Ξ - (p.2 + γ * (Ξ - p.2))) ^ 2 < 1 / 9
      rw [h1]
      have h2 : (1 - γ) ^ 2 < 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (1 - γ))]

/-- The way along the base column. -/
theorem calm_col (hb : b ≠ 0) (h : p.1 = b) (h' : z.1 = b) : Calm e col b Ξ p z := fun γ _ _ => by
  refine .inl ?_
  rw [part_fst, h, h', show b + γ * (b - b) = b by ring, offs_base hb]

/-- The points of the way from `(b, Ξ)` to a true signal point are quiet. -/
theorem quiet_ray (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Fol e f) (ho : Own b (colOf e f)) {t : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ 1) : Quiet e col b Ξ (partWay (b, Ξ) (sg e col b Ξ f) t) ∧
      (offs b (partWay (b, Ξ) (sg e col b Ξ f) t).1) ^ 2 + (Ξ - (partWay (b, Ξ) (sg e col b Ξ f) t).2) ^ 2 = t ^ 2 / 9 := by
  have hb0 := ne_zero hn hodd hb
  obtain ⟨-, -, -, h4⟩ := sg_point (col := col) (Ξ := Ξ) hn hodd hb hf ho
  have h1 : (offs b (partWay (b, Ξ) (sg e col b Ξ f) t).1) ^ 2 + (Ξ - (partWay (b, Ξ) (sg e col b Ξ f) t).2) ^ 2 = t ^ 2 / 9 := by
    rw [part_fst, part_snd, offs_mix hb0, offs_base hb0]
    linear_combination t ^ 2 * h4
  refine ⟨?_, h1⟩
  rcases eq_or_lt_of_le t1 with t1 | t1
  · refine .inr (.inr (.inr (.inr ⟨f, hf, ho, ?_⟩)))
    rw [t1]
    exact Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)
  · refine .inr (.inr (.inr (.inl ?_)))
    rw [h1]; nlinarith

/-- The way outwards on a ray to its signal point. -/
theorem calm_ray (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Fol e f) (ho : Own b (colOf e f)) {t : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ 1) (hp : p = partWay (b, Ξ) (sg e col b Ξ f) t) : Calm e col b Ξ p (sg e col b Ξ f) := fun γ g0 g1 => by
  have h1 := (quiet_ray (col := col) (Ξ := Ξ) hn hodd hb hf ho (t := t + γ * (1 - t)) (by nlinarith) (by nlinarith)).1
  rwa [hp, show partWay (partWay (b, Ξ) (sg e col b Ξ f) t) (sg e col b Ξ f) γ =
    partWay (b, Ξ) (sg e col b Ξ f) (t + γ * (1 - t)) from
      Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)]

/-- **A way outwards**, at one height or far below `Ξ`. -/
theorem calm_out (hb : b ≠ 0) (hq : Quiet e col b Ξ p) (h1 : min (2 / 5) (offs b p.1) ≤ offs b z.1)
    (h2 : offs b p.1 < 0 → z.2 = p.2 ∨ (p.2 ≤ Ξ - 3 / 4 ∧ z.2 ≤ p.2)) : Calm e col b Ξ p z := fun γ g0 g1 => by
  have e1 : offs b (partWay p z γ).1 = offs b p.1 + γ * (offs b z.1 - offs b p.1) := by rw [part_fst, offs_mix hb]
  rcases le_or_gt 0 (offs b p.1) with h0 | h0
  · refine .inl ?_
    rw [e1]
    exact le_mix g0 g1 h0 ((le_min (by norm_num) h0).trans h1)
  have h1 : offs b p.1 ≤ offs b z.1 := by rwa [min_eq_right (by linarith)] at h1
  have hm : offs b p.1 ≤ offs b (partWay p z γ).1 := by rw [e1]; exact le_mix g0 g1 le_rfl h1
  rcases h2 h0 with h2 | ⟨h2, h3⟩
  swap
  · refine .inr (.inr (.inl ?_))
    have : (partWay p z γ).2 ≤ p.2 := by rw [part_snd]; exact mix_le g0 g1 le_rfl h3
    linarith
  have e2 : (partWay p z γ).2 = p.2 := by rw [part_snd, h2]; ring
  rcases le_or_gt 0 (offs b (partWay p z γ).1) with h3 | h3
  · exact .inl h3
  have key : (offs b p.1) ^ 2 + (Ξ - p.2) ^ 2 ≤ 1 / 9 → offs b p.1 < offs b (partWay p z γ).1 →
      Quiet e col b Ξ (partWay p z γ) := fun h4 h5 => by
    refine .inr (.inr (.inr (.inl ?_)))
    rw [e2]; nlinarith
  rcases eq_or_lt_of_le hm with h5 | h5
  · rwa [show partWay p z γ = p from Prod.ext (offs_inj hb h5.symm) e2]
  rcases id hq with h | h | h | h | ⟨f, -, -, h⟩
  · exact absurd h (not_le.2 h0)
  · exact .inr (.inl (by rw [e2]; exact h))
  · exact .inr (.inr (.inl (by rw [e2]; exact h)))
  · exact key h.le h5
  · refine key ?_ h5
    rw [h]
    unfold sg sig
    simp only
    rw [offs_end hb]
    have a1 := Real.sin_sq_add_cos_sq (ang n (palette col).card b (colOf e f) (rk (palette col) (col f)))
    have a2 := sign_sq hb
    have a3 : Real.sign (colOf e f - b) * Real.sign (colOf e f - b) ≤ 1 := by
      rcases lt_trichotomy (colOf e f - b) 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    generalize Real.sign (colOf e f - b) = s₁ at *
    generalize Real.sign b = s₂ at *
    generalize Real.cos (ang n (palette col).card b (colOf e f) (rk (palette col) (col f))) = c₁ at *
    generalize Real.sin (ang n (palette col).card b (colOf e f) (rk (palette col) (col f))) = c₂ at *
    have a4 : (s₂ * (b + s₁ * (c₁ / 3) - b)) ^ 2 + (Ξ - (Ξ - c₂ / 3)) ^ 2 = (s₂ * s₂) * (s₁ * s₁) * c₁ ^ 2 / 9 + c₂ ^ 2 / 9 := by ring
    rw [a4, a2]
    nlinarith [mul_le_mul_of_nonneg_right a3 (sq_nonneg c₁)]

end quiet

/-! ## What a view fixes -/

section views

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ b Ξ v X : ℝ} {i l f g : Fin n}
  {Q S R : GridView m} {s : ℝ × ℝ} {a : Fin m}

/-- **The followers are near the rows of `Ξ`**: each within `1/4`, and the far ones exactly. -/
structure Close (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) : Prop where
  near : ∀ f, Fol e f → |(x f).2 - rowOf col Ξ f| ≤ 1 / 4
  far : ∀ f, Far e col f → (x f).2 = rowOf col Ξ f

/-- `S` shows all robots, at heights from `v`; the followers other than `i` have their true colours. -/
structure Shows (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (v : ℝ) (S : GridView m) : Prop where
  back : ∀ q ∈ S, ∃ j, q.1 = ((x j).1, (x j).2 - v) ∧ (Inner n (x j).1 → j ≠ i → q.2 = col j)
  all : ∀ j, ∃ c, (((x j).1, (x j).2 - v), c) ∈ S ∧ (Inner n (x j).1 → j ≠ i → c = col j)

theorem shows_lead (hQ : Sight (lower (x i).2 x) col i Q) (a : Fin m) :
    Shows col x i (x i).2 (insert (((x i).1, 0), a) Q) := by
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨i, by rw [sub_self], fun _ h => absurd rfl h⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact ⟨j, rfl, fun _ _ => rfl⟩
  · by_cases hj : j = i
    · subst hj
      exact ⟨a, by rw [sub_self]; exact Finset.mem_insert_self _ _, fun _ h => absurd rfl h⟩
    · exact ⟨col j, Finset.mem_insert_of_mem (hQ.mem hj), fun _ _ => rfl⟩

/-- An open gate of the follower `i` is a sound view. -/
theorem shows_gate (hQ : Sight (lower (x i).2 x) col i Q) (h : Gate n (palette col) Q (x i).1) :
    ∃ S, Shows col x i (x i).2 S ∧ Sound n (palette col) S := by
  obtain ⟨c, hcK, f, hf, hS⟩ := h
  refine ⟨_, ⟨fun q hq => ?_, fun j => ?_⟩, hS⟩
  · obtain ⟨q, hp, rfl⟩ := Finset.mem_image.1 hq
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨i, by rw [sub_self], fun _ h => absurd rfl h⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hp
      exact ⟨j, rfl, fun hin _ => ite_eq_left (show Inner n (lower (x i).2 x j).1 from hin)⟩
  · by_cases hj : j = i
    · subst hj
      rw [sub_self]
      exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, rfl⟩, fun _ h => absurd rfl h⟩
    · refine ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), rfl⟩, fun hin _ => ?_⟩
      exact ite_eq_left (show Inner n (lower (x i).2 x j).1 from hin)

/-- The far followers other than `i` are in `R` with their colours. -/
def Has (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (v : ℝ) (R : GridView m) : Prop :=
  ∀ g, g ≠ i → Far e col g → (((x g).1, (x g).2 - v), col g) ∈ R

theorem two_ranks {X X' h h' : ℝ} {k k' : ℕ} (hk : k ≠ k') (h1 : h = X - ((k : ℝ) + 1 / 2)) (h2 : h' = X - ((k' : ℝ) + 1 / 2))
    (a : h = X' ∨ h = X' - ((k : ℝ) + 1 / 2)) (a' : h' = X' ∨ h' = X' - ((k' : ℝ) + 1 / 2)) : X' = X := by
  rcases a with a | a
  · rcases a' with a' | a'
    · exact absurd (by exact_mod_cast (show (k : ℝ) = k' by linarith)) hk
    · linarith
  · linarith

theorem Close.low (hK : Close e col Ξ x) (hg : Far e col g) (v : ℝ) :
    (x g).2 - v = Ξ - v - ((rk (palette col) (col g) : ℝ) + 1 / 2) := by
  have : (x g).2 = Ξ - ((rk (palette col) (col g) : ℝ) + 1 / 2) := hK.far g hg
  linarith

/-- Two good far followers of different colours fix `Ξ`. -/
theorem good_xi (hK : Close e col Ξ x) (hg : Far e col f) (hg' : Far e col g) (hne : col f ≠ col g)
    (h : Good (palette col) X (((x f).1, (x f).2 - v), col f)) (h' : Good (palette col) X (((x g).1, (x g).2 - v), col g)) :
    X = Ξ - v :=
  two_ranks (fun h => hne (rk_inj (mem_palette col f) (mem_palette col g) h)) (hK.low hg v) (hK.low hg' v) h h'

/-- Two far followers of different colours fix `Ξ`, if only one colour is off its row. -/
theorem lone_xi (hK : Close e col Ξ x) (hg : Far e col f) (hg' : Far e col g) (hne : col f ≠ col g)
    (h : off (palette col) X (((x f).1, (x f).2 - v), col f) ≠ 0 → off (palette col) X (((x g).1, (x g).2 - v), col g) ≠ 0 →
      col f = col g) : X = Ξ - v := by
  by_contra hcon
  have key : ∀ {g}, Far e col g → off (palette col) X (((x g).1, (x g).2 - v), col g) ≠ 0 := fun {g} hg h0 => by
    have h0 : (x g).2 - v - (X - ((rk (palette col) (col g) : ℝ) + 1 / 2)) = 0 := h0
    have := hK.low hg v
    exact hcon (by linarith)
  exact hne (h (key hg) (key hg'))

theorem pattern_xi (hn : 5 ≤ n) (hc : Cells x e) (hK : Close e col Ξ x) (hR : Varied e col) (hH : Has e col x i v R)
    (hP : OnePattern n (palette col) R X) : X = Ξ - v := by
  obtain ⟨b, hb⟩ := exists_base n
  obtain ⟨g₁, g₃, ⟨n1, n3⟩, hne, ⟨h1, -⟩, h3, -⟩ := hR.two hb i
  exact lone_xi hK h1 h3 hne fun a a' => hP.2 _ (hH _ n1 h1) _ (hH _ n3 h3) ((fol_iff hn hc).1 h1.1).foll
    ((fol_iff hn hc).1 h3.1).foll a a'

theorem own_xi (hn : 5 ≤ n) (hc : Cells x e) (hK : Close e col Ξ x) (hR : Varied e col) (hb : Base n b)
    (h : ∀ g, g ≠ i → Ex e col b g → Foll n (x g).1 → Own b (x g).1 → Good (palette col) X (((x g).1, (x g).2 - v), col g)) :
    X = Ξ - v := by
  obtain ⟨g₁, g₃, ⟨n1, n3⟩, hne, h1, h3⟩ := hR.two hb i
  have key : ∀ {g}, g ≠ i → Ex e col b g → Good (palette col) X (((x g).1, (x g).2 - v), col g) := fun {g} hgi hg =>
    h g hgi hg ((fol_iff hn hc).1 hg.1.1).foll (by rw [at_col hn hc hg.1.1]; exact hg.2)
  exact good_xi hK h1.1 h3.1 hne (key n1 h1) (key n3 h3)

/-- In sound places who is not near a base is a follower. -/
theorem fol_of (hn : 5 ≤ n) (hc : Cells x e) (hV : Shows col x i v S) (hS : Sound n (palette col) S) {j : Fin n}
    (hf : Foll n (x j).1) : Fol e j := by
  refine (fol_iff hn hc).2 ((Settle.inner_or hn hc j).resolve_right ?_)
  rintro ⟨b, h⟩
  obtain ⟨c, hcS, -⟩ := hV.all j
  exact hf b h.1 (hS.1 b h.1 _ hcS h.2).1

/-- **Every sound view reads the same `Ξ`**: with two colours of three far followers in a half no other `Ξ` makes the places
sound. -/
theorem sound_xi (hn : 5 ≤ n) (hc : Cells x e) (hK : Close e col Ξ x) (hR : Rich e col)
    (hV : Shows col x i v S) (hX : InService n (palette col) S X ∨ InFinal n (palette col) S X) : X = Ξ - v := by
  obtain ⟨b, hb⟩ := exists_base n
  obtain ⟨g₁, g₂, g₃, g₄, ⟨n1, n2, n3, n4⟩, ⟨n12, n34⟩, ⟨c12, c34, hne⟩, h1, h2, h3, h4⟩ := hR.pick hb i
  have mem : ∀ {g}, g ≠ i → Ex e col b g → (((x g).1, (x g).2 - v), col g) ∈ S := fun {g} hgi hg => by
    obtain ⟨c, h, hcc⟩ := hV.all g
    rwa [hcc ((fol_iff hn hc).1 hg.1.1) hgi] at h
  have foll : ∀ {g}, Ex e col b g → Foll n (x g).1 := fun {g} hg => ((fol_iff hn hc).1 hg.1.1).foll
  rcases hX with ⟨-, hf, -⟩ | ⟨hf, -⟩
  · have desc : ∀ {g}, g ≠ i → Ex e col b g → ¬ Good (palette col) X (((x g).1, (x g).2 - v), col g) →
        ∃ l, Leads x b l ∧ ((x l).1, (x l).2 - v) = sig n (palette col).card b X (colOf e g) (rk (palette col) (col g)) :=
      fun {g} hgi hg hno => by
        obtain ⟨b₁, hb₁, ho, -, p, hp, hw, hs⟩ := (hf _ (mem hgi hg) (foll hg)).resolve_left hno
        have ho : Own b₁ (x g).1 := ho
        have hs : p.1 = sig n (palette col).card b₁ X (x g).1 (rk (palette col) (col g)) := hs
        rw [at_col hn hc hg.1.1] at ho hs
        obtain rfl := own_unique hb₁ hb (on_col g) ho hg.2
        obtain ⟨j, hj, -⟩ := hV.back p hp
        rw [hj] at hw hs
        exact ⟨j, ⟨hb₁, hw⟩, hs⟩
    have two : ∀ {g g'}, g ≠ i → g' ≠ i → g ≠ g' → Ex e col b g → Ex e col b g' →
        Good (palette col) X (((x g).1, (x g).2 - v), col g) ∨ Good (palette col) X (((x g').1, (x g').2 - v), col g') :=
      fun {g g'} hgi hgi' hgg hg hg' => by
        by_contra hcon
        rw [not_or] at hcon
        obtain ⟨l, hl, e1⟩ := desc hgi hg hcon.1
        obtain ⟨l', hl', e2⟩ := desc hgi' hg' hcon.2
        obtain rfl := Settle.lead_one hn hc hl hl'
        obtain ⟨-, h, -⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := (colOf e g, 0)) (T' := (colOf e g', 0)) hb
          (on_col g) (on_col g') ⟨e1, rk_pos (mem_palette col g), rk_le _ _, hg.2, foll_far hg.1.1 hb, by simp⟩
          ⟨e2, rk_pos (mem_palette col g'), rk_le _ _, hg'.2, foll_far hg'.1.1 hb, by simp⟩
        exact hgg (col_inj h)
    rcases two n1 n2 n12 h1 h2 with a | a <;> rcases two n3 n4 n34 h3 h4 with a' | a'
    · exact good_xi hK h1.1 h3.1 hne a a'
    · exact good_xi hK h1.1 h4.1 (by rw [c34]; exact hne) a a'
    · exact good_xi hK h2.1 h3.1 (by rw [c12]; exact hne) a a'
    · exact good_xi hK h2.1 h4.1 (by rw [c12, c34]; exact hne) a a'
  · exact lone_xi hK h1.1 h3.1 hne fun a a' => (((hf _ (mem n3 h3) (foll h3)).2 a').1 _ (mem n1 h1) (foll h1) a)

/-- **Every sound view reads the same `Ξ`**, even `n`, for teams that are only `Varied`. -/
theorem varied_xi (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hK : Close e col Ξ x) (hR : Varied e col)
    (hV : Shows col x i v S) (hX : InService n (palette col) S X ∨ InFinal n (palette col) S X) : X = Ξ - v := by
  -- a half without the robot `i`
  obtain ⟨b, hb, ni⟩ : ∃ b, Base n b ∧ ∀ {g}, Ex e col b g → g ≠ i := by
    by_contra hcon
    push Not at hcon
    have B1 := (base_even hodd (b := half n)).2 (.inl rfl)
    have B2 := (base_even hodd (b := -half n)).2 (.inr rfl)
    obtain ⟨g, a1, rfl⟩ := hcon _ B1
    obtain ⟨g', a2, h⟩ := hcon _ B2
    subst h
    have := own_unique B1 B2 (on_col g') a1.2 a2.2
    have := half_pos hn
    linarith
  have mem : ∀ {g}, g ≠ i → Ex e col b g → (((x g).1, (x g).2 - v), col g) ∈ S := fun {g} hgi hg => by
    obtain ⟨c, h, hcc⟩ := hV.all g
    rwa [hcc ((fol_iff hn hc).1 hg.1.1) hgi] at h
  have foll : ∀ {g}, Ex e col b g → Foll n (x g).1 := fun {g} hg => ((fol_iff hn hc).1 hg.1.1).foll
  rcases hX with ⟨-, hf, -⟩ | ⟨hf, -⟩
  · have desc : ∀ {g}, g ≠ i → Ex e col b g → ¬ Good (palette col) X (((x g).1, (x g).2 - v), col g) →
        ∃ l, Leads x b l ∧ ((x l).1, (x l).2 - v) = sig n (palette col).card b X (colOf e g) (rk (palette col) (col g)) :=
      fun {g} hgi hg hno => by
        obtain ⟨b₁, hb₁, ho, -, p, hp, hw, hs⟩ := (hf _ (mem hgi hg) (foll hg)).resolve_left hno
        have ho : Own b₁ (x g).1 := ho
        have hs : p.1 = sig n (palette col).card b₁ X (x g).1 (rk (palette col) (col g)) := hs
        rw [at_col hn hc hg.1.1] at ho hs
        obtain rfl := own_unique hb₁ hb (on_col g) ho hg.2
        obtain ⟨j, hj, -⟩ := hV.back p hp
        rw [hj] at hw hs
        exact ⟨j, ⟨hb₁, hw⟩, hs⟩
    have two : ∀ {g g'}, g ≠ i → g' ≠ i → g ≠ g' → Ex e col b g → Ex e col b g' →
        Good (palette col) X (((x g).1, (x g).2 - v), col g) ∨ Good (palette col) X (((x g').1, (x g').2 - v), col g') :=
      fun {g g'} hgi hgi' hgg hg hg' => by
        by_contra hcon
        rw [not_or] at hcon
        obtain ⟨l, hl, e1⟩ := desc hgi hg hcon.1
        obtain ⟨l', hl', e2⟩ := desc hgi' hg' hcon.2
        obtain rfl := Settle.lead_one hn hc hl hl'
        obtain ⟨-, h, -⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := (colOf e g, 0)) (T' := (colOf e g', 0)) hb
          (on_col g) (on_col g') ⟨e1, rk_pos (mem_palette col g), rk_le _ _, hg.2, foll_far hg.1.1 hb, by simp⟩
          ⟨e2, rk_pos (mem_palette col g'), rk_le _ _, hg'.2, foll_far hg'.1.1 hb, by simp⟩
        exact hgg (col_inj h)
    by_cases hall : ∀ g, Ex e col b g → Good (palette col) X (((x g).1, (x g).2 - v), col g)
    · obtain ⟨g, g', -, hne, h1, h2⟩ := hR.two hb i
      exact good_xi hK h1.1 h2.1 hne (hall g h1) (hall g' h2)
    · push Not at hall
      obtain ⟨j, hj, hno⟩ := hall
      obtain ⟨g, g', ⟨n1, n2⟩, hne, h1, h2⟩ := hR.two hb j
      exact good_xi hK h1.1 h2.1 hne ((two (ni h1) (ni hj) n1 h1 hj).resolve_right hno) ((two (ni h2) (ni hj) n2 h2 hj).resolve_right hno)
  · obtain ⟨g₁, g₃, -, hne, h1, h3⟩ := hR.two hb i
    exact lone_xi hK h1.1 h3.1 hne fun a a' => (((hf _ (mem (ni h3) h3) (foll h3)).2 a').1 _ (mem (ni h1) h1) (foll h1) a)

theorem sig_shift (κ : ℕ) (b Ξ v u : ℝ) (k : ℕ) :
    sig n κ b (Ξ - v) u k = ((sig n κ b Ξ u k).1, (sig n κ b Ξ u k).2 - v) := by
  unfold sig; exact Prod.ext rfl (by simp only; ring)

/-- **Where a leader is in a view that is sound for it**: not outside, and on its base column or on the ray of a follower. -/
theorem lead_spot (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hK : Close e col Ξ x) (hR : Varied e col)
    (hl : Leads x b i) (hV : Shows col x i v S) (hS : Sound n (palette col) S) : offs b (x i).1 ≤ 0 ∧
      ((x i).1 = b ∨ ∃ t f, (0 ≤ t ∧ t ≤ 1) ∧ (Fol e f ∧ Own b (colOf e f)) ∧ x i = partWay (b, Ξ) (sg e col b Ξ f) t) := by
  have hb0 := ne_zero hn hodd hl.1
  obtain ⟨c, hcS, -⟩ := hV.all i
  constructor
  · have h := (hS.1 b hl.1 _ hcS hl.2).2
    unfold Outside at h
    rw [ite_eq_right hb0] at h
    rw [offs_end hb0]
    exact not_lt.1 h
  obtain ⟨X, hX⟩ := id hS.2
  have eX := varied_xi hn hodd hc hK hR hV hX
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

theorem no_homing (hn : 5 ≤ n) (hc : Cells x e) (hK : Close e col Ξ x) (hR : Varied e col) (H : ℝ) : ¬ HomeX x H := fun hH => by
  obtain ⟨b, hb⟩ := exists_base n
  obtain ⟨g₁, g₃, -, hne, ⟨h1, -⟩, h3, -⟩ := hR.two hb (Classical.choice ⟨⟨0, by omega⟩⟩)
  have a1 := hK.low h1 0
  have a3 := hK.low h3 0
  rw [hH.1 _ ((fol_iff hn hc).1 h1.1)] at a1
  rw [hH.1 _ ((fol_iff hn hc).1 h3.1)] at a3
  exact hne (rk_inj (mem_palette col _) (mem_palette col _)
    (by exact_mod_cast (show (rk (palette col) (col g₁) : ℝ) = rk (palette col) (col g₃) by linarith)))

/-! ## One *Look* of a leader -/

/-- The rule SIGNAL sends a leader on a calm way. -/
theorem signal_calm (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hl : Leads x b i) (hq : Quiet e col b Ξ (x i))
    (hV : Shows col x i (x i).2 (insert (((x i).1, 0), a) Q)) (hS : Sound n (palette col) (insert (((x i).1, 0), a) Q))
    (hQ : Sight (lower (x i).2 x) col i Q)
    (hO : SideOK n (palette col) Q b ((x i).1, 0) (Ξ - (x i).2)) (hs : SignalStep σ n (palette col) Q b (x i).1 (Ξ - (x i).2) s) :
    Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) := by
  have hb0 := ne_zero hn hodd hl.1
  have disc : (offs b (x i).1) ^ 2 + (Ξ - (x i).2) ^ 2 ≤ 1 / 9 := by
    have h := hO.2.2.1
    simp only at h
    rw [offs_end hb0]
    rw [sq_abs] at h
    have := sign_sq hb0
    have e1 : (Real.sign b * ((x i).1 - b)) ^ 2 = (Real.sign b * Real.sign b) * ((x i).1 - b) ^ 2 := by ring
    rw [e1, this]
    nlinarith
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
  have stay : s = ((x i).1, 0) → Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) := fun h => by
    rw [h, show (((x i).1, (0 : ℝ) + (x i).2) : ℝ × ℝ) = x i from Prod.ext rfl (zero_add _)]
    exact calm_self hq
  rcases hs with ⟨⟨h1, h2⟩, ⟨-, q, hqQ, hd, -, rfl⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, q, hqQ, hd, ⟨t, t0, e1, e2⟩, rfl⟩ | ⟨-, rfl⟩⟩
  · obtain ⟨f, ⟨f1, f2⟩, hsg⟩ := targ q hqQ hd
    rw [hsg]
    simp only [sub_add_cancel]
    refine calm_ray hn hodd hl.1 f1 f2 le_rfl zero_le_one ?_
    rw [part_zero]
    exact Prod.ext h1 (by show (x i).2 = Ξ; linarith)
  · exact stay h
  · obtain ⟨f, ⟨f1, f2⟩, hsg⟩ := targ q hqQ hd
    rw [hsg] at e1 e2 ⊢
    simp only [sub_add_cancel] at e1 e2 ⊢
    have hx : x i = partWay (b, Ξ) (sg e col b Ξ f) t := Prod.ext (by rw [part_fst]; show _ = b + _; linarith)
      (by rw [part_snd]; show _ = Ξ + t * ((sg e col b Ξ f).2 - Ξ); linear_combination e2)
    obtain ⟨-, -, -, h4⟩ := sg_point (col := col) (Ξ := Ξ) hn hodd hl.1 f1 f2
    refine calm_ray hn hodd hl.1 f1 f2 t0.le ?_ hx
    rw [hx, part_fst, part_snd, offs_mix hb0, offs_base hb0] at disc
    have h5 : t ^ 2 * (1 / 9) ≤ 1 / 9 := by rw [← h4]; nlinarith
    nlinarith
  · simp only [sub_add_cancel]
    exact calm_home hb0 hq (.inr disc)

/-- **In a good view a leader goes on a calm way**, wherever it came from. -/
theorem good_calm (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hK : Close e col Ξ x) (hR : Varied e col) (hl : Leads x b i)
    (hQ : Sight (lower (x i).2 x) col i Q) (hS : Sound n (palette col) (insert (((x i).1, 0), a) Q))
    (hs : Three.LeaderStep σ n (palette col) Q b (x i).1 s) : Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) := by
  have hb0 := ne_zero hn hodd hl.1
  have hV := shows_lead hQ a
  obtain ⟨hin, hsp⟩ := lead_spot hn hodd hc hK hR hl hV hS
  have hq : Quiet e col b Ξ (x i) := by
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
  have hhas : Has e col x i (x i).2 Q := fun g hgi _ => hQ.mem hgi
  have ownxi : ∀ {X}, (∀ q ∈ Q, Foll n q.1.1 → Own b q.1.1 → Good (palette col) X q) → X = Ξ - (x i).2 := fun {X} h =>
    own_xi hn hc hK hR hl.1 fun g hgi hg h1 h2 => h _ (hhas g hgi hg.1) h1 h2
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
  · have eX := pattern_xi hn hc hK hR hhas hX.1.1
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

/-- **A break well above a follower goes out at its own height.** -/
theorem break_flat (hn : 5 ≤ n) (hl : Leads x b i) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) (hH : ∀ H, ¬ HomeX x H)
    (hG : ¬ ∃ a ∈ palette col, Sound n (palette col) (insert (((x i).1, 0), a) Q)) (h0 : offs b (x i).1 < 0)
    (hf : Inner n (x f).1) (hlt : (x f).2 + 3 / 4 < (x i).2) : s.2 = 0 := by
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · exact absurd ((homeAt_iff hv).1 h) (hH _)
  · have := (((waitAt_iff hv).1 hW).1 b i hl).1
    linarith
  · exact absurd hl.2 (h' b hl.1)
  have e1 := wide_unique hn hb₁ hl.1 hw₁ hl.2
  subst e1
  rcases hs with ⟨hG', -⟩ | ⟨-, w, ⟨-, hw⟩, hB⟩
  · exact absurd hG' hG
  have hfi : f ≠ i := fun h => by rw [h] at hf; exact hf b₁ hl.1 hl.2
  have hwf : w ≤ (x f).2 - (x i).2 := hw _ (inner_tidy (hQ.mem hfi) hf) hf.foll
  unfold BreakAt at hB
  rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩⟩⟩
  · linarith
  · rfl
  · rfl
  · exact absurd ⟨by linarith, by linarith⟩ h

/-- **From a quiet point every *Look* of a leader gives a calm way.** -/
theorem lead_calm (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hK : Close e col Ξ x) (hR : Varied e col) (hl : Leads x b i)
    (hq : Quiet e col b Ξ (x i)) (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) := by
  have hb0 := ne_zero hn hodd hl.1
  have hH := no_homing hn hc hK hR
  by_cases hG : ∃ a ∈ palette col, Sound n (palette col) (insert (((x i).1, 0), a) Q)
  · have hv := view_pts hQ
    rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, -, ⟨h', -⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · exact absurd ((homeAt_iff hv).1 h) (hH _)
    · exact absurd hl.2 (h' b hl.1)
    · rw [h, show (((x i).1, (0 : ℝ) + (x i).2) : ℝ × ℝ) = x i from Prod.ext rfl (zero_add _)]
      exact calm_self hq
    · exact absurd hl.2 (h' b hl.1)
    obtain rfl := wide_unique hn hb₁ hl.1 hw₁ hl.2
    rcases hs with ⟨⟨a, -, hS⟩, hs⟩ | ⟨hno, -⟩
    · exact good_calm hn hodd hc hK hR hl hQ hS hs
    · exact absurd hG hno
  · obtain ⟨h1, h2, -⟩ := unsound_goes hn hl hb0 hQ rfl hs
      (fun ⟨H, h⟩ => hH H (by
        have := (homeAt_iff (n := n) (H := H) (v := 0) (SevenSpan.image_iff x)).1 h
        rwa [add_zero] at this))
      (fun ⟨a, ha, hS⟩ => hG ⟨a, ha, by rw [Length.sight_insert _ hQ rfl]; exact Length.sound_down _ hS⟩)
    refine calm_out hb0 hq h1 fun h0 => ?_
    rcases le_or_gt (x i).2 (Ξ - 3 / 4) with h3 | h3
    · exact .inr ⟨h3, by show s.2 + (x i).2 ≤ _; linarith⟩
    · obtain ⟨g₁, -, -, -, ⟨g1, -⟩, -⟩ := hR.two hl.1 i
      have h4 := hK.low g1 0
      have h5 : (1 : ℝ) ≤ (rk (palette col) (col g₁) : ℕ) := by exact_mod_cast rk_pos (mem_palette col g₁)
      have := break_flat hn hl hQ hs hH hG h0 ((fol_iff hn hc).1 g1.1) (by linarith)
      exact .inl (by show s.2 + (x i).2 = _; rw [this, zero_add])

/-! ## One *Look* of a follower -/

/-- **While the leaders are at quiet points a follower stays within `1/4` of its row, and a far one on it.** -/
theorem foll_close (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hK : Close e col Ξ x) (hR : Varied e col) (hi : Fol e i)
    (hq : ∀ b l, Leads x b l → Quiet e col b Ξ (x l)) (hW : ¬ ∃ h, WaitX x h) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) :
    |s.2 + (x i).2 - rowOf col Ξ i| ≤ 1 / 4 ∧ (Far e col i → s.2 + (x i).2 = rowOf col Ξ i) := by
  have hv := view_pts hQ
  have hu : Inner n (x i).1 := (fol_iff hn hc).1 hi
  have eu := at_col hn hc hi
  have stay : s = ((x i).1, 0) →
      |s.2 + (x i).2 - rowOf col Ξ i| ≤ 1 / 4 ∧ (Far e col i → s.2 + (x i).2 = rowOf col Ξ i) := fun h => by
    rw [h]
    simp only [zero_add]
    exact ⟨hK.near i hi, hK.far i⟩
  have hrow : ∀ {X k}, X = Ξ - (x i).2 → k = rk (palette col) (col i) → row X k + (x i).2 = rowOf col Ξ i := fun {X k} h h' => by
    rw [h, h']; unfold rowOf row; ring
  have onrow : ∀ {X k}, X = Ξ - (x i).2 → k = rk (palette col) (col i) → s = ((x i).1, row X k) →
      |s.2 + (x i).2 - rowOf col Ξ i| ≤ 1 / 4 ∧ (Far e col i → s.2 + (x i).2 = rowOf col Ξ i) := fun h h' hs => by
    rw [hs]
    simp only [hrow h h']
    exact ⟨by rw [sub_self, abs_zero]; norm_num, fun _ => trivial⟩
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h, -⟩⟩⟩
  · exact absurd ((homeAt_iff hv).1 h) (no_homing hn hc hK hR _)
  · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
  swap
  · exact absurd hu h
  rcases hs with ⟨hg, ht⟩ | ⟨-, h⟩
  swap
  · exact stay h
  obtain ⟨S, hV, hS⟩ := shows_gate hQ hg
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨c, hcS, -⟩ := hV.all j
    exact (hS.1 b hb _ hcS hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hqQ, hnq, X, k, ⟨hs1, k1, k2, ho, -, hgood⟩, -, -, h⟩ | ⟨-, h⟩⟩ |
    ⟨-, ⟨-, h⟩ | ⟨-, ⟨-, c, hcK, X, hRd, hRp⟩ | ⟨-, h⟩⟩⟩
  · -- a signal
    obtain ⟨l, -, rfl⟩ := (hQ q).1 hqQ
    have hl : Leads x b l := ⟨hb, wide_of_near hnq⟩
    have eX : X = Ξ - (x i).2 := own_xi hn hc hK hR hb fun g hgi hg h1 h2 =>
      hgood _ (hQ.mem hgi) h1 h2 fun h => hgi (by
        have h : (x g).1 = (x i).1 := (Prod.mk.inj h).1
        rw [at_col hn hc hg.1.1, eu] at h
        exact col_inj h)
    have ho : Own b (x i).1 := ho
    have hs1 : ((x l).1, (x l).2 - (x i).2) = sig n (palette col).card b X (x i).1 k := hs1
    rw [eu] at ho hs1
    rw [eX, sig_shift] at hs1
    have hxl : x l = sig n (palette col).card b Ξ (colOf e i) k :=
      Prod.ext (Prod.mk.inj hs1).1 (by
        have h : (x l).2 - (x i).2 = (sig n (palette col).card b Ξ (colOf e i) k).2 - (x i).2 := congrArg Prod.snd hs1
        linarith)
    have h1 := hq b l hl
    rw [hxl] at h1
    exact onrow eX (h1.right hn hodd hb hi ho k1 k2) h
  · exact stay h
  · exact stay h
  · -- the final phase
    have hhas : Has e col x i (x i).2 (insert (((x i).1, 0), c) Q) := fun g hgi _ => Finset.mem_insert_of_mem (hQ.mem hgi)
    have eX := pattern_xi hn hc hK hR hhas hRd.1
    have ecol : c = col i := by
      have h1 := (hRd.1.1.2.1 _ (Finset.mem_insert_self _ _) hu.foll).1
      have h1 : |0 - (X - ((rk (palette col) c : ℝ) + 1 / 2))| ≤ 1 / 4 := h1
      have h2 : |(x i).2 - (Ξ - ((rk (palette col) (col i) : ℝ) + 1 / 2))| ≤ 1 / 4 := hK.near i hi
      rw [eX, abs_le] at h1
      rw [abs_le] at h2
      refine rk_inj hcK (mem_palette col i) (le_antisymm ?_ ?_)
      · have : (rk (palette col) c : ℝ) < rk (palette col) (col i) + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
      · have : (rk (palette col) (col i) : ℝ) < rk (palette col) c + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    subst ecol
    have far : Far e col i → ¬ ∃ b, Needs n (palette col) (insert (((x i).1, 0), col i) Q) X (x i).1 (col i) b := by
      rintro ⟨-, hF⟩ ⟨b, hb, hcl, -⟩
      obtain ⟨g, hg, hgc, hlt⟩ := hF b hb
      have hgi : g ≠ i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      have h1 : |(x i).1 - b| ≤ |(x g).1 - b| :=
        hcl _ (Finset.mem_insert_of_mem (hQ.mem hgi)) ((fol_iff hn hc).1 hg).foll hgc
      rw [eu, at_col hn hc hg] at h1
      exact absurd hlt (not_lt.2 h1)
    have hr := hrow eX (rfl : rk (palette col) (col i) = _)
    rcases hRp with ⟨-, h⟩ | ⟨-, ⟨⟨hN, -⟩, ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩
    · exact stay h
    · refine ⟨?_, fun hF => absurd hN (far hF)⟩
      rw [h, abs_le]
      simp only
      constructor <;> linarith
    · refine ⟨?_, fun hF => absurd hN (far hF)⟩
      rw [h, abs_le]
      simp only
      constructor <;> linarith
    · exact stay h
    · exact onrow eX rfl h
  · exact stay h

end views

/-! ## Runs -/

section runs

open SevenOver (Looking)
open SevenCalls (Even even_of)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ : ℝ}

/-- A complete break that no pending move spoils is settled. -/
theorem rest_over {n : ℕ} {x y : Fin n → ℝ × ℝ} {V h : ℝ} (hR : SevenSpan.Rest V x y) (hW : WaitX x h) : Settled x y := by
  intro b l hl
  obtain ⟨b', l', hl', h3⟩ := hR.low
  have e1 := (hW.1 b l hl).2
  have e2 := (hW.1 b' l' hl').2
  obtain ⟨k1, k2, -, -⟩ := hR.lead b l hl
  refine ⟨⟨k1, by rw [k2]; exact k1⟩, fun f hf => ?_⟩
  obtain ⟨k3, k4, -⟩ := hR.foll f hf
  constructor <;> linarith

/-- Before the start is over no break is complete (the argument of `SevenBreakReturns.no_break`, which this file cannot
import). -/
theorem no_wait (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {T : ℕ} (hO : ∀ s ≤ T, ¬ Over r α c s) {t : ℕ} (ht : t ≤ T) :
    ¬ ∃ h, WaitX (placesAt r α c t) h := fun hW => by
  have hW' : SevenSpan.Complete r α c t := SevenMixed.wait_x.2 hW
  have hex : ∃ t, SevenSpan.Complete r α c t := ⟨t, hW'⟩
  have h1 : Nat.find hex ≤ t := Nat.find_min' hex hW'
  obtain ⟨V, hV⟩ := SevenEvenClimb.trueBreaks δ hδ w hn h2 r hr α c hF (Nat.find hex)
    (fun s hs h => hO s (hs.trans (h1.trans ht)) (.inl h)) (fun s hs => Nat.find_min hex hs) (Nat.find_spec hex)
  obtain ⟨h, hh⟩ := SevenMixed.wait_x.1 (Nat.find_spec hex)
  exact hO _ (h1.trans ht) (.inr (.inl (rest_over hV hh)))

/-- **The followers rest at the rows of `Ξ` at time `t`**: places and targets are within `1/4` of the rows, those of the far
followers on them, and the ways of the leaders are calm. -/
structure Rests (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (t : ℕ) : Prop where
  place : Close e w.1.col Ξ (placesAt r α c t)
  aim : Close e w.1.col Ξ (aimsAt r α c t)
  lead : ∀ b l, Leads (placesAt r α c t) b l → Calm e w.1.col b Ξ (placesAt r α c t l) (aimsAt r α c t l)

/-- One event keeps the way of a leader calm, if the followers are near the rows.  Nothing is asked of the other leader. -/
theorem calm_next (D : Even r α c e) (hR : Varied e w.1.col) {t : ℕ} (hK : Close e w.1.col Ξ (placesAt r α c t)) {b : ℝ}
    {l : Fin w.1.n} (hl : Leads (placesAt r α c t) b l)
    (h : Calm e w.1.col b Ξ (placesAt r α c t l) (aimsAt r α c t l)) :
    Calm e w.1.col b Ξ (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) := by
  rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, s, hQ, hs, hT⟩
  · rw [e1, e2]; exact h.move b0 b1
  · rw [e1]
    exact (lead_calm D.n5 D.even (D.cells t) hK hR hl h.start hQ hs).toward hT

/-- One event keeps the rest. -/
theorem Rests.next (D : Even r α c e) (hR : Varied e w.1.col) {t : ℕ} (hW : ¬ ∃ h, WaitX (placesAt r α c t) h)
    (h : Rests r α c e Ξ t) : Rests r α c e Ξ (t + 1) := by
  have hq : ∀ b l, Leads (placesAt r α c t) b l → Quiet e w.1.col b Ξ (placesAt r α c t l) := fun b l hl => (h.lead b l hl).start
  have mix : ∀ {β a z ρ : ℝ}, 0 ≤ β → β ≤ 1 → |a - ρ| ≤ 1 / 4 → |z - ρ| ≤ 1 / 4 → |a + β * (z - a) - ρ| ≤ 1 / 4 :=
    fun {β a z ρ} b0 b1 h1 h2 => by
      rw [abs_le] at h1 h2 ⊢
      have a1 := le_mix (r := ρ - 1 / 4) b0 b1 (by linarith [h1.1] : ρ - 1 / 4 ≤ a) (by linarith [h2.1] : ρ - 1 / 4 ≤ z)
      have a2 := mix_le (r := ρ + 1 / 4) b0 b1 (by linarith [h1.2] : a ≤ ρ + 1 / 4) (by linarith [h2.2] : z ≤ ρ + 1 / 4)
      constructor <;> linarith
  have one : ∀ f, Fol e f → (|(placesAt r α c (t + 1) f).2 - rowOf w.1.col Ξ f| ≤ 1 / 4 ∧
      |(aimsAt r α c (t + 1) f).2 - rowOf w.1.col Ξ f| ≤ 1 / 4) ∧ (Far e w.1.col f →
      (placesAt r α c (t + 1) f).2 = rowOf w.1.col Ξ f ∧ (aimsAt r α c (t + 1) f).2 = rowOf w.1.col Ξ f) := fun f hf => by
    have a1 := h.place.near f hf
    have a2 := h.aim.near f hf
    rcases D.event t f with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, s, hQ, hs, β, b0, b1, hz, -⟩
    · rw [e1, e2, part_snd]
      refine ⟨⟨mix b0 b1 a1 a2, a2⟩, fun hF => ?_⟩
      rw [h.place.far f hF, h.aim.far f hF]
      exact ⟨by ring, rfl⟩
    · obtain ⟨s1, s2⟩ := foll_close D.n5 D.even (D.cells t) h.place hR hf hq hW hQ hs
      rw [e1, hz, part_snd]
      refine ⟨⟨a1, mix b0 b1 a1 s1⟩, fun hF => ?_⟩
      show _ ∧ _ + β * (s.2 + (placesAt r α c t f).2 - _) = _
      rw [s2 hF, h.place.far f hF]
      exact ⟨rfl, by ring⟩
  refine ⟨⟨fun f hf => (one f hf).1.1, fun f hf => ((one f hf.1).2 hf).1⟩,
    ⟨fun f hf => (one f hf).1.2, fun f hf => ((one f hf.1).2 hf).2⟩, fun b l hl => ?_⟩
  have hl := D.lead t hl
  exact calm_next D hR h.place hl (h.lead b l hl)

/-- **The rest lasts until the start is over.** -/
theorem rests_on (D : Even r α c e) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col) {s T : ℕ}
    (hO : ∀ t ≤ T, ¬ Over r α c t) (h : Rests r α c e Ξ s) : ∀ t, s ≤ t → t ≤ T → Rests r α c e Ξ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t _ ih => exact fun h1 => (ih (by omega)).next D hR (no_wait D.pos D.adm D.n5 D.two hF hO (by omega))

/-- **A good view makes a leader calm**, whatever its old targets were, if the followers are near the rows. -/
theorem calm_after (D : Even r α c e) (hR : Varied e w.1.col) {t : ℕ} (hK : Close e w.1.col Ξ (placesAt r α c t))
    (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) {b : ℝ} {l : Fin w.1.n} (hl : Leads (placesAt r α c t) b l)
    (hL : Looking r α c t l) (hS : Sees r α c t l) :
    Calm e w.1.col b Ξ (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) := by
  have hH := no_homing D.n5 (D.cells t) hK hR
  rcases hS with ⟨H, h⟩ | ⟨a, ha, hS⟩
  · exact absurd ((SevenCalls.Even.home_iff t H).1 h) (hH H)
  obtain ⟨e1, -, -, Q, σ, s, hQ, hs, hT⟩ := hL
  rw [e1]
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · exact absurd ((homeAt_iff hv).1 h) (hH _)
  · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
  · exact absurd hl.2 (h' b hl.1)
  obtain rfl := wide_unique D.n5 hb₁ hl.1 hw₁ hl.2
  rcases hs with ⟨⟨a, -, hS⟩, hs⟩ | ⟨hno, -⟩
  · exact (good_calm D.n5 D.even (D.cells t) hK hR hl hQ hS hs).toward hT
  · refine absurd ⟨a, ha, ?_⟩ hno
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ hS

/-- **One good view of each leader is enough for the rest.**  If from `s₀` to `s` the followers are near the rows of `Ξ`, at `s`
their targets are too, and each leader has a good view in between, then at `s` they rest, whatever the old targets were. -/
theorem rests_of_looks (D : Even r α c e) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col)
    {s₀ s T : ℕ} (hO : ∀ t ≤ T, ¬ Over r α c t) (hs : s ≤ T) (hK : ∀ t, s₀ ≤ t → t ≤ s → Close e w.1.col Ξ (placesAt r α c t))
    (hA : Close e w.1.col Ξ (aimsAt r α c s)) (h0 : s₀ ≤ s) (hL : ∀ b l, Leads (placesAt r α c s) b l →
      ∃ u, s₀ ≤ u ∧ u < s ∧ Looking r α c u l ∧ Sees r α c u l) : Rests r α c e Ξ s := by
  refine ⟨hK s h0 le_rfl, hA, fun b l hl => ?_⟩
  obtain ⟨u, u0, u1, hu, hS⟩ := hL b l hl
  have go : ∀ t, u + 1 ≤ t → t ≤ s → Calm e w.1.col b Ξ (placesAt r α c t l) (aimsAt r α c t l) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => calm_after D hR (hK u u0 u1.le) (no_wait D.pos D.adm D.n5 D.two hF hO (by omega)) (D.lead u hl) hu hS
    | succ t h1 ih => exact fun h2 => calm_next D hR (hK t (by omega) (by omega)) (D.lead t hl) (ih (by omega))
  exact go s u1 le_rfl

/-- **`Ξ` never changes.**  Even `n`, an admitted run from a frame, and in each half two colours with three far followers
(`rich_of_five`: five followers are enough).  If at time `s` the followers rest at the rows of `Ξ` and the ways of the
leaders are calm, then until the start is over:

1. every follower is within `1/4` of its row under `Ξ`, and the far ones never leave it;
2. if all followers are on the rows of some `Ξ'`, then `Ξ' = Ξ`;
3. every reading `X` that makes the view of a robot sound is `Ξ`. -/
theorem xi_fixed (D : Even r α c e) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col) {s T : ℕ}
    (hO : ∀ t ≤ T, ¬ Over r α c t) (h : Rests r α c e Ξ s) {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) :
    (∀ f, Inner w.1.n (placesAt r α c t f).1 → |(placesAt r α c t f).2 - rowOf w.1.col Ξ f| ≤ 1 / 4 ∧
      (Far e w.1.col f → (placesAt r α c t f).2 = rowOf w.1.col Ξ f)) ∧
    (∀ Ξ', (∀ f, Inner w.1.n (placesAt r α c t f).1 → (placesAt r α c t f).2 = rowOf w.1.col Ξ' f) → Ξ' = Ξ) ∧
    ∀ i S X v, Shows w.1.col (placesAt r α c t) i v S →
      (InService w.1.n (palette w.1.col) S X ∨ InFinal w.1.n (palette w.1.col) S X) → X = Ξ - v := by
  have hK := (rests_on D hF hR hO h t h1 h2).place
  refine ⟨fun f hf => ⟨hK.near f ((fol_iff D.n5 (D.cells t)).2 hf), hK.far f⟩, fun Ξ' h3 => ?_, fun i S X v hV hX =>
    varied_xi D.n5 D.even (D.cells t) hK hR hV hX⟩
  obtain ⟨b, hb⟩ := exists_base w.1.n
  obtain ⟨g₁, -, -, -, ⟨g1, -⟩, -⟩ := hR.two hb ⟨0, by have := D.n5; omega⟩
  have a1 := h3 g₁ ((fol_iff D.n5 (D.cells t)).1 g1.1)
  rw [hK.far g₁ g1] at a1
  unfold rowOf row at a1
  linarith

/-- **The only cause that is left is the last signal**: if at time `t` a follower is not on its row, then for some base it is
the closest one of its colour, and it is at most `1/4` off. -/
theorem off_closest (D : Even r α c e) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col) {s T : ℕ}
    (hO : ∀ t ≤ T, ¬ Over r α c t) (h : Rests r α c e Ξ s) {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {f : Fin w.1.n}
    (hf : Inner w.1.n (placesAt r α c t f).1) (hoff : (placesAt r α c t f).2 ≠ rowOf w.1.col Ξ f) :
    |(placesAt r α c t f).2 - rowOf w.1.col Ξ f| ≤ 1 / 4 ∧ ∃ b, Base w.1.n b ∧
      ∀ g, Inner w.1.n (placesAt r α c t g).1 → w.1.col g = w.1.col f →
        |(placesAt r α c t f).1 - b| ≤ |(placesAt r α c t g).1 - b| := by
  obtain ⟨a1, a2⟩ := (xi_fixed D hF hR hO h h1 h2).1 f hf
  refine ⟨a1, ?_⟩
  by_contra hcon
  push Not at hcon
  have hf' := (fol_iff D.n5 (D.cells t)).2 hf
  refine hoff (a2 ⟨hf', fun b hb => ?_⟩)
  obtain ⟨g, hg, hgc, hlt⟩ := hcon b hb
  have hg' := (fol_iff D.n5 (D.cells t)).2 hg
  rw [at_col D.n5 (D.cells t) hg', at_col D.n5 (D.cells t) hf'] at hlt
  exact ⟨g, hg', hgc, hlt⟩

/-- **The plain form**: at time `s` places and targets of all followers are on the rows of `Ξ` and the ways of the leaders are
calm; in each half two colours have five followers.  If at a time `t ≥ s` before the end of the start all followers are on the
rows of `Ξ'`, then `Ξ' = Ξ`, and in between no follower was more than `1/4` off its row. -/
theorem rows_same (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) :
    ∃ e : Fin w.1.n ≃ Fin w.1.n, (∀ t, Cells (placesAt r α c t) e) ∧
      ((∀ b, Base w.1.n b → ∃ q q', q ≠ q' ∧
        5 ≤ (Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ w.1.col f = q).card ∧
        5 ≤ (Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ w.1.col f = q').card) →
      ∀ s T, (∀ t ≤ T, ¬ Over r α c t) →
      (∀ f, Inner w.1.n (placesAt r α c s f).1 →
        (placesAt r α c s f).2 = rowOf w.1.col Ξ f ∧ (aimsAt r α c s f).2 = rowOf w.1.col Ξ f) →
      (∀ b l, Leads (placesAt r α c s) b l → Calm e w.1.col b Ξ (placesAt r α c s l) (aimsAt r α c s l)) →
      ∀ t, s ≤ t → t ≤ T →
        (∀ Ξ', (∀ f, Inner w.1.n (placesAt r α c t f).1 → (placesAt r α c t f).2 = rowOf w.1.col Ξ' f) → Ξ' = Ξ) ∧
        ∀ f, Inner w.1.n (placesAt r α c t f).1 → |(placesAt r α c t f).2 - rowOf w.1.col Ξ f| ≤ 1 / 4) := by
  obtain ⟨e, D⟩ := even_of hδ hr hn h2 hodd hF
  refine ⟨e, D.cells, fun h5 s T hO hrow hcalm t h1 h3 => ?_⟩
  have get := fun f (hf : Fol e f) => hrow f ((fol_iff hn (D.cells s)).1 hf)
  have hs : Rests r α c e Ξ s := ⟨⟨fun f hf => by rw [(get f hf).1, sub_self, abs_zero]; norm_num, fun f hf => (get f hf.1).1⟩,
    ⟨fun f hf => by rw [(get f hf).2, sub_self, abs_zero]; norm_num, fun f hf => (get f hf.1).2⟩, hcalm⟩
  obtain ⟨a1, a2, -⟩ := xi_fixed D hF (rich_of_five hn hodd h5) hO hs h1 h3
  exact ⟨a2, fun f hf => (a1 f hf).1⟩

end runs

end SevenRowGroups

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
