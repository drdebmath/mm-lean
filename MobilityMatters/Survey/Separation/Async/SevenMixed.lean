module

public import MobilityMatters.Survey.Separation.Async.SevenStretch
public import MobilityMatters.Survey.Separation.Async.SevenTrueBreaks
public import MobilityMatters.Survey.Separation.Shared.DupLooksOfChange

@[expose] public section

/-!
# Seventh revision for `separation/async`: `MixedEnds`, from `Span` and one open statement about the followers

Hub task 7184.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`MixedEnds` is not refuted.  It is proved from `Span` and `NoSink`; from `Span` alone if the spacing `α` of the frame is at
least the minimum move `δ`.**  In a `Mixed` stretch one leader, the good one, has only good views (sound places or a
homecoming), the other one, the bad one, has none.

| source | Lean | status |
|---|---|---|
| ours, case 3 of `StartEnds`, on pp. 187-189 | `SevenStartEnds.MixedEnds` by `SevenMixed.mixedEnds_of` | PROVED (CONDITIONAL: `Span`, `NoSink`), `C = 120`; `Span` is false, so it gives nothing |
| ours: the same for frames with `δ ≤ α` | `SevenMixed.mixed_wide` | PROVED (CONDITIONAL: `Span`), `C = 120`; `Span` is false, so it gives nothing |
| ours, the open part: while the bad leader is exactly on its base column, the followers of its half do not all sink by more than `κ + 1/2` | `SevenMixed.NoSink` | PROVED for odd `n` and for `n ≥ 10` (`SevenNoSink.noSink_ten`, `noSink_of`, task 7195); **OPEN** for `n = 6` and `n = 8` |
| ours: from two epochs after its start, no *Look* of the bad leader in the stretch is a homecoming or sound, also at a complete break | `SevenMixed.Duo.never_called` | PROVED, no open statement; as long as the start is not `Over` (`hO`) |
| ours: once the bad leader is outside its base, the start is over within six epochs | `SevenMixed.Duo.over_outside` | PROVED, no open statement; stated as a contradiction from `¬ Over`, with the hypotheses that no *Look* of the bad leader is a homecoming or sound (`hB`) and that its target is ahead of it (`hJ`), which `mixed_of` supplies after the first epochs |
| ours: a finished move down to `2 κ + 2` below the lowest follower spoils a later *Look* of the good leader | `SevenMixed.Duo.full_down` | PROVED (CONDITIONAL: `NoSink`; it is used only on the base column) |
| ours: the count of all other moves of a leader that is not outside | `SevenMixed.Duo.count` | PROVED; the bounds of the heights are its hypotheses (from `Span` in `mixed_of`) |
| p. 188: one *Look* of an end leader, of a follower, every rule | `SevenMixed.rule_lead`, `SevenMixed.rule_foll` | PROVED |
| p. 188: signals for different columns are at different distances from the base column, none is on it | `SevenMixed.sig_col`, `SevenMixed.sig_off` | PROVED |

`Span` is stated in `Async/RevisedSeven.lean` and is false (`not_span`, `Async/SevenLowLooks.lean`, task 7190); it is only an
explicit hypothesis here.  `TrueBreaks` is not
needed: complete breaks that are only transient are covered.  `FewReturns`, `PhiDrops` (both false), `StartLength`,
`StartEnds` are not used.  Odd `n` does not occur (`SevenStartEnds.mixed_even`).

## Why

*Outside* (`over_outside`).  No view is sound, so no follower gets a new target except at a complete break, and the good
leader looks only at homecomings and complete breaks.  So it stays on one home line, to the row `H`, and all complete breaks
are at the height `H + 1/10`.  After one more epoch every follower is at its target or goes down to `H`, and none is below `H`.
Two *Looks* of the good leader with a *Look* of the bad one between them: at both, the bad leader is on its home line.  It goes
only out and down, so it did not move, and it had no pending target at the first one.  That state is `Homing` or `Settled`.

*Inside* (`count`, `full_down`).  A *Look* sends the bad leader `2/5` or more outside, or at least `δ` out or down, or it
finishes a move to `2 κ + 2` below the lowest follower.  `Span` bounds the number of the first two kinds.  A move of the third
kind can be shorter than `δ`, so **the floor of `Span` does not pay for it**; this is the point that the plan of tasks 7166 and
7174 did not see.  After it the good leader needs a sound view or a homecoming, so *all* followers must have gone down by more
than `κ + 1` meanwhile.
Inside its base column the leader gives signals to at most one follower of its half (`sig_col`), and the others stay.
On its base column it gives none, and what is left is `NoSink`.  If `δ ≤ α`, a move of the third kind is longer than `α / 2`,
or one follower blocks at once, and `Span` is enough.

## What is left (a flat list)

1. `NoSink`.  These followers move only by last signals and back to their rows, at most `1/2` a *Look*, and only while both
   leaders are exactly on their base columns.  By hand, not proved: the readings `Ξ` of all these *Looks* are equal up to
   whole rows, since at most one follower for each leader can be off its row; then no follower of the half sinks by more than
   `1/2`.  To do: this invariant with old targets, and with services of the other leader for its own half in between.
2. `Span` itself (`SevenSpan.span_of`).

A refutation of `NoSink` would not refute `MixedEnds`: the sinking would have to be repeated in a number of epochs that is not
bounded by the size of the start.

## Search: evidence, not a proof

Own C++ program with the literal rule for `NoSink`, about 11 CPU-minutes, **doubles, tolerance `10⁻⁷`, not exact arithmetic**:
beam search from planted states that a run need not reach (followers near the rows of one `Ξ`, some with old targets; one
leader goes down on its base column), scored by the least fall of a follower of the half.  `n = 6` and `8`, two and three
colours, 6241 starts, `2.1·10⁸` steps: the least fall is at most `1/4`; more than `κ + 1/2 ≥ 5/2` is needed.
**No control that finds a fault was run**, and larger teams were searched less, so this is weak evidence.  Whole `Mixed`
stretches were searched in task 7174 (at most two epochs long).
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

namespace SevenMixed

open Settle (Cells facts_of lt_mix mix_lt le_mix mix_le)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (Stay offs_mix offs_end sign_sq)

/-! ## One *Look*, every rule -/

section units

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ H h β : ℝ} {i l : Fin n} {z : ℝ × ℝ}

/-- Robot `i` looks at the places `x` and gets the target `z`: a point of its way to the destination of the rules, which is
the destination itself or at least `ρ` away. -/
def Turn (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (ρ : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ (Q : GridView m) (σ β : ℝ) (s : ℝ × ℝ), (σ = 1 ∨ σ = -1) ∧ Sight (lower (x i).2 x) col i Q ∧
    GridStep σ n (palette col) Q (x i).1 s ∧ 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (s.1, s.2 + (x i).2) β ∧
    (β = 1 ∨ ρ ^ 2 ≤ Service.sqDist (x i) z)

/-- The places are sound for some own colour of robot `i`. -/
def Snd (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) : Prop :=
  ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = i then a else col j))

theorem home_x : (∃ H, HomeAt n (Finset.univ.image x) H) ↔ ∃ H, HomeX x H :=
  ⟨fun ⟨_, h⟩ => ⟨_, (SevenOver.homeAt_iff (SevenSpan.image_iff x)).1 h⟩,
    fun ⟨H, h⟩ => ⟨H, (SevenOver.homeAt_iff (SevenSpan.image_iff x)).2 (by rwa [add_zero])⟩⟩

theorem wait_x : (∃ h, WaitAt n (Finset.univ.image x) h) ↔ ∃ h, WaitX x h :=
  ⟨fun ⟨_, h⟩ => ⟨_, (SevenOver.waitAt_iff (SevenSpan.image_iff x)).1 h⟩,
    fun ⟨H, h⟩ => ⟨H, (SevenOver.waitAt_iff (SevenSpan.image_iff x)).2 (by rwa [add_zero])⟩⟩

/-- The destination `t` of a leader with base `b` that breaks; `w` is the least height of a follower. -/
def Goes (κ : ℕ) (x : Fin n → ℝ × ℝ) (b : ℝ) (i : Fin n) (w : ℝ) (t : ℝ × ℝ) : Prop :=
  (offs b (x i).1 = 2 / 5 ∧ ((t.1 = (x i).1 ∧ t.2 ≤ (x i).2) ∨
    (w + 1 / 10 < (x i).2 ∧ offs b t.1 = 1 / 2 ∧ t.2 = (x i).2))) ∨
  (offs b (x i).1 ≠ 2 / 5 ∧ ((offs b t.1 = 2 / 5 ∧ t.2 = (x i).2) ∨
    (w + 3 / 4 < (x i).2 ∧ offs b t.1 = 1 / 2 ∧ t.2 = (x i).2) ∨
    (t.1 = (x i).1 ∧ t.2 = w - 2 * κ - 2 ∧ t.2 ≤ (x i).2)))

/-- **One *Look* of an end leader**, every rule: homecoming; complete break; sound places; the break. -/
theorem rule_lead (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) :
    (∃ H, HomeX x H ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (b, H) β) ∨
    ((∃ h, WaitX x h) ∧ z = x i) ∨
    (Snd col x i ∧ |(x i).1 - b| < 1 / 3 ∧ |z.1 - b| ≤ 1 / 3) ∨
    ((¬ ∃ h, WaitX x h) ∧ ¬ Snd col x i ∧ ∃ w, (∃ g, Inner n (x g).1 ∧ (x g).2 = w) ∧
      (∀ g, Inner n (x g).1 → w ≤ (x g).2) ∧ ∃ t β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) t β ∧
        (β = 1 ∨ ρ ^ 2 ≤ Service.sqDist (x i) z) ∧ Goes (palette col).card x b i w t) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hc' : Cells (lower (x i).2 x) e := hc
  have hF : Facts n (palette col) Q (x i).1 := facts_of (x := lower (x i).2 x) hn hc' hQ
  rcases hs with ⟨-, H, hH, ⟨hu, -⟩ | ⟨-, b', hb', hw', rfl⟩⟩ | ⟨-, ⟨-, h, hW, ⟨hu, -⟩ | ⟨-, rfl⟩⟩ | ⟨hW, hs⟩⟩
  · exact absurd hl.2 (hu b hl.1)
  · obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
    exact .inl ⟨_, (SevenOver.homeAt_iff hA).1 hH, β, b0, b1, hz⟩
  · exact absurd hl.2 (hu b hl.1)
  · refine .inr (.inl ⟨⟨_, (SevenOver.waitAt_iff hA).1 hW⟩, ?_⟩)
    rw [hz]; exact SevenSpan.way_self (x i) β
  have hW' : ¬ ∃ h, WaitX x h := fun ⟨h, h'⟩ => hW ⟨h - (x i).2, (SevenOver.waitAt_iff hA).2 (by rwa [sub_add_cancel])⟩
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have hone : ∀ q ∈ Q, ¬ Wide q.1.1 b' := fun q hq hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact hj (SevenSpan.lead_one hn hc ⟨hb', hw⟩ hl)
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hS⟩, ht⟩ | ⟨hno, w, ⟨⟨q, hq, hqf, hqw⟩, hlow⟩, hB⟩
  · refine .inr (.inr (.inl ⟨⟨c, hcK, ?_⟩, (hS.1 b' hb' _ (Finset.mem_insert_self _ _) hw').1, ?_⟩))
    · rw [Length.sight_insert _ hQ rfl] at hS
      have h := Length.sound_down (-(x i).2) hS
      rwa [back] at h
    · have h1 := abs_le.1 (SevenTrueBreaks.sound_near hF hb' hw' hone hS ht)
      have h2 := abs_lt.1 (hS.1 b' hb' _ (Finset.mem_insert_self _ _) hw').1
      simp only at h2
      rw [hz]
      unfold partWay
      simp only
      rw [abs_le]
      constructor <;> nlinarith
  · refine .inr (.inr (.inr ⟨hW', ?_, w + (x i).2, ?_, fun g hg => ?_, (t.1, t.2 + (x i).2), β, b0, b1, hz, hd, ?_⟩))
    · rintro ⟨c, hcK, hS⟩
      refine hno ⟨c, hcK, ?_⟩
      rw [Length.sight_insert _ hQ rfl]
      exact Length.sound_down _ hS
    · obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
      obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
      exact ⟨j, h2, by rw [← hqw]; show (x j).2 = (x j).2 - (x i).2 + (x i).2; ring⟩
    · have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
      have := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
      change w ≤ (x g).2 - (x i).2 at this
      linarith
    · have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := SevenReturns.offs_half hb
      rcases hB with ⟨h, ⟨-, l, hlQ, ⟨b'', hb'', hne, hw'', ho, h3, h4⟩, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h5, rfl⟩⟩⟩ |
        ⟨h, ⟨h5, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨-, rfl⟩⟩⟩
      · exact .inl ⟨h, .inl ⟨rfl, by show l.1.2 + _ ≤ _; linarith⟩⟩
      · exact .inl ⟨h, .inl ⟨rfl, by show (0 : ℝ) + _ ≤ _; linarith⟩⟩
      · exact .inl ⟨h, .inr ⟨by linarith [not_le.1 h5], half, zero_add _⟩⟩
      · exact .inr ⟨h, .inl ⟨SevenReturns.offs_out hb _, zero_add _⟩⟩
      · exact .inr ⟨h, .inr (.inl ⟨by linarith [h6.2], half, zero_add _⟩)⟩
      · refine .inr ⟨h, .inr (.inr ⟨rfl, ?_, ?_⟩)⟩
        · show w - 2 * _ - 2 + (x i).2 = _; ring
        · show w - 2 * _ - 2 + (x i).2 ≤ _
          linarith [not_le.1 h5]

/-- What the view and the target of a follower `i` satisfy that moves when the break is not complete. -/
def Moved (κ : ℕ) (x : Fin n → ℝ × ℝ) (i : Fin n) (z : ℝ × ℝ) : Prop :=
  (∀ b l, Leads x b l → ¬ Outside b (x l).1 ∧ ∀ g, Inner n (x g).1 → (x g).2 < (x l).2 + κ + 1) ∧
  (x i).2 - κ - 1 / 2 ≤ z.2 ∧
  ∀ b l, Leads x b l → b ≠ 0 → Own b (x i).1 → ((x l).1 = b → (x i).2 - 1 / 2 ≤ z.2) ∧
    ((x l).1 ≠ b → ∃ Ξ k, 1 ≤ k ∧ k ≤ κ ∧ (x l).1 = (sig n κ b Ξ (x i).1 k).1)

/-- A signal is never exactly on the base column. -/
theorem sig_off (hb : Base n b) {u Ξ : ℝ} (hu : OnCol n u) (ho : Own b u) (hf : Foll n u) {k κ : ℕ} (k1 : 1 ≤ k)
    (k2 : k ≤ κ) : (sig n κ b Ξ u k).1 ≠ b := by
  obtain ⟨a, s, ha, ha2, hs, rfl⟩ := col_offset hb hu ho hf
  rw [sig_eval n κ b Ξ k ha hs]
  obtain ⟨t0, t1⟩ := theta_mem ha ha2 k1 k2
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  intro h
  simp only at h
  rcases hs with rfl | rfl <;> linarith

/-- **One column of a leader belongs to the signals of one follower**: signals for different columns of the own half are at
different distances from the base column. -/
theorem sig_col (hb : Base n b) {u u' Ξ Ξ' : ℝ} (hu : OnCol n u) (ho : Own b u) (hf : Foll n u) (hu' : OnCol n u')
    (ho' : Own b u') (hf' : Foll n u') {k k' κ : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ κ) (k1' : 1 ≤ k') (k2' : k' ≤ κ)
    (h : (sig n κ b Ξ u k).1 = (sig n κ b Ξ' u' k').1) : u = u' := by
  obtain ⟨a, s, ha, ha2, hs, rfl⟩ := col_offset hb hu ho hf
  obtain ⟨a', s', ha', ha2', hs', rfl⟩ := col_offset hb hu' ho' hf'
  rw [sig_eval n κ b Ξ k ha hs, sig_eval n κ b Ξ' k' ha' hs'] at h
  obtain ⟨t0, t1⟩ := theta_mem ha ha2 k1 k2
  obtain ⟨t0', t1'⟩ := theta_mem ha' ha2' k1' k2'
  have c1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  have c2 := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1'⟩
  simp only at h
  have key : s = s' ∧ Real.cos (theta n κ a k) = Real.cos (theta n κ a' k') := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
    · exact ⟨rfl, by linarith⟩
    · exfalso; linarith
    · exfalso; linarith
    · exact ⟨rfl, by linarith⟩
  obtain ⟨rfl, hcos⟩ := key
  have := Real.injOn_cos ⟨t0.le, by linarith [Real.pi_pos]⟩ ⟨t0'.le, by linarith [Real.pi_pos]⟩ hcos
  rw [(theta_inj ha ha' (by omega) k1 k2 k1' k2' this).1]

/-- **One *Look* of a follower**, every rule. -/
theorem rule_foll (hn : 5 ≤ n) (hc : Cells x e) (hi : Inner n (x i).1) (hT : Turn col x i ρ z) :
    ((∃ H, HomeX x H) ∧ z = x i) ∨
    (∃ h, WaitX x h ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) ((x i).1, h - 1 / 10) β) ∨
    ((¬ ∃ h, WaitX x h) ∧ (z = x i ∨ Moved (palette col).card x i z)) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  by_cases hW : ∃ h, WaitX x h
  · rcases id hs with ⟨-, H, hH, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨-, h, hW', ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨h, -⟩⟩
    · exact .inl ⟨⟨_, (SevenOver.homeAt_iff hA).1 hH⟩, stay ht⟩
    · exact absurd hi hu
    · refine .inr (.inl ⟨_, (SevenOver.waitAt_iff hA).1 hW', β, b0, b1, ?_⟩)
      rw [hz, ht]
      congr 2
      ring
    · exact absurd hi hu
    · obtain ⟨h', hh⟩ := hW
      exact absurd ⟨h' - (x i).2, (SevenOver.waitAt_iff hA).2 (by rwa [sub_add_cancel])⟩ h
  refine .inr (.inr ⟨hW, ?_⟩)
  have hW0 : ¬ ∃ h, WaitAt n (Finset.univ.image x) h := fun h => hW (wait_x.1 h)
  rcases SevenTrueBreaks.foll_look hi ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz⟩ hW0 with h | ⟨h1, ⟨h2, -⟩, -, -⟩
  · exact .inl h
  refine or_iff_not_imp_left.2 fun hmove => ?_
  have ez : z.2 = (x i).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd (stay ht) hmove
  · exact absurd hi hu
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd hi hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd (stay ht) hmove
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  have hli : ∀ {b l}, Leads x b l → l ≠ i := fun hl h => hi _ hl.1 (h ▸ hl.2)
  refine ⟨fun b l hl => ⟨(hS.1 b hl.1 _ (hin _ (hQ.mem (hli hl))) hl.2).2, (h1 b l hl).2⟩, h2, fun b l hl hb0 ho => ?_⟩
  have hodd : ¬ Odd n := fun h => hb0 ((base_odd h).1 hl.1)
  have hcol : OnCol n (x i).1 := by
    rcases hc i with ⟨hb', hw'⟩ | ⟨-, e'⟩
    · exact absurd hw' (hi _ hb')
    · exact ⟨e i, (e i).isLt, e'⟩
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b₁, hb₁, q, hq, hnear, Ξ, k, ⟨hsig, k1, k2, ho₁, -, -⟩, hr, h0, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨hno, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · -- a signal, from the leader of the own half
    have e1 : b₁ = b := by
      obtain ⟨a, s, ha, ha2, hs, hu⟩ := col_offset hl.1 hcol ho hi.foll
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have hh : half n = ((n : ℝ) - 1) / 2 := rfl
      have hnr : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have hu0 : (x i).1 ≠ 0 := fun h0 => by
        obtain ⟨j, hj, hj'⟩ := hcol
        rw [h0, hh] at hj'
        have : (2 * j + 1 : ℝ) = n := by linarith
        exact hodd ⟨j, by exact_mod_cast this.symm⟩
      change 0 ≤ (x i).1 * b₁ at ho₁
      change 0 ≤ (x i).1 * b at ho
      rcases (base_even hodd).1 hl.1 with r1 | r1 <;> rcases (base_even hodd).1 hb₁ with r2 | r2
      · rw [r1, r2]
      · exfalso; rw [r1] at ho; rw [r2] at ho₁
        exact hu0 (by nlinarith)
      · exfalso; rw [r1] at ho; rw [r2] at ho₁
        exact hu0 (by nlinarith)
      · rw [r1, r2]
    subst e1
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    have hj : Leads x b₁ j := ⟨hb₁, wide_of_near hnear⟩
    obtain rfl := SevenSpan.lead_one hn hc hj hl
    have hsig' : (x j).1 = (sig n (palette col).card b₁ Ξ (x i).1 k).1 := by
      have := congrArg Prod.fst hsig
      exact this
    exact ⟨fun h => absurd (hsig'.symm.trans h) (sig_off hb₁ hcol ho hi.foll k1 k2), fun _ => ⟨Ξ, k, k1, k2, hsig'⟩⟩
  · exact absurd (stay ht) hmove
  · exact absurd (stay ht) hmove
  · -- a last signal, or back to the row
    refine ⟨fun _ => ?_, fun hne => absurd ⟨b, hl.1, _, hQ.mem (hli hl), hl.2, hne⟩ hno⟩
    have hown := (hR.1.1.2.1 _ (Finset.mem_insert_self _ _) hi.foll).1
    have p1 := abs_le.1 hown
    change -(1 / 4) ≤ (0 : ℝ) - row Ξ (rk (palette col) c') ∧ (0 : ℝ) - row Ξ (rk (palette col) c') ≤ 1 / 4 at p1
    have fin : -(1 / 2) ≤ t.2 := by
      rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨-, ⟨hSt, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
      · exact absurd (stay ht) hmove
      · rw [ht]; simp only; linarith [p1.2]
      · rw [ht]; simp only; linarith [p1.2]
      · exact absurd (stay ht) hmove
      · rw [ht]; simp only; linarith [p1.2]
    rw [ez]; nlinarith
  · exact absurd (stay ht) hmove

/-- `z` is on the home line of the base `b` to the row `H`, at most `2/5` outside. -/
def Line (b H : ℝ) (z : ℝ × ℝ) : Prop := (0 ≤ offs b z.1 ∧ offs b z.1 ≤ 2 / 5) ∧ z.2 = H + offs b z.1 / 4

theorem Line.mix (hb : b ≠ 0) {a z : ℝ × ℝ} (h1 : Line b H a) (h2 : Line b H z) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Line b H (partWay a z β) := by
  obtain ⟨⟨p1, p2⟩, p3⟩ := h1
  obtain ⟨⟨q1, q2⟩, q3⟩ := h2
  unfold Line partWay
  simp only
  rw [offs_mix hb]
  refine ⟨⟨le_mix b0 b1 p1 q1, mix_le b0 b1 p2 q2⟩, ?_⟩
  rw [p3, q3]; ring

theorem Line.base (b H : ℝ) : Line b H (b, H) := by
  unfold Line
  simp only
  rw [SevenOver.offs_self]
  norm_num

theorem Line.row {H' : ℝ} {z : ℝ × ℝ} (h : Line b H z) (h' : Line b H' z) : H = H' := by
  linarith [h.2, h'.2]

/-- **What the break does to a leader**: not further inside than it was or than `2/5`, not higher. -/
theorem goes_mono {w : ℝ} {t : ℝ × ℝ} {κ : ℕ} (hb : b ≠ 0) (hG : Goes κ x b i w t) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    min (2 / 5) (offs b (x i).1) ≤ offs b (partWay (x i) t β).1 ∧ (partWay (x i) t β).2 ≤ (x i).2 := by
  have k1 := min_le_left (2 / 5) (offs b (x i).1)
  have k2 := min_le_right (2 / 5) (offs b (x i).1)
  have key : min (2 / 5) (offs b (x i).1) ≤ offs b t.1 ∧ t.2 ≤ (x i).2 := by
    rcases hG with ⟨h, ⟨h1, h2⟩ | ⟨-, h1, h2⟩⟩ | ⟨h, ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨h1, -, h2⟩⟩
    · exact ⟨by rw [h1]; exact k2, h2⟩
    · exact ⟨by rw [h1]; linarith, h2.le⟩
    · exact ⟨by rw [h1]; exact k1, h2.le⟩
    · exact ⟨by rw [h1]; linarith, h2.le⟩
    · exact ⟨by rw [h1]; exact k2, h2⟩
  unfold partWay
  simp only
  rw [offs_mix hb]
  exact ⟨le_mix b0 b1 k2 key.1, mix_le b0 b1 le_rfl key.2⟩

/-- **What the break does to a leader that is not outside**: it gets a target `2/5` or more outside, or goes at least `ρ`
out or down, or goes straight down to `2 κ + 2` below the lowest follower. -/
theorem goes_far {w : ℝ} {t : ℝ × ℝ} {κ : ℕ} (hb : b ≠ 0) (hρ : 0 < ρ) (hG : Goes κ x b i w t) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hin : offs b (x i).1 ≤ 0) (hz : z = partWay (x i) t β) (hd : β = 1 ∨ ρ ^ 2 ≤ Service.sqDist (x i) z) :
    (2 / 5 ≤ offs b z.1 ∧ z.2 = (x i).2) ∨
    (offs b (x i).1 ≤ offs b z.1 ∧ z.2 ≤ (x i).2 ∧ ρ ≤ (offs b z.1 - offs b (x i).1) + ((x i).2 - z.2)) ∨
    (z.1 = (x i).1 ∧ z.2 = w - 2 * κ - 2) := by
  have far : 2 / 5 ≤ offs b t.1 → t.2 = (x i).2 → (2 / 5 ≤ offs b z.1 ∧ z.2 = (x i).2) ∨
      (offs b (x i).1 ≤ offs b z.1 ∧ z.2 ≤ (x i).2 ∧ ρ ≤ (offs b z.1 - offs b (x i).1) + ((x i).2 - z.2)) := by
    intro h1 h2
    have e2 : z.2 = (x i).2 := by rw [hz]; unfold partWay; simp only; rw [h2]; ring
    rcases hd with rfl | hd
    · refine .inl ⟨?_, e2⟩
      rw [hz]; unfold partWay; simp only
      rw [one_mul, add_sub_cancel]; exact h1
    · have e1 : offs b (x i).1 ≤ offs b z.1 := by
        rw [hz]; unfold partWay; simp only
        rw [offs_mix hb]; exact le_mix b0 b1 le_rfl (by linarith)
      refine .inr ⟨e1, e2.le, ?_⟩
      have e3 : Service.sqDist (x i) z = (offs b z.1 - offs b (x i).1) ^ 2 := by
        unfold Service.sqDist
        rw [e2, offs_end hb, offs_end hb]
        linear_combination (-(z.1 - (x i).1) ^ 2) * sign_sq hb
      rw [e3] at hd
      have := sq_le_sq.1 hd
      rw [abs_of_pos hρ, abs_of_nonneg (by linarith)] at this
      linarith
  rcases hG with ⟨h, -⟩ | ⟨h, ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨h1, h2, h3⟩⟩
  · rw [h] at hin; norm_num at hin
  · rcases far h1.ge h2 with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases far (by rw [h1]; norm_num) h2 with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · have e1 : z.1 = (x i).1 := by rw [hz]; unfold partWay; simp only; rw [h1]; ring
    rcases hd with rfl | hd
    · refine .inr (.inr ⟨e1, ?_⟩)
      rw [hz]; unfold partWay; simp only
      rw [one_mul, add_sub_cancel]; exact h2
    · have e2 : z.2 ≤ (x i).2 := by rw [hz]; unfold partWay; simp only; exact mix_le b0 b1 le_rfl h3
      refine .inr (.inl ⟨by rw [e1], e2, ?_⟩)
      have e3 : Service.sqDist (x i) z = ((x i).2 - z.2) ^ 2 := by
        unfold Service.sqDist
        rw [e1]; ring
      rw [e3] at hd
      have := sq_le_sq.1 hd
      rw [abs_of_pos hρ, abs_of_nonneg (by linarith)] at this
      rw [e1]; linarith

/-- Two followers in the half of an end base, for even `n`. -/
theorem two_foll (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : Cells x e) (hb : Base n b) :
    ∃ g g', (x g).1 ≠ (x g').1 ∧ (Inner n (x g).1 ∧ Own b (x g).1) ∧ Inner n (x g').1 ∧ Own b (x g').1 := by
  have h6 : 6 ≤ n := by
    rcases Nat.lt_or_ge n 6 with h | h
    · exact absurd ⟨2, by omega⟩ ho
    · exact h
  have hr : (6 : ℝ) ≤ n := by exact_mod_cast h6
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have pick : ∀ k (hk : k < n), ¬ Base n ((k : ℝ) - half n) → Own b ((k : ℝ) - half n) →
      ∃ g, (x g).1 = (k : ℝ) - half n ∧ Inner n (x g).1 ∧ Own b (x g).1 := by
    intro k hk hnb hown
    have h := hc (e.symm ⟨k, hk⟩)
    rw [Equiv.apply_symm_apply] at h
    rcases id h with ⟨hb', -⟩ | ⟨-, e'⟩
    · exact absurd hb' hnb
    · exact ⟨_, e', inner_of_fcol hn hnb h, by rw [e']; exact hown⟩
  rcases (base_even ho).1 hb with rfl | rfl
  · obtain ⟨g, e1, h1⟩ := pick (n - 2) (by omega) (by
      rw [Nat.cast_sub (by omega), base_even ho, hh]; push_cast; rintro (h | h) <;> linarith) (by
      unfold Own; rw [Nat.cast_sub (by omega), hh]; push_cast; nlinarith)
    obtain ⟨g', e2, h2⟩ := pick (n - 3) (by omega) (by
      rw [Nat.cast_sub (by omega), base_even ho, hh]; push_cast; rintro (h | h) <;> linarith) (by
      unfold Own; rw [Nat.cast_sub (by omega), hh]; push_cast; nlinarith)
    refine ⟨g, g', ?_, h1, h2⟩
    rw [e1, e2, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; intro h; linarith
  · obtain ⟨g, e1, h1⟩ := pick 1 (by omega) (by
      rw [base_even ho, hh]; push_cast; rintro (h | h) <;> linarith) (by
      unfold Own; rw [hh]; push_cast; nlinarith)
    obtain ⟨g', e2, h2⟩ := pick 2 (by omega) (by
      rw [base_even ho, hh]; push_cast; rintro (h | h) <;> linarith) (by
      unfold Own; rw [hh]; push_cast; nlinarith)
    refine ⟨g, g', ?_, h1, h2⟩
    rw [e1, e2]
    push_cast; intro h; linarith

/-- A leader outside its end base makes the places sound for nobody. -/
theorem out_not_snd (hl : Leads x b l) (ho : 0 < offs b (x l).1) (hb : b ≠ 0) (i : Fin n) : ¬ Snd col x i := by
  rintro ⟨a, -, h⟩
  exact SevenStretch.far_not_sound hl (.inr (SevenStretch.outside_of_offs hb ho)) a h

/-- In sound places no leader is `κ + 1` below a follower. -/
theorem snd_low (hS : Snd col x i) (hl : Leads x b l) {g : Fin n} (hg : Inner n (x g).1) :
    (x g).2 < (x l).2 + (palette col).card + 1 := by
  obtain ⟨a, -, h⟩ := hS
  exact sound_low h hl.1 (Finset.mem_image_of_mem (fun j => (x j, if j = i then a else col j)) (Finset.mem_univ l)) hl.2
    (Finset.mem_image_of_mem (fun j => (x j, if j = i then a else col j)) (Finset.mem_univ g)) hg

end units

/-! ## One event of a run, for one robot -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' H : ℝ} {l l' : Fin w.1.n}

/-- A robot that does not look keeps its target. -/
theorem looks_of_change (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} {i : Fin w.1.n}
    (h : aimAt r (t + 1) i ≠ aimAt r t i) : r.Looks t i :=
  looks_of_change_of hr h

/-- The setting: an admitted run, the cells `e` of the robots, and the two leaders `l`, `l'` with the end bases `b`, `b'`. -/
structure Duo (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) : Prop where
  pos : 0 < δ
  adm : EAdmitted (axesAt δ) w.1 r
  n5 : 5 ≤ w.1.n
  two : ∃ i j, w.1.col i ≠ w.1.col j
  even : ¬ Odd w.1.n
  stay : ∀ t, Stay r α c e t
  lead : ∀ t, Leads (plc r α c t) b l
  lead' : ∀ t, Leads (plc r α c t) b' l'
  ne : b ≠ b'
  b0 : b ≠ 0
  b0' : b' ≠ 0

namespace Duo

variable (D : Duo r α c e b b' l l')

include D

theorem symm : Duo r α c e b' b l' l :=
  ⟨D.pos, D.adm, D.n5, D.two, D.even, D.stay, D.lead', D.lead, D.ne.symm, D.b0', D.b0⟩

theorem cells (t : ℕ) : Cells (plc r α c t) e := fun j => ((D.stay t).2 j).1

theorem step_pos : 0 < δ / α := div_pos D.pos (D.stay 0).1

theorem inner {t : ℕ} (t' : ℕ) {g : Fin w.1.n} (h : Inner w.1.n (plc r α c t g).1) : Inner w.1.n (plc r α c t' g).1 :=
  Settle.same_inner D.n5 (D.cells t) (D.cells t') h

/-- A follower stays on its column. -/
theorem column {t : ℕ} (t' : ℕ) {g : Fin w.1.n} (h : Inner w.1.n (plc r α c t g).1) :
    (plc r α c t' g).1 = (plc r α c t g).1 :=
  (Settle.inner_at D.n5 (D.cells t') (D.inner t' h)).trans (Settle.inner_at D.n5 (D.cells t) h).symm

/-- There are only the two leaders. -/
theorem third {t : ℕ} {β : ℝ} {j : Fin w.1.n} (h : Leads (plc r α c t) β j) : (β = b ∧ j = l) ∨ (β = b' ∧ j = l') := by
  have h1 := (base_even D.even).1 h.1
  have h2 := (base_even D.even).1 (D.lead t).1
  have h3 := (base_even D.even).1 (D.lead' t).1
  have h4 := D.ne
  have : β = b ∨ β = b' := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> first
      | exact .inl (h1.trans h2.symm)
      | exact .inr (h1.trans h3.symm)
      | exact absurd (h2.trans h3.symm) h4
  rcases this with rfl | rfl
  · exact .inl ⟨rfl, SevenSpan.lead_one D.n5 (D.cells t) h (D.lead t)⟩
  · exact .inr ⟨rfl, SevenSpan.lead_one D.n5 (D.cells t) h (D.lead' t)⟩

/-- **A *Look*.** -/
theorem look {t : ℕ} {i : Fin w.1.n} (h : r.Looks t i) : tgt r α c t i = plc r α c t i ∧
    plc r α c (t + 1) = plc r α c t ∧ Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) := by
  have hFr := (D.stay t).framed
  have hx := hFr.inj D.n5
  have he := (D.stay t).2
  have hα := (D.stay t).1
  obtain ⟨z, σ, d, β, O, hi, hp, hg, hv, -, hσ, b0, b1, hz, hd, hD⟩ :=
    (run_event D.adm (fun a b e => hx (congrArg (fun q : P => q 0) e))).2 i h
  obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units D.n5 D.two hFr (fun i => (he i).1) hv hσ hD
  refine ⟨by unfold plc tgt shape; rw [hi], by unfold plc; rw [hp], Q, σ, β, s, hσ, hQ, hs, b0, b1, ?_, hd.imp_right fun hd => ?_⟩
  · have e1 : tgt r α c (t + 1) i = partWay (plc r α c t i) (spot w.1.n α c 0 d) β := by
      unfold plc tgt shape
      rw [hg, Function.update_self]
      exact shape_mix D.n5 (e i).isLt (he i).1 hcD b0 b1 hz
    rw [e1, ← eD]
    congr 1
    unfold plc shape spot
    refine Prod.ext rfl ?_
    simp only; ring
  · have cz : FCol w.1.n (e i) (fold w.1.n ((z 0 - c) / α)) := by
      rw [hz 0]; exact plane_between D.n5 hα (he i).1 hcD (on_way b0 b1)
    have h5 := Service.sqDist_spot (h := 0) D.n5 (e i).isLt D.pos.le (he i).1 cz hd
    have h6 : spot w.1.n α c 0 z = tgt r α c (t + 1) i := by
      unfold tgt shape; rw [hg, Function.update_self]
    rw [h6] at h5
    exact h5

/-- **One event, for one robot**: it goes on towards its target, or it looks. -/
theorem one (t : ℕ) (i : Fin w.1.n) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧
      tgt r α c (t + 1) i = tgt r α c t i) ∨
    (r.Looks t i ∧ tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) = plc r α c t ∧
      Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) := by
  by_cases hl : r.Looks t i
  · exact .inr ⟨hl, D.look hl⟩
  have ht : tgt r α c (t + 1) i = tgt r α c t i := by
    have : aimAt r (t + 1) i = aimAt r t i := by
      by_contra h; exact hl (looks_of_change D.adm h)
    unfold tgt shape; rw [this]
  have still : plc r α c (t + 1) i = plc r α c t i →
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧
        tgt r α c (t + 1) i = tgt r α c t i := fun h =>
    ⟨0, le_rfl, zero_le_one, by rw [h]; unfold partWay; simp, ht⟩
  refine .inl ?_
  rcases SevenTrueBreaks.run_sees D.adm D.n5 D.two (D.stay t).framed with ⟨hx, -⟩ | ⟨j, β, b0, b1, hx, hj, -⟩ | ⟨j, -, hx, -, -⟩
  · exact still (by rw [hx])
  · by_cases hij : i = j
    · subst hij; exact ⟨β, b0, b1, hx, ht⟩
    · exact still (hj i hij)
  · exact still (by rw [hx])

theorem leadLooks {t : ℕ} (h : r.Looks t l) (hW : ¬ ∃ h, WaitX (plc r α c t) h) : LeadLooks r α c t l :=
  ⟨h, ⟨b, D.lead t⟩, fun h' => hW (wait_x.1 h')⟩

omit D in
theorem sees_iff {t : ℕ} {i : Fin w.1.n} : Sees r α c t i ↔ (∃ H, HomeX (plc r α c t) H) ∨ Snd w.1.col (plc r α c t) i :=
  or_congr home_x Iff.rfl

/-- What a leader does that has only good views: homecoming, complete break, or sound places. -/
theorem good {s T t : ℕ} (hG : SevenStartEnds.Seen r α c s T l) (h1 : s ≤ t) (h2 : t < T) (h : r.Looks t l) :
    (∃ H, HomeX (plc r α c t) H ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ tgt r α c (t + 1) l = partWay (plc r α c t l) (b, H) β) ∨
    ((∃ h, WaitX (plc r α c t) h) ∧ tgt r α c (t + 1) l = plc r α c t l) ∨
    (Snd w.1.col (plc r α c t) l ∧ |(plc r α c t l).1 - b| < 1 / 3 ∧ |(tgt r α c (t + 1) l).1 - b| ≤ 1 / 3) := by
  obtain ⟨-, -, hT⟩ := D.look h
  rcases rule_lead D.n5 (D.cells t) (D.lead t) D.b0 hT with h3 | h3 | h3 | ⟨hW, hS, w', -, -, -⟩
  · exact .inl h3
  · exact .inr (.inl h3)
  · exact .inr (.inr h3)
  · rcases sees_iff.1 (hG t h1 h2 (D.leadLooks h hW)) with ⟨H, hH⟩ | hS'
    · obtain ⟨Q, σ, β, s', hσ, hQ, hs, b0, b1, hz, -⟩ := hT
      -- the rule H acts first
      rcases hs with ⟨-, H', hH', ⟨hu, -⟩ | ⟨-, b'', hb'', hw'', rfl⟩⟩ | ⟨hno, -⟩
      · exact absurd (D.lead t).2 (hu b (D.lead t).1)
      · obtain rfl := wide_unique D.n5 hb'' (D.lead t).1 hw'' (D.lead t).2
        exact .inl ⟨_, (SevenOver.homeAt_iff (SevenSpan.pts_iff hQ)).1 hH', β, b0, b1, hz⟩
      · exact absurd ⟨H - (plc r α c t l).2, (SevenOver.homeAt_iff (SevenSpan.pts_iff hQ)).2 (by rwa [sub_add_cancel])⟩ hno
    · exact absurd hS' hS

end Duo

/-! ## A leader on a home line, and what the followers then do -/

/-- The leader is `2/5` outside on the home line to `H`, with its target on this line. -/
def Park (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  offs b (plc r α c t l).1 = 2 / 5 ∧ Line b H (plc r α c t l) ∧ Line b H (tgt r α c t l)

theorem offs_near {u : ℝ} (h : |u - b| ≤ 1 / 3) : offs b u < 2 / 5 := by
  have := (SevenTrueBreaks.offs_le b u).trans h
  linarith

namespace Duo

variable (D : Duo r α c e b b' l l')

include D

/-- A leader that looks only at homecomings and complete breaks stays on one home line. -/
theorem line_run {p t : ℕ} (hpt : p ≤ t) (hx : Line b H (plc r α c p l)) (hy : Line b H (tgt r α c p l))
    (hg : ∀ u, p ≤ u → u < t → r.Looks u l →
      (∃ H, HomeX (plc r α c u) H ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ tgt r α c (u + 1) l = partWay (plc r α c u l) (b, H) β) ∨
      tgt r α c (u + 1) l = plc r α c u l) : Line b H (plc r α c t l) ∧ Line b H (tgt r α c t l) := by
  induction t, hpt using Nat.le_induction with
  | base => exact ⟨hx, hy⟩
  | succ t hpt ih =>
    obtain ⟨i1, i2⟩ := ih fun u h1 h2 => hg u h1 (by omega)
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2, -⟩
    · rw [e1, e2]; exact ⟨i1.mix D.b0 i2 b0 b1, i2⟩
    · rw [e2]
      refine ⟨i1, ?_⟩
      rcases hg t hpt (by omega) hl with ⟨H', hH, β, b0, b1, e3⟩ | e3
      · obtain rfl := i1.row (hH.2.1 b l (D.lead t))
        rw [e3]; exact i1.mix D.b0 (Line.base b H) b0 b1
      · rw [e3]; exact i1

/-- **After its first good *Look* the good leader waits at one place since then, or it is less than `2/5` outside.** -/
theorem park_run {s T p : ℕ} (hG : SevenStartEnds.Seen r α c s T l) (hsp : s ≤ p) (hl : r.Looks p l) :
    ∃ H, ∀ t, p < t → t ≤ T → (∀ u, p < u → u ≤ t → Park r α c b H l u) ∨
      (offs b (plc r α c t l).1 < 2 / 5 ∧ offs b (tgt r α c t l).1 < 2 / 5) := by
  by_cases hpT : p < T
  swap
  · exact ⟨0, fun t h1 h2 => absurd h2 (by omega)⟩
  have hb := D.b0
  -- a *Look* from less than `2/5`
  have inn : ∀ t, s ≤ t → t < T → r.Looks t l → offs b (plc r α c t l).1 < 2 / 5 → offs b (tgt r α c (t + 1) l).1 < 2 / 5 := by
    intro t h1 h2 h3 h4
    rcases D.good hG h1 h2 h3 with ⟨H, hH, β, b0, b1, e1⟩ | ⟨⟨h, hW⟩, -⟩ | ⟨-, -, h5⟩
    · rw [e1]
      show offs b (_ + β * (b - _)) < 2 / 5
      rw [offs_mix hb, SevenOver.offs_self]
      exact mix_lt b0 b1 h4 (by norm_num)
    · exact absurd (hW.1 b l (D.lead t)).1 h4.ne
    · exact offs_near h5
  obtain ⟨e1, e2, -⟩ := D.look hl
  have start : ∃ H, Park r α c b H l (p + 1) ∨
      (offs b (plc r α c (p + 1) l).1 < 2 / 5 ∧ offs b (tgt r α c (p + 1) l).1 < 2 / 5) := by
    rcases D.good hG hsp hpT hl with ⟨H, hH, β, b0, b1, e3⟩ | ⟨⟨h, hW⟩, e3⟩ | ⟨-, h4, h5⟩
    · have hL : Line b H (plc r α c p l) := hH.2.1 b l (D.lead p)
      rcases hL.1.2.lt_or_eq with h | h
      · exact ⟨H, .inr ⟨by rw [e2]; exact h, inn p hsp hpT hl h⟩⟩
      · exact ⟨H, .inl ⟨by rw [e2]; exact h, by rw [e2]; exact hL, by rw [e3]; exact hL.mix hb (Line.base b H) b0 b1⟩⟩
    · obtain ⟨h1, h2⟩ := hW.1 b l (D.lead p)
      have hL : Line b (h - 1 / 10) (plc r α c p l) := ⟨by rw [h1]; norm_num, by rw [h1, h2]; ring⟩
      exact ⟨h - 1 / 10, .inl ⟨by rw [e2]; exact h1, by rw [e2]; exact hL, by rw [e3]; exact hL⟩⟩
    · exact ⟨0, .inr ⟨by rw [e2]; exact offs_near h4.le, offs_near h5⟩⟩
  obtain ⟨H, hst⟩ := start
  refine ⟨H, fun t h1 => ?_⟩
  induction t, h1 using Nat.le_induction with
  | base =>
    exact fun _ => hst.imp_left fun h u h1 h2 => by
      obtain rfl : u = p + 1 := by omega
      exact h
  | succ t hpt ih =>
    intro htT
    have hpt' : p < t := hpt
    rcases ih (by omega) with h | ⟨h3, h4⟩
    · obtain ⟨p1, p2, p3⟩ := h t hpt' le_rfl
      have ext : Park r α c b H l (t + 1) → ∀ u, p < u → u ≤ t + 1 → Park r α c b H l u := fun h' u h1 h2 => by
        rcases Nat.lt_or_ge u (t + 1) with h3 | h3
        · exact h u h1 (by omega)
        · obtain rfl : u = t + 1 := by omega
          exact h'
      rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2, -⟩
      · have hm := p2.mix hb p3 b0 b1
        rcases hm.1.2.lt_or_eq with h5 | h5
        · refine .inr ⟨by rw [e1]; exact h5, ?_⟩
          rw [e2]
          refine lt_of_le_of_ne p3.1.2 fun h6 => ?_
          change offs b (_ + β * (_ - _)) < 2 / 5 at h5
          rw [offs_mix hb, p1, h6] at h5
          linarith
        · exact .inl (ext ⟨by rw [e1]; exact h5, by rw [e1]; exact hm, by rw [e2]; exact p3⟩)
      · refine .inl (ext ⟨by rw [e2]; exact p1, by rw [e2]; exact p2, ?_⟩)
        rcases D.good hG (by omega) (by omega) hl with ⟨H', hH, β, b0, b1, e3⟩ | ⟨-, e3⟩ | ⟨-, h5, -⟩
        · obtain rfl := p2.row (hH.2.1 b l (D.lead t))
          rw [e3]; exact p2.mix hb (Line.base b H) b0 b1
        · rw [e3]; exact p2
        · exact absurd p1 (offs_near h5.le).ne
    · refine .inr ?_
      rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2, -⟩
      · refine ⟨?_, by rw [e2]; exact h4⟩
        rw [e1]
        show offs b (_ + β * (_ - _)) < 2 / 5
        rw [offs_mix hb]
        exact mix_lt b0 b1 h3 h4
      · rw [e2]
        exact ⟨h3, inn t (by omega) (by omega) hl h3⟩

/-- **While some leader is outside, a follower is at its target, or it goes down to the row `H`**, if every complete break is
at the height `H + 1/10`. -/
theorem set_run {p t a : ℕ} {g : Fin w.1.n} (hg : Inner w.1.n (plc r α c p g).1)
    (hfar : ∀ u, p ≤ u → u < t → ∃ β j, β ≠ 0 ∧ Leads (plc r α c u) β j ∧ 0 < offs β (plc r α c u j).1)
    (hw : ∀ u, p ≤ u → u < t → ∀ h, WaitX (plc r α c u) h → h = H + 1 / 10) (hpa : p ≤ a) (ha : r.Looks a g) (hat : a < t) :
    tgt r α c t g = plc r α c t g ∨
      (H ≤ (plc r α c t g).2 ∧ H ≤ (tgt r α c t g).2 ∧ ((plc r α c t g).2 = H → (tgt r α c t g).2 = H)) := by
  have hlook : ∀ u, p ≤ u → u < t → r.Looks u g → tgt r α c (u + 1) g = plc r α c (u + 1) g ∨
      (H ≤ (plc r α c (u + 1) g).2 ∧ H ≤ (tgt r α c (u + 1) g).2 ∧
        ((plc r α c (u + 1) g).2 = H → (tgt r α c (u + 1) g).2 = H)) := by
    intro u h1 h2 hl
    obtain ⟨-, e2, hT⟩ := D.look hl
    rw [e2]
    rcases rule_foll D.n5 (D.cells u) (D.inner u hg) hT with ⟨-, h⟩ | ⟨h, hW, β, b0, b1, h'⟩ | ⟨-, h | h⟩
    · exact .inl h
    · obtain rfl := hw u h1 h2 h hW
      have h3 := hW.2 g (D.inner u hg)
      have e3 : (tgt r α c (u + 1) g).2 = (plc r α c u g).2 + β * (H + 1 / 10 - 1 / 10 - (plc r α c u g).2) := by rw [h']; rfl
      refine .inr ⟨by linarith, ?_, fun h4 => ?_⟩
      · rw [e3]; exact le_mix b0 b1 (by linarith) (by linarith)
      · rw [e3, h4]; ring
    · exact .inl h
    · obtain ⟨β, j, hβ, hj, ho⟩ := hfar u h1 h2
      exact absurd (SevenStretch.outside_of_offs hβ ho) (h.1 β j hj).1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hat
  induction d with
  | zero => exact hlook a hpa (by omega) ha
  | succ d ih =>
    have i1 := ih (fun u h1 h2 => hfar u h1 (by omega)) (fun u h1 h2 => hw u h1 (by omega)) (by omega)
      fun u h1 h2 => hlook u h1 (by omega)
    rcases D.one (a + d + 1) g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, -, -⟩
    · show tgt r α c (a + d + 1 + 1) g = plc r α c (a + d + 1 + 1) g ∨ (H ≤ (plc r α c (a + d + 1 + 1) g).2 ∧
        H ≤ (tgt r α c (a + d + 1 + 1) g).2 ∧ ((plc r α c (a + d + 1 + 1) g).2 = H → (tgt r α c (a + d + 1 + 1) g).2 = H))
      rw [e1, e2]
      rcases i1 with h | ⟨h1, h2, h3⟩
      · exact .inl (by rw [h, mix_self])
      · refine .inr ⟨le_mix b0 b1 h1 h2, h2, fun h4 => ?_⟩
        by_contra h5
        have h6 : H < (tgt r α c (a + d + 1) g).2 := lt_of_le_of_ne h2 (Ne.symm h5)
        have h7 : H < (plc r α c (a + d + 1) g).2 := lt_of_le_of_ne h1 fun h => h5 (h3 h.symm)
        have := lt_mix b0 b1 h7 h6
        change (plc r α c (a + d + 1) g).2 + β * _ = H at h4
        linarith
    · exact hlook (a + d + 1) (by omega) (by omega) hl

/-- `Homing` from its parts. -/
theorem homing_over {t : ℕ} (hH : HomeX (plc r α c t) H) (hf : ∀ g, Inner w.1.n (plc r α c t g).1 → (tgt r α c t g).2 = H)
    (h1 : Line b H (tgt r α c t l) ∧ offs b (tgt r α c t l).1 ≤ offs b (plc r α c t l).1)
    (h2 : tgt r α c t l' = plc r α c t l') : Over r α c t := by
  refine .inr (.inr ⟨H, ?_, hf, fun β j hj => ?_⟩)
  · have := (SevenOver.homeAt_iff (n := w.1.n) (H := H) (v := 0) (SevenSpan.image_iff (plc r α c t))).2 (by rwa [add_zero])
    exact this
  · rcases D.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨h1.1.1.1, h1.2⟩, h1.1.2⟩
    · have := hH.2.1 _ _ hj
      show (0 ≤ offs β (tgt r α c t j).1 ∧ offs β (tgt r α c t j).1 ≤ offs β (plc r α c t j).1) ∧
        (tgt r α c t j).2 = H + offs β (tgt r α c t j).1 / 4
      rw [h2]
      exact ⟨⟨this.1.1, le_rfl⟩, this.2⟩

/-- **The leader without good views is never called home**: from two epochs after the start of the stretch, none of its
*Looks* is a homecoming or sound, also when the break is complete. -/
theorem never_called {s T p p' s' t : ℕ} (hG : SevenStartEnds.Seen r α c s T l) (hU : SevenStartEnds.Unseen r α c s T l')
    (hO : ∀ u ≤ T, ¬ Over r α c u) (hsp : s ≤ p) (hp : r.Looks p l) (hpp : p < p')
    (hf : ∀ g, ∃ a, p' ≤ a ∧ a < s' ∧ r.Looks a g) (hst : s' ≤ t) (htT : t < T) (hl : r.Looks t l') :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' := by
  obtain ⟨a₀, a1, a2, -⟩ := hf l
  by_cases hW : ∃ h, WaitX (plc r α c t) h
  swap
  · have := hU t (by omega) htT (D.symm.leadLooks hl hW)
    rw [sees_iff, not_or] at this
    exact this
  obtain ⟨h, hW⟩ := hW
  have h1 := (hW.1 b' l' (D.lead' t)).1
  refine ⟨?_, out_not_snd (D.lead' t) (by rw [h1]; norm_num) D.b0' l'⟩
  rintro ⟨H, hH⟩
  obtain ⟨H₀, hP⟩ := D.park_run hG hsp hp
  have h2 := hW.1 b l (D.lead t)
  have hP : ∀ u, p < u → u ≤ t → Park r α c b H₀ l u := by
    rcases hP t (by omega) htT.le with h3 | h3
    · exact h3
    · exact absurd h2.1 h3.1.ne
  obtain ⟨q1, q2, q3⟩ := hP t (by omega) le_rfl
  obtain rfl := q2.row (hH.2.1 b l (D.lead t))
  refine hO t htT.le (D.homing_over hH (fun g hg => ?_) ⟨q3, by rw [q1]; exact q3.1.2⟩ (D.look hl).1)
  obtain ⟨a, a3, a4, a5⟩ := hf g
  have hx := hH.1 g hg
  rcases D.set_run (p := p') (t := t) (H := H₀) (D.inner p' hg) (fun u h3 h4 =>
      ⟨b, l, D.b0, D.lead u, by rw [(hP u (by omega) h4.le).1]; norm_num⟩) (fun u h3 h4 h' hW' => by
        obtain ⟨r1, r2, -⟩ := hP u (by omega) h4.le
        have := r2.2
        rw [r1, (hW'.1 b l (D.lead u)).2] at this
        linarith) a3 a5 (by omega) with h5 | ⟨-, -, h5⟩
  · rw [h5]; exact hx
  · exact h5 hx

end Duo

/-! ## The way of the leader without good views -/

namespace Duo

variable (D : Duo r α c e b b' l l')

include D

/-- A *Look* that is neither a homecoming nor sound: the target is not further inside than the leader or than `2/5`, and not
higher. -/
theorem bad_mono {t : ℕ} (hl : r.Looks t l') (hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l') :
    min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c (t + 1) l').1 ∧
      (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 := by
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H, hH, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, w', -, -, t', β, b0, b1, hz, -, hG⟩
  · exact absurd ⟨H, hH⟩ hB.1
  · rw [h]; exact ⟨min_le_right _ _, le_rfl⟩
  · exact absurd h hB.2
  · rw [hz]; exact goes_mono D.b0' hG b0 b1

/-- **The target of this leader goes only out and down**, up to `2/5`. -/
theorem aim_run {s T : ℕ} (hB : ∀ t, s ≤ t → t < T → r.Looks t l' →
      (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l') {o h : ℝ} (ho : o ≤ 2 / 5) {u : ℕ} (hsu : s ≤ u)
    (h1 : o ≤ offs b' (tgt r α c u l').1) (h2 : (tgt r α c u l').2 ≤ h) : ∀ t, u ≤ t → t ≤ T →
      o ≤ offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 ≤ h := by
  intro t hut
  induction t, hut using Nat.le_induction with
  | base => exact fun _ => ⟨h1, h2⟩
  | succ t hut ih =>
    intro htT
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨hl, e1, -, -⟩
    · rw [e2]; exact ⟨i1, i2⟩
    · obtain ⟨k1, k2⟩ := D.bad_mono hl (hB t (by omega) (by omega) hl)
      rw [e1] at i1 i2
      exact ⟨(le_min ho i1).trans k1, k2.trans i2⟩

/-- Place and target of this leader go only out and down. -/
theorem both_run {s T : ℕ} (hB : ∀ t, s ≤ t → t < T → r.Looks t l' →
      (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l') {o h : ℝ} (ho : o ≤ 2 / 5) {u : ℕ} (hsu : s ≤ u)
    (h1 : o ≤ offs b' (tgt r α c u l').1) (h2 : (tgt r α c u l').2 ≤ h) (h3 : o ≤ offs b' (plc r α c u l').1)
    (h4 : (plc r α c u l').2 ≤ h) : ∀ t, u ≤ t → t ≤ T →
      (o ≤ offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 ≤ h) ∧ o ≤ offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 ≤ h := by
  intro t hut
  induction t, hut using Nat.le_induction with
  | base => exact fun _ => ⟨⟨h3, h4⟩, h1, h2⟩
  | succ t hut ih =>
    intro htT
    refine ⟨?_, D.aim_run hB ho hsu h1 h2 (t + 1) (by omega) htT⟩
    obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
    rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
    · rw [e1]
      show o ≤ offs b' (_ + β * (_ - _)) ∧ _ + β * (_ - _) ≤ h
      rw [offs_mix D.b0']
      exact ⟨le_mix b0 b1 i1 i3, mix_le b0 b1 i2 i4⟩
    · rw [e2]; exact ⟨i1, i2⟩

/-- After its first *Look* the target of this leader is not further inside than its place or than `2/5`, and not higher. -/
theorem ahead_run {s T a : ℕ} (hB : ∀ t, s ≤ t → t < T → r.Looks t l' →
      (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l') (hsa : s ≤ a) (ha : r.Looks a l') :
    ∀ t, a < t → t ≤ T → min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c t l').1 ∧
      (tgt r α c t l').2 ≤ (plc r α c t l').2 := by
  have hlook : ∀ t, s ≤ t → t < T → r.Looks t l' → min (2 / 5) (offs b' (plc r α c (t + 1) l').1) ≤
      offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c (t + 1) l').2 := fun t h1 h2 h3 => by
    rw [(D.look h3).2.1]; exact D.bad_mono h3 (hB t h1 h2 h3)
  intro t hat
  induction t, hat using Nat.le_induction with
  | base => exact fun h => hlook a hsa (by omega) ha
  | succ t hat ih =>
    have hat' : a < t := hat
    intro htT
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, -, -⟩
    · rw [e1, e2]
      refine ⟨?_, ?_⟩
      · show min (2 / 5) (offs b' (_ + β * (_ - _))) ≤ _
        rw [offs_mix D.b0']
        rcases le_or_gt (2 / 5) (offs b' (tgt r α c t l').1) with h | h
        · exact (min_le_left _ _).trans h
        · have h5 : offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c t l').1 :=
            (min_le_iff.1 i1).resolve_left (not_le.2 h)
          exact (min_le_right _ _).trans (mix_le b0 b1 h5 le_rfl)
      · exact le_mix b0 b1 i2 le_rfl
    · exact hlook t (by omega) (by omega) hl

end Duo

/-! ## Outside, the start is over within six epochs -/

namespace Duo

variable (D : Duo r α c e b b' l l')

include D

/-- **Once the leader without good views is outside its base, the start is over within six epochs.**  `hB`: none of its
*Looks* is a homecoming or sound; `hJ`: its target is ahead of it. -/
theorem over_outside {s T u₀ : ℕ} (hG : SevenStartEnds.Seen r α c s T l) (hO : ∀ u ≤ T, ¬ Over r α c u) (hs : s ≤ u₀)
    (hB : ∀ t, u₀ ≤ t → t < T → r.Looks t l' → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l')
    (hJ : ∀ t, u₀ ≤ t → t ≤ T → min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c t l').1 ∧
      (tgt r α c t l').2 ≤ (plc r α c t l').2)
    (hout : 0 < offs b' (plc r α c u₀ l').1) (hE : r.EpochsBetween 6 u₀ T) : False := by
  obtain ⟨u₁, ⟨v1, E1⟩, u₂, ⟨v2, E2⟩, u₃, ⟨v3, E3⟩, u₄, ⟨v4, E4⟩, u₅, ⟨v5, E5⟩, u₆, ⟨v6, E6⟩, hT⟩ := hE
  have hT : u₆ ≤ T := hT
  -- the leader is outside for ever
  have h0T : u₀ ≤ T := by omega
  have far : ∀ t, u₀ ≤ t → t ≤ T → 0 < offs b' (plc r α c t l').1 := by
    intro t h1 h2
    obtain ⟨j1, j2⟩ := hJ u₀ le_rfl h0T
    exact lt_of_lt_of_le (lt_min (by norm_num) hout)
      (D.both_run hB (min_le_left _ _) le_rfl j1 j2 (min_le_right _ _) le_rfl t h1 h2).1.1
  have good : ∀ t, u₀ ≤ t → t < T → r.Looks t l →
      (∃ H, HomeX (plc r α c t) H ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ tgt r α c (t + 1) l = partWay (plc r α c t l) (b, H) β) ∨
      ((∃ h, WaitX (plc r α c t) h) ∧ tgt r α c (t + 1) l = plc r α c t l) := by
    intro t h1 h2 h3
    rcases D.good hG (by omega) h2 h3 with h | h | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd h (out_not_snd (D.lead' t) (far t h1 h2.le) D.b0' l)
  -- the home line of the good leader
  obtain ⟨p, pb, p1, ph, p2, p3, -⟩ := E1 l
  have p2 : p < u₁ := by omega
  obtain ⟨-, x1, -⟩ := D.look p3
  have hline : ∃ H, Line b H (plc r α c (p + 1) l) ∧ Line b H (tgt r α c (p + 1) l) := by
    rw [x1]
    rcases good p p1 (by omega) p3 with ⟨H, hH, β, b0, b1, h⟩ | ⟨⟨h, hW⟩, h'⟩
    · have hL : Line b H (plc r α c p l) := hH.2.1 b l (D.lead p)
      exact ⟨H, hL, by rw [h]; exact hL.mix D.b0 (Line.base b H) b0 b1⟩
    · obtain ⟨h1, h2⟩ := hW.1 b l (D.lead p)
      have hL : Line b (h - 1 / 10) (plc r α c p l) := ⟨by rw [h1]; norm_num, by rw [h1, h2]; ring⟩
      exact ⟨h - 1 / 10, hL, by rw [h']; exact hL⟩
  obtain ⟨H, hL1, hL2⟩ := hline
  have hL : ∀ t, p < t → t ≤ T → Line b H (plc r α c t l) ∧ Line b H (tgt r α c t l) := fun t h1 h2 =>
    D.line_run h1 hL1 hL2 fun u h3 h4 h5 => (good u (by omega) (by omega) h5).imp_right And.right
  have hW : ∀ t, p < t → t ≤ T → ∀ h, WaitX (plc r α c t) h → h = H + 1 / 10 := fun t h1 h2 h hW => by
    obtain ⟨k1, k2⟩ := hW.1 b l (D.lead t)
    have := (hL t h1 h2).1.2
    rw [k1, k2] at this
    linarith
  -- the followers
  have hF : ∀ t, u₂ ≤ t → t ≤ T → ∀ g, Inner w.1.n (plc r α c t g).1 → tgt r α c t g = plc r α c t g ∨
      (H ≤ (plc r α c t g).2 ∧ H ≤ (tgt r α c t g).2 ∧ ((plc r α c t g).2 = H → (tgt r α c t g).2 = H)) := by
    intro t h1 h2 g hg
    obtain ⟨a, ab, a1, ah, a2, a3, -⟩ := E2 g
    exact D.set_run (p := u₁) (D.inner u₁ hg) (fun u h3 h4 => ⟨b', l', D.b0', D.lead' u, far u (by omega) (by omega)⟩)
      (fun u h3 h4 => hW u (by omega) (by omega)) a1 a3 (by omega)
  obtain ⟨r', rb, r1, rh, r2, r3, -⟩ := E6 l
  have hK : ∀ t, u₂ ≤ t → t ≤ u₅ → ∀ g, Inner w.1.n (plc r α c t g).1 → H ≤ (plc r α c t g).2 := by
    intro t h1 h2 g hg
    by_contra hlt
    rw [not_le] at hlt
    have hy : tgt r α c t g = plc r α c t g := (hF t h1 (by omega) g hg).resolve_right fun h => by linarith [h.1]
    have stuck : ∀ v, t ≤ v → v ≤ T → plc r α c v g = plc r α c t g ∧ tgt r α c v g = plc r α c t g := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact fun _ => ⟨rfl, hy⟩
      | succ v hv ih =>
        intro hvT
        obtain ⟨i1, i2⟩ := ih (by omega)
        rcases D.one v g with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hTu⟩
        · rw [e1, e2, i1, i2, mix_self]; exact ⟨rfl, rfl⟩
        · rw [e2]
          refine ⟨i1, ?_⟩
          rcases rule_foll D.n5 (D.cells v) (D.inner v hg) hTu with ⟨-, h⟩ | ⟨h, hWv, -⟩ | ⟨-, h | h⟩
          · rw [h, i1]
          · have := hWv.2 g (D.inner v hg)
            rw [hW v (by omega) (by omega) h hWv, i1] at this
            linarith
          · rw [h, i1]
          · exact absurd (SevenStretch.outside_of_offs D.b0' (far v (by omega) (by omega))) (h.1 b' l' (D.lead' v)).1
    have e1 := (stuck r' (by omega) (by omega)).1
    rcases good r' (by omega) (by omega) r3 with ⟨H', hH, -⟩ | ⟨⟨h, hW'⟩, -⟩
    · obtain rfl := (hL r' (by omega) (by omega)).1.row (hH.2.1 b l (D.lead r'))
      have := hH.1 g (D.inner r' hg)
      rw [e1] at this; linarith
    · have := hW'.2 g (D.inner r' hg)
      rw [hW r' (by omega) (by omega) h hW', e1] at this
      linarith
  -- the way out starts only above the home line
  obtain ⟨a, ab, a1, ah, a2, a3, -⟩ := E3 l'
  have hI : ∀ t, a < t → t ≤ u₅ → 2 / 5 < offs b' (tgt r α c t l').1 → 2 / 5 < offs b' (plc r α c t l').1 ∨
      ((tgt r α c t l').2 = (plc r α c t l').2 ∧ H + 1 / 10 < (plc r α c t l').2) := by
    have hlook : ∀ t, u₂ ≤ t → t < u₅ → r.Looks t l' → 2 / 5 < offs b' (tgt r α c (t + 1) l').1 →
        2 / 5 < offs b' (plc r α c (t + 1) l').1 ∨
        ((tgt r α c (t + 1) l').2 = (plc r α c (t + 1) l').2 ∧ H + 1 / 10 < (plc r α c (t + 1) l').2) := by
      intro t h1 h2 h3 h4
      have hBt := hB t (by omega) (by omega) h3
      obtain ⟨-, e2, hTu⟩ := D.look h3
      rw [e2]
      rcases rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hTu with ⟨H', hH, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ |
        ⟨-, -, w', ⟨g, hg, hgw⟩, -, t', β, b0, b1, hz, -, hGo⟩
      · exact absurd ⟨H', hH⟩ hBt.1
      · rw [h] at h4; exact .inl h4
      · exact absurd h hBt.2
      · have hw' : H ≤ w' := by rw [← hgw]; exact hK t h1 h2.le g hg
        rw [hz] at h4 ⊢
        change 2 / 5 < offs b' (_ + β * (t'.1 - _)) at h4
        rw [offs_mix D.b0'] at h4
        show _ ∨ ((_ + β * (t'.2 - _)) = _ ∧ _)
        rcases hGo with ⟨h, ⟨h5, -⟩ | ⟨h5, -, h6⟩⟩ | ⟨-, ⟨h5, -⟩ | ⟨h5, -, h6⟩ | ⟨h5, -, -⟩⟩
        · rw [h5, h] at h4; exfalso; linarith
        · exact .inr ⟨by rw [h6]; ring, by linarith⟩
        · left
          by_contra h7
          exact absurd h4 (not_lt.2 (mix_le b0 b1 (not_lt.1 h7) h5.le))
        · exact .inr ⟨by rw [h6]; ring, by linarith⟩
        · left; rw [h5] at h4; linarith
    intro t hat
    induction t, hat using Nat.le_induction with
    | base => exact fun _ => hlook a a1 (by omega) a3
    | succ t hat ih =>
      have hat' : a < t := hat
      intro htT h4
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, -, -⟩
      · rw [e2] at h4 ⊢
        rw [e1]
        show 2 / 5 < offs b' (_ + β * (_ - _)) ∨ (_ = _ + β * (_ - _) ∧ _ < _ + β * (_ - _))
        rcases ih (by omega) h4 with h | ⟨h, h'⟩
        · rw [offs_mix D.b0']; exact .inl (lt_mix b0 b1 h h4)
        · rw [h]; exact .inr ⟨by ring, by linarith⟩
      · exact hlook t (by omega) (by omega) hl h4
  -- three Looks
  obtain ⟨k, kb, k1, kh, k2, k3, -⟩ := E4 l
  obtain ⟨q, qb, q1, qh, q2, q3, -⟩ := E5 l'
  have onLine : ∀ t, u₂ ≤ t → t < T → r.Looks t l → Line b' H (plc r α c t l') := by
    intro t h1 h2 h3
    rcases good t (by omega) h2 h3 with ⟨H', hH, -⟩ | ⟨⟨h, hW'⟩, -⟩
    · obtain rfl := (hL t (by omega) h2.le).1.row (hH.2.1 b l (D.lead t))
      exact hH.2.1 b' l' (D.lead' t)
    · obtain ⟨h5, h6⟩ := hW'.1 b' l' (D.lead' t)
      have := hW t (by omega) h2.le h hW'
      exact ⟨by rw [h5]; norm_num, by rw [h5, h6, this]; ring⟩
  obtain ⟨⟨m1, m2⟩, m3⟩ := onLine k (by omega) (by omega) k3
  obtain ⟨⟨m1', m2'⟩, m3'⟩ := onLine r' (by omega) (by omega) r3
  have n1 : offs b' (tgt r α c k l').1 ≤ 2 / 5 := by
    by_contra h
    rcases hI k (by omega) (by omega) (not_le.1 h) with h | ⟨-, h⟩ <;> linarith
  obtain ⟨n2, n3⟩ := hJ k (by omega) (by omega)
  rw [min_eq_right m2] at n2
  have hB' : ∀ t, u₀ ≤ t → t < T → r.Looks t l' → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' := hB
  obtain ⟨n4, n5⟩ := D.aim_run hB' n1 (u := k) (by omega) le_rfl le_rfl q (by omega) (by omega)
  have n6 := (D.look q3).1
  rw [n6] at n4 n5
  obtain ⟨⟨n7, n8⟩, -⟩ := D.both_run hB' n1 (u := q) (by omega) (by rw [n6]; exact n4) (by rw [n6]; exact n5) n4 n5 r' (by omega) (by omega)
  have hidle : tgt r α c k l' = plc r α c k l' :=
    Prod.ext (SevenReturns.offs_inj D.b0' (by linarith)) (by linarith)
  have hidl := (D.look k3).1
  have hall : ∀ g, Inner w.1.n (plc r α c k g).1 → H ≤ (tgt r α c k g).2 ∧ ((plc r α c k g).2 = H → (tgt r α c k g).2 = H) := by
    intro g hg
    rcases hF k (by omega) (by omega) g hg with h | ⟨-, h, h'⟩
    · rw [h]; exact ⟨hK k (by omega) (by omega) g hg, id⟩
    · exact ⟨h, h'⟩
  refine hO k (by omega) ?_
  rcases good k (by omega) (by omega) k3 with ⟨H', hH, -⟩ | ⟨⟨h, hW'⟩, -⟩
  · obtain rfl := (hL k (by omega) (by omega)).1.row (hH.2.1 b l (D.lead k))
    exact D.homing_over hH (fun g hg => (hall g hg).2 (hH.1 g hg)) ⟨(hL k (by omega) (by omega)).2, by rw [hidl]⟩ hidle
  · have hh := hW k (by omega) (by omega) h hW'
    refine .inr (.inl fun β j hj => ?_)
    obtain ⟨c1, c2⟩ := hW'.1 β j hj
    have c3 : tgt r α c k j = plc r α c k j := by
      rcases D.third hj with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hidl
      · exact hidle
    refine ⟨⟨c1, ?_⟩, fun f hf => ⟨?_, ?_⟩⟩
    · show offs β (tgt r α c k j).1 = _
      rw [c3]; exact c1
    · show (plc r α c k j).2 - 1 / 10 ≤ (plc r α c k f).2
      rw [c2]; exact hW'.2 f hf
    · show (plc r α c k j).2 - 1 / 10 ≤ (tgt r α c k f).2
      rw [c2, hh]; linarith [(hall f hf).1]

end Duo

/-! ## Inside: finished down moves -/

end runs

/-- **The open part**, STATED ONLY: while one leader stands exactly on its end base column and has no good view, and the other
one has only good views, the followers of its half do not all sink by more than `κ + 1/2`.  On the base column the leader
gives no signal, so these followers move only by last signals and back to their rows, at most `1/2` a *Look*; what is not
proved is that a chain of such *Looks* does not add up. -/
def NoSink : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ (b : ℝ) (l : Fin w.1.n), b ≠ 0 →
  ∀ s t, s ≤ t → Leads (plc r α c s) b l → (∀ u ≤ t, ¬ Over r α c u) → (∀ u, s ≤ u → u ≤ t → (plc r α c u l).1 = b) →
    (∀ u, s ≤ u → u < t → ∀ j, LeadLooks r α c u j → (j = l → ¬ Sees r α c u j) ∧ (j ≠ l → Sees r α c u j)) →
    ∀ v : ℝ, (∀ g, Inner w.1.n (plc r α c s g).1 → Own b (plc r α c s g).1 → v ≤ (plc r α c s g).2 ∧ v ≤ (tgt r α c s g).2) →
      ∃ g, Inner w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 ∧
        v - (palette w.1.col).card - 1 / 2 ≤ (plc r α c t g).2 ∧ v - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t g).2

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' H : ℝ} {l l' : Fin w.1.n}

namespace Duo

variable (D : Duo r α c e b b' l l')

include D

theorem no_wait {t : ℕ} (h : offs b' (plc r α c t l').1 ≤ 0) : ¬ ∃ h, WaitX (plc r α c t) h := by
  rintro ⟨h', hW⟩
  rw [(hW.1 b' l' (D.lead' t)).1] at h
  norm_num at h

/-- A follower whose *Looks* do not change its place keeps a lower bound of its heights. -/
theorem keeps {a a₁ : ℕ} {g : Fin w.1.n} {v : ℝ} (h1 : v ≤ (plc r α c a g).2) (h2 : v ≤ (tgt r α c a g).2)
    (hl : ∀ u, a ≤ u → u < a₁ → r.Looks u g → v ≤ (plc r α c u g).2 → v ≤ (tgt r α c (u + 1) g).2) :
    ∀ t, a ≤ t → t ≤ a₁ → v ≤ (plc r α c t g).2 ∧ v ≤ (tgt r α c t g).2 := by
  intro t hat
  induction t, hat using Nat.le_induction with
  | base => exact fun _ => ⟨h1, h2⟩
  | succ t hat ih =>
    intro ht
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hlk, -, e2, -⟩
    · rw [e1, e2]; exact ⟨le_mix b0 b1 i1 i2, i2⟩
    · rw [e2]; exact ⟨i1, hl t hat (by omega) hlk i1⟩

/-- **A leader that is `κ + 1` below a follower and only goes down spoils the next *Look* of the good leader.** -/
theorem blocked {s T u v t₀ : ℕ} (hG : SevenStartEnds.Seen r α c s T l) (hs : s ≤ u) (hvT : v ≤ T)
    (hB : ∀ t, u ≤ t → t < T → r.Looks t l' → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l')
    (hJ : min (2 / 5) (offs b' (plc r α c u l').1) ≤ offs b' (tgt r α c u l').1 ∧ (tgt r α c u l').2 ≤ (plc r α c u l').2)
    (hin : ∀ t, u ≤ t → t < v → offs b' (plc r α c t l').1 ≤ 0) {g : Fin w.1.n} (hg : Inner w.1.n (plc r α c u g).1)
    (h1 : (plc r α c u l').2 + (palette w.1.col).card + 1 ≤ (plc r α c u g).2)
    (h2 : (plc r α c u l').2 + (palette w.1.col).card + 1 ≤ (tgt r α c u g).2)
    (h3 : u ≤ t₀) (h4 : t₀ < v) (hl : r.Looks t₀ l) : False := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have low : ∀ t, u ≤ t → t ≤ v → (plc r α c t l').2 ≤ (plc r α c u l').2 := fun t k1 k2 =>
    (D.both_run hB (min_le_left _ _) le_rfl hJ.1 hJ.2 (min_le_right _ _) le_rfl t k1 (by omega)).1.2
  have hx := (D.keeps (a₁ := v) h1 h2 (fun t k1 k2 hlk h => by
    obtain ⟨-, -, hT⟩ := D.look hlk
    rcases rule_foll D.n5 (D.cells t) (D.inner t hg) hT with ⟨-, h'⟩ | ⟨h', hW, -⟩ | ⟨-, h' | h'⟩
    · rw [h']; exact h
    · exact absurd ⟨h', hW⟩ (D.no_wait (hin t k1 k2))
    · rw [h']; exact h
    · have a1 := (h'.1 b' l' (D.lead' t)).2 g (D.inner t hg)
      have a2 := low t k1 k2.le
      linarith) t₀ h3 h4.le).1
  have a2 := low t₀ h3 h4.le
  rcases D.good hG (by omega) (by omega) hl with ⟨H, hH, -⟩ | ⟨hW, -⟩ | ⟨hS, -⟩
  · obtain ⟨⟨k1, -⟩, k2⟩ := hH.2.1 b' l' (D.lead' t₀)
    have k3 := hH.1 g (D.inner t₀ hg)
    linarith
  · exact D.no_wait (hin t₀ h3 h4) hW
  · have := snd_low hS (D.lead' t₀) (D.inner t₀ hg)
    linarith

/-- **A finished move straight down to `2 κ + 2` below the lowest follower spoils a later *Look* of the good leader**: off the
base column without a hypothesis, on it by `NoSink`. -/
theorem full_down (hN : NoSink) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s T a v : ℕ}
    (hG : SevenStartEnds.Seen r α c s T l) (hU : SevenStartEnds.Unseen r α c s T l') (hO : ∀ u ≤ T, ¬ Over r α c u)
    (hs : s ≤ a) (hvT : v ≤ T)
    (hB : ∀ t, a ≤ t → t < T → r.Looks t l' → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l')
    (ha : r.Looks a l') (hin : ∀ t, a ≤ t → t < v → offs b' (plc r α c t l').1 ≤ 0) {w' : ℝ}
    (hw : ∀ g, Inner w.1.n (plc r α c a g).1 → w' ≤ (plc r α c a g).2)
    (hz1 : (tgt r α c (a + 1) l').1 = (plc r α c a l').1) (hz2 : (tgt r α c (a + 1) l').2 = w' - 2 * (palette w.1.col).card - 2)
    (hR : ∀ g, Inner w.1.n (plc r α c a g).1 → (plc r α c a g).2 - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c a g).2)
    (hcol : offs b' (plc r α c a l').1 < 0 ∨ ((plc r α c a l').1 = b' ∧ ∀ g, Inner w.1.n (plc r α c a g).1 →
      Own b' (plc r α c a g).1 → (plc r α c a g).2 - 1 / 2 ≤ (tgt r α c a g).2))
    (hE : r.EpochsBetween 2 (a + 1) v) : False := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨u₁, ⟨v1, E1⟩, u₂, ⟨v2, E2⟩, hv⟩ := hE
  have hv : u₂ ≤ v := hv
  -- the next Look of the leader
  obtain ⟨q, qb, q1, qh, q2, q3, -⟩ := E1 l'
  have hex : ∃ a₁, a < a₁ ∧ r.Looks a₁ l' := ⟨q, by omega, q3⟩
  obtain ⟨a₁, ⟨g1, g2⟩, hmin⟩ : ∃ a₁, (a < a₁ ∧ r.Looks a₁ l') ∧ ∀ u, a < u → u < a₁ → ¬ r.Looks u l' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun u h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩
  have ha₁ : a₁ ≤ q := by
    by_contra h
    exact hmin q (by omega) (by omega) q3
  obtain ⟨t₀, tb, t1, th, t2, t3, -⟩ := E2 l
  have way : ∀ u, a < u → u ≤ a₁ → (plc r α c u l').1 = (plc r α c a l').1 ∧ tgt r α c u l' = tgt r α c (a + 1) l' := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => ⟨by rw [(D.look ha).2.1], rfl⟩
    | succ u hu ih =>
      have hu' : a < u := hu
      intro h1
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one u l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
      · rw [e1, e2, i2]
        refine ⟨?_, rfl⟩
        show (plc r α c u l').1 + β * ((tgt r α c (a + 1) l').1 - _) = _
        rw [hz1, i1]; ring
      · exact absurd hl (hmin u hu' (by omega))
  have way' : ∀ u, a ≤ u → u ≤ a₁ → (plc r α c u l').1 = (plc r α c a l').1 := fun u h1 h2 => by
    rcases h1.eq_or_lt with rfl | h1
    · rfl
    · exact (way u h1 h2).1
  have hend : plc r α c a₁ l' = tgt r α c (a + 1) l' := (D.look g2).1.symm.trans (way a₁ g1 le_rfl).2
  have hidle := (D.look g2).1
  -- one follower stays high
  suffices h : ∃ g, Inner w.1.n (plc r α c a₁ g).1 ∧ w' - (palette w.1.col).card - 1 ≤ (plc r α c a₁ g).2 ∧
      w' - (palette w.1.col).card - 1 ≤ (tgt r α c a₁ g).2 by
    obtain ⟨g, hg, k1, k2⟩ := h
    exact D.blocked (u := a₁) (v := v) hG (by omega) hvT (fun t h1 => hB t (by omega))
      ⟨by rw [hidle]; exact min_le_right _ _, by rw [hidle]⟩ (fun t h1 => hin t (by omega)) hg
      (by rw [hend, hz2]; linarith) (by rw [hend, hz2]; linarith) (by omega) (by omega) t3
  rcases hcol with hoff | ⟨hon, hhalf⟩
  · -- off the base column only one follower can be signalled
    have hne : (plc r α c a l').1 ≠ b' := fun h => by rw [h, SevenOver.offs_self] at hoff; exact lt_irrefl _ hoff
    obtain ⟨f, f', hff, ⟨hf, of⟩, hf', of'⟩ := two_foll D.n5 D.even (D.cells a) (D.lead' a).1
    have key : ∀ g, Inner w.1.n (plc r α c a g).1 → Own b' (plc r α c a g).1 →
        (∃ g, Inner w.1.n (plc r α c a₁ g).1 ∧ w' - (palette w.1.col).card - 1 ≤ (plc r α c a₁ g).2 ∧
          w' - (palette w.1.col).card - 1 ≤ (tgt r α c a₁ g).2) ∨
        ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ (plc r α c a l').1 = (sig w.1.n (palette w.1.col).card b' Ξ (plc r α c a g).1 k).1 := by
      intro g hg og
      by_cases hm : ∃ u, a ≤ u ∧ u < a₁ ∧ Moved (palette w.1.col).card (plc r α c u) g (tgt r α c (u + 1) g)
      · obtain ⟨u, h1, h2, -, -, h3⟩ := hm
        have ecol := D.column u hg
        obtain ⟨Ξ, k, k1, k2, k3⟩ := (h3 b' l' (D.lead' u) D.b0' (by rw [ecol]; exact og)).2 (by rw [way' u h1 h2.le]; exact hne)
        rw [way' u h1 h2.le, ecol] at k3
        exact .inr ⟨Ξ, k, k1, k2, k3⟩
      · refine .inl ⟨g, D.inner a₁ hg, ?_⟩
        have h1 := hw g hg
        have h2 := hR g hg
        refine D.keeps (a₁ := a₁) (a := a) (by linarith) (by linarith) (fun u k1 k2 hlk h => ?_) a₁ g1.le le_rfl
        obtain ⟨-, -, hT⟩ := D.look hlk
        rcases rule_foll D.n5 (D.cells u) (D.inner u hg) hT with ⟨-, h'⟩ | ⟨h', hW, -⟩ | ⟨-, h' | h'⟩
        · rw [h']; exact h
        · exact absurd ⟨h', hW⟩ (D.no_wait (hin u k1 (by omega)))
        · rw [h']; exact h
        · exact absurd ⟨u, k1, k2, h'⟩ hm
    have hon : ∀ g, Inner w.1.n (plc r α c a g).1 → OnCol w.1.n (plc r α c a g).1 := fun g hg =>
      ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells a) hg⟩
    rcases key f hf of with h | ⟨Ξ, k, k1, k2, k3⟩
    · exact h
    rcases key f' hf' of' with h | ⟨Ξ', k', k1', k2', k3'⟩
    · exact h
    exact absurd (sig_col (D.lead' a).1 (hon f hf) of hf.foll (hon f' hf') of' hf'.foll k1 k2 k1' k2' (k3.symm.trans k3')) hff
  · obtain ⟨g, hg, -, k1, k2⟩ := hN δ D.pos w D.n5 D.two r D.adm α c hF b' l' D.b0' a a₁ g1.le (D.lead' a)
      (fun u hu => hO u (by omega)) (fun u h1 h2 => (way' u h1 h2).trans hon) (fun u h1 h2 j hj => by
        obtain ⟨hlk, ⟨β, hβ⟩, hW⟩ := id hj
        refine ⟨fun h => ?_, fun h => ?_⟩
        · subst h; exact hU u (by omega) (by omega) hj
        · rcases D.third hβ with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact hG u (by omega) (by omega) hj
          · exact absurd rfl h) (w' - 1 / 2) (fun g hg og => by
        have h1 := hw g hg
        have h2 := hhalf g hg og
        constructor <;> linarith)
    exact ⟨g, hg, by linarith, by linarith⟩

/-- A lower bound `y ≥ x - d` of the followers' targets, once every one has looked. -/
theorem drop_run {a t a' : ℕ} {g : Fin w.1.n} {d : ℝ} (hd : 0 ≤ d) (hl : ∀ u, a ≤ u → u < t → r.Looks u g →
      (plc r α c u g).2 - d ≤ (tgt r α c (u + 1) g).2) (h1 : a ≤ a') (h2 : r.Looks a' g) (h3 : a' < t) :
    (plc r α c t g).2 - d ≤ (tgt r α c t g).2 := by
  have : ∀ v, a' < v → v ≤ t → (plc r α c v g).2 - d ≤ (tgt r α c v g).2 := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => intro h; rw [(D.look h2).2.1]; exact hl a' h1 (by omega) h2
    | succ v hv ih =>
      have hv' : a' < v := hv
      intro h
      have i1 := ih (by omega)
      rcases D.one v g with ⟨β, b0, b1, e1, e2⟩ | ⟨hlk, -, e2, -⟩
      · rw [e1, e2]
        show _ + β * (_ - _) - d ≤ _
        nlinarith [mul_nonneg (sub_nonneg.2 b1) (by linarith : 0 ≤ (tgt r α c v g).2 - (plc r α c v g).2 + d), mul_nonneg b0 hd]
      · rw [e2]; exact hl v (by omega) (by omega) hlk
  exact this t h3 le_rfl

/-! ## Inside: the count -/

/-- **The count of the way inside.**  In a window in which the leader is never outside, its heights are between `lo` and `hi`
and each of its *Looks* gets a target `2/5` outside or goes at least half a minimum move out or down, `k` epochs need
`k δ ≤ (4 (hi - lo) + 2) α`. -/
theorem count {u v k : ℕ} {lo hi : ℝ} (hlh : lo ≤ hi)
    (hm : ∀ t, u ≤ t → t ≤ v → offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 ≤ (plc r α c t l').2)
    (hin : ∀ t, u ≤ t → t ≤ v → offs b' (plc r α c t l').1 ≤ 0)
    (hlo : ∀ t, u ≤ t → t ≤ v → lo ≤ (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ hi)
    (hlook : ∀ t, u ≤ t → t < v → r.Looks t l' → (2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 ≤ hi) ∨
      (offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 ∧
        δ / α / 2 ≤ (offs b' (tgt r α c (t + 1) l').1 - offs b' (plc r α c t l').1) +
          ((plc r α c t l').2 - (tgt r α c (t + 1) l').2)))
    (hE : r.EpochsBetween k u v) : k * δ ≤ (4 * (hi - lo) + 2) * α := by
  have hα := (D.stay 0).1
  have hδ := D.pos
  have huv := epochs_le hE
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 5 / 2 * (hi - lo + 1) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ × ℝ → ℝ, ∀ z, M z = 2 * α * (K * offs b' z.1 - z.2) := ⟨_, fun _ => rfl⟩
  have mono : ∀ {z z' : ℝ × ℝ}, offs b' z.1 ≤ offs b' z'.1 → z'.2 ≤ z.2 → M z ≤ M z' := fun h1 h2 => by
    rw [hM, hM]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hstep : ∀ t, u ≤ t → t < v → M (plc r α c t l') ≤ M (plc r α c (t + 1) l') ∧ M (tgt r α c t l') ≤ M (tgt r α c (t + 1) l') := by
    intro t h1 h2
    obtain ⟨m1, m2⟩ := hm t h1 h2.le
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2, -⟩
    · rw [e1, e2]
      refine ⟨mono ?_ (mix_le b0 b1 le_rfl m2), le_rfl⟩
      show _ ≤ offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']
      exact le_mix b0 b1 le_rfl m1
    · rw [e2]
      refine ⟨le_rfl, ?_⟩
      rw [e1]
      rcases hlook t h1 h2 hl with ⟨h3, h4⟩ | ⟨h3, h4, -⟩
      · rw [hM, hM]
        have h5 := hin t h1 h2.le
        have h6 := hlo t h1 h2.le
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have : K * offs b' (plc r α c t l').1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h5
        have : K * (2 / 5) ≤ K * offs b' (tgt r α c (t + 1) l').1 := mul_le_mul_of_nonneg_left h3 (by linarith)
        rw [hK] at *
        linarith
      · exact mono h3 h4
  have hcl := SevenOver.epochs_falls (r := r) (i := l') hδ.le (X := fun t => 2 * α * (1 - lo) - M (plc r α c t l'))
    (Y := fun t => 2 * α * (1 - lo) - M (tgt r α c t l')) k hE
    (fun t h1 h2 => ⟨by linarith [(hstep t h1 h2).2], le_max_of_le_left (by linarith [(hstep t h1 h2).1])⟩)
    (fun t h1 h2 => ⟨fun hl => ?_, fun hc =>
      congrArg (fun z => 2 * α * (1 - lo) - M z) (show plc r α c (t + 1) l' = tgt r α c t l' from SevenOver.completes_aims hc)⟩)
  swap
  · show 2 * α * (1 - lo) - M _ ≤ max 0 (2 * α * (1 - lo) - M _ - δ)
    rcases hlook t h1 h2 hl with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
    · refine le_max_of_le_left (sub_nonpos.2 ?_)
      rw [hM]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have : K * (2 / 5) ≤ K * offs b' (tgt r α c (t + 1) l').1 := mul_le_mul_of_nonneg_left h3 (by linarith)
      rw [hK] at *
      linarith
    · refine le_max_of_le_right ?_
      rw [hM, hM]
      have h6 : δ / α / 2 ≤ K * (offs b' (tgt r α c (t + 1) l').1 - offs b' (plc r α c t l').1) +
          ((plc r α c t l').2 - (tgt r α c (t + 1) l').2) := by nlinarith
      have h7 : 2 * α * (δ / α / 2) = δ := by field_simp
      have h8 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ 2 * α)
      rw [h7] at h8
      nlinarith
  have hu := mono (hm u le_rfl huv).1 (hm u le_rfl huv).2
  have hcl := (le_max_left _ _).trans hcl
  have hend : M (plc r α c v l') ≤ 2 * α * (0 - lo) := by
    rw [hM]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : K * offs b' (plc r α c v l').1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (hin v huv le_rfl)
    linarith [(hlo v huv le_rfl).1]
  have hbeg : 2 * α * (K * (-(1 / 3)) - hi) ≤ M (plc r α c u l') := by
    rw [hM]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hw := (D.lead' u).2
    unfold Wide at hw
    rw [ite_eq_right D.b0', ← offs_end D.b0'] at hw
    have := mul_le_mul_of_nonneg_left hw.1.le (by linarith : 0 ≤ K)
    linarith [(hlo u le_rfl huv).2]
  rw [max_eq_left (a := 2 * α * (1 - lo) - M (plc r α c u l')) (by linarith)] at hcl
  rcases le_max_iff.1 hcl with h | h
  · nlinarith
  · rw [hK] at hbeg
    nlinarith

end Duo

/-! ## The third case of `StartEnds` -/

/-- **The length of a `Mixed` stretch.**  `Span` is a hypothesis; the other one is needed only if the minimum move is longer
than the spacing of the frame. -/
theorem mixed_of (hS : Span) (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hr : EAdmitted (axesAt δ) w.1 r) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hq : δ ≤ α ∨ NoSink) {s T : ℕ}
    (hE : r.EpochsBetween (120 * SevenStartEnds.size δ w.1) s T) (hM : SevenStartEnds.Mixed r α c s T) :
    ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have hO : ∀ u ≤ T, ¬ Over r α c u := fun u hu h => hno ⟨u, hu, h⟩
  have heven := SevenStartEnds.mixed_even hδ hr hn h2 hF hM
  obtain ⟨l, l', ⟨hG, t₁, a1, a2, a3, a4⟩, hU, t₂, b1, b2, b3, -⟩ := hM
  obtain ⟨-, ⟨b, hb⟩, -⟩ := id a3
  obtain ⟨-, ⟨b', hb'⟩, -⟩ := id b3
  obtain ⟨e, h0⟩ := SevenReturns.stay_start hδ hr hn h2 hF
  have hst := fun t => SevenReturns.stay_run hr hn h2 h0 t (Nat.zero_le _)
  have hpos : ∀ {β : ℝ}, Base w.1.n β → β ≠ 0 := fun {β} hβ h => by
    have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
    have hr5 : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
    rcases (base_even heven).1 hβ with h' | h' <;> rw [h', hh] at h <;> linarith
  have hlead := fun t => SevenReturns.lead_same hn (hst t₁) (hst t) hb
  have hlead' := fun t => SevenReturns.lead_same hn (hst t₂) (hst t) hb'
  have D : Duo r α c e b b' l l' := ⟨hδ, hr, hn, h2, heven, hst, hlead, hlead', fun h => by
    subst h
    obtain rfl := SevenSpan.lead_one hn (fun j => ((hst t₁).2 j).1) (hlead t₁) (hlead' t₁)
    exact hU t₁ a1 a2 a3 a4, hpos hb.1, hpos hb'.1⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (palette w.1.col).card := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact Nat.cast_nonneg _
  have hα : 0 < α := h0.1
  -- the epochs
  obtain ⟨N, hN⟩ : ∃ N, N = SevenStartEnds.size δ w.1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    have h1 := n_le_epochs hδ w
    rw [hN]
    by_contra h
    have h3 : SevenStartEnds.size δ w.1 = 0 := by omega
    have : epochs δ w.1 = w.1.n * SevenStartEnds.size δ w.1 := rfl
    rw [this, h3, mul_zero] at h1
    omega
  rw [← hN] at hE
  have hE := epochs_fewer (a' := 1 + (1 + (1 + (1 + ((52 * N + 1) + (1 + ((52 * N + 1) + (3 + 6)))))))) hE (by omega)
  obtain ⟨s₁, E1, hE⟩ := epochs_add _ hE
  obtain ⟨s₂, E2, hE⟩ := epochs_add _ hE
  obtain ⟨s₃, E3, hE⟩ := epochs_add _ hE
  obtain ⟨s₄, E4, hE⟩ := epochs_add _ hE
  obtain ⟨tA, EA, hE⟩ := epochs_add _ hE
  obtain ⟨tA', EA', hE⟩ := epochs_add _ hE
  obtain ⟨tB, EB, hE⟩ := epochs_add _ hE
  obtain ⟨tC, EC, hE⟩ := epochs_add _ hE
  have o1 := epochs_le E1
  have o2 := epochs_le E2
  have o3 := epochs_le E3
  have o4 := epochs_le E4
  have o5 := epochs_le EA
  have o6 := epochs_le EA'
  have o7 := epochs_le EB
  have o8 := epochs_le EC
  have o9 := epochs_le hE
  have looks : ∀ {u v : ℕ}, r.EpochsBetween 1 u v → ∀ i, ∃ a, u ≤ a ∧ a < v ∧ r.Looks a i := by
    rintro u v ⟨v', ⟨-, h⟩, hv⟩ i
    have hv : v' ≤ v := hv
    obtain ⟨a, a', h1, h2, h3, h4, -⟩ := h i
    exact ⟨a, h1, by omega, h4⟩
  -- the leader without good views is never called, and its target is ahead of it
  obtain ⟨p, p1, p2, p3⟩ := looks E1 l
  have hB : ∀ t, s₂ ≤ t → t < T → r.Looks t l' → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' :=
    fun t h1 h3 h4 => D.never_called hG hU hO p1 p3 p2 (looks E2) h1 h3 h4
  obtain ⟨q, q1, q2, q3⟩ := looks E3 l'
  have hJ : ∀ t, s₃ ≤ t → t ≤ T → min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c t l').1 ∧
      (tgt r α c t l').2 ≤ (plc r α c t l').2 := fun t h1 h3 => D.ahead_run hB q1 q3 t (by omega) h3
  by_cases hC : offs b' (plc r α c tC l').1 ≤ 0
  swap
  · exact D.over_outside hG hO (by omega) (fun t h1 => hB t (by omega)) (fun t h1 => hJ t (by omega)) (not_le.1 hC) hE
  have hmono : ∀ t t', s₃ ≤ t → t ≤ t' → t' ≤ T → min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (plc r α c t' l').1 :=
    fun t t' h1 h3 h4 => by
      obtain ⟨j1, j2⟩ := hJ t h1 (by omega)
      exact (D.both_run hB (min_le_left _ _) (by omega) j1 j2 (min_le_right _ _) le_rfl t' h3 h4).1.1
  have hin : ∀ t, s₃ ≤ t → t ≤ tC → offs b' (plc r α c t l').1 ≤ 0 := by
    intro t h1 h3
    by_contra h
    have := hmono t tC h1 h3 o9
    have h5 : 0 < min (2 / 5) (offs b' (plc r α c t l').1) := lt_min (by norm_num) (not_le.1 h)
    linarith
  have hmin : ∀ t, s₃ ≤ t → t ≤ tC → min (2 / 5) (offs b' (plc r α c t l').1) = offs b' (plc r α c t l').1 := fun t h1 h3 =>
    min_eq_right (by linarith [hin t h1 h3])
  -- the targets of the followers
  have hR : ∀ t, s₄ ≤ t → t ≤ tC → ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g).2 - κ - 1 / 2 ≤ (tgt r α c t g).2 := by
    intro t h1 h3 g hg
    obtain ⟨a, k1, k2, k3⟩ := looks E4 g
    have := D.drop_run (a := s₃) (t := t) (g := g) (d := κ + 1 / 2) (by linarith) (fun u h4 h5 h6 => by
      obtain ⟨-, -, hT⟩ := D.look h6
      rcases rule_foll hn (D.cells u) (D.inner u hg) hT with ⟨-, h⟩ | ⟨h, hW, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
      · rw [h]; linarith
      · exact absurd ⟨h, hW⟩ (D.no_wait (hin u h4 (by omega)))
      · rw [h]; linarith
      · rw [hκ]; linarith) k1 k3 (by omega)
    linarith
  -- the heights
  have hbd := height_bounds w
  have ha : ∀ t ≤ T, ∀ i, (⨅ i, w.1.start i 1) - (3 * κ + 3) * α ≤ aimAt r t i 1 ∧
      aimAt r t i 1 ≤ (⨆ i, w.1.start i 1) + (κ + 1) * α := fun t ht i => by
    rw [hκ]; exact hS δ hδ w hn h2 r hr α c hF _ _ hbd t (fun u hu h => hO u (by omega) (.inl h)) i
  have hκα := mul_nonneg hκ0 hα.le
  have hp : ∀ t ≤ T, ∀ i, (⨅ i, w.1.start i 1) - (3 * κ + 3) * α ≤ r.posAt t i 1 ∧
      r.posAt t i 1 ≤ (⨆ i, w.1.start i 1) + (κ + 1) * α := fun t ht =>
    band hδ hr (fun i => ⟨by nlinarith [(hbd i).1], by nlinarith [(hbd i).2]⟩) t fun u hu => ha u (by omega)
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = ((⨅ i, w.1.start i 1) - (3 * κ + 3) * α) / α := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = ((⨆ i, w.1.start i 1) + (κ + 1) * α) / α := ⟨_, rfl⟩
  have hht : ∀ t ≤ T, lo ≤ (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ hi := fun t ht => by
    have e1 : (plc r α c t l').2 = (r.posAt t l' 1) / α := by
      show (r.posAt t l' 1 - 0) / α = _; rw [sub_zero]
    rw [e1, hlo, hhi]
    exact ⟨div_le_div_of_nonneg_right (hp t ht l').1 hα.le, div_le_div_of_nonneg_right (hp t ht l').2 hα.le⟩
  have hlh : lo ≤ hi := (hht 0 (Nat.zero_le _)).1.trans (hht 0 (Nat.zero_le _)).2
  have hroom : (4 * (hi - lo) + 2) * α ≤ (52 * N : ℕ) * δ := by
    have e1 : (hi - lo) * α = height w.1 + (4 * κ + 4) * α := by
      have e2 : height w.1 = (⨆ i, w.1.start i 1) - ⨅ i, w.1.start i 1 := rfl
      rw [hlo, hhi, e2]; field_simp; ring
    have hF₀ : IsFrame w.1.n α c (Finset.univ.image (r.posAt 0)) := by rw [start_at hr]; exact hF
    have hb := spacing_budget (κ := (palette w.1.col).card) hα hn (two_colours_le w)
      (spacing δ hδ w r hr hn h2 α c 0 (fun u hu => absurd hu (Nat.not_lt_zero u)) hF₀)
    rw [← hκ] at hb
    have hH := height_nonneg w
    have c1 := Nat.le_ceil (height w.1 / δ)
    have c2 := Nat.le_ceil (width w.1 / δ)
    rw [div_le_iff₀ hδ] at c1 c2
    have e3 : ((52 * N : ℕ) : ℝ) = 52 * (⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊) := by
      rw [hN]; unfold SevenStartEnds.size; push_cast; ring
    have c3 : (0 : ℝ) ≤ ⌈width w.1 / δ⌉₊ * δ := by positivity
    rw [e3]
    nlinarith
  -- a window inside is short
  have win : ∀ u v, s₄ ≤ u → v ≤ tB → r.EpochsBetween (52 * N + 1) u v →
      (∀ t, u ≤ t → t < v → offs b' (plc r α c t l').1 < 0 ∨ ((plc r α c t l').1 = b' ∧ ∀ g, Inner w.1.n (plc r α c t g).1 →
        Own b' (plc r α c t g).1 → (plc r α c t g).2 - 1 / 2 ≤ (tgt r α c t g).2)) → False := by
    intro u v h1 h3 hEw hcol
    have huv := epochs_le hEw
    have := D.count (k := 52 * N + 1) hlh (fun t h4 h5 => by
      have := hJ t (by omega) (by omega)
      rwa [hmin t (by omega) (by omega)] at this) (fun t h4 h5 => hin t (by omega) (by omega)) (fun t h4 h5 => hht t (by omega))
      (fun t h4 h5 h6 => by
        obtain ⟨-, -, hT⟩ := D.look h6
        have hBt := hB t (by omega) (by omega) h6
        have hi0 := hin t (by omega) (by omega)
        rcases rule_lead hn (D.cells t) (hlead' t) D.b0' hT with ⟨H, hH, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨-, -, w', ⟨g, hg, hgw⟩, hw', t', β, c0, c1, hz, hd, hGo⟩
        · exact absurd ⟨H, hH⟩ hBt.1
        · exact absurd h (D.no_wait hi0)
        · exact absurd h hBt.2
        rcases goes_far D.b0' D.step_pos hGo c0 c1 hi0 hz hd with ⟨k1, k2⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
        · exact .inl ⟨k1, by rw [k2]; exact (hht t (by omega)).2⟩
        · exact .inr ⟨k1, k2, by have := D.step_pos; linarith⟩
        rw [← hκ] at k2
        rcases hq with hq | hq
        · by_cases hdeep : (plc r α c t l').2 ≤ w' - 2 * κ - 3 / 2
          · exfalso
            obtain ⟨y1, y2, EC'⟩ := epochs_add 1 (b := 2) EC
            obtain ⟨a, k3, k4, k5⟩ := looks y2 l
            have := epochs_le EC'
            have := hR t (by omega) (by omega) g hg
            exact D.blocked (u := t) (v := tC) hG (by omega) o9 (fun u h7 => hB u (by omega)) (hJ t (by omega) (by omega))
              (fun u h7 h8 => hin u (by omega) h8.le) hg (by rw [← hκ]; linarith) (by rw [← hκ]; linarith) (by omega) (by omega) k5
          · refine .inr ⟨by rw [k1], by linarith, ?_⟩
            have : δ / α ≤ 1 := (div_le_one hα).2 hq
            rw [k1]; linarith
        · exfalso
          exact D.full_down hq hF hG hU hO (by omega) o9 (fun u h7 => hB u (by omega)) h6
            (fun u h7 h8 => hin u (by omega) h8.le) hw' k1 (by rw [← hκ]; exact k2)
            (fun g hg => by rw [← hκ]; exact hR t (by omega) (by omega) g hg) (hcol t h4 h5)
            (epochs_earlier (by omega) (epochs_fewer EC (by norm_num)))) hEw
    have h9 := this.trans hroom
    push_cast at h9
    nlinarith
  rcases (hin tA (by omega) (by omega)).lt_or_eq with h | h
  · refine win s₄ tA le_rfl (by omega) EA fun t h1 h3 => .inl ?_
    have := hmono t tA (by omega) h3.le (by omega)
    rw [hmin t (by omega) (by omega)] at this
    linarith
  · have hon : ∀ t, tA ≤ t → t ≤ tC → (plc r α c t l').1 = b' := fun t h1 h3 => by
      have h4 := hmono tA t (by omega) h1 (by omega)
      rw [hmin tA (by omega) (by omega), h] at h4
      exact SevenOver.offs_zero (le_antisymm (hin t (by omega) h3) h4)
    refine win tA' tB (by omega) le_rfl EB fun t h1 h3 => .inr ⟨hon t (by omega) (by omega), fun g hg og => ?_⟩
    obtain ⟨a, k1, k2, k3⟩ := looks EA' g
    refine D.drop_run (a := tA) (t := t) (g := g) (d := 1 / 2) (by norm_num) (fun u h4 h5 h6 => ?_) k1 k3 (by omega)
    obtain ⟨-, -, hT⟩ := D.look h6
    rcases rule_foll hn (D.cells u) (D.inner u hg) hT with ⟨-, h⟩ | ⟨h, hW, -⟩ | ⟨-, h | ⟨-, -, h⟩⟩
    · rw [h]; linarith
    · exact absurd ⟨h, hW⟩ (D.no_wait (hin u (by omega) (by omega)))
    · rw [h]; linarith
    · exact (h b' l' (hlead' u) D.b0' (by rw [D.column u hg]; exact og)).1 (hon u h4 (by omega))

end runs

/-- **`MixedEnds` from `Span` and `NoSink`**, with `C = 120`. -/
theorem mixedEnds_of (hS : Span) (hN : NoSink) : SevenStartEnds.MixedEnds :=
  ⟨120, fun _ hδ _ hn h2 _ hr _ _ hF _ _ hE hM => mixed_of hS hδ hn h2 hr hF (.inr hN) hE hM⟩

/-- **`MixedEnds` from `Span` alone for the frames whose spacing is at least the minimum move**, with `C = 120`. -/
theorem mixed_wide (hS : Span) {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hα : δ ≤ α) {s T : ℕ}
    (hE : r.EpochsBetween (120 * SevenStartEnds.size δ w.1) s T) (hM : SevenStartEnds.Mixed r α c s T) :
    ∃ u ≤ T, Over r α c u :=
  mixed_of hS hδ hn h2 hr hF (.inl hα) hE hM

end SevenMixed

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
