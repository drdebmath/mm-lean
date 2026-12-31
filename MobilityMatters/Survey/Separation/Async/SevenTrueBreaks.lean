module

public import MobilityMatters.Survey.Separation.Async.SevenSpan
public import MobilityMatters.Survey.Separation.Async.SevenOver

@[expose] public section

/-!
# Seventh revision for `separation/async`: `TrueBreaks`, reduced to one statement about climbing followers

Hub task 7169.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenSpan.TrueBreaks` is neither proved nor refuted here.**  It is proved from one narrower statement, `NoClimb`; all
other ways to a transient first complete break are excluded by proof.

| source | Lean | status |
|---|---|---|
| ours, on p. 187: the first complete break before a clean state is not transient | `SevenSpan.TrueBreaks` by `SevenTrueBreaks.trueBreaks_of` | PROVED (CONDITIONAL: `SevenTrueBreaks.NoClimb`) |
| ours, the open part: while a leader is on its way out and all leaders are exactly on their base columns, a follower stays more than `1/10` below that leader | `SevenTrueBreaks.NoClimb` | PROVED: `noClimb` (`Async/SevenEvenClimb.lean`, task 7189) |
| ours, S2: no drift | `Span` by `SevenTrueBreaks.span_of_noClimb` | PROVED (CONDITIONAL: `SevenSpan.FirstTargets`, `SevenTrueBreaks.NoClimb`); `FirstTargets` and `Span` are false |
| ours: what a leader does before the first complete break | `SevenTrueBreaks.Fine` | DEFINED |
| ours: a complete break in such a state is not transient | `SevenTrueBreaks.fine_rest` | PROVED |
| ours: one move, one *Look* keep `Fine` | `SevenTrueBreaks.Move.fine`, `Turn.fine_other`, `Turn.fine_own`; `Turn.fine_foll` | PROVED; `fine_foll` takes the statement of `NoClimb` for its event as the hypothesis `hL` |
| ours: `Fine` holds until the first complete break | `SevenTrueBreaks.fine_run` | PROVED (CONDITIONAL: `NoClimb`) |
| p. 188: in a sound view the rule of a leader never reaches its break, and the target is within `1/3` of the base | `SevenTrueBreaks.sound_near` | PROVED |
| ours: one *Look* of a follower, of a leader, every rule | `SevenTrueBreaks.foll_look`, `SevenTrueBreaks.lead_look` | PROVED, no hypothesis on the run |
| ours: one *Look* is not enough to climb from `7/20` below a leader to `1/10` below it | `SevenTrueBreaks.look_climb` | PROVED |
| `PhiDrops` (false), `FewReturns`, `RowOver`, `OverClean` | | not used here |

`κ` is the number of colours; heights are in grid units.

## Why

A leader comes to `2/5` in four ways only.

* It was there at the start.  Then all views are unsound, so no follower moves while it is there.
* It went there sideways, from `2 κ + 2` below all followers.  Then all followers and their targets are `κ + 1` higher.
* It went down at `2/5` to the other leader that waits.  Then the state of that leader decides.
* It passes `2/5`, or stops there, on its way out to `1/2`.  When it looked, a follower was more than `3/4` below it.

A leader that waits at `2/5` can also be called home by a transient homecoming, as in the run of task 7160
(`SevenPhi.bad_run`).  Then the other leader is lower, and it does not come up while the first one is at `2/5`, so the break
is not complete.

In the last of the four ways all followers would have to climb to `1/10` below the leader before it passes `2/5`.  They rise
only by last signals, and only while every leader is exactly on its base column.  This is `NoClimb`.

## What is left (a flat list)

1. `NoClimb`.  It needs none of the other open statements.  By hand, not proved: a target `1/4` above a row is given only if all
   leaders are on `Ξ` or on rows, and then a follower does not pass from below a leader to its height (`foll_look`, last
   clause, is the proved part).  So a follower climbs by a chain of *Looks* at most `1/4` each, except for old targets, and
   each time the rows that it reads must be higher.  Other followers stand exactly on those rows, so they must rise too, or
   fall by a large part of a row.  The missing step is that this cannot happen, with old targets of several followers.

A refutation of `NoClimb` would not refute `TrueBreaks`: other followers may still be low, or the other leader may not wait.
A refutation of `TrueBreaks` would not refute `Span`.

## Search: evidence, not a proof

Own C++ program with the literal rule, about 25 CPU-minutes, `n = 5, 6, 7`, two and three colours, runs cut at the first
complete break or clean state.  **Doubles, not exact arithmetic**, but every comparison was recorded: values taken as equal
differed by at most `1.3·10⁻¹⁴`, values taken as different by at least `3.4·10⁻⁷`; except one run (`n = 5`) with a value taken as
equal at `6.6·10⁻⁸`, close to the tolerance `10⁻⁷`.  Not exhaustive.  Starts: idle frames, followers a
quarter off their rows, leaders at `2/5`; for `n = 6` with two colours also the start of `SevenPhi.bad_run` and its neighbours.

* **The rule**: about `1.6·10⁹` steps, `6·10⁶` first complete breaks, `6·10⁵` of them with a pending move: none transient.
* **`NoClimb`**: the lowest follower stayed at least `0.55` below a leader on its way out from its base column; `0.1` is needed.
  This was measured in the second half of the search (`5.8·10⁸` of the steps).
* **Control**: with `1/10` instead of `3/4` in the clause "out to `1/2`" the same program finds transient first breaks, `7` for
  `n = 6` and `432` for `n = 5`.  It also meets the transient homecoming of task 7160.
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

namespace SevenTrueBreaks

open Settle (Cells facts_of outward_side lt_mix mix_lt le_mix mix_le)
open SevenSpan (Look Complete Rest plc tgt)

/-! ## In a sound view a leader never breaks -/

section view

variable {n m : ℕ} {K : Finset (Fin m)} {Q : GridView m} {b u v Ξ Ξ' σ : ℝ} {t : ℝ × ℝ} {c : Fin m}

theorem off_zero {q : (ℝ × ℝ) × Fin m} (h : Right K Ξ q) : off K Ξ q = 0 := by
  unfold off; rw [show q.1.2 = row Ξ (rk K q.2) from h, sub_self]

theorem calls_off {q : (ℝ × ℝ) × Fin m} (h : Calls n K Q Ξ q b) : off K Ξ q ≠ 0 := by
  rcases h.2.2 with ⟨h, -⟩ | ⟨h, -⟩
  · exact h.ne
  · exact h.ne'

/-- If a legitimate pattern exists, a legitimate one is read. -/
theorem reading_of (hP : OnePattern n K Q Ξ) (hL : Legit n K Q Ξ) : ∃ X, Reading n K Q X ∧ Legit n K Q X := by
  have cand : ∀ X, OnePattern n K Q X → X ∈ Q.image fun q : (ℝ × ℝ) × Fin m => q.1.2 + rk K q.2 + 1 / 2 := by
    rintro X ⟨⟨⟨q, hq, -, hr⟩, -⟩, -⟩
    refine Finset.mem_image.2 ⟨q, hq, ?_⟩
    rw [show q.1.2 = row X (rk K q.2) from hr]; unfold row; ring
  obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image
    ((Q.image fun q : (ℝ × ℝ) × Fin m => q.1.2 + rk K q.2 + 1 / 2).filter fun X => OnePattern n K Q X ∧ Legit n K Q X) id
    ⟨Ξ, Finset.mem_filter.2 ⟨cand Ξ hP, hP, hL⟩⟩
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hX
  exact ⟨X, ⟨h1, .inl h2, fun X' h1' h2' => hmax X' (Finset.mem_filter.2 ⟨cand X' h1', h1', h2' h2⟩)⟩, h2⟩

/-- Followers on `Ξ` or on the rows of `Ξ` are at most half units apart from the rows of another reading. -/
theorem good_half {q q₀ : (ℝ × ℝ) × Fin m} (h₀ : Right K Ξ' q₀) (g₀ : Good K Ξ q₀) (g : Good K Ξ q)
    (h : |off K Ξ' q| ≤ 1 / 4) : off K Ξ' q = 0 := by
  have half : ∀ {q : (ℝ × ℝ) × Fin m}, Good K Ξ q → ∃ a : ℤ, 2 * (q.1.2 - Ξ) = a := by
    rintro q (e | e)
    · exact ⟨0, by rw [e]; push_cast; ring⟩
    · exact ⟨-(2 * rk K q.2 + 1), by rw [show q.1.2 = row Ξ (rk K q.2) from e]; unfold row; push_cast; ring⟩
  obtain ⟨a, ha⟩ := half g
  obtain ⟨a₀, ha₀⟩ := half g₀
  have h₀ : q₀.1.2 = row Ξ' (rk K q₀.2) := h₀
  unfold off at h ⊢
  unfold row at h h₀ ⊢
  have e : 2 * (q.1.2 - (Ξ' - (rk K q.2 + 1 / 2))) = ((a - a₀ + 2 * rk K q.2 - 2 * rk K q₀.2 : ℤ) : ℝ) := by
    push_cast; linarith
  obtain ⟨p1, p2⟩ := abs_le.1 h
  have z1 : ((a - a₀ + 2 * rk K q.2 - 2 * rk K q₀.2 : ℤ) : ℝ) < 1 := by rw [← e]; linarith
  have z2 : (-1 : ℝ) < ((a - a₀ + 2 * rk K q.2 - 2 * rk K q₀.2 : ℤ) : ℝ) := by rw [← e]; linarith
  have z1' : a - a₀ + 2 * rk K q.2 - 2 * rk K q₀.2 < 1 := by exact_mod_cast z1
  have z2' : -1 < a - a₀ + 2 * rk K q.2 - 2 * rk K q₀.2 := by exact_mod_cast z2
  have z : a - a₀ + 2 * rk K q.2 - 2 * rk K q₀.2 = 0 := by omega
  rw [z] at e
  push_cast at e
  linarith

/-- **In a sound view a leader stays within `1/3` of its base**: the rule of the third revision never reaches its break. -/
theorem sound_near (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b) (hone : ∀ q ∈ Q, ¬ Wide q.1.1 b)
    (hs : Sound n K (insert ((u, 0), c) Q)) (ht : Three.LeaderStep σ n K Q b u t) : |t.1 - b| ≤ 1 / 3 := by
  have hn := h.n5
  have near : ∀ q ∈ Q, ∀ b', Base n b' → Wide q.1.1 b' → Near q.1.1 b' := fun q hq b' hb' hw' =>
    (hs.1 b' hb' q (Finset.mem_insert_of_mem hq) hw').1
  have hT : tidy n Q = Q := tidy_eq near
  have g := h.gridLead hb hw
  rw [hT] at g
  have own := hs.1 b hb _ (Finset.mem_insert_self _ _) hw
  have hu : |u - b| ≤ 1 / 3 := le_of_lt own.1
  have h0 : |b - b| ≤ 1 / 3 := by rw [sub_self, abs_zero]; norm_num
  have sg : ∀ Ξ q, |(sigOf n K b Ξ q).1 - b| ≤ 1 / 3 := fun Ξ q => by
    unfold sigOf sig
    simp only
    rw [add_sub_cancel_left, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := Real.abs_cos_le_one (ang n K.card b q.1.1 (rk K q.2))
    have h2 : |Real.sign (q.1.1 - b)| ≤ 1 := by
      rcases Real.sign_apply_eq (q.1.1 - b) with e | e | e <;> rw [e] <;> norm_num
    have h3 := abs_nonneg (Real.sign (q.1.1 - b))
    have h4 := abs_nonneg (Real.cos (ang n K.card b q.1.1 (rk K q.2)))
    nlinarith
  have step : ∀ Ξ, SignalStep σ n K Q b u Ξ t → |t.1 - b| ≤ 1 / 3 := by
    rintro Ξ (⟨-, ⟨-, q, -, -, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, q, -, -, -, rfl⟩ | ⟨-, rfl⟩⟩)
    · exact sg _ _
    · exact hu
    · exact sg _ _
    · exact h0
  unfold Three.LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, rfl⟩ | ⟨hL, ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨-, ⟨-, Ξ, -, ht⟩ | ⟨-, rfl⟩⟩ | ⟨hO, ⟨-, Ξ, -, ht⟩ |
    ⟨hR, ⟨-, Ξ, -, ⟨-, ht⟩ | ⟨-, rfl⟩⟩ | ⟨hS, -⟩⟩⟩⟩⟩
  · exact hu
  · exfalso
    rcases hB with hB | ⟨l, hl, b', hb', -, hw', ho⟩
    · exact own.2 hB
    · exact (hs.1 b' hb' l (Finset.mem_insert_of_mem hl) hw').2 ho
  · exact step Ξ ht
  · exact hu
  · rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨-, k, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩
    · exact h0
    · exact h0
    · exact h0
    · exact hu
  · exact step Ξ ht
  · exact h0
  exfalso
  -- the followers in the view
  have fol : ∀ q ∈ insert (((u, 0) : ℝ × ℝ), c) Q, Foll n q.1.1 → q ∈ Q := fun q hq hf => by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact absurd own.1 (hf b hb)
    · exact hq
  have col : ∀ q ∈ Q, Foll n q.1.1 → OnCol n q.1.1 := fun q hq hf => by
    obtain ⟨i, hi, ⟨hb', hw'⟩ | ⟨-, e⟩⟩ := h.col q hq
    · exact absurd (near q hq _ hb' hw') (hf _ hb')
    · exact ⟨i, hi, e⟩
  have at_ : ∀ k < n, ¬ Base n ((k : ℝ) - half n) → ∃ q ∈ Q, q.1.1 = (k : ℝ) - half n ∧ Foll n q.1.1 := by
    intro k hk hnb
    rcases h.full k hk with hc | ⟨q, hq, hc⟩
    · exact absurd hw (inner_of_fcol hn hnb hc b hb)
    · refine ⟨q, hq, ?_, (inner_of_fcol hn hnb hc).foll⟩
      rcases hc with ⟨hb', -⟩ | ⟨-, e⟩
      · exact absurd hb' hnb
      · exact e
  have lone : ∀ b', Base n b' → ∀ l ∈ insert (((u, 0) : ℝ × ℝ), c) Q, ∀ l' ∈ insert (((u, 0) : ℝ × ℝ), c) Q,
      Wide l.1.1 b' → Wide l'.1.1 b' → l = l' := by
    intro b' hb' l hl l' hl' hw1 hw2
    rcases Finset.mem_insert.1 hl with rfl | hl1 <;> rcases Finset.mem_insert.1 hl' with rfl | hl2
    · rfl
    · obtain rfl := wide_unique hn hb hb' hw hw1; exact absurd hw2 (hone _ hl2)
    · obtain rfl := wide_unique hn hb hb' hw hw2; exact absurd hw1 (hone _ hl1)
    · exact g.near_unique hb' hl1 hl2 (near _ hl1 _ hb' hw1) (near _ hl2 _ hb' hw2)
  obtain ⟨-, Ξ, ⟨-, hg, -⟩ | ⟨hF, -⟩⟩ := hs
  · -- the service
    by_cases hall : ∀ q ∈ Q, Foll n q.1.1 → Good K Ξ q
    · by_cases hright : ∀ q ∈ Q, Foll n q.1.1 → Right K Ξ q
      · obtain ⟨b₁, hb₁⟩ := exists_base n
        obtain ⟨k, hk, hnb, -⟩ := own_column hn hb₁
        obtain ⟨q, hq, -, hf⟩ := at_ k hk hnb
        refine hR (reading_of (Ξ := Ξ) ⟨⟨⟨q, hq, hf, hright q hq hf⟩, fun q hq hf => ?_, fun q hq _ _ hf _ b' hc _ =>
          absurd (off_zero (hright q hq hf)) (calls_off hc)⟩, fun q hq _ _ hf _ h1 _ =>
            absurd (off_zero (hright q hq hf)) h1⟩ fun q hq hf b' hc => absurd (off_zero (hright q hq hf)) (calls_off hc))
        rw [off_zero (hright q hq hf), abs_zero]
        exact ⟨by norm_num, fun h => absurd rfl h⟩
      · push Not at hright
        obtain ⟨q, hq, hf, hr⟩ := hright
        by_cases hX : ∃ X, Reading n K Q X
        · obtain ⟨X, hX⟩ := hX
          obtain ⟨⟨q₀, hq₀, hf₀, hr₀⟩, hp, -⟩ := hX.1.1
          exact hR ⟨X, hX, fun q hq hf b' hc => absurd
            (good_half hr₀ (hall _ hq₀ hf₀) (hall q hq hf) (hp q hq hf).1) (calls_off hc)⟩
        · exact hS ⟨hX, Ξ, hall, q, hq, hf, hr⟩
    · push Not at hall
      obtain ⟨q, hq, hf, hng⟩ := hall
      obtain ⟨b', hb', ho, ⟨h1, h2⟩, l, hl, hwl, e⟩ := (hg q (Finset.mem_insert_of_mem hq) hf).resolve_left hng
      have hsig : Signals n K Q b' l.1 Ξ q.1 (rk K q.2) := by
        refine ⟨e, rk_pos (h.colour q hq), rk_le K q.2, ho, hf, fun q' hq' hf' ho' hne => ?_⟩
        by_contra hng'
        obtain ⟨b'', hb'', ho'', -, l', hl', hwl', e'⟩ := (hg q' (Finset.mem_insert_of_mem hq') hf').resolve_left hng'
        obtain rfl := own_unique hb' hb'' (col q' hq' hf') ho' ho''
        obtain rfl := lone _ hb' l hl l' hl' hwl hwl'
        obtain ⟨i, s, hi, hi2, hs, hu⟩ := col_offset hb' (col q hq hf) ho hf
        obtain ⟨i', s', hi', hi2', hs', hu'⟩ := col_offset hb' (col q' hq' hf') ho' hf'
        rw [e] at e'
        unfold sigOf at e'
        rw [hu, hu'] at e'
        obtain ⟨-, a2, a1, -⟩ := p4_decode n K.card b' Ξ Ξ i i' _ _ s s' hi hi' hi2 hi2' (rk_pos (h.colour q hq))
          (rk_le K q.2) (rk_pos (h.colour q' hq')) (rk_le K q'.2) hs hs' e'
        refine hne (congrArg Prod.fst (g.abs_unique hq' hq ?_))
        rw [hu, hu', a1, a2]
      have hlive : Two.Live n K Q b' l.1 Ξ := ⟨q, hq, _, hsig, h1, h2.le⟩
      rcases Finset.mem_insert.1 hl with rfl | hl'
      · obtain rfl := wide_unique hn hb hb' hw hwl
        exact hL ⟨Ξ, hlive⟩
      · exact hO ⟨Ξ, b', hb', fun e => hone l hl' (e ▸ hwl), l, hl', near l hl' b' hb' hwl, hlive⟩
  · -- the final phase
    have hF' := fun q hq hf => hF q (Finset.mem_insert_of_mem hq) hf
    have same : ∀ q ∈ Q, Foll n q.1.1 → off K Ξ q ≠ 0 → ∃ b', ∃ l ∈ insert (((u, 0) : ℝ × ℝ), c) Q,
        Wide l.1.1 b' ∧ l.2 = q.2 ∧ Calls n K Q Ξ q b' := fun q hq hf h1 => by
      obtain ⟨b', l, hl, hwl, e, hb', hcl, hsg⟩ := ((hF' q hq hf).2 h1).2.1
      exact ⟨b', l, hl, hwl, e, hb', fun q' hq' => hcl q' (Finset.mem_insert_of_mem hq'), hsg⟩
    have legit : Legit n K Q Ξ := by
      intro q hq hf b' hc l hl hnl
      obtain ⟨b₂, l₂, hl₂, hw₂, e, hc₂⟩ := same q hq hf (calls_off hc)
      have : b₂ = b' := by
        rcases hc.2.2 with ⟨s1, o1⟩ | ⟨s1, o1⟩ <;> rcases hc₂.2.2 with ⟨s2, o2⟩ | ⟨s2, o2⟩
        · exact own_unique hc₂.1 hc.1 (col q hq hf) o2 o1
        · linarith
        · linarith
        · exact not_own_one hc₂.1 hc.1 o2 o1
      subst this
      rw [lone _ hc.1 l (Finset.mem_insert_of_mem hl) l₂ hl₂ (wide_of_near hnl) hw₂, e]
    have hright : ∃ q ∈ Q, Foll n q.1.1 ∧ Right K Ξ q := by
      by_contra hno
      push Not at hno
      have hoff : ∀ q ∈ Q, Foll n q.1.1 → off K Ξ q ≠ 0 := fun q hq hf e =>
        hno q hq hf (by unfold off at e; exact sub_eq_zero.1 e)
      have far : ∀ q ∈ Q, Foll n q.1.1 → ∃ b', Base n b' ∧ ∀ q' ∈ Q, Foll n q'.1.1 → |q.1.1 - b'| ≤ |q'.1.1 - b'| :=
        fun q hq hf => by
          obtain ⟨b', -, -, -, -, hb', hcl, -⟩ := same q hq hf (hoff q hq hf)
          exact ⟨b', hb', fun q' hq' hf' => hcl q' hq' hf' (((hF' q hq hf).2 (hoff q hq hf)).1 q'
            (Finset.mem_insert_of_mem hq') hf' (hoff q' hq' hf'))⟩
      have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have hh : half n = ((n : ℝ) - 1) / 2 := rfl
      by_cases ho : Odd n
      · have nb : ∀ k : ℕ, k ≤ 1 → ¬ Base n ((k : ℝ) - half n) := fun k hk hb' => by
          have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
          rw [base_odd ho] at hb'; linarith
        obtain ⟨q, hq, e, hf⟩ := at_ 0 (by omega) (nb 0 (by norm_num))
        obtain ⟨q', hq', e', hf'⟩ := at_ 1 (by omega) (nb 1 le_rfl)
        obtain ⟨b', hb', hcl⟩ := far q hq hf
        have := hcl q' hq' hf'
        rw [(base_odd ho).1 hb', e, e'] at this
        push_cast at this
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at this
        linarith
      · have hn6 : 6 ≤ n := by
          rcases Nat.lt_or_ge 5 n with h | h
          · exact h
          · exact absurd (by rw [show n = 5 by omega]; decide) ho
        have hr6 : (6 : ℝ) ≤ n := by exact_mod_cast hn6
        have nb : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Base n ((k : ℝ) - half n) := fun k hk hk' hb' => by
          have : (k : ℝ) ≤ 3 := by exact_mod_cast hk'
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          rcases (base_even ho).1 hb' with e | e <;> linarith
        obtain ⟨q, hq, e, hf⟩ := at_ 2 (by omega) (nb 2 (by norm_num) (by norm_num))
        obtain ⟨b', hb', hcl⟩ := far q hq hf
        rcases (base_even ho).1 hb' with rfl | rfl
        · obtain ⟨q', hq', e', hf'⟩ := at_ 3 (by omega) (nb 3 (by norm_num) le_rfl)
          have := hcl q' hq' hf'
          rw [e, e'] at this
          push_cast at this
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at this
          linarith
        · obtain ⟨q', hq', e', hf'⟩ := at_ 1 (by omega) (nb 1 le_rfl (by norm_num))
          have := hcl q' hq' hf'
          rw [e, e'] at this
          push_cast at this
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at this
          linarith
    have lone' : Lone n K Q Ξ := fun q hq q' hq' hf hf' h1 h2 =>
      (((hF' q hq hf).2 h1).1 q' (Finset.mem_insert_of_mem hq') hf' h2).symm
    refine hR (reading_of (Ξ := Ξ) ⟨⟨hright, fun q hq hf => ⟨(hF' q hq hf).1, fun h1 => ?_⟩,
      fun q hq q' hq' hf hf' b' hc hc' => lone' q hq q' hq' hf hf' (calls_off hc) (calls_off hc')⟩, lone'⟩ legit)
    obtain ⟨b', -, -, -, -, hc⟩ := same q hq hf h1
    exact ⟨b', hc⟩

end view

/-! ## One *Look*, in folded units -/

section looks

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β σ : ℝ} {i l : Fin n} {z : ℝ × ℝ}

/-- `SevenSpan.Look` with the sides `σ = ±1`: robot `i` looks at the places `x`, and `z` is its new target. -/
def Sees (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (z : ℝ × ℝ) : Prop :=
  ∃ (Q : GridView m) (σ β : ℝ) (s : ℝ × ℝ), (σ = 1 ∨ σ = -1) ∧ Sight (lower (x i).2 x) col i Q ∧
    GridStep σ n (palette col) Q (x i).1 s ∧ 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (s.1, s.2 + (x i).2) β

theorem offs_outward (hσ : σ = 1 ∨ σ = -1) {u v : ℝ} (hv : 0 ≤ v) : offs b (b + outward σ b u * v) = v := by
  by_cases hb : b = 0
  · have := Settle.outward_abs (b := b) (u := u) hσ hv
    unfold offs
    rw [ite_eq_left hb]
    rwa [hb, sub_zero, ← hb] at this
  · unfold offs outward
    rw [ite_eq_right hb, ite_eq_right hb, add_sub_cancel_left, ← mul_assoc]
    rcases sign_cases hb with h | h <;> rw [h] <;> ring

theorem offs_le (b u : ℝ) : offs b u ≤ |u - b| := by
  rw [← SevenOver.offs_abs]; exact le_abs_self _

theorem inner_not_lead {j : Fin n} (h : Inner n (x j).1) : ¬ Leads x b j := fun hl => h b hl.1 hl.2

/-- **One *Look* of a follower** before the break is complete: it stays, or all leaders are near their bases and less than
`κ + 1` below every follower.  A target is at most `κ + 1/2` lower and `1/2` higher; it is not higher at all if a leader
is off its base column. -/
theorem foll_look (hi : Inner n (x i).1) (hL : Sees col x i z) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) :
    z = x i ∨ ((∀ b l, Leads x b l → Near (x l).1 b ∧ ∀ g, Inner n (x g).1 → (x g).2 < (x l).2 + (palette col).card + 1) ∧
      ((x i).2 - (palette col).card - 1 / 2 ≤ z.2 ∧ z.2 ≤ (x i).2 + 1 / 2) ∧
      ((∃ b l, Leads x b l ∧ (x l).1 ≠ b) → z.2 ≤ (x i).2) ∧
      ∀ b l, Leads x b l → z.2 ≤ (x i).2 + 1 / 4 ∨ z.2 ≤ (x l).2 - 3 / 4 ∨ (x l).2 - 1 / 4 ≤ (x i).2) := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have stay : t = ((x i).1, 0) → partWay (x i) (t.1, t.2 + (x i).2) β = x i := fun h => by
    rw [h]; exact SevenSpan.way_self (x i) β
  have ez : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * t.2 := by unfold partWay; simp only; ring
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact .inl (stay ht)
  · exact absurd hi hu
  · exfalso
    obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff hA).1 hW'
    refine hW ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2 ⟨fun b j hl => ⟨(h1 b j hl).1, ?_⟩, fun j hj => ?_⟩⟩
    · linarith [(h1 b j hl).2]
    · linarith [h2 j hj]
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd hi hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have hself : ((((x i).1, (0 : ℝ)) : ℝ × ℝ), c) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) := by
    refine Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, ?_⟩
    simp only [hi, ite_true]
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  have hli : ∀ {b l}, Leads x b l → l ≠ i := fun hl h => hi _ hl.1 (h ▸ hl.2)
  refine or_iff_not_imp_left.2 fun hmove => ⟨fun b l hl => ⟨(hS.1 b hl.1 _ (hin _ (hQ.mem (hli hl))) hl.2).1, fun g hg => ?_⟩, ?_⟩
  · by_cases hgi : g = i
    · subst hgi
      have := sound_low hS hl.1 (hin _ (hQ.mem (hli hl))) hl.2 hself hi
      change (0 : ℝ) < (x l).2 - (x g).2 + (palette col).card + 1 at this
      linarith
    · have := sound_low hS hl.1 (hin _ (hQ.mem (hli hl))) hl.2 (hin _ (hQ.mem hgi)) hg
      change (x g).2 - (x i).2 < (x l).2 - (x i).2 + (palette col).card + 1 at this
      linarith
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rw [ez]
  rcases ht with ⟨-, ⟨-, b, hb, l, hl, hnear, Ξ, k, ⟨-, k1, k2, -, -, -⟩, hr, h0, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨hno, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · -- a signal
    have k2' : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    rw [ht]
    simp only
    have h1 : β * row Ξ k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos b0 hr
    have h2 : row Ξ k ≤ β * row Ξ k := by nlinarith
    refine ⟨⟨?_, by linarith⟩, fun _ => by linarith, fun _ _ _ => .inl (by linarith)⟩
    unfold row at h2 ⊢
    linarith
  · exact absurd (stay ht) hmove
  · exact absurd (stay ht) hmove
  · -- a last signal, or back to the row
    have hown := (hR.1.1.2.1 _ (Finset.mem_insert_self _ _) hi.foll).1
    have p1 := abs_le.1 hown
    change -(1 / 4) ≤ (0 : ℝ) - row Ξ (rk (palette col) c') ∧ (0 : ℝ) - row Ξ (rk (palette col) c') ≤ 1 / 4 at p1
    have fin : (-(1 / 2) ≤ t.2 ∧ t.2 ≤ 1 / 2) ∧ (t.2 ≤ 1 / 4 ∨ (t.2 = row Ξ (rk (palette col) c') + 1 / 4 ∧
        Three.Settled n (palette col) (insert (((x i).1, 0), c') Q) Ξ c')) := by
      rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨-, ⟨hSt, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
      · exact absurd (stay ht) hmove
      · rw [ht]; exact ⟨⟨by simp only; linarith [p1.2], by simp only; linarith [p1.1]⟩, .inl (by simp only; linarith [p1.1])⟩
      · rw [ht]; exact ⟨⟨by simp only; linarith [p1.2], by simp only; linarith [p1.1]⟩, .inr ⟨rfl, hSt⟩⟩
      · exact absurd (stay ht) hmove
      · rw [ht]; exact ⟨⟨by simp only; linarith [p1.2], by simp only; linarith [p1.1]⟩, .inl (by simp only; linarith [p1.1])⟩
    obtain ⟨⟨f1, f2⟩, f3⟩ := fin
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, fun b l hl => ?_⟩
    · rintro ⟨b, l, hl, hne⟩
      exact absurd ⟨b, hl.1, _, hQ.mem (hli hl), hl.2, hne⟩ hno
    · rcases f3 with f3 | ⟨f3, hSt⟩
      · exact .inl (by nlinarith)
      · -- the leaders are on `Ξ` or on rows
        obtain ⟨-, hl2⟩ := hSt.1 b hl.1 _ (Finset.mem_insert_of_mem (hQ.mem (hli hl)))
          (hS.1 b hl.1 _ (hin _ (hQ.mem (hli hl))) hl.2).1
        change (x l).2 - (x i).2 = Ξ ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x l).2 - (x i).2 = row Ξ k at hl2
        have r1 : (1 : ℝ) ≤ rk (palette col) c' := by exact_mod_cast rk_pos hc'
        have up : t.2 + (x i).2 ≤ (x l).2 - 3 / 4 → (x i).2 + β * t.2 ≤ (x i).2 + 1 / 4 ∨ (x i).2 + β * t.2 ≤ (x l).2 - 3 / 4 ∨
            (x l).2 - 1 / 4 ≤ (x i).2 := fun h => by
          rcases le_total t.2 0 with h0 | h0
          · exact .inl (by nlinarith)
          · exact .inr (.inl (by nlinarith))
        unfold row at f3 hl2 p1
        rcases hl2 with e' | ⟨k, -, -, e'⟩
        · exact up (by linarith)
        · rcases lt_or_ge k (rk (palette col) c') with hk | hk
          · have : (k : ℝ) + 1 ≤ rk (palette col) c' := by exact_mod_cast hk
            exact up (by linarith)
          · have : (rk (palette col) c' : ℝ) ≤ k := by exact_mod_cast hk
            exact .inr (.inr (by linarith [p1.2]))
  · exact absurd (stay ht) hmove

/-- The outcomes of the break for the leader `i`, with the full target `t`, for followers of least height `w`. -/
def Goes (κ : ℕ) (x : Fin n → ℝ × ℝ) (b : ℝ) (i : Fin n) (w : ℝ) (t : ℝ × ℝ) : Prop :=
  (offs b (x i).1 = 2 / 5 ∧
    ((∃ b' l, b' ≠ b ∧ Leads x b' l ∧ offs b' (x l).1 = 2 / 5 ∧ (x l).2 < (x i).2 ∧ (x l).2 ≤ w + 1 / 10 ∧ t = ((x i).1, (x l).2)) ∨
      t = x i ∨ (w + 1 / 10 < (x i).2 ∧ offs b t.1 = 1 / 2 ∧ t.2 = (x i).2))) ∨
  (offs b (x i).1 ≠ 2 / 5 ∧
    (((x i).2 + 2 * κ + 2 ≤ w ∧ offs b t.1 = 2 / 5 ∧ t.2 = (x i).2) ∨
      (offs b (x i).1 < 2 / 5 ∧ w + 3 / 4 < (x i).2 ∧ offs b t.1 = 1 / 2 ∧ t.2 = (x i).2) ∨
      (t.1 = (x i).1 ∧ t.2 ≤ (x i).2)))

/-- **One *Look* of a leader** before the break is complete: a homecoming, a sound view, or the break. -/
theorem lead_look (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b i) (hL : Sees col x i z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) :
    (∃ H, (∀ g, Inner n (x g).1 → (x g).2 = H) ∧
      (∀ b' l, Leads x b' l → (0 ≤ offs b' (x l).1 ∧ offs b' (x l).1 ≤ 2 / 5) ∧ (x l).2 = H + offs b' (x l).1 / 4) ∧
      ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ z.1 = b + s * ((x i).1 - b) ∧ z.2 = H + s * offs b (x i).1 / 4) ∨
    ((∀ b' l, Leads x b' l → Near (x l).1 b') ∧ |z.1 - b| ≤ 1 / 3) ∨
    ∃ w, (∃ g, Inner n (x g).1 ∧ (x g).2 = w) ∧ (∀ g, Inner n (x g).1 → w ≤ (x g).2) ∧
      ∃ t β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) t β ∧ (b = 0 → 0 ≤ (x i).1 * t.1) ∧ Goes (palette col).card x b i w t := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hc' : Cells (lower (x i).2 x) e := hc
  have hF : Facts n (palette col) Q (x i).1 := facts_of (x := lower (x i).2 x) hn hc' hQ
  rcases hs with ⟨-, H, hH, ⟨hu, -⟩ | ⟨-, b', hb', hw', rfl⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd hl (inner_not_lead hu)
  · obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
    obtain ⟨h1, h2, -⟩ := (SevenSpan.home_iff hA).1 hH
    refine .inl ⟨H + (x i).2, fun g hg => by linarith [h1 g hg], fun b l hl => ⟨(h2 b l hl).1, by linarith [(h2 b l hl).2]⟩,
      1 - β, by linarith, by linarith, by unfold partWay; simp only; ring, ?_⟩
    have := (h2 b' i hl).2
    unfold partWay; simp only
    linear_combination (1 - β) * this
  · exfalso
    obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff hA).1 hW'
    refine hW ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2 ⟨fun b j hl => ⟨(h1 b j hl).1, ?_⟩, fun j hj => ?_⟩⟩
    · linarith [(h1 b j hl).2]
    · linarith [h2 j hj]
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl (inner_not_lead hu)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have hone : ∀ q ∈ Q, ¬ Wide q.1.1 b' := fun q hq hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact hj (SevenSpan.lead_one hn hc ⟨hb', hw⟩ hl)
  rcases hs with ⟨⟨c, -, hS⟩, ht⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hlow⟩, hB⟩
  · refine .inr (.inl ⟨fun b l hl' => ?_, ?_⟩)
    · by_cases hli : l = i
      · subst hli; exact (hS.1 b hl'.1 _ (Finset.mem_insert_self _ _) hl'.2).1
      · exact (hS.1 b hl'.1 _ (Finset.mem_insert_of_mem (hQ.mem hli)) hl'.2).1
    · have h1 := abs_le.1 (sound_near hF hb' hw' hone hS ht)
      have h2 := abs_lt.1 (hS.1 b' hb' _ (Finset.mem_insert_self _ _) hw').1
      simp only at h2
      unfold partWay
      simp only
      rw [abs_le]
      constructor <;> nlinarith
  · refine .inr (.inr ⟨w + (x i).2, ?_, fun g hg => ?_, (t.1, t.2 + (x i).2), β, b0, b1, rfl, ?_, ?_⟩)
    · obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
      obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
      exact ⟨j, h2, by rw [← hqw]; show (x j).2 = (x j).2 - (x i).2 + (x i).2; ring⟩
    · have hgi : g ≠ i := fun h => inner_not_lead (h ▸ hg) hl
      have := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
      change w ≤ (x g).2 - (x i).2 at this
      linarith
    · intro h0
      rcases hB with ⟨-, ⟨-, l, -, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩
      · exact mul_self_nonneg _
      · exact mul_self_nonneg _
      · rw [div_eq_mul_inv]; exact outward_side (by norm_num) h0
      · exact outward_side (by norm_num) h0
      · rw [div_eq_mul_inv]; exact outward_side (by norm_num) h0
      · exact mul_self_nonneg _
    · have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := by
        rw [div_eq_mul_inv, offs_outward hσ (by norm_num)]; norm_num
      rcases hB with ⟨h, ⟨-, l, hlQ, ⟨b'', hb'', hne, hw'', ho, h3, h4⟩, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h5, rfl⟩⟩⟩ |
        ⟨h, ⟨h5, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨-, rfl⟩⟩⟩
      · obtain ⟨j, -, rfl⟩ := (hQ l).1 hlQ
        change (x j).2 - (x i).2 < 0 at h3
        change (x j).2 - (x i).2 ≤ w + 1 / 10 at h4
        refine .inl ⟨h, .inl ⟨b'', j, hne, ⟨hb'', hw''⟩, ho, by linarith, by linarith, Prod.ext rfl ?_⟩⟩
        show (x j).2 - (x i).2 + (x i).2 = _
        ring
      · exact .inl ⟨h, .inr (.inl (Prod.ext rfl (zero_add _)))⟩
      · exact .inl ⟨h, .inr (.inr ⟨by linarith [not_le.1 h5], half, zero_add _⟩)⟩
      · exact .inr ⟨h, .inl ⟨by linarith, offs_outward hσ (by norm_num), zero_add _⟩⟩
      · exact .inr ⟨h, .inr (.inl ⟨h6.1, by linarith [h6.2], half, zero_add _⟩)⟩
      · refine .inr ⟨h, .inr (.inr ⟨rfl, ?_⟩)⟩
        show w - 2 * _ - 2 + (x i).2 ≤ _
        linarith [not_le.1 h5]

end looks

/-! ## The invariant before the first complete break -/

section states

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β h : ℝ} {i l : Fin n} {z : ℝ × ℝ}
  {κ : ℕ} {S S' : Prop}

/-- Some follower has its place and its target more than `1/10` below `h`. -/
def Low (h : ℝ) (x y : Fin n → ℝ × ℝ) : Prop := ∃ g, Inner n (x g).1 ∧ (x g).2 < h - 1 / 10 ∧ (y g).2 < h - 1 / 10

/-- All places and targets of followers are above `h`. -/
def Over (h : ℝ) (x y : Fin n → ℝ × ℝ) : Prop := ∀ g, Inner n (x g).1 → h < (x g).2 ∧ h < (y g).2

/-- All followers are at their targets, and no leader goes up. -/
def Idle (x y : Fin n → ℝ × ℝ) : Prop :=
  (∀ g, Inner n (x g).1 → y g = x g) ∧ ∀ b l, Leads x b l → (y l).2 ≤ (x l).2

/-- Some leader has its place and its target at most at the height `h`. -/
def Under (h : ℝ) (x y : Fin n → ℝ × ℝ) : Prop := ∃ b l, Leads x b l ∧ (x l).2 ≤ h ∧ (y l).2 ≤ h

/-- Some leader has its place and its target below the height `h`. -/
def Below (h : ℝ) (x y : Fin n → ℝ × ℝ) : Prop := ∃ b l, Leads x b l ∧ (x l).2 < h ∧ (y l).2 < h

/-- All places and targets of followers are at least `κ + 1` above `h`. -/
def Deep (κ : ℕ) (h : ℝ) (x y : Fin n → ℝ × ℝ) : Prop :=
  ∀ g, Inner n (x g).1 → h + κ + 1 ≤ (x g).2 ∧ h + κ + 1 ≤ (y g).2

/-- The way from `u` to `v` does not cross the middle base. -/
def Side (b u v : ℝ) : Prop := b = 0 → 0 ≤ u * v

/-- **What a leader does before the first complete break.**  `S` stands for the history of a leader on its way out. -/
inductive Fine (κ : ℕ) (S : Prop) (x y : Fin n → ℝ × ℝ) (b : ℝ) (l : Fin n) : Prop
  /-- It waits at `2/5`, or goes down to the other leader that waits. -/
  | wait (h : offs b (x l).1 = 2 / 5) (h1 : (y l).1 = (x l).1) (h2 : (y l).2 ≤ (x l).2)
      (h3 : Idle x y ∨ Over ((y l).2 - 1 / 10) x y) (h4 : y l = x l ∨ Under (y l).2 x y)
  /-- It goes down at `2/5` to a height above the other leader. -/
  | down (h : offs b (x l).1 = 2 / 5) (h1 : (y l).1 = (x l).1) (h2 : (y l).2 ≤ (x l).2) (h3 : Below (y l).2 x y)
  /-- It is at `2/5`, waiting or on its way out, and a follower is low. -/
  | out (h : offs b (x l).1 = 2 / 5) (hs : Side b (x l).1 (y l).1) (h1 : 2 / 5 ≤ offs b (y l).1) (h2 : (y l).2 = (x l).2)
      (h3 : Low (x l).2 x y)
  /-- It is at `2/5` and called home, and the other leader is lower. -/
  | home (h : offs b (x l).1 = 2 / 5) (hs : Side b (x l).1 (y l).1) (h1 : offs b (y l).1 < 2 / 5) (h3 : Below (x l).2 x y)
  /-- It is at `2/5`, waiting or on its way out, and the other leader is lower. -/
  | above (h : offs b (x l).1 = 2 / 5) (hs : Side b (x l).1 (y l).1) (h1 : 2 / 5 ≤ offs b (y l).1) (h2 : (y l).2 = (x l).2)
      (h3 : Below (x l).2 x y)
  /-- Its way is inside `2/5`. -/
  | near (h : offs b (x l).1 < 2 / 5) (h1 : offs b (y l).1 < 2 / 5)
  /-- Its way is outside `2/5`. -/
  | far (h : 2 / 5 < offs b (x l).1) (hs : Side b (x l).1 (y l).1) (h1 : 2 / 5 < offs b (y l).1)
  /-- It is on its way out, has not reached `2/5`, and a follower is low. -/
  | way (h : offs b (x l).1 < 2 / 5) (hs : Side b (x l).1 (y l).1) (h1 : 2 / 5 ≤ offs b (y l).1) (h2 : (y l).2 = (x l).2)
      (h3 : S) (h4 : Low (x l).2 x y)
  /-- It goes sideways to `2/5`, deep below all followers. -/
  | deep (h : offs b (x l).1 ≠ 2 / 5) (hs : Side b (x l).1 (y l).1) (h1 : offs b (y l).1 = 2 / 5) (h2 : (y l).2 = (x l).2)
      (h3 : Deep κ (x l).2 x y)

/-- The targets of the followers are at most `κ + 1/2` below and `1/2` above their places. -/
def Range (κ : ℕ) (x y : Fin n → ℝ × ℝ) : Prop :=
  ∀ g, Inner n (x g).1 → (x g).2 - κ - 1 / 2 ≤ (y g).2 ∧ (y g).2 ≤ (x g).2 + 1 / 2

theorem side_self (b u : ℝ) : Side b u u := fun _ => mul_self_nonneg u

theorem side_left {u v : ℝ} (hs : Side b u v) (h0 : 0 ≤ β) (h1 : β ≤ 1) : Side b (u + β * (v - u)) v := fun h => by
  have := hs h
  nlinarith [mul_nonneg (sub_nonneg.2 h1) this, mul_nonneg h0 (mul_self_nonneg v)]

theorem side_right {u v : ℝ} (hs : Side b u v) (h0 : 0 ≤ β) (h1 : β ≤ 1) : Side b u (u + β * (v - u)) := fun h => by
  have := hs h
  nlinarith [mul_nonneg h0 this, mul_nonneg (sub_nonneg.2 h1) (mul_self_nonneg u)]

theorem offs_lt {u v r : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (hu : offs b u < r) (hv : offs b v < r) :
    offs b (u + β * (v - u)) < r := by
  unfold offs at hu hv ⊢
  split_ifs at hu hv ⊢ with hb
  · rw [abs_lt] at hu hv ⊢
    exact ⟨lt_mix h0 h1 hu.1 hv.1, mix_lt h0 h1 hu.2 hv.2⟩
  · have := mix_lt h0 h1 hu hv
    calc _ = Real.sign b * (u - b) + β * (Real.sign b * (v - b) - Real.sign b * (u - b)) := by ring
      _ < r := this

/-- **A complete break in such a state is not transient.** -/
theorem fine_rest (hn : 5 ≤ n) (hc : Cells x e) (hf : ∀ b l, Leads x b l → ∃ S, Fine κ S x y b l)
    (hW : WaitAt n (Finset.univ.image x) h) : Rest (h - 1 / 10) x y := by
  obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW
  have h1' : ∀ b l, Leads x b l → offs b (x l).1 = 2 / 5 ∧ (x l).2 = h := fun b l hl =>
    ⟨(h1 b l hl).1, by linarith [(h1 b l hl).2]⟩
  have key : ∀ b l, Leads x b l → y l = x l ∧ (Idle x y ∨ Over (h - 1 / 10) x y) := by
    intro b l hl
    obtain ⟨ho, hh⟩ := h1' b l hl
    have nb : ∀ {c}, c ≤ h → ¬ Below c x y := by
      rintro c hc ⟨b', l', hl', a, -⟩
      linarith [(h1' b' l' hl').2]
    obtain ⟨S, hF⟩ := hf b l hl
    cases hF with
    | wait _ a1 a2 a3 a4 =>
      have he : y l = x l := by
        rcases a4 with a4 | ⟨b', l', hl', a, -⟩
        · exact a4
        · exact Prod.ext a1 (by linarith [(h1' b' l' hl').2])
      rw [he, hh] at a3
      exact ⟨he, a3⟩
    | down _ a1 a2 a3 => exact absurd a3 (nb (by linarith))
    | out _ _ _ _ a3 =>
      obtain ⟨g, hg, a, -⟩ := a3
      linarith [h2 g hg]
    | home _ _ _ a3 => exact absurd a3 (nb hh.le)
    | above _ _ _ _ a3 => exact absurd a3 (nb hh.le)
    | near a => linarith
    | far a => linarith
    | way a => linarith
    | deep a => exact absurd ho a
  obtain ⟨b₀, l₀, hl₀⟩ := Settle.lead_ex hn hc
  refine ⟨fun b l hl => ?_, ⟨b₀, l₀, hl₀, by linarith [(h1' _ _ hl₀).2]⟩, fun f hi => ?_⟩
  · obtain ⟨ho, hh⟩ := h1' b l hl
    rw [(key b l hl).1]
    exact ⟨ho, rfl, by linarith, le_rfl⟩
  · have a := h2 f hi
    rcases (key _ _ hl₀).2 with h3 | h3
    · rw [h3.1 f hi]; exact ⟨by linarith, by linarith, id⟩
    · obtain ⟨p, q⟩ := h3 f hi; exact ⟨p.le, q.le, fun h => absurd h p.ne'⟩

/-! ### A move -/

/-- Robot `i` advances towards its target; the targets stay. -/
structure Move (x y x' : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (i : Fin n) (β : ℝ) : Prop where
  n5 : 5 ≤ n
  cell : Cells x e
  cell' : Cells x' e
  b0 : 0 ≤ β
  b1 : β ≤ 1
  own : x' i = partWay (x i) (y i) β
  rest : ∀ j, j ≠ i → x' j = x j

namespace Move

variable (M : Move x y x' e i β)
include M

theorem inner {g : Fin n} (h : Inner n (x' g).1) : Inner n (x g).1 := Settle.same_inner M.n5 M.cell' M.cell h
theorem inner' {g : Fin n} (h : Inner n (x g).1) : Inner n (x' g).1 := Settle.same_inner M.n5 M.cell M.cell' h
theorem lead (h : Leads x' b l) : Leads x b l := Settle.same_lead M.n5 M.cell' M.cell h
theorem lead' (h : Leads x b l) : Leads x' b l := Settle.same_lead M.n5 M.cell M.cell' h

theorem lt {j : Fin n} {c : ℝ} (h : (x j).2 < c) (h' : (y j).2 < c) : (x' j).2 < c := by
  by_cases hj : j = i
  · subst hj; rw [M.own]; exact mix_lt M.b0 M.b1 h h'
  · rw [M.rest j hj]; exact h

theorem le {j : Fin n} {c : ℝ} (h : (x j).2 ≤ c) (h' : (y j).2 ≤ c) : (x' j).2 ≤ c := by
  by_cases hj : j = i
  · subst hj; rw [M.own]; exact mix_le M.b0 M.b1 h h'
  · rw [M.rest j hj]; exact h

theorem gt {j : Fin n} {c : ℝ} (h : c < (x j).2) (h' : c < (y j).2) : c < (x' j).2 := by
  by_cases hj : j = i
  · subst hj; rw [M.own]; exact lt_mix M.b0 M.b1 h h'
  · rw [M.rest j hj]; exact h

theorem ge {j : Fin n} {c : ℝ} (h : c ≤ (x j).2) (h' : c ≤ (y j).2) : c ≤ (x' j).2 := by
  by_cases hj : j = i
  · subst hj; rw [M.own]; exact le_mix M.b0 M.b1 h h'
  · rw [M.rest j hj]; exact h

theorem eq {j : Fin n} (h : y j = x j) : x' j = x j := by
  by_cases hj : j = i
  · subst hj; rw [M.own, h]; unfold partWay; simp only [sub_self, mul_zero, add_zero]
  · exact M.rest j hj

theorem low {c : ℝ} : Low c x y → Low c x' y
  | ⟨g, h, a, a'⟩ => ⟨g, M.inner' h, M.lt a a', a'⟩
theorem overs {c : ℝ} (h : Over c x y) : Over c x' y := fun g hg =>
  have a := h g (M.inner hg); ⟨M.gt a.1 a.2, a.2⟩
theorem idle (h : Idle x y) : Idle x' y :=
  ⟨fun g hg => by rw [M.eq (h.1 g (M.inner hg))]; exact h.1 g (M.inner hg), fun _ _ hl => M.ge (h.2 _ _ (M.lead hl)) le_rfl⟩
theorem under {c : ℝ} : Under c x y → Under c x' y
  | ⟨b, l, h, a, a'⟩ => ⟨b, l, M.lead' h, M.le a a', a'⟩
theorem below {c : ℝ} : Below c x y → Below c x' y
  | ⟨b, l, h, a, a'⟩ => ⟨b, l, M.lead' h, M.lt a a', a'⟩
theorem deep {c : ℝ} (h : Deep κ c x y) : Deep κ c x' y := fun g hg =>
  have a := h g (M.inner hg); ⟨M.ge a.1 a.2, a.2⟩

theorem range (h : Range κ x y) : Range κ x' y := fun g hg => by
  obtain ⟨a, a'⟩ := h g (M.inner hg)
  by_cases hj : g = i
  · subst hj
    have e2 : (x' g).2 = (x g).2 + β * ((y g).2 - (x g).2) := by rw [M.own]; rfl
    have h0 := M.b0
    have h1 := M.b1
    have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    rw [e2]
    constructor <;> nlinarith
  · rw [M.rest g hj]; exact ⟨a, a'⟩

/-- **A move keeps the invariant** of every leader.  `hS`: a leader on its way out keeps its history. -/
theorem fine (hF : Fine κ S x y b l) (hS : S → (x' l).2 = (x l).2 → offs b (x' l).1 < 2 / 5 → S') :
    Fine κ S' x' y b l := by
  by_cases hli : l = i
  swap
  · have ex := M.rest l hli
    cases hF with
    | wait a a1 a2 a3 a4 =>
      exact .wait (by rw [ex]; exact a) (by rw [ex]; exact a1) (by rw [ex]; exact a2) (a3.imp M.idle M.overs)
        (by rw [ex]; exact a4.imp id M.under)
    | down a a1 a2 a3 => exact .down (by rw [ex]; exact a) (by rw [ex]; exact a1) (by rw [ex]; exact a2) (M.below a3)
    | out a s a1 a2 a3 =>
      exact .out (by rw [ex]; exact a) (by rw [ex]; exact s) a1 (by rw [ex]; exact a2) (by rw [ex]; exact M.low a3)
    | home a s a1 a3 => exact .home (by rw [ex]; exact a) (by rw [ex]; exact s) a1 (by rw [ex]; exact M.below a3)
    | above a s a1 a2 a3 =>
      exact .above (by rw [ex]; exact a) (by rw [ex]; exact s) a1 (by rw [ex]; exact a2) (by rw [ex]; exact M.below a3)
    | near a a1 => exact .near (by rw [ex]; exact a) a1
    | far a s a1 => exact .far (by rw [ex]; exact a) (by rw [ex]; exact s) a1
    | way a s a1 a2 a3 a4 =>
      exact .way (by rw [ex]; exact a) (by rw [ex]; exact s) a1 (by rw [ex]; exact a2)
        (hS a3 (by rw [ex]) (by rw [ex]; exact a)) (by rw [ex]; exact M.low a4)
    | deep a s a1 a2 a3 =>
      exact .deep (by rw [ex]; exact a) (by rw [ex]; exact s) a1 (by rw [ex]; exact a2) (by rw [ex]; exact M.deep a3)
  subst hli
  have h0 := M.b0
  have h1 := M.b1
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [M.own]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [M.own]; rfl
  have mix : Side b (x l).1 (y l).1 → offs b (x' l).1 = offs b (x l).1 + β * (offs b (y l).1 - offs b (x l).1) :=
    fun hs => by rw [e1]; exact SevenOver.offs_mix hs h0 h1
  have side : Side b (x l).1 (y l).1 → Side b (x' l).1 (y l).1 := fun hs => by rw [e1]; exact side_left hs h0 h1
  have flat : (y l).2 = (x l).2 → (x' l).2 = (x l).2 := fun h => by rw [e2, h]; ring
  cases hF with
  | wait a a1 a2 a3 a4 =>
    have ex : (x' l).1 = (x l).1 := by rw [e1, a1]; ring
    refine .wait (by rw [ex]; exact a) (by rw [ex]; exact a1) (M.ge a2 le_rfl) (a3.imp M.idle M.overs) ?_
    exact a4.imp (fun h => by rw [M.eq h]; exact h) M.under
  | down a a1 a2 a3 =>
    have ex : (x' l).1 = (x l).1 := by rw [e1, a1]; ring
    exact .down (by rw [ex]; exact a) (by rw [ex]; exact a1) (M.ge a2 le_rfl) (M.below a3)
  | out a s a1 a2 a3 =>
    have ho := mix s
    rw [a] at ho
    have fl := flat a2
    rcases (show 2 / 5 ≤ offs b (x' l).1 by rw [ho]; nlinarith).eq_or_lt with h | h
    · exact .out h.symm (side s) a1 (a2.trans fl.symm) (by rw [fl]; exact M.low a3)
    · exact .far h (side s) (by by_contra hno; have : offs b (y l).1 = 2 / 5 := by linarith
                                rw [this] at ho; linarith)
  | home a s a1 a3 =>
    have ho := mix s
    rw [a] at ho
    rcases h0.eq_or_lt with h | h
    · have ex : x' l = x l := by rw [M.own, ← h]; unfold partWay; simp only [zero_mul, add_zero]
      exact .home (by rw [ex]; exact a) (side s) a1 (by rw [ex]; exact M.below a3)
    · exact .near (by rw [ho]; nlinarith) a1
  | above a s a1 a2 a3 =>
    have ho := mix s
    rw [a] at ho
    have fl := flat a2
    rcases (show 2 / 5 ≤ offs b (x' l).1 by rw [ho]; nlinarith).eq_or_lt with h | h
    · exact .above h.symm (side s) a1 (a2.trans fl.symm) (by rw [fl]; exact M.below a3)
    · exact .far h (side s) (by by_contra hno; have : offs b (y l).1 = 2 / 5 := by linarith
                                rw [this] at ho; linarith)
  | near a a1 => exact .near (by rw [e1]; exact offs_lt h0 h1 a a1) a1
  | far a s a1 => exact .far (by rw [mix s]; exact lt_mix h0 h1 a a1) (side s) a1
  | way a s a1 a2 a3 a4 =>
    have fl := flat a2
    have lo : Low (x' l).2 x' y := by
      rw [fl]; exact M.low a4
    rcases lt_trichotomy (offs b (x' l).1) (2 / 5) with h | h | h
    · exact .way h (side s) a1 (a2.trans fl.symm) (hS a3 fl h) lo
    · exact .out h (side s) a1 (a2.trans fl.symm) lo
    · refine .far h (side s) (lt_of_not_ge fun hno => ?_)
      rw [mix s] at h
      have := mix_le h0 h1 a.le hno
      linarith
  | deep a s a1 a2 a3 =>
    have fl := flat a2
    by_cases h : offs b (x' l).1 = 2 / 5
    · have hb : β = 1 := by
        have ho := mix s
        rw [h, a1] at ho
        have : (1 - β) * (2 / 5 - offs b (x l).1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact absurd (by linarith) a
      have ex : y l = x' l := by rw [M.own, hb]; unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
      refine .wait h (by rw [ex]) (by rw [ex]) (.inr fun g hg => ?_) (.inl ex)
      have k := M.deep a3 g hg
      have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
      rw [a2]
      constructor <;> linarith [k.1, k.2]
    · exact .deep h (side s) a1 (a2.trans fl.symm) (by rw [fl]; exact M.deep a3)

end Move

/-! ### A *Look* -/

/-- Robot `i`, at its target, looks. -/
structure Turn (col : Fin n → Fin m) (x y y' : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (i : Fin n) : Prop where
  n5 : 5 ≤ n
  cell : Cells x e
  idle : y i = x i
  rest : ∀ j, j ≠ i → y' j = y j
  sees : Sees col x i (y' i)
  first : ¬ ∃ h, WaitAt n (Finset.univ.image x) h

namespace Turn

variable (T : Turn col x y y' e i)
include T

theorem range (h : Range (palette col).card x y) : Range (palette col).card x y' := fun g hg => by
  by_cases hj : g = i
  · subst hj
    have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    rcases foll_look hg T.sees T.first with h | ⟨-, h, -⟩
    · rw [h]; constructor <;> linarith
    · exact h
  · rw [T.rest g hj]; exact h g hg

theorem same (h : y' i = x i) : y' = y := funext fun j => by
  by_cases hj : j = i
  · subst hj; rw [h, T.idle]
  · exact T.rest j hj

/-- **A *Look* of a follower keeps the invariant** of every leader.  `hL`: if all leaders are exactly on their base columns,
a follower stays low while a leader is on its way out. -/
theorem fine_foll (hi : Inner n (x i).1) (hl : Leads x b l) (hF : Fine (palette col).card S x y b l)
    (hS : S → y' l = y l → S') (hL : (∀ b' j, Leads x b' j → (x j).1 = b') → S' → 2 / 5 ≤ offs b (y' l).1 →
      (y' l).2 = (x l).2 → Low (x l).2 x y') : Fine (palette col).card S' x y' b l := by
  have hli : l ≠ i := fun h => inner_not_lead (h ▸ hi) hl
  have ey := T.rest l hli
  have mono : ∀ {y₁}, y₁ = y → Fine (palette col).card S' x y₁ b l := by
    rintro y₁ rfl
    cases hF with
    | wait a a1 a2 a3 a4 => exact .wait a a1 a2 a3 a4
    | down a a1 a2 a3 => exact .down a a1 a2 a3
    | out a s a1 a2 a3 => exact .out a s a1 a2 a3
    | home a s a1 a3 => exact .home a s a1 a3
    | above a s a1 a2 a3 => exact .above a s a1 a2 a3
    | near a a1 => exact .near a a1
    | far a s a1 => exact .far a s a1
    | way a s a1 a2 a3 a4 => exact .way a s a1 a2 (hS a3 ey) a4
    | deep a s a1 a2 a3 => exact .deep a s a1 a2 a3
  rcases foll_look hi T.sees T.first with h | ⟨h1, -, h3, -⟩
  · exact mono (T.same h)
  have near : offs b (x l).1 < 1 / 3 := (offs_le b _).trans_lt (h1 b l hl).1
  cases hF with
  | wait a | down a | out a | home a | above a | far a => linarith
  | near a a1 => exact .near a (by rw [ey]; exact a1)
  | way a s a1 a2 a3 a4 =>
    refine .way a (by rw [ey]; exact s) (by rw [ey]; exact a1) (by rw [ey]; exact a2) (hS a3 ey) ?_
    by_cases hb : ∀ b' j, Leads x b' j → (x j).1 = b'
    · exact hL hb (hS a3 ey) (by rw [ey]; exact a1) (by rw [ey]; exact a2)
    · push Not at hb
      obtain ⟨g, hg, k1, k2⟩ := a4
      refine ⟨g, hg, k1, ?_⟩
      by_cases hj : g = i
      · subst hj; exact (h3 hb).trans_lt k1
      · rw [T.rest g hj]; exact k2
  | deep a s a1 a2 a3 => linarith [(h1 b l hl).2 i hi, (a3 i hi).1]

/-- While a leader is at `2/5`, no *Look* gives a leader a higher target. -/
theorem not_up {b₀ : ℝ} {l₀ : Fin n} (hi : Leads x b i) (h₀ : Leads x b₀ l₀) (ho : offs b₀ (x l₀).1 = 2 / 5) :
    (y' i).2 ≤ (x i).2 := by
  rcases lead_look T.n5 T.cell hi T.sees T.first with ⟨H, -, h2, s, s0, s1, -, h4⟩ | ⟨h1, -⟩ |
    ⟨w, -, -, t, β, b0, b1, hz, -, hG⟩
  · obtain ⟨⟨p, -⟩, q⟩ := h2 b i hi
    rw [h4, q]; nlinarith
  · have := (offs_le b₀ _).trans_lt (h1 b₀ l₀ h₀)
    linarith
  · have ht : t.2 ≤ (x i).2 := by
      rcases hG with ⟨-, ⟨_, l, -, -, -, h, -, rfl⟩ | rfl | ⟨-, -, h⟩⟩ | ⟨-, ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, h⟩⟩
      · exact h.le
      · exact le_rfl
      · exact h.le
      · exact h.le
      · exact h.le
      · exact h
    rw [hz]
    exact mix_le b0 b1 le_rfl ht

/-- **A *Look* of a leader keeps the invariant of the other leader.** -/
theorem fine_other {b₁ : ℝ} (hi : Leads x b₁ i) (hl : Leads x b l) (hli : l ≠ i) (hF : Fine κ S x y b l)
    (hS : S → y' l = y l → S') : Fine κ S' x y' b l := by
  have ey := T.rest l hli
  have fo : ∀ g, Inner n (x g).1 → y' g = y g := fun g hg => T.rest g fun h => inner_not_lead (h ▸ hg) hi
  have low : ∀ {c}, Low c x y → Low c x y' := fun ⟨g, hg, k⟩ => ⟨g, hg, by rw [fo g hg]; exact k⟩
  have up : offs b (x l).1 = 2 / 5 → (y' i).2 ≤ (x i).2 := T.not_up hi hl
  have below : ∀ {c}, offs b (x l).1 = 2 / 5 → Below c x y → Below c x y' := fun ho ⟨b', j, hj, k, k'⟩ => by
    refine ⟨b', j, hj, k, ?_⟩
    by_cases hji : j = i
    · subst hji; exact (up ho).trans_lt k
    · rw [T.rest j hji]; exact k'
  cases hF with
  | wait a a1 a2 a3 a4 =>
    refine .wait a (by rw [ey]; exact a1) (by rw [ey]; exact a2) ?_ ?_
    · rw [ey]
      refine a3.imp (fun h => ⟨fun g hg => by rw [fo g hg]; exact h.1 g hg, fun b' j hj => ?_⟩) fun h g hg => ?_
      · by_cases hji : j = i
        · subst hji; exact up a
        · rw [T.rest j hji]; exact h.2 b' j hj
      · rw [fo g hg]; exact h g hg
    · rw [ey]
      refine a4.imp id fun ⟨b', j, hj, k, k'⟩ => ⟨b', j, hj, k, ?_⟩
      by_cases hji : j = i
      · subst hji; exact (up a).trans k
      · rw [T.rest j hji]; exact k'
  | down a a1 a2 a3 => exact .down a (by rw [ey]; exact a1) (by rw [ey]; exact a2) (by rw [ey]; exact below a a3)
  | out a s a1 a2 a3 => exact .out a (by rw [ey]; exact s) (by rw [ey]; exact a1) (by rw [ey]; exact a2) (low a3)
  | home a s a1 a3 => exact .home a (by rw [ey]; exact s) (by rw [ey]; exact a1) (below a a3)
  | above a s a1 a2 a3 => exact .above a (by rw [ey]; exact s) (by rw [ey]; exact a1) (by rw [ey]; exact a2) (below a a3)
  | near a a1 => exact .near a (by rw [ey]; exact a1)
  | far a s a1 => exact .far a (by rw [ey]; exact s) (by rw [ey]; exact a1)
  | way a s a1 a2 a3 a4 =>
    exact .way a (by rw [ey]; exact s) (by rw [ey]; exact a1) (by rw [ey]; exact a2) (hS a3 ey) (low a4)
  | deep a s a1 a2 a3 =>
    exact .deep a (by rw [ey]; exact s) (by rw [ey]; exact a1) (by rw [ey]; exact a2)
      fun g hg => by rw [fo g hg]; exact a3 g hg

/-- There are at most two leaders. -/
theorem third {b' b'' : ℝ} {j k : Fin n} (hi : Leads x b i) (hj : Leads x b' j) (hk : Leads x b'' k) (hne : b' ≠ b) :
    k = i ∨ k = j := by
  have : b'' = b ∨ b'' = b' := by
    by_cases ho : Odd n
    · exact .inl (((base_odd ho).1 hk.1).trans ((base_odd ho).1 hi.1).symm)
    · rcases (base_even ho).1 hi.1 with h1 | h1 <;> rcases (base_even ho).1 hj.1 with h2 | h2 <;>
        rcases (base_even ho).1 hk.1 with h3 | h3 <;> first
          | exact .inl (h3.trans h1.symm) | exact .inr (h3.trans h2.symm) | exact absurd (h2.trans h1.symm) hne
  rcases this with rfl | rfl
  · exact .inl (SevenSpan.lead_one T.n5 T.cell hk hi)
  · exact .inr (SevenSpan.lead_one T.n5 T.cell hk hj)

/-- **A *Look* of a leader keeps its own invariant.**  `hS`: a leader that looks with a follower more than `3/4` below and
goes out begins its history. -/
theorem fine_own (hi : Leads x b i) (hF : ∀ b l, Leads x b l → ∃ S, Fine (palette col).card S x y b l)
    (hR : Range (palette col).card x y)
    (hS : offs b (x i).1 < 2 / 5 → (∃ g, Inner n (x g).1 ∧ (x g).2 < (x i).2 - 3 / 4) → S') :
    Fine (palette col).card S' x y' b i := by
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have fo : ∀ g, Inner n (x g).1 → y' g = y g := fun g hg => T.rest g fun h => inner_not_lead (h ▸ hg) hi
  have low : ∀ {c}, Low c x y → Low c x y' := fun ⟨g, hg, k⟩ => ⟨g, hg, by rw [fo g hg]; exact k⟩
  -- a lower leader is another one
  have below : Below (x i).2 x y → Below (x i).2 x y' := fun ⟨b', j, hj, k, k'⟩ =>
    ⟨b', j, hj, k, by rw [T.rest j (fun h => by subst h; exact lt_irrefl _ k)]; exact k'⟩
  -- the state of the leader at `2/5` before its *Look*
  have old : offs b (x i).1 = 2 / 5 → Idle x y ∨ Over ((x i).2 - 1 / 10) x y ∨ Low (x i).2 x y ∨ Below (x i).2 x y := by
    intro ho
    obtain ⟨S, hF⟩ := hF b i hi
    cases hF with
    | wait a a1 a2 a3 a4 =>
      rw [T.idle] at a3
      rcases a3 with a3 | a3
      · exact .inl a3
      · exact .inr (.inl a3)
    | down a a1 a2 a3 => rw [T.idle] at a3; exact .inr (.inr (.inr a3))
    | out a s a1 a2 a3 => exact .inr (.inr (.inl a3))
    | home a s a1 a3 => exact .inr (.inr (.inr a3))
    | above a s a1 a2 a3 => exact .inr (.inr (.inr a3))
    | near a => linarith
    | far a => linarith
    | way a => linarith
    | deep a => exact absurd ho a
  rcases lead_look T.n5 T.cell hi T.sees T.first with ⟨H, h1, h2, s, s0, s1, h3, h4⟩ | ⟨h1, h2⟩ |
    ⟨w, ⟨g, hg, hgw⟩, hw, t, β, b0, b1, hz, hs, hG⟩
  · -- a homecoming
    obtain ⟨⟨p, p'⟩, q⟩ := h2 b i hi
    have ho : offs b (y' i).1 = s * offs b (x i).1 := by rw [h3, SevenSpan.offs_scale s0]
    have hsd : Side b (x i).1 (y' i).1 := fun h0 => by
      rw [h3, h0]; nlinarith [mul_nonneg s0 (mul_self_nonneg (x i).1)]
    rcases p'.lt_or_eq with p' | p'
    · exact .near p' (by rw [ho]; nlinarith)
    have hB : Below (x i).2 x y := by
      rcases old p' with a | a | ⟨g, hg, a, -⟩ | a
      · -- not all leaders are at `2/5`
        by_contra hno
        refine T.first ⟨H + 1 / 10, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2 ⟨fun b' j hj => ?_, fun j hj => ?_⟩⟩
        · obtain ⟨⟨-, r⟩, r'⟩ := h2 b' j hj
          have r1 : offs b' (x j).1 = 2 / 5 := by
            by_contra hr
            have hr := lt_of_le_of_ne r hr
            have k : (x j).2 < (x i).2 := by rw [q, r', p']; linarith
            exact hno ⟨b', j, hj, k, (a.2 b' j hj).trans_lt k⟩
          rw [r1] at r'
          exact ⟨r1, by linarith⟩
        · rw [h1 j hj]; linarith
      · obtain ⟨g, hg⟩ := SevenSpan.inner_ex T.n5 T.cell
        have := (a g hg).1
        rw [h1 g hg, q, p'] at this
        linarith
      · rw [h1 g hg, q, p'] at a; linarith
      · exact a
    rcases s1.lt_or_eq with s1 | s1
    · exact .home p' hsd (by rw [ho, p']; linarith) (below hB)
    · exact .above p' hsd (by rw [ho, p', s1]; linarith) (by rw [h4, q, s1]; ring) (below hB)
  · -- a sound view
    exact .near ((offs_le b _).trans_lt (by have := h1 b i hi; unfold Near at this; linarith)) ((offs_le b _).trans_lt (by linarith))
  -- the break
  have e1 : (y' i).1 = (x i).1 + β * (t.1 - (x i).1) := by rw [hz]; rfl
  have e2 : (y' i).2 = (x i).2 + β * (t.2 - (x i).2) := by rw [hz]; rfl
  have hsd : Side b (x i).1 (y' i).1 := by rw [e1]; exact side_right hs b0 b1
  have ho : offs b (y' i).1 = offs b (x i).1 + β * (offs b t.1 - offs b (x i).1) := by
    rw [e1]; exact SevenOver.offs_mix hs b0 b1
  have flat : t.2 = (x i).2 → (y' i).2 = (x i).2 := fun h => by rw [e2, h]; ring
  rcases hG with ⟨h, ⟨b', j, hne, hj, hoj, k1, k2, rfl⟩ | rfl | ⟨k1, k2, k3⟩⟩ |
    ⟨h, ⟨k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ | ⟨k1, k2⟩⟩
  · -- down to the other leader
    have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ k1
    have ex : (y' i).1 = (x i).1 := by rw [e1]; simp only; ring
    simp only at e2
    have v0 : (x j).2 ≤ (y' i).2 := by rw [e2]; nlinarith
    have v1 : (y' i).2 ≤ (x i).2 := by rw [e2]; nlinarith
    have hoth : (y j).2 ≤ (x j).2 ∧ (Idle x y ∨ Over ((x j).2 - 1 / 10) x y) := by
      have nb : ∀ {c}, c ≤ (x j).2 → ¬ Below c x y := by
        rintro c hc ⟨b'', k, hk, r, -⟩
        rcases T.third hi hj hk hne with rfl | rfl <;> linarith
      obtain ⟨S, hF⟩ := hF b' j hj
      cases hF with
      | wait a a1 a2 a3 a4 =>
        refine ⟨a2, ?_⟩
        have : y j = x j := by
          rcases a4 with a4 | ⟨b'', k, hk, r, -⟩
          · exact a4
          · rcases T.third hi hj hk hne with rfl | rfl
            · linarith
            · exact Prod.ext a1 (le_antisymm a2 r)
        rwa [this] at a3
      | down a a1 a2 a3 => exact absurd a3 (nb a2)
      | out a s a1 a2 a3 =>
        obtain ⟨g', hg', r, -⟩ := a3
        linarith [hw g' hg']
      | home a s a1 a3 => exact absurd a3 (nb le_rfl)
      | above a s a1 a2 a3 => exact absurd a3 (nb le_rfl)
      | near a => linarith
      | far a => linarith
      | way a => linarith
      | deep a => exact absurd hoj a
    obtain ⟨r1, r2⟩ := hoth
    rcases v0.eq_or_lt with v0 | v0
    · refine .wait h ex v1 ?_ (.inr ⟨b', j, hj, v0.le, by rw [T.rest j hji, ← v0]; exact r1⟩)
      rw [← v0]
      refine r2.imp (fun h => ⟨fun g hg => by rw [fo g hg]; exact h.1 g hg, fun b'' k hk => ?_⟩)
        fun h g hg => by rw [fo g hg]; exact h g hg
      by_cases hki : k = i
      · subst hki; exact v1
      · rw [T.rest k hki]; exact h.2 b'' k hk
    · exact .down h ex v1 ⟨b', j, hj, v0, by rw [T.rest j hji]; linarith⟩
  · -- it stays
    have hy : y' = y := T.same (by rw [hz]; unfold partWay; simp only [sub_self, mul_zero, add_zero])
    obtain ⟨S, hF⟩ := hF b i hi
    rw [hy]
    cases hF with
    | wait a a1 a2 a3 a4 => exact .wait a a1 a2 a3 a4
    | down a a1 a2 a3 => exact .down a a1 a2 a3
    | out a s a1 a2 a3 => exact .out a s a1 a2 a3
    | home a s a1 a3 => exact .home a s a1 a3
    | above a s a1 a2 a3 => exact .above a s a1 a2 a3
    | near a => linarith
    | far a => linarith
    | way a => linarith
    | deep a => exact absurd h a
  · -- out from `2/5`
    have ho' : 2 / 5 ≤ offs b (y' i).1 := by rw [ho, h, k2]; nlinarith
    have hf := flat k3
    rcases old h with a | a | a | a
    · refine .out h hsd ho' hf ⟨g, hg, by linarith, ?_⟩
      rw [fo g hg, a.1 g hg]; linarith
    · linarith [(a g hg).1]
    · exact .out h hsd ho' hf (low a)
    · exact .above h hsd ho' hf (below a)
  · -- sideways, deep below all followers
    have hf := flat k3
    rw [k2] at ho
    by_cases h' : offs b (y' i).1 = 2 / 5
    · refine .deep h hsd h' hf fun g hg => ?_
      rw [fo g hg]
      have := hw g hg
      have := (hR g hg).1
      constructor <;> linarith
    · have hb : β < 1 := lt_of_le_of_ne b1 fun hb => h' (by rw [ho, hb]; ring)
      rcases lt_or_gt_of_ne h with h | h
      · exact .near h (by rw [ho]; nlinarith)
      · exact .far h hsd (by rw [ho]; nlinarith)
  · -- out from inside `2/5`
    have hf := flat k3
    by_cases h' : offs b (y' i).1 < 2 / 5
    · exact .near k0 h'
    · refine .way k0 hsd (not_lt.1 h') hf (hS k0 ⟨g, hg, by linarith⟩) ⟨g, hg, by linarith, ?_⟩
      rw [fo g hg]
      linarith [(hR g hg).2]
  · -- straight down
    have ex : (y' i).1 = (x i).1 := by rw [e1, k1]; ring
    rcases lt_or_gt_of_ne h with h | h
    · exact .near h (by rw [ex]; exact h)
    · exact .far h hsd (by rw [ex]; exact h)

end Turn

end states

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- `SevenSpan.run_units` with the sides `σ = ±1` of a *Look*. -/
theorem run_sees (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) :
    (plc r α c (t + 1) = plc r α c t ∧ tgt r α c (t + 1) = tgt r α c t) ∨
    (∃ i β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧
      (∀ j, j ≠ i → plc r α c (t + 1) j = plc r α c t j) ∧ tgt r α c (t + 1) = tgt r α c t) ∨
    ∃ i, tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) = plc r α c t ∧
      (∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j) ∧ Sees w.1.col (plc r α c t) i (tgt r α c (t + 1) i) := by
  have hx := hFr.inj hn
  obtain ⟨hα, e, he⟩ := id hFr
  rcases (run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))).1 with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, -, hσ, b0, b1, hz, -, hD⟩
  · exact .inl ⟨by unfold plc; rw [hp], by unfold tgt; rw [hg]⟩
  · obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
    refine .inr (.inl ⟨i, β, b0, b1, ?_, fun j hj => ?_, by unfold tgt; rw [hg]⟩)
    · unfold plc tgt shape
      rw [hp, Function.update_self]
      exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
    · unfold plc shape; rw [hp, Function.update_of_ne hj]
  · obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hFr (fun i => (he i).1) hv hσ hD
    refine .inr (.inr ⟨i, by unfold plc tgt shape; rw [hi], by unfold plc; rw [hp], fun j hj => ?_,
      Q, σ, β, s, hσ, hQ, hs, b0, b1, ?_⟩)
    · unfold tgt shape; rw [hg, Function.update_of_ne hj]
    · have e1 : tgt r α c (t + 1) i = partWay (plc r α c t i) (spot w.1.n α c 0 D) β := by
        unfold plc tgt shape
        rw [hg, Function.update_self]
        exact shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz
      rw [e1, ← eD]
      congr 1
      unfold plc shape spot
      refine Prod.ext rfl ?_
      simp only; ring

/-- **The history of a leader on its way out**: at an earlier time `s` it looked from inside `2/5` with a follower more
than `3/4` below; since then it has the same target, is at the same height, and has not reached `2/5`. -/
def Since (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ s < t, tgt r α c s l = plc r α c s l ∧ offs b (plc r α c s l).1 < 2 / 5 ∧
    (∃ g, Inner w.1.n (plc r α c s g).1 ∧ (plc r α c s g).2 < (plc r α c s l).2 - 3 / 4) ∧
    ∀ u, s < u → u ≤ t → tgt r α c u l = tgt r α c t l ∧ (plc r α c u l).2 = (plc r α c s l).2 ∧
      offs b (plc r α c u l).1 < 2 / 5

theorem Since.succ {b : ℝ} {l : Fin w.1.n} {t : ℕ} (h : Since r α c b l t) (h1 : tgt r α c (t + 1) l = tgt r α c t l)
    (h2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2) (h3 : offs b (plc r α c (t + 1) l).1 < 2 / 5) :
    Since r α c b l (t + 1) := by
  obtain ⟨s, hs, a1, a2, a3, a4⟩ := h
  refine ⟨s, by omega, a1, a2, a3, fun u hu hut => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hut) with h | rfl
  · obtain ⟨k1, k2, k3⟩ := a4 u hu (by omega)
    exact ⟨k1.trans h1.symm, k2, k3⟩
  · exact ⟨rfl, h2.trans (a4 t hs le_rfl).2.1, h3⟩

end runs

/-- **The last part**, PROVED (`SevenEvenClimb.noClimb`): before the first clean state and the first complete break, if a
leader is on its way out
to `2/5` or beyond since a *Look* with a follower more than `3/4` below, and **every leader is exactly on its base
column**, then some follower still has its place and its target more than `1/10` below it. -/
def NoClimb : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ t, (∀ s ≤ t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s) →
    (∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b) →
    ∀ b l, Leads (plc r α c t) b l → 2 / 5 ≤ offs b (tgt r α c t l).1 →
      (tgt r α c t l).2 = (plc r α c t l).2 → Since r α c b l t →
        Low (plc r α c t l).2 (plc r α c t) (tgt r α c t)

/-- **The invariant holds until the first complete break**, if `NoClimb` holds. -/
theorem fine_run (hN : NoClimb) {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) : ∀ t,
      (∀ s ≤ t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) → (∀ s < t, ¬ SevenSpan.Complete r α c s) →
      (∀ b l, Leads (plc r α c t) b l →
        Fine (palette w.1.col).card (Since r α c b l t) (plc r α c t) (tgt r α c t) b l) ∧
        Range (palette w.1.col).card (plc r α c t) (tgt r α c t) := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hg : aimAt r 0 = w.1.start := by rw [← start_at hr]; rfl
  have hF0 : Framed α c (r.posAt 0) (aimAt r 0) := by
    rw [start_at hr, hg]; exact framed_of_vert hn hF fun _ => rfl
  have hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t) := fun t =>
    p2_frame δ hδ w r hr hn h2 α c 0 hF0 t (Nat.zero_le t)
  intro t
  induction t with
  | zero =>
    intro _ _
    have ta : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [hg, start_at hr]
    refine ⟨fun b l hl => ?_, fun g _ => by rw [ta]; constructor <;> linarith⟩
    rw [ta]
    rcases lt_trichotomy (offs b (plc r α c 0 l).1) (2 / 5) with h | h | h
    · exact .near h h
    · exact .wait h rfl le_rfl (.inl ⟨fun _ _ => rfl, fun _ _ _ => le_rfl⟩) (.inl rfl)
    · exact .far h (side_self _ _) h
  | succ t ih =>
    intro hC hW
    obtain ⟨hI, hR⟩ := ih (fun s hs => hC s (by omega)) fun s hs => hW s (by omega)
    obtain ⟨-, e, he⟩ := id (hFr t)
    have hc : Cells (plc r α c t) e := fun j => (he j).1
    rcases run_sees hr hn h2 (hFr t) with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, hi, hx, hy, hL⟩
    · have keep : ∀ b l, Since r α c b l t → offs b (plc r α c t l).1 < 2 / 5 → Since r α c b l (t + 1) := fun b l hS ho =>
        hS.succ (by rw [hy]) (by rw [hx]) (by rw [hx]; exact ho)
      have M : Move (plc r α c t) (tgt r α c t) (plc r α c t) e (e.symm ⟨0, by omega⟩) 0 :=
        ⟨hn, hc, hc, le_rfl, zero_le_one, by unfold partWay; simp only [zero_mul, add_zero], fun _ _ => rfl⟩
      rw [hx, hy]
      exact ⟨fun b l hl => M.fine (hI b l hl) (fun hS _ ho => keep b l hS ho), hR⟩
    · have M : Move (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) e i β :=
        ⟨hn, hc, SevenSpan.cells_succ hr hn (hFr t) he, b0, b1, hx, hj⟩
      refine ⟨fun b l hl => ?_, by rw [hy]; exact M.range hR⟩
      have hl' := M.lead hl
      have := M.fine (S' := Since r α c b l (t + 1)) (hI b l hl') fun hS h ho => hS.succ (by rw [hy]) h ho
      rwa [← hy] at this
    · have T : Turn w.1.col (plc r α c t) (tgt r α c t) (tgt r α c (t + 1)) e i :=
        ⟨hn, hc, hi, hy, hL, hW t (by omega)⟩
      have keep : ∀ b l, offs b (plc r α c t l).1 < 2 / 5 → Since r α c b l t → tgt r α c (t + 1) l = tgt r α c t l →
          Since r α c b l (t + 1) := fun b l ho hS h => hS.succ h (by rw [hx]) (by rw [hx]; exact ho)
      have far : ∀ {b l}, Since r α c b l t → offs b (plc r α c t l).1 < 2 / 5 :=
        fun ⟨s, hs, _, _, _, h⟩ => (h t hs le_rfl).2.2
      rw [hx]
      refine ⟨fun b l hl => ?_, T.range hR⟩
      rcases SevenSpan.lead_or (plc r α c t) i with hi' | ⟨b₁, hi'⟩
      · refine T.fine_foll hi' hl (hI b l hl) (fun hS h => keep b l (far hS) hS h) fun hb hS h1 h2' => ?_
        have hW' : ∀ s ≤ t + 1, ¬ SevenSpan.Complete r α c s := fun s hs => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hs) with h | rfl
          · exact hW s h
          · have := hW t (by omega)
            unfold SevenSpan.Complete at this ⊢
            rwa [hx]
        have := hN δ hδ w hn h2 r hr α c hF (t + 1) (fun s hs => ⟨hC s hs, hW' s hs⟩)
        rw [hx] at this
        exact this hb b l hl h1 h2' hS
      · by_cases hli : l = i
        · subst hli
          refine T.fine_own hl (fun b l hl => ⟨_, hI b l hl⟩) hR fun ho hlow =>
            ⟨t, Nat.lt_succ_self t, hi, ho, hlow, fun u hu hut => ?_⟩
          obtain rfl : u = t + 1 := by omega
          exact ⟨rfl, by rw [hx], by rw [hx]; exact ho⟩
        · exact T.fine_other hi' hl hli (hI b l hl) fun hS h => keep b l (far hS) hS h

/-- **`TrueBreaks` from `NoClimb`.** -/
theorem trueBreaks_of (hN : NoClimb) : SevenSpan.TrueBreaks := by
  intro δ hδ w hn h2 r hr α c hF t hC hW hT
  have hg : aimAt r 0 = w.1.start := by rw [← start_at hr]; rfl
  have hF0 : Framed α c (r.posAt 0) (aimAt r 0) := by
    rw [start_at hr, hg]; exact framed_of_vert hn hF fun _ => rfl
  obtain ⟨-, e, he⟩ := id (p2_frame δ hδ w r hr hn h2 α c 0 hF0 t (Nat.zero_le t))
  obtain ⟨h, hh⟩ := hT
  exact ⟨_, fine_rest hn (fun j => (he j).1)
    (fun b l hl => ⟨_, (fine_run hN hδ hn h2 hr hF t hC hW).1 b l hl⟩) hh⟩

/-- **`Span` from `FirstTargets` and `NoClimb`.** -/
theorem span_of_noClimb (hT : SevenSpan.FirstTargets) (hN : NoClimb) : Span := SevenSpan.span_of hT (trueBreaks_of hN)

/-- **One *Look* is not enough to climb**: a follower more than `7/20` below some leader gets a target more than `1/10`
below it, whatever rule acts.  So a run against `NoClimb` needs several *Looks* of one follower, read from different rows. -/
theorem look_climb {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {b : ℝ} {i l : Fin n} {z : ℝ × ℝ}
    (hi : Inner n (x i).1) (hl : Leads x b l) (hL : Sees col x i z) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (h : (x i).2 < (x l).2 - 7 / 20) : z.2 < (x l).2 - 1 / 10 := by
  rcases foll_look hi hL hW with e | ⟨-, -, -, h4⟩
  · rw [e]; linarith
  · rcases h4 b l hl with h' | h' | h' <;> linarith

end SevenTrueBreaks

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
