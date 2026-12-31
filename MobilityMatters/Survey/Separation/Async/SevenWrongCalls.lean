module

public import MobilityMatters.Survey.Separation.Async.SevenOldTargets
public import MobilityMatters.Survey.Separation.Async.SevenLowLooks

@[expose] public section


/-!
# Seventh revision for `separation/async`: the calls for a wrong rank and the last phases have no bound in number, but their way has (even `n`)

Hub task 7267, which continues tasks 7250 and 7256 (`Async/SevenOldTargets.lean`, `Async/SevenAfterSunk.lean`).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (signals and last signals: p. 188).
**The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that
the paper is right or wrong.  No survey row is booked.

**`SevenDrift.LowWide` is NOT decided here, neither proved nor refuted**, and the program does not fall with the runs below: only the route falls that
bounds the *numbers* `N` and `M`.

`κ` is the number of colours, `δ` the least move; heights are in grid units; `row Ξ k = Ξ - k - 1/2`.  `N` is `SevenRoundExits.calls`, the number of calls of `f` for a rank larger
than its own; `M` is `SevenAfterPhase.lows`, the number of last phases that lower `f`.  A `Stretch` has the premises of `SevenOldTargets.mate_floor`
(no clean state and no complete break up to `u`; `l` leads `b`, not outside, place and target at or above `B`; `f` low for `l`, in its half, with a target not below the last row under `B`; `g ≠ f` another
follower of the half, target not above its place and not below its row under `B - (κ - 1)`; a new target of some follower at `u`) and no event `SevenOldTargets.Ends` from `s` on before `u`.

| source | Lean | status |
|---|---|---|
| the followers' half of `Span`, with free constants | `SevenDrift.LowWide C₁ C₂` | STATED ONLY (there), OPEN for large constants; not used here |
| **item (1), `N`**: `n = 6`, two colours, one idle start that is a frame: for every `N` there are `δ > 0` and an admitted (fair) run with a stretch in which `f` is called at least `N` times for a wrong rank | `SevenWrongCalls.many_calls` | PROVED, no hypothesis |
| **item (1), `M`**: the same for the last phases that lower `f`, from another idle start; all of them lower `f` by at most `1/8` together | `SevenWrongCalls.many_lasts` | PROVED, no hypothesis |
| no function of the start (so none of `n`, `κ` and the places) bounds `N` over all stretches and all `δ > 0` | `SevenWrongCalls.no_call_bound` | PROVED: a bound for item (3) as a uniform constant is REFUTED |
| the same for `M` | `SevenWrongCalls.no_last_bound` | PROVED: a bound for item (2) as a uniform constant is REFUTED |
| the ways of the last phases (`fall`) and of all other new targets (`sent`) add up to the way of the target | `SevenWrongCalls.fall_add_sent` | PROVED for all `n ≥ 5`; premises: a run from a frame, two colours |
| `fall` is at most `M/2`, so the next floor is not weaker than `mate_floor` | `SevenWrongCalls.fall_le_lows` | PROVED; premises: the start is a frame, `n ≥ 5`, two colours, a follower, no complete break |
| **the floor without a count**: a new target is at most `κ - 1/2` and the falls of `f` and `g` below the last row under `B` | `SevenWrongCalls.Stretch.fall_floor` | PROVED; premises: the start is a frame, `n ≥ 5`, two colours, `b ≠ 0` (so `n` is even), a stretch |
| **a bound for all signals together**: they send `f` down by at most its first height over the last row under `B`, `κ - 1`, and the fall of `g` | `SevenWrongCalls.Stretch.sent_le` | PROVED, the same premises |
| item (3) in the form that is true: the number of calls for a wrong rank that lead `f` down by at least `η`, times `η`, has the bound of `sent_le` | `SevenWrongCalls.Stretch.long_calls` | PROVED, the same premises |
| a bound for `fall`, that is for the true way of the last phases | | NOT PROVED, no run against it given |
| a bound for the number of rounds `Sunk` or `Raised` | | NOT PROVED |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

No open statement is a hypothesis.

## What the runs say, and what they do not

* **They need a small least move.**  `δ` depends on `N`: `(N + 2) δ` is `1/4` in the first run and `1/8` in the second.  For a *fixed* `δ` no run without a bound is given.  The runs are finite in
  their interesting part: there is no endless repetition, and no cycle up to a shift.
* **The counts count changed targets.**  `SevenSecondRound.New` holds at a *Look* that changes the target.  If the scheduler stops `f` after `δ`, `f` looks again, reads the same signal,
  and gets a new target `δ` lower.  So one signal gives any number of calls.  The way of all these calls is the way of one call.  This is why `fall` and `sent` are sums of ways.
* So the counts `N (κ - 1)` in `SevenAfterPhase.phase_floor` and `M/2` in `phase_floor`, `mate_floor`, `place_floor` and `old_floor` are no uniform constants.  Those theorems stay true.
* **The runs.**  Six robots at the folded abscissae `-1/2, -3/2, -5/2, 5/2, 3/2, 1/2`, colours `SevenLowLooks.hue`; only robot `5` (`f`, rank `1`) is ever activated before time `3 N + 1`,
  all others rest; `l` is robot `3`, `g` is robot `4`.  First run: `l` stands `1/6` inside, on the signal for the rank `2`, and `f` goes from `-9/4` towards its row `-5/2` for that rank.  Second run: both leaders are at their
  base points, `f` is the closest follower and takes itself for a robot of rank `2`; it goes from `-21/8` towards `-11/4`.  From time `3 N + 1` on the run is continued fairly.

## Search: evidence, not a proof

Exact replay of the *Look* rules (residues modulo a 61-bit prime with a double beside them; a comparison of unequal numbers closer than `10⁻⁹` is reported).  Under one CPU-minute in all.

* **Both runs above**, from **idle starts**: `N = 10`, `1000` and `20000`; each *Look* has the target used here, no comparison was too close.
* **Idle starts with full moves only** (robots stop only at special heights), the program of task 7256 with new seeds, `n = 6` and `n = 8`, 2 and 3 colours, 70 runs: 69 ended by themselves, `820115` targets, no violation of the
  floors; at most 3 calls for a wrong rank, and none without a second low follower.  So with full moves no growth was seen.
* **Planted old targets**: if the whole team goes down slowly together, `f` got `20000` calls for a wrong rank with full moves.  No run is known that reaches this state; it is no evidence about runs.
* **Control**: the transient homecoming of task 7160 is found for all 14 colourings.  The 16 other control runs have `n = 5`, where it does not exist, so they are no control.

## What is left (a flat list)

1. A bound for `fall` of `f` and `g` in a stretch by a constant in `κ`: with it `Stretch.fall_floor` is a uniform floor.
2. The number of calls for a wrong rank for a fixed `δ`, or when every move ends at its target.
3. A run that reaches the slow common descent of the planted search, or a proof that there is none.
4. The number of rounds `Sunk` or `Raised` (`SevenAfterSunk.next_floor`).
5. A low follower of the other half, and `LowWide` itself.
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

namespace SevenWrongCalls

open SevenSpan (Look plc tgt)
open SevenLowWide (Low)
open SevenSecondRound (New Raised)
open SevenRoundExits (TooLow calls col_of)
open SevenAfterPhase (Sunk Lowered lows)
open SevenOldTargets (Inv Way Ends)

/-! ## The true fall in last phases, in place of a count -/

section falls

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b B : ℝ} {f g l h i : Fin w.1.n} {s t u : ℕ}

/-- **How far last phases lower `i`** in all, at the times `v` with `s ≤ v < t`: the sum of the ways, not their number. -/
def fall (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (s t : ℕ) : ℝ :=
  ∑ v ∈ Finset.Ico s t, if Lowered r α c i v then (plc r α c v i).2 - (tgt r α c (v + 1) i).2 else 0

/-- **How far all other new targets lead `i` down** in all, at the times `v` with `s ≤ v < t`; for a low follower these are the signals. -/
def sent (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (s t : ℕ) : ℝ :=
  ∑ v ∈ Finset.Ico s t, if New r α c i v ∧ ¬ Lowered r α c i v then (plc r α c v i).2 - (tgt r α c (v + 1) i).2 else 0

theorem fall_succ (h : s ≤ t) : fall r α c i s (t + 1) =
    fall r α c i s t + if Lowered r α c i t then (plc r α c t i).2 - (tgt r α c (t + 1) i).2 else 0 := Finset.sum_Ico_succ_top h _

theorem fall_nonneg : 0 ≤ fall r α c i s t := Finset.sum_nonneg fun v _ => by
  split_ifs with h
  · linarith [h.2.2]
  · exact le_rfl

/-- **The two sums are the whole way of the target**, any `n`, in a run from a frame. -/
theorem fall_add_sent (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) (hst : s ≤ t) :
    fall r α c i s t + sent r α c i s t = (tgt r α c s i).2 - (tgt r α c t i).2 := by
  induction t, hst using Nat.le_induction with
  | base => simp [fall, sent]
  | succ t ht ih =>
    have e : sent r α c i s (t + 1) = sent r α c i s t +
      if New r α c i t ∧ ¬ Lowered r α c i t then (plc r α c t i).2 - (tgt r α c (t + 1) i).2 else 0 := Finset.sum_Ico_succ_top ht _
    rw [fall_succ ht, e]
    by_cases hN : New r α c i t
    · have hp := congrArg Prod.snd (hN.look hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF t t.zero_le)).1
      by_cases hL : Lowered r α c i t
      · rw [ite_eq_left hL, ite_eq_right (fun h => h.2 hL)]; linarith
      · rw [ite_eq_right hL, ite_eq_left ⟨hN, hL⟩]; linarith
    · rw [ite_eq_right (fun h : Lowered r α c i t => hN h.1), ite_eq_right (fun h => hN h.1), not_not.1 hN]; linarith

/-- **The fall is at most half the count** `lows`, while the break is not complete. -/
theorem fall_le_lows (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hi : Inner w.1.n (plc r α c s i).1) (hst : s ≤ t)
    (hW : ∀ v, s ≤ v → v < t → ¬ SevenSpan.Complete r α c v) : fall r α c i s t ≤ lows r α c i s t / 2 := by
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF0
  induction t, hst using Nat.le_induction with
  | base => simp [fall, lows]
  | succ t ht ih =>
    have a := ih fun v h1 h2 => hW v h1 (by omega)
    have cf : lows r α c i s (t + 1) = lows r α c i s t + if Lowered r α c i t then 1 else 0 := SevenAfterPhase.count_succ _ ht
    rw [fall_succ ht, cf]
    by_cases hL : Lowered r α c i t
    · obtain ⟨-, -, hK⟩ := hL.1.look hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF0 t t.zero_le)
      have b := (abs_le.1 (SevenAfterPhase.follower_loss (he t) (SevenSpan.inner_same hn (he s) (he t) hi) hK
        (hW t ht t.lt_succ_self) hL.2.1)).1
      rw [ite_eq_left hL, ite_eq_left hL]; push_cast; linarith
    · rw [ite_eq_right hL, ite_eq_right hL]; push_cast; linarith

section state

variable (hδ : 0 < δ) (hF : Framed α c (r.posAt 0) (aimAt r 0)) (h0 : b ≠ 0) {e : Fin w.1.n ≃ Fin w.1.n} (D : SevenSeen.Team r α c e)
include hδ hF h0 D

/-- **One event** in the state `SevenOldTargets.Inv`: it stays, for `B` less the way that a last phase lowers `f` or `g`. -/
theorem fall_step (hW : ¬ SevenSpan.Complete r α c t) (hl : Leads (plc r α c t) b l) (hfg : g ≠ f)
    (hf : Inner w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hg : Inner w.1.n (plc r α c t g).1)
    (hgo : Own b (plc r α c t g).1) (low : Low (plc r α c t) (tgt r α c t) f l) (hin : offs b (plc r α c t l).1 ≤ 0)
    (hG : Low (plc r α c t) (tgt r α c t) g l → Low (plc r α c (t + 1)) (tgt r α c (t + 1)) g l) (hR : ¬ Raised r α c g t)
    (I : Inv e w.1.col b B l f g (plc r α c t) (tgt r α c t)) :
    Inv e w.1.col b (B - ((if Lowered r α c f t then (plc r α c t f).2 - (tgt r α c (t + 1) f).2 else 0) +
      if Lowered r α c g t then (plc r α c t g).2 - (tgt r α c (t + 1) g).2 else 0)) l f g (plc r α c (t + 1)) (tgt r α c (t + 1)) := by
  have pos : ∀ i, (0 : ℝ) ≤ if Lowered r α c i t then (plc r α c t i).2 - (tgt r α c (t + 1) i).2 else 0 := fun i => by
    split_ifs with h
    · linarith [h.2.2]
    · exact le_rfl
  have hlf : l ≠ f := fun h => SevenSpan.not_lead hf (h ▸ hl)
  have hlg : l ≠ g := fun h => SevenSpan.not_lead hg (h ▸ hl)
  have only : ∀ {i}, New r α c i t → plc r α c (t + 1) = plc r α c t ∧ ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun {i} hN => by
    refine ⟨(hN.look D.adm D.n5 D.two (p2_frame δ hδ w r D.adm D.n5 D.two α c 0 hF t t.zero_le)).2.1, ?_⟩
    rcases SevenSpan.run_units D.adm D.n5 D.two (p2_frame δ hδ w r D.adm D.n5 D.two α c 0 hF t t.zero_le) with
      ⟨-, hy⟩ | ⟨i', β, -, -, -, -, hy⟩ | ⟨i', -, -, hj, -⟩
    · exact absurd (congrFun hy i) hN
    · exact absurd (congrFun hy i) hN
    · have : i = i' := by by_contra h; exact hN (hj i h)
      subst this; exact hj
  obtain ⟨i1, i2, i3, i4, i5⟩ := id I
  by_cases Lf : Lowered r α c f t
  · obtain ⟨hx', hj⟩ := only Lf.1
    refine Inv.mono (B := B - ((plc r α c t f).2 - (tgt r α c (t + 1) f).2)) ?_ (by rw [ite_eq_left Lf]; linarith [pos g])
    have a := low.1
    have b' := Lf.2.2
    refine ⟨?_, by rw [hj g hfg, hx']; exact i2, ?_, i4.imp (fun h => ?_) hG, ?_⟩
    · rw [hj g hfg]; unfold row at i1 ⊢; linarith
    · unfold row at i3 ⊢; linarith
    · unfold row at h ⊢; linarith
    · unfold Way
      rw [hx', hj l hlf]
      rcases i5 with ⟨h, h'⟩ | h | ⟨Ξ, h1, h2⟩
      · exact .inl ⟨h.mono (by linarith), by unfold row at h' ⊢; linarith⟩
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨Ξ, by linarith, h2⟩)
  by_cases Lg : Lowered r α c g t
  · obtain ⟨hx', hj⟩ := only Lg.1
    refine Inv.mono (B := B - ((plc r α c t g).2 - (tgt r α c (t + 1) g).2)) ?_ (by rw [ite_eq_left Lg]; linarith [pos f])
    have b' := Lg.2.2
    refine ⟨?_, by rw [hx']; exact b'.le, ?_, i4.imp (fun h => ?_) hG, ?_⟩
    · unfold row at i1 ⊢; linarith
    · rw [hj f hfg.symm]; unfold row at i3 ⊢; linarith
    · rw [hj f hfg.symm]; unfold row at h ⊢; linarith
    · unfold Way
      rw [hx', hj l hlg, hj f hfg.symm]
      exact i5.mono (by linarith) (by linarith)
  have a := SevenOldTargets.inv_step hδ hF h0 D hW hl hfg hf ho hg hgo low hin hG hR I
  rw [ite_eq_right Lf, ite_eq_right Lg] at a ⊢
  exact a

/-- **The state on a run**: until an event `Ends` it stays, for `B` less the falls of `f` and `g` in last phases. -/
theorem fall_run (hl : Leads (plc r α c s) b l) (hfg : g ≠ f) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hg : Inner w.1.n (plc r α c s g).1) (hgo : Own b (plc r α c s g).1)
    (hin : offs b (plc r α c s l).1 ≤ 0) (hlow : Low (plc r α c s) (tgt r α c s) f l)
    (I : Inv e w.1.col b B l f g (plc r α c s) (tgt r α c s)) : ∀ t ≥ s,
      (∀ u, s ≤ u → u < t → ¬ SevenSpan.Complete r α c u ∧ ¬ Ends r α c b l f g u) →
      (∀ u, s ≤ u → u ≤ t → ¬ (0 < offs b (plc r α c u l).1 ∧ 0 < offs b (tgt r α c u l).1 ∧ Low (plc r α c u) (tgt r α c u) f l) ∧
        ¬ (0 < offs b (plc r α c u l).1 ∧ 0 < offs b (tgt r α c u l).1 ∧ Low (plc r α c u) (tgt r α c u) g l)) →
      (Low (plc r α c t) (tgt r α c t) f l ∧ offs b (plc r α c t l).1 ≤ 0) ∧
        Inv e w.1.col b (B - (fall r α c f s t + fall r α c g s t)) l f g (plc r α c t) (tgt r α c t) := by
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => D.cells t
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _ _; simpa [fall] using ⟨⟨hlow, hin⟩, I⟩
  | succ t ht ih =>
    intro hE hO
    obtain ⟨⟨low, hin'⟩, I'⟩ := ih (fun u h1 h2 => hE u h1 (by omega)) fun u h1 h2 => hO u h1 (by omega)
    obtain ⟨hW, hS⟩ := hE t ht t.lt_succ_self
    unfold Ends at hS
    push Not at hS
    obtain ⟨⟨s1, s2⟩, s3, s4⟩ := hS
    have hl' := SevenSpan.lead_same D.n5 (he s) (he t) hl
    have hf' := SevenSpan.inner_same D.n5 (he s) (he t) hf
    have hg' := SevenSpan.inner_same D.n5 (he s) (he t) hg
    have ho' : Own b (plc r α c t f).1 := by rw [col_of (he t) hf', ← col_of (he s) hf]; exact ho
    have hgo' : Own b (plc r α c t g).1 := by rw [col_of (he t) hg', ← col_of (he s) hg]; exact hgo
    refine ⟨SevenAfterPhase.low_step hδ D.adm D.n5 D.two hF h0 he hl' hf' ho' hin' low s1 s2 fun u h1 h2 => (hO u (ht.trans h1) h2).1, ?_⟩
    have a := fall_step hδ hF h0 D hW hl' hfg hf' ho' hg' hgo' low hin'
      (fun h => (SevenAfterPhase.low_step hδ D.adm D.n5 D.two hF h0 he hl' hg' hgo' hin' h s3 s4 fun u h1 h2 => (hO u (ht.trans h1) h2).2).1) s4 I'
    refine a.mono (le_of_eq ?_)
    rw [fall_succ ht, fall_succ ht]; ring

end state

/-- **The premises of `SevenOldTargets.mate_floor`, and no way out before `u`**: the start is not over; at time `s` the follower `f` is low for
the leader `l` of its half, `l` is not outside and at or above `B`, `g` is another follower of the half; some follower `h` takes a new target at
time `u`; and no event `Ends` occurs from `s` on before `u`. -/
structure Stretch (r : SepERun (axesAt δ) program w.1 w.junk) (α c b B : ℝ) (l f g h : Fin w.1.n) (s u : ℕ) : Prop where
  le : s ≤ u
  before : SevenLevels.Before r α c (u + 1)
  leads : Leads (plc r α c s) b l
  inside : offs b (plc r α c s l).1 ≤ 0
  ne : g ≠ f
  foll : Inner w.1.n (plc r α c s f).1
  own : Own b (plc r α c s f).1
  low : Low (plc r α c s) (tgt r α c s) f l
  foll' : Inner w.1.n (plc r α c s g).1
  own' : Own b (plc r α c s g).1
  down : (tgt r α c s g).2 ≤ (plc r α c s g).2
  level : B ≤ (plc r α c s l).2 ∧ B ≤ (tgt r α c s l).2
  row_f : row B (palette w.1.col).card ≤ (tgt r α c s f).2
  row_g : row (B - ((palette w.1.col).card - 1)) (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c s g).2
  foll_h : Inner w.1.n (plc r α c u h).1
  new : New r α c h u
  stay : ∀ v, s ≤ v → v < u → ¬ Ends r α c b l f g v

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
  (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (H : Stretch r α c b B l f g h s u)
include hδ hr hn h2 hF h0 H

/-- The state at the end of a stretch. -/
theorem Stretch.state : ∃ e, SevenSeen.Team r α c e ∧ Low (plc r α c u) (tgt r α c u) f l ∧
    Inv e w.1.col b (B - (fall r α c f s u + fall r α c g s u)) l f g (plc r α c u) (tgt r α c u) := by
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, hs⟩ := SevenReturns.stay_start hδ hr hn h2 hF
  have D : SevenSeen.Team r α c e := ⟨hr, hn, h2, fun t => SevenReturns.stay_run hr hn h2 hs t t.zero_le⟩
  have hO := SevenRoundExits.not_out hδ hr hn h2 hF h0 H.before H.leads H.foll H.foll_h H.new
  have hO' := SevenRoundExits.not_out hδ hr hn h2 hF h0 H.before H.leads H.foll' H.foll_h H.new
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette _ f)
  have r2 : (rk (palette w.1.col) (w.1.col f) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have hfB := H.row_f
  have I : Inv e w.1.col b B l f g (plc r α c s) (tgt r α c s) := by
    refine ⟨H.row_g, H.down, ?_, .inl ?_, .inl ⟨.inl (.inl H.level), hfB⟩⟩ <;> unfold row at hfB ⊢ <;> linarith
  obtain ⟨⟨low, -⟩, I'⟩ := fall_run hδ hF0 h0 D H.leads H.ne H.foll H.own H.foll' H.own' H.inside H.low I u H.le
    (fun v v1 v2 => ⟨(H.before v (by omega)).2, H.stay v v1 v2⟩) fun v v1 v2 => ⟨hO v v1 v2, hO' v v1 v2⟩
  exact ⟨e, D, low, I'⟩

/-- **The floor with the true fall**, even `n`: `SevenOldTargets.mate_floor` with the way that last phases lower `f` and `g` in place of `M/2`.  The new target
at time `u` is at most `κ - 1/2` and these two falls below the last row under `B`.  No count is left, neither of calls nor of last phases. -/
theorem Stretch.fall_floor : row B (palette w.1.col).card - ((palette w.1.col).card - 1 / 2 + (fall r α c f s u + fall r α c g s u)) ≤
    (tgt r α c (u + 1) h).2 := by
  obtain ⟨e, D, low, I⟩ := H.state hδ hr hn h2 hF h0
  have he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1 := fun t => D.cells t
  have hf' := SevenSpan.inner_same hn (he s) (he u) H.foll
  have hg' := SevenSpan.inner_same hn (he s) (he u) H.foll'
  have a := SevenOldTargets.target_floor hδ (SevenLevels.framed_run hr hn hF) h0 D (fun ho => h0 ((base_odd ho).1 H.leads.1))
    (H.before u u.lt_succ_self).2 (SevenSpan.lead_same hn (he s) (he u) H.leads) hf'
    (by rw [col_of (he u) hf', ← col_of (he s) H.foll]; exact H.own) hg'
    (by rw [col_of (he u) hg', ← col_of (he s) H.foll']; exact H.own') low I H.foll_h H.new
  unfold row at a ⊢; linarith

omit h0 in
/-- In a stretch no signal lifts `f`, so the fall of `f` in last phases is at most the whole way of its target. -/
theorem Stretch.fall_le : fall r α c f s u ≤ (tgt r α c s f).2 - (tgt r α c u f).2 := by
  have a := fall_add_sent (i := f) hδ hr hn h2 (SevenLevels.framed_run hr hn hF) H.le
  have p : 0 ≤ sent r α c f s u := Finset.sum_nonneg fun v hv => by
    obtain ⟨v1, v2⟩ := Finset.mem_Ico.1 hv
    split_ifs with h
    · have := not_lt.1 fun h' => H.stay v v1 v2 (.inl (.inr ⟨h.1, h'⟩))
      linarith
    · exact le_rfl
  linarith

/-- **All signals together send `f` down by a bounded way**, even `n`: at most from its first target to `κ - 1` below the last row under `B`, and
the fall of the *other* follower `g` in last phases.  The number of the calls does not matter, and neither do the last phases of `f`. -/
theorem Stretch.sent_le : sent r α c f s u ≤
    (tgt r α c s f).2 - row B (palette w.1.col).card + ((palette w.1.col).card - 1) + fall r α c g s u := by
  obtain ⟨e, D, low, -, -, i3, -⟩ := H.state hδ hr hn h2 hF h0
  have a := fall_add_sent (i := f) hδ hr hn h2 (SevenLevels.framed_run hr hn hF) H.le
  unfold row at i3 ⊢; linarith

/-- **A bound for the calls for a wrong rank that move `f` by at least `η`** (item (3) of the task, in the form that is true), even `n`: their number times `η`
is at most the way of `sent_le`. -/
theorem Stretch.long_calls {η : ℝ} : ((Finset.Ico s u).filter fun v => TooLow r α c b l f v ∧ η ≤ (plc r α c v f).2 - (tgt r α c (v + 1) f).2).card * η ≤
    (tgt r α c s f).2 - row B (palette w.1.col).card + ((palette w.1.col).card - 1) + fall r α c g s u := by
  refine le_trans ?_ (H.sent_le hδ hr hn h2 hF h0)
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF0
  rw [← nsmul_eq_mul]
  unfold sent
  refine (Finset.card_nsmul_le_sum _ (fun v => (plc r α c v f).2 - (tgt r α c (v + 1) f).2) η fun v hv => (Finset.mem_filter.1 hv).2.2).trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨v1, v2⟩ := Finset.mem_Ico.1 hv
  have hf' := SevenSpan.inner_same hn (he s) (he v) H.foll
  split_ifs with h1 h3 h3
  · exact le_rfl
  · exfalso
    refine h3 ⟨h1.1.1, fun hL => ?_⟩
    obtain ⟨-, Ξ, k, k1, k2, hs⟩ := h1.1
    have hx := col_of (he v) hf'
    have a := SevenLowWide.sig_inside (Ξ := Ξ) H.leads.1 h0 ⟨e f, (e f).isLt, hx⟩
      (by rw [hx, ← col_of (he s) H.foll]; exact H.own) hf'.foll (le_trans (rk_pos (mem_palette _ f)) k1.le) k2
    rw [← hs, hL.2.1 _ _ (SevenSpan.lead_same hn (he s) (he v) H.leads)] at a
    unfold offs at a
    rw [ite_eq_right h0, sub_self, mul_zero] at a
    exact lt_irrefl _ a
  · have : ¬ Raised r α c f v := fun h => H.stay v v1 v2 (.inl (.inr h))
    have := not_lt.1 fun h => this ⟨h3.1, h⟩
    linarith
  · exact le_rfl

end falls

/-! ## The places of the two runs -/

section places

open Dodge (spotX foldX base_six inner_of cell_pos frame_at shape_at spotX_mono IsFoll)
open SevenLowLooks (hue dep dep_pos dep_gt dep_lt sin_three c12_pos card_pal mem_pal rho rk_pal r0 r1 Rg rg0 rg6 base_l base_r offs_l offs_r scn Is
  fx2 fx3 inner_j near_2 near_3 foll_j lead_j own_l own_r own_0 own_1 own_4 own_5 f0 f1 f4 f5 an an_02 an_11 an_52 sig_l sig_r good_iff off_scn fld Eye
  dark hts all_foll)

/-- The heights, from the level `0`: the followers `0`, `1`, `4` are on their rows, leader `2` is on the level, leader `3` is at `q`, follower `5` at `y`. -/
abbrev hh (q y : ℝ) : Fin 6 → ℝ := hts (-(5 / 2)) (-(3 / 2)) 0 q (-(3 / 2)) y

variable {σ q y v : ℝ} {S Q : GridView 2}

/-- **The places are not sound for the true colours**, wherever leader `3` is, if follower `5` is below `-2`. -/
theorem unsound (hσ : Rg σ) (hS : Is S (fun _ => True) 0 σ v (hh q y) hue) (hy : y < -2) : ¬ Sound 6 (palette hue) S := by
  have m : ∀ j, scn 0 σ v (hh q y) hue j ∈ S := fun j => (hS _).2 ⟨j, trivial, rfl⟩
  rintro ⟨-, Ξ, ⟨-, hg, -⟩ | ⟨hg, -⟩⟩
  · have low : ∀ j, (j = 0 ∨ j = 1) → IsFoll j → 0 < Real.cos (an j (rho (hue j))) → Good (palette hue) Ξ (scn 0 σ v (hh q y) hue j) := by
      intro j hj hjf hc
      refine (hg _ (m j) (inner_j (s := 0) (s' := σ) hjf).foll).resolve_right ?_
      rintro ⟨b, hb, ho, -, l, hl, hw, e⟩
      obtain ⟨j', -, rfl⟩ := (hS l).1 hl
      have hb2 : b = -(5 / 2) := by
        rcases (base_six _).1 hb with rfl | rfl
        · rcases own_r (s := 0) (s' := σ) hjf ho with h | h <;> rcases hj with h' | h' <;> exact absurd (h.symm.trans h') (by decide)
        · rfl
      subst hb2
      rcases lead_j rg0 hσ hb hw with ⟨rfl, -⟩ | ⟨-, h⟩
      swap
      · norm_num at h
      have e' := e.trans (sig_l (s := 0) (s' := σ) hj Ξ (rk (palette hue) (hue j)))
      rw [rk_pal] at e'
      have e1 : -(5 / 2) - 0 = -(5 / 2) + Real.cos (an j (rho (hue j))) / 3 := congrArg Prod.fst e'
      linarith
    have g0 := low 0 (.inl rfl) f0 (by rw [show rho (hue 0) = 2 from rfl, an_02, Real.cos_pi_div_three]; norm_num)
    have g1 := low 1 (.inr rfl) f1 (by rw [show rho (hue 1) = 1 from rfl, an_11]; exact c12_pos)
    rw [good_iff, show hue 0 = 1 from rfl, r1] at g0
    rw [good_iff, show hue 1 = 0 from rfl, r0] at g1
    change -(5 / 2) - v = Ξ ∨ -(5 / 2) - v = Ξ - (2 + 1 / 2) at g0
    change -(3 / 2) - v = Ξ ∨ -(3 / 2) - v = Ξ - (1 + 1 / 2) at g1
    have hΞ : Ξ = -v := by rcases g0 with a | a <;> rcases g1 with b | b <;> linarith
    rcases hg _ (m 5) (inner_j (s := 0) (s' := σ) f5).foll with a | ⟨-, -, -, ⟨a, -⟩, -⟩
    · rw [good_iff, show hue 5 = 0 from rfl, r0] at a
      change y - v = Ξ ∨ y - v = Ξ - (1 + 1 / 2) at a
      rcases a with a | a <;> linarith
    · change row Ξ (rk (palette hue) (hue 5)) < y - v at a
      rw [rk_pal, show hue 5 = 0 from rfl] at a
      unfold row at a; rw [r0] at a; linarith
  · have g1 := abs_le.1 (hg _ (m 1) (inner_j (s := 0) (s' := σ) f1).foll).1
    have g5 := abs_le.1 (hg _ (m 5) (inner_j (s := 0) (s' := σ) f5).foll).1
    rw [off_scn, show hue 1 = 0 from rfl, r0] at g1
    rw [off_scn, show hue 5 = 0 from rfl, r0] at g5
    change _ ∧ -(3 / 2) - v - _ ≤ _ at g1
    change _ ≤ y - v - _ ∧ _ at g5
    change -(1 / 4) ≤ -(3 / 2) - v - _ ∧ _ at g1
    linarith [g1.1, g1.2, g5.1]

/-- The colours, if follower `5` takes itself for one of the second colour. -/
abbrev dd : Fin 6 → Fin 2 := Function.update hue 5 1

theorem dd_lead {j : Fin 6} (h : ¬ IsFoll j) : dd j = 1 := by
  rcases Dodge.lead_cases h with rfl | rfl <;> decide

theorem near_all (hσ : Rg σ) {h : Fin 6 → ℝ} {d : Fin 6 → Fin 2} (hS : Is S (fun _ => True) 0 σ v h d) :
    ∀ b, Base 6 b → ∀ l ∈ S, Wide l.1.1 b → Near l.1.1 b ∧ ¬ Outside b l.1.1 := by
  intro b hb l hl hw
  obtain ⟨j, -, rfl⟩ := (hS l).1 hl
  rcases lead_j rg0 hσ hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨near_2 (s' := σ) rg0, fun ho => ?_⟩
    change Outside _ (foldX 0 σ 2) at ho
    unfold Outside at ho
    rw [fx2, ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)] at ho
    linarith
  · refine ⟨near_3 (s := 0) hσ, fun ho => ?_⟩
    change Outside _ (foldX 0 σ 3) at ho
    unfold Outside at ho
    rw [fx3, ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)] at ho
    linarith [hσ.2]

/-- Under the level `0` leader `3` stands on the signal point for follower `5` and the rank `2`. -/
theorem sig_five (v : ℝ) : (foldX 0 (-(1 / 6)) 3, -dep - v) = sig 6 (palette hue).card (5 / 2) (0 - v) (foldX 0 (-(1 / 6)) 5) 2 := by
  rw [sig_r (.inl rfl), an_52, sin_three, Real.cos_pi_div_three]
  exact Prod.ext (by rw [fx3]; ring) (by ring)

/-- **Follower `5` sees a service** in which it has the second colour and is on its way down. -/
theorem sound_call (h1 : -(5 / 2) < y) (h2 : y < 0) (hS : Is S (fun _ => True) 0 (-(1 / 6)) v (hh (-dep) y) dd) : Sound 6 (palette hue) S := by
  have m : ∀ j, scn 0 (-(1 / 6)) v (hh (-dep) y) dd j ∈ S := fun j => (hS _).2 ⟨j, trivial, rfl⟩
  have e5 : (scn 0 (-(1 / 6)) v (hh (-dep) y) dd 3).1 = sigOf 6 (palette hue) (5 / 2) (0 - v) (scn 0 (-(1 / 6)) v (hh (-dep) y) dd 5) := by
    show _ = sig 6 (palette hue).card (5 / 2) (0 - v) (foldX 0 (-(1 / 6)) 5) (rk (palette hue) (dd 5))
    rw [show rk (palette hue) (dd 5) = 2 from rk_pal 1]
    exact sig_five v
  have w3 : Wide (foldX 0 (-(1 / 6)) 3) (5 / 2) := wide_of_near (near_3 (s := 0) rg6)
  refine ⟨near_all rg6 hS, 0 - v, .inl ⟨⟨_, m 0, _, m 1, (inner_j (s := 0) (s' := -(1 / 6)) f0).foll, (inner_j (s := 0) (s' := -(1 / 6)) f1).foll, show dd 0 ≠ dd 1 by decide⟩, fun p hp hf => ?_, fun b hb l hl hw => ?_⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hS p).1 hp
    refine all_foll (p := fun j => Good (palette hue) (0 - v) (scn 0 (-(1 / 6)) v (hh (-dep) y) dd j) ∨
      Descends 6 (palette hue) S (0 - v) (scn 0 (-(1 / 6)) v (hh (-dep) y) dd j)) ?_ ?_ ?_ ?_ j (foll_j rg0 rg6 hf)
    · refine .inl (good_iff.2 (.inr ?_)); rw [show dd 0 = 1 from rfl, r1]; show -(5 / 2) - v = _; ring
    · refine .inl (good_iff.2 (.inr ?_)); rw [show dd 1 = 0 from rfl, r0]; show -(3 / 2) - v = _; ring
    · refine .inl (good_iff.2 (.inr ?_)); rw [show dd 4 = 0 from rfl, r0]; show -(3 / 2) - v = _; ring
    · refine .inr ⟨5 / 2, base_r, own_5 (s := 0) (s' := -(1 / 6)), ⟨?_, ?_⟩, _, m 3, w3, e5⟩
      · show row (0 - v) (rk (palette hue) (dd 5)) < y - v
        rw [rk_pal, show dd 5 = 1 from rfl]; unfold row; rw [r1]; linarith
      · show y - v < 0 - v; linarith
  · obtain ⟨j, -, rfl⟩ := (hS l).1 hl
    rcases lead_j rg0 rg6 hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (Prod.ext (by show foldX 0 (-(1 / 6)) 2 = _; rw [fx2]; ring) rfl)
    · refine .inr ⟨_, m 5, (inner_j (s := 0) (s' := -(1 / 6)) f5).foll, own_5 (s := 0) (s' := -(1 / 6)), ⟨1, zero_le_one, le_rfl, by rw [e5, one_mul], by rw [e5, one_mul]⟩, fun p hp hf ho hlt => ?_⟩
      obtain ⟨j, -, rfl⟩ := (hS p).1 hp
      rcases own_r (foll_j rg0 rg6 hf) ho with rfl | rfl
      · exact absurd hlt (lt_irrefl _)
      · show -(3 / 2) - v = row (0 - v) (rk (palette hue) (dd 4))
        rw [rk_pal, show dd 4 = 0 from rfl]; unfold row; rw [r0]; ring

/-- Under the level `0` only follower `5` is off its row, if it takes itself for one of the second colour. -/
theorem only_five (hS : Is S (fun _ => True) 0 0 v (hh 0 y) dd) {p : (ℝ × ℝ) × Fin 2} (hp : p ∈ S) (hf : Foll 6 p.1.1) :
    (p = scn 0 0 v (hh 0 y) dd 5 ∧ off (palette hue) (0 - v) p = y + 5 / 2) ∨ (p.2 ≠ 1 ∨ p = scn 0 0 v (hh 0 y) dd 0) ∧ off (palette hue) (0 - v) p = 0 := by
  obtain ⟨j, -, rfl⟩ := (hS p).1 hp
  refine all_foll (p := fun j => (scn 0 0 v (hh 0 y) dd j = scn 0 0 v (hh 0 y) dd 5 ∧ off (palette hue) (0 - v) (scn 0 0 v (hh 0 y) dd j) = y + 5 / 2) ∨
    ((scn 0 0 v (hh 0 y) dd j).2 ≠ 1 ∨ scn 0 0 v (hh 0 y) dd j = scn 0 0 v (hh 0 y) dd 0) ∧ off (palette hue) (0 - v) (scn 0 0 v (hh 0 y) dd j) = 0)
    ?_ ?_ ?_ ?_ j (foll_j rg0 rg0 hf)
  · refine .inr ⟨.inr rfl, ?_⟩; rw [off_scn, show dd 0 = 1 from rfl, r1]; show -(5 / 2) - v - _ = _; ring
  · refine .inr ⟨.inl (show dd 1 ≠ 1 by decide), ?_⟩; rw [off_scn, show dd 1 = 0 from rfl, r0]; show -(3 / 2) - v - _ = _; ring
  · refine .inr ⟨.inl (show dd 4 ≠ 1 by decide), ?_⟩; rw [off_scn, show dd 4 = 0 from rfl, r0]; show -(3 / 2) - v - _ = _; ring
  · refine .inl ⟨rfl, ?_⟩; rw [off_scn, show dd 5 = 1 from rfl, r1]; show y - v - _ = _; ring

/-- Below its row, follower `5` calls leader `3`. -/
theorem five_closest (hS : Is S (fun _ => True) 0 0 v (hh 0 y) dd) : Closest 6 S (scn 0 0 v (hh 0 y) dd 5) (5 / 2) := by
  intro p hp hf hc
  have near : ∀ {z : ℝ}, z = -(1 / 2) → |(1 / 2 : ℝ) - 5 / 2| ≤ |z - 5 / 2| := fun {z} hz => by
    rw [hz]; norm_num [abs_of_neg]
  rcases only_five hS hp hf with ⟨rfl, -⟩ | ⟨h | rfl, -⟩
  · exact le_rfl
  · exact absurd hc h
  · exact near rfl

theorem five_calls (h1 : y < -(5 / 2)) (hS : Is S (fun _ => True) 0 0 v (hh 0 y) dd) :
    Calls 6 (palette hue) S (0 - v) (scn 0 0 v (hh 0 y) dd 5) (5 / 2) := by
  refine ⟨base_r, five_closest hS, .inl ⟨?_, own_5 (s := 0) (s' := 0)⟩⟩
  rcases only_five hS ((hS _).2 ⟨5, trivial, rfl⟩) (inner_j (s := 0) (s' := 0) f5).foll with ⟨-, h⟩ | ⟨h | h, -⟩
  · rw [h]; linarith
  · exact absurd rfl h
  · have h := congrArg (fun p : (ℝ × ℝ) × Fin 2 => p.1.1) h
    change (1 / 2 : ℝ) = -(1 / 2) at h; norm_num at h

/-- The leaders are at their base points, of the second colour. -/
theorem at_base (hS : Is S (fun _ => True) 0 0 v (hh 0 y) dd) {b : ℝ} {l : (ℝ × ℝ) × Fin 2} (hb : Base 6 b) (hl : l ∈ S) (hw : Wide l.1.1 b) :
    l.1 = (b, 0 - v) ∧ l.2 = 1 := by
  obtain ⟨j, -, rfl⟩ := (hS l).1 hl
  rcases lead_j rg0 rg0 hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Prod.ext (by show foldX 0 0 2 = _; rw [fx2]; ring) rfl, rfl⟩
  · exact ⟨Prod.ext (by show foldX 0 0 3 = _; rw [fx3]; ring) rfl, rfl⟩

/-- **Follower `5` sees a final phase** in which it has the second colour and gives a last signal. -/
theorem sound_last (h1 : y < -(5 / 2)) (h2 : -(11 / 4) ≤ y) (hS : Is S (fun _ => True) 0 0 v (hh 0 y) dd) : Sound 6 (palette hue) S := by
  have m : ∀ j, scn 0 0 v (hh 0 y) dd j ∈ S := fun j => (hS _).2 ⟨j, trivial, rfl⟩
  refine ⟨near_all rg0 hS, 0 - v, .inr ⟨fun p hp hf => ?_, fun b hb l hl hw => .inr (.inl (at_base hS hb hl hw).1)⟩⟩
  rcases only_five hS hp hf with ⟨rfl, e⟩ | ⟨-, e⟩
  swap
  · exact ⟨by rw [e, abs_zero]; norm_num, fun h => absurd e h⟩
  refine ⟨by rw [e, abs_le]; constructor <;> linarith, fun _ => ⟨fun p' hp' hf' hne => ?_, ?_, fun b hb l hl hw => ?_⟩⟩
  · rcases only_five hS hp' hf' with ⟨rfl, -⟩ | ⟨-, e'⟩
    · rfl
    · exact absurd e' hne
  · exact ⟨5 / 2, _, m 3, wide_of_near (near_3 (s := 0) rg0), rfl, five_calls h1 hS⟩
  · obtain ⟨a1, a2⟩ := at_base hS hb hl hw
    refine ⟨fun h => ?_, fun h => ?_, fun _ => .inr a1⟩
    · rw [e] at h; linarith
    · rw [a2] at h; exact absurd h (lt_irrefl _)

/-! ## The two *Looks* -/

/-- No homecoming and no complete break: leader `2` is on its base column, and two followers are on two heights. -/
theorem calm (hQ : Eye 0 σ (hh q y) 5 Q) :
    (¬ ∃ H, HomeAt 6 (pts Q (foldX 0 σ 5)) H) ∧ ¬ ∃ H, WaitAt 6 (pts Q (foldX 0 σ 5)) H :=
  hQ.calm rg0 (.inr (by show (-(5 / 2) : ℝ) ≠ -(3 / 2); norm_num))

/-- **Follower `5`, of rank `1`, obeys a signal for the rank `2`**, from every place on its way: it is sent to `-5/2`. -/
theorem look_call (h1 : -(5 / 2) < y) (h2 : y < 0) (hQ : Eye 0 (-(1 / 6)) (hh (-dep) y) 5 Q) :
    GridStep 1 6 (palette hue) Q (foldX 0 (-(1 / 6)) 5) (foldX 0 (-(1 / 6)) 5, -(5 / 2) - y) := by
  obtain ⟨c1, c2⟩ := calm hQ
  have sg : Signals 6 (palette hue) Q (5 / 2) (scn 0 (-(1 / 6)) y (hh (-dep) y) hue 3).1 (0 - y) (foldX 0 (-(1 / 6)) 5, 0) 2 := by
    refine ⟨sig_five y, by norm_num, by rw [card_pal], own_5 (s := 0) (s' := -(1 / 6)), (inner_j (s := 0) (s' := -(1 / 6)) f5).foll, fun p hp hf ho _ => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (hQ p).1 hp
    rcases own_r (foll_j rg0 rg6 hf) ho with rfl | rfl
    · exact absurd rfl hj
    · refine (good_iff (s := 0) (s' := -(1 / 6)) (v := y) (h := hh (-dep) y) (d := hue) (j := 4)).2 (.inr ?_)
      rw [show hue 4 = 0 from rfl, r0]; show -(3 / 2) - y = _; ring
  have er : (foldX 0 (-(1 / 6)) 5, -(5 / 2) - y) = (foldX 0 (-(1 / 6)) 5, row (0 - y) 2) := Prod.ext rfl (by unfold row; push_cast; ring)
  have m3 : scn 0 (-(1 / 6)) y (hh (-dep) y) hue 3 ∈ Q := hQ.mem (by decide)
  have n3 : Near (foldX 0 (-(1 / 6)) 3) (5 / 2) := near_3 (s := 0) rg6
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨inner_j f5, .inl ⟨hQ.gate f5 fun S hS => sound_call h1 h2 hS, .inl ?_⟩⟩⟩⟩
  rw [hQ.neat rg0 rg6, er]
  have hd : Two.Heed 6 (palette hue) Q (foldX 0 (-(1 / 6)) 5) (foldX 0 (-(1 / 6)) 5, row (0 - y) 2) :=
    ⟨_, base_r, _, m3, n3, _, 2, sg, by unfold row; push_cast; linarith, by linarith, rfl⟩
  exact ⟨⟨_, _, base_r, _, m3, n3, _, 2, sg, rfl⟩, .inl ⟨⟨_, hd⟩, hd⟩⟩

/-- **Follower `5`, of rank `1`, gives a last signal for the rank `2`**, from every place on its way: it goes down to `-11/4`. -/
theorem look_last (h1 : y < -(5 / 2)) (h2 : -(11 / 4) ≤ y) (hQ : Eye 0 0 (hh 0 y) 5 Q) :
    GridStep 1 6 (palette hue) Q (foldX 0 0 5) (foldX 0 0 5, -(11 / 4) - y) := by
  obtain ⟨c1, c2⟩ := calm hQ
  have hI := hQ.ins 1
  change Is _ _ 0 0 y (hh 0 y) dd at hI
  obtain ⟨S, hSd⟩ : ∃ S, S = insert ((foldX 0 0 5, (0 : ℝ)), (1 : Fin 2)) Q := ⟨_, rfl⟩
  rw [← hSd] at hI
  have m : ∀ j, scn 0 0 y (hh 0 y) dd j ∈ S := fun j => (hI _).2 ⟨j, trivial, rfl⟩
  have e5 : scn 0 0 y (hh 0 y) dd 5 = ((foldX 0 0 5, 0), 1) := Prod.ext (Prod.ext rfl (sub_self y)) rfl
  have five : ∀ {p}, p ∈ S → Foll 6 p.1.1 → off (palette hue) (0 - y) p ≠ 0 → p = scn 0 0 y (hh 0 y) dd 5 := fun hp hf hne =>
    (only_five hI hp hf).elim And.left fun h => absurd h.2 hne
  have cal : ∀ {p b}, Calls 6 (palette hue) S (0 - y) p b → off (palette hue) (0 - y) p ≠ 0 := fun hc =>
    hc.2.2.elim (fun h => h.1.ne) fun h => h.1.ne'
  have rk1 : rk (palette hue) 1 = 2 := rk_pal 1
  have leg : Legit 6 (palette hue) S (0 - y) := fun p hp hf b hc l hl hn => by
    rw [five hp hf (cal hc)]; exact (at_base hI hc.1 hl (wide_of_near hn)).2
  have one : OnePattern 6 (palette hue) S (0 - y) := by
    refine ⟨⟨⟨_, m 1, (inner_j (s := 0) (s' := 0) f1).foll, ?_⟩, fun p hp hf => ?_, fun p hp p' hp' hf hf' b hc hc' => ?_⟩, fun p hp p' hp' hf hf' hc hc' => ?_⟩
    · show -(3 / 2) - y = row (0 - y) (rk (palette hue) (dd 1))
      rw [rk_pal, show dd 1 = 0 from rfl]; unfold row; rw [r0]; ring
    · rcases only_five hI hp hf with ⟨rfl, e⟩ | ⟨-, e⟩
      · exact ⟨by rw [e, abs_le]; constructor <;> linarith, fun _ => ⟨_, five_calls h1 hI⟩⟩
      · exact ⟨by rw [e, abs_zero]; norm_num, fun h => absurd e h⟩
    · rw [five hp hf (cal hc), five hp' hf' (cal hc')]
    · rw [five hp hf hc, five hp' hf' hc']
  have read : Reading 6 (palette hue) S (0 - y) := by
    refine ⟨one, .inl leg, fun Ξ' hP _ => ?_⟩
    by_contra hlt
    have a : (1 : Fin 2) = 0 := hP.2 _ (m 0) _ (m 1) (inner_j (s := 0) (s' := 0) f0).foll (inner_j (s := 0) (s' := 0) f1).foll (by
        rw [off_scn, show dd 0 = 1 from rfl, r1]; change -(5 / 2) - y - _ ≠ 0; intro h; exact hlt (by linarith)) (by
        rw [off_scn, show dd 1 = 0 from rfl, r0]; change -(3 / 2) - y - _ ≠ 0; intro h; exact hlt (by linarith))
    exact absurd a (by decide)
  have need : Needs 6 (palette hue) S (0 - y) (foldX 0 0 5) 1 (5 / 2) := by
    have cl := five_closest hI
    rw [e5] at cl
    refine ⟨base_r, cl, _, m 3, by show foldX 0 0 3 = _; rw [fx3]; ring, rfl, ?_⟩
    show 0 - y ≠ row (0 - y) (rk (palette hue) 1)
    rw [rk1]; unfold row; push_cast; intro h; linarith
  have rep : Reply 6 (palette hue) S (foldX 0 0 5) 1 (0 - y) (foldX 0 0 5, -(11 / 4) - y) := by
    refine .inr ⟨fun h => h.2 leg, .inl ⟨⟨⟨_, need⟩, ?_⟩, .inl ⟨⟨fun b hb l hl hn => ?_, fun p hp hf hc => ?_⟩, .inl ⟨⟨_, need, own_5 (s := 0) (s' := 0)⟩, ?_⟩⟩⟩⟩
    · rintro ⟨b, hb, l, hl, hn, hlt, -⟩
      rw [(at_base hI hb hl (wide_of_near hn)).2] at hlt
      exact lt_irrefl _ hlt
    · rw [(at_base hI hb hl (wide_of_near hn)).1]; exact ⟨rfl, .inl rfl⟩
    · by_contra hne
      exact hc (congrArg Prod.snd (five hp hf fun h => hne (sub_eq_zero.1 h)))
    · rw [rk1]; exact Prod.ext rfl (by unfold row; push_cast; ring)
  have base : ∀ {b l}, Base 6 b → l ∈ Q → Wide l.1.1 b → l.1 = (b, 0 - y) := fun hb hl hw =>
    (at_base hI hb (by rw [hSd]; exact Finset.mem_insert_of_mem hl) hw).1
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨inner_j f5, .inl ⟨hQ.gate f5 fun S hS => sound_last h1 h2 hS, .inr ⟨?_, .inr ⟨?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩
  · rw [hQ.neat rg0 rg0]
    rintro ⟨t', b, hb, l, hl, hn, Ξ, k, hk, -⟩
    rw [base hb hl (wide_of_near hn)] at hk
    exact dark rg0 rg0 hb ⟨5, rfl⟩ hk
  · rintro ⟨b, hb, l, hl, hw, hne⟩
    exact hne (congrArg Prod.fst (base hb hl hw))
  · rw [hQ.neat rg0 rg0]; exact ⟨1, mem_pal 1, _, hSd ▸ read⟩
  · rw [hQ.neat rg0 rg0]; exact ⟨1, mem_pal 1, _, hSd ▸ read, hSd ▸ rep⟩

/-- The destination of follower `5` in the plane, when it is called. -/
theorem dest_call (h1 : -(5 / 2) < y) (h2 : y < 0) : worldDest 1 (SevenLowLooks.plc 0 (-(1 / 6)) (hh (-dep) y) 5)
    (othersOf (fun j => (SevenLowLooks.plc 0 (-(1 / 6)) (hh (-dep) y) j, hue j)) 5) = pt (5 / 2) (-(5 / 2)) :=
  SevenLowLooks.dest_of rg0.ok rg6.ok _ 5 (fun _ hQ => look_call h1 h2 hQ) (by show 5 / 2 + (_ - _) = _; ring) (by show -(5 / 2) - y + y = _; ring)

/-- The destination of follower `5` in the plane, when it gives a last signal. -/
theorem dest_last (h1 : y < -(5 / 2)) (h2 : -(11 / 4) ≤ y) : worldDest 1 (SevenLowLooks.plc 0 0 (hh 0 y) 5)
    (othersOf (fun j => (SevenLowLooks.plc 0 0 (hh 0 y) j, hue j)) 5) = pt (5 / 2) (-(11 / 4)) :=
  SevenLowLooks.dest_of rg0.ok rg0.ok _ 5 (fun _ hQ => look_last h1 h2 hQ) (by show 5 / 2 + (_ - _) = _; ring) (by show -(11 / 4) - y + y = _; ring)

end places

/-! ## The events -/

section events

open Dodge (spotX foldX frame_at shape_at)
open SevenLowLooks (hue dep dep_pos dep_gt dep_lt card_pal rk_pal rho r0 r1 Rg rg0 rg6 base_l base_r offs_l offs_r fx2 fx3 inner_j near_2 near_3
  own_4 own_5 f4 f5 fld hts hue_two scn Is lead_j)

/-- The places in the plane. -/
abbrev spots (σ q y : ℝ) : Fin 6 → P := SevenLowLooks.plc 0 σ (hh q y)

/-- Only follower `5` has another height. -/
theorem hh_still {q y y' : ℝ} {i : Fin 6} (hi : i ≠ 5) : hh q y i = hh q y' i := by
  have h : ∀ i : Fin 6, i ≠ 5 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases h i hi with rfl | rfl | rfl | rfl | rfl
  · exact (show hh q y 0 = -(5 / 2) from rfl).trans (show hh q y' 0 = -(5 / 2) from rfl).symm
  · exact (show hh q y 1 = -(3 / 2) from rfl).trans (show hh q y' 1 = -(3 / 2) from rfl).symm
  · exact (show hh q y 2 = 0 from rfl).trans (show hh q y' 2 = 0 from rfl).symm
  · exact (show hh q y 3 = q from rfl).trans (show hh q y' 3 = q from rfl).symm
  · exact (show hh q y 4 = -(3 / 2) from rfl).trans (show hh q y' 4 = -(3 / 2) from rfl).symm

theorem spots_still {σ q y y' : ℝ} {i : Fin 6} (hi : i ≠ 5) : spots σ q y i = spots σ q y' i := by
  exact congrArg (pt (spotX 0 σ i)) (hh_still hi)

/-- The start: all robots rest, and follower `5` is at the height `a`. -/
abbrev start (σ q a : ℝ) (hσ : Rg σ) : SepWorld :=
  ⟨⟨6, 2, hue, spots σ q a⟩, ⟨by show 0 < 6; norm_num, SevenLowLooks.plc_inj rg0.ok hσ.ok _, hue_two⟩⟩

variable {δ σ q a d y y' : ℝ} {hσ : Rg σ}

/-- The states of the runs. -/
abbrev TState (δ : ℝ) := EState (colouredSystem (axesAt δ) 6 2) (Fin 2)

/-- One event, with compass frames; a *Look* at this event leads to a move that stops at the fraction `τ`. -/
def go (q a : ℝ) (hσ : Rg σ) (τ : ℝ) (s : TState δ) (e : Ev 6 P) : TState δ :=
  s.run (progAlg (axesAt δ) program 6 2 (start σ q a hσ).junk) (colouredPaths (axesAt δ) 6 2) (stopAdv τ) e

/-- The robots are at the places `p`, and all but follower `5` rest. -/
def At (s : TState δ) (p : Fin 6 → P) : Prop := (∀ j, s.conf j = ((p j, hue j), hue j)) ∧ ∀ j, j ≠ 5 → s.phase j = .idle

/-- The targets, if follower `5` has the target `y'`. -/
theorem At.aim {s : TState δ} (h : At s (spots σ q y)) (h5 : Two.aimBy program s 5 = pt (5 / 2) y') : Two.aimBy program s = spots σ q y' := by
  funext j
  by_cases hj : j = 5
  · subst hj; exact h5
  · have e : Two.aimBy program s j = (s.conf j).1.1 := by unfold Two.aimBy; rw [h.2 j hj]
    rw [e, h.1 j]
    exact spots_still hj

/-- **One turn of follower `5`**, from `y` by a part of its way to `d`: a *Look*, the *Compute*, and the end of the move at `y'`. -/
theorem turn (τ' τ'' : ℝ) {s : TState δ} (h : At s (spots σ q y)) (hi : s.phase 5 = .idle) (hδ : 0 < δ)
    (hD : worldDest 1 (spots σ q y 5) (othersOf (fun j => (spots σ q y j, hue j)) 5) = pt (5 / 2) d) (h1 : d < y') (h2 : y' + δ ≤ y) :
    ∀ s₁ s₂ s₃, s₁ = go q a hσ ((y - y') / (y - d)) s (.look 5) → s₂ = go q a hσ τ' s₁ (.compute 5) → s₃ = go q a hσ τ'' s₂ (.arrive 5) →
      (At s₁ (spots σ q y) ∧ Two.aimBy program s₁ 5 = pt (5 / 2) y') ∧ (At s₂ (spots σ q y) ∧ Two.aimBy program s₂ 5 = pt (5 / 2) y') ∧
        At s₃ (spots σ q y') ∧ s₃.phase 5 = .idle := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (y - y') / (y - d) := ⟨_, rfl⟩
  rw [← hτ]
  have yd : 0 < y - d := by linarith
  have e : τ * (y - d) = y - y' := by rw [hτ]; exact div_mul_cancel₀ _ yd.ne'
  have hstop : Two.stopBy program δ (stopAdv τ) (fun j => (spots σ q y j, hue j)) 5 = pt (5 / 2) y' := by
    have hl := program_look δ (stopAdv τ) (fun j => (spots σ q y j, hue j)) 5 (stopAdv_ok δ τ)
    have hR : ((stopAdv τ).frames 5).R 0 0 = 1 := by simp [stopAdv, compassFrame]
    rw [hR] at hl
    have hl := hl.trans hD
    rw [← stop_eq (δ := δ) (τ := τ) (p := spots σ q y 5) (D := pt (5 / 2) d) (q := pt (5 / 2) y') (.inr ⟨?_, ?_, ?_, ?_⟩), ← hl]
    · rfl
    · rw [hτ]; exact div_nonneg (by linarith) yd.le
    · rw [hτ, div_lt_one yd]; linarith
    · have hd : dist (spots σ q y 5) (pt (5 / 2) d) = y - d := by
        show dist (pt (5 / 2) y) (pt (5 / 2) d) = _
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt_zero, pt_zero, pt_one, pt_one, dist_self, zero_pow two_ne_zero, zero_add,
          Real.sqrt_sq dist_nonneg, Real.dist_eq, abs_of_pos yd]
      rw [hd, e]; linarith
    · refine (eq_pt ?_ ?_).symm
      · show (pt (5 / 2) y) 0 + τ * ((pt (5 / 2) d) 0 - (pt (5 / 2) y) 0) = _
        rw [pt_zero, pt_zero]; ring
      · show (pt (5 / 2) y) 1 + τ * ((pt (5 / 2) d) 1 - (pt (5 / 2) y) 1) = _
        rw [pt_one, pt_one]; linarith
  rintro s₁ s₂ s₃ rfl rfl rfl
  have hseen : s.seen = fun j => (spots σ q y j, hue j) := funext fun j => congrArg Prod.fst (h.1 j)
  have e1 : go q a hσ τ s (.look 5) = { s with phase := Function.update s.phase 5 (.looked (stopAdv τ) s.seen) } := run_look s (stopAdv τ) 5 hi
  rw [hseen] at e1
  have p1 : (go q a hσ τ s (.look 5)).phase 5 = .looked (stopAdv τ) fun j => (spots σ q y j, hue j) := by
    rw [e1]; simp only [Function.update_self]; rfl
  have a1 : At (go q a hσ τ s (.look 5)) (spots σ q y) :=
    ⟨fun j => by rw [e1]; exact h.1 j, fun j hj => by rw [e1]; exact (Function.update_of_ne hj _ _).trans (h.2 j hj)⟩
  refine ⟨⟨a1, by unfold Two.aimBy; rw [p1]; exact hstop⟩, ?_⟩
  generalize go q a hσ τ s (.look 5) = t₁ at *
  have e2 : go q a hσ τ' t₁ (.compute 5) =
      { conf := Function.update t₁.conf 5 (((t₁.conf 5).1.1, (t₁.conf 5).2), (t₁.conf 5).2),
        phase := Function.update t₁.phase 5 (.moving (Two.stopBy program δ (stopAdv τ) (fun j => (spots σ q y j, hue j)) 5)) } :=
    run_compute t₁ (stopAdv τ) (stopAdv τ') (fun j => (spots σ q y j, hue j)) 5 p1
  rw [hstop] at e2
  have p2 : (go q a hσ τ' t₁ (.compute 5)).phase 5 = .moving (pt (5 / 2) y') := by rw [e2]; simp only [Function.update_self]
  have a2 : At (go q a hσ τ' t₁ (.compute 5)) (spots σ q y) := by
    refine ⟨fun j => ?_, fun j hj => by rw [e2]; exact (Function.update_of_ne hj _ _).trans (a1.2 j hj)⟩
    rw [e2]
    show Function.update t₁.conf 5 _ j = _
    by_cases hj : j = 5
    · subst hj; exact (Function.update_self ..).trans (by rw [a1.1 5]; rfl)
    · exact (Function.update_of_ne hj _ _).trans (a1.1 j)
  refine ⟨⟨a2, by unfold Two.aimBy; rw [p2]⟩, ?_⟩
  generalize go q a hσ τ' t₁ (.compute 5) = t₂ at *
  have e3 : go q a hσ τ'' t₂ (.arrive 5) =
      { conf := Function.update t₂.conf 5 ((pt (5 / 2) y', (t₂.conf 5).1.2), (t₂.conf 5).2),
        phase := Function.update t₂.phase 5 .idle } := run_arrive t₂ (stopAdv τ'') 5 _ p2
  refine ⟨⟨fun j => ?_, fun j hj => by rw [e3]; exact (Function.update_of_ne hj _ _).trans (a2.2 j hj)⟩, by rw [e3]; simp only [Function.update_self]⟩
  rw [e3]
  show Function.update t₂.conf 5 _ j = _
  by_cases hj : j = 5
  · subst hj; exact (Function.update_self ..).trans (by rw [a2.1 5]; rfl)
  · refine ((Function.update_of_ne hj _ _).trans (a2.1 j)).trans ?_
    rw [spots_still hj]

/-- The height of follower `5` after `j` turns. -/
def alt (δ a : ℝ) (j : ℕ) : ℝ := a - j * δ

/-- The events: turns of follower `5`. -/
def evs (t : ℕ) : Ev 6 P := if t % 3 = 0 then .look 5 else if t % 3 = 1 then .compute 5 else .arrive 5

/-- The runs, before they are made fair. -/
def run₀ (δ q a d : ℝ) (hσ : Rg σ) : SepERun (axesAt δ) program (start σ q a hσ).1 (start σ q a hσ).junk :=
  ⟨startConf (axesAt δ) (start σ q a hσ).1, evs,
    fun t => stopAdv ((alt δ a (t / 3) - alt δ a (t / 3 + 1)) / (alt δ a (t / 3) - d))⟩

/-- The start has two colours. -/
theorem start_card : (palette (start σ q a hσ).1.col).card = 2 := card_pal

/-- The rank of a robot at the start. -/
theorem start_rank (i : Fin 6) : rk (palette (start σ q a hσ).1.col) ((start σ q a hσ).1.col i) = rk (palette hue) (hue i) := rfl

section one

variable {r : SepERun (axesAt δ) program (start σ q a hσ).1 (start σ q a hσ).junk} {t : ℕ}

/-- The state is not clean while follower `5` is lower than `-2`. -/
theorem not_clean (h : plc r 1 0 t = fld 0 σ (hh q y)) (hy : y < -2) : ¬ Clean 1 0 (r.posAt t) (aimAt r t) (start σ q a hσ).1.col := by
  intro hc
  have h1 := hc.2 (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩
  refine unsound (S := Finset.univ.image fun i => (((shape 6 1 0 (r.posAt t) i).1 + 0 * ((shape 6 1 0 (aimAt r t) i).1 - (shape 6 1 0 (r.posAt t) i).1),
    (shape 6 1 0 (r.posAt t) i).2 + 0 * ((shape 6 1 0 (aimAt r t) i).2 - (shape 6 1 0 (r.posAt t) i).2)), hue i)) (v := 0) (q := q) hσ (fun p => ?_) hy h1
  have e : ∀ i : Fin 6, (((shape 6 1 0 (r.posAt t) i).1 + 0 * ((shape 6 1 0 (aimAt r t) i).1 - (shape 6 1 0 (r.posAt t) i).1),
      (shape 6 1 0 (r.posAt t) i).2 + 0 * ((shape 6 1 0 (aimAt r t) i).2 - (shape 6 1 0 (r.posAt t) i).2)), hue i) =
      scn 0 σ 0 (hh q (y)) hue i := fun i => by
    have h2 : shape 6 1 0 (r.posAt t) i = fld 0 σ (hh q (y)) i := congrFun h i
    rw [zero_mul, zero_mul, add_zero, add_zero, h2]
    exact Prod.ext (Prod.ext rfl (sub_zero _).symm) rfl
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm.trans (e i)⟩, fun ⟨i, hi⟩ => ⟨i, (e i).trans hi.symm⟩⟩

/-- There is no complete break: leader `2` is at its base point. -/
theorem not_complete (h : plc r 1 0 t = fld 0 σ (hh q y)) : ¬ SevenSpan.Complete r 1 0 t := by
  rintro ⟨_, h1, -⟩
  rw [h] at h1
  have := (h1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (2 : Fin 6))) _ base_l (wide_of_near (near_2 (s' := σ) rg0))).1
  change offs _ (foldX 0 σ 2) = _ at this
  rw [fx2, offs_l] at this; norm_num at this

/-- Only follower `5` has another height. -/
theorem still {i : Fin 6} (hi : i ≠ 5) : fld 0 σ (hh q y) i = fld 0 σ (hh q y') i := by
  unfold fld; rw [hh_still hi]

end one

variable {N : ℕ} (hδ : 0 < δ) (hN : (N + 2) * δ = a - d)
  (hD : ∀ y, d < y → y ≤ a → worldDest 1 (spots σ q y 5) (othersOf (fun j => (spots σ q y j, hue j)) 5) = pt (5 / 2) d)
include hδ hN

theorem alt_mem {j : ℕ} (hj : j ≤ N + 1) : d < alt δ a j ∧ alt δ a j ≤ a := by
  have h1 : (j : ℝ) ≤ N + 1 := by exact_mod_cast hj
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  unfold alt; constructor <;> nlinarith

include hD

/-- **Turn `j` of the run.** -/
theorem run_turn (j : ℕ) (hj : j ≤ N) (hA : At ((run₀ δ q a d hσ).state (3 * j)) (spots σ q (alt δ a j)))
    (hi : ((run₀ δ q a d hσ).state (3 * j)).phase (5 : Fin 6) = .idle) :
    (At ((run₀ δ q a d hσ).state (3 * j + 1)) (spots σ q (alt δ a j)) ∧
        Two.aimBy program ((run₀ δ q a d hσ).state (3 * j + 1)) (5 : Fin 6) = pt (5 / 2) (alt δ a (j + 1))) ∧
      (At ((run₀ δ q a d hσ).state (3 * j + 2)) (spots σ q (alt δ a j)) ∧
        Two.aimBy program ((run₀ δ q a d hσ).state (3 * j + 2)) (5 : Fin 6) = pt (5 / 2) (alt δ a (j + 1))) ∧
      At ((run₀ δ q a d hσ).state (3 * (j + 1))) (spots σ q (alt δ a (j + 1))) ∧
        ((run₀ δ q a d hσ).state (3 * (j + 1))).phase (5 : Fin 6) = .idle := by
  obtain ⟨m1, m2⟩ := alt_mem hδ hN (j := j) (by omega)
  obtain ⟨m3, -⟩ := alt_mem hδ hN (j := j + 1) (by omega)
  have gap : alt δ a (j + 1) + δ ≤ alt δ a j := by unfold alt; push_cast; linarith
  refine turn (a := a) (hσ := hσ) ((alt δ a ((3 * j + 1) / 3) - alt δ a ((3 * j + 1) / 3 + 1)) / (alt δ a ((3 * j + 1) / 3) - d))
    ((alt δ a ((3 * j + 2) / 3) - alt δ a ((3 * j + 2) / 3 + 1)) / (alt δ a ((3 * j + 2) / 3) - d)) hA hi hδ (hD _ m1 m2) m3 gap _ _ _ ?_ ?_ ?_
  · show go q a hσ ((alt δ a (3 * j / 3) - alt δ a (3 * j / 3 + 1)) / (alt δ a (3 * j / 3) - d)) _ (evs (3 * j)) = _
    rw [show 3 * j / 3 = j by omega, show evs (3 * j) = .look 5 from ite_eq_left (by omega)]
  · show go q a hσ _ _ (evs (3 * j + 1)) = _
    rw [show evs (3 * j + 1) = .compute 5 from (ite_eq_right (by omega)).trans (ite_eq_left (by omega))]
  · show go q a hσ _ _ (evs (3 * j + 2)) = _
    rw [show evs (3 * j + 2) = .arrive 5 from (ite_eq_right (by omega)).trans (ite_eq_right (by omega))]
    rfl

theorem run_start (j : ℕ) (hj : j ≤ N + 1) : At ((run₀ δ q a d hσ).state (3 * j)) (spots σ q (alt δ a j)) ∧
    ((run₀ δ q a d hσ).state (3 * j)).phase (5 : Fin 6) = .idle := by
  induction j with
  | zero =>
    have e : alt δ a 0 = a := by unfold alt; push_cast; ring
    rw [e]
    exact ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, rfl⟩
  | succ j ih => exact (run_turn hδ hN hD j (by omega) (ih (by omega)).1 (ih (by omega)).2).2.2

/-- **The whole run**: `j` turns are over before time `3 j + 3`, and the target is one turn ahead from the *Look* on. -/
theorem run_all {t : ℕ} (ht : t ≤ 3 * N + 1) : At ((run₀ δ q a d hσ).state t) (spots σ q (alt δ a (t / 3))) ∧
    Two.aimBy program ((run₀ δ q a d hσ).state t) = spots σ q (alt δ a ((t + 2) / 3)) := by
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 3 ∧ t = 3 * j + i := ⟨t / 3, t % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have S := run_start (hσ := hσ) hδ hN hD j (by omega)
  have T := run_turn (hσ := hσ) hδ hN hD j (by omega) S.1 S.2
  interval_cases i
  · rw [show (3 * j + 0) / 3 = j by omega, show (3 * j + 0 + 2) / 3 = j by omega]
    refine ⟨S.1, S.1.aim ?_⟩
    have e : Two.aimBy program ((run₀ δ q a d hσ).state (3 * j)) (5 : Fin 6) = (((run₀ δ q a d hσ).state (3 * j)).conf (5 : Fin 6)).1.1 := by
      unfold Two.aimBy; rw [S.2]
    exact e.trans (congrArg (fun c => c.1.1) (S.1.1 5))
  · rw [show (3 * j + 1) / 3 = j by omega, show (3 * j + 1 + 2) / 3 = j + 1 by omega]
    exact ⟨T.1.1, T.1.1.aim T.1.2⟩
  · rw [show (3 * j + 2) / 3 = j by omega, show (3 * j + 2 + 2) / 3 = j + 1 by omega]
    exact ⟨T.2.1.1, T.2.1.1.aim T.2.1.2⟩

/-- **An admitted run with these states**, in grid units. -/
theorem exists_run : ∃ r : SepERun (axesAt δ) program (start σ q a hσ).1 (start σ q a hσ).junk, EAdmitted (axesAt δ) (start σ q a hσ).1 r ∧
    ∀ t ≤ 3 * N + 1, (r.posAt t = spots σ q (alt δ a (t / 3)) ∧ aimAt r t = spots σ q (alt δ a ((t + 2) / 3))) ∧
      plc r 1 0 t = fld 0 σ (hh q (alt δ a (t / 3))) ∧ tgt r 1 0 t = fld 0 σ (hh q (alt δ a ((t + 2) / 3))) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = run₀ δ q a d hσ := ⟨_, rfl⟩
  have hs := glue_state r₀ (3 * N + 1) tailEv (fun _ => stopAdv 1)
  let r₁ : SepERun (axesAt δ) program (start σ q a hσ).1 (start σ q a hσ).junk := glue r₀ (3 * N + 1) tailEv (fun _ => stopAdv 1)
  refine ⟨r₁, ⟨by show r₀.c₀ = _; rw [hr₀]; rfl, glue_fair r₀ _ _, glue_adv r₀ _ _ _ _
    (fun k => by rw [hr₀]; exact stopAdv_ok δ _) fun _ => stopAdv_ok δ 1⟩, fun t ht => ?_⟩
  obtain ⟨A, B⟩ := run_all (hσ := hσ) hδ hN hD ht
  rw [← hr₀] at A B
  have p : r₁.posAt t = spots σ q (alt δ a (t / 3)) := by
    funext i
    exact (congrArg (fun s : TState δ => (s.conf i).1.1) (hs t ht)).trans (congrArg (fun c => c.1.1) (A.1 i))
  have g : aimAt r₁ t = spots σ q (alt δ a ((t + 2) / 3)) := by
    funext i
    exact (congrArg (fun s : TState δ => Two.aimBy program s i) (hs t ht)).trans (congrFun B i)
  refine ⟨⟨p, g⟩, ?_, ?_⟩
  · show shape 6 1 0 _ = _; rw [p]; exact SevenLowLooks.shape_plc rg0.ok hσ.ok _
  · show shape 6 1 0 _ = _; rw [g]; exact SevenLowLooks.shape_plc rg0.ok hσ.ok _

/-- **The run is a stretch**: all premises of `mate_floor` hold at time `0` for `B = -1/3`, leader `3` and the followers `5` and `4`; the start is not over, and no
event `Ends` occurs.  Follower `5` takes a new target at the times `0, 3, …, 3 N`, each time by `δ` below its place. -/
theorem exists_stretch (hq : -(1 / 3) ≤ q) (ha : a < -2) (hd : -(17 / 6) ≤ d) :
    ∃ r : SepERun (axesAt δ) program (start σ q a hσ).1 (start σ q a hσ).junk, EAdmitted (axesAt δ) (start σ q a hσ).1 r ∧
      Stretch r 1 0 (5 / 2) (-(1 / 3)) (3 : Fin 6) (5 : Fin 6) (4 : Fin 6) (5 : Fin 6) 0 (3 * N) ∧
      ∀ j ≤ N, New r 1 0 (5 : Fin 6) (3 * j) ∧ ∃ y y', y' < y ∧ d < y' ∧ y ≤ a ∧
        plc r 1 0 (3 * j) = fld 0 σ (hh q y) ∧ tgt r 1 0 (3 * j) = fld 0 σ (hh q y) ∧ tgt r 1 0 (3 * j + 1) = fld 0 σ (hh q y') := by
  obtain ⟨r, hr, H⟩ := exists_run (hσ := hσ) hδ hN hD
  have mono : ∀ {i j : ℕ}, i ≤ j → alt δ a j ≤ alt δ a i := fun {i j} h => by
    have : (i : ℝ) ≤ j := by exact_mod_cast h
    unfold alt; nlinarith
  have strict : ∀ j : ℕ, alt δ a (j + 1) < alt δ a j := fun j => by unfold alt; push_cast; linarith
  have P : ∀ t ≤ 3 * N + 1, plc r 1 0 t = fld 0 σ (hh q (alt δ a (t / 3))) := fun t ht => (H t ht).2.1
  have T : ∀ t ≤ 3 * N + 1, tgt r 1 0 t = fld 0 σ (hh q (alt δ a ((t + 2) / 3))) := fun t ht => (H t ht).2.2
  have news : ∀ j ≤ N, New r 1 0 (5 : Fin 6) (3 * j) := fun j hj h => by
    have h := congrArg Prod.snd h
    rw [T (3 * j + 1) (by omega), T (3 * j) (by omega), show (3 * j + 1 + 2) / 3 = j + 1 by omega, show (3 * j + 2) / 3 = j by omega] at h
    exact (strict j).ne h
  have others : ∀ i : Fin 6, i ≠ 5 → ∀ v < 3 * N, ¬ New r 1 0 i v := fun i hi v hv h => by
    refine h ?_
    rw [T (v + 1) (by omega), T v (by omega)]
    exact still hi
  have z : (0 + 2) / 3 = 0 := by norm_num
  have a0 : alt δ a 0 = a := by unfold alt; push_cast; ring
  have P0 : plc r 1 0 0 = fld 0 σ (hh q a) := by have := P 0 (by omega); rwa [Nat.zero_div, a0] at this
  have T0 : tgt r 1 0 0 = fld 0 σ (hh q a) := by have := T 0 (by omega); rwa [z, a0] at this
  have w3 : Wide (foldX 0 σ 3) (5 / 2) := wide_of_near (near_3 (s := 0) hσ)
  have cp : ((palette (start σ q a hσ).1.col).card : ℝ) = 2 := by rw [start_card]; norm_num
  have r4 : (rk (palette (start σ q a hσ).1.col) ((start σ q a hσ).1.col (4 : Fin 6)) : ℝ) = 1 := by
    rw [start_rank, rk_pal, show hue 4 = 0 from rfl]; exact r0
  refine ⟨r, hr, ⟨Nat.zero_le _, fun t ht => ⟨fun hc => ?_, ?_⟩, ?_, ?_, (show (4 : Fin 6) ≠ 5 by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, news N le_rfl, fun v _ hv => ?_⟩,
    fun j hj => ⟨news j hj, _, _, strict j, (alt_mem hδ hN (by omega)).1, (alt_mem hδ hN (j := j) (by omega)).2, ?_, ?_, ?_⟩⟩
  · exact not_clean (P t (by omega)) (lt_of_le_of_lt (alt_mem hδ hN (j := t / 3) (by omega)).2 ha) hc
  · exact not_complete (P t (by omega))
  · rw [P0]; exact ⟨base_r, w3⟩
  · rw [P0]; show offs (5 / 2) (foldX 0 σ 3) ≤ 0; rw [fx3, offs_r]; linarith [hσ.2]
  · rw [P0]; exact inner_j (s := 0) (s' := σ) f5
  · rw [P0]; exact own_5 (s := 0) (s' := σ)
  · rw [P0, T0]
    refine ⟨le_rfl, ?_, ?_⟩ <;> show a + 3 / 4 < q <;> linarith
  · rw [P0]; exact inner_j (s := 0) (s' := σ) f4
  · rw [P0]; exact own_4 (s := 0) (s' := σ)
  · rw [P0, T0]
  · rw [P0, T0]; exact ⟨hq, hq⟩
  · rw [T0]; show row _ _ ≤ a
    have h1 : d ≤ a := (alt_mem hδ hN (j := 0) (by omega)).1.le.trans (alt_mem hδ hN (j := 0) (by omega)).2
    unfold row; rw [cp]; linarith
  · rw [T0]; show row _ _ ≤ (-(3 / 2) : ℝ)
    unfold row; rw [cp, r4]; norm_num
  · rw [P (3 * N) (by omega)]; exact inner_j (s := 0) (s' := σ) f5
  · rintro ((h | h) | h | h)
    · exact others 3 (by decide) v hv h.1
    · have h := h.2
      rw [P v (by omega), T (v + 1) (by omega)] at h
      exact absurd h (not_lt.2 (mono (by omega)))
    · exact others 3 (by decide) v hv h.1
    · exact others 4 (by decide) v hv h.1
  · rw [P (3 * j) (by omega), show 3 * j / 3 = j by omega]
  · rw [T (3 * j) (by omega), show (3 * j + 2) / 3 = j by omega]
  · rw [T (3 * j + 1) (by omega), show (3 * j + 1 + 2) / 3 = j + 1 by omega]

end events

/-! ## No bound for the two counts -/

section counts

open SevenLowLooks (hue dep dep_lt card_pal rk_pal rho Rg rg0 rg6 base_l base_r sig_far_r lead_j fld fx2 fx3)

/-- The start of the run with many calls: leader `3` stands on the signal point for follower `5` and the rank `2`; follower `5` has the rank `1`. -/
abbrev callStart : SepWorld := start (-(1 / 6)) (-dep) (-(9 / 4)) rg6

/-- The start of the run with many last phases: both leaders at their base points. -/
abbrev lastStart : SepWorld := start 0 0 (-(21 / 8)) rg0

theorem start_frame {σ q a : ℝ} (hσ : Rg σ) : IsFrame (start σ q a hσ).1.n 1 0 (Finset.univ.image (start σ q a hσ).1.start) :=
  Dodge.frame_at rg0.ok hσ.ok _

theorem start_colours {σ q a : ℝ} (hσ : Rg σ) : ∃ i j, (start σ q a hσ).1.col i ≠ (start σ q a hσ).1.col j := by
  show ∃ i j, hue i ≠ hue j; decide

/-- A property that holds at the times `0, 3, …, 3 (N - 1)` is counted at least `N` times before `3 N`. -/
theorem count_turns {P : ℕ → Prop} {N : ℕ} (h : ∀ j < N, P (3 * j)) : N ≤ ((Finset.Ico 0 (3 * N)).filter P).card := by
  have e : ((Finset.range N).image fun j => 3 * j).card = N := by
    rw [Finset.card_image_of_injective _ fun i j h => by simpa using h, Finset.card_range]
  refine e.symm.le.trans (Finset.card_le_card fun t ht => ?_)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
  have hj := Finset.mem_range.1 hj
  exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩, h j hj⟩

/-- **The calls for a wrong rank have no bound**: from one idle start that is a frame, for every `N` there are a least move `δ` and an admitted, so fair, run in which
the premises of `mate_floor` hold, no event `Ends` occurs, and `f` is called at least `N` times for a rank larger than its own. -/
theorem many_calls (N : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∃ r : SepERun (axesAt δ) program callStart.1 callStart.junk, EAdmitted (axesAt δ) callStart.1 r ∧
    Stretch r 1 0 (5 / 2) (-(1 / 3)) (3 : Fin 6) (5 : Fin 6) (4 : Fin 6) (5 : Fin 6) 0 (3 * N) ∧
    N ≤ calls r 1 0 (5 / 2) (3 : Fin 6) (5 : Fin 6) 0 (3 * N) := by
  have n0 : (0 : ℝ) < N + 2 := by positivity
  refine ⟨1 / 4 / (N + 2), by positivity, ?_⟩
  obtain ⟨r, hr, H, K⟩ := exists_stretch (σ := -(1 / 6)) (q := -dep) (a := -(9 / 4)) (d := -(5 / 2)) (hσ := rg6) (N := N) (δ := 1 / 4 / (N + 2))
    (by positivity) (by field_simp; norm_num) (fun y h1 h2 => dest_call h1 (by linarith)) (by linarith [dep_lt]) (by norm_num) (by norm_num)
  refine ⟨r, hr, H, count_turns fun j hj => ⟨(K j hj.le).1, 0, 2, ?_, ?_, ?_⟩⟩
  · rw [start_rank, rk_pal]; decide
  · exact start_card.ge
  · obtain ⟨y, y', -, -, -, h, -, -⟩ := (K j hj.le).2
    rw [h]; exact sig_far_r rfl

/-- **The last phases that lower `f` have no bound**, in the same sense, from another idle start; and in this run they lower `f` by at most `1/8` in all. -/
theorem many_lasts (N : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∃ r : SepERun (axesAt δ) program lastStart.1 lastStart.junk, EAdmitted (axesAt δ) lastStart.1 r ∧
    Stretch r 1 0 (5 / 2) (-(1 / 3)) (3 : Fin 6) (5 : Fin 6) (4 : Fin 6) (5 : Fin 6) 0 (3 * N) ∧
    N ≤ lows r 1 0 (5 : Fin 6) 0 (3 * N) ∧ fall r 1 0 (5 : Fin 6) 0 (3 * N) ≤ 1 / 8 := by
  have n0 : (0 : ℝ) < N + 2 := by positivity
  refine ⟨1 / 8 / (N + 2), by positivity, ?_⟩
  obtain ⟨r, hr, H, K⟩ := exists_stretch (σ := 0) (q := 0) (a := -(21 / 8)) (d := -(11 / 4)) (hσ := rg0) (N := N) (δ := 1 / 8 / (N + 2))
    (by positivity) (by field_simp; norm_num) (fun y h1 h2 => dest_last (by linarith) h1.le) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨r, hr, H, ?_, ?_⟩
  swap
  · have h := H.fall_le (by positivity) hr (by show 5 ≤ 6; norm_num) (start_colours _) (start_frame _)
    obtain ⟨y, y', -, -, h1, h2, h3, -⟩ := (K 0 N.zero_le).2
    obtain ⟨z, z', h4, h5, -, -, h6, -⟩ := (K N le_rfl).2
    rw [Nat.mul_zero] at h3
    rw [h3, h6] at h
    exact h.trans (show y - z ≤ 1 / 8 by linarith)
  refine count_turns fun j hj => ⟨(K j hj.le).1, fun b l hl => ?_, ?_⟩
  · obtain ⟨y, y', -, -, -, h, -, -⟩ := (K j hj.le).2
    rw [h] at hl ⊢
    rcases lead_j rg0 rg0 hl.1 hl.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show Dodge.foldX 0 0 2 = _; rw [fx2]; ring
    · show Dodge.foldX 0 0 3 = _; rw [fx3]; ring
  · obtain ⟨y, y', h1, -, -, h, -, h'⟩ := (K j hj.le).2
    rw [h, h']; exact h1

/-- **No function of the start bounds the number of calls for a wrong rank** (item (1) of task 7267): not `n`, the number of colours, or the places.  So the count `N` of
`SevenAfterPhase.phase_floor` is no uniform constant. -/
theorem no_call_bound (F : SepWorld → ℕ) : ¬ ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
    ∀ b ≠ 0, ∀ B l f g h s u, Stretch r α c b B l f g h s u → calls r α c b l f s u ≤ F w := by
  intro H
  obtain ⟨δ, hδ, r, hr, hS, h⟩ := many_calls (F callStart + 1)
  have := H δ hδ callStart (by show 5 ≤ 6; norm_num) (start_colours _) r hr 1 0 (start_frame _) _ (by norm_num) _ _ _ _ _ _ _ hS
  omega

/-- **No function of the start bounds the number of last phases that lower `f`**: so the count `M` of `phase_floor`, `mate_floor`, `place_floor` and `old_floor` is no
uniform constant.  `Stretch.fall_floor` does without it. -/
theorem no_last_bound (F : SepWorld → ℕ) : ¬ ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
    ∀ b ≠ 0, ∀ B l f g h s u, Stretch r α c b B l f g h s u → lows r α c f s u ≤ F w := by
  intro H
  obtain ⟨δ, hδ, r, hr, hS, h⟩ := many_lasts (F lastStart + 1)
  have := H δ hδ lastStart (by show 5 ≤ 6; norm_num) (start_colours _) r hr 1 0 (start_frame _) _ (by norm_num) _ _ _ _ _ _ _ hS
  omega

end counts

end SevenWrongCalls

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
