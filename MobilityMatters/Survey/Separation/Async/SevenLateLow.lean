module

public import MobilityMatters.Survey.Separation.Async.SevenAfterWrong

@[expose] public section

/-!
# `Rich` teams from any `OnRows` start: the common height is read all the time, and the start gets over (our revised program, seventh revision)

Hub task 7396, after task 7390 (`SevenAfterWrong`).  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals, p. 188), never about the printed program: nothing here says
that the paper is right or wrong.  No survey row is booked.

## Results (even `n`, `Rich` teams, admitted runs from a frame, all `OnRows` starts)

`SevenAfterWrong` asks for a follower at least `5/4` below `Ξ` at the start.  Here this hypothesis is gone; the leaders may be anywhere.

* `reads_open` (item 1): as long as the start is open every sound view, signal, pattern and homecoming gives the height `Ξ`
  (`SevenRowsNear.Reads`), and the followers are between the lowest row and `Ξ`.
* `high_run`: the state behind it.  Until the first time at which a follower is `5/4` below `Ξ` the state is `High`, from then on `Later`.
* `over_or_rests`: after `rowsEpochs n N = (2 N + 4) + SevenAfterWrong.restEpochs n N` epochs from the frame the start is over, or `Rests` holds from
  then on.
* `over_from_frame` (item 2): within `openEpochs n N size` epochs from the frame the start is over.

## Why

**Before a follower is low** (`High`).  A follower is called down only if all followers of its half that are nearer to the leader are exactly on
their rows (`SevenRowsNear.reads_call`), and rows are low.  So only the nearest follower `q` of a half (`First`) can be called, and only from a signal
point for `q` (`called_point`).  Until then nothing is asked of the leader but that its way does not call `q` and another follower wrongly
(`Lone`).  After the call the leader is at a place of the list `After`: `look_go` lists the ways that a leader can choose while no follower is low,
and from such a place each of them stays in the list, and is flat if it meets a wrong signal point of another follower (`Go.sinks`).

**When the first follower is low** (`High.later`) the way of a leader calls only `q` wrongly, or it is flat, or `q` is not called yet; these are cases
of `Mode`.

**After that** (`Later`) the proof is the one of `SevenAfterWrong.AfterCall`, with `q` as a free exception.  A follower other than `q` can be called to a
wrong row only while `q` is on its row; then the way is flat (`Mode.wrong`), and at one height there is one wrong signal point.  So at most one
follower of a half other than `q` is called to a wrong row.  With the one that is on its way there are two exceptions, and `q` does not count since it is
not `Far` (`First.not_far`), so the places are `SevenAfterWrong.Firm`.

**The end** (`Going`).  `SevenGoodForever` excludes a homecoming later than `2 N + 4` epochs after the frame, unless the rows are reached before.
Without a homecoming the followers reach the rows as in `SevenRichRests.Kept.close`.  Then a follower is low for good, and the rest is as in
`SevenAfterWrong`.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| All statements named above | PROVED here, for our revised program |
| `D : Even` (even `n ≥ 5`, admitted run, two colours), `hFr : IsFrame`, `hR : Rich` (so `n ≥ 18`) | hypotheses of `high_run`, `reads_open`, `over_or_rests`, `over_from_frame` |
| `h0 : OnRows` at time `0` | hypothesis of the same four theorems |
| `hOv` (open up to `T`) | hypothesis of `high_run`, `reads_open`; not of `over_or_rests`, `over_from_frame` |
| `hhigh` (no follower `5/4` below `Ξ` at time `0`) | hypothesis of `high_run` only |
| `hH` (heights of the frame within `H`), `hN` (size of `N`), `hE`, `hT` (epochs) | hypotheses of `over_or_rests` and `over_from_frame` (`hT` only of the first) |
| `High`, `Later`, `Going` | states, structures proved along the run (`High.init`, `High.next`, `High.later`, `Later.next`, `going`), not assumptions of a result |
| Teams that are not `Rich` | NOT PROVED, see below |
| Theorem 2 of the paper | NOT STATED here |

**Search** before the proof (C++, all rules literally, idle starts with all followers on `Ξ` or one of a half between `Ξ` and `Ξ - 5/4`, random
schedulers, about 12 CPU-minutes): `n = 18` with two and four colours and `n = 20` with three, 102423 runs in the three long searches, 1032 with a
wrong call.  No half had a second far follower called wrongly, `Fixed` never failed, and all runs were over within 8 epochs.  The theorems do not use it.

## Teams that are not `Rich` (item 3, stated and not proved)

Later (task 7401): the lemmas `High.next_reads`, `High.later`, `Later.next_reads` and `over_of_going` ask for `Reads` and the weaker `SevenRowGroups.Varied`
instead of `Rich`; `SevenNotRich.lean` uses them for a larger class of teams, and refutes `Reads` for a class of small ones.  What follows is the
state of task 7396.

The lemmas on one *Look* (`look_go`, `Go.sinks`, `Go.passes`, `called_point`) do not ask for `Rich`; they ask for `Reads`, and for the nearest follower
of a half.  `Rich` is used in two places: a nearest follower exists (`first_ex`), and `Reads` follows from the state, by
`SevenRichRests.fixed_of_one` before a follower is low and by `SevenAfterWrong.rich_spots` after it.  Both count followers in place: with up to two
exceptions in a half, a follower of each of two colours must be left.  With fewer than three far followers of a second colour in a half this count
fails, so another height may fit a view.  Whether that happens in a run is not decided here.  For such teams `Reads` needs another proof, and
`SevenNotFull.over_of_rests`, which ends the start, is for `Rich` teams too.

## What still separates this from the row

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

namespace SevenLateLow

open Settle (Cells le_mix mix_le)
open SevenReturns (offs_mix offs_inj offs_out offs_half unsound_goes)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd Looking)
open SevenCalls (Even)
open SevenRowGroups (Fol Far Ex Rich Varied colOf Calm Shows fol_iff at_col on_col dist_inj half_pos part_zero shows_lead foll_far sig_point sig_shift
  sg sg_point fol_of offs_base ne_zero quiet_ray Close)
open SevenRowCalm (AtRow Wrong)
open SevenHeightReach (Tame)
open SevenRowsNear
open SevenRichRests (foll_event')
open SevenAfterWrong

/-! ## The nearest follower of a half and its signal points -/

section grid

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ b Ξ β y : ℝ} {f g i q : Fin n}
  {Q : GridView m} {p z D s : ℝ × ℝ} {a : Fin m} {k k' : ℕ}

/-- `q` is the follower of the half of `b` that is nearest to `b`. -/
def First (e : Fin n ≃ Fin n) (b : ℝ) (q : Fin n) : Prop :=
  (Fol e q ∧ Own b (colOf e q)) ∧ ∀ f, Fol e f → Own b (colOf e f) → |colOf e q - b| ≤ |colOf e f - b|

theorem first_ex (hR : Varied e col) (hb : Base n b) (i : Fin n) : ∃ q, First e b q := by
  obtain ⟨g, -, -, -, h1, -⟩ := hR.two hb i
  obtain ⟨q, h2, h3⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Fol e f ∧ Own b (colOf e f)) (fun f => |colOf e f - b|)
    ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.1.1, h1.2⟩⟩
  exact ⟨q, (Finset.mem_filter.1 h2).2, fun f hf ho => h3 f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf, ho⟩)⟩

theorem First.lt (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (h : First e b q) (hf : Fol e f) (ho : Own b (colOf e f)) (hne : f ≠ q) :
    |colOf e q - b| < |colOf e f - b| :=
  lt_of_le_of_ne (h.2 f hf ho) fun h' => hne (dist_inj hn hodd hb h').symm

/-- The nearest follower of a half is not far. -/
theorem First.not_far (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (h : First e b q) : ¬ Ex e col b q := fun ⟨⟨_, h1⟩, ho⟩ => by
  obtain ⟨g, g1, -, g2⟩ := h1 b hb
  by_cases hg : Own b (colOf e g)
  · exact absurd (h.2 g g1 hg) (not_le.2 g2)
  have h0 := half_pos hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have range : ∀ f, -half n ≤ colOf e f ∧ colOf e f ≤ half n := fun f => by
    have h1 : (0 : ℝ) ≤ ((e f : Fin n) : ℕ) := Nat.cast_nonneg _
    have h2 : (((e f : Fin n) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (e f).isLt
    unfold colOf
    constructor <;> linarith
  obtain ⟨r1, r2⟩ := range q
  obtain ⟨r3, r4⟩ := range g
  unfold Own at ho hg
  rcases (base_even hodd).1 hb with rfl | rfl
  · have a1 : 0 ≤ colOf e q := by by_contra h; nlinarith
    have a2 : colOf e g < 0 := by by_contra h; exact hg (mul_nonneg (not_lt.1 h) h0.le)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at g2
    linarith
  · have a1 : colOf e q ≤ 0 := by by_contra h; nlinarith
    have a2 : 0 < colOf e g := by by_contra h; exact hg (by nlinarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at g2
    linarith

/-- The point `p` calls the follower `f` to the row of its rank or a lower row. -/
def Point (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (f : Fin n) (p : ℝ × ℝ) : Prop :=
  ∃ k, rk (palette col) (col f) ≤ k ∧ k ≤ (palette col).card ∧ p = sig n (palette col).card b Ξ (colOf e f) k

/-- A signal point calls one follower. -/
theorem sig_one (hb : Base n b) (hf : Fol e f) (ho : Own b (colOf e f)) (hg : Fol e g) (ho' : Own b (colOf e g)) (k1 : 1 ≤ k)
    (k2 : k ≤ (palette col).card) (k1' : 1 ≤ k') (k2' : k' ≤ (palette col).card)
    (h : sig n (palette col).card b Ξ (colOf e f) k = sig n (palette col).card b Ξ (colOf e g) k') : f = g := by
  obtain ⟨-, h4, -⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := (colOf e f, 0)) (T' := (colOf e g, 0)) hb
    (on_col f) (on_col g) ⟨rfl, k1, k2, ho, foll_far hf hb, by simp⟩ ⟨h, k1', k2', ho', foll_far hg hb, by simp⟩
  exact SevenRowGroups.col_inj h4

/-- A signal to a lower row is at a lower point. -/
theorem sig_anti (hb : Base n b) (hf : Fol e f) (ho : Own b (colOf e f)) {κ : ℕ} (k1 : 1 ≤ k) (hk : k ≤ k') (k2 : k' ≤ κ) :
    (sig n κ b Ξ (colOf e f) k').2 ≤ (sig n κ b Ξ (colOf e f) k).2 := by
  obtain ⟨j, s, ha, ha2, hs, hv⟩ := col_offset hb (on_col f) ho (foll_far hf hb)
  rw [hv, sig_eval n κ b Ξ k ha hs, sig_eval n κ b Ξ k' ha hs]
  have t1 := theta_mem ha ha2 k1 (hk.trans k2)
  have t2 := theta_mem ha ha2 (k1.trans hk) k2
  have hle : theta n κ j k ≤ theta n κ j k' := by
    unfold theta
    refine mul_le_mul_of_nonneg_right (by have : (k : ℝ) ≤ k' := by exact_mod_cast hk
                                          linarith) (by positivity)
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [t1.1, Real.pi_pos]) t2.2.le hle
  show Ξ - _ / 3 ≤ Ξ - _ / 3
  linarith

theorem Point.spec (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Fol e f) (ho : Own b (colOf e f)) (h : Point e col b Ξ f p) :
    offs b p.1 < 0 ∧ Ξ - 1 / 3 ≤ p.2 ∧ p.2 ≤ (sg e col b Ξ f).2 ∧ (offs b p.1) ^ 2 + (Ξ - p.2) ^ 2 = 1 / 9 := by
  obtain ⟨k, k1, k2, rfl⟩ := h
  have k0 := rk_pos (mem_palette col f)
  obtain ⟨a1, -, a3, a4⟩ := sig_point (Ξ := Ξ) hn hodd hb (on_col f) ho (foll_far hf hb) (k0.trans k1) k2
  exact ⟨a1, a3, sig_anti hb hf ho k0 k1 k2, a4⟩

theorem Point.wrong (hb : Base n b) (hq : Fol e q ∧ Own b (colOf e q)) (h : Point e col b Ξ q p) (hw : Wrong e col b Ξ f p) : f = q := by
  obtain ⟨k, k1, k2, rfl⟩ := h
  obtain ⟨h1, h2, k', k1', k2', -, h3⟩ := hw
  exact (sig_one hb hq.1 hq.2 h1 h2 ((rk_pos (mem_palette col q)).trans k1) k2 k1' k2' h3).symm

/-! ## Where a leader can be after its nearest follower was called, while no follower is low -/

/-- **The places of the leader of `b` after its nearest follower `q` was called to its row or below**: outside its base while some follower is
`3/4` below the right signal point of `q`; `3/4` above some follower that is as low; outside the disc of the signals and not above that point; on a signal
point of `q`; or below all signal points. -/
def After (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (x : Fin n → ℝ × ℝ) (q : Fin n) (p : ℝ × ℝ) : Prop :=
  (0 ≤ offs b p.1 ∧ ∃ j, Fol e j ∧ (x j).2 + 3 / 4 < (sg e col b Ξ q).2) ∨
  (∃ j, Fol e j ∧ (x j).2 + 3 / 4 < (sg e col b Ξ q).2 ∧ (x j).2 + 3 / 4 < p.2) ∨
  (offs b p.1 < 0 ∧ 1 / 9 < (offs b p.1) ^ 2 + (Ξ - p.2) ^ 2 ∧ p.2 ≤ (sg e col b Ξ q).2) ∨ Point e col b Ξ q p ∨ p.2 < Ξ - 1 / 3

/-- The whole way of the leader is at such places, and if a signal point on it calls another follower than `q` to a wrong row, the way is flat. -/
def Sinks (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (x : Fin n → ℝ × ℝ) (q : Fin n) (p z : ℝ × ℝ) : Prop :=
  (∀ β, 0 ≤ β → β ≤ 1 → After e col b Ξ x q (partWay p z β)) ∧
    ∀ f β, 0 ≤ β → β ≤ 1 → f ≠ q → Wrong e col b Ξ f (partWay p z β) → z.2 = p.2

theorem After.mono (hx : ∀ j, Fol e j → (x' j).2 ≤ (x j).2) (h : After e col b Ξ x q p) : After e col b Ξ x' q p := by
  rcases h with ⟨h, j, hj, h1⟩ | ⟨j, hj, h1, h2⟩ | h | h | h
  · exact .inl ⟨h, j, hj, by linarith [hx j hj]⟩
  · exact .inr (.inl ⟨j, hj, by linarith [hx j hj], by linarith [hx j hj]⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

theorem Sinks.mono (hx : ∀ j, Fol e j → (x' j).2 ≤ (x j).2) (h : Sinks e col b Ξ x q p z) : Sinks e col b Ξ x' q p z :=
  ⟨fun β b0 b1 => (h.1 β b0 b1).mono hx, h.2⟩

theorem Sinks.start (h : Sinks e col b Ξ x q p z) : After e col b Ξ x q p := by
  have := h.1 0 le_rfl zero_le_one
  rwa [part_zero] at this

theorem Sinks.self (h : After e col b Ξ x q p) : Sinks e col b Ξ x q p p :=
  ⟨fun β _ _ => by rwa [mix_self], fun _ _ _ _ _ _ => rfl⟩

theorem Sinks.move (h : Sinks e col b Ξ x q p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Sinks e col b Ξ x q (partWay p z β) z := by
  refine ⟨fun γ g0 g1 => ?_, fun f γ g0 g1 hf hw => ?_⟩
  · rw [part_part]; exact h.1 _ (by nlinarith) (by nlinarith)
  · rw [part_part] at hw
    have := h.2 f _ (by nlinarith) (by nlinarith) hf hw
    rw [part_snd, this]; ring

theorem part_toward (p D : ℝ × ℝ) (β γ : ℝ) : partWay p (partWay p D β) γ = partWay p D (γ * β) :=
  Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)

theorem Sinks.toward (h : Sinks e col b Ξ x q p D) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Sinks e col b Ξ x q p (partWay p D β) := by
  refine ⟨fun γ g0 g1 => ?_, fun f γ g0 g1 hf hw => ?_⟩
  · rw [part_toward]; exact h.1 _ (mul_nonneg g0 b0) (by nlinarith)
  · rw [part_toward] at hw
    have := h.2 f _ (mul_nonneg g0 b0) (by nlinarith) hf hw
    rw [part_snd, this]; ring

/-- **The ways that a leader can choose while no follower is low** (`look_go`): on the ray of the right signal of `q`, and from its end nowhere else; from the
inner part of the ray outwards at one height; outside the base; straight down if no follower is `3/4` below; outwards at one height if some is. -/
def Go (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (x : Fin n → ℝ × ℝ) (q : Fin n) (p D : ℝ × ℝ) : Prop :=
  (∃ s, (0 ≤ s ∧ s ≤ 1) ∧ p = partWay (b, Ξ) (sg e col b Ξ q) s ∧
    ((∃ s', (0 ≤ s' ∧ s' ≤ 1) ∧ D = partWay (b, Ξ) (sg e col b Ξ q) s' ∧ (s = 1 → s' = 1)) ∨ (s < 1 ∧ D.2 = p.2 ∧ offs b p.1 ≤ offs b D.1))) ∨
  (0 ≤ offs b p.1 ∧ 0 ≤ offs b D.1 ∧ D.2 ≤ p.2) ∨
  (offs b p.1 < 0 ∧ D.1 = p.1 ∧ D.2 ≤ p.2 ∧ ∀ j, Fol e j → p.2 ≤ (x j).2 + 3 / 4) ∨
  (offs b p.1 < 0 ∧ D.2 = p.2 ∧ ((∃ j, Fol e j ∧ (x j).2 + 3 / 4 < p.2) ∨ p.2 < Ξ - 1 / 3))

theorem ray_mix {b Ξ : ℝ} {S : ℝ × ℝ} (s s' β : ℝ) :
    partWay (partWay (b, Ξ) S s) (partWay (b, Ξ) S s') β = partWay (b, Ξ) S (s + β * (s' - s)) :=
  Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)

section places

variable (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hq : Fol e q ∧ Own b (colOf e q))

include hn hodd hb hq

theorem ray_high (_ : 0 ≤ β) (t1 : β ≤ 1) : (sg e col b Ξ q).2 ≤ (partWay (b, Ξ) (sg e col b Ξ q) β).2 := by
  have := (sg_point (col := col) (Ξ := Ξ) hn hodd hb hq.1 hq.2).2.1
  rw [part_snd]
  show _ ≤ Ξ + β * (_ - Ξ)
  nlinarith

/-- A place on the ray that is on a signal point of `q` is the end of the ray. -/
theorem ray_end (t0 : 0 ≤ β) (h : Point e col b Ξ q (partWay (b, Ξ) (sg e col b Ξ q) β)) (t1 : β ≤ 1) : β = 1 := by
  have h1 := (h.spec hn hodd hb hq.1 hq.2).2.2.2
  rw [(quiet_ray (col := col) (Ξ := Ξ) hn hodd hb hq.1 hq.2 t0 t1).2] at h1
  nlinarith

/-- From a signal point of `q` straight down. -/
theorem down_point (h : Point e col b Ξ q p) (h1 : D.1 = p.1) (h2 : D.2 ≤ p.2) : Sinks e col b Ξ x q p D := by
  obtain ⟨a1, a2, a3, a4⟩ := h.spec hn hodd hb hq.1 hq.2
  have hS := (sg_point (col := col) (Ξ := Ξ) hn hodd hb hq.1 hq.2).2.1
  have e1 : ∀ β, (partWay p D β).1 = p.1 := fun β => by rw [part_fst, h1]; ring
  have key : ∀ β, 0 ≤ β → partWay p D β = p ∨ ((partWay p D β).2 ≤ p.2 ∧ 1 / 9 < (offs b (partWay p D β).1) ^ 2 + (Ξ - (partWay p D β).2) ^ 2) :=
    fun β b0 => by
      have hle : (partWay p D β).2 ≤ p.2 := by rw [part_snd]; nlinarith
      rcases hle.lt_or_eq with hlt | heq
      · right
        refine ⟨hle, ?_⟩
        rw [e1]
        nlinarith
      · exact .inl (Prod.ext (e1 β) heq)
  refine ⟨fun β b0 _ => ?_, fun f β b0 _ hf hw => ?_⟩
  · rcases key β b0 with h' | ⟨h', h''⟩
    · rw [h']; exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inl ⟨by rw [e1]; exact a1, h'', h'.trans a3⟩))
  · rcases key β b0 with h' | ⟨-, h''⟩
    · rw [h'] at hw; exact absurd (h.wrong hb hq hw) hf
    · linarith [(hw.circle hn hodd hb).2]

omit hn hodd hb hq in
/-- From a height that is `3/4` above some follower and not above the right signal of `q`, at one height. -/
theorem flat_low (h1 : D.2 = p.2) (h : ∃ j, Fol e j ∧ (x j).2 + 3 / 4 < (sg e col b Ξ q).2 ∧ (x j).2 + 3 / 4 < p.2) : Sinks e col b Ξ x q p D := by
  obtain ⟨j, hj, h2, h3⟩ := h
  exact ⟨fun β _ _ => .inr (.inl ⟨j, hj, h2, by rw [part_snd, h1]; linarith⟩), fun _ _ _ _ _ _ => h1⟩

/-- **If the way passes a signal point of `q`**, then from there on it is as `Sinks` says. -/
theorem Go.passes (h : Go e col b Ξ x q p D) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hP : Point e col b Ξ q (partWay p D β)) :
    Sinks e col b Ξ x q (partWay p D β) D := by
  have hb0 := ne_zero hn hodd hb
  obtain ⟨a1, a2, a3, a4⟩ := hP.spec hn hodd hb hq.1 hq.2
  rcases h with ⟨s, ⟨s0, s1⟩, rfl, ⟨s', ⟨s0', s1'⟩, rfl, hs⟩ | ⟨hs, h1, h2⟩⟩ | ⟨h1, h2, -⟩ | ⟨-, h1, h2, -⟩ | ⟨-, h1, h2⟩
  · rw [ray_mix] at hP ⊢
    have t0 : 0 ≤ s + β * (s' - s) := le_mix b0 b1 s0 s0'
    have t1 : s + β * (s' - s) ≤ 1 := mix_le b0 b1 s1 s1'
    have h1 := ray_end hn hodd hb hq t0 hP t1
    have : s' = 1 := by
      rcases s1.lt_or_eq with h | h
      · by_contra hne
        have h3 := mix_le b0 b1 (le_max_left s s') (le_max_right s s')
        have h4 := max_lt h (lt_of_le_of_ne s1' hne)
        linarith
      · exact hs h
    rw [h1] at hP ⊢
    rw [this]
    exact .self (.inr (.inr (.inr (.inl hP))))
  · exfalso
    have h3 := (quiet_ray (col := col) (Ξ := Ξ) hn hodd hb hq.1 hq.2 s0 s1).2
    generalize partWay (b, Ξ) (sg e col b Ξ q) s = p at *
    have h4 : (partWay p D β).2 = p.2 := by rw [part_snd, h1]; ring
    have h5 : offs b p.1 ≤ offs b (partWay p D β).1 := by rw [part_fst, offs_mix hb0]; exact le_mix b0 b1 le_rfl h2
    rw [h4] at a4
    nlinarith
  · have : 0 ≤ offs b (partWay p D β).1 := by rw [part_fst, offs_mix hb0]; exact le_mix b0 b1 h1 h2
    linarith
  · refine down_point hn hodd hb hq hP ?_ ?_
    · rw [part_fst, h1]; ring
    · rw [part_snd]; nlinarith
  · have h4 : (partWay p D β).2 = p.2 := by rw [part_snd, h1]; ring
    rcases h2 with ⟨j, hj, h2⟩ | h2
    · exact flat_low (h1.trans h4.symm) ⟨j, hj, by linarith, by linarith⟩
    · linarith

/-- **From a place after the call every way is again as `Sinks` says.** -/
theorem Go.sinks (h : Go e col b Ξ x q p D) (hA : After e col b Ξ x q p) : Sinks e col b Ξ x q p D := by
  have hb0 := ne_zero hn hodd hb
  obtain ⟨r1, r2, r3, r4⟩ := sg_point (col := col) (Ξ := Ξ) hn hodd hb hq.1 hq.2
  -- a place on the ray: some follower is low, or it is the end of the ray
  have ray : ∀ s, 0 ≤ s → s ≤ 1 → After e col b Ξ x q (partWay (b, Ξ) (sg e col b Ξ q) s) →
      (∃ j, Fol e j ∧ (x j).2 + 3 / 4 < (sg e col b Ξ q).2) ∨ (s = 1 ∧ Point e col b Ξ q (partWay (b, Ξ) (sg e col b Ξ q) s)) := fun s s0 s1 h => by
    rcases h with ⟨-, h⟩ | ⟨j, hj, h, -⟩ | ⟨-, h, -⟩ | h | h
    · exact .inl h
    · exact .inl ⟨j, hj, h⟩
    · rw [(quiet_ray (col := col) (Ξ := Ξ) hn hodd hb hq.1 hq.2 s0 s1).2] at h
      nlinarith
    · exact .inr ⟨ray_end hn hodd hb hq s0 h s1, h⟩
    · have := ray_high (col := col) (Ξ := Ξ) hn hodd hb hq s0 s1
      linarith
  rcases h with ⟨s, ⟨s0, s1⟩, rfl, ⟨s', ⟨s0', s1'⟩, rfl, hs⟩ | ⟨hs, h1, h2⟩⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2⟩
  · rcases ray s s0 s1 hA with ⟨j, hj, h⟩ | ⟨h1, h⟩
    · have t := fun β (b0 : 0 ≤ β) (b1 : β ≤ 1) => (⟨le_mix b0 b1 s0 s0', mix_le b0 b1 s1 s1'⟩ : 0 ≤ s + β * (s' - s) ∧ s + β * (s' - s) ≤ 1)
      refine ⟨fun β b0 b1 => ?_, fun f β b0 b1 _ hw => ?_⟩
      · rw [ray_mix]
        have := ray_high (col := col) (Ξ := Ξ) hn hodd hb hq (t β b0 b1).1 (t β b0 b1).2
        exact .inr (.inl ⟨j, hj, h, h.trans_le this⟩)
      · rw [ray_mix] at hw
        exact absurd (quiet_ray hn hodd hb hq.1 hq.2 (t β b0 b1).1 (t β b0 b1).2).1 (hw.loud hn hodd hb)
    · rw [hs h1, ← h1]; exact .self hA
  · rcases ray s s0 s1 hA with ⟨j, hj, h⟩ | ⟨h1, h⟩
    · exact flat_low h1 ⟨j, hj, h, h.trans_le (ray_high hn hodd hb hq s0 s1)⟩
    · linarith
  · have o : ∀ β, 0 ≤ β → β ≤ 1 → 0 ≤ offs b (partWay p D β).1 := fun β b0 b1 => by
      rw [part_fst, offs_mix hb0]; exact le_mix b0 b1 h1 h2
    refine ⟨fun β b0 b1 => ?_, fun f β b0 b1 _ hw => absurd (hw.circle hn hodd hb).1 (not_lt.2 (o β b0 b1))⟩
    rcases hA with ⟨-, h⟩ | ⟨j, hj, h, -⟩ | ⟨h, -⟩ | h | h
    · exact .inl ⟨o β b0 b1, h⟩
    · exact .inl ⟨o β b0 b1, j, hj, h⟩
    · linarith
    · linarith [(h.spec hn hodd hb hq.1 hq.2).1]
    · exact .inr (.inr (.inr (.inr ((mix_le b0 b1 le_rfl h3).trans_lt h))))
  · have e1 : ∀ β, (partWay p D β).1 = p.1 := fun β => by rw [part_fst, h1]; ring
    have e2 : ∀ β, 0 ≤ β → β ≤ 1 → (partWay p D β).2 ≤ p.2 := fun β b0 b1 => mix_le b0 b1 le_rfl h2
    rcases hA with ⟨h, -⟩ | ⟨j, hj, -, h⟩ | ⟨-, h, h'⟩ | h | h
    · linarith
    · linarith [h3 j hj]
    · have big : ∀ β, 0 ≤ β → β ≤ 1 → 1 / 9 < (offs b (partWay p D β).1) ^ 2 + (Ξ - (partWay p D β).2) ^ 2 := fun β b0 b1 => by
        have := e2 β b0 b1
        rw [e1]; nlinarith
      exact ⟨fun β b0 b1 => .inr (.inr (.inl ⟨by rw [e1]; exact h0, big β b0 b1, (e2 β b0 b1).trans h'⟩)), fun f β b0 b1 _ hw => by
        linarith [(hw.circle hn hodd hb).2, big β b0 b1]⟩
    · exact down_point hn hodd hb hq h h1 h2
    · exact ⟨fun β b0 b1 => .inr (.inr (.inr (.inr ((e2 β b0 b1).trans_lt h)))), fun f β b0 b1 _ hw => by
        linarith [(wrong_band hn hodd hb hw).1, e2 β b0 b1]⟩
  · rcases h2 with ⟨j, hj, h2⟩ | h2
    · rcases hA with ⟨h, -⟩ | h | ⟨-, -, h⟩ | h | h
      · linarith
      · exact flat_low h1 h
      · exact flat_low h1 ⟨j, hj, by linarith, h2⟩
      · exact flat_low h1 ⟨j, hj, by linarith [(h.spec hn hodd hb hq.1 hq.2).2.2.1], h2⟩
      · exact ⟨fun β _ _ => .inr (.inr (.inr (.inr (by rw [part_snd, h1]; linarith)))), fun _ _ _ _ _ _ => h1⟩
    · exact ⟨fun β _ _ => .inr (.inr (.inr (.inr (by rw [part_snd, h1]; linarith)))), fun _ _ _ _ _ _ => h1⟩

end places

/-- A way along an axis meets the circle of the signal points once. -/
theorem axis_one (hb0 : b ≠ 0) {γ : ℝ} (h : z.2 = p.2 ∨ z.1 = p.1)
    (h1 : offs b (partWay p z β).1 < 0 ∧ (partWay p z β).2 ≤ Ξ ∧ (offs b (partWay p z β).1) ^ 2 + (Ξ - (partWay p z β).2) ^ 2 = 1 / 9)
    (h2 : offs b (partWay p z γ).1 < 0 ∧ (partWay p z γ).2 ≤ Ξ ∧ (offs b (partWay p z γ).1) ^ 2 + (Ξ - (partWay p z γ).2) ^ 2 = 1 / 9) :
    partWay p z β = partWay p z γ := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨c1, c2, c3⟩ := h2
  rcases h with h | h
  · have e1 : ∀ β, (partWay p z β).2 = p.2 := fun β => by rw [part_snd, h]; ring
    rw [e1] at a3 c3
    exact Prod.ext (offs_inj hb0 (by nlinarith)) (by rw [e1, e1])
  · have e1 : ∀ β, (partWay p z β).1 = p.1 := fun β => by rw [part_fst, h]; ring
    rw [e1] at a3 c3
    exact Prod.ext (by rw [e1, e1]) (by nlinarith)

/-- If a way calls `q` and another follower to a wrong row, it is `q` twice. -/
def Lone (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (q : Fin n) (p z : ℝ × ℝ) : Prop :=
  ∀ f β γ, 0 ≤ β → β ≤ 1 → 0 ≤ γ → γ ≤ 1 → Wrong e col b Ξ f (partWay p z β) → Point e col b Ξ q (partWay p z γ) → f = q

theorem Lone.move (h : Lone e col b Ξ q p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Lone e col b Ξ q (partWay p z β) z :=
  fun f γ γ' g0 g1 g0' g1' h1 h2 => by
    rw [part_part] at h1 h2
    exact h f _ _ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) h1 h2

theorem Lone.self (hb : Base n b) (hq : Fol e q ∧ Own b (colOf e q)) : Lone e col b Ξ q p p := fun f β γ _ _ _ _ h1 h2 => by
  rw [mix_self] at h1 h2
  exact h2.wrong hb hq h1

theorem Go.lone (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hq : Fol e q ∧ Own b (colOf e q)) (h : Go e col b Ξ x q p D) :
    Lone e col b Ξ q p D := fun f β γ b0 b1 _ _ h1 h2 => by
  have hb0 := ne_zero hn hodd hb
  obtain ⟨a1, a2⟩ := h1.circle hn hodd hb
  have a3 := (wrong_low hn hodd hb h1).le
  obtain ⟨c1, -, c3, c4⟩ := h2.spec hn hodd hb hq.1 hq.2
  have c5 := (sg_point (col := col) (Ξ := Ξ) hn hodd hb hq.1 hq.2).2.1
  have axis : D.2 = p.2 ∨ D.1 = p.1 → f = q := fun h => by
    rw [axis_one hb0 h ⟨a1, a3, a2⟩ ⟨c1, by linarith, c4⟩] at h1
    exact h2.wrong hb hq h1
  rcases h with ⟨s, ⟨s0, s1⟩, rfl, ⟨s', ⟨s0', s1'⟩, rfl, hs⟩ | ⟨hs, h1', h2'⟩⟩ | ⟨k1, k2, -⟩ | ⟨-, k1, -⟩ | ⟨-, k1, -⟩
  · rw [ray_mix] at h1
    exact absurd (quiet_ray hn hodd hb hq.1 hq.2 (le_mix b0 b1 s0 s0') (mix_le b0 b1 s1 s1')).1 (h1.loud hn hodd hb)
  · exact axis (.inl h1')
  · have : 0 ≤ offs b (partWay p D β).1 := by rw [part_fst, offs_mix hb0]; exact le_mix b0 b1 k1 k2
    linarith
  · exact axis (.inr k1)
  · exact axis (.inl k1)

theorem Go.toward (hb0 : b ≠ 0) (h : Go e col b Ξ x q p D) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Go e col b Ξ x q p (partWay p D β) := by
  have flat : D.2 = p.2 → (partWay p D β).2 = p.2 := fun h => by rw [part_snd, h]; ring
  rcases h with ⟨s, hs, rfl, ⟨s', hs', rfl, h⟩ | ⟨h, h1, h2⟩⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2⟩
  · refine .inl ⟨s, hs, rfl, .inl ⟨_, ⟨le_mix b0 b1 hs.1 hs'.1, mix_le b0 b1 hs.2 hs'.2⟩, ray_mix _ _ _, fun h' => ?_⟩⟩
    rw [h h', h']; ring
  · exact .inl ⟨s, hs, rfl, .inr ⟨h, flat h1, by rw [part_fst _ D, offs_mix hb0]; exact le_mix b0 b1 le_rfl h2⟩⟩
  · exact .inr (.inl ⟨h1, by rw [part_fst, offs_mix hb0]; exact le_mix b0 b1 h1 h2, mix_le b0 b1 le_rfl h3⟩)
  · exact .inr (.inr (.inl ⟨h0, by rw [part_fst, h1]; ring, mix_le b0 b1 le_rfl h2, h3⟩))
  · exact .inr (.inr (.inr ⟨h0, flat h1, h2⟩))

/-! ## One *Look* of a leader while no follower is low -/

section look

variable (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Reads e col Ξ x) (hl : Leads x b i) (hF : First e b q)
  (high : ∀ f, Fol e f → Ξ - 5 / 4 < (x f).2) (hQ : Sight (lower (x i).2 x) col i Q)

include hn hodd hc hA hl hF high hQ

/-- **In a sound view** the leader is on the ray of `q`, and it goes on this ray, or outwards from it at its height; from the end of the ray it goes
nowhere. -/
theorem good_go (hqx : (x q).2 ≤ Ξ) (hS : Sound n (palette col) (insert (((x i).1, 0), a) Q))
    (hs : Three.LeaderStep σ n (palette col) Q b (x i).1 s) : Go e col b Ξ x q (x i) (s.1, s.2 + (x i).2) := by
  have hb := hl.1
  have hb0 := ne_zero hn hodd hb
  have hV := shows_lead hQ a
  obtain ⟨hq1, hq2⟩ := hF.1
  have ne_i : ∀ {f}, Fol e f → f ≠ i := fun {f} hf h => (fol_iff hn hc).1 hf b hb (h ▸ hl.2)
  have offrow : ∀ f, Fol e f → ¬ Right (palette col) (Ξ - (x i).2) (((x f).1, (x f).2 - (x i).2), col f) := fun f hf h => by
    have h : (x f).2 - (x i).2 = Ξ - (x i).2 - ((rk (palette col) (col f) : ℝ) + 1 / 2) := h
    have h1 := row_low (col := col) (Ξ := Ξ) f
    rw [rowOf_eq] at h1
    linarith [high f hf]
  have hsgi : ∀ {f}, Fol e f → sigOf n (palette col) b (Ξ - (x i).2) (((x f).1, (x f).2 - (x i).2), col f) =
      ((sg e col b Ξ f).1, (sg e col b Ξ f).2 - (x i).2) := fun {f} hf => by
    unfold sigOf sg
    rw [sig_shift]
    simp only
    rw [at_col hn hc hf]
  obtain ⟨c₀, hcS, -⟩ := hV.all i
  -- the view is one of the service
  have hserv : InService n (palette col) (insert (((x i).1, 0), a) Q) (Ξ - (x i).2) := by
    obtain ⟨X, hX⟩ := id hS.2
    have eX := hA.xi hV hX
    rw [eX] at hX
    refine hX.resolve_right fun h => ?_
    have h1 := (h.1 _ (shown hn hc hV hq1 (ne_i hq1)) (foll_of hn hc hq1)).1
    have h1 : |(x q).2 - (x i).2 - (Ξ - (x i).2 - ((rk (palette col) (col q) : ℝ) + 1 / 2))| ≤ 1 / 4 := h1
    have h2 := (abs_le.1 h1).2
    have h3 := row_low (col := col) (Ξ := Ξ) q
    rw [rowOf_eq] at h3
    linarith [high q hq1]
  -- the place of the leader
  obtain ⟨t, ⟨t0, t1⟩, hx⟩ : ∃ t, (0 ≤ t ∧ t ≤ 1) ∧ x i = partWay (b, Ξ) (sg e col b Ξ q) t := by
    rcases hserv.2.2 b hb _ hcS hl.2 with h | ⟨p, hp, q1, q2, ⟨t, t0, t1, e1, e2⟩, hnear⟩
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [part_zero]
      have h1 : (x i).1 = b := congrArg Prod.fst h
      have h2 : (x i).2 - (x i).2 = Ξ - (x i).2 := congrArg Prod.snd h
      exact Prod.ext h1 (by show (x i).2 = Ξ; linarith)
    · obtain ⟨f, hf, hcf⟩ := hV.back p hp
      rw [hf] at q1 q2
      have h1 := fol_of hn hc hV hS q1
      have q2 : Own b (x f).1 := q2
      rw [at_col hn hc h1] at q2
      have hpf : p = (((x f).1, (x f).2 - (x i).2), col f) := Prod.ext hf (hcf ((fol_iff hn hc).1 h1) (ne_i h1))
      obtain rfl : f = q := by
        by_contra hne
        refine offrow q hq1 (hnear _ (shown hn hc hV hq1 (ne_i hq1)) (foll_of hn hc hq1) (by rw [at_col hn hc hq1]; exact hq2) ?_)
        rw [hpf]
        show |(x q).1 - b| < |(x f).1 - b|
        rw [at_col hn hc hq1, at_col hn hc h1]
        exact hF.lt hn hodd hb h1 q2 hne
      rw [hpf, hsgi h1] at e1 e2
      refine ⟨t, ⟨t0, t1⟩, Prod.ext ?_ ?_⟩
      · rw [part_fst]
        have e1 : (x i).1 - b = t * ((sg e col b Ξ f).1 - b) := e1
        show (x i).1 = b + t * ((sg e col b Ξ f).1 - b)
        linarith
      · rw [part_snd]
        have e2 : (x i).2 - (x i).2 - (Ξ - (x i).2) = t * ((sg e col b Ξ f).2 - (x i).2 - (Ξ - (x i).2)) := e2
        show (x i).2 = Ξ + t * ((sg e col b Ξ f).2 - Ξ)
        linear_combination e2
  obtain ⟨r1, r2, r3, r4⟩ := sg_point (col := col) (Ξ := Ξ) hn hodd hb hq1 hq2
  have hoffs : offs b (x i).1 ≤ 0 := by
    rw [hx, part_fst, offs_mix hb0, offs_base hb0]; nlinarith
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb q (Finset.mem_insert_of_mem hq) hw).1
  have hno : ¬ Outside b (x i).1 := (hS.1 b hb _ (Finset.mem_insert_self _ _) hl.2).2
  have stay : s = ((x i).1, 0) → Go e col b Ξ x q (x i) (s.1, s.2 + (x i).2) := fun h => by
    rw [h, show (((x i).1, (0 : ℝ) + (x i).2) : ℝ × ℝ) = x i from Prod.ext rfl (zero_add _)]
    exact .inl ⟨t, ⟨t0, t1⟩, hx, .inl ⟨t, ⟨t0, t1⟩, hx, id⟩⟩
  have tosg : s = ((sg e col b Ξ q).1, (sg e col b Ξ q).2 - (x i).2) → Go e col b Ξ x q (x i) (s.1, s.2 + (x i).2) := fun h => by
    rw [h]
    refine .inl ⟨t, ⟨t0, t1⟩, hx, .inl ⟨1, ⟨zero_le_one, le_rfl⟩, Prod.ext ?_ ?_, fun _ => rfl⟩⟩
    · rw [part_fst]; simp only; ring
    · rw [part_snd]; simp only; ring
  have home : t < 1 → s = (b, Ξ - (x i).2) → Go e col b Ξ x q (x i) (s.1, s.2 + (x i).2) := fun ht h => by
    rw [h]
    refine .inl ⟨t, ⟨t0, t1⟩, hx, .inl ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, fun h => absurd h ht.ne⟩⟩
    rw [part_zero]; exact Prod.ext rfl (sub_add_cancel _ _)
  have todo : Todo n (palette col) b (Ξ - (x i).2) (((x q).1, (x q).2 - (x i).2), col q) :=
    ⟨foll_of hn hc hq1, by rw [at_col hn hc hq1]; exact hq2, offrow q hq1⟩
  have back : ∀ p ∈ Q, Todo n (palette col) b (Ξ - (x i).2) p → ∃ f, (Fol e f ∧ Own b (colOf e f)) ∧
      p = (((x f).1, (x f).2 - (x i).2), col f) := fun p hp hd => by
    obtain ⟨f, -, rfl⟩ := (hQ p).1 hp
    have h1 := fol_of hn hc hV hS hd.1
    have q2 : Own b (x f).1 := hd.2.1
    rw [at_col hn hc h1] at q2
    exact ⟨f, ⟨h1, q2⟩, rfl⟩
  have signal : t < 1 → SignalStep σ n (palette col) Q b (x i).1 (Ξ - (x i).2) s → Go e col b Ξ x q (x i) (s.1, s.2 + (x i).2) := by
    rintro ht (⟨-, ⟨-, p, hpQ, hd, hbef, h⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, p, hpQ, hd, ⟨t', t0', e1, e2⟩, h⟩ | ⟨-, h⟩⟩)
    · obtain ⟨f, ⟨f1, f2⟩, rfl⟩ := back p hpQ hd
      obtain rfl : f = q := by
        by_contra hne
        have h1 := hF.lt hn hodd hb f1 f2 hne
        have h2 := hbef _ (hQ.mem (ne_i hq1)) todo
        have h3 : |(x f).1 - b| ≤ |(x q).1 - b| := h2.elim le_of_lt fun h => h.1.le
        rw [at_col hn hc hq1, at_col hn hc f1] at h3
        linarith
      exact tosg (h.trans (hsgi f1))
    · exact stay h
    · obtain ⟨f, ⟨f1, f2⟩, rfl⟩ := back p hpQ hd
      rw [hsgi f1] at e1 e2 h
      have hx' : x i = partWay (b, Ξ) (sg e col b Ξ f) t' := Prod.ext (by rw [part_fst]; show _ = b + _; simp only at e1; linarith)
        (by rw [part_snd]; show _ = Ξ + t' * ((sg e col b Ξ f).2 - Ξ); simp only at e2; linear_combination e2)
      obtain ⟨-, -, -, r4'⟩ := sg_point (col := col) (Ξ := Ξ) hn hodd hb f1 f2
      have n1 : (offs b (x i).1) ^ 2 + (Ξ - (x i).2) ^ 2 = t ^ 2 / 9 := by
        rw [hx]; exact (quiet_ray hn hodd hb hq1 hq2 t0 t1).2
      have n2 : (offs b (x i).1) ^ 2 + (Ξ - (x i).2) ^ 2 = t' ^ 2 / 9 := by
        rw [hx', part_fst, part_snd, offs_mix hb0, offs_base hb0]
        linear_combination t' ^ 2 * r4'
      have et : t' = t := by nlinarith
      subst et
      have h1 := hx.symm.trans hx'
      have h2 : sg e col b Ξ f = sg e col b Ξ q := Prod.ext
        (by have := congrArg Prod.fst h1; rw [part_fst, part_fst] at this; simp only at this
            exact (mul_left_cancel₀ t0'.ne' (by linarith)))
        (by have := congrArg Prod.snd h1; rw [part_snd, part_snd] at this; simp only at this
            exact (mul_left_cancel₀ t0'.ne' (by linarith)))
      exact tosg (by rw [h, h2])
    · exact home ht h
  -- at the end of the ray the signal is on, and the leader waits
  have live : t = 1 → Two.Live n (palette col) Q b ((x i).1, 0) (Ξ - (x i).2) := fun h1 => by
    have hxs : x i = sg e col b Ξ q := by
      rw [hx, h1]; exact Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)
    refine ⟨_, hQ.mem (ne_i hq1), rk (palette col) (col q), ⟨?_, rk_pos (mem_palette col q), rk_le _ _, ?_, foll_of hn hc hq1, ?_⟩, ?_, ?_⟩
    · refine Eq.trans ?_ (hsgi hq1).symm
      rw [← hxs, sub_self]
    · show Own b (x q).1
      rw [at_col hn hc hq1]; exact hq2
    · intro p hp p1 p2 hne
      obtain ⟨f, -, rfl⟩ := (hQ p).1 hp
      have f1 := fol_of hn hc hV hS p1
      have p3 : Own b (x f).1 := p2
      rw [at_col hn hc f1] at p3
      refine (hserv.2.1 _ (Finset.mem_insert_of_mem hp) p1).resolve_right ?_
      rintro ⟨b', hb', ho', -, l', hl', hw', hsl⟩
      have ho' : Own b' (x f).1 := ho'
      rw [at_col hn hc f1] at ho'
      obtain rfl := own_unique hb hb' (on_col f) p3 ho'
      obtain ⟨j, hj, -⟩ := hV.back l' hl'
      rw [hj] at hw' hsl
      obtain rfl := Settle.lead_one hn hc ⟨hb, hw'⟩ hl
      have h2 : (((x j).1, (x j).2 - (x j).2) : ℝ × ℝ) = ((sg e col b Ξ f).1, (sg e col b Ξ f).2 - (x j).2) := hsl.trans (hsgi f1)
      have h3 : x j = sg e col b Ξ f := Prod.ext (Prod.mk.inj h2).1 (by have := (Prod.mk.inj h2).2; linarith)
      have h4 := sig_one hb hq1 hq2 f1 p3 (rk_pos (mem_palette col q)) (rk_le _ _) (rk_pos (mem_palette col f)) (rk_le _ _)
        (hxs.symm.trans h3)
      exact hne (by rw [h4])
    · have h1 := row_low (col := col) (Ξ := Ξ) q
      rw [rowOf_eq] at h1
      show Ξ - (x i).2 - ((rk (palette col) (col q) : ℝ) + 1 / 2) < (x q).2 - (x i).2
      linarith [high q hq1]
    · show (x q).2 - (x i).2 ≤ Ξ - (x i).2
      linarith
  have ownxi : ∀ {X}, (∀ q ∈ Q, Foll n q.1.1 → Own b q.1.1 → Good (palette col) X q) → X = Ξ - (x i).2 := fun {X} h =>
    hA.own hb (fun h => absurd hl.2 ((fol_iff hn hc).1 h b hb)) fun g hgi _ h1 h2 => h _ (hQ.mem hgi) h1 h2
  unfold Three.LeaderStep at hs
  rw [hT] at hs
  rcases hs with ⟨-, h⟩ | ⟨hnl, hs⟩
  · exact stay h
  have ht : t < 1 := lt_of_le_of_ne t1 fun h => hnl ⟨_, live h⟩
  rcases hs with ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨-, ⟨-, X, hj, ht'⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, X, hX, -⟩ | ⟨-, ⟨-, X, hX, ht'⟩ | ⟨-, w, -, hB⟩⟩⟩⟩
  · exfalso
    rcases hB with hB | ⟨l, hlQ, b₁, hb₁, -, hw₁, hB⟩
    · exact hno hB
    · exact (hS.1 b₁ hb₁ l (Finset.mem_insert_of_mem hlQ) hw₁).2 hB
  · obtain rfl := ownxi hj.2.1
    exact signal ht ht'
  · exact stay h
  · exfalso
    have eX := hA.pattern (fun g hgi => hQ.mem hgi) hX.1.1
    obtain ⟨p, hp, p1, p2⟩ := hX.1.1.1.1
    obtain ⟨f, -, rfl⟩ := (hQ p).1 hp
    rw [eX] at p2
    exact offrow f (fol_of hn hc hV hS p1) p2
  · have eX := ownxi fun q hq hf _ => hX.1 q hq hf
    subst eX
    rcases ht' with ⟨-, h⟩ | ⟨-, h⟩
    · exact signal ht h
    · exact home ht h
  · rcases hB with ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd h hno
    · rw [h]
      refine .inl ⟨t, ⟨t0, t1⟩, hx, .inr ⟨ht, zero_add _, ?_⟩⟩
      show _ ≤ offs b (b + outward σ b (x i).1 * (2 / 5))
      rw [offs_out hb0]; linarith
    · exact absurd (not_not.1 h).1 hno

/-- **One *Look* of a leader while no follower is low.** -/
theorem look_go (hqx : (x q).2 ≤ Ξ) (hW : ¬ ∃ h, WaitX x h) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    Go e col b Ξ x q (x i) (s.1, s.2 + (x i).2) := by
  have hb0 := ne_zero hn hodd hl.1
  have hv := view_pts hQ
  by_cases hH : ∃ H, HomeAt n (pts Q (x i).1) H
  · rcases hs with ⟨-, H, hH, ⟨h, -⟩ | ⟨-, b₁, hb₁, hw₁, rfl⟩⟩ | ⟨h, -⟩
    · exact absurd hl.2 (h b hl.1)
    · obtain rfl := wide_unique hn hb₁ hl.1 hw₁ hl.2
      have h0 := ((homeAt_iff hv).1 hH).2.1 _ i hl
      refine .inr (.inl ⟨h0.1.1, by rw [offs_base hb0], ?_⟩)
      show H + (x i).2 ≤ _
      linarith [h0.1.1, h0.2]
    · exact absurd hH h
  by_cases hG : ∃ a ∈ palette col, Sound n (palette col) (insert (((x i).1, 0), a) Q)
  · rcases hs with ⟨h, -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · exact absurd h hH
    · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
    · exact absurd hl.2 (h' b hl.1)
    obtain rfl := wide_unique hn hb₁ hl.1 hw₁ hl.2
    rcases hs with ⟨⟨a, -, hS⟩, hs⟩ | ⟨hno, -⟩
    · exact good_go hn hodd hc hA hl hF high hQ hqx hS hs
    · exact absurd hG hno
  have hs' := hs
  rcases hs' with ⟨h, -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs'⟩⟩⟩
  · exact absurd h hH
  · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
  · exact absurd hl.2 (h' b hl.1)
  obtain rfl := wide_unique hn hb₁ hl.1 hw₁ hl.2
  rcases hs' with ⟨hG', -⟩ | ⟨-, w, ⟨⟨p, hp, hpf, hpw⟩, hw⟩, hB⟩
  · exact absurd hG' hG
  rcases le_or_gt 0 (offs b₁ (x i).1) with h0 | h0
  · obtain ⟨h1, h2, -⟩ := unsound_goes hn hl hb0 hQ rfl hs
      (fun ⟨H, h⟩ => hH ⟨_, (homeAt_iff (H := H - (x i).2) hv).2 (by
        have := (homeAt_iff (n := n) (H := H) (v := 0) (SevenSpan.image_iff x)).1 h
        rw [add_zero] at this; rwa [sub_add_cancel])⟩)
      (fun ⟨a, ha, hS⟩ => hG ⟨a, ha, by rw [Length.sight_insert _ hQ rfl]; exact Length.sound_down _ hS⟩)
    exact .inr (.inl ⟨h0, (le_min (by norm_num) h0).trans h1, by show s.2 + (x i).2 ≤ _; linarith⟩)
  obtain ⟨f, hfi, hfw⟩ := SevenRiseFrame.of_tidy hn hQ p hp hpf
  have hf := (fol_iff hn hc).2 hfi
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hlow : ∀ j, Fol e j → w ≤ (x j).2 - (x i).2 := fun j hj => by
    have hin := (fol_iff hn hc).1 hj
    have hji : j ≠ i := fun h => by rw [h] at hin; exact hin b₁ hl.1 hl.2
    exact hw _ (inner_tidy (hQ.mem hji) hin) hin.foll
  rw [hpw] at hfw
  unfold BreakAt at hB
  rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h, rfl⟩ | ⟨h', ⟨h, rfl⟩ | ⟨h, rfl⟩⟩⟩
  · linarith
  · refine .inr (.inr (.inr ⟨h0, zero_add _, .inr ?_⟩))
    have := hlow q hF.1.1
    linarith
  · exact .inr (.inr (.inr ⟨h0, zero_add _, .inl ⟨f, hf, by linarith [h.2]⟩⟩))
  · refine .inr (.inr (.inl ⟨h0, rfl, ?_, fun j hj => ?_⟩))
    · show w - 2 * _ - 2 + (x i).2 ≤ _
      linarith [not_le.1 h']
    · have h1 : ¬ w + 3 / 4 < 0 := fun h1 => h ⟨by linarith, h1⟩
      linarith [hlow j hj, not_lt.1 h1]

end look

/-- `f` is off `Ξ`, by its place or by its target. -/
def Off (Ξ : ℝ) (x y : Fin n → ℝ × ℝ) (f : Fin n) : Prop := (x f).2 ≠ Ξ ∨ (y f).2 ≠ Ξ

/-- `q` is not called yet: its place and its target are more than `1/4` above its row. -/
def Uncalled (col : Fin n → Fin m) (Ξ : ℝ) (x y : Fin n → ℝ × ℝ) (q : Fin n) : Prop :=
  rowOf col Ξ q + 1 / 4 < (x q).2 ∧ rowOf col Ξ q + 1 / 4 < (y q).2

/-- **The state before a follower is low.**  In each half all followers but the nearest rest where they are, at most one is off `Ξ`; and the way of
the leader is as in `Sinks` from every signal point of the nearest follower on, and all of it once this follower is called. -/
structure High (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x y : Fin n → ℝ × ℝ) : Prop where
  rest : ∀ b q f, Base n b → First e b q → Fol e f → Own b (colOf e f) → f ≠ q → (y f).2 = (x f).2
  most : ∀ b f g, Base n b → (Fol e f ∧ Own b (colOf e f)) → (Fol e g ∧ Own b (colOf e g)) → Off Ξ x y f → Off Ξ x y g → f = g
  way : ∀ b l q, Leads x b l → First e b q → Lone e col b Ξ q (x l) (y l) ∧
    (∀ β, 0 ≤ β → β ≤ 1 → Point e col b Ξ q (partWay (x l) (y l) β) → Sinks e col b Ξ x q (partWay (x l) (y l) β) (y l)) ∧
    (¬ Uncalled col Ξ x y q → Sinks e col b Ξ x q (x l) (y l))

theorem High.fixed (hn : 5 ≤ n) (hodd : ¬ Odd n) (hR : Rich e col) (h : High e col Ξ x x') : Fixed e col Ξ x :=
  SevenRichRests.fixed_of_one hn hodd hR (C := fun f => Fol e f ∧ Off Ξ x x' f)
    (fun b hb f g hf hg h1 h2 => h.most b f g hb ⟨h1.1, hf⟩ ⟨h2.1, hg⟩ h1.2 h2.2) fun _ hf hC =>
    .inl (by_contra fun h => hC ⟨hf.1, .inl h⟩)

/-- An idle `OnRows` start without a low follower. -/
theorem High.init (h0 : OnRows e col Ξ x) (high : ∀ f, Fol e f → Ξ - 5 / 4 < (x f).2) : High e col Ξ x x := by
  refine ⟨fun _ _ _ _ _ _ _ _ => rfl, fun b f g hb hf hg h1 h2 => ?_, fun b l q hl hq => ⟨.self hl.1 hq.1, fun β _ _ h => ?_, fun h => ?_⟩⟩
  · obtain ⟨g₀, h⟩ := h0.most b hb
    have key : ∀ f, Fol e f ∧ Own b (colOf e f) → Off Ξ x x f → f = g₀ := fun f hf h1 => by
      by_contra hne
      rcases h f hf.1 hf.2 hne with h2 | h2
      · exact h1.elim (fun h => h h2) fun h => h h2
      · linarith [AtRow.low h2, high f hf.1]
    rw [key f hf h1, key g hg h2]
  · rw [mix_self] at h ⊢
    exact .self (.inr (.inr (.inr (.inl h))))
  · have h1 := high q hq.1.1
    have h2 := row_low (col := col) (Ξ := Ξ) q
    exact absurd ⟨by linarith, by linarith⟩ h

/-- `SevenRowsNear.tame_look`, where only a leader that calls `f` down must not be on a wrong signal point. -/
theorem tame_call (hn : 5 ≤ n) (hodd : ¬ Odd n) (hf : Fol e f) {T : ℝ}
    (hT : T = (x f).2 ∨ SevenRowsNear.Down e col Ξ x f T ∨ Beside e col Ξ x f T)
    (hno : ∀ b l, Leads x b l → Wrong e col b Ξ f (x l) → ¬ ∀ q, First e b q → q ≠ f → (x q).2 = rowOf col Ξ q) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Tame e col Ξ f (x f).2 ((x f).2 + β * (T - (x f).2)) := by
  rcases hT with rfl | hD | hB
  · exact .inr (.inl (by ring))
  · refine tame_look hf (SevenRowsNear.dest_of (.inr (.inl hD))) (fun b l hl hw => ?_) b0 b1
    obtain ⟨b', l', k, ⟨hl', ho, -⟩, hd⟩ := hD
    obtain rfl := own_unique hl.1 hl'.1 (on_col f) hw.2.1 ho
    refine hno b l hl hw fun q hq hqf => ?_
    exact (hd q hq.1.1 hqf hq.1.2).2 (hq.lt hn hodd hl.1 hf ho (Ne.symm hqf))
  · refine tame_look (x := fun _ => (0, Ξ + 1)) hf (.inr (.inr hB)) (fun b l hl hw => ?_) b0 b1
    have := wrong_low hn hodd hl.1 hw
    simp only at this
    linarith

/-- **The way of the leader of `b` after the first follower is low**, `G b` the follower that was called to a wrong row: calm; or flat, at the height
of the wrong signal point of `G b`; or, without a `G b`, with wrong signals for the nearest follower only; or this follower is not called yet, and the
way is `Lone` for it. -/
def Mode (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x y : Fin n → ℝ × ℝ) (G : ℝ → Option (Fin n)) (b : ℝ) (l : Fin n) : Prop :=
  Calm e col b Ξ (x l) (y l) ∨ ((y l).2 = (x l).2 ∧ ∀ g, G b = some g → ∃ p, Wrong e col b Ξ g p ∧ p.2 = (x l).2) ∨
  (G b = none ∧ ∀ f β, 0 ≤ β → β ≤ 1 → Wrong e col b Ξ f (partWay (x l) (y l) β) → First e b f) ∨
  (G b = none ∧ ∃ q, First e b q ∧ Uncalled col Ξ x y q ∧ Lone e col b Ξ q (x l) (y l))

/-- `f` is no nearest follower of a half and none of the followers `G`. -/
def Loose (e : Fin n ≃ Fin n) (G : ℝ → Option (Fin n)) (f : Fin n) : Prop := (∀ b, G b ≠ some f) ∧ ∀ b, Base n b → ¬ First e b f

/-- If the leader of `b` stands on a wrong signal point of `f`, and the nearest follower is another one and on its row, then the way is flat. -/
theorem Mode.wrong (hn : 5 ≤ n) (hodd : ¬ Odd n) {l : Fin n} {G : ℝ → Option (Fin n)} (h : Mode e col Ξ x x' G b l)
    (hb : Base n b) (hw : Wrong e col b Ξ f (x l)) (hq : ∀ q, First e b q → q ≠ f ∧ (x q).2 = rowOf col Ξ q) :
    (x' l).2 = (x l).2 ∧ ∀ g, G b = some g → ∃ p, Wrong e col b Ξ g p ∧ p.2 = (x l).2 := by
  rcases h with h | h | ⟨-, h⟩ | ⟨-, q, h1, h2, -⟩
  · exact absurd h.start (hw.loud hn hodd hb)
  · exact h
  · exact absurd rfl (hq f (h f 0 le_rfl zero_le_one (by rwa [part_zero]))).1
  · have := h2.1
    rw [(hq q h1).2] at this
    linarith

end grid

/-! ## The run before a follower is low -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H b : ℝ}
  {f g l q : Fin w.1.n} {s t T : ℕ} {G : ℝ → Option (Fin w.1.n)}

/-- `SevenRowsNear.reads_event`, which also says that the second case is a *Look*. -/
theorem look_event (D : Even r α c e) (hA : Reads e w.1.col Ξ (placesAt r α c t)) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) (hf : Fol e f) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 + β * ((aimsAt r α c t f).2 - (placesAt r α c t f).2) ∧
      (aimsAt r α c (t + 1) f).2 = (aimsAt r α c t f).2) ∨
    (Looking r α c t f ∧ (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 ∧ ∃ β Z, 0 ≤ β ∧ β ≤ 1 ∧
      (aimsAt r α c (t + 1) f).2 = (placesAt r α c t f).2 + β * (Z - (placesAt r α c t f).2) ∧
      (Z = (placesAt r α c t f).2 ∨ SevenRowsNear.Down e w.1.col Ξ (placesAt r α c t) f Z ∨ Beside e w.1.col Ξ (placesAt r α c t) f Z)) := by
  rcases D.event t f with ⟨β, b0, b1, e1, e2⟩ | hL
  · exact .inl ⟨β, b0, b1, by rw [e1, part_snd], by rw [e2]⟩
  · obtain ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩ := id hL
    exact .inr ⟨hL, by rw [e1], β, _, b0, b1, by rw [hz, part_snd], reads_call D.n5 D.even (D.cells t) hA hf hW hQ hd⟩

/-- **The nearest follower is called only from one of its signal points.** -/
theorem called_point (D : Even r α c e) (hA : Reads e w.1.col Ξ (placesAt r α c t)) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h)
    (hl : Leads (placesAt r α c t) b l) (hq : Fol e q ∧ Own b (colOf e q)) (h : Uncalled w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) q)
    (h' : ¬ Uncalled w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) q) : Point e w.1.col b Ξ q (placesAt r α c t l) := by
  obtain ⟨h1, h2⟩ := h
  have mix : ∀ {β u z : ℝ}, 0 ≤ β → β ≤ 1 → rowOf w.1.col Ξ q + 1 / 4 < u → rowOf w.1.col Ξ q + 1 / 4 < z →
      rowOf w.1.col Ξ q + 1 / 4 < u + β * (z - u) := fun {β u z} b0 b1 hu hz =>
    (lt_min hu hz).trans_le (le_mix b0 b1 (min_le_left _ _) (min_le_right _ _))
  rcases look_event D hA hW hq.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, β, Z, b0, b1, e2, hZ⟩
  · exact absurd ⟨by rw [e1]; exact mix b0 b1 h1 h2, by rw [e2]; exact h2⟩ h'
  have hZr : Z ≤ rowOf w.1.col Ξ q + 1 / 4 := not_lt.1 fun h => h' ⟨by rw [e1]; exact h1, by rw [e2]; exact mix b0 b1 h1 h⟩
  rw [rowOf_eq] at h1 hZr
  rcases hZ with rfl | ⟨b', l', k, ⟨hl', ho, k1, k2, hx, hT, -⟩, -⟩ | ⟨k, k1, k2, h3, h4, -⟩
  · linarith
  · obtain rfl := own_unique hl.1 hl'.1 (on_col q) hq.2 ho
    obtain rfl := Settle.lead_one D.n5 (D.cells t) hl hl'
    refine ⟨k, ?_, k2, hx⟩
    rw [hT] at hZr
    unfold row at hZr
    have : (rk (palette w.1.col) (w.1.col q) : ℝ) < k + 1 := by linarith
    have : rk (palette w.1.col) (w.1.col q) < k + 1 := by exact_mod_cast this
    omega
  · exfalso
    have h3 := (abs_le.1 h3).2
    have h4 := (abs_le.1 h4).1
    unfold row at h3 h4
    have a1 : (k : ℝ) < rk (palette w.1.col) (w.1.col q) := by linarith
    have a2 : (rk (palette w.1.col) (w.1.col q) : ℝ) < k + 1 := by linarith
    have a1 : k < rk (palette w.1.col) (w.1.col q) := by exact_mod_cast a1
    have a2 : rk (palette w.1.col) (w.1.col q) < k + 1 := by exact_mod_cast a2
    omega

/-- **One event keeps the state**, if no follower was low before it. -/
theorem High.next_reads (D : Even r α c e) (hR : Varied e w.1.col) (hA : Reads e w.1.col Ξ (placesAt r α c t)) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h)
    (h : High e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)) (hH : Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t))
    (high : ∀ f, Fol e f → Ξ - 5 / 4 < (placesAt r α c t f).2) :
    High e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) := by
  have norow : ∀ g, Fol e g → (placesAt r α c t g).2 ≠ rowOf w.1.col Ξ g := fun g hg h => by
    linarith [high g hg, row_low (col := w.1.col) (Ξ := Ξ) g]
  have nob : ∀ {f Z}, Fol e f → ¬ Beside e w.1.col Ξ (placesAt r α c t) f Z := fun {f Z} hf ⟨k, k1, _, h1, _⟩ => by
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
    have h1 := (abs_le.1 h1).2
    unfold row at h1
    linarith [high f hf]
  -- only the nearest follower is ever called
  have call : ∀ {b q f Z}, Base w.1.n b → First e b q → Fol e f → Own b (colOf e f) → f ≠ q → ¬ SevenRowsNear.Down e w.1.col Ξ (placesAt r α c t) f Z :=
    fun {b q f Z} hb hq hf ho hne ⟨b', l, k, ⟨hl, ho', _⟩, hd⟩ => by
      obtain rfl := own_unique hb hl.1 (on_col f) ho ho'
      exact norow q hq.1.1 ((hd q hq.1.1 (Ne.symm hne) hq.1.2).2 (hq.lt D.n5 D.even hb hf ho hne))
  have still : ∀ b q f, Base w.1.n b → First e b q → Fol e f → Own b (colOf e f) → f ≠ q →
      (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 ∧ (aimsAt r α c (t + 1) f).2 = (placesAt r α c t f).2 := fun b q f hb hq hf ho hne => by
    have h1 := h.rest b q f hb hq hf ho hne
    rcases look_event D hA hW hf with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, β, Z, b0, b1, e2, hZ | hZ | hZ⟩
    · exact ⟨by rw [e1, h1]; ring, e2.trans h1⟩
    · exact ⟨e1, by rw [e2, hZ]; ring⟩
    · exact absurd hZ (call hb hq hf ho hne)
    · exact absurd hZ (nob hf)
  have drop : ∀ j, Fol e j → (placesAt r α c (t + 1) j).2 ≤ (placesAt r α c t j).2 := fun j hj => by
    rcases look_event D hA hW hj with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
    · rw [e1]
      exact mix_le b0 b1 le_rfl ((hH j hj).2.2.elim id fun h => by linarith [high j hj])
    · exact e1.le
  refine ⟨fun b q f hb hq hf ho hne => ?_, fun b f g hb hf hg h1 h2 => ?_, fun b l q hl hq => ?_⟩
  · obtain ⟨a1, a2⟩ := still b q f hb hq hf ho hne
    rw [a1, a2]
  · obtain ⟨q, hq⟩ := first_ex hR hb f
    have old : ∀ f, Fol e f ∧ Own b (colOf e f) → Off Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) f →
        Off Ξ (placesAt r α c t) (aimsAt r α c t) f ∨ (f = q ∧ ∀ g, Fol e g → Own b (colOf e g) → g ≠ q → (placesAt r α c t g).2 = Ξ) := fun f hf hfo => by
      by_cases hfq : f = q
      swap
      · obtain ⟨a1, a2⟩ := still b q f hb hq hf.1 hf.2 hfq
        exact .inl (.inl (hfo.elim (fun h => by rwa [a1] at h) fun h => by rwa [a2] at h))
      by_contra hcon
      rw [not_or] at hcon
      have h3 : (placesAt r α c t f).2 = Ξ := by_contra fun h => hcon.1 (.inl h)
      have h4 : (aimsAt r α c t f).2 = Ξ := by_contra fun h => hcon.1 (.inr h)
      rcases look_event D hA hW hf.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, β, Z, b0, b1, e2, hZ | hZ | hZ⟩
      · rcases hfo with h | h
        · exact h (by rw [e1, h3, h4]; ring)
        · exact h (e2.trans h4)
      · rcases hfo with h | h
        · exact h (e1.trans h3)
        · exact h (by rw [e2, hZ, h3]; ring)
      · obtain ⟨b', l, k, ⟨hl, ho', -⟩, hd⟩ := hZ
        obtain rfl := own_unique hb hl.1 (on_col f) hf.2 ho'
        exact hcon.2 ⟨hfq, fun g hg hgo hgq => (hd g hg (hfq ▸ hgq) hgo).1.resolve_right (norow g hg)⟩
      · exact nob hf.1 hZ
    have new : ∀ f g, Fol e f ∧ Own b (colOf e f) → Fol e g ∧ Own b (colOf e g) → Off Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) g →
        (f = q ∧ ∀ g, Fol e g → Own b (colOf e g) → g ≠ q → (placesAt r α c t g).2 = Ξ) → f = g := fun f g hf hg h2 ⟨h3, h4⟩ => by
      by_contra hne
      have hgq : g ≠ q := fun h => hne (h3.trans h.symm)
      obtain ⟨a1, a2⟩ := still b q g hb hq hg.1 hg.2 hgq
      have a3 := h4 g hg.1 hg.2 hgq
      exact h2.elim (fun h => h (a1.trans a3)) fun h => h (a2.trans a3)
    rcases old f hf h1 with h3 | h3
    · rcases old g hg h2 with h4 | h4
      · exact h.most b f g hb hf hg h3 h4
      · exact (new g f hg hf h1 h4).symm
    · exact new f g hf hg h2 h3
  · have hlt := D.lead t hl
    have hb := hl.1
    have hb0 := ne_zero D.n5 D.even hb
    obtain ⟨w1, w2, w3⟩ := h.way b l q hlt hq
    have core : ¬ Uncalled w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) q →
        Sinks e w.1.col b Ξ (placesAt r α c t) q (placesAt r α c t l) (aimsAt r α c t l) := fun h' => by
      by_cases hU : Uncalled w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) q
      · have h1 := called_point D hA hW hlt hq.1 hU h'
        have h2 := w2 0 le_rfl zero_le_one (by rwa [part_zero])
        rwa [part_zero] at h2
      · exact w3 hU
    rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
    · rw [e1, e2]
      refine ⟨w1.move b0 b1, fun γ g0 g1 hP => ?_, fun h' => ((core h').move b0 b1).mono drop⟩
      rw [part_part] at hP ⊢
      exact (w2 _ (by nlinarith) (by nlinarith) hP).mono drop
    · have hG := (look_go D.n5 D.even (D.cells t) hA hlt hq high hQ (hH q hq.1.1).1.2 hW hd).toward hb0 b0 b1
      rw [e1, hz]
      exact ⟨hG.lone D.n5 D.even hb hq.1, fun γ g0 g1 hP => hG.passes D.n5 D.even hb hq.1 g0 g1 hP,
        fun h' => hG.sinks D.n5 D.even hb hq.1 (core (by rw [e1]; exact h')).start⟩

/-- `High.next_reads` for `Rich` teams. -/
theorem High.next (D : Even r α c e) (hR : Rich e w.1.col) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h)
    (h : High e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)) (hH : Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t))
    (high : ∀ f, Fol e f → Ξ - 5 / 4 < (placesAt r α c t f).2) :
    High e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) :=
  h.next_reads D hR ((h.fixed D.n5 D.even hR).reads D.n5 (D.cells t)) hW hH high

/-! ## The run from the first time at which a follower is low -/

/-- **The state of the run after a follower is low**, `G b` the follower of the half of `b` that was called to a wrong row, if there is one, not
counting the nearest one.  The followers that are `Loose` are as in `SevenAfterWrong.AfterCall`. -/
structure Later (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ)
    (G : ℝ → Option (Fin w.1.n)) (t : ℕ) : Prop where
  held : Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)
  low : ∃ f, Fol e f ∧ (placesAt r α c t f).2 ≤ Ξ - 5 / 4
  way : ∀ b l, Leads (placesAt r α c t) b l → Mode e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) G b l
  band : ∀ b l, Leads (placesAt r α c t) b l → G b ≠ none → Along b Ξ (placesAt r α c t l) (aimsAt r α c t l)
  once : ∀ b f, G b = some f → Base w.1.n b ∧ Own b (colOf e f)
  tame : ∀ f, Fol e f → Loose e G f → Tame e w.1.col Ξ f (placesAt r α c t f).2 (aimsAt r α c t f).2
  one : ∀ b f g, Base w.1.n b → (Fol e f ∧ Own b (colOf e f) ∧ Loose e G f) → (Fol e g ∧ Own b (colOf e g) ∧ Loose e G g) →
    SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f → SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) g → f = g
  near : ∀ b f g, Base w.1.n b → (Fol e f ∧ Own b (colOf e f) ∧ Loose e G f) → (Fol e g ∧ Own b (colOf e g) ∧ Loose e G g) →
    SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f → (placesAt r α c t f).2 = Ξ →
    |colOf e g - b| < |colOf e f - b| → AtRow e w.1.col Ξ (placesAt r α c t) g

/-- **The first time at which a follower is low.** -/
theorem High.later (D : Even r α c e) (hR : Varied e w.1.col) (h : High e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t))
    (hH : Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)) (hlow : ∃ f, Fol e f ∧ (placesAt r α c t f).2 ≤ Ξ - 5 / 4) :
    Later r α c e Ξ (fun _ => none) t := by
  have rest : ∀ b f, Base w.1.n b → Fol e f → Own b (colOf e f) → Loose e (fun _ => none) f → (aimsAt r α c t f).2 = (placesAt r α c t f).2 :=
    fun b f hb hf ho hL => by
      obtain ⟨q, hq⟩ := first_ex hR hb f
      exact h.rest b q f hb hq hf ho fun h => hL.2 b hb (h ▸ hq)
  refine ⟨hH, hlow, fun b l hl => ?_, fun _ _ _ h => absurd rfl h, fun _ _ h => absurd h.symm (Option.some_ne_none _), fun f hf hL => ?_,
    fun b f g hb hf hg mf mg => ?_, fun b f g hb hf hg mf hΞ _ => ?_⟩
  · obtain ⟨q, hq⟩ := first_ex hR hl.1 l
    obtain ⟨w1, -, w3⟩ := h.way b l q hl hq
    by_cases hU : Uncalled w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) q
    · exact .inr (.inr (.inr ⟨rfl, q, hq, hU, w1⟩))
    by_cases hw : ∃ f β, 0 ≤ β ∧ β ≤ 1 ∧ f ≠ q ∧ Wrong e w.1.col b Ξ f (partWay (placesAt r α c t l) (aimsAt r α c t l) β)
    · obtain ⟨f, β, b0, b1, hf, hw⟩ := hw
      exact .inr (.inl ⟨(w3 hU).2 f β b0 b1 hf hw, fun _ h => absurd h.symm (Option.some_ne_none _)⟩)
    · refine .inr (.inr (.inl ⟨rfl, fun f β b0 b1 h => ?_⟩))
      have : f = q := by_contra fun hf => hw ⟨f, β, b0, b1, hf, h⟩
      rwa [this]
  · by_cases hb : ∃ b, Base w.1.n b ∧ Own b (colOf e f)
    · obtain ⟨b, hb, ho⟩ := hb
      exact .inr (.inl (rest b f hb hf ho hL).symm)
    · exact absurd (own_base D.n5 D.even f) hb
  · have off : ∀ f, Fol e f ∧ Own b (colOf e f) ∧ Loose e (fun _ => none) f → SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f →
        Off Ξ (placesAt r α c t) (aimsAt r α c t) f := fun f _ hm => by
      by_contra hcon
      unfold Off at hcon
      rw [not_or, not_not, not_not] at hcon
      exact hm.1 hcon
    exact h.most b f g hb ⟨hf.1, hf.2.1⟩ ⟨hg.1, hg.2.1⟩ (off f hf mf) (off g hg mg)
  · exact absurd ⟨hΞ, (rest b f hb hf.1 hf.2.1 hf.2.2).trans hΞ⟩ mf.1

/-- **In this state the places are `Firm`**: at most two exceptions in a half, and two only after a wrong call.  The nearest
follower of a half does not count, as it is not `Far`. -/
theorem Later.firm (D : Even r α c e) (hR : Rich e w.1.col) (L : Later r α c e Ξ G t) : Firm e w.1.col Ξ (placesAt r α c t) := fun b hb => by
  set M := Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f) ∧ Loose e G f) ∧ SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f with hM
  set A := Finset.univ.filter fun f => G b = some f with hA
  have cM : M.card ≤ 1 := Finset.card_le_one.2 fun f hf g hg =>
    L.one b f g hb (Finset.mem_filter.1 hf).2.1 (Finset.mem_filter.1 hg).2.1 (Finset.mem_filter.1 hf).2.2 (Finset.mem_filter.1 hg).2.2
  have cA : A.card ≤ 1 := Finset.card_le_one.2 fun f hf g hg =>
    Option.some.inj ((Finset.mem_filter.1 hf).2.symm.trans (Finset.mem_filter.1 hg).2)
  have cU := Finset.card_union_le M A
  have hx : ∀ f, Ex e w.1.col b f → f ∉ M ∪ A → (placesAt r α c t f).2 = Ξ ∨ (placesAt r α c t f).2 = rowOf w.1.col Ξ f := fun f hf hW => by
    rw [Finset.mem_union, not_or] at hW
    have hfr : Loose e G f := ⟨fun b' h => by
      obtain ⟨hb', hp⟩ := L.once b' f h
      obtain rfl := own_unique hb' hb (on_col f) hp hf.2
      exact hW.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), fun b' hb' h => by
      obtain rfl := own_unique hb' hb (on_col f) h.1.2 hf.2
      exact h.not_far D.n5 D.even hb hf⟩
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

theorem Later.reads (D : Even r α c e) (hR : Rich e w.1.col) (L : Later r α c e Ξ G t) : Reads e w.1.col Ξ (placesAt r α c t) :=
  (L.firm D hR).reads D.n5 D.even (D.cells t)

/-- **One event keeps the state**; a wrong signal that can call a follower, not the nearest one, gives the `G b`
of this half. -/
theorem Later.next_reads (D : Even r α c e) (hA : Reads e w.1.col Ξ (placesAt r α c t)) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) (L : Later r α c e Ξ G t) :
    ∃ G', Later r α c e Ξ G' (t + 1) := by
  -- the follower of a half, not the nearest, that a wrong signal can call now
  set P : ℝ → Fin w.1.n → Prop := fun b f => (∃ l, Leads (placesAt r α c t) b l ∧ Wrong e w.1.col b Ξ f (placesAt r α c t l)) ∧
    ∀ q, First e b q → q ≠ f ∧ (placesAt r α c t q).2 = rowOf w.1.col Ξ q with hP
  set G' : ℝ → Option (Fin w.1.n) := fun b => if h : ∃ f, P b f then some h.choose else G b with hG'
  have uniq : ∀ {b f f'}, P b f → P b f' → f = f' := fun {b f f'} ⟨⟨l, hl, hw⟩, _⟩ ⟨⟨l', hl', hw'⟩, _⟩ => by
    obtain rfl := Settle.lead_one D.n5 (D.cells t) hl hl'
    exact hw.one hl.1 hw'
  have g1 : ∀ {b f}, P b f → G' b = some f := fun {b f} h => by
    have h' : ∃ f, P b f := ⟨f, h⟩
    rw [hG']; simp only
    rw [dite_eq_left h', uniq h'.choose_spec h]
  have g2 : ∀ {b f}, G b = some f → G' b = some f := fun {b f} h => by
    by_cases h' : ∃ f, P b f
    · obtain ⟨f', h1⟩ := h'
      obtain ⟨⟨l, hl, hw⟩, hq⟩ := id h1
      obtain ⟨p, hp, hpY⟩ := ((L.way b l hl).wrong D.n5 D.even hl.1 hw hq).2 f h
      rw [g1 h1, wrong_height D.n5 D.even hl.1 hw hp hpY.symm]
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
  have fr : ∀ {f}, Loose e G' f → Loose e G f := fun h => ⟨fun b h' => h.1 b (g2 h'), h.2⟩
  have ev := fun (f : Fin w.1.n) (hf : Fol e f) => reads_event D hA hW hf
  -- the ways of the leaders before the event
  have band0 : ∀ b l, Leads (placesAt r α c t) b l → G' b ≠ none → Along b Ξ (placesAt r α c t l) (aimsAt r α c t l) := fun b l hl hne => by
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hne
    rcases g3 hf with ⟨⟨l', hl', hw⟩, hq⟩ | h
    · obtain rfl := Settle.lead_one D.n5 (D.cells t) hl hl'
      have h1 := ((L.way b l hl).wrong D.n5 D.even hl.1 hw hq).1
      have := wrong_band D.n5 D.even hl.1 hw
      exact along_flat this (by rw [h1]; exact this)
    · exact L.band b l hl (by rw [h]; exact Option.some_ne_none _)
  have step : ∀ f, Fol e f → Loose e G' f → Tame e w.1.col Ξ f (placesAt r α c (t + 1) f).2 (aimsAt r α c (t + 1) f).2 ∧
      (AtRow e w.1.col Ξ (placesAt r α c t) f → AtRow e w.1.col Ξ (placesAt r α c (t + 1)) f) ∧
      ((placesAt r α c (t + 1) f).2 = Ξ → (placesAt r α c t f).2 = Ξ) ∧
      (SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) f → SevenRowsNear.Mid e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) f ∨
        ((placesAt r α c t f).2 = Ξ ∧ ∀ b, Base w.1.n b → Own b (colOf e f) → ∀ g, Fol e g → g ≠ f → Own b (colOf e g) →
          ((placesAt r α c t g).2 = Ξ ∨ (placesAt r α c t g).2 = rowOf w.1.col Ξ g) ∧
          (|colOf e g - b| < |colOf e f - b| → (placesAt r α c t g).2 = rowOf w.1.col Ξ g))) := fun f hf hfr => by
    have ht := L.tame f hf (fr hfr)
    have hev := look_event D hA hW hf
    have a2 : AtRow e w.1.col Ξ (placesAt r α c t) f → AtRow e w.1.col Ξ (placesAt r α c (t + 1)) f := fun h => by
      rcases hev with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
      · exact AtRow.move h (ht.at_row h) b0 b1 e1
      · unfold AtRow; rw [e1]; exact h
    refine ⟨?_, a2, fun h => ?_, fun hM => ?_⟩
    · rcases hev with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, β, Z, b0, b1, e2, hZ⟩
      · rw [e1, e2]; exact ht.move b0 b1
      · rw [e1, e2]
        refine tame_call D.n5 D.even hf hZ (fun b l hl hw h => ?_) b0 b1
        have ne : ∀ q, First e b q → q ≠ f := fun q hq h' => hfr.2 b hl.1 (h' ▸ hq)
        exact hfr.1 b (g1 ⟨⟨l, hl, hw⟩, fun q hq => ⟨ne q hq, h q hq (ne q hq)⟩⟩)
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
  have new : ∀ b f g, Base w.1.n b → (Fol e f ∧ Own b (colOf e f) ∧ Loose e G' f) → (Fol e g ∧ Own b (colOf e g) ∧ Loose e G' g) →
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
    have w0 : Mode e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) G' b l := by
      by_cases h' : ∃ f, P b f
      · obtain ⟨f, h1⟩ := h'
        obtain ⟨⟨l', hl', hw⟩, hq⟩ := id h1
        obtain rfl := Settle.lead_one D.n5 (D.cells t) hlt hl'
        refine .inr (.inl ⟨((L.way b l hlt).wrong D.n5 D.even hl.1 hw hq).1, fun g hg => ?_⟩)
        obtain rfl := Option.some.inj ((g1 h1).symm.trans hg)
        exact ⟨_, hw, rfl⟩
      · have e1 : G' b = G b := by rw [hG']; simp only; rw [dite_eq_right h']
        unfold Mode; rw [e1]; exact L.way b l hlt
    rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, hT⟩
    · unfold Mode
      rw [e1, e2]
      have pp : ∀ {γ}, 0 ≤ γ → γ ≤ 1 → 0 ≤ β + γ * (1 - β) ∧ β + γ * (1 - β) ≤ 1 := fun g0 g1 => ⟨by nlinarith, by nlinarith⟩
      rcases w0 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, q, hq, hU, hLo⟩
      · exact .inl (h.move b0 b1)
      · have e3 : (partWay (placesAt r α c t l) (aimsAt r α c t l) β).2 = (placesAt r α c t l).2 := by rw [part_snd, h1]; ring
        exact .inr (.inl ⟨h1.trans e3.symm, by rw [e3]; exact h2⟩)
      · refine .inr (.inr (.inl ⟨h1, fun f γ g0 g1 hw => ?_⟩))
        rw [part_part] at hw
        exact h2 f _ (pp g0 g1).1 (pp g0 g1).2 hw
      · by_cases hU' : Uncalled w.1.col Ξ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) q
        · exact .inr (.inr (.inr ⟨h1, q, hq, hU', hLo.move b0 b1⟩))
        · have hP := called_point D hA hW hlt hq.1 hU hU'
          refine .inr (.inr (.inl ⟨h1, fun f γ g0 g1 hw => ?_⟩))
          rw [part_part] at hw
          rw [hLo f _ 0 (pp g0 g1).1 (pp g0 g1).2 le_rfl zero_le_one hw (by rwa [part_zero])]
          exact hq
    · unfold Mode
      rw [e1]
      rcases reads_low D.n5 D.even (D.cells t) hA hlt L.low hQ hd with h1 | ⟨h1, h2⟩
      · exact .inl (h1.toward hT)
      · obtain ⟨β, -, -, hz, -⟩ := hT
        refine .inr (.inl ⟨by rw [hz]; simp only [part_snd, h2]; ring, fun g hg => ?_⟩)
        rcases w0 with h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h.start h1
        · exact h g hg
        · rw [h] at hg; exact absurd hg.symm (Option.some_ne_none _)
        · rw [h] at hg; exact absurd hg.symm (Option.some_ne_none _)
  · have hlt := D.lead t hl
    have w0 := band0 b l hlt hne
    rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
    · rw [e1, e2]; exact w0.move b0 b1
    · rw [e1, hz]
      exact (look_band D.n5 D.even (D.cells t) hA hlt w0.start L.low hQ hd).toward b0 b1
  · rcases g3 h with ⟨⟨l, hl, hw⟩, -⟩ | h
    · exact ⟨hl.1, hw.2.1⟩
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


/-- `Later.next_reads` for `Rich` teams. -/
theorem Later.next (D : Even r α c e) (hR : Rich e w.1.col) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) (L : Later r α c e Ξ G t) :
    ∃ G', Later r α c e Ξ G' (t + 1) := L.next_reads D (L.reads D hR) hW

/-- **The state of the run from any idle `OnRows` start without a low follower**, as long as the start is open. -/
theorem high_run (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hhigh : ∀ f, Fol e f → Ξ - 5 / 4 < (placesAt r α c 0 f).2) : ∀ t ≤ T, Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) ∧
      ((High e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) ∧ ∀ f, Fol e f → Ξ - 5 / 4 < (placesAt r α c t f).2) ∨ ∃ G, Later r α c e Ξ G t) := by
  intro t
  induction t with
  | zero =>
    rw [aims_start D]
    exact fun _ => ⟨fun f hf => ⟨h0.span f hf, h0.span f hf, .inl le_rfl⟩, .inl ⟨.init h0 hhigh, hhigh⟩⟩
  | succ t ih =>
    intro ht
    have hW := SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv (by omega : t ≤ T)
    obtain ⟨hH, ⟨h, high⟩ | ⟨G, L⟩⟩ := ih (by omega)
    · have hH' := hH.next D (h.fixed D.n5 D.even hR) hW
      have h' := h.next D hR hW hH high
      refine ⟨hH', ?_⟩
      by_cases hlow : ∃ f, Fol e f ∧ (placesAt r α c (t + 1) f).2 ≤ Ξ - 5 / 4
      · exact .inr ⟨_, h'.later D hR hH' hlow⟩
      · exact .inl ⟨h', fun f hf => not_le.1 fun h => hlow ⟨f, hf, h⟩⟩
    · obtain ⟨G', L'⟩ := L.next D hR hW
      exact ⟨L'.held, .inr ⟨G', L'⟩⟩

/-- **Item (1).**  `Rich` teams, even `n`, an admitted run from a frame, any idle `OnRows` start: as long as the start is open, every view reads `Ξ`,
and the followers are between the lowest row and `Ξ`. -/
theorem reads_open (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (ht : t ≤ T) :
    Reads e w.1.col Ξ (placesAt r α c t) ∧ Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t) := by
  by_cases hlow : ∃ f, Fol e f ∧ (placesAt r α c 0 f).2 ≤ Ξ - 5 / 4
  · obtain ⟨Y, h⟩ := after_run D hFr hR hOv h0 hlow
    obtain ⟨G, L⟩ := h t ht
    exact ⟨L.reads D hR, L.held⟩
  · obtain ⟨hH, ⟨h, -⟩ | ⟨G, L⟩⟩ := high_run D hFr hR hOv h0 (fun f hf => not_le.1 fun h => hlow ⟨f, hf, h⟩) t ht
    · exact ⟨(h.fixed D.n5 D.even hR).reads D.n5 (D.cells t), hH⟩
    · exact ⟨L.reads D hR, hH⟩

/-! ## The end of the start -/

/-- **An open run in which only `Ξ` is read**: `SevenRichRests.Kept` without a low follower. -/
structure Going (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ H : ℝ) (T : ℕ) : Prop where
  even : Even r α c e
  frame : IsFrame w.1.n α c (Finset.univ.image w.1.start)
  rich : Varied e w.1.col
  opened : ∀ t ≤ T, ¬ Over r α c t
  reads : ∀ t ≤ T, Reads e w.1.col Ξ (placesAt r α c t)
  held : ∀ t ≤ T, Held e w.1.col Ξ (placesAt r α c t) (aimsAt r α c t)
  spread : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H

namespace Going

variable {N m : ℕ} (K : Going r α c e Ξ H T)

include K

theorem sub {T' : ℕ} (h : T' ≤ T) : Going r α c e Ξ H T' :=
  ⟨K.even, K.frame, K.rich, fun t ht => K.opened t (ht.trans h), fun t ht => K.reads t (ht.trans h), fun t ht => K.held t (ht.trans h), K.spread⟩

theorem noWait (ht : t ≤ T) : ¬ ∃ h, WaitX (placesAt r α c t) h :=
  SevenRowGroups.no_wait K.even.pos K.even.adm K.even.n5 K.even.two K.frame K.opened ht

theorem foll : ∃ f, Fol e f := by
  obtain ⟨b, l, hl⟩ := Settle.lead_ex K.even.n5 (K.even.cells 0)
  obtain ⟨q, hq⟩ := first_ex K.rich hl.1 l
  exact ⟨q, hq.1.1⟩

/-- `SevenRichRests.Kept.heights`. -/
theorem heights (ht : t ≤ T) (hl : Leads (placesAt r α c t) b l) :
    |(placesAt r α c t l).2 - Ξ| ≤ H + 3 * (palette w.1.col).card + 3 ∧ |(aimsAt r α c t l).2 - Ξ| ≤ H + 3 * (palette w.1.col).card + 3 := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (K.spread l l)
  obtain ⟨f₀, hf₀⟩ := K.foll
  have st : ∀ u, 0 ≤ u → u ≤ T → ∀ f, Fol e f → Ξ - (palette w.1.col).card - 1 - H ≤ (placesAt r α c u f).2 ∧ (placesAt r α c u f).2 ≤ Ξ + H :=
    fun u _ hu f hf => by
      have h1 := (K.held u hu f hf).1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have z : ∀ b l, Leads (placesAt r α c 0) b l →
      (Ξ - (palette w.1.col).card - 1 - H - 2 * (palette w.1.col).card - 2 ≤ (placesAt r α c 0 l).2 ∧
        (placesAt r α c 0 l).2 ≤ Ξ + H + (palette w.1.col).card + 1 / 2) ∧
      Ξ - (palette w.1.col).card - 1 - H - 2 * (palette w.1.col).card - 2 ≤ (aimsAt r α c 0 l).2 ∧
        (aimsAt r α c 0 l).2 ≤ Ξ + H + (palette w.1.col).card + 1 / 2 := fun _ l _ => by
    have h2 := abs_le.1 (K.spread l f₀)
    have h3 := (K.held 0 (Nat.zero_le _) f₀ hf₀).1
    rw [aims_start K.even]
    exact ⟨⟨by linarith [h2.1, h3.1], by linarith [h2.2, h3.2]⟩, by linarith [h2.1, h3.1], by linarith [h2.2, h3.2]⟩
  have key : (Ξ - (palette w.1.col).card - 1 - H - 2 * (palette w.1.col).card - 2 ≤ (placesAt r α c t l).2 ∧
        (placesAt r α c t l).2 ≤ Ξ + H + (palette w.1.col).card + 1 / 2) ∧
      Ξ - (palette w.1.col).card - 1 - H - 2 * (palette w.1.col).card - 2 ≤ (aimsAt r α c t l).2 ∧
        (aimsAt r α c t l).2 ≤ Ξ + H + (palette w.1.col).card + 1 / 2 :=
    SevenNotFull.lead_band K.even (s := 0) (T := T) (lo := Ξ - (palette w.1.col).card - 1 - H) (hi := Ξ + H) st z t (Nat.zero_le t) ht b l hl
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := key
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **A homecoming or a good view of each leader in every `2 N + 3` epochs.** -/
theorem home_or_view (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (N + (N + 2) + 1) s T) (hl : Leads (placesAt r α c s) b l) :
    (∃ t, s ≤ t ∧ t ≤ T ∧ ∃ X, HomeX (placesAt r α c t) X) ∨
      ∃ t, s ≤ t ∧ t < T ∧ r.Looks t l ∧ SevenMixed.Snd w.1.col (placesAt r α c t) l := by
  have D := K.even
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (K.spread l l)
  have band : ∀ t ≤ T, ∀ f, Fol e f → Ξ - (palette w.1.col).card - 1 ≤ (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 ≤ Ξ :=
    fun t ht f hf => (K.held t ht f hf).1
  have near : ∀ t, s ≤ t → t ≤ T → ∀ i,
      |(placesAt r α c t i).2 - (Ξ - (palette w.1.col).card - 1)| ≤ H + 4 * (palette w.1.col).card + 4 := fun t _ t2 i => by
    rcases SevenSpan.lead_or (placesAt r α c t) i with hi | ⟨β, hi⟩
    · obtain ⟨a1, a2⟩ := band t t2 i ((fol_iff D.n5 (D.cells t)).2 hi)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have h2 := abs_le.1 (K.heights t2 hi).1
      exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  exact (SevenRowsReach.look_or_over D K.frame K.foll
    (fun t _ t2 f hf => ⟨(band t t2 f hf).1, by linarith [(band t t2 f hf).2]⟩) near hN hE hl).resolve_left fun ⟨t, h1, h2⟩ => K.opened t h1 h2

theorem view (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (N + (N + 2) + 1) s T) (noH : ∀ t, s ≤ t → t ≤ T → ¬ ∃ X, HomeX (placesAt r α c t) X)
    (hl : Leads (placesAt r α c s) b l) :
    ∃ t, s ≤ t ∧ t < T ∧ r.Looks t l ∧ SevenMixed.Snd w.1.col (placesAt r α c t) l :=
  (K.home_or_view hN hE hl).resolve_left fun ⟨t, h1, h2, h3⟩ => noH t h1 h2 h3

/-- **No homecoming later than `2 N + 4` epochs after the frame** (`SevenGoodForever.no_home_late`, for `Rich` teams). -/
theorem no_home_late (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween ((N + (N + 2) + 1) + 1) 0 s) (hK : ∀ t ≤ T, ¬ Close e w.1.col Ξ (placesAt r α c t)) :
    ∀ t, s ≤ t → t ≤ T → ¬ ∃ X, HomeX (placesAt r α c t) X := by
  intro t hst ht hX
  have D := K.even
  have O : SevenGoodForever.Open r α c e Ξ T := ⟨D, K.rich, K.reads, fun _ => K.noWait, hK, K.opened, fun t ht f hf =>
    ⟨(K.held t ht f hf).1.2, (K.held t ht f hf).2.2⟩⟩
  obtain ⟨m, E₁, E₂⟩ := epochs_add (N + (N + 2) + 1) hE
  have hms := epochs_le E₂
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells 0)
  obtain ⟨X, hX'⟩ := id hX
  obtain rfl := (K.reads t ht).home hX'
  rcases (K.sub (by omega : m ≤ T)).home_or_view hN E₁ hl with ⟨t₀, -, h1, h2⟩ | ⟨u, -, h1, -, h2⟩
  · exact O.no_home_after h2 h1 E₂ hst ht hX
  · obtain ⟨β, j, hj, hne⟩ := hX'.2.2
    obtain ⟨_, _, D₂⟩ := SevenCalledBack.duo_of D hj
    exact absurd (O.good_low (by omega) (D.lead u hl) h2 (D.lead u hj))
      (not_le.2 (O.above D₂.symm ht (SevenGoodForever.home_high hX' hj D₂.b0' hne) u (by omega)))

/-- **The followers reach the rows** within `(2 n - 3) (2 N + 3)` epochs without a homecoming (`SevenRichRests.Kept.close`, from any time). -/
theorem close (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (noH : ∀ t, s ≤ t → t ≤ T → ¬ ∃ X, HomeX (placesAt r α c t) X)
    (hE : r.EpochsBetween ((2 * w.1.n - 3) * (N + (N + 2) + 1)) s T) : ∃ t ≤ T, Close e w.1.col Ξ (placesAt r α c t) := by
  by_contra hno
  have hsT := epochs_le hE
  have D := K.even
  have hK : ∀ t ≤ T, ¬ SevenRowGroups.Close e w.1.col Ξ (placesAt r α c t) := fun t h h' => hno ⟨t, h, h'⟩
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells s)
  obtain ⟨b', l', DD⟩ := SevenCalledBack.duo_of D hl
  have st : ∀ {b l}, Leads (placesAt r α c s) b l → ∀ s' T', s ≤ s' → T' ≤ T → SevenGoodViews.Stretch r α c e Ξ b l s' T' := fun {b l} hl s' T' h1 h2 =>
    ⟨D, K.rich, fun t ht => K.reads t (ht.trans h2), fun t ht => K.noWait (ht.trans h2), fun t ht => hK t (ht.trans h2),
      fun t a1 a2 => noH t (h1.trans a1) (a2.trans h2), fun t => D.lead t hl⟩
  obtain ⟨τ, t0, t1, t2⟩ := SevenGoodViews.blocks _ hE
  have step : ∀ j < 2 * w.1.n - 3, τ j ≤ τ (j + 1) := fun j hj => epochs_le (t1 j hj)
  have mono : ∀ i j, i ≤ j → j ≤ 2 * w.1.n - 3 → τ i ≤ τ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (step j (by omega))
  have count : ∀ {b l}, Leads (placesAt r α c s) b l →
      ((Finset.range (2 * w.1.n - 3)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t l).card + 2 ≤ w.1.n :=
    fun {b l} hl => by
      refine (st hl s T le_rfl le_rfl).bad_blocks (M := 2 * w.1.n - 3) (τ := τ) t0.ge step t2
        (fun j hj => ?_) fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩
      have hs : s ≤ τ j := t0.ge.trans (mono 0 j (Nat.zero_le _) hj.le)
      have hT : τ (j + 1) ≤ T := (mono (j + 1) _ hj le_rfl).trans t2
      obtain ⟨t, a1, a2, a3, a4⟩ := (K.sub hT).view hN (t1 j hj) (fun t h1 h2 => noH t (hs.trans h1) (h2.trans hT)) (D.lead _ hl)
      exact ⟨t, a1, a2, a3, a4⟩
  have c1 := count hl
  have c2 := count (DD.lead s)
  have hN2 : 2 ≤ N := by
    have hρ : 0 < δ / α := DD.step_pos
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have hH0 : 0 ≤ H := (abs_nonneg _).trans (K.spread l l)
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
    have hs : s ≤ τ j := t0.ge.trans (mono 0 j (Nat.zero_le _) hj'.le)
    have hT : τ (j + 1) ≤ T := (mono (j + 1) _ hj' le_rfl).trans t2
    refine K.opened _ hT (.inl (SevenGoodForever.good_clean DD.symm (st hl _ _ hs hT) (st (DD.lead s) _ _ hs hT) (fun t a1 a2 β i hi hk => ?_)
      (epochs_fewer (t1 j hj') (by omega))))
    by_contra hS
    rcases DD.third hi with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hcon.2 ⟨hj, t, a1, a2, hk, hS⟩
    · exact hcon.1 ⟨hj, t, a1, a2, hk, hS⟩
  have h4 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at h4
  have := D.n5
  omega

/-- **Once the followers are near their rows there is no homecoming.** -/
theorem close_no_home (hK : Close e w.1.col Ξ (placesAt r α c s)) : ∀ t, s ≤ t → t ≤ T → ¬ ∃ X, HomeX (placesAt r α c t) X := by
  obtain ⟨f, hf⟩ := K.foll
  have low : ∀ t, s ≤ t → t ≤ T → (placesAt r α c t f).2 ≤ Ξ - 5 / 4 := fun t hst => by
    induction t, hst using Nat.le_induction with
    | base => exact fun _ => AtRow.low (e := e) ⟨hK.near f hf, hK.far f⟩
    | succ t _ ih =>
      intro ht
      have h := ih (by omega)
      rcases K.even.event t f with ⟨β, b0, b1, e1, -⟩ | hL
      · rw [e1, part_snd]
        exact mix_le b0 b1 h ((K.held t (by omega) f hf).2.2.elim (fun h' => h'.trans h) id)
      · rw [hL.1]; exact h
  rintro t h1 h2 ⟨X, h⟩
  have h3 := (K.reads t h2).home h
  have h4 : (placesAt r α c t f).2 = X := h.1 f ((fol_iff K.even.n5 (K.even.cells t)).1 hf)
  linarith [low t h1 h2]

/-- **The rows are kept once they are reached** (`SevenAfterWrong.no_sunk` and `close_on`), up to `2 N + 4` epochs before the end of the open time. -/
theorem close_on (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hK : Close e w.1.col Ξ (placesAt r α c s)) (hE : r.EpochsBetween (1 + (N + (N + 2) + 1)) m T) : ∀ t, s ≤ t → t ≤ m →
    Close e w.1.col Ξ (placesAt r α c t) ∧ Close e w.1.col Ξ (aimsAt r α c t) := by
  have D := K.even
  have hmT := epochs_le hE
  have noH := K.close_no_home hK
  have aim : ∀ t, s ≤ t → t ≤ m → Close e w.1.col Ξ (placesAt r α c t) → Close e w.1.col Ξ (aimsAt r α c t) := fun t hst ht h => by
    by_contra h'
    obtain ⟨f, hf, hS⟩ := SevenPendingClose.reads_pending_sunk D K.reads (fun _ => K.noWait) (ht.trans hmT) h h'
    obtain ⟨m₂, ⟨m', E₁, E₂⟩, E₃⟩ := epochs_add 1 (epochs_earlier ht hE)
    have h0 := epochs_le (a := 1) ⟨m', E₁, le_rfl⟩
    have E₂ : m' ≤ m₂ := E₂
    obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells m₂)
    obtain ⟨u, h1, h2, -, h3⟩ := K.view hN E₃ (fun v h1 h2 => noH v (by omega) h2) hl
    have hP := SevenPendingClose.reads_sunk_places D K.reads (fun _ => K.noWait) hf hS E₁ (E₂.trans h1) h2.le
    exact SevenPendingClose.sunk_no_view D.n5 (D.cells u) D.two w.2.2.2 (K.reads u h2.le) hf hP (D.lead u hl) h3
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun h => ⟨hK, aim s le_rfl h hK⟩
  | succ t hst ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (by omega)
    have key : ∀ f, Fol e f → AtRow e w.1.col Ξ (placesAt r α c (t + 1)) f := fun f hf => by
      have a : AtRow e w.1.col Ξ (placesAt r α c t) f := ⟨h1.near f hf, h1.far f⟩
      rcases reads_event D (K.reads t (by omega)) (K.noWait (by omega)) hf with ⟨β, b0, b1, e1, -⟩ | ⟨e1, -⟩
      · exact AtRow.move a ⟨h2.near f hf, h2.far f⟩ b0 b1 e1
      · unfold AtRow; rw [e1]; exact a
    have h3 : Close e w.1.col Ξ (placesAt r α c (t + 1)) := ⟨fun f hf => (key f hf).1, fun f hf => (key f hf.1).2 hf⟩
    exact ⟨h3, aim _ (by omega) h h3⟩

end Going

/-- Any idle `OnRows` start of a `Rich` team gives such a run. -/
theorem going (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H) : Going r α c e Ξ H T :=
  ⟨D, hFr, hR, hOv, fun _ ht => (reads_open D hFr hR hOv h0 ht).1, fun _ ht => (reads_open D hFr hR hOv h0 ht).2, hH⟩

/-- The epochs up to the rest: `2 N + 4` for the homecomings, and those of `SevenAfterWrong.restEpochs`. -/
def rowsEpochs (n N : ℕ) : ℕ := ((N + (N + 2) + 1) + 1) + restEpochs n N

/-- `over_or_rests` for every run that is `Going` as long as it is open. -/
theorem rests_of_going {N T₁ : ℕ} (hG : (∀ t ≤ T, ¬ Over r α c t) → Going r α c e Ξ H T)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (rowsEpochs w.1.n N) 0 T₁) (hT : T₁ ≤ T) :
    (∃ t ≤ T, Over r α c t) ∨ ∀ t, T₁ ≤ t → t ≤ T → SevenRowGroups.Rests r α c e Ξ t := by
  by_cases hO : ∃ t ≤ T, Over r α c t
  · exact .inl hO
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hO ⟨t, h, h'⟩
  have K := hG hOv
  have D := K.even
  have hFr := K.frame
  have hR := K.rich
  obtain ⟨m₀, E₀, E'⟩ := epochs_add _ hE
  obtain ⟨m, E, E₃⟩ := epochs_add _ E'
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add _ E
  have h1 := epochs_le E₂
  have h2 := epochs_le E₃
  obtain ⟨s, hs, hK⟩ : ∃ t ≤ m₁, Close e w.1.col Ξ (placesAt r α c t) := by
    by_contra hno
    have K₁ := K.sub ((h1.trans h2).trans hT)
    exact hno (K₁.close hN (K₁.no_home_late hN E₀ fun t ht h => hno ⟨t, ht, h⟩) E₁)
  have hsm := hs.trans h1
  have on := (K.sub hT).close_on hN hK E₃
  have hr : SevenRowGroups.Rests r α c e Ξ m := by
    refine SevenRowGroups.rests_of_looks D hFr hR (s₀ := s) hOv (h2.trans hT) (fun t a1 a2 => (on t a1 a2).1) (on m hsm le_rfl).2 hsm fun b l hl => ?_
    have K₂ := K.sub (h2.trans hT)
    obtain ⟨u, u0, u1, u2, u3⟩ := K₂.view hN (epochs_earlier hs E₂) (K₂.close_no_home hK) (D.lead s hl)
    exact ⟨u, u0, u1, SevenGoodForever.looking D u2, SevenMixed.Duo.sees_iff.2 (.inr u3)⟩
  exact .inr fun t a1 a2 => SevenRowGroups.rests_on D hFr hR hOv hr t (h2.trans a1) a2

/-- **The rest.**  Even `n`, a `Rich` team, an admitted run from a frame, any idle `OnRows` start.  With `rowsEpochs n N` epochs from the frame up to
`T₁`: the start is over at some time up to `T`, or `Rests` holds from `T₁` on up to `T`. -/
theorem over_or_rests {N T₁ : ℕ} (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (rowsEpochs w.1.n N) 0 T₁) (hT : T₁ ≤ T) :
    (∃ t ≤ T, Over r α c t) ∨ ∀ t, T₁ ≤ t → t ≤ T → SevenRowGroups.Rests r α c e Ξ t :=
  rests_of_going (fun hOv => going D hFr hR hOv h0 hH) hN hE hT

/-- The epochs from the frame for an `OnRows` start of `n` robots; `S` is the size of the start (`SevenStartEnds.size`). -/
def openEpochs (n N S : ℕ) : ℕ := rowsEpochs n N + SevenRestsShared.allEpochs n N S

/-- `over_from_frame` for every run that is `Going` as long as it is open. -/
theorem over_of_going {N : ℕ} (hG : (∀ t ≤ T, ¬ Over r α c t) → Going r α c e Ξ H T)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (openEpochs w.1.n N (SevenStartEnds.size δ w.1)) 0 T) : ∃ t ≤ T, Over r α c t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  by_contra hO
  have K := hG fun t h h' => hO ⟨t, h, h'⟩
  obtain ⟨m, E₁, E₂⟩ := epochs_add _ hE
  have hm := epochs_le E₂
  rcases rests_of_going hG (by linarith) E₁ hm with h | h
  · exact hO h
  · exact hO (SevenNotFull.over_of_rests K.even K.frame K.rich (R₀ := H + 3 * (palette w.1.col).card + 3) (fun b l hl => K.heights hm hl) (by linarith)
      (h m le_rfl hm) E₂)

/-- **Item (2)**: even `n`, a `Rich` team, an admitted run from a frame, any idle `OnRows` start, with a follower `5/4` below `Ξ` or without.  Within
`openEpochs n N size` epochs from the frame the start of our revised program is over. -/
theorem over_from_frame {N : ℕ} (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Rich e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (openEpochs w.1.n N (SevenStartEnds.size δ w.1)) 0 T) : ∃ t ≤ T, Over r α c t :=
  over_of_going (fun hOv => going D hFr hR hOv h0 hH) hN hE

end runs
end SevenLateLow
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
