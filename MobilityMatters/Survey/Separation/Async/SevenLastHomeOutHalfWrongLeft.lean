module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalfWrong

@[expose] public section

/-!
# Even teams, case B with both leaders home: several wrong old targets on the followers' own rows, two colours

Hub task 7962, after 7940 (`SevenLastHomeOutHalfWrong.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `HalfWrongLeft`: two new cases of it are over in time, the rest is open.

**The question.**  In `HalfWrong` the leader `l'` looks from its end `(b', H)`, the places are those of a service on `H`, and some old target (one from an earlier look) is wrong.  7940 ends the start if exactly one follower has a wrong target, on its own row, some
other follower has its colour, and the leader of its half has not (`LoneWrong`).  `HalfWrongLeft` is what is left; a second wrong target is its first case.

## Results

1. **`over_of_many`**: let `F` be a set of followers with wrong old targets, each a `Stray`: it is on its own row under `H`, its target is at least `1/2` and less than `3/2` below this row, the leader of its half has another colour, and it has the second colour of the
   palette or some follower outside `F` has its colour.  Let all else be orderly for a service on `H`, and let `F` have at most `n - 7` robots (`ManyWrong`).  Then the start is over in time.
2. **`over_of_two`**: so for **exactly two** wrong targets of this kind and every even `n ≥ 10`.  The two may be in one half or in both, and of one colour or of two.
3. **`over_of_one`**: for one wrong target of this kind and every even `n ≥ 8`.  This is new if **no other follower has its colour** and this colour is the second one.
4. **The smaller residual** (`over_or_rest`): `HalfWrong` with two colours is over in time or `HalfWrongRest`, `HalfWrong` without `ManyWrong`, a condition on one state.  It is contained in `HalfWrongLeft` (`HalfWrongRest.left`), as `LoneWrong` is `ManyWrong` with one
   robot (`many_of_lone`).  `over_or_homeHalfRest` is the same for case B with both leaders home.

## Why

* *Phase 1* (`ManyWrong.next`): as long as nobody of `F` has left its row, all robots see the places of an orderly state, and behave as if the wrong targets were not there.
* *Phase 2* (`Slid`): let `f` be one that has left.  **Then every other follower that looks stays where it is** (`Slid.still`), also one of `F`: three followers at rest on `H` or on their rows, the *marks*, forbid every service view and fix the level of a final phase at `H`,
  and there `f` calls the leader of its half, which has not its colour.  So another stray goes on its old way and then rests for ever, less than `3/2` below its row.
* `Fallen` of 7940 asks that no follower but `f` is more than `1/4` below its row.  Its proofs use this for one follower of the colour of `f` only, and for a bound from below.  `Slid` asks for just that.
* **The second colour needs no such follower.**  `f` is strictly between `H - 4` and `H - 5/2`, and a mark on its row is at `H - 3/2` or `H - 5/2`.  A service on the height of a mark would have `f` on this height or `5/2` under it.
* **Three marks**: in an orderly state at most two followers are under way, so `n - 2 - 2 - |F|` followers rest outside `F`.

## Status

The names of hypotheses are those of 7940.  *Duo*: `D : Duo`, an admitted run of an even team with `n ≥ 5`, two colours or more, and its two leaders.  *Open*: `O : Opn … T`, `Duo` and not over up to `T`; with *`ht`*, `t ≤ T`.  *Two*: `hκ`, exactly two colours.
*Frame*: `hF`.  *Low*: `hB`.  *Sizes*: `hN`, `hJ`.  *Team*: `h : Team` for the places.  *Even*: `ho`.  *Slid*: `S : Slid` for places and targets.  *No wait*: `hW`, no complete break.  *Many*: `L : ManyWrong` at the time in question.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_many`** | Duo, Two, Frame, Low, Sizes, Many at `s`; `halfWrongEpochs J N` epochs from `s` to `T` | PROVED: over by `T` |
| **`over_of_two`** | Duo, `n ≥ 10`, Two, Frame, Low, Sizes; `HalfAway` at `s`; `f`, `f'` are `Stray` for the set `{f, f'}`; `rest`: every other robot is at its target; the same epochs | PROVED: over by `T` |
| **`over_of_one`** | the same with `n ≥ 8` and one robot `f` | PROVED: over by `T` |
| **`over_or_rest`** | Duo, Two, Frame, Low, Sizes; `HalfWrong` at `t`; the same epochs from `t` | PROVED: over by `T`, or `HalfWrongRest` at `t` |
| `over_or_homeHalfRest` | the hypotheses of `over_or_homeHalfLeft` of 7940 | PROVED: over by `T'`, or `HomeHalfRest` for one of the leaders |
| `HalfWrongRest.left`; `RestStep.leftStep`; `HomeHalfRest.homeHalfLeft` | `n ≥ 8`; the smaller residual | PROVED: containment |
| `many_of_lone`; `many_of_rest`; `ManyWrong.symm` | `LoneWrong`, `n ≥ 8`; `HalfAway`, Duo, the strays, `rest`; Many | PROVED |
| `ManyWrong.next` | Many, Duo | PROVED, one event |
| `Slid.next` | Slid, Open, `ht`, Two | PROVED, one event |
| `Slid.dark`; `Slid.ends` | Slid at `s`, Open, Two, a mark; for the second also Low, Sizes, `darkEpochs J N` epochs | PROVED, over time; the second is a contradiction |
| `Slid.no_home`, `no_service`, `blind`, `good`, `still`, `falls` | Slid, and Team, Even, Two, No wait where stated | PROVED, one state or one look |
| `Slid.low`, `lane_of`, `l_ne`, `high`, `sent`, `svc`, `one_down`, `triple`, `couple`, `rows`, `top_of`, `not_below`, `not_above`, `calls`, `on_base`, `final`; `marks_many`, `mix_gt`, `hold_in`, `hold_out` | as in their statements | PROVED: helpers |
| `Slid`, `Stray`, `ManyWrong`, `hold`, `HalfWrongRest`, `RestStep`, `HomeHalfRest` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  The proofs about `Slid` follow those about `Fallen` of 7940 step by step, but for `no_home` and `no_service`; the accepted file is not changed.

**Not covered here**, neither proved nor refuted, all in `HalfWrongRest`:

* **Two wrong targets and `n = 8`**, or more than `n - 7` of them: only two marks are sure, and two leaders on signal points for both could show a service on a level under `H`.
* **A wrong target of a follower that is not on its own row**: it is on `H`, or between `H` and its row, or below its row.
* **Another depth**: a target above the place, or less than `1/2` below it, or `3/2` or more below it.
* **The leader of its half has its colour**.
* **No follower outside `F` has its colour, and this is the first colour**: then `f` and all others could be level at `H - 5/2`.
* **The leader `l` with a wrong target**, for example straight up from its end.
* **Which of these cases, and which states of `ManyWrong` that are not `LoneWrong`, occur** in an admitted run: no run is given, so it is not proved that `HalfWrongRest` is strictly smaller than `HalfWrongLeft`, only that it is contained in it.
* **Whether any of it occurs after a first last step** of case B (7932), and **three or more colours**.
* **`HalfStuck`**, the other alternative of `RestStep`, and everything else that 7940 and the files before it list as open: taken over.  So the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeOutHalfWrongLeft

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenSeenInside (seenBy)
open SevenLastBadInside (Shown svc_foll rank_ge gate)
open SevenLastAloneAfter (Dark darkEpochs dark_over snd_shown)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutSwing (SoonOld)
open SevenLastHomeOutSoon (fullEpochs)
open SevenLastHomeOutHalf (halfEpochs steepMoves)
open SevenLastHomeOutHalfServed
open SevenLastHomeOutHalfAway
open SevenLastHomeOutHalfWrong

/-! ## 1. Places and targets after a wrong follower has left its row -/

section static

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β H Z v X ρ : ℝ} {i j k k' p l l' f : Fin n} {z : ℝ × ℝ}
  {c d : Fin n → Fin m} {M F : Finset (Fin n)} {V : Fin n → Prop}

theorem mix_gt {u v γ L : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hu : L < u) (hv : L < v) : L < u + γ * (v - u) :=
  (lt_min hu hv).trans_le (mix_ge h0 h1 (min_le_left _ _) (min_le_right _ _))

/-- **The state after a wrong follower `f` has left its row downwards**: places `x` and targets `y`.  `f` belongs to the half of `b`, and the leader `l` of its half has not its colour; `f` is below its row, and its target at least `1/2` below.  Every follower and its target
is less than `3/2` below its row.  `f` has the second colour, or some other follower of its colour is at most `1/4` below its row.  At least three other followers, the *marks* `M`, rest on `H` or on their rows, and the leaders are in their lanes.  Unlike in `Fallen` other
followers may have wrong targets. -/
structure Slid (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (b b' : ℝ) (l l' f : Fin n) (M : Finset (Fin n)) (H : ℝ) : Prop where
  ld : Leads x b l
  ld' : Leads x b' l'
  ne : b ≠ b'
  b0 : b ≠ 0
  b0' : b' ≠ 0
  ff : Inner n (x f).1
  own : Own b (x f).1
  lead : col l ≠ col f
  three : 3 ≤ M.card
  mark : ∀ k ∈ M, k ≠ f ∧ Inner n (x k).1 ∧ y k = x k ∧ ((x k).2 = H ∨ (x k).2 = rowOf col H k)
  deep : ∀ j, Inner n (x j).1 → rowOf col H j - 3 / 2 < (x j).2 ∧ rowOf col H j - 3 / 2 < (y j).2
  place : (x f).2 < rowOf col H f
  aim : (y f).2 ≤ rowOf col H f - 1 / 2
  kin : (rk (palette col) (col f) : ℝ) = 2 ∨ ∃ g, g ≠ f ∧ Inner n (x g).1 ∧ col g = col f ∧ rowOf col H g - 1 / 4 ≤ (x g).2 ∧ rowOf col H g - 1 / 4 ≤ (y g).2
  lane : Lane b H (x l) (y l)
  lane' : Lane b' H (x l') (y l')

namespace Slid

variable (S : Slid col x y b b' l l' f M H)

include S

theorem low : (x f).2 < H - 3 / 2 := by
  have h1 := S.place
  have h2 := rowOf_le col H f
  linarith

/-- The two leaders are the only ones, and each is in its lane. -/
theorem lane_of (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) : β ≠ 0 ∧ Lane β H (x p) (y p) ∧ ((β = b ∧ p = l) ∨ (β = b' ∧ p = l')) := by
  rcases SevenColumnReturns.two_bases ho S.ld.1 S.ld'.1 S.ne.symm hp.1 with rfl | rfl
  · obtain rfl := h.lead_one hp S.ld; exact ⟨S.b0, S.lane, .inl ⟨rfl, rfl⟩⟩
  · obtain rfl := h.lead_one hp S.ld'; exact ⟨S.b0', S.lane', .inr ⟨rfl, rfl⟩⟩

theorem l_ne (h : Team x col e) : l ≠ l' := fun e' => S.ne (h.lead_base S.ld (e' ▸ S.ld'))

/-- A leader strictly inside is at most `1/3` below `H`. -/
theorem high (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hs : offs β (x p).1 < 0) : H - 1 / 3 ≤ (x p).2 :=
  (S.lane_of h ho hp).2.1.1.elim (fun h => h.1) fun h => absurd h.1 (not_le.2 hs)

/-- So a signal is given from a level that is at most `1/3` below `H`. -/
theorem sent (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hf : Foll n (x j).1) (hj : Own β (x j).1) (hs : x p = signalFor col x β Z j) : H - 1 / 3 ≤ Z := by
  obtain ⟨h1, h2⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h hf hj (rk_pos (mem_palette col j)) (rk_le _ _) hs
  linarith [S.high h ho hp h1]

/-- **No homecoming**: a mark is not level with `f`, or the follower of its colour is not. -/
theorem no_home (hκ : (palette col).card = 2) : ¬ ∃ Z, HomeX x Z := by
  rintro ⟨Z, hZ, -⟩
  obtain ⟨k, hk⟩ : M.Nonempty := Finset.card_pos.1 (by have := S.three; omega)
  obtain ⟨-, k1, -, k2⟩ := S.mark k hk
  have e1 := (hZ k k1).trans (hZ f S.ff).symm
  have h1 := S.low
  have h3 := S.place
  rw [row_val] at h3
  rcases k2 with k2 | k2
  · linarith
  rw [row_val] at k2
  rcases S.kin with r' | ⟨g, gf, fg, mate, h2, -⟩
  · rw [r'] at h3
    rcases two_ranks hκ (mem_palette col k) with r | r <;> rw [r] at k2 <;> linarith
  · have e2 := (hZ g fg).trans (hZ f S.ff).symm
    rw [row_val, mate] at h2
    rcases two_ranks hκ (mem_palette col k) with r | r <;> rcases two_ranks hκ (mem_palette col f) with r' | r' <;> rw [r] at k2 <;> rw [r'] at h2 h3 <;> linarith

/-- **What a service view says of a mark.**  The level is below `H`; the mark is on it, and then the level is low; or its leader holds a signal for it, and then the level is high. -/
theorem svc (h : Team x col e) (ho : ¬ Odd n) (hI : InService n (palette col) (Shown x c v) X) (cf : c f = col f) (hk : k ∈ M) (ck : c k = col k) :
    X + v < H ∧ (((x k).2 = X + v ∧ X + v ≤ H - 3 / 2) ∨ ∃ β p, Leads x β p ∧ Own β (x k).1 ∧ x p = signalFor col x β (X + v) k ∧
      rowOf col (X + v) k < (x k).2 ∧ (x k).2 < X + v ∧ H - 1 / 3 ≤ X + v) := by
  have hr := rank_ge col f
  have h3 := S.place
  have lt : X + v < H := by
    rcases svc_foll cf S.ff.foll hI with h1 | h1 | ⟨-, -, -, -, -, h1, -⟩ <;> rw [row_val] at * <;> linarith
  refine ⟨lt, ?_⟩
  obtain ⟨-, k1, -, k2⟩ := S.mark k hk
  have hr' := rank_ge col k
  have k3 : (x k).2 = H ∨ (x k).2 = H - ((rk (palette col) (col k) : ℝ) + 1 / 2) := k2
  rcases svc_foll ck k1.foll hI with h1 | h1 | ⟨β, p, hp, hb, hs, h1, h2⟩
  · rcases k3 with k3 | k3
    · linarith
    · exact .inl ⟨h1, by linarith⟩
  · rw [row_val] at h1
    rcases k3 with k3 | k3 <;> linarith
  · exact .inr ⟨β, p, hp, hb, hs, h1, h2, S.sent h ho hp k1.foll hb hs⟩

/-- Two marks cannot both be on the way down in one half. -/
theorem one_down (h : Team x col e) (hk : k ∈ M) (hk' : k' ∈ M) (hne : k ≠ k') (hp : Leads x β p) (o : Own β (x k).1) (o' : Own β (x k').1)
    (hs : x p = signalFor col x β Z k) (hp' : Leads x β j) (hs' : x j = signalFor col x β Z k') : False := by
  obtain rfl := h.lead_one hp hp'
  exact hne (h.signal_inj (Ξ := Z) hp.1 (S.mark k hk).2.1.foll o (S.mark k' hk').2.1.foll o' zero_le_one le_rfl (by rw [onWay_one, ← hs, hs'])).2

/-- Three marks. -/
theorem triple : ∃ k₁ ∈ M, ∃ k₂ ∈ M, ∃ k₃ ∈ M, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ :=
  Finset.two_lt_card.1 (show 2 < M.card from S.three)

/-- Two marks that are not `i`. -/
theorem couple (i : Fin n) : ∃ k₁ ∈ M, ∃ k₂ ∈ M, k₁ ≠ k₂ ∧ k₁ ≠ i ∧ k₂ ≠ i := by
  have h2 : 1 < (M.erase i).card := by
    have := Finset.pred_card_le_card_erase (s := M) (a := i); have := S.three; omega
  obtain ⟨f, hf, f', hf', ne⟩ := Finset.one_lt_card.1 h2
  obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hf
  obtain ⟨h6, h7⟩ := Finset.mem_erase.1 hf'
  exact ⟨f, h5, f', h7, ne, h4, h6⟩

/-- **No service is read** if all followers are shown right. -/
theorem no_service (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hc : ∀ j, Foll n (x j).1 → c j = col j) :
    ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have cf := hc f S.ff.foll
  have key := fun k (hk : k ∈ M) => (S.svc h ho hI cf hk (hc k (S.mark k hk).2.1.foll)).2
  by_cases hq : ∃ k ∈ M, (x k).2 = X + v ∧ X + v ≤ H - 3 / 2
  · obtain ⟨k, hk, h1, h2⟩ := hq
    have h3 := S.place
    have h6 := (S.deep f S.ff).1
    rw [row_val] at h3 h6
    have k2 : (x k).2 = H ∨ (x k).2 = H - ((rk (palette col) (col k) : ℝ) + 1 / 2) := (S.mark k hk).2.2.2
    rcases S.kin with r' | ⟨g, gf, fg, mate, h4, -⟩
    · rw [r'] at h3 h6
      have k3 : H - 5 / 2 ≤ X + v := by
        rcases k2 with k2 | k2
        · linarith
        · rcases two_ranks hκ (mem_palette col k) with r | r <;> rw [r] at k2 <;> linarith
      rcases svc_foll cf S.ff.foll hI with h5 | h5 | ⟨β, p, hp, hb, hs, -⟩
      · linarith
      · rw [row_val, r'] at h5; linarith
      · linarith [S.sent h ho hp S.ff.foll hb hs]
    · rw [row_val, mate] at h4
      have hf : (x f).2 = X + v := by
        rcases svc_foll cf S.ff.foll hI with h5 | h5 | ⟨β, p, hp, hb, hs, -⟩
        · exact h5
        · rw [row_val] at h5; linarith
        · linarith [S.sent h ho hp S.ff.foll hb hs]
      rcases svc_foll (hc g fg.foll) fg.foll hI with h5 | h5 | ⟨β, p, hp, hb, hs, -⟩
      · rcases k2 with k2 | k2
        · linarith
        · rcases two_ranks hκ (mem_palette col k) with r | r <;> rcases two_ranks hκ (mem_palette col f) with r' | r' <;> rw [r] at k2 <;> rw [r'] at h3 h4 <;> linarith
      · rw [row_val, mate] at h5
        linarith [rank_ge col f]
      · linarith [S.sent h ho hp fg.foll hb hs]
  · push Not at hq
    have key := fun k (hk : k ∈ M) => (key k hk).resolve_left fun h => absurd h.2 (not_le.2 (hq k hk h.1))
    obtain ⟨k₁, h1, k₂, h2, k₃, h3, n1, n2, n3⟩ := S.triple
    obtain ⟨β₁, p₁, l1, o1, s1, -⟩ := key k₁ h1
    obtain ⟨β₂, p₂, l2, o2, s2, -⟩ := key k₂ h2
    obtain ⟨β₃, p₃, l3, o3, s3, -⟩ := key k₃ h3
    have d1 : β₁ ≠ β₂ := by rintro rfl; exact S.one_down h h1 h2 n1 l1 o1 o2 s1 l2 s2
    have d2 : β₁ ≠ β₃ := by rintro rfl; exact S.one_down h h1 h3 n2 l1 o1 o3 s1 l3 s3
    have d3 : β₂ ≠ β₃ := by rintro rfl; exact S.one_down h h2 h3 n3 l2 o2 o3 s2 l3 s3
    exact (SevenColumnReturns.two_bases ho l1.1 l2.1 d1.symm l3.1).elim (fun h => d2 h.symm) fun h => d3 h.symm

/-- **In a final phase that is not read too high every mark is on its row.** -/
theorem rows (P : Pat col x V d Z) (top : Z < H + 5 / 4) (hk : k ∈ M) (vk : V k) : (x k).2 = rowOf col H k ∧ gap col x Z k = H - Z := by
  obtain ⟨-, k1, -, k2⟩ := S.mark k hk
  have h1 := (abs_le.1 (P.near k vk k1.foll)).2
  have hr := rank_ge col k
  have h2 : (x k).2 = rowOf col H k := k2.resolve_left fun h => by
    unfold gap at h1; rw [row_val, h] at h1; linarith
  exact ⟨h2, by unfold gap; rw [h2, row_val, row_val]; ring⟩

/-- The follower `f` bounds the level. -/
theorem top_of (P : Pat col x V d Z) (vf : V f) : Z < H + 1 / 4 := by
  have h1 := (abs_le.1 (P.near f vf S.ff.foll)).1
  have h2 := S.place
  unfold gap at h1; rw [row_val] at h1 h2; linarith

/-- **The level is not below `H`**: two marks above their rows would call across, both as the closest one. -/
theorem not_below (h : Team x col e) (ho : ¬ Odd n) (P : Pat col x V d Z) (top : Z < H + 5 / 4) (hk : k ∈ M) (vk : V k) (hk' : k' ∈ M) (vk' : V k') (hne : k ≠ k') : H ≤ Z := by
  by_contra lt
  have lt := not_le.1 lt
  have g1 := (S.rows P top hk vk).2
  have g2 := (S.rows P top hk' vk').2
  have f1 := (S.mark k hk).2.1.foll
  have f2 := (S.mark k' hk').2.1.foll
  have n1 : gap col x Z k ≠ 0 := by rw [g1]; linarith
  have n2 : gap col x Z k' ≠ 0 := by rw [g2]; linarith
  have hc := P.one k k' vk vk' f1 f2 n1 n2
  obtain ⟨β, p, hp, -, t1, c1⟩ := P.call k vk f1 n1
  obtain ⟨β', p', hp', -, t2, c2⟩ := P.call k' vk' f2 n2
  have t1 : ¬ Own β (x k).1 := t1.elim (fun h => by linarith [h.1]) fun h => h.2
  have t2 : ¬ Own β' (x k').1 := t2.elim (fun h => by linarith [h.1]) fun h => h.2
  have c1 := c1 k' vk' f2 hc.symm
  have c2 := c2 k vk f1 hc
  by_cases hb : β = β'
  · subst hb
    exact hne (h.foll_inj f1 f2 (dist_one ho hp.1 (h.onCol f1) (h.onCol f2) (le_antisymm c1 c2)))
  · have o : Own β' (x k).1 := by_contra fun o => hb (not_own_one hp.1 hp'.1 t1 o)
    exact absurd (own_closer hp'.1 (h.onCol f1) o t2) (not_lt.2 c2)

/-- **The level is not above `H`** if three marks are seen: they would call in their own halves, and two of them have one half. -/
theorem not_above (h : Team x col e) (ho : ¬ Odd n) (P : Pat col x V d Z) (top : Z < H + 5 / 4) (all : ∀ k ∈ M, V k) : Z ≤ H := by
  by_contra lt
  have lt := not_le.1 lt
  have key : ∀ k ∈ M, ∃ β, Base n β ∧ ∀ k' ∈ M, |(x k).1 - β| ≤ |(x k').1 - β| ∧ Own β (x k).1 := fun k hk => by
    have f1 := (S.mark k hk).2.1.foll
    have n1 : gap col x Z k ≠ 0 := by rw [(S.rows P top hk (all k hk)).2]; linarith
    obtain ⟨β, p, hp, -, t1, c1⟩ := P.call k (all k hk) f1 n1
    refine ⟨β, hp.1, fun k' hk' => ?_⟩
    have f2 := (S.mark k' hk').2.1.foll
    have g1 := (S.rows P top hk (all k hk)).2
    refine ⟨c1 k' (all k' hk') f2 (P.one k' k (all k' hk') (all k hk) f2 f1 (by rw [(S.rows P top hk' (all k' hk')).2]; linarith) n1), t1.elim (fun h => h.2) fun h => by linarith [h.1]⟩
  have two : ∀ {k k' β}, k ∈ M → k' ∈ M → k ≠ k' → Base n β → |(x k).1 - β| ≤ |(x k').1 - β| → |(x k').1 - β| ≤ |(x k).1 - β| → False := fun {k k' β} hk hk' hne hb c1 c2 => by
    have f1 := (S.mark k hk).2.1.foll
    have f2 := (S.mark k' hk').2.1.foll
    exact hne (h.foll_inj f1 f2 (dist_one ho hb (h.onCol f1) (h.onCol f2) (le_antisymm c1 c2)))
  obtain ⟨k₁, h1, k₂, h2, k₃, h3, n1, n2, n3⟩ := S.triple
  obtain ⟨β₁, l1, o1⟩ := key k₁ h1
  obtain ⟨β₂, l2, o2⟩ := key k₂ h2
  obtain ⟨β₃, l3, o3⟩ := key k₃ h3
  have d1 : β₁ ≠ β₂ := by rintro rfl; exact two h1 h2 n1 l1 (o1 _ h2).1 (o2 _ h1).1
  have d2 : β₁ ≠ β₃ := by rintro rfl; exact two h1 h3 n2 l1 (o1 _ h3).1 (o3 _ h1).1
  have d3 : β₂ ≠ β₃ := by rintro rfl; exact two h2 h3 n3 l2 (o2 _ h3).1 (o3 _ h2).1
  exact (SevenColumnReturns.two_bases ho l1 l2 d1.symm l3).elim (fun h => d2 h.symm) fun h => d3 h.symm

/-- **From the level `H` or higher `f` calls the leader of its half**, so this leader has the colour of `f` in the view. -/
theorem calls (h : Team x col e) (P : Pat col x V d Z) (vf : V f) (le : H ≤ Z) : d l = col f := by
  have h2 := S.place
  have g1 : gap col x Z f < 0 := by unfold gap; rw [row_val] at h2 ⊢; linarith
  obtain ⟨β, p, hp, hd, t1, -⟩ := P.call f vf S.ff.foll g1.ne
  have o : Own β (x f).1 := t1.elim (fun h => h.2) fun h => by linarith [h.1]
  obtain rfl := own_unique hp.1 S.ld.1 (h.onCol S.ff.foll) o S.own
  rwa [h.lead_one hp S.ld] at hd

/-- **A final phase that shows `f` and a mark right has all leaders on their base columns**, since `f` is off its row or the mark is. -/
theorem on_base (hF : InFinal n (palette col) (Shown x c v) X) (cf : c f = col f) (hk : k ∈ M) (ck : c k = col k) (hp : Leads x β p) : (x p).1 = β := by
  rcases hF.2 β hp.1 _ (SevenLastBadInside.Shown.mem p) hp.2 with h | h | h | ⟨h, -⟩
  · exact h.2.1
  · exact congrArg Prod.fst h
  · exact h.1
  · exfalso
    obtain ⟨-, k1, -, k2⟩ := S.mark k hk
    have e1 : (x f).2 - v = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h _ (SevenLastBadInside.Shown.mem f) S.ff.foll
    have e2 : (x k).2 - v = X - ((rk (palette col) (c k) : ℝ) + 1 / 2) := h _ (SevenLastBadInside.Shown.mem k) k1.foll
    have k3 : (x k).2 = H ∨ (x k).2 = H - ((rk (palette col) (col k) : ℝ) + 1 / 2) := k2
    have h2 := S.place
    rw [cf] at e1; rw [ck] at e2; rw [row_val] at h2
    have := rank_ge col k
    rcases k3 with k3 | k3 <;> linarith

/-- **A final phase that shows all followers right** is read under `H`, and `l` has the colour of `f` in it. -/
theorem final (h : Team x col e) (ho : ¬ Odd n) (hF : InFinal n (palette col) (Shown x c v) X) (hc : ∀ j, Foll n (x j).1 → c j = col j) : X + v = H ∧ c l = col f := by
  have P : Pat col x (fun j => Foll n (x j).1) c (X + v) := pat_of_final hF hc
  have top := S.top_of P S.ff.foll
  have mk := fun k hk => (S.mark k hk).2.1.foll
  obtain ⟨k₁, h1, k₂, h2, -, -, n1, -⟩ := S.triple
  have le := S.not_below h ho P (by linarith) h1 (mk _ h1) h2 (mk _ h2) n1
  exact ⟨le_antisymm (S.not_above h ho P (by linarith) mk) le, S.calls h P S.ff.foll le⟩

/-- **The other leader never has a good view.** -/
theorem blind (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) : ¬ Snd col x l' := by
  intro hS
  obtain ⟨c, hc, X, hI | hF⟩ := snd_shown hS
  · exact S.no_service h ho hκ (fun j hj => hc j fun e' => h.not_foll S.ld' (e' ▸ hj)) hI
  · have h1 := (S.final h ho hF fun j hj => hc j fun e' => h.not_foll S.ld' (e' ▸ hj)).2
    rw [hc l (S.l_ne h)] at h1
    exact S.lead h1

/-- **A good view of the leader `l`** is a final phase under `H`; `l` is on its base column, and it stays there, not above `H`. -/
theorem good (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) (hT : Turn col x l ρ z) :
    (x l).1 = b ∧ z.1 = b ∧ z.2 ≤ H := by
  obtain ⟨a, ha, hin, X, hX⟩ := hS
  have eS : Shown x (fun j => if j = l then a else col j) 0 = seenBy col x l a := by unfold Shown; simp only [sub_zero]
  have hc : ∀ j, Foll n (x j).1 → (fun j => if j = l then a else col j) j = col j := fun j hj => by
    show (if j = l then a else col j) = col j
    exact ite_eq_right fun e' : j = l => h.not_foll S.ld (e' ▸ hj)
  rcases hX with hI | hF
  · exact absurd (by rw [eS]; exact hI) (S.no_service (v := 0) (X := X) h ho hκ hc)
  have hF' : InFinal n (palette col) (Shown x (fun j => if j = l then a else col j) 0) X := by rw [eS]; exact hF
  obtain ⟨k, hk, -⟩ := S.triple
  have mk := (S.mark k hk).2.1.foll
  obtain rfl : X = H := by linarith [(S.final h ho hF' hc).1]
  have hb := S.on_base hF' (hc f S.ff.foll) hk (hc k mk) S.ld
  have P : Pat col x (fun j => Foll n (x j).1) _ (X + 0) := pat_of_final hF' hc
  have g1 := (S.rows P (by linarith) hk mk).2
  obtain ⟨zt, γ, g0, g2, hz, -, hzt⟩ := SevenSeenOver.lead_go h ho S.ld hT (S.no_home hκ) hW
    (fun β p hp => (hin β hp.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)) hp.2).2) ha hF ⟨k, mk, by rw [add_zero] at g1; rw [g1]; ring⟩
  have le := S.lane.2.1
  have key : zt.1 = b ∧ zt.2 ≤ X := by
    rcases hzt with ⟨-, rfl⟩ | ⟨-, h1, ⟨f, -, -, h2⟩ | ⟨-, ⟨rfl, -⟩ | ⟨h2, -⟩⟩⟩
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨h1, by rw [h2]; linarith [rowOf_le col X f]⟩
    · exact ⟨h1, le⟩
    · exact ⟨h1, h2.le⟩
  refine ⟨hb, ?_, ?_⟩
  · rw [hz]; show (x l).1 + γ * (zt.1 - (x l).1) = b
    rw [hb, key.1]; ring
  · rw [hz]; exact SevenLastInside.mix_le g0 g2 le key.2

/-- **Every follower but `f` stays**, also one with a wrong old target, as soon as it looks. -/
theorem still (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hW : ¬ ∃ H, WaitX x H) (hi : Foll n (x i).1) (hif : i ≠ f) (hT : Turn col x i ρ z) : z = x i := by
  obtain ⟨k₁, h1, k₂, h2, n1, n2, n3⟩ := S.couple i
  rcases SevenSeenService.foll_look h hW (S.no_home hκ) hi hT with h3 | home | ⟨β, p, hp, hob, Ξ, q, q1, q2, hs, hg, -⟩
  · exact h3
  · rcases look_pat h ho hi hT home with h3 | ⟨a, X, -, P, -⟩
    · exact h3
    · have top := S.top_of P hif.symm
      exact absurd (S.calls h P hif.symm (S.not_below h ho P (by linarith) h1 n2 h2 n3 n1)) S.lead
  rcases gate h hW (S.no_home hκ) hi hT with h3 | ⟨c, hc, ht, X, hI | hF⟩
  · exact h3
  · exfalso
    have cf := ht f hif.symm S.ff.foll
    have mk := fun k hk => (S.mark k hk).2.1.foll
    obtain ⟨p0, p1⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h hi hob q1 q2 hs
    have hi' := S.high h ho hp p0
    have le : (x p).2 - (x i).2 ≤ X := reach_le h hc hp.1 (hI.2.2 β hp.1 _ (SevenLastBadInside.Shown.mem p) hp.2)
    have key : ∀ k ∈ M, k ≠ i → _ := fun k hk hki => (S.svc h ho hI cf hk (ht k hki (mk k hk))).2.resolve_left fun h => by linarith [h.2]
    have fin : ∀ k ∈ M, k ≠ i → ∀ β' j, β = β' → Leads x β' j → Own β' (x k).1 → x j = signalFor col x β' (X + (x i).2) k → rowOf col (X + (x i).2) k < (x k).2 →
        (x k).2 < X + (x i).2 → False := by
      rintro k hk hki β' j rfl hj ok sk r1 r2
      obtain rfl := h.lead_one hj hp
      have eL : Ξ = X + (x i).2 := sig_level hp.1 h hi hob q1 q2 (mk k hk) ok (rk_pos (mem_palette col k)) (rk_le _ _) (hs.symm.trans sk)
      rw [← eL] at r1 r2
      rcases hg k (mk k hk) ok hki with h4 | h4 <;> linarith
    obtain ⟨β₁, p₁, l1, o1, s1, r1, r2, -⟩ := key k₁ h1 n2
    obtain ⟨β₂, p₂, l2, o2, s2, r3, r4, -⟩ := key k₂ h2 n3
    have d1 : β₁ ≠ β₂ := by rintro rfl; exact S.one_down h h1 h2 n1 l1 o1 o2 s1 l2 s2
    rcases SevenColumnReturns.two_bases ho l1.1 l2.1 d1.symm hp.1 with h3 | h3
    · exact fin k₁ h1 n2 β₁ p₁ h3 l1 o1 s1 r1 r2
    · exact fin k₂ h2 n3 β₂ p₂ h3 l2 o2 s2 r3 r4
  · exfalso
    obtain ⟨p0, -⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h hi hob q1 q2 hs
    rw [S.on_base hF (ht f hif.symm S.ff.foll) h1 (ht k₁ n2 (S.mark k₁ h1).2.1.foll) hp, offs_base (S.lane_of h ho hp).1] at p0
    exact lt_irrefl _ p0

/-- **The follower `f` keeps its band** when it looks. -/
theorem falls (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hW : ¬ ∃ H, WaitX x H) (idle : y f = x f) (hT : Turn col x f ρ z) :
    rowOf col H f - 3 / 2 < z.2 ∧ z.2 ≤ rowOf col H f - 1 / 2 := by
  have A : rowOf col H f - 3 / 2 < (y f).2 ∧ (y f).2 ≤ rowOf col H f - 1 / 2 := ⟨(S.deep f S.ff).2, S.aim⟩
  rw [idle] at A
  rcases SevenSeenService.foll_look h hW (S.no_home hκ) S.ff.foll hT with h3 | home | ⟨β, p, hp, hob, Ξ, q, q1, q2, hs, -, -, z1, z2⟩
  · rw [h3]; exact A
  · rcases look_pat h ho S.ff.foll hT home with h3 | ⟨a, X, ha, P, near, γ, s, g0, g1, hz, hs⟩
    · rw [h3]; exact A
    · obtain ⟨m1, m2⟩ := abs_le.1 near
      obtain ⟨s1, s2⟩ := abs_le.1 hs
      have er : row X (rk (palette col) a) = X - ((rk (palette col) a : ℝ) + 1 / 2) := rfl
      have ra := two_ranks hκ ha
      have rf := two_ranks hκ (mem_palette col f)
      rw [row_val] at A ⊢
      rw [er] at m1 m2 hz
      have top : X < H + 5 / 4 := by rcases ra with ra | ra <;> rcases rf with rf | rf <;> rw [ra] at m1 <;> rw [rf] at A <;> linarith [A.2]
      have all : ∀ k ∈ M, k ≠ f := fun k hk => (S.mark k hk).1
      obtain ⟨k₁, h1, k₂, h2, -, -, n1, -⟩ := S.triple
      obtain rfl : X = H := le_antisymm (S.not_above h ho P top all) (S.not_below h ho P top h1 (all _ h1) h2 (all _ h2) n1)
      obtain ⟨A1, A2⟩ := A
      rcases ra with ra | ra <;> rcases rf with rf | rf <;> rw [ra] at m1 m2 hz <;> rw [rf] at A1 A2 ⊢
      · linarith
      · linarith
      · rw [hz]; constructor <;> nlinarith
      · linarith
  · obtain ⟨p0, p1⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h S.ff.foll hob q1 q2 hs
    have hi := S.high h ho hp p0
    have q3 : (q : ℝ) ≤ 2 := by exact_mod_cast hκ ▸ q2
    have z1 : Ξ - ((q : ℝ) + 1 / 2) ≤ z.2 := z1
    refine ⟨?_, z2.trans A.2⟩
    rw [row_val]
    linarith [rank_ge col f]

end Slid

/-- **Three marks outside `F`**: in an orderly state of `n ≥ |F| + 7` robots at least three followers that are not in `F` rest on `H` or on their rows. -/
theorem marks_many (h : Team x col e) (ho : ¬ Odd n) (hC : Service.InOrder col x y H) (hl : Leads x b l) (hl' : Leads x b' l') (ne : b ≠ b') (F : Finset (Fin n)) (few : F.card + 7 ≤ n) :
    ∃ M : Finset (Fin n), 3 ≤ M.card ∧ ∀ k ∈ M, k ∉ F ∧ Inner n (x k).1 ∧ y k = x k ∧ ((x k).2 = H ∨ (x k).2 = rowOf col H k) := by
  obtain ⟨d, d', hd⟩ := rest_of_order h ho hC hl.1 hl'.1 ne l
  refine ⟨Finset.univ.filter fun k => k ∉ F ∧ Inner n (x k).1 ∧ y k = x k ∧ ((x k).2 = H ∨ (x k).2 = rowOf col H k), ?_, fun k hk => (Finset.mem_filter.1 hk).2⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.univ.filter fun k => k ∉ F ∧ Inner n (x k).1 ∧ y k = x k ∧ ((x k).2 = H ∨ (x k).2 = rowOf col H k) := ⟨_, rfl⟩
  rw [← hM]
  have sub : (Finset.univ : Finset (Fin n)) ⊆ (M ∪ F) ∪ {l, l', d, d'} := by
    intro j _
    rw [Finset.mem_union, Finset.mem_union]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hj : Inner n (x j).1
    · rcases hd j hj.foll with h1 | h1 | h1
      · by_cases hf : j ∈ F
        · exact .inl (.inr hf)
        · exact .inl (.inl (by rw [hM]; exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hf, hj, h1⟩))
      · exact .inr (.inr (.inr (.inl h1)))
      · exact .inr (.inr (.inr (.inr h1)))
    · unfold Inner at hj
      push Not at hj
      obtain ⟨β, h1, h2⟩ := hj
      rcases SevenColumnReturns.two_bases ho hl.1 hl'.1 ne.symm h1 with rfl | rfl
      · exact .inr (.inl (h.lead_one ⟨h1, h2⟩ hl))
      · exact .inr (.inr (.inl (h.lead_one ⟨h1, h2⟩ hl')))
  have c1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have c2 := Finset.card_union_le M F
  rw [Finset.card_univ, Fintype.card_fin] at c1
  have c3 : ({l, l', d, d'} : Finset (Fin n)).card ≤ 4 := Finset.card_le_four
  omega

/-- The targets `y`, but the places `x` for the robots of `F`. -/
def hold (F : Finset (Fin n)) (x y : Fin n → ℝ × ℝ) (j : Fin n) : ℝ × ℝ := if j ∈ F then x j else y j

theorem hold_in (h : j ∈ F) : hold F x y j = x j := by unfold hold; simp [h]

theorem hold_out (h : j ∉ F) : hold F x y j = y j := by unfold hold; simp [h]

end static

/-! ## 2. The class, and the first phase: no wrong follower has left -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f f' g i p : Fin w.1.n}
  {s t σ T T' T₁ N J : ℕ} {H B β : ℝ} {M F : Finset (Fin w.1.n)}

/-- **A follower `f` of `F` with a wrong old target on its own row** under `H`: the target is at least `1/2` and less than `3/2` below the row; the leader of the half of `f` has not its colour; and `f` has the second colour of the palette, or some follower outside `F` has
the colour of `f`. -/
structure Stray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (F : Finset (Fin w.1.n)) (H : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop where
  ff : Fo r α c f
  row : (plc r α c t f).2 = rowOf w.1.col H f
  aim : rowOf w.1.col H f - 3 / 2 < (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ rowOf w.1.col H f - 1 / 2
  side : (Own b (plc r α c 0 f).1 ∧ w.1.col l ≠ w.1.col f) ∨ (Own b' (plc r α c 0 f).1 ∧ w.1.col l' ≠ w.1.col f)
  kin : (rk (palette w.1.col) (w.1.col f) : ℝ) = 2 ∨ ∃ g, g ∉ F ∧ Fo r α c g ∧ w.1.col g = w.1.col f

/-- **Wrong old targets on the followers' own rows**, a condition on one state: every robot of `F` is a `Stray`; `F` has at least one robot and at most `n - 7`; the places are those of a team (so no leader is outside); and with their places for the targets of the robots of `F`
the state is orderly under `H`. -/
structure ManyWrong (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (F : Finset (Fin w.1.n)) (H : ℝ) (t : ℕ) : Prop where
  some : F.Nonempty
  few : F.card + 7 ≤ w.1.n
  stray : ∀ f ∈ F, Stray r α c b b' l l' F H t f
  tm : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (hold F (plc r α c t) (tgt r α c t)) H

theorem ManyWrong.symm (L : ManyWrong r α c e b b' l l' F H t) : ManyWrong r α c e b' b l' l F H t :=
  ⟨L.some, L.few, fun f hf => ⟨(L.stray f hf).ff, (L.stray f hf).row, (L.stray f hf).aim, (L.stray f hf).side.symm, (L.stray f hf).kin⟩, L.tm, L.order⟩

/-- **The first event at which a robot of `F` leaves**, or none: `ManyWrong` holds on with the same places of `F`, or the state is `Slid` for one of the two halves. -/
theorem ManyWrong.next (L : ManyWrong r α c e b b' l l' F H t) (D : Duo r α c e b b' l l') :
    (ManyWrong r α c e b b' l l' F H (t + 1) ∧ ∀ f ∈ F, plc r α c (t + 1) f = plc r α c t f) ∨
      ∃ f M, Slid w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) b b' l l' f M H ∨ Slid w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) b' b l' l f M H := by
  have hne : ∀ f ∈ F, tgt r α c t f ≠ plc r α c t f := fun f hf h => by
    have h1 := (L.stray f hf).aim.2; rw [h, (L.stray f hf).row] at h1; linarith
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have hi' : i ∉ F := fun h => hne i h idle
    have ef : ∀ f ∈ F, tgt r α c (t + 1) f = tgt r α c t f := fun f hf => tgt_keep D hi fun e' => hi' (e' ▸ hf)
    refine .inl ⟨⟨L.some, L.few, fun f hf => ?_, by rw [eP]; exact L.tm, ?_⟩, fun f _ => by rw [eP]⟩
    · have S := L.stray f hf
      exact ⟨S.ff, by rw [eP]; exact S.row, by rw [ef f hf]; exact S.aim, S.side, S.kin⟩
    · have h1 := order_look L.tm L.order (i := i) (by rw [hold_out hi']; exact idle) hT
      have h2 : hold F (plc r α c t) (tgt r α c (t + 1)) = Function.update (hold F (plc r α c t) (tgt r α c t)) i (tgt r α c (t + 1) i) := by
        funext j
        by_cases hj : j = i
        · rw [hj, Function.update_self, hold_out hi']
        · rw [Function.update_of_ne hj]
          by_cases hf : j ∈ F
          · rw [hold_in hf, hold_in hf]
          · rw [hold_out hf, hold_out hf, tgt_keep D hi hj]
      rw [eP, h2]
      exact h1
  · obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    obtain ⟨tm, or⟩ := Service.inOrder_stop L.tm L.order hγ
    obtain ⟨x, hx⟩ : ∃ x, x = fun j => partWay (plc r α c t j) (hold F (plc r α c t) (tgt r α c t) j) (γ j) := ⟨_, rfl⟩
    rw [← hx] at tm or
    have xF : ∀ f ∈ F, x f = plc r α c t f := fun f hf => by rw [hx]; simp only; rw [hold_in hf, mix_self]
    have xj : ∀ j, j ∉ F → x j = plc r α c (t + 1) j := fun j hj => by rw [hx, h1 j]; simp only; rw [hold_out hj]
    have yj : ∀ j, j ∉ F → hold F (plc r α c t) (tgt r α c t) j = tgt r α c (t + 1) j := fun j hj => by rw [hold_out hj, h2 j]
    by_cases hs : ∀ f ∈ F, plc r α c (t + 1) f = plc r α c t f
    · have ex : x = plc r α c (t + 1) := by
        funext j
        by_cases hj : j ∈ F
        · rw [xF j hj, hs j hj]
        · exact xj j hj
      rw [ex] at tm or
      have ey : hold F (plc r α c (t + 1)) (tgt r α c (t + 1)) = hold F (plc r α c t) (tgt r α c t) := by
        funext j
        by_cases hj : j ∈ F
        · rw [hold_in hj, hold_in hj, hs j hj]
        · rw [hold_out hj, hold_out hj, h2 j]
      refine .inl ⟨⟨L.some, L.few, fun f hf => ?_, tm, by rw [ey]; exact or⟩, hs⟩
      have S := L.stray f hf
      exact ⟨S.ff, by rw [hs f hf]; exact S.row, by rw [h2 f]; exact S.aim, S.side, S.kin⟩
    · right
      push Not at hs
      obtain ⟨f, hf, hs⟩ := hs
      have S := L.stray f hf
      have fresh : ∀ j, (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ j * ((tgt r α c t j).2 - (plc r α c t j).2) := fun j => by rw [h1 j]; rfl
      have key : ∀ {b₁ b₂ : ℝ} {l₁ l₂ : Fin w.1.n}, Duo r α c e b₁ b₂ l₁ l₂ → Own b₁ (plc r α c 0 f).1 → w.1.col l₁ ≠ w.1.col f →
          ∃ M, Slid w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) b₁ b₂ l₁ l₂ f M H := by
        intro b₁ b₂ l₁ l₂ D' own lead
        have fl : ∀ {β p}, Leads (plc r α c (t + 1)) β p → p ∉ F := fun hp hm => D'.inner (t + 1) (L.stray _ hm).ff _ hp.1 hp.2
        have ll := D'.lead (t + 1)
        have ll' := D'.lead' (t + 1)
        have lx : Leads x b₁ l₁ := ⟨ll.1, by rw [xj l₁ (fl ll)]; exact ll.2⟩
        have lx' : Leads x b₂ l₂ := ⟨ll'.1, by rw [xj l₂ (fl ll')]; exact ll'.2⟩
        obtain ⟨M, m3, hM⟩ := marks_many tm D'.even or lx lx' D'.ne F L.few
        have la := lane_of_order tm or lx D'.b0
        have la' := lane_of_order tm or lx' D'.b0'
        rw [xj l₁ (fl ll), yj l₁ (fl ll)] at la
        rw [xj l₂ (fl ll'), yj l₂ (fl ll')] at la'
        have floor : ∀ j, j ∉ F → Inner w.1.n (plc r α c (t + 1) j).1 → rowOf w.1.col H j - 1 / 4 ≤ (plc r α c (t + 1) j).2 ∧ rowOf w.1.col H j - 1 / 4 ≤ (tgt r α c (t + 1) j).2 := fun j hj hin => by
          have := floor_of_order or (j := j) (by rw [xj j hj]; exact hin.foll)
          rwa [xj j hj, yj j hj] at this
        have g0 : 0 < γ f := lt_of_le_of_ne (hγ f).1 fun h0 => hs (by rw [h1 f, ← h0]; unfold partWay; simp)
        refine ⟨M, ll, ll', D'.ne, D'.b0, D'.b0', D'.inner _ S.ff, by rw [D'.column (t + 1) S.ff]; exact own, lead, m3, fun k hk => ?_, fun j hin => ?_, ?_, by rw [h2 f]; exact S.aim.2, ?_, la, la'⟩
        · obtain ⟨k1, k2, k3, k4⟩ := hM k hk
          rw [xj k k1] at k2 k3 k4
          rw [yj k k1] at k3
          exact ⟨fun e' => k1 (e' ▸ hf), k2, k3, k4⟩
        · by_cases hj : j ∈ F
          · have Sj := L.stray j hj
            refine ⟨?_, by rw [h2 j]; exact Sj.aim.1⟩
            rw [fresh j]
            exact mix_gt (hγ j).1 (hγ j).2 (by rw [Sj.row]; linarith) Sj.aim.1
          · obtain ⟨a1, a2⟩ := floor j hj hin
            constructor <;> linarith
        · have a1 := S.aim.2
          rw [fresh f, S.row]
          nlinarith [mul_pos g0 (show 0 < rowOf w.1.col H f - (tgt r α c t f).2 by linarith)]
        · rcases S.kin with k | ⟨g, g1, g2, g3⟩
          · exact .inl k
          · exact .inr ⟨g, fun e' => g1 (e' ▸ hf), D'.inner _ g2, g3, floor g g1 (D'.inner _ g2)⟩
      rcases S.side with ⟨o, hc⟩ | ⟨o, hc⟩
      · obtain ⟨M, h⟩ := key D o hc
        exact ⟨f, M, .inl h⟩
      · obtain ⟨M, h⟩ := key D.symm o hc
        exact ⟨f, M, .inr h⟩

/-! ## 3. The second phase: the other leader has no good view any more -/

/-- **One event from a `Slid` state**: the state stays `Slid` with the same marks, and the marks do not move. -/
theorem Slid.next (S : Slid w.1.col (plc r α c t) (tgt r α c t) b b' l l' f M H) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hκ : (palette w.1.col).card = 2) :
    Slid w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) b b' l l' f M H ∧ ∀ k ∈ M, plc r α c (t + 1) k = plc r α c t k := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := S.no_home hκ
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have team : offs b (plc r α c t l).1 ≤ 0 → offs b' (plc r α c t l').1 ≤ 0 → Team (plc r α c t) w.1.col e := SevenLastMono.team_in D
    have stay : ∀ j, j ≠ f → Inner w.1.n (plc r α c t j).1 → j = i → tgt r α c (t + 1) j = plc r α c t j := by
      rintro j hj hin rfl
      rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
      · exact SevenLastMono.out_stay O ht hin hT (D.lead t) z
      rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
      · exact SevenLastMono.out_stay O ht hin hT (D.lead' t) z'
      exact S.still (team z z') D.even hκ hW hin.foll hj hT
    have band : rowOf w.1.col H f - 3 / 2 < (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ rowOf w.1.col H f - 1 / 2 := by
      have A : rowOf w.1.col H f - 3 / 2 < (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ rowOf w.1.col H f - 1 / 2 := ⟨(S.deep f S.ff).2, S.aim⟩
      by_cases h : f = i
      · subst h
        rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
        · rw [SevenLastMono.out_stay O ht S.ff hT (D.lead t) z, ← idle]; exact A
        rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
        · rw [SevenLastMono.out_stay O ht S.ff hT (D.lead' t) z', ← idle]; exact A
        exact S.falls (team z z') D.even hκ hW idle hT
      · rw [tgt_keep D hi h]; exact A
    rw [eP]
    refine ⟨⟨S.ld, S.ld', S.ne, S.b0, S.b0', S.ff, S.own, S.lead, S.three, fun k hk => ?_, fun j hin => ⟨(S.deep j hin).1, ?_⟩, S.place, band.2, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
    · obtain ⟨k1, k2, k3, k4⟩ := S.mark k hk
      refine ⟨k1, k2, ?_, k4⟩
      by_cases h : k = i
      · exact stay k k1 k2 h
      · rw [tgt_keep D hi h]; exact k3
    · by_cases hj : j = f
      · rw [hj]; exact band.1
      by_cases h : j = i
      · rw [stay j hj hin h]; exact (S.deep j hin).1
      · rw [tgt_keep D hi h]; exact (S.deep j hin).2
    · rcases S.kin with k | ⟨g, g1, g2, g3, g4, g5⟩
      · exact .inl k
      · refine .inr ⟨g, g1, g2, g3, g4, ?_⟩
        by_cases h : g = i
        · rw [stay g g1 g2 h]; exact g4
        · rw [tgt_keep D hi h]; exact g5
    · by_cases h : l = i
      · subst h
        by_cases hS : Snd w.1.col (plc r α c t) l
        · have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 l hS
          have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' l hS
          obtain ⟨h1, h2, h3⟩ := S.good (team z z') D.even hκ hW hS hT
          exact ⟨.inr ⟨by rw [h1]; exact (offs_base D.b0).ge, by rw [h2]; exact (offs_base D.b0).ge⟩, S.lane.2.1, h3⟩
        · exact bad_lane O.symm ht hi hH hS S.lane S.ff S.low
      · rw [tgt_keep D hi h]; exact S.lane
    · by_cases h : l' = i
      · subst h
        refine bad_lane O ht hi hH (fun hS => ?_) S.lane' S.ff S.low
        have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 l' hS
        have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' l' hS
        exact S.blind (team z z') D.even hκ hS
      · rw [tgt_keep D hi h]; exact S.lane'
  · obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    have mk : ∀ k ∈ M, plc r α c (t + 1) k = plc r α c t k := fun k hk => by rw [h1 k, (S.mark k hk).2.2.1, mix_self]
    have h2' : tgt r α c (t + 1) = tgt r α c t := funext h2
    have fresh : ∀ j, (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ j * ((tgt r α c t j).2 - (plc r α c t j).2) := fun j => by rw [h1 j]; rfl
    rw [h2']
    refine ⟨⟨D.lead _, D.lead' _, S.ne, S.b0, S.b0', D.inner _ S.ff, by rw [D.column (t + 1) S.ff]; exact S.own, S.lead, S.three, fun k hk => ?_, fun j hin => ?_, ?_, S.aim, ?_, ?_, ?_⟩, mk⟩
    · rw [mk k hk]; exact S.mark k hk
    · have A := S.deep j (D.inner t hin)
      exact ⟨by rw [fresh j]; exact mix_gt (hγ j).1 (hγ j).2 A.1 A.2, A.2⟩
    · have lt : (tgt r α c t f).2 < rowOf w.1.col H f := by linarith [S.aim]
      rw [fresh f]
      exact (SevenLastInside.mix_le (hγ f).1 (hγ f).2 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt S.place lt)
    · rcases S.kin with k | ⟨g, g1, g2, g3, g4, g5⟩
      · exact .inl k
      · exact .inr ⟨g, g1, D.inner _ g2, g3, by rw [fresh g]; exact mix_ge (hγ g).1 (hγ g).2 g4 g5, g5⟩
    · rw [h1 l]; exact S.lane.mix S.b0 (hγ l).1 (hγ l).2
    · rw [h1 l']; exact S.lane'.mix S.b0' (hγ l').1 (hγ l').2

/-- **From a `Slid` state the leader `l'` is dark**: no good view, no home line, and a mark rests. -/
theorem Slid.dark (S : Slid w.1.col (plc r α c s) (tgt r α c s) b b' l l' f M H) (O : Opn r α c e b b' l l' T) (hκ : (palette w.1.col).card = 2) {k : Fin w.1.n} (hk : k ∈ M) :
    Dark r α c l' (H - 4) (plc r α c s k).2 k s T := by
  have D := O.duo
  have key : ∀ τ, s ≤ τ → τ ≤ T → Slid w.1.col (plc r α c τ) (tgt r α c τ) b b' l l' f M H ∧ plc r α c τ k = plc r α c s k := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, rfl⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨S', h1⟩ := ih (by omega)
      obtain ⟨S'', h2⟩ := S'.next O (by omega) hκ
      exact ⟨S'', (h2 k hk).trans h1⟩
  refine ⟨fun τ h1 h2 => (key τ h1 h2).1.no_home hκ, fun τ h1 h2 hS => ?_, fun τ h1 h2 i hi => ?_, fun τ h1 h2 => ?_⟩
  · have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead τ) z D.b0 l' hS
    have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' τ) z D.b0' l' hS
    exact (key τ h1 h2).1.blind (SevenLastMono.team_in D z z') D.even hκ hS
  · have h3 := ((key τ h1 h2).1.deep i hi).1
    rw [row_val] at h3
    rcases two_ranks hκ (mem_palette w.1.col i) with h4 | h4 <;> rw [h4] at h3 <;> linarith
  · obtain ⟨S', h3⟩ := key τ h1 h2
    exact ⟨by rw [h3], by rw [(S'.mark k hk).2.2.1, h3]⟩

/-- **From a `Slid` state the start is over in time.** -/
theorem Slid.ends (S : Slid w.1.col (plc r α c s) (tgt r α c s) b b' l l' f M H) (O : Opn r α c e b b' l l' T) (hκ : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨k, hk, -⟩ := S.triple
  obtain ⟨u', hu, h3⟩ := dark_over (F := H - 4) D O.frame hB hN hJ (D.inner 0 (S.mark k hk).2.1) (S.dark O hκ hk) (by
    rw [hκ]
    have h5 := S.lane'.2
    have h6 := hB.1
    push_cast
    constructor <;> linarith [h5.1, h5.2]) hE
  exact O.opn u' hu h3

/-! ## 4. The class is over in time -/

/-- **A state with wrong old targets on the followers' own rows ends the start in time**, two colours, any even `n ≥ |F| + 7`. -/
theorem over_of_many (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (L : ManyWrong r α c e b b' l l' F H s) (hE : r.EpochsBetween (halfWrongEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  unfold halfWrongEpochs at hE
  obtain ⟨u, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE
  have h1 : s₁ ≤ u := h1
  have h2 := epochs_le E₂
  obtain ⟨f₀, hf₀⟩ := L.some
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E f₀
  have key : ∀ τ, s ≤ τ → τ ≤ T → (ManyWrong r α c e b b' l l' F H τ ∧ ∀ f ∈ F, plc r α c τ f = plc r α c s f) ∨
      ∃ f M, Slid w.1.col (plc r α c τ) (tgt r α c τ) b b' l l' f M H ∨ Slid w.1.col (plc r α c τ) (tgt r α c τ) b' b l' l f M H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inl ⟨L, fun _ _ => rfl⟩
    | succ τ hτ ih =>
      intro h
      rcases ih (by omega) with ⟨L', h3⟩ | ⟨f, M, S | S⟩
      · exact (L'.next D).imp (fun h => ⟨h.1, fun f hf => (h.2 f hf).trans (h3 f hf)⟩) id
      · exact .inr ⟨f, M, .inl (S.next O (by omega) hκ).1⟩
      · exact .inr ⟨f, M, .inr (S.next O.symm (by omega) hκ).1⟩
  rcases key v v1 (by omega) with ⟨-, h3⟩ | ⟨f, M, S | S⟩
  · have h4 := (L.stray f₀ hf₀).aim.2
    rw [← v4, h3 f₀ hf₀, (L.stray f₀ hf₀).row] at h4
    linarith
  · exact S.ends O hκ hB hN hJ (epochs_earlier (by omega) E₂)
  · exact S.ends O.symm hκ hB.symm hN hJ (epochs_earlier (by omega) E₂)

/-- **`HalfAway` with only the robots of `F` under way** gives `ManyWrong`, if each of them is a `Stray`. -/
theorem many_of_rest (h : HalfAway r α c b b' l l' H t) (D : Duo r α c e b b' l l') (some : F.Nonempty) (few : F.card + 7 ≤ w.1.n) (stray : ∀ f ∈ F, Stray r α c b b' l l' F H t f)
    (rest : ∀ j, j ∉ F → tgt r α c t j = plc r α c t j) : ManyWrong r α c e b b' l l' F H t := by
  obtain ⟨tm, od⟩ := away_ord h D
  have ey : hold F (plc r α c t) (tgt r α c t) = plc r α c t := by
    funext j
    by_cases hj : j ∈ F
    · exact hold_in hj
    · rw [hold_out hj, rest j hj]
  exact ⟨some, few, stray, tm, by rw [ey]; exact ⟨.inl ⟨h.serve, od⟩, SevenSeenService.serve_notLow tm h.serve⟩⟩

/-- **Exactly two wrong old targets**, each of a follower on its own row: over in time for every even `n ≥ 10`. -/
theorem over_of_two (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfAway r α c b b' l l' H s) (h1 : Stray r α c b b' l l' {f, f'} H s f) (h2 : Stray r α c b b' l l' {f, f'} H s f') (rest : ∀ j, j ≠ f → j ≠ f' → tgt r α c s j = plc r α c s j)
    (hE : r.EpochsBetween (halfWrongEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  refine over_of_many D hκ hF hB hN hJ (many_of_rest (F := {f, f'}) h D ⟨f, Finset.mem_insert_self _ _⟩ ?_ (fun j hj => ?_) fun j hj => ?_) hE
  · have : ({f, f'} : Finset (Fin w.1.n)).card ≤ 2 := Finset.card_le_two
    omega
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1
    · rw [Finset.mem_singleton.1 hj]; exact h2
  · exact rest j (fun e' => hj (Finset.mem_insert.2 (.inl e'))) fun e' => hj (Finset.mem_insert.2 (.inr (Finset.mem_singleton.2 e')))

/-- **One wrong old target** of a follower on its own row: over in time for every even `n ≥ 8`, also if no other follower has its colour and this is the second one. -/
theorem over_of_one (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfAway r α c b b' l l' H s) (h1 : Stray r α c b b' l l' {f} H s f) (rest : ∀ j, j ≠ f → tgt r α c s j = plc r α c s j)
    (hE : r.EpochsBetween (halfWrongEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  refine over_of_many D hκ hF hB hN hJ (many_of_rest (F := {f}) h D ⟨f, Finset.mem_singleton_self _⟩ ?_ (fun j hj => ?_) fun j hj => ?_) hE
  · rw [Finset.card_singleton]; omega
  · rw [Finset.mem_singleton.1 hj]; exact h1
  · exact rest j fun e' => hj (Finset.mem_singleton.2 e')

/-! ## 5. A smaller residual -/

/-- **The class of 7940 is part of this one**: `LoneWrong` is `ManyWrong` for one robot. -/
theorem many_of_lone (n8 : 8 ≤ w.1.n) (L : LoneWrong r α c e b l f g H t) : ManyWrong r α c e b b' l l' {f} H t := by
  have ey : hold {f} (plc r α c t) (tgt r α c t) = Function.update (tgt r α c t) f (plc r α c t f) := by
    funext j
    by_cases hj : j = f
    · rw [hj, Function.update_self, hold_in (Finset.mem_singleton_self _)]
    · rw [Function.update_of_ne hj, hold_out fun h => hj (Finset.mem_singleton.1 h)]
  refine ⟨⟨f, Finset.mem_singleton_self _⟩, by rw [Finset.card_singleton]; omega, fun j hj => ?_, L.tm, by rw [ey]; exact L.order⟩
  rw [Finset.mem_singleton.1 hj]
  exact ⟨L.ff, L.row, L.aim, .inl ⟨L.own, L.lead⟩, .inr ⟨g, fun h => L.gf (Finset.mem_singleton.1 h), L.fg, L.mate⟩⟩

/-- **`HalfWrong` without the class**, a condition on one state. -/
structure HalfWrongRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  wrong : HalfWrong r α c b b' l l' H t
  none : ¬ ∃ F, ManyWrong r α c e b b' l l' F H t

/-- **`HalfWrongRest` is contained in `HalfWrongLeft`.** -/
theorem HalfWrongRest.left (h : HalfWrongRest r α c e b b' l l' H t) (n8 : 8 ≤ w.1.n) : HalfWrongLeft r α c e b b' l l' H t :=
  ⟨h.wrong, fun ⟨f, _, L⟩ => h.none ⟨{f}, many_of_lone n8 L⟩, fun ⟨f, _, L⟩ => h.none ⟨{f}, (many_of_lone n8 L).symm⟩⟩

/-- **`HalfWrong` with two colours**: over in time, or `HalfWrongRest` at the same state. -/
theorem over_or_rest (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfWrong r α c b b' l l' H t) (hE : r.EpochsBetween (halfWrongEpochs J N) t T) : (∃ u ≤ T, Over r α c u) ∨ HalfWrongRest r α c e b b' l l' H t := by
  by_cases h1 : ∃ F, ManyWrong r α c e b b' l l' F H t
  · obtain ⟨F, L⟩ := h1
    exact .inl (over_of_many D hκ hF hB hN hJ L hE)
  · exact .inr ⟨h, h1⟩

/-- `LeftStep` with `HalfWrongRest` in place of `HalfWrongLeft`. -/
def RestStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ H, Split r α c b' H s → AtEnd r α c b' l' H s → ∃ σ ≤ T, (HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ) ∧
    (HalfWrongRest r α c e b b' l l' H σ ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ)

/-- **`RestStep` is contained in `LeftStep`.** -/
theorem RestStep.leftStep (h : RestStep r α c e b b' l l' s T) (n8 : 8 ≤ w.1.n) : LeftStep r α c e b b' l l' s T := fun H S A => by
  obtain ⟨σ, h1, h2, h3⟩ := h H S A
  exact ⟨σ, h1, h2, h3.imp (fun h => h.left n8) id⟩

/-- **The residual of case B with both leaders home, two colours**: `HomeHalfWrong`, with `RestStep` for both leaders at every state up to `T₁`. -/
structure HomeHalfRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  old : HomeHalfWrong r α c b b' l l' t T₁ T
  rest : ∀ s ≤ T₁, RestStep r α c e b b' l l' s T ∧ RestStep r α c e b' b l' l s T

/-- **`HomeHalfRest` is contained in `HomeHalfLeft`.** -/
theorem HomeHalfRest.homeHalfLeft (h : HomeHalfRest r α c e b b' l l' t T₁ T) (n8 : 8 ≤ w.1.n) : HomeHalfLeft r α c e b b' l l' t T₁ T :=
  ⟨h.old, fun s hs => ⟨(h.rest s hs).1.leftStep n8, (h.rest s hs).2.leftStep n8⟩⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, two colours: over in time, or `HomeHalfRest` for one of the leaders.  The hypotheses and the epochs are those of `SevenLastHomeOutHalfWrong.over_or_homeHalfLeft`. -/
theorem over_or_homeHalfRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) +
      servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) (hE₃ : r.EpochsBetween (halfWrongEpochs J N) T T') :
    (∃ v ≤ T', Over r α c v) ∨ HomeHalfRest r α c e b b' l l' t T₁ T ∨ HomeHalfRest r α c e b' b l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T', Over r α c v
  · exact .inl hO
  have le := epochs_le hE₃
  have step : ∀ {b b' : ℝ} {l l' : Fin w.1.n} {s : ℕ}, Duo r α c e b b' l l' → Low r α c B l l' → WrongStep r α c b b' l l' s T → RestStep r α c e b b' l l' s T := fun D hB h H S A => by
    obtain ⟨σ, h1, h2, h3⟩ := h H S A
    exact ⟨σ, h1, h2, h3.imp (fun h => (over_or_rest D hκ hF hB hN hJ h (epochs_earlier h1 hE₃)).resolve_left hO) id⟩
  rcases over_or_homeHalfWrong D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂ with ⟨v, h1, h2⟩ | h | h
  · exact .inl ⟨v, h1.trans le, h2⟩
  · exact .inr (.inl ⟨h, fun s hs => ⟨step D hB (h.wrong s hs).1, step D.symm hB.symm (h.wrong s hs).2⟩⟩)
  · exact .inr (.inr ⟨h, fun s hs => ⟨step D.symm hB.symm (h.wrong s hs).1, step D hB (h.wrong s hs).2⟩⟩)

end time

end SevenLastHomeOutHalfWrongLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
