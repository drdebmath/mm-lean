module

public import MobilityMatters.Survey.Separation.Async.SevenHaltSix

@[expose] public section

/-!
# Even teams: a last step beside a follower far off its row ends the start

Hub task 7497, after 7489 (`SevenHaltSix.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots
without memory in the asynchronous scheduler (ASYNCH).  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result**: one kind of
old target of item 1 and item 2 are bounded, both under a condition on the colours; items 3 and 4 are open.

A **last step** (`SevenLooseInner.LastStep`): a follower gets a new target while all leaders are exactly on their base columns, or a leader on its base column gets one on this
column in a good view.  `SevenHaltSix` bounds the time after it at rest, for a leader and for a follower that reads its true colour, or with old targets that `Fit` allows.

## Results

1. **An old target far below the row** (`over_of_oldLow`, item 1): one follower `f` has an old target at least `3/4` below its row; the others are as `Fit` allows, places and
   targets.  The start is over within `J + N + 5` epochs.  No robot has to rest, and `f` may be on its way.
2. **A wrong own colour** (`over_of_foreign`, item 2): a follower `g` looks while all leaders are on their base columns and takes a colour for its own that is not its colour.
   The start is over within `J + N + 5` epochs.  The leaders may have old targets on their base columns, the others old targets within `1/4` of their rows (`Calm`).
3. **All last steps at rest** (`over_of_restStep`): if all robots rest and all leaders are on their base columns, every last step ends the start in time, whatever colour the
   follower takes for its own.  With `SevenHaltSix.start_over_or_lastStep`, what is left are last steps with moves pending or a leader inside, and those without the condition.

**The condition** in all three, `TwoBeside`: the followers other than `f` (or `g`) have two colours.  Two followers of each of two colours are enough (`twoBeside_of`).

## Why

One statement gives 1 and 2, `over_of_lost`: a follower `f` has its target at least `3/4` off its row under a level `Ξ`, below `Ξ`; the others are within `1/4` of their rows, and
off them only as the closest ones of a leader's colour, `f` left out of account (`Calm`).
* **The others stay so** (`calm_look`).  At least three followers are left beside `f`, and a leader has one closest follower, so one of the three is exactly on its row and
  calls nobody (`free_beside`).  Hence who moves knows its own colour and reads `Ξ`.
* **`f` does not come back** (`lost_look`).  It reads `Ξ` too, but near its place there is at most the row of another colour, and it stays within `1/4` of that row.
* **No leader has a good view** once `f` is there (`no_good`).  A view of a service is excluded by the two colours (`view_final`).  In a final view one of the others is on its row
  and `f` within `1/4` of its own, so `f` would be at most `1/2` off.
* **So each look brings a leader down** by a least move `δ / α`, or the start ends (`Around.falls`).  A leader that goes out ends it by `Opn.outside_end`.

**The quantity that falls** is the target height of a leader.  `SevenHaltSix.Hold` does not apply, since `Held.near` asks that all followers are near their rows; so the state that
lasts is stated anew (`Stray`), and its steps follow the pattern of `Hold`.

## The search

Before the proof, with programs outside the library (evidence, no proof), exact arithmetic modulo a prime.

* **Kinds.**  Random walks from idle starts, `n = 6`, two and three colours, 200 s each, met 25680 last steps, not an exhaustive list.  Besides what `Fit` allows and leaders on
  the way along their base columns they had only: one follower on its row with an old target below it (on the row of another colour, elsewhere, or by at most `1/4`); a caller that
  reads a foreign colour (2391 times); a leader on its way inside.  After each of these kinds at most 8 epochs and 5 last steps in one run, the first one included; about 4 in 100 walks were
  cut at 500 events.  In three more runs (8714 last steps) it was never more than one follower.
* **This kind.**  176054 planted open states as in `over_of_lost`, `n = 6` with two and three colours and `n = 8` with two: no good view while `f` is off, no other follower more
  than `1/4` off, no leader inside; at most 9 epochs, about 1 in 10 walks cut.
* **The condition is needed for this proof**: with one colour among the others good views do occur while `f` is off, 389 in the walks from 107317 states,
  `n = 6`, two colours.

## Status

`D : Duo` is an admitted run, even `n ≥ 5`, two colours, the two leaders.  *Frame* is `hF : IsFrame`.  *Low* is `hH`: in the frame each leader is at most `H` above each follower.
*Size* is `hN`, a lower bound for the number `N`, and `hJ`, one for the number `J`.  *Home* is `hb`: all leaders are on their base columns, and so are their targets.  *Epochs* is
`hE`: that many epochs follow, up to `T`; the conclusion is `Over` at some time `u ≤ T`, which may be before `t`.

| Statement (with its hypotheses) | Status |
|---|---|
| `over_of_lost` (`D`, `6 ≤ n`, frame, low, sizes, home, `hf` a follower, `two : TwoBeside`, `hK` the others `Calm`, `far` and `hD` the target of `f` between `3/4` and `D₀` off its row, `low` place and target below `Ξ - 1/4`, epochs) | PROVED here |
| Item 1, one kind: `over_of_oldLow` (`D`, `6 ≤ n`, frame, low, sizes, home, `hf`, `two`, `hK` the others as `Fit` allows, `place` at most `1/4` above the row, `old` the target at least `3/4` below the row, `hD` and at most `D₀`, epochs) | PROVED here |
| Item 2: `over_of_foreign` (`D`, `6 ≤ n`, frame, low, sizes, home, `hg` a follower, `hl` it looks, `V` it reads `X` with the own colour `a`, `ha` this is not its colour, `two`, `old` the targets of the others `Calm`, epochs) | PROVED here |
| Last steps at rest: `over_of_restStep` (`D`, `6 ≤ n`, frame, low, sizes, `h0` all robots rest, `hb` leaders home, `two` for each follower that moves at `t`, also for one that reads its true colour, where the proof does not use it, `h : LastStep`, epochs) | PROVED here |
| `look_read`: one look of a follower, leaders on their base columns, no word about heights (`h : Team`, `ho` even, `hi`, `hT`, `home`) | PROVED here |
| Items 1 and 2 when the other followers have one colour | OPEN |
| Item 1: an old target less than `3/4` below the row that `Fit` forbids; a leader inside or on its way inside; two followers with such old targets | OPEN |
| Item 3, a quantity that falls from one last step to the next, and so a bound for the whole start | OPEN |
| Item 4, a leader outside by at most `2/5` at the start | NOT TREATED |
| Odd teams | NOT TREATED here |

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

namespace SevenLastFalls

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (lev seenBy final_near)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of ne_of)
open SevenOver (HomeX WaitX)
open SevenHaltSix (Fit Reads reads_of_final row_two foll_ne level_colour final_of_good final_look Rim rim_base at_home base_of_offs haltEpochs
  over_of_fit over_of_leadStep absent_both)

/-! ## One view -/

section static

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β Ξ X ρ d v : ℝ} {l p i f g j : Fin n} {a : Fin m} {z : ℝ × ℝ}

theorem gap_eq : gap col x Ξ f = (x f).2 + rk (palette col) (col f) + 1 / 2 - Ξ := by unfold gap rowOf row; ring

/-- Two colours of the team with ranks less than `1` apart are one colour. -/
theorem rk_close {a c : Fin m} (ha : a ∈ palette col) (hc : c ∈ palette col) (h : |(rk (palette col) a : ℝ) - rk (palette col) c| < 1) : a = c := by
  refine rk_eq_of_mem ha hc ?_
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases Nat.lt_trichotomy (rk (palette col) a) (rk (palette col) c) with hlt | h | hlt
  · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) c := by exact_mod_cast hlt
    linarith
  · exact h
  · have : (rk (palette col) c : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hlt
    linarith

/-- **What a follower `i` that moves has read** while the leaders are on their base columns: it takes `a` for its own colour and reads the level `X`.  Every other follower is
within `1/4` of its row under `X`, and off it only as the closest one of the colour of a leader; the same holds for `i` itself with the colour `a`. -/
structure Views (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (a : Fin m) (X : ℝ) : Prop where
  mem : a ∈ palette col
  others : ∀ f, f ≠ i → Foll n (x f).1 → |gap col x X f| ≤ 1 / 4 ∧ (gap col x X f ≠ 0 → ∃ β p, Leads x β p ∧ col p = col f ∧ Towards x β f (gap col x X f) ∧
    (∀ k, k ≠ i → Foll n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|) ∧ (a = col f → |(x f).1 - β| ≤ |(x i).1 - β|))
  own : |(x i).2 - row X (rk (palette col) a)| ≤ 1 / 4 ∧ ((x i).2 - row X (rk (palette col) a) ≠ 0 → ∃ β p, Leads x β p ∧ col p = a ∧
    Towards x β i ((x i).2 - row X (rk (palette col) a)) ∧ ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|)

/-- **One look of a follower while the leaders are on their base columns**, whatever the heights are: it stays, or it goes towards the row of the colour that it takes for its
own, or `1/4` above or below that row, and this only as the closest one of the colour of a leader. -/
theorem look_read (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧ |s| ≤ 1 / 4 ∧
      (s ≠ 0 → ∃ β p, Leads x β p ∧ col p = a ∧ ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  obtain ⟨b₀, hb₀⟩ := Team.base_ex n
  obtain ⟨l₀, hl₀⟩ := h.lead_ex hb₀
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b₀ l₀ hl₀).1
    rw [home b₀ l₀ hl₀, SevenOver.offs_self] at this
    norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, hS⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), a) Q := ⟨_, rfl⟩
  rw [← hWd] at hRd hS
  obtain ⟨⟨⟨-, hP, -⟩, -⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  have needs : ∀ β, Needs n (palette col) W X (x i).1 a β → ∃ β p, Leads x β p ∧ col p = a ∧
      ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β| := by
    rintro β ⟨hβ, hcl, q, hq, q1, q2, -⟩
    have hq' := hq
    rw [hWd] at hq'
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · have q1 : (x i).1 = β := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq'
      have q1 : (x p).1 = β := q1
      exact ⟨β, p, ⟨hβ, by rw [q1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩, q2, fun k hk hf hc => hcl _ (mem hk) hf hc⟩
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold row; ring
  rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
  · exact .inl (stay ht)
  have hLg : Legit n (palette col) W X := by_contra fun h => hLg ⟨ho, h⟩
  have V : Views col x i a (X + (x i).2) := by
    refine ⟨ha, fun f hfi hf => ?_, ?_⟩
    · have h1 := hP _ (mem hfi) hf
      rw [offs f] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = col f := hLg _ (mem hfi) hf β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offs f] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc, fun hc => hC.2.1 _ own hi hc⟩
    · have h1 := hP _ own hi
      rw [offi] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = a := hLg _ own hi β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offi] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc⟩
  rcases hS with ⟨⟨⟨β', hN⟩, -⟩, ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
  · exact .inr ⟨a, _, V, β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), by norm_num [abs_of_pos], fun _ => needs β' hN⟩
  · exact .inr ⟨a, _, V, β, 1 / 4, b0, b1, aim _ (by rw [ht]), by norm_num [abs_of_pos], fun _ => needs β' hN⟩
  · exact .inl (stay ht)
  · exact .inr ⟨a, _, V, β, 0, b0, b1, aim _ (by rw [ht, add_zero]), by norm_num, fun h => absurd rfl h⟩

/-! ## The followers beside a follower `f` that is far off its row -/

/-- `i` is the closest one to the base of a leader of its colour, if the follower `f` is left out of account. -/
def Nearest (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (f i : Fin n) : Prop :=
  ∃ β p, Leads x β p ∧ col p = col i ∧ ∀ k, k ≠ f → Foll n (x k).1 → col k = col i → |(x i).1 - β| ≤ |(x k).1 - β|

/-- The height `v` above its row is allowed for `i`: at most `1/4`, and not `0` only if `i` is `Nearest`. -/
def Calm (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (f i : Fin n) (v : ℝ) : Prop := |v| ≤ 1 / 4 ∧ (v ≠ 0 → Nearest col x f i)

theorem Calm.zero : Calm col x f i 0 := ⟨by rw [abs_zero]; norm_num, fun h => absurd rfl h⟩

/-- What `SevenHaltSix.Fit` allows is allowed here. -/
theorem calm_of_fit (h : Fit col x i v) : Calm col x f i v := ⟨h.1, fun hv => by
  obtain ⟨β, p, hp, hc, -⟩ := h.2 hv
  exact ⟨β, p, hp, hc.2.1.symm, fun k _ hk hkc => hc.2.2 k hk (hkc.trans hc.2.1)⟩⟩

/-- The heights that a look of `f` reads are allowed for the other followers. -/
theorem Views.calm (V : Views col x f a X) (hi : i ≠ f) (hf : Foll n (x i).1) : Calm col x f i (gap col x X i) := by
  obtain ⟨h1, h2⟩ := V.others i hi hf
  refine ⟨h1, fun h0 => ?_⟩
  obtain ⟨β, p, hp, hc, -, H, -⟩ := h2 h0
  exact ⟨β, p, hp, hc, H⟩

theorem Nearest.same (h : Team x col e) (h' : Team x' col e) (hi : Foll n (x i).1) (H : Nearest col x f i) : Nearest col x' f i := by
  obtain ⟨β, p, hp, hc, hk⟩ := H
  refine ⟨β, p, (h.same_lead h').2 hp, hc, fun k hkf hkF hkc => ?_⟩
  have hkF := (h.same_foll h').1 hkF
  rw [h.same_abs h' hi, h.same_abs h' hkF]
  exact hk k hkf hkF hkc

theorem Calm.same (h : Team x col e) (h' : Team x' col e) (hi : Foll n (x i).1) (H : Calm col x f i v) : Calm col x' f i v :=
  ⟨H.1, fun hv => (H.2 hv).same h h' hi⟩

theorem Calm.mix {s : ℝ} (hv : Calm col x f i v) (hd : Calm col x f i d) (s0 : 0 ≤ s) (s1 : s ≤ 1) : Calm col x f i (v + s * (d - v)) := by
  obtain ⟨p1, p2⟩ := abs_le.1 hv.1
  obtain ⟨p3, p4⟩ := abs_le.1 hd.1
  have s2 : 0 ≤ 1 - s := sub_nonneg.2 s1
  refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, fun hne => ?_⟩
  by_cases h : v = 0
  · refine hd.2 fun h' => hne ?_
    rw [h, h']; ring
  · exact hv.2 h

/-- Some follower other than `f` is not `Nearest`. -/
theorem free_beside (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (f : Fin n) : ∃ k, k ≠ f ∧ Foll n (x k).1 ∧ ¬ Nearest col x f k := by
  by_contra hno
  push Not at hno
  obtain ⟨p, p1, -, -, p4⟩ := foll_ne h hn ho f f f
  obtain ⟨q, q1, q2, -, q4⟩ := foll_ne h hn ho f p p
  obtain ⟨s, s1, s2, s3, s4⟩ := foll_ne h hn ho f p q
  have one : ∀ {j k β u u'}, j ≠ f → k ≠ f → Foll n (x j).1 → Foll n (x k).1 → Leads x β u → Leads x β u' → col u = col j → col u' = col k →
      (∀ i, i ≠ f → Foll n (x i).1 → col i = col j → |(x j).1 - β| ≤ |(x i).1 - β|) →
      (∀ i, i ≠ f → Foll n (x i).1 → col i = col k → |(x k).1 - β| ≤ |(x i).1 - β|) → j = k := by
    intro j k β u u' jf kf hj hk hu hu' c1 c2 h1 h2
    obtain rfl := h.lead_one hu hu'
    exact SevenHaltSix.only_one h ho hu.1 hj hk (h1 k kf hk (c2.symm.trans c1)) (h2 j jf hj (c1.symm.trans c2))
  obtain ⟨β₁, u₁, b1, c1, d1⟩ := hno p p1 p4
  obtain ⟨β₂, u₂, b2, c2, d2⟩ := hno q q1 q4
  obtain ⟨β₃, u₃, b3, c3, d3⟩ := hno s s1 s4
  have : β₁ = β₂ ∨ β₁ = β₃ ∨ β₂ = β₃ := by
    rcases (base_even ho).1 b1.1 with h1 | h1 <;> rcases (base_even ho).1 b2.1 with h2 | h2 <;> rcases (base_even ho).1 b3.1 with h3 | h3 <;> first
      | exact .inl (h1.trans h2.symm)
      | exact .inr (.inl (h1.trans h3.symm))
      | exact .inr (.inr (h2.trans h3.symm))
  rcases this with rfl | rfl | rfl
  · exact q2 (one q1 p1 q4 p4 b2 b1 c2 c1 d2 d1)
  · exact s2 (one s1 p1 s4 p4 b3 b1 c3 c1 d3 d1)
  · exact s3 (one s1 q1 s4 q4 b3 b2 c3 c2 d3 d2)

theorem Calm.free (h : Calm col x f i v) (hf : ¬ Nearest col x f i) : v = 0 := by
  by_contra hv; exact hf (h.2 hv)

/-- **A look of another follower keeps its height allowed**, wherever `f` is. -/
theorem calm_look (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hif : i ≠ f) (hT : Turn col x i ρ z)
    (home : ∀ b l, Leads x b l → (x l).1 = b) (hK : ∀ j, j ≠ f → Foll n (x j).1 → Calm col x f j (gap col x Ξ j)) :
    Calm col x f i (z.2 - rowOf col Ξ i) := by
  rcases look_read h ho hi hT home with rfl | ⟨a, X, V, β, s, b0, b1, hz, hs, hs'⟩
  · exact hK _ hif hi
  obtain ⟨k, hkf, hk, hkN⟩ := free_beside h hn ho f
  have k0 := (hK k hkf hk).free hkN
  have sh : ∀ j, gap col x X j = gap col x Ξ j - (X - Ξ) := fun j => SevenHaltSix.gap_shift
  have o1 := abs_le.1 V.own.1
  have i1 := abs_le.1 (hK i hif hi).1
  -- the own colour is the true one
  obtain rfl : a = col i := by
    refine rk_close V.mem (mem_palette col i) ?_
    rw [gap_eq] at i1
    unfold row at o1
    rw [abs_lt]
    by_cases hki : k = i
    · subst hki
      obtain ⟨j, hjk, hjf, -, hj⟩ := foll_ne h hn ho k f f
      have j1 := abs_le.1 (hK j hjf hj).1
      have j2 := abs_le.1 (V.others j hjk hj).1
      rw [sh] at j2
      rw [gap_eq] at k0
      constructor <;> linarith [o1.1, o1.2, j1.1, j1.2, j2.1, j2.2]
    · have j2 := abs_le.1 (V.others k hki hk).1
      rw [sh, k0] at j2
      constructor <;> linarith [o1.1, o1.2, i1.1, i1.2, j2.1, j2.2]
  have full : (∃ β p, Leads x β p ∧ col p = col i ∧ ∀ k, k ≠ i → Foll n (x k).1 → col k = col i → |(x i).1 - β| ≤ |(x k).1 - β|) → Nearest col x f i := by
    rintro ⟨β, p, hp, hc, H⟩
    refine ⟨β, p, hp, hc, fun j _ hj hjc => ?_⟩
    by_cases hji : j = i
    · rw [hji]
    · exact H j hji hj hjc
  -- the reading is `Ξ`
  obtain rfl : X = Ξ := by
    by_contra hX
    have k1 : gap col x X k ≠ 0 := by rw [sh, k0, zero_sub]; exact neg_ne_zero.2 (sub_ne_zero.2 hX)
    by_cases hki : k = i
    · subst hki
      obtain ⟨β, p, hp, hc, -, H⟩ := V.own.2 k1
      exact hkN (full ⟨β, p, hp, hc, H⟩)
    · obtain ⟨β, p, hp, hc, -, H, H'⟩ := (V.others k hki hk).2 k1
      refine hkN ⟨β, p, hp, hc, fun j _ hj hjc => ?_⟩
      by_cases hji : j = i
      · rw [hji]; exact H' (by rw [← hji]; exact hjc)
      · exact H j hji hj hjc
  have e1 : z.2 - rowOf col X i = gap col x X i + β * (s - gap col x X i) := by
    rw [hz]; unfold gap rowOf; ring
  rw [e1]
  exact (hK i hif hi).mix ⟨hs, fun h => full (hs' h)⟩ b0 b1

/-- **The heights above its row that `f` keeps**: `d`, and what is within `1/4` of a row that is within `1/4` of `d`. -/
def Lost (col : Fin n → Fin m) (f : Fin n) (d v : ℝ) : Prop :=
  v = d ∨ ∃ a ∈ palette col, |v - (rk (palette col) (col f) - rk (palette col) a)| ≤ 1 / 4 ∧ |d - (rk (palette col) (col f) - rk (palette col) a)| ≤ 1 / 4

theorem Lost.far (h : Lost col f d v) (hd : 3 / 4 ≤ |d|) : 3 / 4 ≤ |v| := by
  rcases h with rfl | ⟨a, ha, h1, h2⟩
  · exact hd
  obtain ⟨p1, p2⟩ := abs_le.1 h1
  obtain ⟨p3, p4⟩ := abs_le.1 h2
  rcases Nat.lt_trichotomy (rk (palette col) (col f)) (rk (palette col) a) with hlt | h | hlt
  · have : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]; linarith
  · exfalso
    rw [h, sub_self, sub_zero] at h2
    linarith
  · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col f) := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]; linarith

theorem Lost.close (h : Lost col f d v) : d - 1 / 2 ≤ v := by
  rcases h with rfl | ⟨a, ha, h1, h2⟩
  · linarith
  · linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]

theorem near_mix {v d s q : ℝ} (hv : |v - q| ≤ 1 / 4) (hd : |d - q| ≤ 1 / 4) (s0 : 0 ≤ s) (s1 : s ≤ 1) : |v + s * (d - v) - q| ≤ 1 / 4 := by
  obtain ⟨p1, p2⟩ := abs_le.1 hv
  obtain ⟨p3, p4⟩ := abs_le.1 hd
  have s2 : 0 ≤ 1 - s := sub_nonneg.2 s1
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- A height near the row of `a` that is allowed for `f` shows that `d` is near this row. -/
theorem Lost.row (h : Lost col f d v) (ha : a ∈ palette col) (hv : |v - (rk (palette col) (col f) - rk (palette col) a)| ≤ 1 / 4) :
    |d - (rk (palette col) (col f) - rk (palette col) a)| ≤ 1 / 4 := by
  rcases h with rfl | ⟨c, hc, h1, h2⟩
  · exact hv
  obtain ⟨p1, p2⟩ := abs_le.1 h1
  obtain ⟨p3, p4⟩ := abs_le.1 hv
  obtain rfl : c = a := rk_close hc ha (abs_lt.2 ⟨by linarith, by linarith⟩)
  exact h2

theorem Lost.mix {v v' s : ℝ} (hv : Lost col f d v) (hd : Lost col f d v') (s0 : 0 ≤ s) (s1 : s ≤ 1) : Lost col f d (v + s * (v' - v)) := by
  have self : ∀ {a}, |d - (rk (palette col) (col f) - rk (palette col) a)| ≤ 1 / 4 → ∀ {v}, Lost col f d v → a ∈ palette col →
      |v - (rk (palette col) (col f) - rk (palette col) a)| ≤ 1 / 4 := by
    intro a h1 v h ha
    rcases h with rfl | ⟨c, hc, h2, h3⟩
    · exact h1
    obtain ⟨p1, p2⟩ := abs_le.1 h1
    obtain ⟨p3, p4⟩ := abs_le.1 h3
    obtain rfl : c = a := rk_close hc ha (abs_lt.2 ⟨by linarith, by linarith⟩)
    exact h2
  rcases id hv with rfl | ⟨a, ha, h1, h2⟩
  · rcases id hd with rfl | ⟨a, ha, h1, h2⟩
    · exact .inl (by ring)
    · exact .inr ⟨a, ha, near_mix h2 h1 s0 s1, h2⟩
  · exact .inr ⟨a, ha, near_mix h1 (self h2 hd ha) s0 s1, h2⟩

/-- **A look of `f` itself** while it is far off its row: it stays near the same foreign row, below the level `Ξ`. -/
theorem lost_look (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (hf : Foll n (x f).1) (hT : Turn col x f ρ z)
    (home : ∀ b l, Leads x b l → (x l).1 = b) (hK : ∀ j, j ≠ f → Foll n (x j).1 → Calm col x f j (gap col x Ξ j))
    (hL : Lost col f d (gap col x Ξ f)) (hlow : (x f).2 < Ξ - 1 / 4) : Lost col f d (z.2 - rowOf col Ξ f) ∧ z.2 < Ξ - 1 / 4 := by
  rcases look_read h ho hf hT home with rfl | ⟨a, X, V, β, s, b0, b1, hz, hs, -⟩
  · exact ⟨hL, hlow⟩
  obtain ⟨k, hkf, hk, hkN⟩ := free_beside h hn ho f
  have k0 := (hK k hkf hk).free hkN
  obtain rfl : X = Ξ := by
    by_contra hX
    have k1 : gap col x X k ≠ 0 := by rw [SevenHaltSix.gap_shift (Ξ := Ξ), k0, zero_sub]; exact neg_ne_zero.2 (sub_ne_zero.2 hX)
    obtain ⟨β, p, hp, hc, -, H, -⟩ := (V.others k hkf hk).2 k1
    exact hkN ⟨β, p, hp, hc, H⟩
  have o1 := V.own.1
  have e0 : (x f).2 - row X (rk (palette col) a) = gap col x X f - (rk (palette col) (col f) - rk (palette col) a) := by
    unfold gap rowOf row; ring
  rw [e0] at o1
  have e1 : z.2 - rowOf col X f = gap col x X f + β * (rk (palette col) (col f) - rk (palette col) a + s - gap col x X f) := by
    rw [hz]; unfold gap rowOf row; ring
  refine ⟨.inr ⟨a, V.mem, ?_, hL.row V.mem o1⟩, ?_⟩
  · rw [e1]; exact near_mix o1 (by rw [add_sub_cancel_left]; exact hs) b0 b1
  · have h1 : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos V.mem
    have h2 : row X (rk (palette col) a) + s < X - 1 / 4 := by unfold row; linarith [(abs_le.1 hs).2]
    rw [hz]
    nlinarith [mul_nonneg b0 (sub_nonneg.2 h2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hlow.le)]

/-- **A good view is final**, wherever `f` is below the level `Ξ`, if the other followers are near their rows and have two colours. -/
theorem view_final (h : Team x col e) (home : ∀ b l, Leads x b l → (x l).1 = b) (near : ∀ j, j ≠ f → Foll n (x j).1 → |gap col x Ξ j| ≤ 1 / 4)
    (hlow : (x f).2 < Ξ - 1 / 4) (two : ∃ i j, i ≠ f ∧ j ≠ f ∧ Foll n (x i).1 ∧ Foll n (x j).1 ∧ col i ≠ col j) (hp : Leads x β p) (hS : Snd col x p) :
    ∃ a ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x p a) X := by
  obtain ⟨a, ha, -, X, hX | hX⟩ := id hS
  swap
  · exact ⟨a, ha, X, hX⟩
  obtain ⟨-, hG, -⟩ := hX
  have good : ∀ k, Foll n (x k).1 → (x k).2 = X ∨ gap col x X k = 0 := fun k hk => by
    rcases hG _ (SevenSeenInside.mem_seenBy (ne_of h hk hp)) hk with (h1 | h1) | ⟨β', hβ, hog, -, q₁, hq₁, hw, h1⟩
    · exact .inl h1
    · exact .inr (sub_eq_zero.2 h1)
    · exfalso
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq₁
      have h2 := home β' j ⟨hβ, hw⟩
      exact SevenMixed.sig_off hβ (h.onCol hk) hog hk (rk_pos (mem_palette col k)) (rk_le _ _) ((congrArg Prod.fst h1).symm.trans h2)
  obtain ⟨j, hjf, hj, j0⟩ : ∃ j, j ≠ f ∧ Foll n (x j).1 ∧ gap col x X j = 0 := by
    obtain ⟨i, j, hif, hjf, hi, hj, hne⟩ := two
    by_contra hno
    push Not at hno
    exact hne (level_colour (near i hif hi) (near j hjf hj)
      (((good i hi).resolve_right (hno i hif hi)).trans ((good j hj).resolve_right (hno j hjf hj)).symm))
  have j1 := abs_le.1 (near j hjf hj)
  refine final_of_good h home (Ξ := X) (fun k hk => ?_) hp hS
  have : gap col x X k = 0 := by
    refine (good k hk).resolve_left fun hkX => ?_
    by_cases hkf : k = f
    · subst hkf
      rw [SevenHaltSix.gap_shift (Ξ := Ξ)] at j0
      linarith [j1.1]
    · have k1 := abs_le.1 (near k hkf hk)
      have k2 : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
      rw [SevenHaltSix.gap_shift (Ξ := Ξ)] at j0
      rw [gap_eq] at k1
      linarith [k1.2, j1.2, j1.1]
  rw [this, abs_zero]; norm_num

/-- **No leader has a good view while `f` is far off its row.** -/
theorem no_good (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (near : ∀ j, j ≠ f → Foll n (x j).1 → |gap col x Ξ j| ≤ 1 / 4) (hf : Foll n (x f).1) (hfar : 3 / 4 ≤ |gap col x Ξ f|)
    (hlow : (x f).2 < Ξ - 1 / 4) (two : ∃ i j, i ≠ f ∧ j ≠ f ∧ Foll n (x i).1 ∧ Foll n (x j).1 ∧ col i ≠ col j) (hp : Leads x β p) : ¬ Snd col x p := by
  intro hS
  obtain ⟨a, -, X, hI⟩ := view_final h home near hlow two hp hS
  obtain ⟨R1, R2⟩ := reads_of_final h hp hI
  obtain ⟨j, hjf, hj, j0⟩ := row_two h hn ho (fun f hf h0 => (R1 f hf h0).imp fun _ h => ⟨h.1, h.2.1⟩) R2 f
  have j1 := abs_le.1 (near j hjf hj)
  have f1 := final_near hI (inner_of h hf) (ne_of h hf hp)
  rw [lev_gap, SevenHaltSix.gap_shift (Ξ := Ξ)] at f1
  obtain ⟨f1, f2⟩ := abs_le.1 f1
  rw [SevenHaltSix.gap_shift (Ξ := Ξ)] at j0
  have : |gap col x Ξ f| ≤ 1 / 2 := abs_le.2 ⟨by linarith [j1.1], by linarith [j1.2]⟩
  linarith

end static

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g : Fin w.1.n}
  {s t t₀ T N J : ℕ} {Ξ B D₀ H d : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ}

/-- **The state that lasts**: all followers but `f` are near their rows with their targets; the target of `f` is far off, and `f` is below the level `Ξ`; the leaders are on
their base columns or outside. -/
structure Stray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (Ξ d : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (t : ℕ) : Prop where
  calm : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Calm w.1.col x₀ f i (gap w.1.col (plc r α c t) Ξ i) ∧ Calm w.1.col x₀ f i ((tgt r α c t i).2 - rowOf w.1.col Ξ i)
  lost : Lost w.1.col f d ((tgt r α c t f).2 - rowOf w.1.col Ξ f)
  low : (plc r α c t f).2 < Ξ - 1 / 4 ∧ (tgt r α c t f).2 < Ξ - 1 / 4
  rim : Rim r α c b l t
  rim' : Rim r α c b' l' t

theorem Stray.symm (S : Stray r α c b b' l l' f Ξ d x₀ t) : Stray r α c b' b l' l f Ξ d x₀ t := ⟨S.calm, S.lost, S.low, S.rim', S.rim⟩

/-- Two followers other than `f` have different colours. -/
def TwoBeside (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (f : Fin w.1.n) : Prop :=
  ∃ i j, i ≠ f ∧ j ≠ f ∧ Inner w.1.n (plc r α c 0 i).1 ∧ Inner w.1.n (plc r α c 0 j).1 ∧ w.1.col i ≠ w.1.col j

/-- With two followers of each of two colours, `TwoBeside` holds for every `f`. -/
theorem twoBeside_of {i i' j j' : Fin w.1.n} (hi : i ≠ i') (hj : j ≠ j') (h1 : Inner w.1.n (plc r α c 0 i).1) (h2 : Inner w.1.n (plc r α c 0 i').1)
    (h3 : Inner w.1.n (plc r α c 0 j).1) (h4 : Inner w.1.n (plc r α c 0 j').1) (c1 : w.1.col i = w.1.col i') (c2 : w.1.col j = w.1.col j')
    (hc : w.1.col i ≠ w.1.col j) (f : Fin w.1.n) : TwoBeside r α c f := by
  obtain ⟨p, p1, p2, p3⟩ : ∃ p, p ≠ f ∧ Inner w.1.n (plc r α c 0 p).1 ∧ w.1.col p = w.1.col i := by
    by_cases h : i = f
    · exact ⟨i', fun h' => hi (h.trans h'.symm), h2, c1.symm⟩
    · exact ⟨i, h, h1, rfl⟩
  obtain ⟨q, q1, q2, q3⟩ : ∃ q, q ≠ f ∧ Inner w.1.n (plc r α c 0 q).1 ∧ w.1.col q = w.1.col j := by
    by_cases h : j = f
    · exact ⟨j', fun h' => hj (h.trans h'.symm), h4, c2.symm⟩
    · exact ⟨j, h, h3, rfl⟩
  exact ⟨p, q, p1, q1, p2, q2, by rw [p3, q3]; exact hc⟩

/-- What does not change: an open run, and the follower `f`. -/
structure Around (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' f : Fin w.1.n) (d : ℝ)
    (x₀ : Fin w.1.n → ℝ × ℝ) (B : ℝ) (N T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  six : 6 ≤ w.1.n
  nonneg : 0 ≤ B
  rel : ∀ t ≤ T, SevenLooseBreak.Rel r α c B l t ∧ SevenLooseBreak.Rel r α c B l' t
  size : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)
  team : Team x₀ w.1.col e
  foll : Inner w.1.n (plc r α c 0 f).1
  far : 3 / 4 ≤ |d|
  two : TwoBeside r α c f

theorem Around.symm (A : Around r α c e b b' l l' f d x₀ B N T) : Around r α c e b' b l' l f d x₀ B N T :=
  ⟨A.opn.symm, A.six, A.nonneg, fun t ht => (A.rel t ht).symm, A.size, A.team, A.foll, A.far, A.two⟩

namespace Around

variable (A : Around r α c e b b' l l' f d x₀ B N T)
include A

theorem no_home (S : Stray r α c b b' l l' f Ξ d x₀ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH, -⟩
  obtain ⟨i, j, hif, hjf, hi, hj, hne⟩ := A.two
  have hi := A.opn.duo.inner t hi
  have hj := A.opn.duo.inner t hj
  exact hne (level_colour (S.calm i hif hi).1.1 (S.calm j hjf hj).1.1 ((hH i hi).trans (hH j hj).symm))

/-- What the places look like while both leaders are exactly on their base columns. -/
theorem home_at (S : Stray r α c b b' l l' f Ξ d x₀ t) (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ Foll w.1.n (plc r α c t f).1 ∧
      (∀ j, j ≠ f → Foll w.1.n (plc r α c t j).1 → Calm w.1.col (plc r α c t) f j (gap w.1.col (plc r α c t) Ξ j)) ∧
      ∃ i j, i ≠ f ∧ j ≠ f ∧ Foll w.1.n (plc r α c t i).1 ∧ Foll w.1.n (plc r α c t j).1 ∧ w.1.col i ≠ w.1.col j := by
  have D := A.opn.duo
  have K := at_home (Ξ := Ξ) (K := fun _ _ => True) D (fun _ _ => ⟨trivial, trivial⟩) h1 h2
  obtain ⟨i, j, hif, hjf, hi, hj, hne⟩ := A.two
  exact ⟨K.team, K.home, (D.inner t A.foll).foll, fun j hjf hj => (S.calm j hjf (inner_of K.team hj)).1.same A.team K.team ((A.team.same_foll K.team).1 hj),
    i, j, hif, hjf, (D.inner t hi).foll, (D.inner t hj).foll, hne⟩

theorem rim_next (S : Stray r α c b b' l l' f Ξ d x₀ t) (ht : t ≤ T) : Rim r α c b' l' (t + 1) := by
  have D := A.opn.duo
  obtain ⟨R1, R2, R3⟩ := S.rim'
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    unfold Rim
    rw [e2, e3]
    refine ⟨by nlinarith, R2, fun h3 => ?_⟩
    by_contra h4
    have h5 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 h4) R2
    have h6 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => h4 (R3 h)) R1
    rw [h5, h6] at h3
    simp at h3
  · unfold Rim
    rw [e2]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 l' hS) S.rim.1
      have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l' hS) R1
      obtain ⟨tm, home, -, hK, two⟩ := A.home_at S z1 z2
      obtain ⟨a, ha, X, hI⟩ := view_final tm home (fun j h1 h2 => (hK j h1 h2).1) S.low.1 two (D.lead' t) hS
      obtain ⟨Q1, Q2⟩ := reads_of_final tm (D.lead' t) hI
      obtain ⟨j, -, hj, j0⟩ := row_two tm A.six D.even (fun f hf h0 => (Q1 f hf h0).imp fun _ h => ⟨h.1, h.2.1⟩) Q2 l'
      have h3 := (final_look tm D.even (D.lead' t) home hT (A.opn.no_wait ht) ha hI ⟨j, hj, j0⟩).1
      rw [h3, z2, offs_base D.b0']
      exact ⟨le_rfl, le_rfl, id⟩
    · have h3 := (D.bad_mono hl ⟨A.no_home S, hS⟩).1
      exact ⟨R1, (le_min (by norm_num) R1).trans h3, fun h => (lt_min (by norm_num) h).trans_le h3⟩

/-- A follower that looks while a leader is outside stays. -/
theorem home_or_stay (S : Stray r α c b b' l l' f Ξ d x₀ t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t g).1)
    (hT : Turn w.1.col (plc r α c t) g (δ / α) (tgt r α c (t + 1) g)) :
    tgt r α c (t + 1) g = plc r α c t g ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := A.opn.duo
  have out : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → tgt r α c (t + 1) g = plc r α c t g := by
    intro β p hp h3
    have hb := ne_zero D.n5 D.even hp.1
    rcases SevenMixed.rule_foll D.n5 (D.cells t) hi hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
    · exact h
    · exact absurd ⟨h, h'⟩ (A.opn.no_wait ht)
    · exact h
    · refine absurd ?_ (h.1 β p hp).1
      unfold Outside
      rw [ite_eq_right hb, ← SevenReturns.offs_end hb]; exact h3
  rcases S.rim.1.eq_or_lt with z1 | z1
  · rcases S.rim'.1.eq_or_lt with z2 | z2
    · exact .inr ⟨z1.symm, z2.symm⟩
    · exact .inl (out (D.lead' t) z2)
  · exact .inl (out (D.lead t) z1)

/-- **One event keeps the state.** -/
theorem next (S : Stray r α c b b' l l' f Ξ d x₀ t) (ht : t ≤ T) : Stray r α c b b' l l' f Ξ d x₀ (t + 1) := by
  have D := A.opn.duo
  have lostf : Lost w.1.col f d ((tgt r α c (t + 1) f).2 - rowOf w.1.col Ξ f) ∧ (plc r α c (t + 1) f).2 < Ξ - 1 / 4 ∧ (tgt r α c (t + 1) f).2 < Ξ - 1 / 4 := by
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
    · rw [e2]
      refine ⟨S.lost, ?_, S.low.2⟩
      rw [e1]
      show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) < _
      rcases b1.eq_or_lt with rfl | b1
      · linarith [S.low.2]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 S.low.2.le), mul_pos (sub_pos.2 b1) (sub_pos.2 S.low.1)]
    · rw [e2]
      rcases A.home_or_stay S ht (D.inner t A.foll) hT with h | ⟨z1, z2⟩
      · rw [h]
        exact ⟨by rw [← e0]; exact S.lost, S.low.1, S.low.1⟩
      · obtain ⟨tm, home, hf, hK, -⟩ := A.home_at S z1 z2
        have := lost_look tm A.six D.even hf hT home hK (d := d) (by have := S.lost; rw [e0] at this; exact this) S.low.1
        exact ⟨this.1, S.low.1, this.2⟩
  refine ⟨fun i hif hi' => ?_, lostf.1, lostf.2, A.symm.rim_next S.symm ht, A.rim_next S ht⟩
  have hi := D.inner t hi'
  obtain ⟨k1, k2⟩ := S.calm i hif hi
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
  · have e3 : gap w.1.col (plc r α c (t + 1)) Ξ i =
        gap w.1.col (plc r α c t) Ξ i + β * ((tgt r α c t i).2 - rowOf w.1.col Ξ i - gap w.1.col (plc r α c t) Ξ i) := by
      unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
    rw [e2, e3]
    exact ⟨k1.mix k2 b0 b1, k2⟩
  · rw [e2]
    refine ⟨k1, ?_⟩
    rcases A.home_or_stay S ht hi hT with h | ⟨z1, z2⟩
    · rw [h]; exact k1
    · obtain ⟨tm, home, -, hK, -⟩ := A.home_at S z1 z2
      exact (calm_look tm A.six D.even hi.foll hif hT home hK).same tm A.team hi.foll

theorem keeps (S : Stray r α c b b' l l' f Ξ d x₀ t₀) : ∀ t, t₀ ≤ t → t ≤ T → Stray r α c b b' l l' f Ξ d x₀ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih => exact fun h => A.next (ih (by omega)) (by omega)

/-- Once `f` is far off its row, it stays so. -/
theorem lost_keeps (S : Stray r α c b b' l l' f Ξ d x₀ t₀) (h : Lost w.1.col f d (gap w.1.col (plc r α c t₀) Ξ f)) :
    ∀ t, t₀ ≤ t → t ≤ T → Lost w.1.col f d (gap w.1.col (plc r α c t) Ξ f) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t ht ih =>
    intro hT
    have i1 := ih (by omega)
    rcases A.opn.duo.one t f with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
    · have e3 : gap w.1.col (plc r α c (t + 1)) Ξ f =
          gap w.1.col (plc r α c t) Ξ f + β * ((tgt r α c t f).2 - rowOf w.1.col Ξ f - gap w.1.col (plc r α c t) Ξ f) := by
        unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
      rw [e3]
      exact i1.mix (A.keeps S t ht (by omega)).lost b0 b1
    · rw [e2]; exact i1

/-- A leader outside ends the start, so the leader is on its base column with its target, up to `N + 3` epochs before the end. -/
theorem column (S : Stray r α c b b' l l' f Ξ d x₀ t) (hE : r.EpochsBetween (N + 2 + 1) t T) :
    offs b' (plc r α c t l').1 = 0 ∧ offs b' (tgt r α c t l').1 = 0 := by
  obtain ⟨R1, R2, R3⟩ := S.rim'
  have z : offs b' (tgt r α c t l').1 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) R2
    obtain ⟨u, E, hE⟩ := hE
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look A.opn.duo E l'
    exact A.opn.outside_end A.nonneg A.rel (s := v) ⟨by rw [v3]; exact h, by rw [v4]; exact h⟩ (fun τ m1 m2 => A.no_home (A.keeps S τ (by omega) m2)) A.size
      (epochs_earlier v2.le hE)
  exact ⟨le_antisymm (not_lt.1 fun h => (R3 h).ne' z) R1, z⟩

/-- **A look of a leader once `f` is far off**: it has no good view and comes down by at least one least move; otherwise the start ends. -/
theorem falls (S : Stray r α c b b' l l' f Ξ d x₀ t) (hL : Lost w.1.col f d (gap w.1.col (plc r α c t) Ξ f)) (hD : |d| ≤ D₀) (hl : r.Looks t l')
    (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) :
    (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 - δ / α ∧ Ξ - 3 * (palette w.1.col).card - 3 - D₀ < (tgt r α c (t + 1) l').2 := by
  have O := A.opn
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hT : t + 1 ≤ T := epochs_le hE
  have hno := A.no_home S
  have z := (A.column S (epochs_earlier (Nat.le_succ t) hE)).1
  have z₁ := (A.symm.column S.symm (epochs_earlier (Nat.le_succ t) hE)).1
  have hS : ¬ Snd w.1.col (plc r α c t) l' := by
    obtain ⟨tm, home, hf, hK, two⟩ := A.home_at S z₁ z
    exact no_good tm A.six D.even home (fun j h1 h2 => (hK j h1 h2).1) hf (hL.far A.far) S.low.1 two (D.lead' t)
  rcases O.break_leg (by omega) ⟨hl, hS, hno, O.no_wait (by omega)⟩ (by rw [z]; norm_num) with hf | ⟨-, h2, W, hW, h3⟩ | ⟨h2, h3, W, hW, h4⟩ | ⟨-, h2, -⟩
  · exact (O.finished_end A.nonneg A.rel hl hno hS hf A.size hE).elim
  · exfalso
    obtain ⟨g, -, hgf, -, hg, -⟩ := A.two
    have near : ∀ {τ}, t ≤ τ → τ ≤ T → |(plc r α c τ g).2 - rowOf w.1.col Ξ g| ≤ 1 / 4 ∧ |(tgt r α c τ g).2 - rowOf w.1.col Ξ g| ≤ 1 / 4 := fun m1 m2 => by
      have := (A.keeps S _ m1 m2).calm g hgf (D.inner _ hg)
      exact ⟨this.1.1, this.2.1⟩
    obtain ⟨u, E, hE⟩ := hE
    have := epochs_le hE
    obtain ⟨v, v1, v2, -, v3, v4, -⟩ := SevenLooseBreak.leg D hl E
    refine O.lost_end A.nonneg A.rel hg (s := v) (.inr (SevenLooseBreak.deep_iff.2 ?_)) A.size (epochs_earlier v2.le hE)
    rw [v3, v4, h3]
    have k0 := hW.2 g (D.inner t hg)
    have k1 := abs_le.1 (near le_rfl (by omega)).1
    have k2 := abs_le.1 (near (by omega : t ≤ v) (by omega)).1
    have k3 := abs_le.1 (near (by omega : t ≤ v) (by omega)).2
    exact ⟨⟨by linarith [k1.2, k2.1], by linarith [k1.2, k3.1]⟩, by linarith [k1.2, k2.1], by linarith [k1.2, k3.1]⟩
  · refine ⟨h3, ?_⟩
    obtain ⟨⟨g, hg, hgW⟩, -⟩ := hW
    have k2 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    by_cases hgf : g = f
    · subst hgf
      have k1 := hL.close
      rw [gap_eq] at k1
      linarith [(abs_le.1 hD).1]
    · have k1 := abs_le.1 (S.calm g hgf hg).1.1
      rw [gap_eq] at k1
      linarith [k1.1, (abs_nonneg d).trans hD]
  · have z' := (A.column (A.next S (by omega)) hE).2
    have := D.step_pos
    linarith

/-- **The quantity that falls** is the target height of a leader: `J` least moves, and the start ends. -/
theorem falls_end (hD : |d| ≤ D₀) : ∀ (J s : ℕ), Stray r α c b b' l l' f Ξ d x₀ s → Lost w.1.col f d (gap w.1.col (plc r α c s) Ξ f) →
    (tgt r α c s l').2 ≤ Ξ - 3 * (palette w.1.col).card - 3 - D₀ + J * (δ / α) → r.EpochsBetween (J + (N + 2 + 1) + 1) s T → False := by
  have D := A.opn.duo
  have hρ := D.step_pos
  intro J
  induction J with
  | zero =>
    rintro s S hL h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, -⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _))
    have hv : v ≤ T := by have := epochs_le E'; omega
    obtain ⟨k1, k2⟩ := A.falls (A.keeps S v v1 hv) (A.lost_keeps S hL v v1 hv) hD v3 E'
    rw [v4] at k1
    push_cast at h2
    linarith
  | succ J ih =>
    rintro s S hL h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, -⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _))
    have hv : v + 1 ≤ T := epochs_le E'
    obtain ⟨k1, k2⟩ := A.falls (A.keeps S v v1 (by omega)) (A.lost_keeps S hL v v1 (by omega)) hD v3 E'
    rw [v4] at k1
    push_cast at h2
    refine ih (v + 1) (A.keeps S _ (by omega) hv) (A.lost_keeps S hL _ (by omega) hv) (by linarith) (epochs_earlier (by omega : v + 1 ≤ u) ?_)
    rw [show J + (N + 2 + 1) + 1 = J + 1 + (N + 2 + 1) by ring]; exact hE

end Around

/-- **One follower with a target far off its row: the start is over in time**, moves of all robots pending.  Every even team of at least six robots.  The target of `f` is at
least `3/4` and at most `D₀` off its row under `Ξ`, place and target of `f` are more than `1/4` below `Ξ`; the other followers are allowed by `Calm`, with places and targets, and have
two colours; the leaders are on their base columns with their targets, at any height. -/
theorem over_of_lost (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 + D₀ ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1) (two : TwoBeside r α c f)
    (hK : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Calm w.1.col (plc r α c t) f i (gap w.1.col (plc r α c t) Ξ i) ∧
      Calm w.1.col (plc r α c t) f i ((tgt r α c t i).2 - rowOf w.1.col Ξ i))
    (far : 3 / 4 ≤ |(tgt r α c t f).2 - rowOf w.1.col Ξ f|) (hD : |(tgt r α c t f).2 - rowOf w.1.col Ξ f| ≤ D₀)
    (low : (plc r α c t f).2 < Ξ - 1 / 4 ∧ (tgt r α c t f).2 < Ξ - 1 / 4) (hE : r.EpochsBetween (J + N + 5) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨hB, hR⟩ := O.rels hH
  have A : Around r α c e b b' l l' f ((tgt r α c t f).2 - rowOf w.1.col Ξ f) (plc r α c t) (H + 4 * (palette w.1.col).card + 5) N T :=
    ⟨O, hn, hB, hR, by linarith, tm, D.inner 0 hf, far, two⟩
  have S : Stray r α c b b' l l' f Ξ ((tgt r α c t f).2 - rowOf w.1.col Ξ f) (plc r α c t) t :=
    ⟨hK, .inl rfl, low, rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2, rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2⟩
  obtain ⟨u, E, hE⟩ := hE
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E f
  have hv : v ≤ T := by have := epochs_le hE; omega
  refine A.falls_end hD J v (A.keeps S v v1 hv) (.inl (by unfold gap; rw [v3])) ?_ (epochs_earlier v2.le (epochs_fewer hE (by omega)))
  obtain ⟨g, -, hgf, -, hg, -⟩ := two
  have h1 := ((hR v hv).2 g (D.inner v hg)).2.1
  have h2 := (abs_le.1 ((A.keeps S v v1 hv).calm g hgf (D.inner v hg)).1.1).2
  have h3 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
  rw [gap_eq] at h2
  linarith

/-- **Item 1, one named kind: an old target far below the row.**  The follower `f` is on its row, or at most `1/4` above, or anywhere below, and has an old target at least `3/4`
below its row; the other followers, with places and targets, are as `SevenHaltSix.Fit` allows.  No robot has to rest. -/
theorem over_of_oldLow (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 + D₀ ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1) (two : TwoBeside r α c f)
    (hK : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) Ξ i) ∧
      Fit w.1.col (plc r α c t) i ((tgt r α c t i).2 - rowOf w.1.col Ξ i))
    (place : gap w.1.col (plc r α c t) Ξ f ≤ 1 / 4) (old : (tgt r α c t f).2 - rowOf w.1.col Ξ f ≤ -(3 / 4)) (hD : -D₀ ≤ (tgt r α c t f).2 - rowOf w.1.col Ξ f)
    (hE : r.EpochsBetween (J + N + 5) t T) : ∃ u ≤ T, Over r α c u := by
  have h1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  have h2 : rowOf w.1.col Ξ f = Ξ - (rk (palette w.1.col) (w.1.col f) + 1 / 2) := rfl
  have h3 : gap w.1.col (plc r α c t) Ξ f = (plc r α c t f).2 - rowOf w.1.col Ξ f := rfl
  exact over_of_lost D hn hF hH hN hJ hb hf two (fun i hi hi' => ⟨calm_of_fit (hK i hi hi').1, calm_of_fit (hK i hi hi').2⟩)
    (by rw [abs_of_nonpos (by linarith)]; linarith) (by rw [abs_of_nonpos (by linarith)]; linarith) ⟨by linarith, by linarith⟩ hE

/-- **What a follower that gets a new target on its look has read**, all leaders on their base columns. -/
theorem called_views (D : Duo r α c e b b' l l') (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (hc : SevenLooseCut.Called r α c t g) :
    ∃ a X, Views w.1.col (plc r α c t) g a X := by
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  rcases look_read tm D.even hc.1.foll (D.look hc.2.1).2.2 hb with h | ⟨a, X, V, -⟩
  · exact absurd h hc.2.2
  · exact ⟨a, X, V⟩

/-- **Item 2: a last step after which a follower acts under a wrong own colour.**  The follower `g` looks at `t` while all leaders are on their base columns, and takes the colour
`a` for its own, which is not its colour (`called_views` gives `a` and the
reading `X`).  The other followers have two colours; their old targets are allowed by `Calm` under `X`, for example rest; the leaders may have old targets
on their base columns.  Then the start is over in time. -/
theorem over_of_foreign {a : Fin w.1.m} {X : ℝ} (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hg : Inner w.1.n (plc r α c t g).1) (hl : r.Looks t g)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g) (two : TwoBeside r α c g) 
    (old : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → Calm w.1.col (plc r α c t) g i ((tgt r α c t i).2 - rowOf w.1.col X i))
    (hE : r.EpochsBetween (J + N + 5) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have r2 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have r3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  have r4 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have e0 := (D.look hl).1
  have e1 : (tgt r α c t g).2 - rowOf w.1.col X g = (plc r α c t g).2 - row X (rk (palette w.1.col) a) + (rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) a) := by
    rw [e0]; unfold rowOf row; ring
  have calm : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → Calm w.1.col (plc r α c t) g i (gap w.1.col (plc r α c t) X i) := fun i hi hi' => V.calm hi hi'.foll
  have hlow : (plc r α c t g).2 < X - 1 / 4 := by unfold row at o2; linarith
  refine over_of_lost (D₀ := (palette w.1.col).card) (Ξ := X) D hn hF hH hN (by linarith) hb hg two
    (fun i hi hi' => ⟨calm i hi hi', old i hi hi'⟩) ?_ ?_ ⟨hlow, by rw [e0]; exact hlow⟩ hE
  · rw [e1]
    rcases Nat.lt_trichotomy (rk (palette w.1.col) (w.1.col g)) (rk (palette w.1.col) a) with hlt | h | hlt
    · have : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · exact absurd (rk_eq_of_mem V.mem (mem_palette w.1.col g) h.symm) ha
    · have : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
  · rw [e1]; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Every last step at rest ends the start in time.**  All robots rest, all leaders are on their base columns, and there is a last step: a leader's, or that of a follower,
whatever colour this follower takes for its own.  The one condition: the followers other than the one that moves have two colours.  The hypothesis `two` asks this of every
follower that moves; the proof uses it only for one that takes a foreign colour for its own. -/
theorem over_of_restStep (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (two : ∀ g, SevenLooseCut.Called r α c t g → TwoBeside r α c g)
    (h : LastStep r α c t) (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1) + 1) t T) : ∃ u ≤ T, Over r α c u := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hb' : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β := fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp⟩
  have hE₁ := epochs_fewer hE (Nat.le_succ _)
  have hE₂ : r.EpochsBetween (J + N + 5) t T := epochs_fewer hE (by unfold haltEpochs; omega)
  rcases h with ⟨g, hc, -⟩ | ⟨β, p, hp, -, hl, hS, -⟩
  swap
  · exact over_of_leadStep D hn hF hH hN (by linarith [hH.1]) h0 hb hp hl hS hE₁
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have hgf := hc.1.foll
  rcases look_read tm D.even hgf (D.look hc.2.1).2.2 hb with h | ⟨a, X, V, β, s, -, -, hz, -, hs⟩
  · exact absurd h hc.2.2
  by_cases ha : a = w.1.col g
  swap
  · exact over_of_foreign D hn hF hH hN hJ hb' hc.1 hc.2.1 V ha (two g hc) (fun i hi hi' => by rw [h0]; exact V.calm hi hi'.foll) hE₂
  subst ha
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  -- under the reading of `g` every follower is on its row or a true caller
  have fit : ∀ i, Foll w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) := by
    intro i hi
    by_cases hig : i = g
    · subst hig
      refine ⟨V.own.1, fun h1 => ?_⟩
      obtain ⟨β, p, hp, hpc, ht, H⟩ := V.own.2 h1
      refine ⟨β, p, hp, ⟨hi, hpc.symm, fun k hk hkc => ?_⟩, ht⟩
      by_cases hki : k = i
      · rw [hki]
      · exact H k hki hk (hkc.trans hpc)
    · obtain ⟨h1, h2⟩ := V.others i hig hi
      refine ⟨h1, fun h3 => ?_⟩
      obtain ⟨β, p, hp, hpc, ht, H, H'⟩ := h2 h3
      refine ⟨β, p, hp, ⟨hi, hpc.symm, fun k hk hkc => ?_⟩, ht⟩
      by_cases hkg : k = g
      · rw [hkg]; exact H' (by rw [← hkg]; exact hkc.trans hpc)
      · exact H k hkg hk (hkc.trans hpc)
  by_cases hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p
  · obtain ⟨hB, hR⟩ := O.rels hH
    have hg1 := (abs_le.1 (fit g hgf).1).2
    have hg2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    rw [gap_eq] at hg1
    refine hO (over_of_fit D hn hF hH hN (Ξ := X) (R := H + 4 * (palette w.1.col).card + 5) (by linarith) hP (fun β p hp => ⟨(hb' β p hp).1, (hb' β p hp).2, ?_⟩)
      (fun i hi => ⟨fit i hi.foll, by rw [h0]; exact fit i hi.foll⟩) hE₁)
    have := hR t (epochs_le hE)
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [(this.1 g hc.1).2.1]
    · linarith [(this.2 g hc.1).2.1]
  · -- no leader has the colour of a follower, so `g` would stay
    have ab := absent_both D tm hP
    have g0 : gap w.1.col (plc r α c t) X g = 0 := by
      by_contra h1
      obtain ⟨β, p, hp, hq, -⟩ := (fit g hgf).2 h1
      exact ab β p hp g hgf hq.2.1
    have s0 : s = 0 := by
      by_contra h1
      obtain ⟨β, p, hp, hq, -⟩ := hs h1
      exact ab β p hp g hgf hq.symm
    have g1 : (plc r α c t g).2 = row X (rk (palette w.1.col) (w.1.col g)) := sub_eq_zero.1 g0
    have hc' : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    refine hc.2.2 (Prod.ext ?_ (by rw [hz, s0, ← g1]; ring))
    rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hc.1), Settle.inner_at D.n5 (D.cells t) hc.1]

end runs

end SevenLastFalls

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
