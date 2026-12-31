module

public import MobilityMatters.Survey.Separation.Async.SevenLastSent

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case (i): `g` below the row and its leader still at home; what is over, and what is left

Hub task 7624, after 7577; it starts from `SevenLastSent.lean` (7571).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189,
for robots without memory in the asynchronous scheduler (ASYNCH).  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This file alone is a partial
result**: by `case_one_inside` the start is, in case (i), over in time, or within three epochs a leader looks from strictly inside its base, in one of three states: (A), (B) or `Climbing` below.
That the start is over in time from each of them, and so in case (i), is PROVED in the later file `SevenLastStart.lean` (task 7657), which imports this one.

Case (i): from `SevenLastHeld.Begins` the follower `g` next to its base goes below the row `R`, and the leader `l` of its half is still at `(b, R)`, at rest or already sent out on the ray to
the signal point `Z` of `g`.  `l'` is the leader of the other half, with base `b'`.

## Results

1. **The state** (`Waits`, `WaitsAt`): with `g` put back on `R`, places and targets are in order; `g` is at most `1/4` below `R` and does not go up; `l` is on the ray of `g`.  It comes
   within one epoch from `Begins` if `g` leaves the row downwards (`waits_of_begins`; the proof is that of `SevenLastLeft.sent_of_begins`, whose statement gives the order only for `l` off
   its base).  Moves keep it (`waits_move`), and so does every look of a follower but one kind (`waits_next`).
2. **Every view is bad while `l` is at `(b, R)`** (`Home.blind`, `Home.none`), and every follower but `g` stays where it is (`Home.shut`).  `g` too stays, unless both leaders are on their
   base columns and all others are within `1/4` of `R` (`Home.climbs`).
3. **Over in time**: a look of `l` from `(b, R)` (`home_look_ends`); `l` off its base with a target short of `Z` (`short_ends`); a look of `l'` from its base column, with `l` at home
   (`home_base_ends`) or on the way to `Z` (`SevenLastSent.sent_base_ends`).
4. **What is left** (`case_one`), within two epochs after `Begins`:
   * (A) `l'` looks from strictly inside its base in the state `Sent`;
   * (B) `l'` looks from strictly inside its base while `l` is still at `(b, R)`; the target of `l` is any point of the ray from `(b, R)` to `Z`, both ends included;
   * (C) `g` is lifted: it looks and gets a new target within `1/4` of `R`, at a time when both leaders are exactly at home and every other follower is on `R` (`Lifts`).
5. **After a lift, (C)** (`lift_ends`).  The state `AfterLift` is `Waits` with the present place of `g` in place of its target; the target is on the column of `g`, from `R - 1/4` to `R`.
   * `g` is lifted to exactly `R`, or by at least one smallest move `δ / α` (`Home.lift_up`).  If `g` comes to `R`, the state is in order (`rises_move`).
   * If `l` leaves home with its old target and arrives at `Z`, the state is in order at the next look of `g` (`arrived_ends`).  Before that nobody has a good view, and every follower
     stays but `g` with both leaders at home (`home_looks`).
   * A look of `l` from home and a look of `l'` from its base column end the start in time (`home_look_ends`, `rises_base_ends`).
   * So within one epoch the start is over or a leader looks from strictly inside: `l'` in (A) or in (B); or `l'` or `l` while `g` is still on its way up (`Climbing`).  Until then `g`
     is lifted at most `1 + α / (4 δ)` times.
6. **From `Begins`** (`case_one_inside`): over in time, or (A), (B) or `Climbing` within three epochs.  The bound on the lifts from `lift_ends` is not part of this conclusion.

## What this file leaves, and where it is proved

The names below are in `SevenLastStart.lean`, which rests on `SevenLastDown.lean`; both come after this file and are not imported here.

* (A), the item that 7571 and 7577 left: the start is over in time, `sent_all_ends` (for `l'` strictly inside already `sent_ends` of `SevenLastDown.lean`).
* (B) is not `Sent`: there `l` is off its base.  The start is over in time from (B) too: `waits_ends`, for `l` at `(b, R)` or anywhere on the ray of `g`.
* `Climbing` is neither (A) nor (B): there the target of `g` is above its place.  Two kinds: `l'` looks from strictly inside; or `l`, sent to a point short of `Z`, looks there while `g`
  is on its way to exactly `R`.  So here (C) is not reduced to (A) and (B) alone.  The start is over in time from both kinds: `climbing_ends`.
* The join, from `Begins` with `g` next to its base, so also case (i): `begins_ends`.

## Tests: evidence, not a proof

Before the proof an own C++ program (`ownscratch/lane2/t7624/case1.cpp`) searched from case (i) with `n = 8`, `g` of rank 1 and 2, and all four colourings of the leaders.  Every search was cut,
at `2.1` to `3.2` million states.  The first bad look of `l'` from strictly inside came with `l` still at home (target `Z`, short of `Z`, or none).  When `l` has the colour `a`, `g` was lifted
900 to 924 times for each colouring, always with both leaders exactly at home and all others on `R`.  One return of a leader to a good view was seen after a lift.

## Status

`K : Base8`, `M : Nest`, `B : Begins`, `C : NextToBase` are the hypotheses of `SevenLastHeld`; `D : Duo` is an admitted run of an even team with its two leaders; `S : Home` and `W : Waits`
or `WaitsAt` are the states of this file; `sunkEpochs` is the number of `SevenLastMono` and depends only on `J`, `N`, `δ` and the start.

| Statement (with its hypotheses) | Status |
|---|---|
| `Home.swap`, `Home.ne_l`, `Home.left`, `Home.levels`, `Home.apart` (`Home`) | PROVED here, one state |
| `Home.none`, `Home.blind`, `Home.shut`, `Home.climbs` (`Home`, `Team`, nobody is called home; the last also `n` even and no final phase waits) | PROVED here, one view |
| `Waits.stop` (`Waits`, a stop of every robot on its way), `settle` (the fields of `Waits`, `l` sent to `Z`): with `l` at `Z`, `Team` and `InOrder` | PROVED here, one state |
| `home_at` (`K`, `M`, `k₀`, `k₁` on `R`, `g` at most `1/4` below `R`, `l` at `(b, R)`), `home_looks` (`K`, `M`, `S`, nobody called home, `t ≤ T`) | PROVED here, one look |
| `levelled_ne` (`i ≠ g`), `levelled_g`, `levelled_fst`, `levelled_update` (`q.1 = (y g).1`), `levelled_self` (`(x g).2 = R`) | PROVED here, facts on `Function.update` |
| `home_look_ends` (`K`, `M`, `k₀`, `k₁` rest on `R`, `g` at most `1/4` below `R`, `l` at `(b, R)`, `l'` not above `R` when it is inside, a look of `l`, `sunkEpochs` epochs): `False` | PROVED here, over time |
| `event`, `half_move` (`D`), `same_tgt`, `sig_ne` (`K`, `M`) | PROVED here |
| `short_ends` (`K`, `M`, the half of `g` on `R`, `g` at most `1/4` below `R`, `l` on the ray, off its base, target not `Z`, `sunkEpochs` epochs): `False` | PROVED here, over time |
| `other_half` (`K`, `M`, `Waits`): a service, `l'` not above `R` and not outside | PROVED here, one state |
| `waits_move` (`D`, `Waits`, a move) | PROVED here, one event |
| `WaitsAt.sent` (`K`, `M`, `WaitsAt`, `l` off its base with target `Z`): `SevenLastLeft.Sent` | PROVED here |
| `homeOut_next` (`HomeOut`, `K`, `M`, `Z` the signal point of `g`, `f ≠ g` a follower, `t ≤ T`, `sunkEpochs` epochs): `HomeOut` or `SevenLastSent.Leaving` | PROVED here, one event |
| `home_base_ends` (`K`, `M`, `WaitsAt`, `l` at `(b, R)`, `l'` looks on its base column, `t ≤ T`, `1 + sunkEpochs` epochs): `False` | PROVED here, over time |
| `waits_of_begins` (`K`, `M`, `B`, one epoch): `OffRow`, and `WaitsAt` if `g` is below `R` | PROVED here, over time |
| `waits_next` (`K`, `M`, `WaitsAt`, `l` at `(b, R)`, `t ≤ T`), `waits_run` (the same, up to a look of `l'`) | PROVED here, over time |
| `case_one` (`K`, `og` the half of `g`, `C`, `B`, `1 + sunkEpochs ≤ Q`, `2 + Q` epochs): (A), (B) or (C), with `Q` epochs left after it | PROVED here, over time |
| `Home.own_row` (`Home`, a reading of `g`), `look_exact` (`Team`, `n` even, both leaders on their base columns, a look of a follower) | PROVED here, one view |
| `Home.lift_up` (`Home`, `Team`, `n` even, both leaders exactly at home, a look of `g`): `g` stays, or goes to `R` or at least one smallest move up | PROVED here, one view |
| `Waits.retarget`, `Waits.put_at` (`Waits`), `ray_at_end` (a point of the ray), `order_full` (`Team`, `InOrder`, `g` strictly between its row and `R`, a follower on `R`) | PROVED here, one state |
| `half_own` (`D`), `AfterLift.waitsAt` (`AfterLift`, the target of `g` not above its place), `WaitsAt.afterLift` (`K`, `M`, `WaitsAt`, `Lifts`), `AfterLift.order` (`K`, `M`, `AfterLift`, `l` at `Z`) | PROVED here, one state |
| `rises_move` (`K`, `M`, `AfterLift`, a move, `t + 1 ≤ T`): `AfterLift` | PROVED here, one event |
| `arrived_ends` (`K`, `M`, `AfterLift`, `l` at `Z`, one epoch): `False` | PROVED here, over time |
| `way_left` (`K`, `M`, `Waits`, `l` neither at `(b, R)` nor at `Z`), `rises_looks` (`K`, `M`, `Waits`, `l` not at `Z`, `t ≤ T`) | PROVED here, one view |
| `rises_next` (`K`, `M`, `AfterLift`, `RestOnRow`, `l` not at `Z`, `t + 1 ≤ T`, `sunkEpochs` epochs) | PROVED here, one event |
| `liftCount_self`, `LiftPaid.next` (`0 < δ / α`, `LiftPaid`, `LiftGains`): the account of the lifts | PROVED here |
| `rises_run` (`K`, `M`, `AfterLift`, `RestOnRow`, a look of `l'` at `v`, `1 + sunkEpochs` epochs after it) | PROVED here, over time |
| `rises_base_ends` (`K`, `M`, `AfterLift`, `RestOnRow`, `l` not at `Z`, `l'` looks on its base column, `t ≤ T`, `sunkEpochs` epochs): `False` | PROVED here, over time |
| `lift_ends` (`K`, `M`, `WaitsAt`, `Lifts`, `1 + sunkEpochs ≤ Q`, `1 + Q` epochs): (A), (B) or `Climbing`, with `Q` epochs left, and the bound on the lifts | PROVED here, over time |
| `case_one_inside` (as `case_one`, `3 + Q` epochs): (A), (B) or `Climbing`, with `Q` epochs left after it; the bound on the lifts from `lift_ends` is not part of this conclusion | PROVED here, over time |
| Case (i): the start is over in time (item (1) of the task), and so also item (2), over in time or (A) or (B) | not proved here; PROVED in `SevenLastStart.lean` (`begins_ends`) |
| A look from strictly inside, in (A), in (B) and in `Climbing`: the start is over in time | not proved here; PROVED in `SevenLastStart.lean` (`sent_all_ends`, `waits_ends`, `climbing_ends`) |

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

namespace SevenLastCaseOne

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenLooseHalt (inner_of)
open SevenLastFalls (look_read rk_close)
open SevenReturns (offs_mix)
open SevenOver (HomeX WaitX)
open SevenLastMono (team_in sunkEpochs)
open SevenLastHeld (Base8 Nest OffRow Begins NextToBase nest_ex sig_offs left_of_begins order_look ray_of_order)
open SevenRowGroups (offs_base)
open SevenLastLeft (Left Sent rest_at_home only_two foll_or_lead open_not_order sent_look offRow_ends order_sent order_in base_look_ends)
open SevenLastSent (level_or_row parted_ends SentHome Heights Leaving leaders_ne foll_ne_lead leaving_next sent_base_ends)

section view

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β R X ρ v : ℝ} {g i j l k₀ k₁ : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **The places after `g` has left the row downwards while the leader `l` of its half is still at `(b, R)`**: `k₀`, `k₁` of this half are on `R`, `g` is at most `1/4` below it, all
other followers have the colour `a`, and there is no third colour.  (`SevenLastLeft.Left` wants `l` below `R`.) -/
structure Home (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b R : ℝ) (g k₀ k₁ l : Fin n) (a : Fin m) : Prop where
  lead : Leads x b l
  fg : Inner n (x g).1
  f0 : Inner n (x k₀).1
  f1 : Inner n (x k₁).1
  og : Own b (x g).1
  o0 : Own b (x k₀).1
  o1 : Own b (x k₁).1
  n0 : k₀ ≠ g
  n1 : k₁ ≠ g
  n01 : k₁ ≠ k₀
  one : ∀ i, i ≠ g → Inner n (x i).1 → col i = a
  two : ∀ i, col i = a ∨ col i = col g
  cg : col g ≠ a
  p0 : (x k₀).2 = R
  p1 : (x k₁).2 = R
  gl : (x g).2 < R
  gp : R - 1 / 4 ≤ (x g).2
  pl : x l = (b, R)

namespace Home

variable (S : Home col x b R g k₀ k₁ l a)

include S

theorem swap : Home col x b R g k₁ k₀ l a :=
  ⟨S.lead, S.fg, S.f1, S.f0, S.og, S.o1, S.o0, S.n1, S.n0, S.n01.symm, S.one, S.two, S.cg, S.p1, S.p0, S.gl, S.gp, S.pl⟩

theorem ne_l {f : Fin n} (hf : Inner n (x f).1) : f ≠ l := fun h => hf b S.lead.1 (h ▸ S.lead.2)

/-- With `l` put far below the row the places are `Left`, so the facts on heights of `SevenLastLeft` hold. -/
theorem left : Left col (Function.update x l (b, R - 1)) b R g k₀ k₁ l a := by
  have eg : Function.update x l (b, R - 1) g = x g := Function.update_of_ne (S.ne_l S.fg) _ _
  have e0 : Function.update x l (b, R - 1) k₀ = x k₀ := Function.update_of_ne (S.ne_l S.f0) _ _
  have e1 : Function.update x l (b, R - 1) k₁ = x k₁ := Function.update_of_ne (S.ne_l S.f1) _ _
  have hw : Wide b b := by have := S.lead.2; rwa [S.pl] at this
  refine ⟨⟨S.lead.1, by rw [Function.update_self]; exact hw⟩, by rw [eg]; exact S.fg, by rw [e0]; exact S.f0, by rw [e1]; exact S.f1, by rw [eg]; exact S.og, by rw [e0]; exact S.o0,
    by rw [e1]; exact S.o1, S.n0, S.n1, S.n01, fun i hi hf => ?_, S.two, S.cg, by rw [e0]; exact S.p0, by rw [e1]; exact S.p1, by rw [eg]; exact S.gl.ne,
    by rw [eg]; exact abs_le.2 ⟨by linarith [S.gp], by linarith [S.gl]⟩, by rw [Function.update_self]; show R - 1 ≤ R; linarith, fun _ => ⟨by rw [Function.update_self]; show R - 1 < R; linarith, fun h => ?_⟩⟩
  · by_cases hl : i = l
    · subst hl
      rw [Function.update_self] at hf
      exact absurd hw (hf b S.lead.1)
    · rw [Function.update_of_ne hl] at hf; exact S.one i hi hf
  · rw [Function.update_self] at h
    have h2 : R - 1 = R - Real.sin (ang n (palette col).card b (Function.update x l (b, R - 1) g).1 (rk (palette col) (col g))) / 3 := congrArg Prod.snd h
    linarith [Real.sin_le_one (ang n (palette col).card b (Function.update x l (b, R - 1) g).1 (rk (palette col) (col g)))]

theorem levels (h0 : R = X ∨ R = row X (rk (palette col) a)) (hg : (x g).2 = X ∨ (x g).2 = rowOf col X g) : False :=
  S.left.levels h0 (by rw [Function.update_of_ne (S.ne_l S.fg)]; exact hg)

theorem apart (h0 : |R - row X (rk (palette col) a)| ≤ 1 / 4) (hg : |(x g).2 - rowOf col X g| ≤ 1 / 4) : False :=
  S.left.apart h0 (by rw [Function.update_of_ne (S.ne_l S.fg)]; exact hg)

/-- **The places fit no level**, for every set `P` of coloured places, in heights from `v`, that has `k₀` and `g` with their colours. -/
theorem none (h : Team x col e) {P : GridView m} (m0 : (lower v x k₀, col k₀) ∈ P) (mg : (lower v x g, col g) ∈ P)
    (led : ∀ q ∈ P, Wide q.1.1 b → q.1 = lower v x l) : ¬ InService n (palette col) P X ∧ ¬ InFinal n (palette col) P X := by
  have c0 : col k₀ = a := S.one _ S.n0 S.f0
  constructor
  · rintro ⟨-, I2, -⟩
    have one : ∀ {f}, (lower v x f, col f) ∈ P → Foll n (x f).1 → Own b (x f).1 → (x f).2 = X + v ∨ (x f).2 = rowOf col (X + v) f := fun {f} mem hf ho => by
      rcases I2 _ mem hf with (h1 | h1) | ⟨b₁, hb₁, ho₁, -, q, hq, hw, h3⟩
      · have h1 : (x f).2 - v = X := h1
        exact .inl (by linarith)
      · have h1 : (x f).2 - v = X - ((rk (palette col) (col f) : ℝ) + 1 / 2) := h1
        refine .inr ?_
        show (x f).2 = X + v - ((rk (palette col) (col f) : ℝ) + 1 / 2)
        linarith
      · exfalso
        obtain rfl := own_unique S.lead.1 hb₁ (h.onCol hf) ho ho₁
        have h5 := (led q hq hw).symm.trans h3
        have h7 : (x l).1 = (sig n (palette col).card b X (x f).1 (rk (palette col) (col f))).1 := by have := congrArg Prod.fst h5; exact this
        rw [S.pl] at h7
        exact SevenMixed.sig_off S.lead.1 (h.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _) h7.symm
    refine S.levels (X := X + v) ?_ (one mg S.fg.foll S.og)
    rcases one m0 S.f0.foll S.o0 with h1 | h1
    · exact .inl (S.p0.symm.trans h1)
    · exact .inr (by rw [← S.p0, h1, ← c0]; rfl)
  · intro hX
    have r : ∀ j, row (X + v) j = row X j + v := fun j => by unfold row; ring
    refine S.apart (X := X + v) ?_ ?_
    · have : |(x k₀).2 - v - row X (rk (palette col) (col k₀))| ≤ 1 / 4 := (hX.1 _ m0 S.f0.foll).1
      rw [S.p0, c0] at this
      rw [r]
      have e1 : R - (row X (rk (palette col) a) + v) = R - v - row X (rk (palette col) a) := by ring
      rw [e1]; exact this
    · have : |(x g).2 - v - row X (rk (palette col) (col g))| ≤ 1 / 4 := (hX.1 _ mg S.fg.foll).1
      unfold rowOf
      rw [r]
      have e1 : (x g).2 - (row X (rk (palette col) (col g)) + v) = (x g).2 - v - row X (rk (palette col) (col g)) := by ring
      rw [e1]; exact this

/-- **No leader has a good view then.** -/
theorem blind (h : Team x col e) (hj : Leads x β j) : ¬ Snd col x j := by
  rintro ⟨c, -, -, X, hI⟩
  have l0 : ∀ f, lower 0 x f = x f := fun f => Prod.ext rfl (sub_zero _)
  have mem : ∀ {f}, Foll n (x f).1 → (lower 0 x f, col f) ∈ Finset.univ.image fun i => (x i, if i = j then c else col i) := fun {f} hf =>
    Finset.mem_image.2 ⟨f, Finset.mem_univ _, by rw [ite_eq_right (SevenLooseHalt.ne_of h hf hj), l0]⟩
  have := S.none (X := X) h (mem S.f0.foll) (mem S.fg.foll) fun q hq hw => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    obtain rfl := h.lead_one S.lead ⟨S.lead.1, hw⟩
    exact (l0 _).symm
  exact hI.elim this.1 this.2

/-- **Every follower but `g` keeps its place then**: with `k₀` and `g` in its view its gate is shut.  (For `k₀` itself use `swap`.) -/
theorem shut (h : Team x col e) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Inner n (x i).1) (ng : i ≠ g) (i0 : i ≠ k₀) (hT : Turn col x i ρ z) : z = x i := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hi hu'
  rcases hs with ⟨hG, -⟩ | ⟨-, ht⟩
  swap
  · exact stay ht
  exfalso
  obtain ⟨c, -, F, -, -, X, hX⟩ := hG
  obtain ⟨P, hP⟩ : ∃ P, P = Paint n F (insert (((x i).1, (0 : ℝ)), c) Q) := ⟨_, rfl⟩
  rw [← hP] at hX
  have mem : ∀ {f}, f ≠ i → Inner n (x f).1 → (lower (x i).2 x f, col f) ∈ P := fun {f} hf hi => by
    rw [hP]
    exact Finset.mem_image.2 ⟨(lower (x i).2 x f, col f), Finset.mem_insert_of_mem (hQ.mem hf), Prod.ext rfl (ite_eq_left hi)⟩
  have led : ∀ q ∈ P, Wide q.1.1 b → q.1 = lower (x i).2 x l := fun q hq hw => by
    have : ∃ j, q.1 = lower (x i).2 x j := by
      rw [hP] at hq
      obtain ⟨q₀, h1, rfl⟩ := Finset.mem_image.1 hq
      rcases Finset.mem_insert.1 h1 with rfl | h1
      · exact ⟨i, Prod.ext rfl (sub_self _).symm⟩
      · obtain ⟨j, -, rfl⟩ := (hQ q₀).1 h1
        exact ⟨j, rfl⟩
    obtain ⟨j, hj⟩ := this
    rw [hj] at hw ⊢
    rw [h.lead_one S.lead ⟨S.lead.1, hw⟩]
  have := S.none (X := X) h (mem i0.symm S.f0) (mem ng.symm S.fg) led
  exact hX.elim this.1 this.2

/-- What `g` has read while all are at home: it took the colour `a` for its own, and `R` is the row of `a`. -/
theorem own_row {u : Fin n} {c : Fin m} (lt : |(x k₁).1 - b| < |(x k₀).1 - b|) (fu : Inner n (x u).1)
    (nu : u ≠ g) (hu : ∀ β, Base n β → β ≠ b → |(x u).1 - β| < |(x g).1 - β| ∧ |(x u).1 - β| < |(x k₀).1 - β|) (V : SevenLastFalls.Views col x g c X) :
    c = a ∧ R = row X (rk (palette col) a) := by
  have c0 : col k₀ = a := S.one _ S.n0 S.f0
  have c1 : col k₁ = a := S.one _ S.n1 S.f1
  have cu : col u = a := S.one _ nu fu
  -- `k₀` calls nobody, so `R` is the row of `a`
  have e0 : R = row X (rk (palette col) a) := by
    by_contra hne
    obtain ⟨β₁, p, hp, -, -, h4, -⟩ := (V.others k₀ S.n0 S.f0.foll).2 (by unfold gap rowOf; rw [S.p0, c0]; exact sub_ne_zero.2 hne)
    by_cases hbb : β₁ = b
    · subst hbb
      exact absurd (h4 k₁ S.n1 S.f1.foll (c1.trans c0.symm)) (not_le.2 lt)
    · exact absurd (h4 u nu fu.foll (cu.trans c0.symm)) (not_le.2 (hu β₁ hp.1 hbb).2)
  refine ⟨?_, e0⟩
  have h1 := abs_le.1 V.own.1
  refine rk_close V.mem (c0 ▸ mem_palette col k₀) (abs_lt.2 ?_)
  unfold row at e0 h1
  constructor <;> linarith [h1.1, h1.2, S.gl, S.gp]

/-- **A look of `g`**: it stays, or both leaders are on their base columns and every other follower is within `1/4` of the row of its colour under the level for which `R` is the row of
`a`.  Then `g` takes `a` for its own colour, and its target is within `1/4` of `R`. -/
theorem climbs {u : Fin n} (h : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (lt : |(x k₁).1 - b| < |(x k₀).1 - b|) (fu : Inner n (x u).1)
    (nu : u ≠ g) (hu : ∀ β, Base n β → β ≠ b → |(x u).1 - β| < |(x g).1 - β| ∧ |(x u).1 - β| < |(x k₀).1 - β|) (hT : Turn col x g ρ z) :
    z = x g ∨ ((∀ b l, Leads x b l → (x l).1 = b) ∧ |z.2 - R| ≤ 1 / 4 ∧ ∀ f, f ≠ g → Inner n (x f).1 → |(x f).2 - R| ≤ 1 / 4) := by
  rcases SevenSeenService.foll_look h hW hH S.fg.foll hT with h1 | home | ⟨b₁, l₁, hl₁, ho₁, X, k, k1, k2, h1, -⟩
  · exact .inl h1
  swap
  · exfalso
    obtain rfl := own_unique S.lead.1 hl₁.1 (h.onCol S.fg.foll) S.og ho₁
    obtain rfl := h.lead_one S.lead hl₁
    rw [S.pl] at h1
    exact SevenMixed.sig_off S.lead.1 (h.onCol S.fg.foll) S.og S.fg.foll k1 k2 (congrArg Prod.fst h1).symm
  rcases look_read h ho S.fg.foll hT home with h1 | ⟨c, X, V, β, s, b0, b1, hz, hs, -⟩
  · exact .inl h1
  refine .inr ⟨home, ?_⟩
  obtain ⟨rfl, e0⟩ := S.own_row lt fu nu hu V
  rw [← e0] at hz
  have hs := abs_le.1 hs
  refine ⟨?_, fun f hf hi => ?_⟩
  · rw [hz]
    have g1 := S.gl
    have g2 := S.gp
    exact abs_le.2 ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 hs.1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 g2)],
      by nlinarith [mul_nonneg b0 (sub_nonneg.2 hs.2), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 g1).le]⟩
  · have := (V.others f hf hi.foll).1
    unfold gap rowOf at this
    rwa [S.one f hf hi, ← e0] at this

end Home

/-- The places (or targets) `x` with `g` put back at the height `R`. -/
def levelled (x : Fin n → ℝ × ℝ) (g : Fin n) (R : ℝ) : Fin n → ℝ × ℝ := Function.update x g ((x g).1, R)

theorem levelled_ne (h : i ≠ g) : levelled x g R i = x i := Function.update_of_ne h _ _

theorem levelled_g : levelled x g R g = ((x g).1, R) := Function.update_self _ _ _

theorem levelled_fst (i : Fin n) : (levelled x g R i).1 = (x i).1 := by
  by_cases h : i = g
  · rw [h, levelled_g]
  · rw [levelled_ne h]

/-- **In order but for the height of `g`**, places and targets: `g` is below `R` by at most `1/4` and does not go up; its leader `l` is on the ray of `g`, not on the way back; the others
of this half rest on `R`; and with `g` put back on `R` the state is in order. -/
structure Waits (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (b R : ℝ) (g l : Fin n) : Prop where
  half : ∀ k, k ≠ g → Inner n (x k).1 → Own b (x k).1 → (x k).2 = R ∧ y k = x k
  gl : (x g).2 < R
  gt : (y g).2 ≤ (x g).2
  gp : R - 1 / 4 ≤ (y g).2
  gc : (y g).1 = (x g).1
  ray : ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ s' ∧ s' ≤ 1 ∧ x l = onWay b R (signalFor col x b R g) s ∧ y l = onWay b R (signalFor col x b R g) s'
  tm : Team (levelled x g R) col e
  ord : Service.InOrder col (levelled x g R) (levelled y g R) R

/-- Every move keeps this. -/
theorem Waits.stop {s : Fin n → ℝ} (W : Waits col x y e b R g l) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (inn : ∀ i, Inner n (partWay (x i) (y i) (s i)).1 → Inner n (x i).1 ∧ (partWay (x i) (y i) (s i)).1 = (x i).1) :
    Waits col (fun j => partWay (x j) (y j) (s j)) y e b R g l := by
  have hg1 : (partWay (x g) (y g) (s g)).1 = (x g).1 := by
    show (x g).1 + s g * ((y g).1 - (x g).1) = _
    rw [W.gc]; ring
  have hg2 : (partWay (x g) (y g) (s g)).2 = (x g).2 + s g * ((y g).2 - (x g).2) := rfl
  have sg : signalFor col (fun j => partWay (x j) (y j) (s j)) b R g = signalFor col x b R g := by unfold signalFor; rw [hg1]
  have F := Service.inOrder_stop W.tm W.ord hs
  have ex : (fun j => partWay (levelled x g R j) (levelled y g R j) (s j)) = levelled (fun j => partWay (x j) (y j) (s j)) g R := by
    funext j
    by_cases hj : j = g
    · subst hj
      rw [levelled_g, levelled_g, levelled_g]
      refine Prod.ext ?_ ?_
      · rfl
      · show R + s j * (R - R) = R; ring
    · rw [levelled_ne hj, levelled_ne hj, levelled_ne hj]
  rw [ex] at F
  obtain ⟨p, p', p0, pp, p1, f1, f2⟩ := W.ray
  have q0 := mul_nonneg (hs g).1 (sub_nonneg.2 W.gt)
  have q1 := mul_nonneg (sub_nonneg.2 (hs g).2) (sub_nonneg.2 W.gt)
  refine ⟨fun k hk hi ho => ?_, ?_, ?_, W.gp, W.gc.trans hg1.symm, ⟨p + s l * (p' - p), p', ?_, ?_, p1, ?_, by rw [sg]; exact f2⟩, F.1, F.2⟩
  · obtain ⟨i1, i2⟩ := inn k hi
    rw [i2] at ho
    obtain ⟨h1, h2⟩ := W.half k hk i1 ho
    rw [h2, mix_self]; exact ⟨h1, rfl⟩
  · rw [hg2]; linarith [W.gl]
  · rw [hg2]; linarith
  · have := mul_nonneg (hs l).1 (sub_nonneg.2 pp); linarith
  · linarith [mul_nonneg (sub_nonneg.2 (hs l).2) (sub_nonneg.2 pp)]
  · rw [sg, f1, f2, mix_onWay]

/-- **If `l` is sent to the signal point of `g`, then with `l` put there the state is in order**, with the height of `g` as it is. -/
theorem settle (tm : Team (levelled x g R) col e) (hC : Service.InOrder col (levelled x g R) (levelled y g R) R) (hl : Leads x b l) (fg : Foll n (x g).1) (og : Own b (x g).1) (lg : l ≠ g)
    (gl : (x g).2 < R) (gt : (y g).2 ≤ (x g).2) (gp : R - 1 / 4 ≤ (y g).2) (gc : (y g).1 = (x g).1) (yl : y l = signalFor col x b R g) :
    Team (Function.update x l (signalFor col x b R g)) col e ∧
      Service.InOrder col (Function.update x l (signalFor col x b R g)) (Function.update y l (signalFor col x b R g)) R := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = signalFor col x b R g := ⟨_, rfl⟩
  rw [← hZ] at yl ⊢
  have A := Service.inOrder_stop tm hC (s := fun i => if i = l then 1 else 0) (fun i => by split_ifs <;> simp)
  obtain ⟨X, hX⟩ : ∃ X : Fin n → ℝ × ℝ, X = fun j => partWay (levelled x g R j) (levelled y g R j) ((fun i => if i = l then (1 : ℝ) else 0) j) := ⟨_, rfl⟩
  rw [← hX] at A
  have e0 : ∀ p q : ℝ × ℝ, partWay p q 0 = p := fun p q => by unfold partWay; ext <;> simp
  have X2 : X l = Z := by
    rw [hX]; simp only [ite_true]
    rw [levelled_ne lg, levelled_ne lg, yl]
    unfold partWay; ext <;> simp
  have X3 : ∀ j, j ≠ l → X j = levelled x g R j := fun j h => by
    rw [hX]; simp only [ite_eq_right h]; exact e0 _ _
  have X1 : X g = ((x g).1, R) := (X3 g lg.symm).trans levelled_g
  have sX : signalFor col X b R g = Z := by rw [hZ]; unfold signalFor; rw [X1]
  have hl' : Leads X b l := (tm.same_lead A.1).2 ⟨hl.1, by rw [levelled_fst]; exact hl.2⟩
  have Q := order_sent (b := b) (l := l) (g := g) (q := (y g).2) A.1 A.2 hl' (by rw [X1]; exact fg) (by rw [X1]; exact og) (X2.trans sX.symm)
    (by rw [levelled_ne lg, yl, X2]) (by rw [X1]) (by linarith [rowOf_le col R g]) (by linarith)
  have ey : Function.update (levelled y g R) g ((X g).1, (y g).2) = Function.update y l Z := by
    funext j
    by_cases hj : j = g
    · rw [hj, Function.update_self, Function.update_of_ne lg.symm, X1, ← gc]
    rw [Function.update_of_ne hj, levelled_ne hj]
    by_cases hjl : j = l
    · rw [hjl, Function.update_self, yl]
    · rw [Function.update_of_ne hjl]
  rw [ey] at Q
  have dp : 0 < R - (y g).2 := by linarith
  have F := Service.inOrder_stop A.1 Q (s := fun i => if i = g then (R - (x g).2) / (R - (y g).2) else 0) (fun i => by
    by_cases hi : i = g
    · simp only [hi, ite_true]; exact ⟨div_nonneg (by linarith) dp.le, (div_le_one dp).2 (by linarith)⟩
    · simp [hi])
  have ex : (fun j => partWay (X j) (Function.update y l Z j) ((fun i => if i = g then (R - (x g).2) / (R - (y g).2) else (0 : ℝ)) j)) = Function.update x l Z := by
    funext j
    by_cases hj : j = g
    · subst hj
      rw [Function.update_of_ne lg.symm, Function.update_of_ne lg.symm, X1]
      simp only [ite_true]
      refine Prod.ext ?_ ?_
      · show (x j).1 + _ * ((y j).1 - (x j).1) = _; rw [gc]; ring
      · show R + (R - (x j).2) / (R - (y j).2) * ((y j).2 - R) = _
        have : (R - (x j).2) / (R - (y j).2) * (R - (y j).2) = R - (x j).2 := div_mul_cancel₀ _ dp.ne'
        linarith
    simp only [ite_eq_right hj]
    rw [e0]
    by_cases hjl : j = l
    · rw [hjl, Function.update_self, X2]
    · rw [Function.update_of_ne hjl, X3 j hjl, levelled_ne hj]
  rw [ex] at F
  exact F

/-- **One look of a follower while the leaders are on their base columns**, as `SevenLastFalls.look_read`, and more exactly: it stays on its column; it aims beside the row only if a
leader is not at the height of this row; and its new target is the destination or at least `ρ` away. -/
theorem look_exact (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, SevenLastFalls.Views col x i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.1 = (x i).1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧
      (s ≠ 0 → ∃ β p, Leads x β p ∧ (x p).2 ≠ row X (rk (palette col) a)) ∧ (β = 1 ∨ ρ ^ 2 ≤ Service.sqDist (x i) z) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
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
  have needs : ∀ β, Needs n (palette col) W X (x i).1 a β → ∃ β p, Leads x β p ∧ (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) := by
    rintro β ⟨hβ, -, q, hq, q1, -, q3⟩
    have hq' := hq
    rw [hWd] at hq'
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · have q1 : (x i).1 = β := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq'
      have q1 : (x p).1 = β := q1
      have q3 : (x p).2 - (x i).2 ≠ row X (rk (palette col) a) := q3
      refine ⟨β, p, ⟨hβ, by rw [q1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩, fun h => q3 ?_⟩
      rw [h]; unfold row; ring
  have fst : t.1 = (x i).1 → z.1 = (x i).1 := fun h => by
    rw [hz]
    show (x i).1 + β * (t.1 - (x i).1) = _
    rw [h]; ring
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold row; ring
  rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
  · exact .inl (stay ht)
  have hLg : Legit n (palette col) W X := by_contra fun h => hLg ⟨ho, h⟩
  have V : SevenLastFalls.Views col x i a (X + (x i).2) := by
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
  · exact .inr ⟨a, _, V, β, -(1 / 4), b0, b1, fst (by rw [ht]), aim _ (by rw [ht]; ring), fun _ => needs β' hN, hd⟩
  · exact .inr ⟨a, _, V, β, 1 / 4, b0, b1, fst (by rw [ht]), aim _ (by rw [ht]), fun _ => needs β' hN, hd⟩
  · exact .inl (stay ht)
  · exact .inr ⟨a, _, V, β, 0, b0, b1, fst (by rw [ht]), aim _ (by rw [ht, add_zero]), fun h => absurd rfl h, hd⟩

/-- **A lift of `g` with both leaders exactly at home**: `g` stays, or it goes up its column, to `R` or at least `ρ` higher and not above `R`. -/
theorem Home.lift_up (S : Home col x b R g k₀ k₁ l a) {u : Fin n} (h : Team x col e) (ho : ¬ Odd n) (lt : |(x k₁).1 - b| < |(x k₀).1 - b|) (fu : Inner n (x u).1)
    (nu : u ≠ g) (hu : ∀ β, Base n β → β ≠ b → |(x u).1 - β| < |(x g).1 - β| ∧ |(x u).1 - β| < |(x k₀).1 - β|) (hR : ∀ β p, Leads x β p → x p = (β, R))
    (hT : Turn col x g ρ z) : z = x g ∨ (z.1 = (x g).1 ∧ z.2 ≤ R ∧ (z.2 = R ∨ (x g).2 + ρ ≤ z.2)) := by
  rcases look_exact h ho S.fg.foll hT (fun β p hp => by rw [hR β p hp]) with h1 | ⟨c, X, V, β, s, b0, b1, z1, z2, hs, hd⟩
  · exact .inl h1
  obtain ⟨rfl, e0⟩ := S.own_row lt fu nu hu V
  have s0 : s = 0 := by
    by_contra h0
    obtain ⟨β', p, hp, hne⟩ := hs h0
    exact hne (by rw [hR β' p hp, ← e0])
  rw [s0, ← e0, add_zero] at z2
  have g1 := S.gl
  have q := mul_nonneg b0 (sub_pos.2 g1).le
  refine .inr ⟨z1, by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 g1).le], ?_⟩
  rcases hd with hd | hd
  · left; rw [z2, hd]; ring
  · right
    unfold Service.sqDist at hd
    rw [z1, sub_self] at hd
    by_contra hlt
    push Not at hlt
    nlinarith

theorem levelled_update {q : ℝ × ℝ} (h : q.1 = (y g).1) : levelled (Function.update y g q) g R = levelled y g R := by
  unfold levelled; rw [Function.update_self, Function.update_idem, h]

theorem levelled_self (h : (x g).2 = R) : levelled x g R = x := by
  unfold levelled; rw [← h]; exact Function.update_eq_self g x

/-- In `Waits` the target of `g` may be any point of its column from its place down to `R - 1/4`. -/
theorem Waits.retarget {q : ℝ × ℝ} (W : Waits col x y e b R g l) (lg : l ≠ g) (q1 : q.1 = (x g).1) (q2 : q.2 ≤ (x g).2) (q3 : R - 1 / 4 ≤ q.2) :
    Waits col x (Function.update y g q) e b R g l := by
  refine ⟨fun k hk hi ho => by rw [Function.update_of_ne hk]; exact W.half k hk hi ho, W.gl, by rw [Function.update_self]; exact q2, by rw [Function.update_self]; exact q3,
    by rw [Function.update_self]; exact q1, by rw [Function.update_of_ne lg]; exact W.ray, W.tm, ?_⟩
  rw [levelled_update (q1.trans W.gc.symm)]; exact W.ord

/-- In `Waits` with `g` at rest, `g` may rest at any height from `R - 1/4` to below `R`. -/
theorem Waits.put_at {q : ℝ × ℝ} (W : Waits col x y e b R g l) (lg : l ≠ g) (q0 : q.1 = (x g).1) (q1 : R - 1 / 4 ≤ q.2) (q2 : q.2 < R) :
    Waits col (Function.update x g q) (Function.update y g q) e b R g l := by
  have fst : ∀ i, (Function.update x g q i).1 = (x i).1 := fun i => by
    by_cases h : i = g
    · rw [h, Function.update_self, q0]
    · rw [Function.update_of_ne h]
  have sg : signalFor col (Function.update x g q) b R g = signalFor col x b R g := by unfold signalFor; rw [fst]
  refine ⟨fun k hk hi ho => ?_, by rw [Function.update_self]; exact q2, by rw [Function.update_self, Function.update_self], by rw [Function.update_self]; exact q1,
    by rw [Function.update_self, Function.update_self], by rw [sg, Function.update_of_ne lg, Function.update_of_ne lg]; exact W.ray, ?_, ?_⟩
  · rw [fst] at hi ho
    rw [Function.update_of_ne hk, Function.update_of_ne hk]; exact W.half k hk hi ho
  · rw [levelled_update q0]; exact W.tm
  · rw [levelled_update q0, levelled_update (q0.trans W.gc.symm)]; exact W.ord

/-- **An orderly state with `g` strictly between its row and the level**: the leader of `g` holds its signal, and the state stays in order if `g` is put back on the level. -/
theorem order_full {k : Fin n} (h : Team x col e) (hC : Service.InOrder col x y R) (fg : Foll n (x g).1) (g1 : rowOf col R g < (x g).2) (g2 : (x g).2 < R)
    (fk : Foll n (x k).1) (pk : (x k).2 = R) :
    Service.InOrder col (levelled x g R) (levelled y g R) R ∧ ∃ b l, Leads x b l ∧ Own b (x g).1 ∧ x l = signalFor col x b R g ∧ y l = x l := by
  obtain ⟨hO, hN⟩ := hC
  rcases hO with ⟨S, O⟩ | F
  swap
  · exfalso
    have h3 := (abs_le.1 (F.foll k fk).2.1).2
    unfold gap at h3
    linarith [rowOf_le col R k]
  obtain ⟨c1, c2⟩ := S.foll g fg
  obtain ⟨-, -, -, b, l, hl, og, e1, e2⟩ := c2.resolve_left fun h => h.2.elim (fun h => g2.ne h) fun h => g1.ne' h
  have ng : ∀ {β p}, Leads x β p → p ≠ g := fun hp e' => h.not_foll hp (e' ▸ fg)
  have sg : ∀ β f, signalFor col (levelled x g R) β R f = signalFor col x β R f := fun β f => by unfold signalFor; rw [levelled_fst]
  have ld : ∀ {β p}, Leads (levelled x g R) β p → Leads x β p := fun hp => ⟨hp.1, by have := hp.2; rwa [levelled_fst] at this⟩
  have ro : ∀ f, (x f).2 = rowOf col R f → f ≠ g := fun f hf e' => g1.ne' (e' ▸ hf)
  refine ⟨⟨.inl ⟨⟨?_, fun f hf => ?_, fun β p hp => ?_⟩, fun β p hp => ?_⟩, fun β p hp hc hb => ?_⟩, b, l, hl, og, e1, e2⟩
  · obtain ⟨f, f', q1, q2, q3⟩ := S.two
    exact ⟨f, f', by rw [levelled_fst]; exact q1, by rw [levelled_fst]; exact q2, q3⟩
  · rw [levelled_fst] at hf
    by_cases hfg : f = g
    · subst hfg
      rw [levelled_g, levelled_g]
      exact ⟨c1, .inl ⟨by rw [c1], .inl rfl⟩⟩
    rw [levelled_ne hfg, levelled_ne hfg]
    obtain ⟨d1, d2⟩ := S.foll f hf
    refine ⟨d1, d2.imp id fun ⟨q1, q2, q3, β, p, hp, q4, q5, q6⟩ => ⟨q1, q2, q3, β, p, ⟨hp.1, by rw [levelled_fst]; exact hp.2⟩, q4, ?_, ?_⟩⟩
    · rw [levelled_ne (ng hp), sg]; exact q5
    · rw [levelled_ne (ng hp), levelled_ne (ng hp)]; exact q6
  · have hp := ld hp
    obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', ex, ey, h3, h4⟩ := S.lead β p hp
    refine ⟨f, by rw [levelled_fst]; exact hf, by rw [levelled_fst]; exact ho, s, s', s0, s1, s0', s1', by rw [levelled_ne (ng hp), sg]; exact ex, by rw [levelled_ne (ng hp), sg]; exact ey,
      fun hs => ?_, fun hs => ?_⟩
    · by_cases hfg : f = g
      · subst hfg; rw [levelled_g]; exact (g1.trans g2).ne'
      · rw [levelled_ne hfg]; exact h3 hs
    · rw [levelled_ne (ro f (h4 hs))]; exact h4 hs
  · have hp := ld hp
    have key : ∀ z, OrdAt col x β R z → OrdAt col (levelled x g R) β R z := fun z H f hf ho s s0 s1 hz f' hf' ho' hlt => by
      rw [levelled_fst] at hf ho hf' ho'
      rw [levelled_fst, levelled_fst] at hlt
      rw [sg] at hz
      have := H f hf ho s s0 s1 hz f' hf' ho' hlt
      rw [levelled_ne (ro f' this)]; exact this
    rw [levelled_ne (ng hp), levelled_ne (ng hp)]
    exact ⟨key _ (O β p hp).1, key _ (O β p hp).2⟩
  · have hp := ld hp
    rw [levelled_ne (ng hp)]
    rw [levelled_fst] at hb
    exact hN β p hp (fun f hf => hc f (by rw [levelled_fst]; exact hf)) hb

/-- A leader that has arrived at the end of the ray has its target there. -/
theorem ray_at_end {Z p q : ℝ × ℝ} (hZ : Z.1 ≠ b) (h : ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ s' ∧ s' ≤ 1 ∧ p = onWay b R Z s ∧ q = onWay b R Z s') (hp : p = Z) : q = Z := by
  obtain ⟨s, s', -, h1, h2, e1, e2⟩ := h
  have h3 : Z.1 = b + s * (Z.1 - b) := congrArg Prod.fst (hp.symm.trans e1)
  have h4 : (1 - s) * (Z.1 - b) = 0 := by linarith
  have h5 := (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 hZ)
  obtain rfl : s' = 1 := by linarith
  rw [e2, onWay_one]

end view

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f k₀ k₁ u : Fin w.1.n}
  {s t v T N J Q : ℕ} {H R : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ} {a : Fin w.1.m} {Z : ℝ × ℝ}

/-- `Waits` at the time `t` of a run. -/
def WaitsAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  Waits w.1.col (plc r α c t) (tgt r α c t) e b R g l

/-- The places are `Home`, and nobody is called home. -/
theorem home_at (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (p0 : (plc r α c t k₀).2 = R) (p1 : (plc r α c t k₁).2 = R)
    (gl : (plc r α c t g).2 < R) (gp : R - 1 / 4 ≤ (plc r α c t g).2) (hl : plc r α c t l = (b, R)) :
    Home w.1.col (plc r α c t) b R g k₀ k₁ l a ∧ ¬ ∃ H, HomeX (plc r α c t) H := by
  have D := K.O.duo
  refine ⟨⟨D.lead t, M.fg t, M.f0 t, M.f1 t, M.og t, M.o0 t, M.o1 t, M.n0, M.n1, fun h => ?_, fun i hi hf => K.one i hi (D.inner 0 hf), only_two K, K.ne.symm, p0, p1, gl, gp, hl⟩,
    fun ⟨H', hH'⟩ => ?_⟩
  · have := M.lt t
    rw [h] at this; exact lt_irrefl _ this
  · have := (hH'.1 g (M.fg t)).trans ((hH'.1 k₀ (M.f0 t)).symm.trans p0)
    linarith

/-- **In such places no leader has a good view, every follower but `g` stays, and `g` stays too**, or the leaders are on their base columns and the others within `1/4` of `R`. -/
theorem home_looks (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (S : Home w.1.col (plc r α c t) b R g k₀ k₁ l a)
    (hH : ¬ ∃ H, HomeX (plc r α c t) H) (ht : t ≤ T) :
    (∀ β p, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p) ∧
    (∀ i, Inner w.1.n (plc r α c t i).1 → i ≠ g → r.Looks t i → tgt r α c (t + 1) i = plc r α c t i) ∧
    (r.Looks t g → tgt r α c (t + 1) g = plc r α c t g ∨ ((∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b) ∧ |(tgt r α c (t + 1) g).2 - R| ≤ 1 / 4 ∧
      ∀ f, f ≠ g → Inner w.1.n (plc r α c t f).1 → |(plc r α c t f).2 - R| ≤ 1 / 4)) := by
  have O := K.O
  have D := O.duo
  have hW := O.no_wait ht
  by_cases z : 0 < offs b' (plc r α c t l').1
  · exact ⟨fun β p _ => SevenMixed.out_not_snd (D.lead' t) z D.b0' p, fun i hi _ hl => SevenLastMono.out_stay O ht hi (D.look hl).2.2 (D.lead' t) z,
      fun hl => .inl (SevenLastMono.out_stay O ht (M.fg t) (D.look hl).2.2 (D.lead' t) z)⟩
  have tm := team_in D (by rw [S.pl]; exact (offs_base D.b0).le) (not_lt.1 z)
  refine ⟨fun β p hp => S.blind tm hp, fun i hi hg hl => ?_, fun hl => S.climbs tm D.even hW hH (M.lt t) (M.fu t) M.nu (M.away t) (D.look hl).2.2⟩
  by_cases h : i = k₀
  · subst h; exact S.swap.shut tm hW hH hi hg S.n01.symm (D.look hl).2.2
  · exact S.shut tm hW hH hi hg h (D.look hl).2.2

/-- **`l` looks from `(b, R)` while `g` is below `R`**: the start is over in time. -/
theorem home_look_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (r0 : (plc r α c t k₀).2 = R ∧ tgt r α c t k₀ = plc r α c t k₀)
    (r1 : (plc r α c t k₁).2 = R ∧ tgt r α c t k₁ = plc r α c t k₁) (gl : (plc r α c t g).2 < R) (gp : R - 1 / 4 ≤ (plc r α c t g).2) (h0 : plc r α c t l = (b, R))
    (pin : (offs b' (plc r α c t l').1 < 0 ∨ offs b' (tgt r α c t l').1 < 0) → (plc r α c t l').2 ≤ R ∧ (tgt r α c t l').2 ≤ R) (hl : r.Looks t l) (ht : t ≤ T)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) : False := by
  obtain ⟨S, hH⟩ := home_at K M r0.1 r1.1 gl gp h0
  exact base_look_ends K.symm M.n0 M.n1 (M.f0 t) (M.f1 t) (M.o0 t) (M.o1 t) (M.lt t) r0 r1 hl h0 hH ((home_looks K M S hH ht).1 b l (K.O.duo.lead t)) pin ht hE

/-- One event: a look of one robot, or a move of all. -/
theorem event (D : Duo r α c e b b' l l') (t : ℕ) : (∃ i, r.Looks t i ∧ tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) = plc r α c t ∧ ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j) ∨
    ∃ β : Fin w.1.n → ℝ, (∀ i, 0 ≤ β i ∧ β i ≤ 1) ∧ plc r α c (t + 1) = (fun j => partWay (plc r α c t j) (tgt r α c t j) (β j)) ∧ tgt r α c (t + 1) = tgt r α c t := by
  by_cases hL : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hL
    refine .inl ⟨i, hi, (D.look hi).1, (D.look hi).2.1, fun j hj => ?_⟩
    rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
    · exact h
    · exact absurd (SevenNoSink.looks_same hj' hi) hj
  · have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i :=
      fun i => (D.one t i).resolve_right fun h => hL ⟨i, h.1⟩
    choose β b0 b1 e1 e2 using mv
    exact .inr ⟨β, fun i => ⟨b0 i, b1 i⟩, funext e1, funext e2⟩

/-- A look after which the target is the place changes no target. -/
theorem same_tgt {i : Fin w.1.n} (h1 : tgt r α c t i = plc r α c t i) (h2 : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j) (h3 : tgt r α c (t + 1) i = plc r α c t i) :
    tgt r α c (t + 1) = tgt r α c t := by
  funext j
  by_cases hj : j = i
  · rw [hj, h3, h1]
  · exact h2 j hj

/-- The signal point of `g` is not on the base column. -/
theorem sig_ne (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (t : ℕ) : (signalFor w.1.col (plc r α c t) b R g).1 ≠ b := by
  have D := K.O.duo
  exact SevenMixed.sig_off (D.lead t).1 ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) (M.fg t)⟩ (M.og t) (M.fg t).foll (rk_pos (mem_palette _ g)) (rk_le _ _)

/-- **`l` leaves its base with a target short of the signal point of `g`**: the start is over in time, whatever the other half does. -/
theorem short_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u)
    (half : ∀ k, k ≠ g → Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → (plc r α c t k).2 = R ∧ tgt r α c t k = plc r α c t k)
    (gl : (plc r α c t g).2 < R ∧ (tgt r α c t g).2 < R) (gp : R - 1 / 4 ≤ (plc r α c t g).2 ∧ R - 1 / 4 ≤ (tgt r α c t g).2)
    (ray : ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ s' ∧ s' ≤ 1 ∧ plc r α c t l = onWay b R (signalFor w.1.col (plc r α c t) b R g) s ∧ tgt r α c t l = onWay b R (signalFor w.1.col (plc r α c t) b R g) s')
    (h0 : plc r α c t l ≠ (b, R)) (h1 : tgt r α c t l ≠ signalFor w.1.col (plc r α c t) b R g) (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) : False :=
  offRow_ends K M ⟨ray, half, abs_le.2 ⟨by linarith [gp.1], by linarith [gl.1]⟩, abs_le.2 ⟨by linarith [gp.2], by linarith [gl.2]⟩,
    mul_pos_of_neg_of_neg (sub_neg.2 gl.1) (sub_neg.2 gl.2)⟩ (.inr ⟨h0, h1⟩) (epochs_fewer hE (by unfold sunkEpochs; omega))

/-- The followers of a half that rest keep their places in a move. -/
theorem half_move (D : Duo r α c e b b' l l') (half : ∀ k, k ≠ g → Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → (plc r α c t k).2 = R ∧ tgt r α c t k = plc r α c t k)
    {β : Fin w.1.n → ℝ} (e1 : plc r α c (t + 1) = fun j => partWay (plc r α c t j) (tgt r α c t j) (β j)) (e2 : tgt r α c (t + 1) = tgt r α c t) :
    ∀ k, k ≠ g → Inner w.1.n (plc r α c (t + 1) k).1 → Own b (plc r α c (t + 1) k).1 → (plc r α c (t + 1) k).2 = R ∧ tgt r α c (t + 1) k = plc r α c (t + 1) k := by
  intro k hk hi ho
  have hi' := D.inner t hi
  rw [D.column (t + 1) hi'] at ho
  obtain ⟨h1, h2⟩ := half k hk hi' ho
  have h3 : plc r α c (t + 1) k = plc r α c t k := by rw [e1]; show partWay _ _ _ = _; rw [h2, mix_self]
  exact ⟨by rw [h3]; exact h1, by rw [e2, h2, h3]⟩

/-- The places of the other half, while the state is in order but for the height of `g`: a service, and `l'` is on a ray of its half, not above `R` with its target. -/
theorem other_half (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) {y : Fin w.1.n → ℝ × ℝ} (W : Waits w.1.col (plc r α c t) y e b R g l) :
    Serve w.1.col (levelled (plc r α c t) g R) (levelled y g R) R ∧ offs b' (plc r α c t l').1 ≤ 0 ∧ ((plc r α c t l').2 ≤ R ∧ (y l').2 ≤ R) ∧
      ((plc r α c t l').1 = b' → plc r α c t l' = (b', R)) ∧
      ∀ f, f ≠ g → Inner w.1.n (plc r α c t f).1 → Own b' (plc r α c t f).1 → (plc r α c t l').1 = b' → y f = plc r α c t f ∧ ((plc r α c t f).2 = R ∨ (plc r α c t f).2 = rowOf w.1.col R f) := by
  have D := K.O.duo
  have gl' : l' ≠ g := (foll_ne_lead D (M.fg t)).2.symm
  have r0 := W.half k₀ M.n0 (M.f0 t) (M.o0 t)
  have hS : Serve w.1.col (levelled (plc r α c t) g R) (levelled y g R) R := by
    rcases W.ord.1 with h | F
    · exact h.1
    exfalso
    have h3 := (abs_le.1 (F.foll k₀ (by rw [levelled_fst]; exact (M.f0 t).foll)).2.1).2
    unfold gap at h3
    rw [levelled_ne M.n0, r0.1] at h3
    linarith [rowOf_le w.1.col R k₀]
  have hlead : Leads (levelled (plc r α c t) g R) b' l' := ⟨(D.lead' t).1, by rw [levelled_fst]; exact (D.lead' t).2⟩
  obtain ⟨f, hf, ho, q, q', s0, s1, s0', s1', ex, ey, -⟩ := hS.lead b' l' hlead
  have w1 := W.tm.way_facts (col := w.1.col) (Ξ := R) hlead.1 hf ho s0 s1
  have w2 := W.tm.way_facts (col := w.1.col) (Ξ := R) hlead.1 hf ho s0' s1'
  rw [← ex, levelled_ne gl'] at w1
  rw [← ey, levelled_ne gl'] at w2
  refine ⟨hS, not_lt.1 fun h => w1.2.1 (SevenStretch.outside_of_offs D.b0' h), ⟨w1.2.2.1, w2.2.2.1⟩, fun h => ?_, fun f hf hi ho h => ?_⟩
  · rw [w1.2.2.2.2.2.1 h, onWay_zero, levelled_ne gl'] at ex; exact ex
  · have hx0 : (levelled (plc r α c t) g R l').1 = b' := by rw [levelled_fst]; exact h
    have h1 := rest_at_home W.tm hS hlead hx0 (f := f) (by rw [levelled_fst]; exact hi.foll) (by rw [levelled_fst]; exact ho)
    have h2 := level_or_row W.tm hS hlead hx0 (f := f) (by rw [levelled_fst]; exact hi.foll) (by rw [levelled_fst]; exact ho)
    rw [levelled_ne hf, levelled_ne hf] at h1
    rw [levelled_ne hf] at h2
    exact ⟨h1, h2⟩

/-- A move keeps `Waits`, whatever the target of `l'` is, if `l'` does not move or keeps its own target. -/
theorem waits_move (D : Duo r α c e b b' l l') {y : Fin w.1.n → ℝ × ℝ} (W : Waits w.1.col (plc r α c t) y e b R g l) {β : Fin w.1.n → ℝ} (hb : ∀ i, 0 ≤ β i ∧ β i ≤ 1)
    (e1 : plc r α c (t + 1) = fun j => partWay (plc r α c t j) (y j) (β j)) : Waits w.1.col (plc r α c (t + 1)) y e b R g l := by
  have := W.stop hb fun i hi => by
    have h1 : partWay (plc r α c t i) (y i) (β i) = plc r α c (t + 1) i := by rw [e1]
    rw [h1] at hi ⊢
    exact ⟨D.inner t hi, D.column (t + 1) (D.inner t hi)⟩
  rwa [← e1] at this

/-- With `l` sent to the signal point of `g` and off its base, `Waits` is `SevenLastLeft.Sent`. -/
theorem WaitsAt.sent (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (W : WaitsAt r α c b e l g R t) (h0 : plc r α c t l ≠ (b, R))
    (h1 : tgt r α c t l = signalFor w.1.col (plc r α c t) b R g) : Sent r α c b e l g k₀ k₁ R (signalFor w.1.col (plc r α c t) b R g) t := by
  have D := K.O.duo
  obtain ⟨p, p', p0, pp, p1, f1, -⟩ := W.ray
  exact ⟨W.half k₀ M.n0 (M.f0 t) (M.o0 t), W.half k₁ M.n1 (M.f1 t) (M.o1 t), ⟨W.gl, W.gt.trans_lt W.gl⟩, ⟨W.gp.trans W.gt, W.gp⟩,
    ⟨p, lt_of_le_of_ne p0 fun h => h0 (by rw [f1, ← h, onWay_zero]), pp.trans p1, f1⟩, h1,
    settle W.tm W.ord (D.lead t) (M.fg t).foll (M.og t) (foll_ne_lead D (M.fg t)).1.symm W.gl W.gt W.gp W.gc h1⟩

/-! ## `l'` breaks from its base column while `l` is still at home -/

/-- **Both leaders are at home, and `l'` has a target outside**; a follower `f` of its half rests on its row; with the old target of `l'` put back the state is `Waits`. -/
structure HomeOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' f g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  home : plc r α c t l = (b, R)
  home' : plc r α c t l' = (b', R)
  out : 0 < offs b' (tgt r α c t l').1
  rest : tgt r α c t f = plc r α c t f ∧ (plc r α c t f).2 = rowOf w.1.col R f
  wait : Waits w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', R)) e b R g l

/-- **One event then**: the same, or `l` has left for the signal point of `g`, and the state is `SevenLastSent.Leaving`. -/
theorem homeOut_next (I : HomeOut r α c b b' e l l' f g R t) (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (hf : Inner w.1.n (plc r α c t f).1) (fg : f ≠ g)
    (hZ : ∀ t, signalFor w.1.col (plc r α c t) b R g = Z) (ht : t ≤ T) (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) :
    HomeOut r α c b b' e l l' f g R (t + 1) ∨ Leaving r α c b b' e l l' f g k₀ k₁ R Z (t + 1) := by
  have D := K.O.duo
  have ll := leaders_ne D
  have gg := foll_ne_lead D (M.fg t)
  have ne : ∀ {j}, j ≠ l' → Function.update (tgt r α c t) l' (b', R) j = tgt r α c t j := fun h => Function.update_of_ne h _ _
  have half : ∀ k, k ≠ g → Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → (plc r α c t k).2 = R ∧ tgt r α c t k = plc r α c t k := fun k hk hi ho => by
    have := I.wait.half k hk hi ho
    rwa [ne (foll_ne_lead D hi).2] at this
  have r0 := half k₀ M.n0 (M.f0 t) (M.o0 t)
  have r1 := half k₁ M.n1 (M.f1 t) (M.o1 t)
  have W := I.wait
  have gt := W.gt
  have gp := W.gp
  rw [ne gg.2] at gt gp
  rcases event D t with ⟨i, hi, q1, q2, oth⟩ | ⟨β, hb, e1, e2⟩
  · obtain ⟨S, hH⟩ := home_at K M r0.1 r1.1 W.gl (gp.trans gt) I.home
    obtain ⟨-, V2, V3⟩ := home_looks K M S hH ht
    have same : tgt r α c (t + 1) i = plc r α c t i → HomeOut r α c b b' e l l' f g R (t + 1) := fun h => by
      have := same_tgt q1 oth h
      exact ⟨by rw [q2]; exact I.home, by rw [q2]; exact I.home', by rw [this]; exact I.out, by rw [q2, this]; exact I.rest, by rw [q2, this]; exact W⟩
    rcases foll_or_lead D t i with h | rfl | rfl
    · by_cases hg : i = g
      · subst hg
        refine .inl (same ((V3 hi).resolve_right fun ⟨_, _, h3⟩ => ?_))
        have := (abs_le.1 (h3 f fg hf)).1
        rw [I.rest.2] at this
        linarith [rowOf_le w.1.col R f]
      · exact .inl (same (V2 i h hg hi))
    · refine (home_look_ends K M r0 r1 W.gl (gp.trans gt) I.home (fun h => ?_) hi ht hE).elim
      rw [I.home', offs_base D.b0'] at h
      rcases h with h | h
      · exact absurd h (lt_irrefl _)
      · exact absurd h I.out.le.not_gt
    · have := I.out
      rw [q1, I.home', offs_base D.b0'] at this
      exact absurd this (lt_irrefl _)
  have rest : ∀ {k}, tgt r α c t k = plc r α c t k → plc r α c (t + 1) k = plc r α c t k ∧ tgt r α c (t + 1) k = plc r α c t k := fun {k} h => by
    refine ⟨?_, by rw [e2, h]⟩
    rw [e1]; show partWay _ _ _ = _; rw [h, mix_self]
  have hr := rest I.rest.1
  have h0 := rest r0.2
  have zero : ∀ {x : Fin w.1.n → ℝ × ℝ}, x f = plc r α c t f → |gap w.1.col x R f| ≤ 1 / 4 := fun h => by
    unfold gap; rw [h, I.rest.2, sub_self, abs_zero]; norm_num
  have ht' : Heights r α c f g k₀ R (t + 1) := ⟨⟨zero hr.1, zero hr.2⟩, .inl ⟨by rw [h0.1]; exact r0.1, by rw [h0.1, h0.2]⟩⟩
  rcases (hb l').1.eq_or_lt with hz | hz
  swap
  · refine (ht'.ends K M (D.inner (t + 1) hf) fg ⟨?_, by rw [e2]; exact I.out⟩ (epochs_fewer hE (by unfold sunkEpochs; omega))).elim
    rw [e1]
    show 0 < offs b' ((plc r α c t l').1 + β l' * ((tgt r α c t l').1 - (plc r α c t l').1))
    rw [offs_mix D.b0', I.home', offs_base D.b0', zero_add, sub_zero]
    exact mul_pos hz I.out
  have hp' : plc r α c (t + 1) l' = (b', R) := by
    rw [e1, ← I.home']
    show partWay _ _ _ = _
    rw [← hz]; unfold partWay; ext <;> simp
  have W' : Waits w.1.col (plc r α c (t + 1)) (Function.update (tgt r α c t) l' (b', R)) e b R g l := waits_move D W hb (by
    rw [e1]
    funext j
    by_cases hj : j = l'
    · subst hj
      rw [Function.update_self, ← hz, I.home', mix_self]
      unfold partWay; ext <;> simp
    · rw [ne hj])
  rw [← e2] at W'
  have ne' : ∀ {j}, j ≠ l' → Function.update (tgt r α c (t + 1)) l' (b', R) j = tgt r α c (t + 1) j := fun h => Function.update_of_ne h _ _
  have o' : 0 < offs b' (tgt r α c (t + 1) l').1 := by rw [e2]; exact I.out
  by_cases h1 : plc r α c (t + 1) l = (b, R)
  · exact .inl ⟨h1, hp', o', ⟨by rw [hr.1, hr.2], by rw [hr.1]; exact I.rest.2⟩, W'⟩
  have hh := half_move D half e1 e2
  have gt' := W'.gt
  have gp' := W'.gp
  have ray := W'.ray
  have gc := W'.gc
  rw [ne' gg.2] at gt' gp' gc
  rw [ne' ll.symm] at ray
  by_cases h2 : tgt r α c (t + 1) l = signalFor w.1.col (plc r α c (t + 1)) b R g
  swap
  · exact (short_ends K M hh ⟨W'.gl, gt'.trans_lt W'.gl⟩ ⟨gp'.trans gt', gp'⟩ ray h1 h2 hE).elim
  obtain ⟨p, p', p0, pp, p1, f1, -⟩ := ray
  have A := settle W'.tm W'.ord (D.lead _) (M.fg _).foll (M.og _) gg.1.symm W'.gl W'.gt W'.gp W'.gc (by rw [ne' ll.symm]; exact h2)
  rw [hZ] at A f1 h2
  rw [Function.update_comm ll] at A
  exact .inr ⟨hp', o', ht', .inl ⟨hh k₀ M.n0 (M.f0 _) (M.o0 _), hh k₁ M.n1 (M.f1 _) (M.o1 _), ⟨W'.gl, gt'.trans_lt W'.gl⟩, ⟨gp'.trans gt', gp'⟩,
    ⟨p, lt_of_le_of_ne p0 fun h => h1 (by rw [f1, ← h, onWay_zero]), pp.trans p1, f1⟩, h2, A⟩⟩

/-- **`l` at home, a look of `l'` from its base column**: the start is over in time. -/
theorem home_base_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (W : WaitsAt r α c b e l g R t) (h0 : plc r α c t l = (b, R)) (hl : r.Looks t l')
    (hp : (plc r α c t l').1 = b') (ht : t ≤ T) (hE : r.EpochsBetween (1 + sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) : False := by
  have D := K.O.duo
  have ll := leaders_ne D
  have gg := foll_ne_lead D (M.fg t)
  obtain ⟨hS, z, -, hh, hr⟩ := other_half K M W
  have hp' := hh hp
  have r0 := W.half k₀ M.n0 (M.f0 t) (M.o0 t)
  have r1 := W.half k₁ M.n1 (M.f1 t) (M.o1 t)
  obtain ⟨S, hH⟩ := home_at K M r0.1 r1.1 W.gl (W.gp.trans W.gt) h0
  have V1 := (home_looks K M S hH ht).1 b' l' (D.lead' t)
  have tm := team_in D (by rw [h0]; exact (offs_base D.b0).le) z
  obtain ⟨i, j, ig, jg, i1, j1, i2, j2, lt⟩ := K.pair (D.lead' t).1 t
  obtain ⟨p, p', p0, pp, p1, f1, f2⟩ := W.ray
  have low : (tgt r α c t l).2 ≤ R := by
    rw [f2]; exact (tm.way_facts (col := w.1.col) (Ξ := R) (D.lead t).1 (M.fg t).foll (M.og t) (p0.trans pp) p1).2.2.1
  -- a follower of the half of `l'` on its row
  have key : ∀ f, f ≠ g → Inner w.1.n (plc r α c t f).1 → Own b' (plc r α c t f).1 → (plc r α c t f).2 ≠ R → False := by
    intro f fg hf of pf
    obtain ⟨rf, hrow⟩ := hr f fg hf of hp
    have hrow := hrow.resolve_left pf
    have fl := foll_ne_lead D hf
    obtain ⟨q1, q2, q3⟩ := D.look hl
    have oth : ∀ j, j ≠ l' → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
      rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
      · exact h
      · exact absurd (SevenNoSink.looks_same hj' hl) hj
    have a1 : offs b' (plc r α c t l').1 = 0 := by rw [hp']; exact offs_base D.b0'
    have hout : 0 < offs b' (tgt r α c (t + 1) l').1 := by
      have := (SevenLoosePending.out_only D.n5 (D.lead' t) D.b0' D.step_pos q3 (by rw [a1]; norm_num) hH (K.O.no_wait ht) V1 hf
        (by rw [hrow, hp']; linarith [rowOf_le w.1.col R f]) fun β p hq h => by
          exfalso
          rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [h0, offs_base D.b0] at h; norm_num at h
          · rw [a1] at h; norm_num at h).2
      rw [a1, zero_add] at this
      rcases this with h | h
      · rw [h]; norm_num
      · exact D.step_pos.trans_le h
    have back : Function.update (tgt r α c (t + 1)) l' (b', R) = tgt r α c t := by
      funext j
      by_cases hj : j = l'
      · rw [hj, Function.update_self, q1, hp']
      · rw [Function.update_of_ne hj, oth j hj]
    have I' : HomeOut r α c b b' e l l' f g R (t + 1) :=
      ⟨by rw [q2]; exact h0, by rw [q2]; exact hp', hout, by rw [q2, oth f fl.2]; exact ⟨rf, hrow⟩, by rw [q2, back]; exact W⟩
    obtain ⟨v₁, ⟨v₁', E, hv⟩, hE⟩ := epochs_add 1 hE
    have hv : v₁' ≤ v₁ := hv
    have hT := epochs_le hE
    obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l'
    have hZ : ∀ q, signalFor w.1.col (plc r α c q) b R g = signalFor w.1.col (plc r α c t) b R g := fun q => by unfold signalFor; rw [D.column q (M.fg t)]
    have all : ∀ τ, t + 1 ≤ τ → τ ≤ v → HomeOut r α c b b' e l l' f g R τ ∨ Leaving r α c b b' e l l' f g k₀ k₁ R (signalFor w.1.col (plc r α c t) b R g) τ := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => .inl I'
      | succ τ hτ ih =>
        intro h
        rcases ih (by omega) with h1 | h1
        · exact homeOut_next h1 K M (D.inner τ hf) fg hZ (by omega) (epochs_earlier (by omega) hE)
        · refine .inr ((leaving_next h1 K M hZ (D.inner τ hf) (by omega)).resolve_right fun ⟨h3, h4⟩ => ?_)
          exact h4.ends K M (D.inner (τ + 1) hf) fg h3 (epochs_earlier (by omega) (epochs_fewer hE (by unfold sunkEpochs; omega)))
    have : plc r α c v l' = (b', R) := (all v v1 le_rfl).elim (·.home') (·.home)
    rw [v4] at this
    rw [this, offs_base D.b0'] at hout
    exact lt_irrefl _ hout
  by_cases hi : (plc r α c t i).2 = R
  swap
  · exact key i ig i1 i2 hi
  by_cases hj : (plc r α c t j).2 = R
  swap
  · exact key j jg j1 j2 hj
  have E := epochs_fewer (a' := sunkEpochs J N (SevenStartEnds.size δ w.1)) hE (by omega)
  have pin : (offs b (plc r α c t l).1 < 0 ∨ offs b (tgt r α c t l).1 < 0) → (plc r α c t l).2 ≤ R ∧ (tgt r α c t l).2 ≤ R := fun _ => ⟨by rw [h0], low⟩
  exact base_look_ends K jg ig j1 i1 j2 i2 lt ⟨hj, (hr j jg j1 j2 hp).1⟩ ⟨hi, (hr i ig i1 i2 hp).1⟩ hl hp' hH V1 pin ht E

/-! ## From `Begins` -/

/-- **From `Begins`**: in one epoch `g` leaves the row, and if it goes down the state is then in order but for the height of `g` (`Waits`).  The proof is that of
`SevenLastLeft.sent_of_begins`; that theorem states the order only for `l` off its base. -/
theorem waits_of_begins (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (B : Begins r α c g R s) {v : ℕ} (E : r.Epoch s v) (hv : v ≤ T) :
    ∃ τ, s < τ ∧ τ ≤ v ∧ OffRow r α c b l g R τ ∧ ((plc r α c τ g).2 < R → WaitsAt r α c b e l g R τ) := by
  have D := K.O.duo
  have lg : l ≠ g := fun h => M.fg 0 b (D.lead 0).1 (h ▸ (D.lead 0).2)
  -- the first time at which `g` is off the row
  have hex : ∃ τ, s < τ ∧ τ ≤ v ∧ (plc r α c τ g).2 ≠ R := by
    obtain ⟨τ, h1, h2, L⟩ := left_of_begins K M B E hv
    exact ⟨τ, h1, h2, fun h => by
      have := L.side
      rw [h, sub_self, zero_mul] at this; exact lt_irrefl _ this⟩
  obtain ⟨⟨h1, h2, hoff⟩, hmin⟩ := And.intro (Nat.find_spec hex) (fun t (ht : t < Nat.find hex) => Nat.find_min hex ht)
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [ht] at h1 h2 hoff hmin
  have on : ∀ q, s ≤ q → q ≤ t → (plc r α c q g).2 = R := fun q q1 q2 => by
    rcases q1.eq_or_lt with rfl | q1
    · exact B.2.1.1
    by_contra h
    exact hmin q (by omega) ⟨q1, by omega, h⟩
  let P : ℕ → Prop := fun t => (Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R) ∧
    |(tgt r α c t g).2 - R| ≤ 1 / 4 ∧ ∀ k, k ≠ g → Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → (plc r α c t k).2 = R
  have half : ∀ {q}, s ≤ q → q ≤ t → P q → ∀ k, k ≠ g → Inner w.1.n (plc r α c q k).1 → Own b (plc r α c q k).1 → tgt r α c q k = plc r α c q k := by
    rintro q q1 q2 ⟨⟨h1, h2⟩, -⟩ k hk hi ho
    have := (ray_of_order h1 h2 (D.lead q) (M.fg q).foll (M.og q) (on q q1 q2) fun k hk hf ho => M.close q k hk (inner_of h1 hf) ho).2 k hk hi.foll ho
    rwa [Function.update_of_ne hk] at this
  have all : ∀ q, s ≤ q → q ≤ t → P q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨h1, ⟨h2, h3, -⟩, h4, -⟩ := B
      have z : offs b (plc r α c s l).1 = 0 ∧ offs b' (plc r α c s l').1 = 0 := by
        rw [(h4 b l (D.lead s)).1, (h4 b' l' (D.lead' s)).1]
        exact ⟨offs_base D.b0, offs_base D.b0'⟩
      have tm := team_in D z.1.le z.2.le
      have hy : Function.update (tgt r α c s) g (plc r α c s g) = plc r α c s := by
        funext i
        by_cases hi : i = g
        · rw [hi, Function.update_self]
        rw [Function.update_of_ne hi]
        rcases tm.foll_or i with hf | ⟨β, hf⟩
        · exact (h1 i hi (inner_of tm hf)).2
        · exact (h4 β i hf).2
      refine ⟨⟨tm, ?_⟩, h3, fun k hk hi _ => (h1 k hk hi).1⟩
      rw [hy]
      have two : ∃ f f', Foll w.1.n (plc r α c s f).1 ∧ Foll w.1.n (plc r α c s f').1 ∧ w.1.col f ≠ w.1.col f' :=
        ⟨k₀, g, (M.f0 s).foll, (M.fg s).foll, by rw [K.one _ M.n0 (M.f0 0)]; exact K.ne⟩
      have hSv : Serve w.1.col (plc r α c s) (plc r α c s) R := ⟨two, fun f hf => ⟨rfl, .inl ⟨rfl, .inl (by
        by_cases hfg : f = g
        · rw [hfg]; exact h2
        · exact (h1 f hfg (inner_of tm hf)).1)⟩⟩, fun β p hp => by
        obtain ⟨f, hf, hfo, -⟩ := tm.served_ne hp.1 p
        exact ⟨f, hf, hfo, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; exact (h4 β p hp).1, by rw [onWay_zero]; exact (h4 β p hp).1,
          fun hx => absurd hx (lt_irrefl _), fun hx => absurd hx (lt_irrefl _)⟩⟩
      exact ⟨.inl ⟨hSv, fun β p hp => by rw [(h4 β p hp).1]; exact ⟨ordAt_base tm hp.1, ordAt_base tm hp.1⟩⟩, SevenSeenService.serve_notLow tm hSv⟩
    | succ q hq ih =>
      intro hqt
      have Pq := ih (by omega)
      have hh := half hq (by omega) Pq
      have h3 := on q hq (by omega)
      obtain ⟨⟨h1, h2⟩, h4, h5⟩ := Pq
      by_cases hL : ∃ i, r.Looks q i
      · obtain ⟨i, hi⟩ := hL
        obtain ⟨q1, q2, q3⟩ := D.look hi
        by_cases hig : i = g
        · subst hig
          rw [← q1, Function.update_eq_self] at h2
          exact (open_not_order K (by omega) h1 h2).elim
        have oth : ∀ j, j ≠ i → tgt r α c (q + 1) j = tgt r α c q j := fun j hj => by
          rcases D.one q j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
          · exact h
          · exact absurd (SevenNoSink.looks_same hj' hi) hj
        have hk := order_look h1 h2 q3 (by rw [Function.update_of_ne hig]; exact q1)
        refine ⟨⟨by rw [q2]; exact h1, ?_⟩, by rw [oth g (Ne.symm hig)]; exact h4, by rw [q2]; exact h5⟩
        rw [q2]
        convert hk using 1
        funext j
        by_cases hj : j = g
        · rw [hj, Function.update_self, Function.update_of_ne (Ne.symm hig), Function.update_self]
        by_cases hji : j = i
        · rw [hji, Function.update_self, Function.update_of_ne hig]
        · rw [Function.update_of_ne hj, Function.update_of_ne hji, Function.update_of_ne hj, oth j hji]
      have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (q + 1) i = partWay (plc r α c q i) (tgt r α c q i) β ∧ tgt r α c (q + 1) i = tgt r α c q i :=
        fun i => (D.one q i).resolve_right fun h => hL ⟨i, h.1⟩
      choose β b0 b1 e1 e2 using mv
      have eg : plc r α c (q + 1) g = plc r α c q g := Prod.ext (D.column (q + 1) (M.fg q)) ((on (q + 1) (by omega) hqt).trans h3.symm)
      have hk := Service.inOrder_stop h1 h2 (s := fun i => if i = g then 0 else β i) (fun i => by
        by_cases hi : i = g
        · simp [hi]
        · simp only [ite_eq_right hi]; exact ⟨b0 i, b1 i⟩)
      have ex : (fun j => partWay (plc r α c q j) (Function.update (tgt r α c q) g (plc r α c q g) j) ((fun i => if i = g then (0 : ℝ) else β i) j)) = plc r α c (q + 1) := by
        funext j
        by_cases hj : j = g
        · rw [hj, Function.update_self, mix_self, eg]
        · simp only [ite_eq_right hj]; rw [Function.update_of_ne hj, e1]
      rw [ex] at hk
      refine ⟨⟨hk.1, by rw [eg, funext e2]; exact hk.2⟩, by rw [e2]; exact h4, fun k hk' hi ho => ?_⟩
      have hi' := D.inner q hi
      rw [D.column (q + 1) hi'] at ho
      rw [e1, hh k hk' hi' ho, mix_self]
      exact h5 k hk' hi' ho
  -- the event in which `g` leaves the row
  have st : s ≤ t := by omega
  have Pt := all t st le_rfl
  have hh := half st le_rfl Pt
  have h3 := on t st le_rfl
  obtain ⟨⟨t1, t2⟩, h4, h5⟩ := Pt
  rcases event D t with ⟨i, hi, -⟩ | ⟨β, hb, e1, e2⟩
  · exact absurd (by rw [(D.look hi).2.1]; exact h3) hoff
  have kk := half_move D (g := g) (fun k hk hi ho => ⟨h5 k hk hi ho, hh k hk hi ho⟩) e1 e2
  obtain ⟨s₁, s₂, z0, z1, z2, f1, f2⟩ := (ray_of_order t1 t2 (D.lead t) (M.fg t).foll (M.og t) h3 fun k hk hf ho => M.close t k hk (inner_of t1 hf) ho).1
  rw [Function.update_of_ne lg] at f2
  have sg : signalFor w.1.col (plc r α c (t + 1)) b R g = signalFor w.1.col (plc r α c t) b R g := by
    unfold signalFor; rw [D.column (t + 1) (M.fg t)]
  have eh : (plc r α c (t + 1) g).2 - R = β g * ((tgt r α c t g).2 - R) := by
    rw [e1]
    show (plc r α c t g).2 + β g * ((tgt r α c t g).2 - (plc r α c t g).2) - R = _
    rw [h3]; ring
  have hne : β g * ((tgt r α c t g).2 - R) ≠ 0 := by rw [← eh]; exact sub_ne_zero.2 hoff
  obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 hne
  have bg : 0 < β g := lt_of_le_of_ne (hb g).1 (Ne.symm n1)
  have ray : ∃ p p' : ℝ, 0 ≤ p ∧ p ≤ p' ∧ p' ≤ 1 ∧ plc r α c (t + 1) l = onWay b R (signalFor w.1.col (plc r α c (t + 1)) b R g) p ∧
      tgt r α c (t + 1) l = onWay b R (signalFor w.1.col (plc r α c (t + 1)) b R g) p' := by
    refine ⟨s₁ + β l * (s₂ - s₁), s₂, ?_, ?_, z2, ?_, by rw [e2, f2, sg]⟩
    · have := mul_nonneg (hb l).1 (sub_nonneg.2 z1); linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 (hb l).2) (sub_nonneg.2 z1)]
    · rw [sg, e1]; show partWay _ _ _ = _; rw [f1, f2, mix_onWay]
  refine ⟨t + 1, h1, h2, ⟨ray, kk, ?_, by rw [e2]; exact h4, ?_⟩, fun gl => ?_⟩
  · rw [eh, abs_mul, abs_of_nonneg (hb g).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb g).2).trans h4
  · rw [e2, eh, mul_assoc]
    exact mul_pos bg (mul_self_pos.2 n2)
  have gt : (tgt r α c t g).2 < R := by
    by_contra h
    have := mul_nonneg bg.le (sub_nonneg.2 (not_lt.1 h))
    linarith
  have h4' := abs_le.1 h4
  have tc : (tgt r α c t g).1 = (plc r α c t g).1 := by
    have h6 : (plc r α c (t + 1) g).1 = (plc r α c t g).1 + β g * ((tgt r α c t g).1 - (plc r α c t g).1) := by rw [e1]; rfl
    rw [D.column (t + 1) (M.fg t)] at h6
    have h7 : β g * ((tgt r α c t g).1 - (plc r α c t g).1) = 0 := by linarith
    linarith [(mul_eq_zero.1 h7).resolve_left n1]
  have F := Service.inOrder_stop t1 t2 hb
  have col1 : (plc r α c (t + 1) g).1 = (plc r α c t g).1 := D.column (t + 1) (M.fg t)
  have pg : plc r α c t g = ((plc r α c t g).1, R) := Prod.ext rfl h3
  have ey : Function.update (tgt r α c t) g (plc r α c t g) = levelled (tgt r α c (t + 1)) g R := by
    unfold levelled; rw [e2, tc, ← pg]
  have ex : (fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) g (plc r α c t g) j) (β j)) = levelled (plc r α c (t + 1)) g R := by
    funext j
    by_cases hj : j = g
    · subst hj
      rw [Function.update_self, mix_self, levelled_g, col1]; exact pg
    · rw [Function.update_of_ne hj, levelled_ne hj, e1]
  rw [ex, ey] at F
  refine ⟨kk, gl, ?_, by rw [e2]; linarith [h4'.1], by rw [e2, tc, col1], ray, F.1, F.2⟩
  have : (plc r α c (t + 1) g).2 = R + β g * ((tgt r α c t g).2 - R) := by linarith
  rw [e2, this]
  nlinarith [mul_nonneg (sub_nonneg.2 (hb g).2) (sub_pos.2 gt).le]

/-- **`g` is lifted** by its look at `t`: at this time both leaders are exactly at home, `l` with a pending target or not, and every follower but `g` is on `R`; and the new target of `g`
is within `1/4` of `R`. -/
def Lifts (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  r.Looks t g ∧ (plc r α c t l = (b, R) ∧ plc r α c t l' = (b', R)) ∧ (∀ f, f ≠ g → Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 = R) ∧
    tgt r α c (t + 1) g ≠ plc r α c t g ∧ |(tgt r α c (t + 1) g).2 - R| ≤ 1 / 4

/-- A follower is in the half of `l` or in that of `l'`. -/
theorem half_own (D : Duo r α c e b b' l l') (v : ℝ) : Own b v ∨ Own b' v := by
  have hh : b' = -b := by
    rcases (base_even D.even).1 (D.lead 0).1 with h1 | h1 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h2 | h2 <;> first
      | exact absurd (h2.trans h1.symm) D.ne
      | exact absurd (h1.trans h2.symm) D.ne
      | linarith
  unfold Own
  rw [hh]
  rcases le_total 0 (v * b) with h | h
  · exact .inl h
  · exact .inr (by linarith)

/-- **One event while `l` is at home and the state is `Waits`**: `Waits` is kept, or it is a look of a leader, or `g` is lifted. -/
theorem waits_next (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (W : WaitsAt r α c b e l g R t) (h0 : plc r α c t l = (b, R)) (ht : t ≤ T) :
    WaitsAt r α c b e l g R (t + 1) ∨ r.Looks t l ∨ r.Looks t l' ∨ Lifts r α c b b' l l' g R t := by
  have D := K.O.duo
  have r0 := W.half k₀ M.n0 (M.f0 t) (M.o0 t)
  have r1 := W.half k₁ M.n1 (M.f1 t) (M.o1 t)
  rcases event D t with ⟨i, hi, q1, q2, oth⟩ | ⟨β, hb, e1, e2⟩
  swap
  · refine .inl ?_
    have := waits_move D W hb e1
    unfold WaitsAt; rw [e2]; exact this
  obtain ⟨S, hH⟩ := home_at K M r0.1 r1.1 W.gl (W.gp.trans W.gt) h0
  obtain ⟨-, V2, V3⟩ := home_looks K M S hH ht
  have same : tgt r α c (t + 1) i = plc r α c t i → WaitsAt r α c b e l g R (t + 1) := fun h => by
    unfold WaitsAt; rw [q2, same_tgt q1 oth h]; exact W
  rcases foll_or_lead D t i with h | rfl | rfl
  swap
  · exact .inr (.inl hi)
  swap
  · exact .inr (.inr (.inl hi))
  by_cases hg : i = g
  swap
  · exact .inl (same (V2 i h hg hi))
  subst hg
  by_cases hs : tgt r α c (t + 1) i = plc r α c t i
  · exact .inl (same hs)
  obtain ⟨h1, h2, h3⟩ := (V3 hi).resolve_left hs
  obtain ⟨-, -, -, h4, h5⟩ := other_half K M W
  have hp := h1 b' l' (D.lead' t)
  refine .inr (.inr (.inr ⟨hi, ⟨h0, h4 hp⟩, fun f hf hin => ?_, hs, h2⟩))
  rcases half_own D (plc r α c t f).1 with ho | ho
  · exact (W.half f hf hin ho).1
  · refine (h5 f hf hin ho hp).2.resolve_right fun h => ?_
    have := (abs_le.1 (h3 f hf hin)).1
    rw [h] at this
    linarith [rowOf_le w.1.col R f]

/-- **Up to the next look of `l'`**: at some time, with the state still `Waits` and `l` at home, a leader looks or `g` is lifted; or `l` has left its base with the state still `Waits`. -/
theorem waits_run (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (W : WaitsAt r α c b e l g R s) (h0 : plc r α c s l = (b, R)) (sv : s ≤ v) (hv : v ≤ T)
    (hl : r.Looks v l') : (∃ t, s ≤ t ∧ t ≤ v ∧ WaitsAt r α c b e l g R t ∧ plc r α c t l = (b, R) ∧ (r.Looks t l ∨ r.Looks t l' ∨ Lifts r α c b b' l l' g R t)) ∨
      ∃ t, s < t ∧ t ≤ v ∧ WaitsAt r α c b e l g R t ∧ plc r α c t l ≠ (b, R) := by
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2⟩ := hno
  have all : ∀ t, s ≤ t → t ≤ v → WaitsAt r α c b e l g R t ∧ plc r α c t l = (b, R) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨W, h0⟩
    | succ t ht ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨m1, m2, m3⟩ := n1 t ht (by omega) i1 i2
      rcases waits_next K M i1 i2 (by omega) with h1 | h1 | h1 | h1
      · exact ⟨h1, by_contra fun h2 => h2 (n2 (t + 1) (by omega) h h1)⟩
      · exact absurd h1 m1
      · exact absurd h1 m2
      · exact absurd h1 m3
  obtain ⟨i1, i2⟩ := all v sv le_rfl
  exact (n1 v sv le_rfl i1 i2).2.1 hl

/-- **Case B from `Begins`, with case (i)**, `g` in the half of `l`.  The start is over in time, or within two epochs one of three things happens, and `Q` epochs are left after it.
(A) The other leader looks from strictly inside its base in the state `Sent`.  (B) It does so while `l` is still at `(b, R)`, with a target on the ray of `g`.  (C) `g` is lifted by a
look at a time when both leaders are at home and every other follower is on `R`.  In (B) and (C) the state is in order but for the height of `g` (`WaitsAt`). -/
theorem case_one (K : Base8 r α c e b b' l l' g a H N J x₀ T) (og : Own b (x₀ g).1) (C : NextToBase x₀ g) (B : Begins r α c g R s)
    (hQ : 1 + sunkEpochs J N (SevenStartEnds.size δ w.1) ≤ Q) (hE : r.EpochsBetween (1 + (1 + Q)) s T) :
    ∃ k₀ k₁ u t, Nest r α c b g k₀ k₁ u ∧ s < t ∧ t ≤ T ∧ r.EpochsBetween Q (t + 1) T ∧
      ((r.Looks t l' ∧ offs b' (plc r α c t l').1 < 0 ∧ Sent r α c b e l g k₀ k₁ R (signalFor w.1.col (plc r α c t) b R g) t) ∨
        (WaitsAt r α c b e l g R t ∧ plc r α c t l = (b, R) ∧ ((r.Looks t l' ∧ offs b' (plc r α c t l').1 < 0) ∨ Lifts r α c b b' l l' g R t))) := by
  have D := K.O.duo
  obtain ⟨k₀, k₁, u, M⟩ := nest_ex K og C
  obtain ⟨u₁, ⟨u₁', E₁, h₁⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨u₂, ⟨u₂', E₂, h₂⟩, hE⟩ := epochs_add 1 hE
  have h₁ : u₁' ≤ u₁ := h₁
  have h₂ : u₂' ≤ u₂ := h₂
  have m₂ : u₁ ≤ u₂' := E₂.1
  have m₃ := epochs_le hE
  have hS := epochs_fewer hE hQ
  have hS' := epochs_fewer (a' := sunkEpochs J N (SevenStartEnds.size δ w.1)) hS (by omega)
  obtain ⟨τ, a1, a2, L, hW⟩ := waits_of_begins K M B E₁ (by omega)
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E₂ l'
  have gl : (plc r α c τ g).2 < R := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · exact offRow_ends K M L (.inl h) (epochs_earlier (by omega) (epochs_fewer hS (by unfold sunkEpochs; omega)))
    · have := L.side
      rw [← h, sub_self, zero_mul] at this; exact lt_irrefl _ this
  have W := hW gl
  -- after `l` has left its base
  have left : ∀ t, τ ≤ t → t ≤ v → WaitsAt r α c b e l g R t → plc r α c t l ≠ (b, R) →
      ∃ t', t ≤ t' ∧ t' ≤ v ∧ r.Looks t' l' ∧ offs b' (plc r α c t' l').1 < 0 ∧ Sent r α c b e l g k₀ k₁ R (signalFor w.1.col (plc r α c t') b R g) t' := by
    intro t ht hv W h0
    have aim : tgt r α c t l = signalFor w.1.col (plc r α c t) b R g := by
      by_contra h
      exact short_ends K M W.half ⟨W.gl, W.gt.trans_lt W.gl⟩ ⟨W.gp.trans W.gt, W.gp⟩ W.ray h0 h (epochs_earlier (by omega) hS')
    have hZ : ∀ q q', signalFor w.1.col (plc r α c q) b R g = signalFor w.1.col (plc r α c q') b R g := fun q q' => by unfold signalFor; rw [D.column q (M.fg q')]
    obtain ⟨t', t1, t2, t3, I⟩ := sent_look (W.sent K M h0 aim) K M (fun q => hZ q t) hv (by omega) v3
    refine ⟨t', t1, t2, t3, lt_of_le_of_ne (I.views K M (fun q => hZ q t) (by omega)).2.2.2 fun z => ?_, by rw [hZ t' t]; exact I⟩
    exact sent_base_ends I K M (fun q => hZ q t) (by omega) t3 (SevenHaltSix.base_of_offs D.b0' z) (epochs_earlier (by omega) hS')
  have fin : (∃ t', τ ≤ t' ∧ t' ≤ v ∧ r.Looks t' l' ∧ offs b' (plc r α c t' l').1 < 0 ∧ Sent r α c b e l g k₀ k₁ R (signalFor w.1.col (plc r α c t') b R g) t') ∨
      ∃ t, τ ≤ t ∧ t ≤ v ∧ WaitsAt r α c b e l g R t ∧ plc r α c t l = (b, R) ∧ ((r.Looks t l' ∧ offs b' (plc r α c t l').1 < 0) ∨ Lifts r α c b b' l l' g R t) := by
    by_cases h0 : plc r α c τ l = (b, R)
    swap
    · exact .inl (left τ le_rfl (by omega) W h0)
    rcases waits_run K M W h0 (by omega) (by omega) v3 with ⟨t, t1, t2, W', p0, h⟩ | ⟨t, t1, t2, W', p0⟩
    swap
    · obtain ⟨t', q1, q2⟩ := left t t1.le t2 W' p0
      exact .inl ⟨t', by omega, q2⟩
    obtain ⟨-, z, low, -⟩ := other_half K M W'
    rcases h with h | h | h
    · exact (home_look_ends K M (W'.half k₀ M.n0 (M.f0 t) (M.o0 t)) (W'.half k₁ M.n1 (M.f1 t) (M.o1 t)) W'.gl (W'.gp.trans W'.gt) p0 (fun _ => low) h (by omega)
        (epochs_earlier (by omega) hS')).elim
    · refine .inr ⟨t, t1, t2, W', p0, .inl ⟨h, lt_of_le_of_ne z fun z => ?_⟩⟩
      exact home_base_ends K M W' p0 h (SevenHaltSix.base_of_offs D.b0' z) (by omega) (epochs_earlier (by omega) hS)
    · exact .inr ⟨t, t1, t2, W', p0, .inr h⟩
  rcases fin with ⟨t, t1, t2, h⟩ | ⟨t, t1, t2, h⟩
  · exact ⟨k₀, k₁, u, t, M, by omega, by omega, epochs_earlier (by omega) hE, .inl h⟩
  · exact ⟨k₀, k₁, u, t, M, by omega, by omega, epochs_earlier (by omega) hE, .inr h⟩

/-! ## After a lift of `g` -/

/-- **`g` may go up again**: with the present place of `g` in place of its target the state is `Waits`; the target of `g` is on its column, from `R - 1/4` to `R`. -/
structure AfterLift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  up : R - 1 / 4 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ R
  tc : (tgt r α c t g).1 = (plc r α c t g).1
  wait : Waits w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) e b R g l

/-- Every follower but `g` rests on `R`. -/
def RestOnRow (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  ∀ f, f ≠ g → Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 = R ∧ tgt r α c t f = plc r α c t f

/-- `Waits` with a target of `g` that does not go up. -/
theorem AfterLift.waitsAt (I : AfterLift r α c b e l g R t) (lg : l ≠ g) (h : (tgt r α c t g).2 ≤ (plc r α c t g).2) : WaitsAt r α c b e l g R t := by
  have := I.wait.retarget lg I.tc h I.up.1
  rwa [Function.update_idem, Function.update_eq_self] at this

/-- When `g` is lifted, the state is `AfterLift` and `RestOnRow`. -/
theorem WaitsAt.afterLift (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (W : WaitsAt r α c b e l g R t) (L : Lifts r α c b b' l l' g R t) :
    AfterLift r α c b e l g R t ∧ RestOnRow r α c g R t := by
  have D := K.O.duo
  have lg := (foll_ne_lead D (M.fg t)).1.symm
  refine ⟨⟨⟨W.gp, W.gt.trans W.gl.le⟩, W.gc, W.retarget lg rfl le_rfl (W.gp.trans W.gt)⟩, fun f hf hi => ⟨L.2.2.1 f hf hi, ?_⟩⟩
  rcases half_own D (plc r α c t f).1 with ho | ho
  · exact (W.half f hf hi ho).2
  · exact ((other_half K M W).2.2.2.2 f hf hi ho (by rw [L.2.1.2])).1

/-- **A move keeps `AfterLift`**: if `g` came to `R`, the state would be in order. -/
theorem rises_move (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (I : AfterLift r α c b e l g R t) {β : Fin w.1.n → ℝ} (hb : ∀ i, 0 ≤ β i ∧ β i ≤ 1)
    (e1 : plc r α c (t + 1) = fun j => partWay (plc r α c t j) (tgt r α c t j) (β j)) (e2 : tgt r α c (t + 1) = tgt r α c t) (ht : t + 1 ≤ T) :
    AfterLift r α c b e l g R (t + 1) := by
  have D := K.O.duo
  have lg := (foll_ne_lead D (M.fg t)).1.symm
  have hc : (plc r α c (t + 1) g).1 = (plc r α c t g).1 := D.column (t + 1) (M.fg t)
  have W1 := I.wait.stop hb fun i hi => by
    by_cases hig : i = g
    · subst hig
      rw [Function.update_self, mix_self]; exact ⟨M.fg t, rfl⟩
    · rw [Function.update_of_ne hig] at hi ⊢
      have h1 : partWay (plc r α c t i) (tgt r α c t i) (β i) = plc r α c (t + 1) i := by rw [e1]
      rw [h1] at hi ⊢
      exact ⟨D.inner t hi, D.column (t + 1) (D.inner t hi)⟩
  have ex : (fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) g (plc r α c t g) j) (β j)) = Function.update (plc r α c (t + 1)) g (plc r α c t g) := by
    funext j
    by_cases hj : j = g
    · rw [hj, Function.update_self, Function.update_self, mix_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, e1]
  rw [ex] at W1
  have h2 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β g * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
  have gl := I.wait.gl
  have gp := I.wait.gp
  rw [Function.update_self] at gp
  obtain ⟨u1, u2⟩ := I.up
  obtain ⟨b0, b1⟩ := hb g
  have lt : (plc r α c (t + 1) g).2 < R := by
    by_contra hge
    push Not at hge
    have hβ : β g = 1 := by
      by_contra hne
      have := mul_pos (sub_pos.2 (lt_of_le_of_ne b1 hne)) (sub_pos.2 gl)
      nlinarith [mul_nonneg b0 (sub_nonneg.2 u2)]
    rw [hβ] at h2
    have h3 : (tgt r α c t g).2 = R := by linarith
    have h4 : (plc r α c (t + 1) g).2 = R := by linarith
    have o1 := W1.tm
    have o2 := W1.ord
    rw [levelled_update hc.symm, levelled_self h4] at o1 o2
    rw [levelled_update I.tc.symm, levelled_self h3, ← e2] at o2
    exact open_not_order K ht o1 o2
  have ge : R - 1 / 4 ≤ (plc r α c (t + 1) g).2 := by
    rw [h2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 u1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 gp)]
  have W2 := W1.put_at (q := plc r α c (t + 1) g) lg (by rw [Function.update_self]; exact hc) ge lt
  rw [Function.update_idem, Function.update_idem, Function.update_eq_self, ← e2] at W2
  exact ⟨by rw [e2]; exact ⟨u1, u2⟩, by rw [e2, hc]; exact I.tc, W2⟩

/-- With `l` at the signal point of `g`, the state is in order but for a target of `g` that goes up. -/
theorem AfterLift.order (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (I : AfterLift r α c b e l g R t)
    (hz : plc r α c t l = signalFor w.1.col (plc r α c t) b R g) :
    tgt r α c t l = plc r α c t l ∧ Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R := by
  have D := K.O.duo
  have lg := (foll_ne_lead D (M.fg t)).1.symm
  have W := I.wait
  have hy := ray_at_end (sig_ne K M t) W.ray hz
  have A := settle W.tm W.ord (D.lead t) (M.fg t).foll (M.og t) lg W.gl W.gt W.gp W.gc hy
  have hy' : tgt r α c t l = signalFor w.1.col (plc r α c t) b R g := by rwa [Function.update_of_ne lg] at hy
  refine ⟨hy'.trans hz.symm, ?_⟩
  have a1 : Function.update (plc r α c t) l (signalFor w.1.col (plc r α c t) b R g) = plc r α c t := by rw [← hz]; exact Function.update_eq_self _ _
  have a2 : Function.update (Function.update (tgt r α c t) g (plc r α c t g)) l (signalFor w.1.col (plc r α c t) b R g) = Function.update (tgt r α c t) g (plc r α c t g) := by
    rw [← hy]; exact Function.update_eq_self _ _
  rw [a1, a2] at A
  exact A

/-- **`l` has arrived at the signal point of `g` while `g` is on its way up**: at the next look of `g` its old target is gone and the state is in order.  So the start is over within one
epoch, whatever the other half does. -/
theorem arrived_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (I : AfterLift r α c b e l g R t)
    (hz : plc r α c t l = signalFor w.1.col (plc r α c t) b R g) (hE : r.EpochsBetween 1 t T) : False := by
  have D := K.O.duo
  obtain ⟨v, E, hv⟩ := hE
  have hv : v ≤ T := hv
  have lg : l ≠ g := (foll_ne_lead D (M.fg t)).1.symm
  have hZ : ∀ q q', signalFor w.1.col (plc r α c q) b R g = signalFor w.1.col (plc r α c q') b R g := fun q q' => by unfold signalFor; rw [D.column q (M.fg q')]
  have stop : ∀ τ, τ ≤ T → AfterLift r α c b e l g R τ → plc r α c τ l = signalFor w.1.col (plc r α c τ) b R g → ¬ r.Looks τ g := fun τ hτ I hz hg => by
    obtain ⟨-, A1, A2⟩ := I.order K M hz
    rw [← (D.look hg).1, Function.update_eq_self] at A2
    exact open_not_order K hτ A1 A2
  have all : ∀ τ, t ≤ τ → τ ≤ v → AfterLift r α c b e l g R τ ∧ plc r α c τ l = signalFor w.1.col (plc r α c τ) b R g := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨I, hz⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨I, hz⟩ := ih (by omega)
      obtain ⟨hy, A1, A2⟩ := I.order K M hz
      rcases event D τ with ⟨i, hi, q1, q2, oth⟩ | ⟨β, hb, e1, e2⟩
      swap
      · refine ⟨rises_move K M I hb e1 e2 (by omega), ?_⟩
        rw [hZ (τ + 1) τ, ← hz, e1]
        show partWay _ _ _ = _
        rw [hy, mix_self]
      have hig : i ≠ g := fun h => stop τ (by omega) I hz (h ▸ hi)
      have A3 := order_look A1 A2 (D.look hi).2.2 (by rw [Function.update_of_ne hig]; exact q1)
      have ey : Function.update (Function.update (tgt r α c τ) g (plc r α c τ g)) i (tgt r α c (τ + 1) i) = Function.update (tgt r α c (τ + 1)) g (plc r α c τ g) := by
        funext j
        by_cases hj : j = g
        · rw [hj, Function.update_self, Function.update_of_ne (Ne.symm hig), Function.update_self]
        by_cases hji : j = i
        · rw [hji, Function.update_self, Function.update_of_ne hig]
        · rw [Function.update_of_ne hj, Function.update_of_ne hji, Function.update_of_ne hj, oth j hji]
      rw [ey] at A3
      have W := I.wait
      have gp := W.gp
      rw [Function.update_self] at gp
      have low : rowOf w.1.col R g < (plc r α c τ g).2 := by linarith [rowOf_le w.1.col R g]
      obtain ⟨B1, -⟩ := order_full A1 A3 (M.fg τ).foll low W.gl (M.f0 τ).foll (W.half k₀ M.n0 (M.f0 τ) (M.o0 τ)).1
      have sg : signalFor w.1.col (levelled (plc r α c τ) g R) b R g = signalFor w.1.col (plc r α c τ) b R g := by unfold signalFor; rw [levelled_fst]
      obtain ⟨ray, rest⟩ := ray_of_order (g := g) (l := l) (b := b) W.tm B1 ⟨(D.lead τ).1, by rw [levelled_fst]; exact (D.lead τ).2⟩ (by rw [levelled_fst]; exact (M.fg τ).foll)
        (by rw [levelled_fst]; exact M.og τ) (by rw [levelled_g]) (fun k hk hf ho => by
          rw [levelled_fst] at hf ho
          rw [levelled_fst, levelled_fst]; exact M.close τ k hk (inner_of A1 hf) ho)
      rw [sg, levelled_ne lg, levelled_ne lg] at ray
      refine ⟨⟨by rw [oth g (Ne.symm hig)]; exact I.up, by rw [q2, oth g (Ne.symm hig)]; exact I.tc, ?_⟩, by rw [q2]; exact hz⟩
      rw [q2]
      refine ⟨fun k hk hin ho => ⟨(W.half k hk hin ho).1, ?_⟩, W.gl, by rw [Function.update_self], by rw [Function.update_self]; exact gp, by rw [Function.update_self], ray, W.tm, B1⟩
      have := rest k hk (by rw [levelled_fst]; exact hin.foll) (by rw [levelled_fst]; exact ho)
      rwa [levelled_ne hk, levelled_ne hk] at this
  obtain ⟨q, q1, q2, q3⟩ := SevenSeenService.Sys.look_in E g
  obtain ⟨I', hz'⟩ := all q q1 (by omega)
  exact stop q (by omega) I' hz' q3

/-- **`l` strictly on its ray**: the places are `SevenLastLeft.Left`, and `l` is strictly inside. -/
theorem way_left (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) {y : Fin w.1.n → ℝ × ℝ} (W : Waits w.1.col (plc r α c t) y e b R g l)
    (h0 : plc r α c t l ≠ (b, R)) (h1 : plc r α c t l ≠ signalFor w.1.col (plc r α c t) b R g) :
    Left w.1.col (plc r α c t) b R g k₀ k₁ l a ∧ offs b (plc r α c t l).1 < 0 := by
  have D := K.O.duo
  have sg : signalFor w.1.col (levelled (plc r α c t) g R) b R g = signalFor w.1.col (plc r α c t) b R g := by unfold signalFor; rw [levelled_fst]
  obtain ⟨s, s', s0, ss, s1, f1, -⟩ := W.ray
  have hs : s ≠ 0 := fun h => h0 (by rw [f1, h, onWay_zero])
  obtain ⟨-, q2, q3, -, -, q6, q7⟩ := W.tm.way_facts (col := w.1.col) (Ξ := R) (f := g) (D.lead t).1 (by rw [levelled_fst]; exact (M.fg t).foll) (by rw [levelled_fst]; exact M.og t)
    s0 (ss.trans s1)
  rw [sg, ← f1] at q2 q3 q6 q7
  have gp := W.gp.trans W.gt
  refine ⟨⟨D.lead t, M.fg t, M.f0 t, M.f1 t, M.og t, M.o0 t, M.o1 t, M.n0, M.n1, fun h => ?_, fun i hi hf => K.one i hi (D.inner 0 hf), only_two K, K.ne.symm,
    (W.half k₀ M.n0 (M.f0 t) (M.o0 t)).1, (W.half k₁ M.n1 (M.f1 t) (M.o1 t)).1, W.gl.ne, abs_le.2 ⟨by linarith, by linarith [W.gl]⟩, q3,
    fun _ => ⟨lt_of_le_of_ne q3 fun h => hs (q7 h), h1⟩⟩, lt_of_le_of_ne (not_lt.1 fun h => q2 (SevenStretch.outside_of_offs D.b0 h)) fun z => hs (q6 (SevenHaltSix.base_of_offs D.b0 z))⟩
  have := M.lt t
  rw [h] at this; exact lt_irrefl _ this

/-- **The looks while `l` has not arrived**: nobody is called home, no leader has a good view, every follower but `g` stays; and `g` stays too, or it goes up, to `R` or at least one
smallest move higher. -/
theorem rises_looks (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) {y : Fin w.1.n → ℝ × ℝ} (W : Waits w.1.col (plc r α c t) y e b R g l)
    (h1 : plc r α c t l ≠ signalFor w.1.col (plc r α c t) b R g) (ht : t ≤ T) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ (∀ β p, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p) ∧
    (∀ i, Inner w.1.n (plc r α c t i).1 → i ≠ g → r.Looks t i → tgt r α c (t + 1) i = plc r α c t i) ∧
    (r.Looks t g → tgt r α c (t + 1) g = plc r α c t g ∨ ((tgt r α c (t + 1) g).1 = (plc r α c t g).1 ∧ (tgt r α c (t + 1) g).2 ≤ R ∧
      ((tgt r α c (t + 1) g).2 = R ∨ (plc r α c t g).2 + δ / α ≤ (tgt r α c (t + 1) g).2))) := by
  have D := K.O.duo
  have hW := K.O.no_wait ht
  obtain ⟨-, z', -, hh, -⟩ := other_half K M W
  have gp := W.gp.trans W.gt
  by_cases h0 : plc r α c t l = (b, R)
  · obtain ⟨S, hH⟩ := home_at K M (W.half k₀ M.n0 (M.f0 t) (M.o0 t)).1 (W.half k₁ M.n1 (M.f1 t) (M.o1 t)).1 W.gl gp h0
    obtain ⟨V1, V2, V3⟩ := home_looks K M S hH ht
    refine ⟨hH, V1, V2, fun hl => ?_⟩
    rcases V3 hl with h | ⟨h, -⟩
    · exact .inl h
    have tm := team_in D (by rw [h0]; exact (offs_base D.b0).le) z'
    refine S.lift_up tm D.even (M.lt t) (M.fu t) M.nu (M.away t) (fun β p hp => ?_) (D.look hl).2.2
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0
    · exact hh (h _ _ hp)
  · obtain ⟨S, z⟩ := way_left K M W h0 h1
    have tm := team_in D z.le z'
    have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H', hH'⟩ => by
      have := (hH'.1 g (M.fg t)).trans ((hH'.1 k₀ (M.f0 t)).symm.trans S.p0)
      linarith [W.gl]
    refine ⟨hH, fun β p hp => S.blind tm hp, fun i hi hg hl => ?_, fun hl => .inl (S.still tm hW hH (M.lt t) (M.fu t) M.nu (M.away t) (D.look hl).2.2)⟩
    have hT := (D.look hl).2.2
    by_cases i0 : i = k₀
    · subst i0; exact S.keeps tm D.even hW hH hT
    by_cases i1 : i = k₁
    · subst i1; exact S.swap.keeps tm D.even hW hH hT
    · exact S.shut tm hW hH hi hg i0 i1 hT

/-- **What one event does to the target of `g`**: it is kept and `g` is not lifted, or `g`, at rest below `R`, gets a new one: `R`, or at least one smallest move higher. -/
def LiftGains (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  (tgt r α c (t + 1) g = tgt r α c t g ∧ ¬ Lifts r α c b b' l l' g R t) ∨
    ((tgt r α c t g).2 < R ∧ ((tgt r α c (t + 1) g).2 = R ∨ (tgt r α c t g).2 + δ / α ≤ (tgt r α c (t + 1) g).2))

/-- **One event after a lift**, `l` not arrived: the state is kept, or `l'` looks, or `l` looks from strictly inside its base while `g` is on its way to exactly `R`. -/
theorem rises_next (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (I : AfterLift r α c b e l g R t) (F : RestOnRow r α c g R t)
    (h1 : plc r α c t l ≠ signalFor w.1.col (plc r α c t) b R g) (ht : t + 1 ≤ T) (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) :
    (AfterLift r α c b e l g R (t + 1) ∧ RestOnRow r α c g R (t + 1) ∧ LiftGains r α c b b' l l' g R t) ∨ r.Looks t l' ∨
      (r.Looks t l ∧ offs b (plc r α c t l).1 < 0 ∧ (plc r α c t g).2 < (tgt r α c t g).2 ∧ (tgt r α c t g).2 = R) := by
  have D := K.O.duo
  have gg := foll_ne_lead D (M.fg t)
  have W := I.wait
  have gp := W.gp
  rw [Function.update_self] at gp
  rcases event D t with ⟨i, hi, q1, q2, oth⟩ | ⟨β, hb, e1, e2⟩
  swap
  · refine .inl ⟨rises_move K M I hb e1 e2 ht, fun f hf hin => ?_, .inl ⟨by rw [e2], fun L => ?_⟩⟩
    · obtain ⟨p1, p2⟩ := F f hf (D.inner t hin)
      have h3 : plc r α c (t + 1) f = plc r α c t f := by rw [e1]; show partWay _ _ _ = _; rw [p2, mix_self]
      exact ⟨by rw [h3]; exact p1, by rw [e2, h3]; exact p2⟩
    · exact L.2.2.2.1 (by rw [e2]; exact (D.look L.1).1)
  obtain ⟨-, -, V2, V3⟩ := rises_looks K M W h1 (by omega)
  have same : tgt r α c (t + 1) i = plc r α c t i → AfterLift r α c b e l g R (t + 1) ∧ RestOnRow r α c g R (t + 1) ∧ LiftGains r α c b b' l l' g R t := fun h => by
    have e2 := same_tgt q1 oth h
    refine ⟨⟨by rw [e2]; exact I.up, by rw [e2, q2]; exact I.tc, by rw [e2, q2]; exact W⟩, fun f hf hin => ?_, .inl ⟨by rw [e2], fun L => ?_⟩⟩
    · rw [q2] at hin ⊢; rw [e2]; exact F f hf hin
    · exact L.2.2.2.1 (by rw [e2]; exact (D.look L.1).1)
  rcases foll_or_lead D t i with h | rfl | rfl
  · by_cases hg : i = g
    swap
    · exact .inl (same (V2 i h hg hi))
    subst hg
    rcases V3 hi with h | ⟨c1, c2, c3⟩
    · exact .inl (same h)
    refine .inl ⟨⟨⟨?_, c2⟩, by rw [q2]; exact c1, ?_⟩, fun f hf hin => ?_, .inr (by rw [q1]; exact ⟨W.gl, c3⟩)⟩
    · rcases c3 with h | h
      · rw [h]; linarith
      · linarith [D.step_pos]
    · have ey : Function.update (tgt r α c (t + 1)) i (plc r α c t i) = Function.update (tgt r α c t) i (plc r α c t i) := by
        funext j
        by_cases hj : j = i
        · rw [hj, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne hj, oth j hj]
      rw [q2, ey]; exact W
    · rw [q2] at hin ⊢; rw [oth f hf]; exact F f hf hin
  · obtain ⟨-, -, low, -⟩ := other_half K M W
    rw [Function.update_of_ne gg.2.symm] at low
    have r0 := F k₀ M.n0 (M.f0 t)
    have r1 := F k₁ M.n1 (M.f1 t)
    by_cases h0 : plc r α c t i = (b, R)
    · exact (home_look_ends K M r0 r1 W.gl gp h0 (fun _ => low) hi (by omega) hE).elim
    have ray := W.ray
    rw [Function.update_of_ne gg.1.symm] at ray
    have hR : (tgt r α c t g).2 = R := by
      by_contra hne
      exact short_ends K M (fun k hk hin _ => F k hk hin) ⟨W.gl, lt_of_le_of_ne I.up.2 hne⟩ ⟨gp, I.up.1⟩ ray h0 (by rw [q1]; exact h1) (epochs_earlier (by omega) hE)
    exact .inr (.inr ⟨hi, (way_left K M W h0 h1).2, by rw [hR]; exact W.gl, hR⟩)
  · exact .inr (.inl hi)

/-- The number of lifts of `g` from the time `s` on and before `t`. -/
def liftCount (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (R : ℝ) (s t : ℕ) : ℕ := Nat.count (fun q => s ≤ q ∧ Lifts r α c b b' l l' g R q) t

theorem liftCount_self : liftCount r α c b b' l l' g R s s = 0 := by
  have : ∀ k ≤ s, liftCount r α c b b' l l' g R s k = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => Nat.count_zero _
    | succ k ih =>
      intro h
      unfold liftCount at ih ⊢
      rw [Nat.count_succ, ih (by omega), ite_eq_right fun h' => by omega]
  exact this s le_rfl

/-- The lifts are paid by the height of the target of `g`, but for the last one. -/
def LiftPaid (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (R : ℝ) (s t : ℕ) : Prop :=
  liftCount r α c b b' l l' g R s t * (δ / α) ≤ (tgt r α c t g).2 - (R - 1 / 4) ∨ ((tgt r α c t g).2 = R ∧ liftCount r α c b b' l l' g R s t * (δ / α) ≤ 1 / 4 + δ / α)

theorem LiftPaid.next (hρ : 0 < δ / α) (P : LiftPaid r α c b b' l l' g R s t) (G : LiftGains r α c b b' l l' g R t) : LiftPaid r α c b b' l l' g R s (t + 1) := by
  unfold LiftPaid at P ⊢
  rcases G with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : liftCount r α c b b' l l' g R s (t + 1) = liftCount r α c b b' l l' g R s t := by
      unfold liftCount; rw [Nat.count_succ, ite_eq_right fun h => h2 h.2]; rfl
    rw [this, h1]; exact P
  have P := P.resolve_right fun h => h1.ne h.1
  have : (liftCount r α c b b' l l' g R s (t + 1) : ℝ) ≤ liftCount r α c b b' l l' g R s t + 1 := by
    unfold liftCount; rw [Nat.count_succ]; push_cast
    split_ifs <;> norm_num
  have := mul_le_mul_of_nonneg_right this hρ.le
  rw [add_mul, one_mul] at this
  rcases h2 with h | h
  · exact .inr ⟨h, by linarith⟩
  · exact .inl (by linarith)

/-- **From a lift of `g` to the next look of `l'`.**  At a look of `l'`, or at a look of `l` from strictly inside while `g` is on its way to exactly `R`, the state is still `AfterLift`, and
`g` has been lifted at most `1 + α / (4 δ)` times. -/
theorem rises_run (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (I : AfterLift r α c b e l g R s) (F : RestOnRow r α c g R s) (sv : s ≤ v) (hl : r.Looks v l')
    (hE : r.EpochsBetween (1 + sunkEpochs J N (SevenStartEnds.size δ w.1)) (v + 1) T) :
    ∃ t, s ≤ t ∧ t ≤ v ∧ AfterLift r α c b e l g R t ∧ RestOnRow r α c g R t ∧ plc r α c t l ≠ signalFor w.1.col (plc r α c t) b R g ∧
      liftCount r α c b b' l l' g R s t * (δ / α) ≤ 1 / 4 + δ / α ∧
      (r.Looks t l' ∨ (r.Looks t l ∧ offs b (plc r α c t l).1 < 0 ∧ (plc r α c t g).2 < (tgt r α c t g).2 ∧ (tgt r α c t g).2 = R)) := by
  have hρ := K.O.duo.step_pos
  have hT := epochs_le hE
  have E1 := epochs_fewer (a' := 1) hE (by omega)
  have E2 := epochs_fewer (a' := sunkEpochs J N (SevenStartEnds.size δ w.1)) hE (by omega)
  have aw : ∀ {t}, t ≤ v → AfterLift r α c b e l g R t → plc r α c t l ≠ signalFor w.1.col (plc r α c t) b R g := fun h I hz => arrived_ends K M I hz (epochs_earlier (by omega) E1)
  have few : ∀ {t}, AfterLift r α c b e l g R t → LiftPaid r α c b b' l l' g R s t → liftCount r α c b b' l l' g R s t * (δ / α) ≤ 1 / 4 + δ / α := fun I P =>
    P.elim (fun h => by linarith [I.up.2]) (·.2)
  by_contra hno
  push Not at hno
  have all : ∀ t, s ≤ t → t ≤ v → AfterLift r α c b e l g R t ∧ RestOnRow r α c g R t ∧ LiftPaid r α c b b' l l' g R s t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      refine fun _ => ⟨I, F, .inl ?_⟩
      rw [liftCount_self, Nat.cast_zero, zero_mul]; linarith [I.up.1]
    | succ t ht ih =>
      intro h
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have h1 := aw (by omega) i1
      obtain ⟨m1, m2⟩ := hno t ht (by omega) i1 i2 h1 (few i1 i3)
      rcases rises_next K M i1 i2 h1 (by omega) (epochs_earlier (by omega) E2) with ⟨j1, j2, j3⟩ | h2 | ⟨h2, h3, h4, h5⟩
      · exact ⟨j1, j2, i3.next hρ j3⟩
      · exact absurd h2 m1
      · exact absurd h5 (m2 h2 h3 h4)
  obtain ⟨i1, i2, i3⟩ := all v sv le_rfl
  exact (hno v sv le_rfl i1 i2 (aw le_rfl i1) (few i1 i3)).1 hl

/-- **`l'` looks from its base column after a lift**: the start is over in time. -/
theorem rises_base_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (I : AfterLift r α c b e l g R t) (F : RestOnRow r α c g R t)
    (h1 : plc r α c t l ≠ signalFor w.1.col (plc r α c t) b R g) (hl : r.Looks t l') (hp : (plc r α c t l').1 = b') (ht : t ≤ T)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) : False := by
  have D := K.O.duo
  have gg := foll_ne_lead D (M.fg t)
  have W := I.wait
  have sg : signalFor w.1.col (levelled (plc r α c t) g R) b R g = signalFor w.1.col (plc r α c t) b R g := by unfold signalFor; rw [levelled_fst]
  obtain ⟨-, -, -, hh, -⟩ := other_half K M W
  obtain ⟨hH, V1, -, -⟩ := rises_looks K M W h1 ht
  obtain ⟨p, p', p0, pp, p1, f1, f2⟩ := W.ray
  rw [Function.update_of_ne gg.1.symm] at f2
  have low : ∀ q, 0 ≤ q → q ≤ 1 → (onWay b R (signalFor w.1.col (plc r α c t) b R g) q).2 ≤ R := fun q q0 q1 => by
    have := (W.tm.way_facts (col := w.1.col) (Ξ := R) (f := g) (D.lead t).1 (by rw [levelled_fst]; exact (M.fg t).foll) (by rw [levelled_fst]; exact M.og t) q0 q1).2.2.1
    rwa [sg] at this
  obtain ⟨i, j, ig, jg, i1, j1, i2, j2, lt⟩ := K.pair (D.lead' t).1 t
  exact base_look_ends K jg ig j1 i1 j2 i2 lt (F j jg j1) (F i ig i1) hl (hh hp) hH (V1 b' l' (D.lead' t))
    (fun _ => ⟨by rw [f1]; exact low p p0 (pp.trans p1), by rw [f2]; exact low p' (p0.trans pp) p1⟩) ht hE

/-- **What is left after a lift of `g`**: a leader looks from strictly inside its base while `g` is still on its way up.  It is `l'`, or it is `l`, and then `g` goes to exactly `R`.
All other followers rest on `R`, and with the present place of `g` in place of its target the state is `Waits`. -/
def Climbing (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' g : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  AfterLift r α c b e l g R t ∧ RestOnRow r α c g R t ∧ (plc r α c t g).2 < (tgt r α c t g).2 ∧
    ((r.Looks t l' ∧ offs b' (plc r α c t l').1 < 0) ∨ (r.Looks t l ∧ offs b (plc r α c t l).1 < 0 ∧ (tgt r α c t g).2 = R))

/-- **Case (C), `g` is lifted**: the start is over in time, or within one epoch a leader looks from strictly inside its base: in (A), in (B), or while `g` is still on its way up
(`Climbing`).  Up to then `g` is lifted at most `1 + α / (4 δ)` times, the first lift included. -/
theorem lift_ends (K : Base8 r α c e b b' l l' g a H N J x₀ T) (M : Nest r α c b g k₀ k₁ u) (W : WaitsAt r α c b e l g R s) (L : Lifts r α c b b' l l' g R s)
    (hQ : 1 + sunkEpochs J N (SevenStartEnds.size δ w.1) ≤ Q) (hE : r.EpochsBetween (1 + Q) (s + 1) T) :
    ∃ t, s < t ∧ t ≤ T ∧ r.EpochsBetween Q (t + 1) T ∧ liftCount r α c b b' l l' g R s t * (δ / α) ≤ 1 / 4 + δ / α ∧
      ((r.Looks t l' ∧ offs b' (plc r α c t l').1 < 0 ∧ Sent r α c b e l g k₀ k₁ R (signalFor w.1.col (plc r α c t) b R g) t) ∨
        (WaitsAt r α c b e l g R t ∧ plc r α c t l = (b, R) ∧ r.Looks t l' ∧ offs b' (plc r α c t l').1 < 0) ∨ Climbing r α c b b' e l l' g R t) := by
  have D := K.O.duo
  have gg := foll_ne_lead D (M.fg s)
  obtain ⟨u₁, ⟨u₁', E, h₁⟩, hE⟩ := epochs_add 1 hE
  have h₁ : u₁' ≤ u₁ := h₁
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨I, F⟩ := W.afterLift K M L
  have hS := epochs_fewer hE hQ
  obtain ⟨t, t1, t2, I, F, hz, few, h⟩ := rises_run K M I F (by omega) v3 (epochs_earlier (by omega) hS)
  have hT := epochs_le hE
  have E2 := epochs_fewer (a' := sunkEpochs J N (SevenStartEnds.size δ w.1)) hS (by omega)
  have ne : s ≠ t := by
    rintro rfl
    rcases h with h | h
    · exact gg.2 (SevenNoSink.looks_same L.1 h)
    · exact gg.1 (SevenNoSink.looks_same L.1 h.1)
  refine ⟨t, by omega, by omega, epochs_earlier (by omega) hE, few, ?_⟩
  rcases h with h | ⟨h, h2, h3, h4⟩
  swap
  · exact .inr (.inr ⟨I, F, h3, .inr ⟨h, h2, h4⟩⟩)
  have hin : offs b' (plc r α c t l').1 < 0 := lt_of_le_of_ne (other_half K M I.wait).2.1 fun z =>
    rises_base_ends K M I F hz h (SevenHaltSix.base_of_offs D.b0' z) (by omega) (epochs_earlier (by omega) E2)
  rcases lt_or_ge (plc r α c t g).2 (tgt r α c t g).2 with hg | hg
  · exact .inr (.inr ⟨I, F, hg, .inl ⟨h, hin⟩⟩)
  have W' := I.waitsAt gg.1.symm hg
  by_cases h0 : plc r α c t l = (b, R)
  · exact .inr (.inl ⟨W', h0, h, hin⟩)
  refine .inl ⟨h, hin, W'.sent K M h0 ?_⟩
  by_contra ha
  exact short_ends K M W'.half ⟨W'.gl, W'.gt.trans_lt W'.gl⟩ ⟨W'.gp.trans W'.gt, W'.gp⟩ W'.ray h0 ha (epochs_earlier (by omega) E2)

/-- **Case B from `Begins`, with case (i) and the lifts**, `g` in the half of `l`: the start is over in time, or within three epochs a leader looks from strictly inside its base, with `Q`
epochs left after it: `l'` in (A) or in (B), or one of the two leaders while `g` is on its way up again (`Climbing`). -/
theorem case_one_inside (K : Base8 r α c e b b' l l' g a H N J x₀ T) (og : Own b (x₀ g).1) (C : NextToBase x₀ g) (B : Begins r α c g R s)
    (hQ : 1 + sunkEpochs J N (SevenStartEnds.size δ w.1) ≤ Q) (hE : r.EpochsBetween (1 + (1 + (1 + Q))) s T) :
    ∃ k₀ k₁ u t, Nest r α c b g k₀ k₁ u ∧ s < t ∧ t ≤ T ∧ r.EpochsBetween Q (t + 1) T ∧
      ((r.Looks t l' ∧ offs b' (plc r α c t l').1 < 0 ∧ Sent r α c b e l g k₀ k₁ R (signalFor w.1.col (plc r α c t) b R g) t) ∨
        (WaitsAt r α c b e l g R t ∧ plc r α c t l = (b, R) ∧ r.Looks t l' ∧ offs b' (plc r α c t l').1 < 0) ∨ Climbing r α c b b' e l l' g R t) := by
  obtain ⟨k₀, k₁, u, t, M, t1, t2, E, h⟩ := case_one K og C B (Q := 1 + Q) (by omega) hE
  have E' := epochs_fewer (a' := Q) E (by omega)
  rcases h with h | ⟨W, h0, ⟨h1, h2⟩ | L⟩
  · exact ⟨k₀, k₁, u, t, M, t1, t2, E', .inl h⟩
  · exact ⟨k₀, k₁, u, t, M, t1, t2, E', .inr (.inl ⟨W, h0, h1, h2⟩)⟩
  · obtain ⟨t', q1, q2, q3, -, q4⟩ := lift_ends K M W L hQ E
    exact ⟨k₀, k₁, u, t', M, by omega, q2, q3, q4⟩

end SevenLastCaseOne
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
