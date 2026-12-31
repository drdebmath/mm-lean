module

public import MobilityMatters.Survey.Separation.Async.SevenLastSix

@[expose] public section

/-!
# Even teams, `n ≥ 6`: after `g` has left the row, the start is over in time if `g` is above it, or if its leader cannot call it

Hub task 7649, after 7645 (`SevenLastSix.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without
memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This does not close the task**: its
item (1) is proved in full, item (2) only in part, and item (3), the end of every start for `n = 6`, is OPEN.

The state is `SevenLastHeld.OffRow`: all followers but `g` have the colour `a`; `g`, next to its base `b`, has just left the row `R` with its old target, at most `1/4` off; the leader `l` of its
half was at `(b, R)` or on the ray to the signal point of `g`.  For `n = 6` the half of `g` has one other follower, `k`; the files for `n ≥ 8` use two (`SevenLastHeld.Nest`).

## What replaces the second follower

The order inside the half (`no_far_call`).  In a service a leader may stand at the signal point of `k` only if the nearer follower `g` is exactly on its row (`Reach`), whatever colours the
robots are taken for.  Here `g` is near the level and not on its row, so `l` calls nobody but `g`.  In a final phase a follower off its row must be the closest one of its colour to the base of
the leader that it calls; `g` is closer to `b` than `k`, and `k` is closer to the other base.

* **`g` above `R`** (item (1)).  A level above `R` that `k` could fit needs `l` above `R`; the level `R` does not fit `g`; and if `g` and `k` are taken for one colour, the one off its row calls
  the wrong way.  So no robot has a good view (`High`), nothing is needed about colours or the other half, and every event keeps this (`Aloft.next`).
* **`g` below `R`, `l` off `(b, R)` and not sent to the signal point of `g`** (part of item (2)).  The only service has the level `R` with `l` exactly at that signal point, and `l` never gets
  there.  The final phases are excluded by the colours, by the height of `l` and by a follower `f` of the other half (`Dip`) that rests on `R` or on its row; it exists because the service was
  in order before `g` left (`order_of_begins6`, `other_rests`).

In both cases `l` never has a good view again, and the start is over within `J + (N + 2) + 1` epochs (`blind_ends`).

## Status

Common to the statements over time: `K : Base6` (`SevenLastSix`: an open run `Opn` of an even team up to `T`, `6 ≤ n`, `Low`, the sizes `hN`, `hJ` of `N`, `J`, the colours of the leaders among the
followers, the team and cells `x₀`, `g` a follower and the only one whose colour is not `a`) and `M : Nook` (columns: `g` is the nearest follower of its half, `k` another one).  A conclusion
`False` means that the start is over by `T`.  "Order" is the state just before `g` leaves `R`: the places at `t` with the old target of `g` left out are a service in order under `R`, `g` is at `R`
with its target within `1/4`, and the other followers of its half are at `R`.

| Statement | Hypotheses | Status |
|---|---|---|
| `no_far_call` | `Team`; `5 ≤ n`; colours of the palette; `l` leads; `g`, `k` followers of its half, `g` nearer and not on its row under `X`; `l` reaches `X`; `k` is called under `X` | PROVED here, one view |
| `High.no_service`, `High.no_final`, `High.blind`, `High.keeps` | `High`; `5 ≤ n` (not for `no_final`); colours of the palette (first two); no `WaitX`, no `HomeX`, a look of a follower (last one) | PROVED here, one view |
| `Dip.no_service`, `Dip.no_final`, `Dip.blind`, `Dip.keeps` | `Dip`; the same; the robot that looks knows the colours of the other followers (first two) | PROVED here, one view |
| `blind_ends` | `K`, `M`; from `s` to `T`: `k` at the height `R`, no `HomeX`, no good view of `l`; `J + (N + 2) + 1` epochs | PROVED here, over time; a tool, its hypothesis on the stretch is discharged below |
| `nook_far` | `Duo`, `M`, a base other than `b` | PROVED here, columns |
| `Aloft.high`, `Aloft.views`, `Aloft.next` | `Aloft`, `M`; `Duo` and `Team` (`high`), or `Opn` and `t ≤ T` | PROVED here, one state or event |
| `Aloft.ends` | `Aloft` at `s`, `K`, `M`; `J + (N + 2) + 1` epochs | PROVED here, over time |
| `offRow_above_ends` (**item (1)**) | `K`, `M`, `OffRow` at `t`, `g` above `R` at `t`; `J + (N + 2) + 1` epochs | PROVED here, over time, every even `n ≥ 6`; **no hypothesis on the stretch** |
| `order_of_begins6` | `K`, `M`, `Begins` at `s`, one epoch | PROVED here, over time |
| `offRow_of_order` | `K`, `M`, Order at `t`, `g` off `R` at `t + 1` | PROVED here, one event |
| `other_rests` | `K`, `M`, Order at `t` (only the service in order and `g` at `R`) | PROVED here, one state |
| `inside_sig`, `two_only` | `K`, and `M` for the first | PROVED here |
| `Dipped.dip`, `Dipped.views`, `Dipped.next` | `Dipped`, `K`, `M`; `f ≠ g` a follower of the other half; the signal point of `g` is more than `o` inside; `Team` (`dip`), `t ≤ T` (the others), `0 ≤ o` (`next`) | PROVED here, one state or event |
| `left_ends6` | `K`, `M`, Order at `t`, `g` off `R` at `t + 1`; `g` above `R`, or `l` neither at `(b, R)` nor sent to the signal point of `g`; `J + (N + 2) + 1` epochs | PROVED here, over time; **no hypothesis on the stretch** |
| `below_of_half` | `K`, `g` in the half of `b`, `NextToBase`, `Begins` at `s`; `J + (N + 2) + 2` epochs | PROVED here, over time |
| `over_or_below_of_restStep6` | the hypotheses of `SevenLastSix.over_or_begins_of_restStep6`: `Duo`, `6 ≤ n`, frame, `Low`, `hN`, `hJ`; all rest, leaders at home, `LastStep` at `t`; epochs | PROVED here, over time: over, or `g` is BELOW the row and its leader is at `(β, R)` or sent to the signal point of `g` |
| Item (2), `g` below `R`, `l` still at `(b, R)` | | OPEN |
| Item (2), `g` below `R`, `l` off its base and sent to the signal point of `g`, in all cases of the other leader (it looks from its base, from strictly inside, or not before `l` arrives) | | OPEN for `n = 6` |
| Item (3): from a last step at rest, `n = 6`, without `TwoBeside`, the start is over in a number of epochs that depends only on the parameters; or an admitted fair run that is never over | | OPEN; neither is proved here |

**For a successor.**  Start from `SevenLastSix.over_or_begins_of_restStep6`, not from `over_or_below_of_restStep6`.  The second alternative of the latter gives the state at `τ` (`OffRow`, `g` below
the row, the leader of its half, the colours of the followers), but it drops `Base6`, `NextToBase` and the epochs left after `τ`.  `blind_ends`, `Aloft.ends`,
`offRow_above_ends` and `left_ends6` need `Base6`, `Nook` (from `NextToBase`) and such epochs.  The former gives
`Base6`, `NextToBase` and `Begins`, with `sunkEpochs` epochs left after `Begins`; `SevenLastSix.nook_ex` then gives `Nook`, and `order_of_begins6` the event in which `g` leaves the row.
(`below_of_half` keeps no epochs after its `τ` either.)

Not treated: `n ≥ 8` beyond the statements above (task 7647), a start with a last step while robots move, and odd teams.

## Computation, not proof

A program outside the library (`ownscratch/lane3/t7649`: `off.cpp`, `below.cpp`) followed all states from `OffRow` for `n = 6` and two colours, with the literal rule and stops at chosen heights and
abscissae; equality was tested modulo a prime.  A state was not followed further once a leader was outside, a leader was more than `4.5` under `R`, or the program found no more proof that the
start is open.  `g` above the row: 24 classes, `1.1·10⁷` states, none cut; no good look of a leader and no move of a follower, as proved here.  `g` below the row, with every state of the service
in the other half: 12 classes, `3.7·10⁷` states, 2 of them cut by the time limit; no cycle, so no run that is never over was seen.  There followers of both halves were called for wrong ranks,
leaders came back to good views, and final phases with old targets occurred.  This is evidence only, and nothing here uses it.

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

namespace SevenLastSixLeft

open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenLooseHalt (inner_of)
open SevenLooseBreak (Low Opn)
open SevenOver (HomeX WaitX)
open SevenLastFalls (rk_close)
open SevenReturns (offs_mix)
open SevenRowGroups (offs_base)
open SevenLastMono (team_in sunkEpochs)
open SevenLastHeld (Begins NextToBase OffRow order_look ray_of_order)
open SevenLastBadInside (Shown gate reach_ge sigOf_eq)
open SevenLastSix (Base6 Nook nook_ex left_of_begins6 over_or_begins_of_restStep6 ray_not_sig)

/-! ## One view: the nearest follower of a half is above another one, and their leader is not above that one -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β R X ρ v : ℝ} {g i j k l : Fin n} {z : ℝ × ℝ}

/-- **A farther follower is not called while a nearer one is off its row**: the leader `l` of a service under `X` is not at the signal point of `k`, for any colours, if `g` is nearer to the
base and not on its row. -/
theorem no_far_call (h : Team x col e) (hn : 5 ≤ n) (hc : ∀ j, c j ∈ palette col) (hl : Leads x b l) (fg : Foll n (x g).1) (fk : Foll n (x k).1) (og : Own b (x g).1) (ok : Own b (x k).1)
    (near : |(x g).1 - b| < |(x k).1 - b|) (gn : ¬ Right (palette col) X (((x g).1, (x g).2 - v), c g)) (hR : Reach n (palette col) (Shown x c v) b X ((x l).1, (x l).2 - v))
    (hD : Descends n (palette col) (Shown x c v) X (((x k).1, (x k).2 - v), c k)) : False := by
  obtain ⟨β', hβ, ho, -, q, hq, hw, h5⟩ := hD
  obtain rfl := own_unique hl.1 hβ (h.onCol fk) ok ho
  obtain ⟨p, rfl⟩ := Shown.ex hq
  obtain rfl := h.lead_one hl ⟨hβ, hw⟩
  have e1 : (x l).1 = (sig n (palette col).card b X (x k).1 (rk (palette col) (c k))).1 := by have := congrArg Prod.fst h5; exact this
  have e2 : (x l).2 - v = (sig n (palette col).card b X (x k).1 (rk (palette col) (c k))).2 := by have := congrArg Prod.snd h5; exact this
  have no : ∀ {f s}, Foll n (x f).1 → Own b (x f).1 → |(x f).1 - b| < |(x k).1 - b| → 0 ≤ s →
      (x l).1 - b = s * ((sig n (palette col).card b X (x f).1 (rk (palette col) (c f))).1 - b) →
      (x l).2 - v - X = s * ((sig n (palette col).card b X (x f).1 (rk (palette col) (c f))).2 - X) → False := fun {f s} hf hof lt s0 h3 h4 =>
    ray_not_sig hn hβ (h.onCol hf) (h.onCol fk) hof ok hf fk lt (rk_pos (hc f)) (rk_le _ _) (rk_pos (hc k)) (rk_le _ _) le_rfl
      (by rw [← e1]; exact h3) (by rw [← e2]; exact h4) s0
  rcases hR with h3 | ⟨q', hq', hf', ho', ⟨s, s0, -, h3, h4⟩, hb⟩
  · refine no fg og near le_rfl ?_ ?_
    · have : (x l).1 = b := congrArg Prod.fst h3
      rw [this]; ring
    · have : (x l).2 - v = X := congrArg Prod.snd h3
      rw [this]; ring
  · obtain ⟨f, rfl⟩ := Shown.ex hq'
    by_cases lt : |(x f).1 - b| < |(x k).1 - b|
    · exact no hf' ho' lt s0 h3 h4
    · exact gn (hb _ (Shown.mem g) fg og (near.trans_le (not_lt.1 lt)))

/-- **The places after `g` has left the row upwards.**  `g` and `k` are followers of the half of the leader `l`; `g` is closer to its base `b`, and `k` is closer to every other base.  `k` is
at the height `R`, `g` is above `R` by at most `1/4`, and `l` is not above `R`.  Nothing is said about the colours or about the other half. -/
structure High (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (x : Fin n → ℝ × ℝ) (b R : ℝ) (g k l : Fin n) : Prop where
  tm : Team x col e
  lead : Leads x b l
  fg : Foll n (x g).1
  fk : Foll n (x k).1
  og : Own b (x g).1
  ok : Own b (x k).1
  near : |(x g).1 - b| < |(x k).1 - b|
  far : ∀ β, Base n β → β ≠ b → |(x k).1 - β| < |(x g).1 - β|
  kR : (x k).2 = R
  gR : R < (x g).2
  gr : (x g).2 ≤ R + 1 / 4
  low : (x l).2 ≤ R

section high

variable (S : High col e x b R g k l)
include S

/-- **No service is seen**, whatever colours the robots are taken for: `l` would have to call `k` before `g` is on its row. -/
theorem High.no_service (hn : 5 ≤ n) (hc : ∀ j, c j ∈ palette col) : ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have rg : (1 : ℝ) ≤ rk (palette col) (c g) := by exact_mod_cast rk_pos (hc g)
  have rk' : (1 : ℝ) ≤ rk (palette col) (c k) := by exact_mod_cast rk_pos (hc k)
  have hR := hI.2.2 b S.lead.1 _ (Shown.mem l) S.lead.2
  have h1 : X - 1 / 3 ≤ (x l).2 - v := reach_ge hR
  have low := S.low
  have kR := S.kR
  have gR := S.gR
  -- `g` is not on its row
  have gn : ¬ Right (palette col) X (((x g).1, (x g).2 - v), c g) := fun h => by
    have h : (x g).2 - v = X - ((rk (palette col) (c g) : ℝ) + 1 / 2) := h
    linarith
  rcases hI.2.1 _ (Shown.mem k) S.fk with (h2 | h2) | h2
  · have h2 : (x k).2 - v = X := h2
    rcases hI.2.1 _ (Shown.mem g) S.fg with (h3 | h3) | ⟨-, -, -, ⟨-, h3⟩, -⟩
    · have h3 : (x g).2 - v = X := h3
      linarith
    · exact gn h3
    · have h3 : (x g).2 - v < X := h3
      linarith
  · have h2 : (x k).2 - v = X - ((rk (palette col) (c k) : ℝ) + 1 / 2) := h2
    linarith
  · exact no_far_call S.tm hn hc S.lead S.fg S.fk S.og S.ok S.near gn hR h2

/-- **No final phase is seen** either: `g` and `k` would have one colour, and the one off the row would not be the closest one to the base of the leader that it calls. -/
theorem High.no_final (hc : ∀ j, c j ∈ palette col) : ¬ InFinal n (palette col) (Shown x c v) X := by
  intro hF
  obtain ⟨g1, g2⟩ := hF.1 _ (Shown.mem g) S.fg
  obtain ⟨k1, k2⟩ := hF.1 _ (Shown.mem k) S.fk
  have eg : off (palette col) X (((x g).1, (x g).2 - v), c g) = (x g).2 - v - (X - ((rk (palette col) (c g) : ℝ) + 1 / 2)) := rfl
  have ek : off (palette col) X (((x k).1, (x k).2 - v), c k) = (x k).2 - v - (X - ((rk (palette col) (c k) : ℝ) + 1 / 2)) := rfl
  rw [eg] at g1 g2
  rw [ek] at k1 k2
  have a1 := abs_le.1 g1
  have a2 := abs_le.1 k1
  have kR := S.kR
  have gR := S.gR
  have gr := S.gr
  have hcc : c g = c k := rk_close (hc g) (hc k) (abs_lt.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩)
  rw [hcc] at g2
  rw [hcc] at a1
  by_cases h0 : 0 < (x g).2 - v - (X - ((rk (palette col) (c k) : ℝ) + 1 / 2))
  · obtain ⟨-, ⟨β, -, -, -, -, hβ, cl, dir⟩, -⟩ := g2 h0.ne'
    have hne : β ≠ b := fun h => by
      subst h
      rcases dir with ⟨h1, -⟩ | ⟨-, h1⟩
      · have h1 : (x g).2 - v - (X - ((rk (palette col) (c k) : ℝ) + 1 / 2)) < 0 := h1
        linarith
      · exact h1 S.og
    exact absurd (cl _ (Shown.mem k) S.fk rfl) (not_le.2 (S.far β hβ hne))
  · have h1 : (x k).2 - v - (X - ((rk (palette col) (c k) : ℝ) + 1 / 2)) < 0 := by linarith
    obtain ⟨-, ⟨β, -, -, -, -, hβ, cl, dir⟩, -⟩ := k2 h1.ne
    have ho : Own β (x k).1 := by
      rcases dir with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact h2
      · rw [ek] at h2; linarith
    obtain rfl := own_unique S.lead.1 hβ (S.tm.onCol S.fk) S.ok ho
    exact absurd (cl _ (Shown.mem g) S.fg hcc) (not_le.2 S.near)

/-- **No leader has a good view.** -/
theorem High.blind (hn : 5 ≤ n) (i : Fin n) : ¬ Snd col x i := by
  rintro ⟨a, ha, -, X, hI⟩
  have e1 : (Finset.univ.image fun j => (x j, if j = i then a else col j)) = Shown x (fun j => if j = i then a else col j) 0 := by
    unfold Shown; simp only [sub_zero]
  have hc : ∀ j, (if j = i then a else col j) ∈ palette col := fun j => by
    split_ifs
    · exact ha
    · exact mem_palette col j
  rw [e1] at hI
  exact hI.elim (S.no_service hn hc) (S.no_final hc)

/-- **No follower gets a new place.** -/
theorem High.keeps (hn : 5 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) : z = x i := by
  rcases gate S.tm hW hH hi hT with h | ⟨c, hc, -, X, hI⟩
  · exact h
  · exact (hI.elim (S.no_service hn hc) (S.no_final hc)).elim

end high

/-- **The places after `g` has left the row downwards, while its leader does not call it.**  As `High`, but `g` is below `R`, by at most `1/4`; `l` is below `R` and not at the signal point of
`g`.  Here the colours count: `g` is the only follower that has not the colour `a`, and there is no third colour.  `f` is a follower of the other half on `R` or on its row. -/
structure Dip (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (x : Fin n → ℝ × ℝ) (b R : ℝ) (g k l f : Fin n) (a : Fin m) : Prop where
  tm : Team x col e
  lead : Leads x b l
  fg : Foll n (x g).1
  fk : Foll n (x k).1
  og : Own b (x g).1
  ok : Own b (x k).1
  near : |(x g).1 - b| < |(x k).1 - b|
  far : ∀ β, Base n β → β ≠ b → |(x k).1 - β| < |(x g).1 - β|
  ff : Foll n (x f).1
  nf : f ≠ g
  nk : f ≠ k
  kg : k ≠ g
  away : ∀ β, Base n β → β ≠ b → |(x f).1 - β| < |(x k).1 - β|
  fR : (x f).2 = R ∨ (x f).2 = row R (rk (palette col) a)
  one : ∀ i, i ≠ g → Foll n (x i).1 → col i = a
  two : ∀ i, col i = a ∨ col i = col g
  cg : col g ≠ a
  mem : a ∈ palette col
  kR : (x k).2 = R
  gR : (x g).2 < R
  gr : R - 1 / 4 ≤ (x g).2
  low : (x l).2 < R
  nz : x l ≠ signalFor col x b R g

section dip

variable {f : Fin n} {a : Fin m} (S : Dip col e x b R g k l f a)
include S

/-- **No service is seen** by a robot `i` that knows the colours of the others. -/
theorem Dip.no_service (hn : 5 ≤ n) (hc : ∀ j, c j ∈ palette col) (hi : ∀ j, j ≠ i → Foll n (x j).1 → c j = col j) : ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have rg : (1 : ℝ) ≤ rk (palette col) (c g) := by exact_mod_cast rk_pos (hc g)
  have rk' : (1 : ℝ) ≤ rk (palette col) (c k) := by exact_mod_cast rk_pos (hc k)
  have hR := hI.2.2 b S.lead.1 _ (Shown.mem l) S.lead.2
  have h1 : X - 1 / 3 ≤ (x l).2 - v := reach_ge hR
  have low := S.low
  have kR := S.kR
  have gR := S.gR
  have gr := S.gr
  -- the colour of `g` is shown right: otherwise there is one colour only
  have hg : c g = col g := by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hc g)
    rcases S.two j with h | h
    swap
    · exact hj.symm.trans h
    by_cases gi : g = i
    swap
    · exact hi g gi S.fg
    exfalso
    obtain ⟨⟨q, hq, q', hq', hf, hf', hne⟩, -⟩ := hI
    obtain ⟨p, rfl⟩ := Shown.ex hq
    obtain ⟨p', rfl⟩ := Shown.ex hq'
    have all : ∀ p, Foll n (x p).1 → c p = a := fun p hp => by
      by_cases hpg : p = g
      · rw [hpg, ← hj, h]
      · rw [hi p (gi ▸ hpg) hp]; exact S.one p hpg hp
    exact hne ((all p hf).trans (all p' hf').symm)
  have gn : ¬ Right (palette col) X (((x g).1, (x g).2 - v), c g) := fun h => by
    have h : (x g).2 - v = X - ((rk (palette col) (c g) : ℝ) + 1 / 2) := h
    linarith
  rcases hI.2.1 _ (Shown.mem k) S.fk with (h2 | h2) | h2
  · have h2 : (x k).2 - v = X := h2
    have hX : X + v = R := by linarith
    rcases hI.2.1 _ (Shown.mem g) S.fg with (h3 | h3) | ⟨β', hβ, ho, -, q, hq, hw, h5⟩
    · have h3 : (x g).2 - v = X := h3
      linarith
    · exact gn h3
    · obtain rfl := own_unique S.lead.1 hβ (S.tm.onCol S.fg) S.og ho
      obtain ⟨p, rfl⟩ := Shown.ex hq
      obtain rfl := S.tm.lead_one S.lead ⟨hβ, hw⟩
      rw [hg] at h5
      have h6 := sigOf_eq (col := col) (f := g) (by have := congrArg Prod.fst h5; exact this) (by have := congrArg Prod.snd h5; exact this)
      rw [hX] at h6
      exact S.nz h6
  · have h2 : (x k).2 - v = X - ((rk (palette col) (c k) : ℝ) + 1 / 2) := h2
    linarith
  · exact no_far_call S.tm hn hc S.lead S.fg S.fk S.og S.ok S.near gn hR h2

/-- **No final phase is seen** either. -/
theorem Dip.no_final (hc : ∀ j, c j ∈ palette col) (hi : ∀ j, j ≠ i → Foll n (x j).1 → c j = col j) : ¬ InFinal n (palette col) (Shown x c v) X := by
  intro hF
  have near : ∀ {j}, Foll n (x j).1 → |(x j).2 - v - (X - ((rk (palette col) (c j) : ℝ) + 1 / 2))| ≤ 1 / 4 := fun {j} hj => (hF.1 _ (Shown.mem j) hj).1
  have call : ∀ {j}, Foll n (x j).1 → (x j).2 - v - (X - ((rk (palette col) (c j) : ℝ) + 1 / 2)) ≠ 0 →
      ∃ β p, Leads x β p ∧ c p = c j ∧ Calls n (palette col) (Shown x c v) X (((x j).1, (x j).2 - v), c j) β := fun {j} hj h0 => by
    obtain ⟨-, ⟨β, q, hq, hw, h1, h2⟩, -⟩ := (hF.1 _ (Shown.mem j) hj).2 h0
    obtain ⟨p, rfl⟩ := Shown.ex hq
    exact ⟨β, p, ⟨h2.1, hw⟩, h1, h2⟩
  have a1 := abs_le.1 (near S.fg)
  have a2 := abs_le.1 (near S.fk)
  have kR := S.kR
  have gR := S.gR
  have gr := S.gr
  have low := S.low
  have hcc : c g = c k := rk_close (hc g) (hc k) (abs_lt.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩)
  have ck := S.one k S.kg S.fk
  by_cases gi : g = i
  swap
  · -- `k` takes the colour of `g` for its own: `f` is neither on `R` nor on its row
    have h1 := hi g gi S.fg
    have ki : k = i := by
      by_contra ki
      exact S.cg (by rw [← h1, hcc, hi k ki S.fk, ck])
    have cf : c f = a := by rw [hi f (ki ▸ S.nk) S.ff]; exact S.one f S.nf S.ff
    have a3 := abs_le.1 (near S.ff)
    rw [cf] at a3
    have ra : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos S.mem
    have rg : (1 : ℝ) ≤ rk (palette col) (c k) := by exact_mod_cast rk_pos (hc k)
    rcases S.fR with h | h
    · refine S.cg ?_
      rw [← h1, hcc]
      exact rk_close (hc k) S.mem (abs_lt.2 ⟨by linarith [a3.2, a2.1], by linarith [a3.1, a2.2]⟩)
    · unfold row at h
      linarith [a3.2, a2.1]
  -- `g` takes the colour `a` of all others for its own
  have cf : c f = c k := by rw [hi f (gi ▸ S.nf) S.ff, hi k (gi ▸ S.kg) S.fk, ck]; exact S.one f S.nf S.ff
  rcases lt_trichotomy ((x k).2 - v - (X - ((rk (palette col) (c k) : ℝ) + 1 / 2))) 0 with h0 | h0 | h0
  · obtain ⟨β, p, hp, -, hβ, cl, dir⟩ := call S.fk h0.ne
    have ho : Own β (x k).1 := by
      rcases dir with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact h2
      · have h2 : 0 < (x k).2 - v - (X - ((rk (palette col) (c k) : ℝ) + 1 / 2)) := h2
        linarith
    obtain rfl := own_unique S.lead.1 hβ (S.tm.onCol S.fk) S.ok ho
    exact absurd (cl _ (Shown.mem g) S.fg hcc) (not_le.2 S.near)
  · have h1 : (x g).2 - v - (X - ((rk (palette col) (c g) : ℝ) + 1 / 2)) < 0 := by rw [hcc]; linarith
    obtain ⟨β, p, hp, hpc, hβ, cl, dir⟩ := call S.fg h1.ne
    have ho : Own β (x g).1 := by
      rcases dir with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact h2
      · have h2 : 0 < (x g).2 - v - (X - ((rk (palette col) (c g) : ℝ) + 1 / 2)) := h2
        linarith
    obtain rfl := own_unique S.lead.1 hβ (S.tm.onCol S.fg) S.og ho
    obtain rfl := S.tm.lead_one S.lead hp
    have rk' : (1 : ℝ) ≤ rk (palette col) (c k) := by exact_mod_cast rk_pos (hc k)
    rcases hF.2 b hβ _ (Shown.mem l) hp.2 with ⟨-, -, h2⟩ | h2 | ⟨-, h2, -⟩ | ⟨h2, -⟩
    · have h2 : (x l).2 - v = X - ((rk (palette col) (c l) : ℝ) + 1 / 2) := h2
      rw [hpc, hcc] at h2; linarith
    · have h2 : (x l).2 - v = X := congrArg Prod.snd h2
      linarith
    · have h2 : X - ((rk (palette col) (c l) : ℝ) + 1 / 2) ≤ (x l).2 - v := h2
      rw [hpc, hcc] at h2; linarith
    · have h2 : (x g).2 - v = X - ((rk (palette col) (c g) : ℝ) + 1 / 2) := h2 _ (Shown.mem g) S.fg
      linarith
  · obtain ⟨β, p, hp, -, hβ, cl, dir⟩ := call S.fk h0.ne'
    have hne : β ≠ b := fun h => by
      subst h
      rcases dir with ⟨h2, -⟩ | ⟨-, h2⟩
      · have h2 : (x k).2 - v - (X - ((rk (palette col) (c k) : ℝ) + 1 / 2)) < 0 := h2
        linarith
      · exact h2 S.ok
    exact absurd (cl _ (Shown.mem f) S.ff cf) (not_le.2 (S.away β hβ hne))

/-- **No leader has a good view.** -/
theorem Dip.blind (hn : 5 ≤ n) (i : Fin n) : ¬ Snd col x i := by
  rintro ⟨d, hd, -, X, hI⟩
  have e1 : (Finset.univ.image fun j => (x j, if j = i then d else col j)) = Shown x (fun j => if j = i then d else col j) 0 := by
    unfold Shown; simp only [sub_zero]
  have hc : ∀ j, (if j = i then d else col j) ∈ palette col := fun j => by
    split_ifs
    · exact hd
    · exact mem_palette col j
  rw [e1] at hI
  exact hI.elim (S.no_service (i := i) hn hc fun j hj _ => ite_eq_right hj) (S.no_final (i := i) hc fun j hj _ => ite_eq_right hj)

/-- **No follower gets a new place.** -/
theorem Dip.keeps (hn : 5 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) : z = x i := by
  rcases gate S.tm hW hH hi hT with h | ⟨c, hc, hj, X, hI⟩
  · exact h
  · exact (hI.elim (S.no_service hn hc hj) (S.no_final hc hj)).elim

end dip

end view

/-! ## Over time -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k : Fin w.1.n}
  {s t T N J : ℕ} {H R : ℝ} {x₀ : Fin w.1.n → ℝ × ℝ} {a : Fin w.1.m}

/-- **A blind leader with a follower at rest on `R` ends the start.** -/
theorem blind_ends (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k)
    (all : ∀ t, s ≤ t → t ≤ T → (plc r α c t k).2 = R ∧ (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l) (hE : r.EpochsBetween (J + (N + 2) + 1) s T) : False := by
  have O := K.O
  have D := O.duo
  obtain ⟨u₁, E₁, hE⟩ := hE
  obtain ⟨v, E₂, E₃⟩ := epochs_add J hE
  have h1 : s ≤ u₁ := E₁.1
  have h2 := epochs_le E₂
  have h3 := epochs_le E₃
  obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D E₁ l
  obtain ⟨hB, hR⟩ := O.rels K.low
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN := K.hN
  have hJ := K.hJ
  have low := SevenCalledBack.Duo.bad_out D.symm (s := s) (T := T) (V := R) (g := k)
    (fun t t1 t2 _ => (all t t1 t2.le).2) (fun t ht => O.no_wait ht) (M.f0 s)
    (fun t t1 t2 => (all t t1 t2).1) q1 q3 q2 E₂ h3 (by
      have := ((hR u₁ (by omega)).1 k (M.f0 u₁)).1.1
      rw [(all u₁ h1 (by omega)).1] at this
      linarith)
  refine O.symm.still hB (fun t ht => (hR t ht).symm) (M.f0 0) (s := v) (fun t t1 t2 => ?_) (fun t t1 t2 => (all t (by omega) t2).2.1) (by linarith) E₃
  rw [(all t (by omega) t2).1]
  exact low t t1 t2

/-- **After `g` has left the row upwards**, places and targets: `k` rests at `R`, `g` is above `R` by at most `1/4`, and the leader `l` of their half is not above `R`. -/
structure Aloft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l g k : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  kp : (plc r α c t k).2 = R
  kt : tgt r α c t k = plc r α c t k
  gp : R < (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ R + 1 / 4
  gt : R < (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ R + 1 / 4
  low : (plc r α c t l).2 ≤ R ∧ (tgt r α c t l).2 ≤ R

/-- In the half of `g` the other follower is closer to the other base. -/
theorem nook_far (D : Duo r α c e b b' l l') (M : Nook r α c b g k) (t : ℕ) {β : ℝ} (hβ : Base w.1.n β) (hne : β ≠ b) :
    |(plc r α c t k).1 - β| < |(plc r α c t g).1 - β| := by
  have on : ∀ {f}, Inner w.1.n (plc r α c t f).1 → OnCol w.1.n (plc r α c t f).1 := fun {f} hf => ⟨e f, (e f).isLt, Settle.inner_at D.n5 (D.cells t) hf⟩
  have hk := abs_le.1 (onCol_abs (on (M.f0 t)))
  have hg := abs_le.1 (onCol_abs (on (M.fg t)))
  have near := M.close t k M.n0 (M.f0 t) (M.o0 t)
  rcases (base_even D.even).1 (D.lead 0).1 with h1 | h1 <;> rcases (base_even D.even).1 hβ with h2 | h2
  · exact absurd (h2.trans h1.symm) hne
  · rw [h1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at near
    rw [h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [h1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at near
    rw [h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · exact absurd (h2.trans h1.symm) hne

/-- With no leader outside the places are `High`. -/
theorem Aloft.high (I : Aloft r α c l g k R t) (D : Duo r α c e b b' l l') (M : Nook r α c b g k) (h : Team (plc r α c t) w.1.col e) :
    High w.1.col e (plc r α c t) b R g k l :=
  ⟨h, D.lead t, (M.fg t).foll, (M.f0 t).foll, M.og t, M.o0 t, M.close t k M.n0 (M.f0 t) (M.o0 t), fun _ => nook_far D M t, I.kp, I.gp.1, I.gp.2, I.low.1⟩

/-- Nobody is called home, no robot has a good view, and no follower gets a new place. -/
theorem Aloft.views (I : Aloft r α c l g k R t) (O : Opn r α c e b b' l l' T) (M : Nook r α c b g k) (ht : t ≤ T) : (¬ ∃ H, HomeX (plc r α c t) H) ∧
    (∀ i, ¬ Snd w.1.col (plc r α c t) i) ∧
    ∀ i, Inner w.1.n (plc r α c t i).1 → Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) → tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H', hH'⟩ => by
    have h1 := (hH'.1 g (M.fg t)).trans ((hH'.1 k (M.f0 t)).symm.trans I.kp)
    linarith [I.gp.1]
  by_cases z1 : 0 < offs b (plc r α c t l).1
  · exact ⟨hH, SevenMixed.out_not_snd (D.lead t) z1 D.b0, fun i hi hT => SevenLastMono.out_stay O ht hi hT (D.lead t) z1⟩
  by_cases z2 : 0 < offs b' (plc r α c t l').1
  · exact ⟨hH, SevenMixed.out_not_snd (D.lead' t) z2 D.b0', fun i hi hT => SevenLastMono.out_stay O ht hi hT (D.lead' t) z2⟩
  have S := I.high D M (team_in D (not_lt.1 z1) (not_lt.1 z2))
  exact ⟨hH, S.blind D.n5, fun i hi hT => S.keeps D.n5 (O.no_wait ht) hH hi.foll hT⟩

/-- **Every event of an open run keeps the state**, whatever the other half does. -/
theorem Aloft.next (I : Aloft r α c l g k R t) (O : Opn r α c e b b' l l' T) (M : Nook r α c b g k) (ht : t ≤ T) : Aloft r α c l g k R (t + 1) := by
  have D := O.duo
  obtain ⟨hH, hS, stay⟩ := I.views O M ht
  -- a height in a move
  have mv : ∀ {i β}, plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β →
      (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := fun h => by rw [h]; rfl
  have hk : plc r α c (t + 1) k = plc r α c t k ∧ tgt r α c (t + 1) k = plc r α c (t + 1) k := by
    rcases D.one t k with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · have e3 : plc r α c (t + 1) k = plc r α c t k := by rw [e1, I.kt, mix_self]
      exact ⟨e3, by rw [e2, I.kt, e3]⟩
    · exact ⟨by rw [e2], by rw [stay k (M.f0 t) hT, e2]⟩
  have p := I.gp
  have q := I.gt
  have y := I.low
  have hg : (R < (plc r α c (t + 1) g).2 ∧ (plc r α c (t + 1) g).2 ≤ R + 1 / 4) ∧ R < (tgt r α c (t + 1) g).2 ∧ (tgt r α c (t + 1) g).2 ≤ R + 1 / 4 := by
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · rw [mv e1, e2]
      refine ⟨⟨?_, by nlinarith [p.2, q.2]⟩, q⟩
      rcases b1.eq_or_lt with rfl | b1
      · linarith [q.1]
      · nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 p.1), mul_nonneg b0 (sub_pos.2 q.1).le]
    · rw [stay g (M.fg t) hT, e2]; exact ⟨p, p⟩
  have hl : (plc r α c (t + 1) l).2 ≤ R ∧ (tgt r α c (t + 1) l).2 ≤ R := by
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [mv e1, e2]
      exact ⟨by nlinarith [y.1, y.2], y.2⟩
    · rw [e2]
      exact ⟨y.1, (D.symm.bad_mono hl ⟨hH, hS l⟩).2.trans y.1⟩
  exact ⟨by rw [hk.1]; exact I.kp, hk.2, hg.1, hg.2, hl⟩

/-- **Such a state ends the start.** -/
theorem Aloft.ends (I : Aloft r α c l g k R s) (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k)
    (hE : r.EpochsBetween (J + (N + 2) + 1) s T) : False := by
  have O := K.O
  have all : ∀ t, s ≤ t → t ≤ T → Aloft r α c l g k R t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => I
    | succ t ht ih => exact fun h => (ih (by omega)).next O M (by omega)
  refine blind_ends (R := R) K M (fun t t1 t2 => ?_) hE
  have V := (all t t1 t2).views O M t2
  exact ⟨(all t t1 t2).kp, V.1, V.2.1 l⟩

/-- **`g` leaves the row upwards: the start is over in time**, for every even `n ≥ 6`, wherever the leaders are and whatever the other half has done.  (`SevenLastLeft.offRow_ends`, first case,
asks for a second follower beside `g`.) -/
theorem offRow_above_ends (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k) (L : OffRow r α c b l g R t) (hg : R < (plc r α c t g).2)
    (hE : r.EpochsBetween (J + (N + 2) + 1) t T) : False := by
  have D := K.O.duo
  obtain ⟨s, s', s0, ss, s1, f1, f2⟩ := L.ray
  have on : OnCol w.1.n (plc r α c t g).1 := ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) (M.fg t)⟩
  obtain ⟨s₂, a₂, d, -, -, hd, -, -, e1⟩ := sig_form (D.lead t).1 on (M.og t) (M.fg t).foll (rk_pos (mem_palette w.1.col g)) (rk_le (palette w.1.col) (w.1.col g))
  have hS2 : (signalFor w.1.col (plc r α c t) b R g).2 = R - d := congrArg Prod.snd (e1 R)
  have high : ∀ q : ℝ, 0 ≤ q → (onWay b R (signalFor w.1.col (plc r α c t) b R g) q).2 ≤ R := fun q hq => by
    show R + q * ((signalFor w.1.col (plc r α c t) b R g).2 - R) ≤ R
    rw [hS2]; nlinarith [mul_nonneg hq hd.le]
  have h0 := L.half k M.n0 (M.f0 t) (M.o0 t)
  have p := abs_le.1 L.gp
  have q := abs_le.1 L.gt
  have h2 : 0 < (tgt r α c t g).2 - R := (mul_pos_iff_of_pos_left (sub_pos.2 hg)).1 L.side
  exact Aloft.ends ⟨h0.1, h0.2, ⟨hg, by linarith [p.2]⟩, ⟨by linarith, by linarith [q.2]⟩, by rw [f1]; exact high _ s0, by rw [f2]; exact high _ (s0.trans ss)⟩ K M hE

/-! ## The service up to the event in which `g` leaves the row, both halves -/

/-- **The event in which `g` leaves the row.**  `SevenLastSix.left_of_begins6` describes the half of `g` after it; here is the state of both halves just before it: with the old target of `g`
left out, the service under `R` is in order. -/
theorem order_of_begins6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k) (B : Begins r α c g R s) {v : ℕ} (E : r.Epoch s v) (hv : v ≤ T) :
    ∃ t, s ≤ t ∧ t + 1 ≤ v ∧ (Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R) ∧
      ((plc r α c t g).2 = R ∧ |(tgt r α c t g).2 - R| ≤ 1 / 4) ∧ (∀ j, j ≠ g → Inner w.1.n (plc r α c t j).1 → Own b (plc r α c t j).1 → (plc r α c t j).2 = R) ∧
      (plc r α c (t + 1) g).2 ≠ R := by
  have O := K.O
  have D := O.duo
  obtain ⟨τ, h1, h2, L⟩ := left_of_begins6 K M B E hv
  have ex : ∃ t, s ≤ t ∧ (plc r α c t g).2 ≠ R := ⟨τ, h1.le, fun h => by have := L.side; rw [h, sub_self, zero_mul] at this; exact lt_irrefl _ this⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Nat.find ex := ⟨_, rfl⟩
  have u1 := Nat.find_spec ex
  have u2 : u ≤ τ := hu ▸ Nat.find_min' ex ⟨h1.le, fun h => by have := L.side; rw [h, sub_self, zero_mul] at this; exact lt_irrefl _ this⟩
  have u3 : ∀ t, s ≤ t → t < u → (plc r α c t g).2 = R := fun t t1 t2 => by
    by_contra h
    exact absurd (Nat.find_min' ex ⟨t1, h⟩) (not_le.2 (hu ▸ t2))
  rw [← hu] at u1
  obtain ⟨b1, ⟨b2, b3, -⟩, b4, -⟩ := B
  have hs : u ≠ s := fun h => u1.2 (h ▸ b2)
  -- the service without the target of `g`
  have all : ∀ t, s ≤ t → t < u → (Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R) ∧
      |(tgt r α c t g).2 - R| ≤ 1 / 4 ∧ ∀ j, j ≠ g → Inner w.1.n (plc r α c t j).1 → Own b (plc r α c t j).1 → (plc r α c t j).2 = R := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have z : offs b (plc r α c s l).1 = 0 ∧ offs b' (plc r α c s l').1 = 0 := by
        rw [(b4 b l (D.lead s)).1, (b4 b' l' (D.lead' s)).1]
        exact ⟨offs_base D.b0, offs_base D.b0'⟩
      have tm := team_in D z.1.le z.2.le
      have hy : Function.update (tgt r α c s) g (plc r α c s g) = plc r α c s := by
        funext i
        by_cases hi : i = g
        · rw [hi, Function.update_self]
        rw [Function.update_of_ne hi]
        rcases tm.foll_or i with hf | ⟨β, hf⟩
        · exact (b1 i hi (inner_of tm hf)).2
        · exact (b4 β i hf).2
      refine ⟨⟨tm, ?_⟩, b3, fun j hj hi _ => (b1 j hj hi).1⟩
      rw [hy]
      have two : ∃ f f', Foll w.1.n (plc r α c s f).1 ∧ Foll w.1.n (plc r α c s f').1 ∧ w.1.col f ≠ w.1.col f' :=
        ⟨k, g, (M.f0 s).foll, (M.fg s).foll, by rw [K.one _ M.n0 (M.f0 0)]; exact K.ne⟩
      refine ⟨.inl ⟨⟨two, fun f hf => ⟨rfl, .inl ⟨rfl, .inl ?_⟩⟩, fun β p hp => ?_⟩, fun β p hp => ?_⟩, fun β p hp _ _ => ?_⟩
      · by_cases hfg : f = g
        · rw [hfg]; exact b2
        · exact (b1 f hfg (inner_of tm hf)).1
      · obtain ⟨f, hf, hfo, -⟩ := tm.served_ne hp.1 p
        exact ⟨f, hf, hfo, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; exact (b4 β p hp).1, by rw [onWay_zero]; exact (b4 β p hp).1,
          fun hx => absurd hx (lt_irrefl _), fun hx => absurd hx (lt_irrefl _)⟩
      · rw [(b4 β p hp).1]; exact ⟨ordAt_base tm hp.1, ordAt_base tm hp.1⟩
      · rw [(b4 β p hp).1]
        exact Service.row_card_le _ _
    | succ t ht ih =>
      intro htu
      obtain ⟨⟨h1', h2'⟩, h4, h5⟩ := ih (by omega)
      have g0 := u3 t ht (by omega)
      have g1 := u3 (t + 1) (by omega) htu
      by_cases hL : ∃ i, r.Looks t i
      · obtain ⟨i, hi⟩ := hL
        obtain ⟨q1, q2, q3⟩ := D.look hi
        by_cases hig : i = g
        · -- `g` looks: no old target is left, and the state is clean
          exfalso
          rw [hig] at q1
          rw [← q1, Function.update_eq_self] at h2'
          exact O.3 t (by omega) (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β p hp => h1'.lead_near hp, R, h2'⟩))
        have oth : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
          rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
          · exact h
          · exact absurd (SevenNoSink.looks_same hj' hi) hj
        have hk := order_look h1' h2' q3 (by rw [Function.update_of_ne hig]; exact q1)
        have ey : Function.update (tgt r α c (t + 1)) g (plc r α c t g) = Function.update (Function.update (tgt r α c t) g (plc r α c t g)) i (tgt r α c (t + 1) i) := by
          funext j
          by_cases hj : j = g
          · rw [hj, Function.update_self, Function.update_of_ne (Ne.symm hig), Function.update_self]
          rw [Function.update_of_ne hj]
          by_cases hji : j = i
          · rw [hji, Function.update_self]
          · rw [Function.update_of_ne hji, Function.update_of_ne hj, oth j hji]
        refine ⟨⟨by rw [q2]; exact h1', ?_⟩, by rw [oth g (Ne.symm hig)]; exact h4, by rw [q2]; exact h5⟩
        rw [q2, ey]
        exact hk
      have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i :=
        fun i => (D.one t i).resolve_right fun h => hL ⟨i, h.1⟩
      choose β β0 β1 e1 e2 using mv
      have eg : plc r α c (t + 1) g = plc r α c t g := Prod.ext (D.column (t + 1) (M.fg t)) (g1.trans g0.symm)
      have hk := Service.inOrder_stop h1' h2' (s := β) fun i => ⟨β0 i, β1 i⟩
      have ex : (fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) g (plc r α c t g) j) (β j)) = plc r α c (t + 1) := by
        funext j
        by_cases hj : j = g
        · rw [hj, Function.update_self, mix_self, eg]
        · rw [Function.update_of_ne hj, e1]
      have ey : Function.update (tgt r α c (t + 1)) g (plc r α c (t + 1) g) = Function.update (tgt r α c t) g (plc r α c t g) := by rw [eg, funext e2]
      rw [ex] at hk
      refine ⟨⟨hk.1, by rw [ey]; exact hk.2⟩, by rw [e2]; exact h4, fun j hj hi ho => ?_⟩
      have hi' := D.inner t hi
      rw [D.column (t + 1) hi'] at ho
      have h6 := (ray_of_order h1' h2' (D.lead t) (M.fg t).foll (M.og t) g0 fun k hk hf ho => M.close t k hk (inner_of h1' hf) ho).2 j hj hi'.foll ho
      rw [Function.update_of_ne hj] at h6
      rw [e1, h6, mix_self]; exact h5 j hj hi' ho
  obtain ⟨t, rfl⟩ : ∃ t, u = t + 1 := ⟨u - 1, by omega⟩
  obtain ⟨p1, p2, p3⟩ := all t (by omega) (by omega)
  exact ⟨t, by omega, by omega, p1, ⟨u3 t (by omega) (by omega), p2⟩, p3, u1.2⟩

/-- The event before `OffRow` is a move, and after it the half of `g` is as `OffRow` says. -/
theorem offRow_of_order (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k)
    (h : Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R)
    (hg : (plc r α c t g).2 = R ∧ |(tgt r α c t g).2 - R| ≤ 1 / 4) (h5 : ∀ j, j ≠ g → Inner w.1.n (plc r α c t j).1 → Own b (plc r α c t j).1 → (plc r α c t j).2 = R)
    (h1 : (plc r α c (t + 1) g).2 ≠ R) :
    (∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i) ∧ OffRow r α c b l g R (t + 1) := by
  have D := K.O.duo
  have lg : l ≠ g := fun h => M.fg 0 b (D.lead 0).1 (h ▸ (D.lead 0).2)
  have hL : ¬ ∃ i, r.Looks t i := fun ⟨i, hi⟩ => h1 (by rw [(D.look hi).2.1]; exact hg.1)
  have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i :=
    fun i => (D.one t i).resolve_right fun h => hL ⟨i, h.1⟩
  refine ⟨mv, ?_⟩
  choose β β0 β1 e1 e2 using mv
  obtain ⟨⟨s₁, s₂, z0, z1, z2, f1, f2⟩, hh⟩ := ray_of_order h.1 h.2 (D.lead t) (M.fg t).foll (M.og t) hg.1 fun k hk hf ho => M.close t k hk (inner_of h.1 hf) ho
  rw [Function.update_of_ne lg] at f2
  have sg : signalFor w.1.col (plc r α c (t + 1)) b R g = signalFor w.1.col (plc r α c t) b R g := by unfold signalFor; rw [D.column (t + 1) (M.fg t)]
  have eh : (plc r α c (t + 1) g).2 - R = β g * ((tgt r α c t g).2 - R) := by
    rw [e1]
    show (plc r α c t g).2 + β g * ((tgt r α c t g).2 - (plc r α c t g).2) - R = _
    rw [hg.1]; ring
  obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 (by rw [← eh]; exact sub_ne_zero.2 h1 : β g * ((tgt r α c t g).2 - R) ≠ 0)
  refine ⟨⟨s₁ + β l * (s₂ - s₁), s₂, ?_, ?_, z2, by rw [e1, f1, f2, sg, mix_onWay], by rw [e2, f2, sg]⟩, fun j hj hi ho => ?_, ?_, by rw [e2]; exact hg.2, ?_⟩
  · have := mul_nonneg (β0 l) (sub_nonneg.2 z1); linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 (β1 l)) (sub_nonneg.2 z1)]
  · have hi' := D.inner t hi
    rw [D.column (t + 1) hi'] at ho
    have h6 := hh j hj hi'.foll ho
    rw [Function.update_of_ne hj] at h6
    have h7 : plc r α c (t + 1) j = plc r α c t j := by rw [e1, h6, mix_self]
    exact ⟨by rw [h7]; exact h5 j hj hi' ho, by rw [e2, h6, h7]⟩
  · rw [eh, abs_mul, abs_of_nonneg (β0 g)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (β1 g)).trans hg.2
  · rw [e2, eh, mul_assoc]
    exact mul_pos (lt_of_le_of_ne (β0 g) (Ne.symm n1)) (mul_self_pos.2 n2)

/-- In the other half some follower rests, on `R` or on its row. -/
theorem other_rests (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k)
    (h : Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R) (hg : (plc r α c t g).2 = R) :
    ∃ f, f ≠ g ∧ (∀ τ, Inner w.1.n (plc r α c τ f).1 ∧ Own b' (plc r α c τ f).1) ∧ tgt r α c t f = plc r α c t f ∧
      ((plc r α c t f).2 = R ∨ (plc r α c t f).2 = row R (rk (palette w.1.col) a)) := by
  have D := K.O.duo
  have hb' := (D.lead' 0).1
  obtain ⟨u₁, i1, i2, i3⟩ := SevenLastMono.half_at (i := 1) K.tm K.cells D.even hb' le_rfl (by have := K.n6; omega)
  obtain ⟨u₂, j1, j2, j3⟩ := SevenLastMono.half_at (i := 2) K.tm K.cells D.even hb' (by omega) (by have := K.n6; omega)
  have fix : ∀ {f}, Inner w.1.n (x₀ f).1 → Own b' (x₀ f).1 → f ≠ g ∧ ∀ τ, Inner w.1.n (plc r α c τ f).1 ∧ Own b' (plc r α c τ f).1 := fun {f} hi ho =>
    have h1 : ∀ τ, Inner w.1.n (plc r α c τ f).1 ∧ Own b' (plc r α c τ f).1 := fun τ => ⟨(K.keep hi τ).1, by rw [(K.keep hi τ).2]; exact ho⟩
    ⟨fun hfg => D.ne (own_unique (D.lead 0).1 hb' (h.1.onCol (M.fg t).foll) (M.og t) (hfg ▸ (h1 t).2)), h1⟩
  obtain ⟨n1, k1⟩ := fix i1 i2
  obtain ⟨n2, k2⟩ := fix j1 j2
  have rw1 : ∀ {f}, f ≠ g → Inner w.1.n (plc r α c t f).1 → rowOf w.1.col R f = row R (rk (palette w.1.col) a) := fun {f} hf hi => by
    unfold rowOf; rw [K.one f hf (D.inner 0 hi)]
  rcases h.2.1 with ⟨S, O⟩ | F
  swap
  · exfalso
    have h1 := (abs_le.1 (F.foll g (M.fg t).foll).2.1).2
    have := rowOf_le w.1.col R g
    unfold gap at h1
    linarith
  rcases (S.foll u₂ (k2 t).1.foll).2 with ⟨h1, h2⟩ | ⟨-, -, -, β, q, hq, oq, h1, -⟩
  · rw [Function.update_of_ne n2] at h1
    exact ⟨u₂, n2, k2, h1, by rw [← rw1 n2 (k2 t).1]; exact h2⟩
  obtain rfl := own_unique hb' hq.1 (h.1.onCol (k2 t).1.foll) (k2 t).2 oq
  have h3 : (plc r α c t u₁).2 = rowOf w.1.col R u₁ := (O _ q hq).1 u₂ (k2 t).1.foll (k2 t).2 1 zero_lt_one le_rfl (by rw [onWay_one]; exact h1) u₁ (k1 t).1.foll (k1 t).2
    (by rw [(K.keep i1 t).2, (K.keep j1 t).2, i3, j3]; norm_num)
  refine ⟨u₁, n1, k1, ?_, .inr (by rw [h3, rw1 n1 (k1 t).1])⟩
  obtain ⟨h4, h5⟩ := S.foll u₁ (k1 t).1.foll
  rw [Function.update_of_ne n1] at h4 h5
  rcases h5 with ⟨h5, -⟩ | ⟨h5, h6, -⟩
  · exact h5
  · exact Prod.ext h4 (le_antisymm h6 (h3.trans_le h5))

/-! ## `g` below the row, its leader neither at its base nor sent to it -/

/-- The signal point of `g` is strictly inside. -/
theorem inside_sig (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k) (t : ℕ) : offs b (signalFor w.1.col (plc r α c t) b R g).1 < 0 := by
  have D := K.O.duo
  have on : OnCol w.1.n (plc r α c t g).1 := ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) (M.fg t)⟩
  exact SevenLowWide.sig_inside (D.lead t).1 D.b0 on (M.og t) (M.fg t).foll (rk_pos (mem_palette w.1.col g)) (rk_le (palette w.1.col) (w.1.col g))

/-- There are two colours only. -/
theorem two_only (K : Base6 r α c e b b' l l' g a H N J x₀ T) (i : Fin w.1.n) : w.1.col i = a ∨ w.1.col i = w.1.col g := by
  have foll : ∀ f, Inner w.1.n (plc r α c 0 f).1 → w.1.col f = a ∨ w.1.col f = w.1.col g := fun f hf => by
    by_cases hfg : f = g
    · exact .inr (by rw [hfg])
    · exact .inl (K.one f hfg hf)
  by_cases hi : Inner w.1.n (plc r α c 0 i).1
  · exact foll i hi
  unfold Inner at hi
  push Not at hi
  obtain ⟨β, h3, h4⟩ := hi
  obtain ⟨f, h5, h6⟩ := K.hP i (by rcases K.O.duo.third ⟨h3, h4⟩ with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h])
  rw [← h6]; exact foll f h5

/-- **After `g` has left the row downwards, while its leader cannot call it**, places and targets: `k` rests at `R`; `f`, in the other half, rests on `R` or on its row; `g` is below `R` by at
most `1/4`; the leader `l` is below `R` and at most `o` inside, less than the signal point of `g`. -/
structure Dipped (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l g k f : Fin w.1.n) (a : Fin w.1.m) (R o : ℝ) (t : ℕ) : Prop where
  kp : (plc r α c t k).2 = R
  kt : tgt r α c t k = plc r α c t k
  fp : (plc r α c t f).2 = R ∨ (plc r α c t f).2 = row R (rk (palette w.1.col) a)
  ft : tgt r α c t f = plc r α c t f
  gp : R - 1 / 4 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 < R
  gt : R - 1 / 4 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 < R
  low : (plc r α c t l).2 < R ∧ (tgt r α c t l).2 < R
  far : -o ≤ offs b (plc r α c t l).1 ∧ -o ≤ offs b (tgt r α c t l).1

section dipped

variable {f : Fin w.1.n} {o : ℝ} (nf : f ≠ g) (hf : ∀ τ, Inner w.1.n (plc r α c τ f).1 ∧ Own b' (plc r α c τ f).1)
  (ho : ∀ τ, offs b (signalFor w.1.col (plc r α c τ) b R g).1 < -o)
include nf hf ho

/-- With no leader outside the places are `Dip`. -/
theorem Dipped.dip (I : Dipped r α c b l g k f a R o t) (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k) (h : Team (plc r α c t) w.1.col e) :
    Dip w.1.col e (plc r α c t) b R g k l f a := by
  have D := K.O.duo
  have hb := (D.lead 0).1
  have hb' := (D.lead' 0).1
  have nk : ¬ Own b' (plc r α c t k).1 := fun h1 => D.ne (own_unique hb hb' (h.onCol (M.f0 t).foll) (M.o0 t) h1)
  refine ⟨h, D.lead t, (M.fg t).foll, (M.f0 t).foll, M.og t, M.o0 t, M.close t k M.n0 (M.f0 t) (M.o0 t), fun _ => nook_far D M t, (hf t).1.foll, nf, fun h1 => nk (h1 ▸ (hf t).2), M.n0,
    fun β hβ hne => ?_, I.fp, fun i hi h1 => K.one i hi (D.inner 0 (inner_of h h1)), two_only K, K.ne.symm, K.mem, I.kp, I.gp.2, I.gp.1, I.low.1, fun h1 => ?_⟩
  · obtain rfl := (SevenLastMono.two_bases D hβ).resolve_left hne
    exact own_closer hb' (h.onCol (hf t).1.foll) (hf t).2 nk
  · have h2 := ho t
    rw [← h1] at h2
    linarith [I.far.1]

/-- Nobody is called home, no leader has a good view, and no follower gets a new place. -/
theorem Dipped.views (I : Dipped r α c b l g k f a R o t) (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k) (ht : t ≤ T) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ (∀ i, ¬ Snd w.1.col (plc r α c t) i) ∧
    ∀ i, Inner w.1.n (plc r α c t i).1 → Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) → tgt r α c (t + 1) i = plc r α c t i := by
  have O := K.O
  have D := O.duo
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H', hH'⟩ => by
    have h1 := (hH'.1 g (M.fg t)).trans ((hH'.1 k (M.f0 t)).symm.trans I.kp)
    linarith [I.gp.2]
  by_cases z1 : 0 < offs b (plc r α c t l).1
  · exact ⟨hH, SevenMixed.out_not_snd (D.lead t) z1 D.b0, fun i hi hT => SevenLastMono.out_stay O ht hi hT (D.lead t) z1⟩
  by_cases z2 : 0 < offs b' (plc r α c t l').1
  · exact ⟨hH, SevenMixed.out_not_snd (D.lead' t) z2 D.b0', fun i hi hT => SevenLastMono.out_stay O ht hi hT (D.lead' t) z2⟩
  have S := I.dip nf hf ho K M (team_in D (not_lt.1 z1) (not_lt.1 z2))
  exact ⟨hH, S.blind D.n5, fun i hi hT => S.keeps D.n5 (O.no_wait ht) hH hi.foll hT⟩

/-- **Every event of an open run keeps the state.** -/
theorem Dipped.next (I : Dipped r α c b l g k f a R o t) (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k) (o0 : 0 ≤ o) (ht : t ≤ T) :
    Dipped r α c b l g k f a R o (t + 1) := by
  have O := K.O
  have D := O.duo
  obtain ⟨hH, hS, stay⟩ := I.views nf hf ho K M ht
  have mv : ∀ {i β}, plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β →
      (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := fun h => by rw [h]; rfl
  have rest : ∀ {i}, Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i → plc r α c (t + 1) i = plc r α c t i ∧ tgt r α c (t + 1) i = plc r α c (t + 1) i := by
    intro i hi h0
    rcases D.one t i with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · have e3 : plc r α c (t + 1) i = plc r α c t i := by rw [e1, h0, mix_self]
      exact ⟨e3, by rw [e2, h0, e3]⟩
    · exact ⟨by rw [e2], by rw [stay i hi hT, e2]⟩
  -- a move between two points below `R` stays below it
  have lt : ∀ {β A B : ℝ}, 0 ≤ β → β ≤ 1 → A < R → B < R → A + β * (B - A) < R := fun {β A B} b0 b1 hA hB => by
    rcases b1.eq_or_lt with rfl | b1
    · linarith
    · nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 hA), mul_nonneg b0 (sub_pos.2 hB).le]
  obtain ⟨k1, k2⟩ := rest (M.f0 t) I.kt
  obtain ⟨f1, f2⟩ := rest (hf t).1 I.ft
  have p := I.gp
  have q := I.gt
  have y := I.low
  have z := I.far
  have hg : (R - 1 / 4 ≤ (plc r α c (t + 1) g).2 ∧ (plc r α c (t + 1) g).2 < R) ∧ R - 1 / 4 ≤ (tgt r α c (t + 1) g).2 ∧ (tgt r α c (t + 1) g).2 < R := by
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · rw [mv e1, e2]
      exact ⟨⟨by nlinarith [p.1, q.1], lt b0 b1 p.2 q.2⟩, q⟩
    · rw [stay g (M.fg t) hT, e2]; exact ⟨p, p⟩
  have hl : ((plc r α c (t + 1) l).2 < R ∧ (tgt r α c (t + 1) l).2 < R) ∧ -o ≤ offs b (plc r α c (t + 1) l).1 ∧ -o ≤ offs b (tgt r α c (t + 1) l).1 := by
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · have e4 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by
        rw [e1]; exact offs_mix D.b0 _ _ _
      rw [mv e1, e2, e4]
      exact ⟨⟨lt b0 b1 y.1 y.2, y.2⟩, by nlinarith [z.1, z.2], z.2⟩
    · obtain ⟨h1, h2⟩ := D.symm.bad_mono hl ⟨hH, hS l⟩
      rw [e2]
      exact ⟨⟨y.1, h2.trans_lt y.1⟩, z.1, (le_min (by linarith) z.1).trans h1⟩
  exact ⟨by rw [k1]; exact I.kp, k2, by rw [f1]; exact I.fp, f2, hg.1, hg.2, hl.1, hl.2⟩

end dipped

/-- **`g` is lost for its leader**, for every even `n ≥ 6`: in the event `t` in which `g` leaves the row, seen from the service in order just before it.  The start is over in time if `g` is
above the row; and if `g` is below it and the leader `l` of its half is off its base and not sent to the signal point of `g`. -/
theorem left_ends6 (K : Base6 r α c e b b' l l' g a H N J x₀ T) (M : Nook r α c b g k)
    (h : Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) g (plc r α c t g)) R)
    (hg : (plc r α c t g).2 = R ∧ |(tgt r α c t g).2 - R| ≤ 1 / 4)
    (h5 : ∀ j, j ≠ g → Inner w.1.n (plc r α c t j).1 → Own b (plc r α c t j).1 → (plc r α c t j).2 = R) (h1 : (plc r α c (t + 1) g).2 ≠ R)
    (hc : R < (plc r α c (t + 1) g).2 ∨ (plc r α c (t + 1) l ≠ (b, R) ∧ tgt r α c (t + 1) l ≠ signalFor w.1.col (plc r α c (t + 1)) b R g))
    (hE : r.EpochsBetween (J + (N + 2) + 1) (t + 1) T) : False := by
  have D := K.O.duo
  obtain ⟨mv, L⟩ := offRow_of_order K M h hg h5 h1
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  swap
  · exact offRow_above_ends K M L hgt hE
  obtain ⟨p0, p1⟩ := hc.resolve_left (not_lt.2 hlt.le)
  obtain ⟨f, nf, hf, f1, f2⟩ := other_rests K M h hg.1
  obtain ⟨s, s', s0, ss, s1, l1, l2⟩ := L.ray
  have on : OnCol w.1.n (plc r α c (t + 1) g).1 := ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells (t + 1)) (M.fg (t + 1))⟩
  obtain ⟨s₂, a₂, d, hs₂, ha₂, hd, hsq, hsg, e1⟩ := sig_form (D.lead (t + 1)).1 on (M.og (t + 1)) (M.fg (t + 1)).foll (rk_pos (mem_palette w.1.col g)) (rk_le (palette w.1.col) (w.1.col g))
  have hS2 : (signalFor w.1.col (plc r α c (t + 1)) b R g).2 = R - d := congrArg Prod.snd (e1 R)
  have same : ∀ τ, signalFor w.1.col (plc r α c τ) b R g = signalFor w.1.col (plc r α c (t + 1)) b R g := fun τ => by
    unfold signalFor; rw [D.column τ (M.fg (t + 1))]
  have way : ∀ q : ℝ, offs b (onWay b R (signalFor w.1.col (plc r α c (t + 1)) b R g) q).1 = q * offs b (signalFor w.1.col (plc r α c (t + 1)) b R g).1 := fun q => by
    rw [SevenReturns.offs_end D.b0, SevenReturns.offs_end D.b0]
    show Real.sign b * (b + q * (_ - b) - b) = _
    ring
  have A0 : offs b (signalFor w.1.col (plc r α c (t + 1)) b R g).1 < 0 := inside_sig K M (t + 1)
  have high : ∀ q : ℝ, 0 < q → (onWay b R (signalFor w.1.col (plc r α c (t + 1)) b R g) q).2 < R := fun q hq => by
    show R + q * ((signalFor w.1.col (plc r α c (t + 1)) b R g).2 - R) < R
    rw [hS2]; nlinarith [mul_pos hq hd]
  have hs0 : 0 < s := lt_of_le_of_ne s0 fun h => p0 (by rw [l1, ← h, onWay_zero])
  have hs1 : s' < 1 := lt_of_le_of_ne s1 fun h => p1 (by rw [l2, h, onWay_one])
  have h0 := L.half k M.n0 (M.f0 _) (M.o0 _)
  have p := abs_le.1 L.gp
  have q := abs_le.1 L.gt
  have h2 : (tgt r α c (t + 1) g).2 < R := by
    by_contra h
    have := mul_nonneg (sub_nonneg.2 hlt.le) (sub_nonneg.2 (not_lt.1 h))
    linarith [L.side]
  obtain ⟨β, -, -, m1, m2⟩ := mv f
  have m3 : plc r α c (t + 1) f = plc r α c t f := by rw [m1, f1, mix_self]
  obtain ⟨A, hA⟩ : ∃ A, A = -offs b (signalFor w.1.col (plc r α c (t + 1)) b R g).1 := ⟨_, rfl⟩
  have A1 : 0 < A := by linarith
  have ho : ∀ τ, offs b (signalFor w.1.col (plc r α c τ) b R g).1 < -(s' * A) := fun τ => by rw [same]; nlinarith
  have o0 : 0 ≤ s' * A := mul_nonneg (s0.trans ss) A1.le
  have I : Dipped r α c b l g k f a R (s' * A) (t + 1) := by
    refine ⟨h0.1, h0.2, by rw [m3]; exact f2, by rw [m2, f1, m3], ⟨by linarith [p.1], hlt⟩, ⟨by linarith [q.1], h2⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [l1]; exact high _ hs0
    · rw [l2]; exact high _ (hs0.trans_le ss)
    · rw [l1, way]; nlinarith
    · rw [l2, way]; nlinarith
  have all : ∀ τ, t + 1 ≤ τ → τ ≤ T → Dipped r α c b l g k f a R (s' * A) τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => I
    | succ τ hτ ih => exact fun h => (ih (by omega)).next nf hf ho K M o0 (by omega)
  refine blind_ends (R := R) K M (fun τ t1 t2 => ?_) hE
  have V := (all τ t1 t2).views nf hf ho K M t2
  exact ⟨(all τ t1 t2).kp, V.1, V.2.1 l⟩

/-- **From `Begins`, for the half of `g`**, even `n ≥ 6`: within one epoch `g` leaves the row; then it is below the row, and the place of its leader `l` is still `(b, R)`, or `l` is sent to the
signal point of `g`. -/
theorem below_of_half (K : Base6 r α c e b b' l l' g a H N J x₀ T) (og : Own b (x₀ g).1) (C : NextToBase x₀ g) (B : Begins r α c g R s)
    (hE : r.EpochsBetween (J + (N + 2) + 2) s T) :
    ∃ τ, s < τ ∧ τ ≤ T ∧ Own b (plc r α c τ g).1 ∧ OffRow r α c b l g R τ ∧ (plc r α c τ g).2 < R ∧
      (plc r α c τ l = (b, R) ∨ tgt r α c τ l = signalFor w.1.col (plc r α c τ) b R g) := by
  obtain ⟨k, M⟩ := nook_ex K og C
  obtain ⟨v, E₁, E₂⟩ := hE
  have hv := epochs_le E₂
  obtain ⟨t, h1, h2, h3, h4, h5, h6⟩ := order_of_begins6 K M B E₁ hv
  refine ⟨t + 1, by omega, by omega, M.og _, (offRow_of_order K M h3 h4 h5 h6).2, ?_⟩
  by_contra hno
  refine left_ends6 K M h3 h4 h5 h6 ?_ (epochs_earlier h2 E₂)
  by_contra hc
  rw [not_or, not_and_or, not_not, not_not] at hc
  exact hno ⟨lt_of_le_of_ne (not_lt.1 hc.1) h6, hc.2⟩

/-- **From a last step at rest, for every even `n ≥ 6`**: the start is over in time, or at some time the follower `g` has left the row DOWNWARDS with its old target, during the service of the
leader `p` of its half, and `p` is still at `(β, R)` or is sent to the signal point of `g`. -/
theorem over_or_below_of_restStep6 (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (h : SevenLooseInner.LastStep r α c t)
    (hE : r.EpochsBetween (J + N + 8 + sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ g a β p R τ, t < τ ∧ τ ≤ T ∧ a ≠ w.1.col g ∧ (∀ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → w.1.col i = a) ∧
      Leads (plc r α c τ) β p ∧ Own β (plc r α c τ g).1 ∧ OffRow r α c β p g R τ ∧ (plc r α c τ g).2 < R ∧
      (plc r α c τ p = (β, R) ∨ tgt r α c τ p = signalFor w.1.col (plc r α c τ) β R g) := by
  rcases over_or_begins_of_restStep6 D hn hF hH hN hJ h0 hb h hE with h | ⟨g, a, R, s, K, C, h1, -, B, E⟩
  · exact .inl h
  have one : ∀ τ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → w.1.col i = a := fun τ i hi hi' => K.one i hi (D.inner 0 hi')
  have E := epochs_fewer (a' := J + (N + 2) + 2) E (by unfold sunkEpochs; omega)
  have ho : Own b (plc r α c t g).1 ∨ Own b' (plc r α c t g).1 := by
    by_contra hno
    rw [not_or] at hno
    exact D.ne (not_own_one (D.lead 0).1 (D.lead' 0).1 hno.1 hno.2)
  rcases ho with ho | ho
  · obtain ⟨τ, h2, h3, h4, h5, h6, h7⟩ := below_of_half K ho C B E
    exact .inr ⟨g, a, _, l, R, τ, h1.trans_lt h2, h3, K.ne, one τ, D.lead τ, h4, h5, h6, h7⟩
  · obtain ⟨τ, h2, h3, h4, h5, h6, h7⟩ := below_of_half K.symm ho C B E
    exact .inr ⟨g, a, _, l', R, τ, h1.trans_lt h2, h3, K.ne, one τ, D.lead' τ, h4, h5, h6, h7⟩

end time

end SevenLastSixLeft
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
