module

public import MobilityMatters.Survey.Separation.Async.SevenLooseHalt
public import MobilityMatters.Survey.Separation.Async.SevenSixService

@[expose] public section

/-!
# Loose even teams: after a halt the start is over, for all colourings

Hub task 7489, after 7483 (`SevenLooseHalt.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots
without memory in the asynchronous scheduler (ASYNCH).  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result**: item 1 of the
task is proved in full, item 2 only for robots at rest or with allowed old targets, items 3 and 4 are open.

A **halt** (`SevenLooseInner.Halt`): all robots rest, all leaders are exactly on their base columns, one of them looks and sees a final phase.  `SevenLooseHalt.over_of_halt` bounds the
time after a halt for `Varied` teams, which have at least ten robots.

## Results

1. **After a halt the start is over within `haltEpochs` epochs** (`over_after_halt`): every even team of at least six robots, all colourings, no `Varied`.
2. **From the start, for the same teams, the case of a halt is gone** (`start_over_or_lastStep`): within `boundLast + haltEpochs` epochs the start is over, or there is a last step.
3. **Last steps at rest**, all leaders on their base columns: the step of a leader (`over_of_leadStep`) and the step of a follower that reads its true colour (`over_of_call`).
4. **Old targets allowed** (`over_of_fit`): the same bound from any time at which the followers are off their rows, with place and target, only as true callers and by at most `1/4`.

## Why

Let `Ξ` be the reading of the leader `l` at the halt, and `a` the colour that it takes for its own.  In an open halt `a` is wrong (`wrong_colour`).  Each off-row follower calls a leader.
* **Case 1: some off-row follower `g` calls `l`**, under the wrong colour `a`.  Then no follower ever moves (`held_frozen`): a follower moves only under a reading in which all off-row
  followers are true callers, and the followers alone fix the reading (`reads_eq`).  The other leader sees the true colour of `l`, so it never has a good view.  Each of its looks
  brings it down by a least move (`Hold.blind`), until the start ends (`Hold.blind_end`).
* **Case 2: every off-row follower is a true caller.**  This lasts (`held_fit`): only true callers leave their rows, by at most `1/4`.  Some follower calls nobody, so the reading
  lasts too (`reading_kept`).  If followers have the colours of both leaders, no good view lets a leader rise (`final_look`), and each look without a good view brings a leader down by a
  least move.  So there are at most `2 J` such looks (`Hold.pair_end`); a stretch of `44 size` epochs without one is over by `SevenSixService.over_of_final_six`.
  If no follower has the colour of some leader, both leaders have one colour, all followers are on their rows, and the halt is over at once (`final_absent`).
* In both cases a leader goes out only by a look without a good view, and then `Opn.outside_end` ends the start.

**The quantity that falls**: in case 1 the target height of the blind leader, in case 2 the sum of the target heights of both leaders.

## The search

Before the proof, with a program outside the library (evidence, no proof): all halts with special stop heights, exact arithmetic modulo a prime, all states after them, none cut.

| Robots, colours | Halts | Over at once | Open states |
|---|---|---|---|
| 6, 2 | 13940 | 4154 | 225894 |
| 6, 3 | 22086 | 9738 | 277742 |
| 8, 2 | 78132 | 25906 | 1071682 |

In no open state is a leader inside, a follower more than `1/4` from its row under the reading of the halt, or a view that of a service; no open state is stuck.

## Status

`D : Duo` is an admitted run, even `n ≥ 5`, two colours, the two leaders.  *Frame* is `hF : IsFrame`.  *Low* is `hH`: in the frame each leader is at most `H` above each follower.
*Size* is `hN`, a lower bound for the number `N`, and `hJ`, one for the number `J`.  *Epochs* is `hE`: that many epochs follow, up to `T`; the conclusion is `Over` at some time `u ≤ T`,
which may be before `t`.  *Rest* is `h0 : tgt = plc`; *home* is `hb`: all leaders are on their base columns.

| Statement (with its hypotheses) | Status |
|---|---|
| Item 1: `over_after_halt` (`D`, `6 ≤ n`, frame, low, sizes, `h : Halt`, epochs) | PROVED here, all colourings |
| `start_over_or_lastStep` (`D`, `6 ≤ n`, frame, low, sizes, `W` each leader inside or on its base column in the frame, epochs) | PROVED here, all colourings |
| Item 2, a leader: `over_of_leadStep` (`D`, `6 ≤ n`, frame, low, sizes, rest, home, `hp`, `hl`, `hS` a leader looks and has a good view, epochs) | PROVED here, all colourings |
| Item 2, a follower: `over_of_call` (`D`, `6 ≤ n`, frame, low, sizes, rest, home, `hc` the follower moves, `hg` it reads its true colour, `hL` the leaders are at most `R` above the reading, epochs) | PROVED here, all colourings |
| Item 2, old targets: `over_of_fit` (`D`, `6 ≤ n`, frame, low, sizes, `hP` followers have the colours of both leaders, `hb` leaders home with their targets and at most `R` above `Ξ`, `hf` places and targets of followers allowed by `Fit`, epochs) | PROVED here |
| `reads_eq` (`h : Team`, `hc : Cells`, `6 ≤ n`, `n` even, two readings `R`, `R'` of the followers) | PROVED here |
| Item 2, a last step while some robot has any other old target, or after a follower took a wrong own colour | OPEN |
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

namespace SevenHaltSix

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix offs_end)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (lev seenBy mem_seenBy off_lev final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseInner (Halt LastStep boundLast start_over_or_last)
open SevenLooseHalt (inner_of ne_of one_colour wrong_colour quiet_of)
open SevenSeenService (halfOf far mem_half)
open SevenLooseHalves (nearest_ex)
open SevenOver (HomeX WaitX)

/-! ## One view -/

section static

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β Ξ Ξ' ρ : ℝ} {l l' p i f g : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- For even `n` only one follower is the closest to a base. -/
theorem only_one (h : Team x col e) (ho : ¬ Odd n) (hb : Base n β) (hf : Foll n (x f).1) (hg : Foll n (x g).1)
    (h1 : |(x f).1 - β| ≤ |(x g).1 - β|) (h2 : |(x g).1 - β| ≤ |(x f).1 - β|) : f = g :=
  h.foll_inj hf hg (dist_one ho hb (h.onCol hf) (h.onCol hg) (le_antisymm h1 h2))

/-- Two followers on one height, both within `1/4` of their rows, have one colour. -/
theorem level_colour (h1 : |gap col x Ξ f| ≤ 1 / 4) (h2 : |gap col x Ξ g| ≤ 1 / 4) (hh : (x f).2 = (x g).2) : col f = col g := by
  refine rk_eq_of_mem (mem_palette col f) (mem_palette col g) (SevenSeenInside.same_row (Ξ := Ξ) (y := (x f).2) ?_ ?_)
  · rw [show (x f).2 + (rk (palette col) (col f) : ℝ) + 1 / 2 - Ξ = gap col x Ξ f by unfold gap rowOf row; ring]; exact h1
  · rw [show (x f).2 + (rk (palette col) (col g) : ℝ) + 1 / 2 - Ξ = gap col x Ξ g by rw [hh]; unfold gap rowOf row; ring]; exact h2

/-- **What a follower that moves has read**, with both leaders on their base columns: it knows its own colour, and for some height `Ξ + d` every follower that is not on its
row is the true caller of a leader, with the right sign, and all these have one colour. -/
theorem foll_reads (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (hg : |gap col x Ξ i| ≤ 1 / 4) (h3 : ∃ f, f ≠ i ∧ Foll n (x f).1 ∧ gap col x Ξ f = 0) :
    z = x i ∨ ∃ d : ℝ, (∀ f, Foll n (x f).1 → gap col x Ξ f ≠ d →
        ∃ β p, Leads x β p ∧ Caller col x β p f ∧ Towards x β f (gap col x Ξ f - d)) ∧
      (∀ f g, Foll n (x f).1 → Foll n (x g).1 → gap col x Ξ f ≠ d → gap col x Ξ g ≠ d → col f = col g) ∧
      ∀ f, Foll n (x f).1 → |gap col x Ξ f - d| ≤ 1 / 4 := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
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
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c', hc', X, hRd, hS⟩ | ⟨-, ht⟩⟩⟩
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
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), c') Q := ⟨_, rfl⟩
  rw [← hWd] at hRd hS
  obtain ⟨⟨⟨-, hP, -⟩, hLone⟩, -, -⟩ := hRd
  have hLg : z = x i ∨ Legit n (palette col) W X := by
    rcases hS with ⟨-, ht⟩ | ⟨hLg, -⟩
    · exact .inl (stay ht)
    · exact .inr (by_contra fun h => hLg ⟨ho, h⟩)
  rcases hLg with hz | hLg
  · exact .inl hz
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), c') ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x Ξ f - (X + (x i).2 - Ξ) := fun f => by
    unfold off gap rowOf row lower; ring
  -- the own colour is the true one
  obtain rfl : c' = col i := by
    obtain ⟨f, hfi, hf, hg0⟩ := h3
    have h1 := (hP _ (mem hfi) hf).1
    rw [offs f, hg0] at h1
    have h2 : |(0 : ℝ) - row X (rk (palette col) c')| ≤ 1 / 4 := (hP _ own hi).1
    refine rk_eq_of_mem hc' (mem_palette col i) ?_
    have h4 : gap col x Ξ i = (x i).2 - Ξ + rk (palette col) (col i) + 1 / 2 := by unfold gap rowOf row; ring
    rw [h4] at hg
    unfold row at h2
    obtain ⟨p1, p2⟩ := abs_le.1 h1
    obtain ⟨p3, p4⟩ := abs_le.1 h2
    obtain ⟨p5, p6⟩ := abs_le.1 hg
    rcases Nat.lt_trichotomy (rk (palette col) c') (rk (palette col) (col i)) with hlt | h | hlt
    · have : (rk (palette col) c' : ℝ) + 1 ≤ rk (palette col) (col i) := by exact_mod_cast hlt
      linarith
    · exact h
    · have : (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) c' := by exact_mod_cast hlt
      linarith
  have hW : ∀ j, (lower (x i).2 x j, col j) ∈ W := fun j => by
    by_cases hj : j = i
    · rw [hj]
      have : lower (x i).2 x i = ((x i).1, (0 : ℝ)) := by unfold lower; rw [sub_self]
      rw [this]; exact own
    · exact mem hj
  have ne0 : ∀ {f}, gap col x Ξ f ≠ X + (x i).2 - Ξ → off (palette col) X (lower (x i).2 x f, col f) ≠ 0 := fun hf => by
    rw [offs]; exact sub_ne_zero.2 hf
  refine .inr ⟨X + (x i).2 - Ξ, fun f hf hne => ?_, fun f g hf hg h1 h2 => hLone _ (hW f) _ (hW g) hf hg (ne0 h1) (ne0 h2),
    fun f hf => by have := (hP _ (hW f) hf).1; rwa [offs f] at this⟩
  obtain ⟨β, hC⟩ := (hP _ (hW f) hf).2 (ne0 hne)
  obtain ⟨p, hp⟩ := h.lead_ex hC.1
  have hpc : col p = col f := hLg _ (hW f) hf β hC _ (hW p) (h.lead_near hp)
  refine ⟨β, p, hp, ⟨hf, hpc.symm, fun f' hf' hc => hC.2.1 _ (hW f') hf' (hc.trans hpc)⟩, ?_⟩
  have := hC.2.2
  rw [offs f] at this
  exact this

/-- **A good view is final** if the leaders are on their base columns and all followers are within `1/4` of their rows under some height. -/
theorem final_of_good (h : Team x col e) (home : ∀ b l, Leads x b l → (x l).1 = b) (near : ∀ f, Foll n (x f).1 → |gap col x Ξ f| ≤ 1 / 4)
    (hp : Leads x β p) (hS : Snd col x p) : ∃ a ∈ palette col, ∃ Ξ', InFinal n (palette col) (seenBy col x p a) Ξ' := by
  obtain ⟨a, ha, -, X, hX | hX⟩ := hS
  swap
  · exact ⟨a, ha, X, hX⟩
  refine ⟨a, ha, X, ?_⟩
  obtain ⟨⟨q, hq, q', hq', hf, hf', hne⟩, hG, hR⟩ := hX
  have fp : ∀ {k}, Foll n (x k).1 → k ≠ p := fun hk e' => h.not_foll hp (e' ▸ hk)
  have form : ∀ q ∈ seenBy col x p a, Foll n q.1.1 → ∃ k, Foll n (x k).1 ∧ q = (x k, col k) := fun q hq hf => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨k, hf, by simp [fp hf]⟩
  have good : ∀ k, Foll n (x k).1 → (x k).2 = X ∨ gap col x X k = 0 := fun k hk => by
    rcases hG _ (mem_seenBy (fp hk)) hk with (h1 | h1) | ⟨β', hβ, hog, -, q₁, hq₁, hw, h1⟩
    · exact .inl h1
    · exact .inr (sub_eq_zero.2 h1)
    · exfalso
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq₁
      have h2 := home β' j ⟨hβ, hw⟩
      exact SevenMixed.sig_off hβ (h.onCol hk) hog hk (rk_pos (mem_palette col k)) (rk_le _ _) ((congrArg Prod.fst h1).symm.trans h2)
  have right : ∀ k, Foll n (x k).1 → gap col x X k = 0 := by
    intro k hk
    refine (good k hk).resolve_left fun hkX => ?_
    by_cases hr : ∃ j, Foll n (x j).1 ∧ gap col x X j = 0
    · obtain ⟨j, hj, hr⟩ := hr
      have h1 := abs_le.1 (near j hj)
      have h2 := abs_le.1 (near k hk)
      have h3 : (0 : ℝ) ≤ rk (palette col) (col k) := Nat.cast_nonneg _
      have h4 : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
      unfold gap rowOf row at h1 h2 hr
      linarith [h1.1, h1.2, h2.1, h2.2]
    · obtain ⟨j, hj, rfl⟩ := form q hq hf
      obtain ⟨j', hj', rfl⟩ := form q' hq' hf'
      have h1 := (good j hj).resolve_right fun h => hr ⟨j, hj, h⟩
      have h2 := (good j' hj').resolve_right fun h => hr ⟨j', hj', h⟩
      exact hne (level_colour (near j hj) (near j' hj') (h1.trans h2.symm))
  have off0 : ∀ q ∈ seenBy col x p a, Foll n q.1.1 → off (palette col) X q = 0 := fun q hq hf => by
    obtain ⟨k, hk, rfl⟩ := form q hq hf
    exact right k hk
  refine ⟨fun q hq hf => ⟨by rw [off0 q hq hf, abs_zero]; norm_num, fun hn => absurd (off0 q hq hf) hn⟩, fun β' hβ q hq hw => ?_⟩
  exact .inr (.inr (.inr ⟨fun q hq hf => sub_eq_zero.1 (off0 q hq hf), .inl (hR β' hβ q hq hw)⟩))

/-- **The reading of a leader is kept** by two followers on their rows that are the closest ones of no leader's colour. -/
theorem reading_kept (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p a) Ξ') (hne : f ≠ g)
    (hf : Foll n (x f).1) (hg : Foll n (x g).1) (f0 : gap col x Ξ f = 0) (g0 : gap col x Ξ g = 0) (nf : ∀ β p, Leads x β p → ¬ Caller col x β p f)
    (ng : ∀ β p, Leads x β p → ¬ Caller col x β p g) : Ξ' = Ξ := by
  by_contra hX
  have fp : ∀ {k}, Foll n (x k).1 → k ≠ p := fun hk e' => h.not_foll hp (e' ▸ hk)
  have inn : ∀ {k}, Foll n (x k).1 → Inner n (x k).1 := fun hk _ hb hw => h.not_foll ⟨hb, hw⟩ hk
  have key : ∀ k, Foll n (x k).1 → gap col x Ξ k = 0 → (∀ β p, Leads x β p → ¬ Caller col x β p k) →
      a = col k ∧ ∀ j, Foll n (x j).1 → col j = col k → |(x k).1 - β| ≤ |(x j).1 - β| := by
    intro k hk k0 nk
    have hl : lev col x k ≠ Ξ' := by
      have := lev_gap (col := col) (x := x) (i := k) (Ξ := Ξ)
      intro h'
      rw [k0, h'] at this
      exact hX (sub_eq_zero.1 this)
    obtain ⟨β₁, q, hq, hc, hcl, -⟩ := final_off hI (inn hk) (fp hk) hl
    by_cases hqp : q = p
    · subst hqp
      obtain rfl := h.lead_base hq hp
      rw [ite_eq_left rfl] at hc
      exact ⟨hc, fun j hj hjk => hcl j (fp hj) (inn hj) hjk⟩
    · rw [ite_eq_right hqp] at hc
      exact absurd ⟨hk, hc.symm, fun j hj hjk => hcl j (fp hj) (inn hj) (hjk.trans hc)⟩ (nk β₁ q hq)
  obtain ⟨c1, k1⟩ := key f hf f0 nf
  obtain ⟨c2, k2⟩ := key g hg g0 ng
  exact hne (only_one h ho hp.1 hf hg (k1 g hg (c2.symm.trans c1)) (k2 f hf (c1.symm.trans c2)))

/-- **The good look of a leader on its base column**: the target is on this column, and not above the place if followers have the colours of both leaders. -/
theorem final_look (h : Team x col e) (ho : ¬ Odd n) (hl : Leads x b i) (home : ∀ b l, Leads x b l → (x l).1 = b) (hT : Turn col x i ρ z)
    (hW : ¬ ∃ H, WaitX x H) (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x i a) Ξ)
    (hex : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0) :
    z.1 = b ∧ ((∀ β p, Leads x β p → ∃ f, Foll n (x f).1 ∧ col f = col p) → z.2 ≤ (x i).2) := by
  have hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1 := fun β p hp => by
    rw [home β p hp]
    unfold Outside
    split_ifs with hb
    · rw [hb, abs_zero]; norm_num
    · rw [sub_self, mul_zero]; exact lt_irrefl _
  have hH : ¬ ∃ H, HomeX x H := by
    rintro ⟨H, -, -, β, p, hp, hne⟩
    exact hne (home β p hp)
  have hib := home b i hl
  obtain ⟨zt, β, b0, b1, hz, -, hcase⟩ := SevenSeenOver.lead_go h ho hl hT hH hW hin ha hI hex
  have fst : zt.1 = b → z.1 = b := fun hzt => by rw [hz]; show (x i).1 + β * (zt.1 - (x i).1) = b; rw [hzt, hib]; ring
  have snd : zt.2 ≤ (x i).2 → z.2 ≤ (x i).2 := fun hzt => by
    rw [hz]; show (x i).2 + β * (zt.2 - (x i).2) ≤ _
    linarith [mul_nonpos_of_nonneg_of_nonpos b0 (sub_nonpos.2 hzt)]
  have fp : ∀ {k}, Foll n (x k).1 → k ≠ i := fun hk e' => h.not_foll hl (e' ▸ hk)
  have inn : ∀ {k}, Foll n (x k).1 → Inner n (x k).1 := fun hk _ hb hw => h.not_foll ⟨hb, hw⟩ hk
  rcases hcase with ⟨hoff | ⟨b', l', hl', -, hab⟩, rfl⟩ | ⟨-, h1, hcase⟩
  · exact absurd hib hoff
  · exact ⟨fst rfl, fun hpr => by obtain ⟨f, hf, hc⟩ := hpr b' l' hl'; exact absurd hc (hab f hf)⟩
  refine ⟨fst h1, fun hpr => snd ?_⟩
  have hplace := SevenSeenOver.home_place h (fun f hf => fp hf) hI hl hib
  simp only [ite_true] at hplace
  -- a follower with a complete call for `b` has the guessed colour
  have full : ∀ f, Foll n (x f).1 → SevenSeenOver.Full col x b Ξ f → col f = a := by
    intro f hf hF
    have g0 : gap col x Ξ f ≠ 0 := by rcases hF with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
    have ht : Towards x b f (gap col x Ξ f) := by
      rcases hF with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact .inl ⟨by rw [h']; norm_num, h⟩
      · exact .inr ⟨by rw [h']; norm_num, h⟩
    obtain ⟨β₁, q, hq, hc, -, hs⟩ := final_off hI (inn hf) (fp hf) (by rw [← sub_ne_zero, lev_gap]; exact g0)
    have hs : Towards x β₁ f (gap col x Ξ f) := by
      rw [← lev_gap]
      exact hs.imp (fun h => ⟨sub_neg.2 h.1, h.2⟩) fun h => ⟨sub_pos.2 h.1, h.2⟩
    obtain rfl := h.towards_one hq.1 hl.1 hf hs ht (mul_self_pos.2 g0)
    obtain rfl := h.lead_one hq hl
    rw [ite_eq_left rfl] at hc
    exact hc.symm
  have pres : ∃ f, Foll n (x f).1 ∧ col f = a := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    rcases h.foll_or j with hj | ⟨β', hj⟩
    · exact ⟨j, hj, rfl⟩
    · exact hpr β' j hj
  rcases hcase with ⟨f, hf, hF, h2⟩ | ⟨hno, ⟨h2, -⟩ | ⟨h2, hrow⟩⟩
  · rw [h2]
    have hfa := full f hf hF
    have hle : rowOf col Ξ f ≤ Ξ := (rowOf_le col Ξ f).trans (by linarith)
    have e1 : rowOf col Ξ f = row Ξ (rk (palette col) a) := by unfold rowOf; rw [hfa]
    rcases hplace with ⟨h3, -⟩ | h3 | ⟨h3, -⟩ | ⟨h3, -⟩
    · rw [h3, e1]
    · rw [h3]; exact hle
    · rw [e1]; exact h3
    · exact absurd (by rw [ite_eq_right (fp hf)]; exact hfa) (h3 f hf)
  · rw [h2]
  · rw [h2]
    rcases hplace with ⟨h3, -⟩ | h3 | ⟨-, -, f, hf, hc, hC, hq⟩ | ⟨h3, -⟩
    · exact absurd h3 (hrow _ (rk_pos ha) (rk_le _ _))
    · exact h3.ge
    · refine absurd ⟨f, hf, ?_⟩ hno
      rw [ite_eq_right (fp hf)] at hC hq
      have hq : |gap col x Ξ f| = 1 / 4 := hq
      rcases hC.2.2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · have h4 : gap col x Ξ f < 0 := h4
        exact .inl ⟨h5, by rw [abs_of_neg h4] at hq; linarith⟩
      · have h4 : 0 < gap col x Ξ f := h4
        exact .inr ⟨h5, by rw [abs_of_pos h4] at hq; exact hq⟩
    · obtain ⟨f, hf, hc⟩ := pres
      exact absurd (by rw [ite_eq_right (fp hf)]; exact hc) (h3 f hf)

/-- The height `v` above its row is allowed for the follower `f`: at most `1/4`, and not `0` only if `f` calls a leader of its colour, being the closest one. -/
def Fit (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (f : Fin n) (v : ℝ) : Prop :=
  |v| ≤ 1 / 4 ∧ (v ≠ 0 → ∃ β p, Leads x β p ∧ Caller col x β p f ∧ Towards x β f v)

theorem Fit.zero : Fit col x f 0 := ⟨by rw [abs_zero]; norm_num, fun h => absurd rfl h⟩

theorem Fit.same (h : Team x col e) (h' : Team x' col e) {v : ℝ} (hF : Fit col x f v) : Fit col x' f v := by
  refine ⟨hF.1, fun hv => ?_⟩
  obtain ⟨β, p, hp, hc, ht⟩ := hF.2 hv
  refine ⟨β, p, (h.same_lead h').2 hp, h.same_caller h' hc, ?_⟩
  unfold Towards at ht ⊢
  rwa [h.same_abs h' hc.1]

/-- On the way between two allowed heights all heights are allowed. -/
theorem Fit.mix {v d s : ℝ} (hv : Fit col x f v) (hd : Fit col x f d) (s0 : 0 ≤ s) (s1 : s ≤ 1) : Fit col x f (v + s * (d - v)) := by
  obtain ⟨p1, p2⟩ := abs_le.1 hv.1
  obtain ⟨p3, p4⟩ := abs_le.1 hd.1
  have e1 : v + s * (d - v) = (1 - s) * v + s * d := by ring
  have s2 : 0 ≤ 1 - s := sub_nonneg.2 s1
  refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, fun hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have : v < 0 ∨ d < 0 := by
      by_contra hcon
      push Not at hcon
      rw [e1] at hneg
      linarith [mul_nonneg s2 hcon.1, mul_nonneg s0 hcon.2]
    rcases this with h | h
    · obtain ⟨β, p, hp, hc, ht⟩ := hv.2 h.ne
      exact ⟨β, p, hp, hc, .inl ⟨hneg, (ht.resolve_right fun h' => absurd h'.1 h.le.not_gt).2⟩⟩
    · obtain ⟨β, p, hp, hc, ht⟩ := hd.2 h.ne
      exact ⟨β, p, hp, hc, .inl ⟨hneg, (ht.resolve_right fun h' => absurd h'.1 h.le.not_gt).2⟩⟩
  · have : 0 < v ∨ 0 < d := by
      by_contra hcon
      push Not at hcon
      rw [e1] at hpos
      linarith [mul_nonpos_of_nonneg_of_nonpos s2 hcon.1, mul_nonpos_of_nonneg_of_nonpos s0 hcon.2]
    rcases this with h | h
    · obtain ⟨β, p, hp, hc, ht⟩ := hv.2 h.ne'
      exact ⟨β, p, hp, hc, .inr ⟨hpos, (ht.resolve_left fun h' => absurd h'.1 h.le.not_gt).2⟩⟩
    · obtain ⟨β, p, hp, hc, ht⟩ := hd.2 h.ne'
      exact ⟨β, p, hp, hc, .inr ⟨hpos, (ht.resolve_left fun h' => absurd h'.1 h.le.not_gt).2⟩⟩

/-- **A look of a follower keeps its height allowed.** -/
theorem fit_look (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (hF : Fit col x i (gap col x Ξ i)) (h3 : ∃ f, f ≠ i ∧ Foll n (x f).1 ∧ gap col x Ξ f = 0 ∧ ∀ β p, Leads x β p → ¬ Caller col x β p f) :
    Fit col x i (z.2 - rowOf col Ξ i) := by
  rcases SevenSeenOver.foll_go h ho hi hT home hF.1 h3 with rfl | ⟨β, d, b0, b1, hz, hd⟩
  · exact hF
  have e1 : z.2 - rowOf col Ξ i = gap col x Ξ i + β * (d - gap col x Ξ i) := by
    rw [hz]; unfold gap; ring
  rw [e1]
  refine hF.mix ?_ b0 b1
  rcases hd with ⟨rfl, ⟨β', p, hp, hO⟩, -⟩ | ⟨rfl, ⟨β', p, hp⟩, hno, -⟩ | ⟨rfl, -⟩
  · exact ⟨by norm_num [abs_of_pos], fun _ => ⟨β', p, hp.1, hp.2.1, .inl ⟨by norm_num, hO⟩⟩⟩
  · exact ⟨by norm_num [abs_of_pos], fun _ => ⟨β', p, hp.1, hp.2.1, .inr ⟨by norm_num, hno β' p hp⟩⟩⟩
  · exact .zero

/-- An even team of at least six robots has a follower other than three given robots. -/
theorem foll_ne (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (i j k : Fin n) : ∃ p, p ≠ i ∧ p ≠ j ∧ p ≠ k ∧ Foll n (x p).1 := by
  obtain ⟨l, hl⟩ := h.lead_ex ((base_even ho).2 (.inl rfl))
  obtain ⟨l', hl'⟩ := h.lead_ex ((base_even ho).2 (.inr rfl))
  obtain ⟨p, hp⟩ : ∃ p, p ∉ ({i, j, k, l, l'} : Finset (Fin n)) := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (Fin n)) ⊆ {i, j, k, l, l'} := fun p _ => hcon p
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_five
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  refine ⟨p, hp.1, hp.2.1, hp.2.2.1, (h.foll_or p).resolve_right ?_⟩
  rintro ⟨β, hb⟩
  rcases (base_even ho).1 hb.1 with rfl | rfl
  · exact hp.2.2.2.1 (h.lead_one hb hl)
  · exact hp.2.2.2.2 (h.lead_one hb hl')

/-- **The off-row followers under `Ξ` can be called**: each is the closest one of its colour to a base, on the right side, and all have one colour.  No word about the
colours of the leaders. -/
def Reads (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop :=
  (∀ f, Foll n (x f).1 → gap col x Ξ f ≠ 0 → ∃ β, Base n β ∧ (∀ k, Foll n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|) ∧
    Towards x β f (gap col x Ξ f)) ∧
  ∀ f g, Foll n (x f).1 → Foll n (x g).1 → gap col x Ξ f ≠ 0 → gap col x Ξ g ≠ 0 → col f = col g

theorem gap_shift : gap col x Ξ' f = gap col x Ξ f - (Ξ' - Ξ) := by unfold gap rowOf row; ring

theorem towards_lev (h : (lev col x f < Ξ ∧ Own β (x f).1) ∨ (Ξ < lev col x f ∧ ¬ Own β (x f).1)) : Towards x β f (gap col x Ξ f) := by
  rw [← lev_gap]
  exact h.imp (fun h => ⟨sub_neg.2 h.1, h.2⟩) fun h => ⟨sub_pos.2 h.1, h.2⟩

theorem lev_ne (h : gap col x Ξ f ≠ 0) : lev col x f ≠ Ξ := by rwa [← sub_ne_zero, lev_gap]

theorem reads_of_final (h : Team x col e) (hp : Leads x b p) (hF : InFinal n (palette col) (seenBy col x p a) Ξ) : Reads col x Ξ := by
  refine ⟨fun f hf h0 => ?_, fun f g hf hg h1 h2 => one_colour h hp hF hg hf (lev_ne h2) (lev_ne h1)⟩
  obtain ⟨β, q, hq, -, h3, h4⟩ := final_off hF (inner_of h hf) (ne_of h hf hp) (lev_ne h0)
  exact ⟨β, hq.1, fun k hk hc => h3 k (ne_of h hk hp) (inner_of h hk) hc, towards_lev h4⟩

theorem reads_lt (h : Team x col e) (hc : Cells x e) (hn : 6 ≤ n) (ho : ¬ Odd n) (R : Reads col x Ξ) (R' : Reads col x Ξ') : ¬ Ξ < Ξ' := by
  intro hlt
  have h5 := h.n5
  have up : ∀ β, Base n β → ∃ g ∈ halfOf x β, 0 < gap col x Ξ g := by
    intro β hb
    by_contra hno
    push Not at hno
    obtain ⟨ν, _, N, q, hq, hne⟩ := nearest_ex h hc hn ho hb
    have neg : ∀ f ∈ halfOf x β, gap col x Ξ' f < 0 := fun f hf => by
      have h1 := hno f hf
      have h2 := gap_shift (col := col) (x := x) (f := f) (Ξ := Ξ) (Ξ' := Ξ')
      linarith
    have key : ∀ f ∈ halfOf x β, ∀ g ∈ halfOf x β, |(x f).1 - β| ≤ |(x g).1 - β| := by
      intro f hf g hg
      obtain ⟨f1, f2⟩ := mem_half.1 hf
      obtain ⟨g1, g2⟩ := mem_half.1 hg
      obtain ⟨β₁, hb₁, h3, h4 | h4⟩ := R'.1 f f1 (neg f hf).ne
      · rw [own_unique hb hb₁ (h.onCol f1) f2 h4.2]
        exact h3 g g1 (R'.2 g f g1 f1 (neg g hg).ne (neg f hf).ne)
      · exact absurd h4.1 (neg f hf).not_gt
    exact absurd (N.min q hq hne) (not_lt.2 (key q hq ν N.mem))
  have B : Base n (half n) := (base_even ho).2 (.inl rfl)
  have B' : Base n (-half n) := (base_even ho).2 (.inr rfl)
  obtain ⟨g, hg, l1⟩ := up _ B
  obtain ⟨g', hg', l1'⟩ := up _ B'
  obtain ⟨g1, g2⟩ := mem_half.1 hg
  obtain ⟨g1', g2'⟩ := mem_half.1 hg'
  have c1 := R.2 g' g g1' g1 l1'.ne' l1.ne'
  have k1 : |(x g).1 - -half n| ≤ |(x g').1 - -half n| := by
    obtain ⟨β, hb, h3, h4 | h4⟩ := R.1 g g1 l1.ne'
    · exact absurd h4.1 l1.not_gt
    · rcases (base_even ho).1 hb with rfl | rfl
      · exact absurd g2 h4.2
      · exact h3 g' g1' c1
  have k2 : |(x g').1 - half n| ≤ |(x g).1 - half n| := by
    obtain ⟨β, hb, h3, h4 | h4⟩ := R.1 g' g1' l1'.ne'
    · exact absurd h4.1 l1'.not_gt
    · rcases (base_even ho).1 hb with rfl | rfl
      · exact h3 g g1 c1.symm
      · exact absurd g2' h4.2
  have hpos := SevenRowGroups.half_pos h5
  have hs : ¬ Own (half n) (x g').1 := fun h' => by
    have := own_unique B B' (h.onCol g1') h' g2'
    linarith
  unfold Own at g2 hs
  have q1 := sq_le_sq.2 k1
  have q2 := sq_le_sq.2 k2
  push Not at hs
  nlinarith

/-- **One reading**, from the followers alone: every even team of at least six robots. -/
theorem reads_eq (h : Team x col e) (hc : Cells x e) (hn : 6 ≤ n) (ho : ¬ Odd n) (R : Reads col x Ξ) (R' : Reads col x Ξ') : Ξ = Ξ' :=
  le_antisymm (not_lt.1 (reads_lt h hc hn ho R' R)) (not_lt.1 (reads_lt h hc hn ho R R'))

/-- At most two followers are off their rows, so one other than `i` is on its row. -/
theorem row_two (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n)
    (R : ∀ f, Foll n (x f).1 → gap col x Ξ f ≠ 0 → ∃ β, Base n β ∧ ∀ k, Foll n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|)
    (R' : ∀ f g, Foll n (x f).1 → Foll n (x g).1 → gap col x Ξ f ≠ 0 → gap col x Ξ g ≠ 0 → col f = col g) (i : Fin n) :
    ∃ f, f ≠ i ∧ Foll n (x f).1 ∧ gap col x Ξ f = 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨p, p1, -, -, p4⟩ := foll_ne h hn ho i i i
  obtain ⟨q, q1, q2, -, q4⟩ := foll_ne h hn ho i p p
  obtain ⟨s, s1, s2, s3, s4⟩ := foll_ne h hn ho i p q
  have p0 := hno p p1 p4
  have q0 := hno q q1 q4
  have s0 := hno s s1 s4
  have one : ∀ {f g β}, Base n β → Foll n (x f).1 → Foll n (x g).1 → gap col x Ξ f ≠ 0 → gap col x Ξ g ≠ 0 →
      (∀ k, Foll n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|) → (∀ k, Foll n (x k).1 → col k = col g → |(x g).1 - β| ≤ |(x k).1 - β|) → f = g :=
    fun hb hf hg f0 g0 h1 h2 => only_one h ho hb hf hg (h1 _ hg (R' _ _ hg hf g0 f0)) (h2 _ hf (R' _ _ hf hg f0 g0))
  obtain ⟨β₁, b1, c1⟩ := R p p4 p0
  obtain ⟨β₂, b2, c2⟩ := R q q4 q0
  obtain ⟨β₃, b3, c3⟩ := R s s4 s0
  have : β₁ = β₂ ∨ β₁ = β₃ ∨ β₂ = β₃ := by
    rcases (base_even ho).1 b1 with h1 | h1 <;> rcases (base_even ho).1 b2 with h2 | h2 <;> rcases (base_even ho).1 b3 with h3 | h3 <;> first
      | exact .inl (h1.trans h2.symm)
      | exact .inr (.inl (h1.trans h3.symm))
      | exact .inr (.inr (h2.trans h3.symm))
  rcases this with rfl | rfl | rfl
  · exact q2 (one b1 q4 p4 q0 p0 c2 c1)
  · exact s2 (one b1 s4 p4 s0 p0 c3 c1)
  · exact s3 (one b2 s4 q4 s0 q0 c3 c2)

/-- Some follower other than `i` is the caller of no leader. -/
theorem free_ex (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (i : Fin n) :
    ∃ f, f ≠ i ∧ Foll n (x f).1 ∧ ∀ β p, Leads x β p → ¬ Caller col x β p f := by
  by_contra hno
  push Not at hno
  obtain ⟨p, p1, -, -, p4⟩ := foll_ne h hn ho i i i
  obtain ⟨q, q1, q2, -, q4⟩ := foll_ne h hn ho i p p
  obtain ⟨s, s1, s2, s3, s4⟩ := foll_ne h hn ho i p q
  have one : ∀ {f g β j j'}, Leads x β j → Leads x β j' → Caller col x β j f → Caller col x β j' g → f = g := fun hj hj' h1 h2 => by
    obtain rfl := h.lead_one hj hj'
    exact h.caller_one ho hj.1 h1 h2
  obtain ⟨β₁, j₁, b1, c1⟩ := hno p p1 p4
  obtain ⟨β₂, j₂, b2, c2⟩ := hno q q1 q4
  obtain ⟨β₃, j₃, b3, c3⟩ := hno s s1 s4
  have : β₁ = β₂ ∨ β₁ = β₃ ∨ β₂ = β₃ := by
    rcases (base_even ho).1 b1.1 with h1 | h1 <;> rcases (base_even ho).1 b2.1 with h2 | h2 <;> rcases (base_even ho).1 b3.1 with h3 | h3 <;> first
      | exact .inl (h1.trans h2.symm)
      | exact .inr (.inl (h1.trans h3.symm))
      | exact .inr (.inr (h2.trans h3.symm))
  rcases this with rfl | rfl | rfl
  · exact q2 (one b2 b1 c2 c1)
  · exact s2 (one b3 b1 c3 c1)
  · exact s3 (one b3 b2 c3 c2)

theorem Fit.free {v : ℝ} (hF : Fit col x f v) (hf : ∀ β p, Leads x β p → ¬ Caller col x β p f) : v = 0 := by
  by_contra hv
  obtain ⟨β, p, hp, hc, -⟩ := hF.2 hv
  exact hf β p hp hc

theorem towards_same (h : Team x col e) (h' : Team x' col e) (hf : Foll n (x f).1) {v : ℝ} (ht : Towards x β f v) : Towards x' β f v := by
  unfold Towards at ht ⊢
  rwa [h.same_abs h' hf]

theorem Reads.same (h : Team x col e) (h' : Team x' col e) (hg : ∀ f, Foll n (x f).1 → gap col x' Ξ f = gap col x Ξ f) (R : Reads col x Ξ) : Reads col x' Ξ := by
  have back : ∀ {f}, Foll n (x' f).1 → Foll n (x f).1 := fun hf => (h.same_foll h').1 hf
  refine ⟨fun f hf h0 => ?_, fun f g hf hg' h1 h2 => R.2 f g (back hf) (back hg') (by rwa [← hg f (back hf)]) (by rwa [← hg g (back hg')])⟩
  have hf₀ := back hf
  rw [hg f hf₀] at h0 ⊢
  obtain ⟨β, hb, h3, h4⟩ := R.1 f hf₀ h0
  refine ⟨β, hb, fun k hk hc => ?_, towards_same h h' hf₀ h4⟩
  rw [h.same_abs h' hf₀, h.same_abs h' (back hk)]
  exact h3 k (back hk) hc

/-! ## Heights that the followers keep -/

/-- All leaders are on their base columns, and the height of each follower above its row under `Ξ` is allowed by `K`. -/
structure AtHome (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (Ξ : ℝ) (K : Fin n → ℝ → Prop) (x : Fin n → ℝ × ℝ) : Prop where
  team : Team x col e
  cells : Cells x e
  home : ∀ b l, Leads x b l → (x l).1 = b
  fits : ∀ f, Foll n (x f).1 → K f (gap col x Ξ f)

/-- **The allowed heights `K` last while the leaders are on their base columns**, and then every final view has the reading `Ξ`. -/
structure Held (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (Ξ : ℝ) (K : Fin n → ℝ → Prop) : Prop where
  near : ∀ {f v}, K f v → |v| ≤ 1 / 4
  mix : ∀ {f v d s}, K f v → K f d → 0 ≤ s → s ≤ 1 → K f (v + s * (d - v))
  row : ∀ {x}, AtHome col e Ξ K x → ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0
  look : ∀ {x i ρ z}, AtHome col e Ξ K x → Foll n (x i).1 → Turn col x i ρ z → K i (z.2 - rowOf col Ξ i)
  read : ∀ {x β p a Ξ'}, AtHome col e Ξ K x → Leads x β p → InFinal n (palette col) (seenBy col x p a) Ξ' → Ξ' = Ξ
  noHome : ∀ {x}, Cells x e → (∀ f, Inner n (x f).1 → K f (gap col x Ξ f)) → ¬ ∃ H, HomeX x H

/-- **First case: only true callers are off their rows.** -/
theorem held_fit {x₀ : Fin n → ℝ × ℝ} (h₀ : Team x₀ col e) (hc₀ : Cells x₀ e) (hn : 6 ≤ n) (ho : ¬ Odd n)
    (hcol : ∃ f g, Foll n (x₀ f).1 ∧ Foll n (x₀ g).1 ∧ col f ≠ col g) : Held col e Ξ (Fit col x₀) where
  near h := h.1
  mix h h' s0 s1 := h.mix h' s0 s1
  row A := by
    obtain ⟨f, -, hf, hfr⟩ := free_ex A.team hn ho ⟨0, by omega⟩
    exact ⟨f, hf, ((A.fits f hf).same h₀ A.team).free hfr⟩
  look A hi hT := by
    obtain ⟨f, hfi, hf, hfr⟩ := free_ex A.team hn ho _
    exact (fit_look A.team ho hi hT A.home ((A.fits _ hi).same h₀ A.team) ⟨f, hfi, hf, ((A.fits f hf).same h₀ A.team).free hfr, hfr⟩).same A.team h₀
  read {x β p a Ξ'} A hp hI := by
    obtain ⟨f, -, hf, hfr⟩ := free_ex A.team hn ho p
    obtain ⟨g, hgf, hg, hgr⟩ := free_ex A.team hn ho f
    exact reading_kept A.team ho hp hI hgf.symm hf hg (((A.fits f hf).same h₀ A.team).free hfr) (((A.fits g hg).same h₀ A.team).free hgr) hfr hgr
  noHome hc hK := by
    rintro ⟨H, hH, -⟩
    obtain ⟨f, g, hf, hg, hne⟩ := hcol
    have hf' := Settle.same_inner h₀.n5 hc₀ hc (inner_of h₀ hf)
    have hg' := Settle.same_inner h₀.n5 hc₀ hc (inner_of h₀ hg)
    exact hne (level_colour (hK f hf').1 (hK g hg').1 ((hH f hf').trans (hH g hg').symm))

/-- **Second case: a wrong caller freezes all followers.**  The off-row follower `g` calls the base `b`, whose leader has another colour. -/
theorem held_frozen {x₀ : Fin n → ℝ × ℝ} (h₀ : Team x₀ col e) (hc₀ : Cells x₀ e) (hn : 6 ≤ n) (ho : ¬ Odd n) (R : Reads col x₀ Ξ)
    (near : ∀ f, Foll n (x₀ f).1 → |gap col x₀ Ξ f| ≤ 1 / 4) (hl : Leads x₀ b l) (hg : Foll n (x₀ g).1) (g0 : gap col x₀ Ξ g ≠ 0)
    (gb : Towards x₀ b g (gap col x₀ Ξ g)) (gl : col g ≠ col l) : Held col e Ξ fun f v => Foll n (x₀ f).1 ∧ v = gap col x₀ Ξ f := by
  have two := row_two h₀ hn ho (fun f hf h0 => (R.1 f hf h0).imp fun _ h => ⟨h.1, h.2.1⟩) R.2
  have eq : ∀ {x}, AtHome col e Ξ (fun f v => Foll n (x₀ f).1 ∧ v = gap col x₀ Ξ f) x → ∀ f, Foll n (x₀ f).1 → gap col x Ξ f = gap col x₀ Ξ f :=
    fun A f hf => (A.fits f ((h₀.same_foll A.team).2 hf)).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro f v ⟨hf, rfl⟩; exact near f hf
  · rintro f v d s ⟨hf, rfl⟩ ⟨-, rfl⟩ - -; exact ⟨hf, by ring⟩
  · intro x A
    obtain ⟨f, -, hf, h0⟩ := two g
    exact ⟨f, (h₀.same_foll A.team).2 hf, (eq A f hf).trans h0⟩
  · intro x i ρ z A hi hT
    have hi₀ := (h₀.same_foll A.team).1 hi
    obtain ⟨f, hfi, hf, h0⟩ := two i
    refine ⟨hi₀, ?_⟩
    rcases foll_reads A.team ho hi hT A.home (by rw [eq A i hi₀]; exact near i hi₀) ⟨f, hfi, (h₀.same_foll A.team).2 hf, (eq A f hf).trans h0⟩ with
      rfl | ⟨d, h1, h2, -⟩
    · exact eq A i hi₀
    exfalso
    have sh : ∀ f, gap col x (Ξ + d) f = gap col x Ξ f - d := fun f => by rw [gap_shift (Ξ := Ξ)]; ring
    have R₂ : Reads col x (Ξ + d) := by
      refine ⟨fun f hf h0 => ?_, fun f g hf hg h3 h4 => h2 f g hf hg ?_ ?_⟩
      · rw [sh] at h0 ⊢
        obtain ⟨β, p, hp, hc, ht⟩ := h1 f hf (sub_ne_zero.1 h0)
        exact ⟨β, hp.1, fun k hk hkc => hc.2.2 k hk (hkc.trans hc.2.1), ht⟩
      · rw [sh] at h3; exact sub_ne_zero.1 h3
      · rw [sh] at h4; exact sub_ne_zero.1 h4
    have h3 := reads_eq A.team A.cells hn ho (R.same h₀ A.team (eq A)) R₂
    obtain rfl : d = 0 := by linarith
    have hgx := (h₀.same_foll A.team).2 hg
    obtain ⟨β, p, hp, hc, ht⟩ := h1 g hgx (by rw [eq A g hg]; exact g0)
    rw [sub_zero, eq A g hg] at ht
    obtain rfl := A.team.towards_one hp.1 hl.1 hgx ht (towards_same h₀ A.team hg gb) (mul_self_pos.2 g0)
    obtain rfl := A.team.lead_one hp ((h₀.same_lead A.team).2 hl)
    exact gl hc.2.1
  · intro x β p a Ξ' A hp hI
    exact reads_eq A.team A.cells hn ho (reads_of_final A.team hp hI) (R.same h₀ A.team (eq A))
  · rintro x hc hK ⟨H, hH, -⟩
    obtain ⟨f, -, hf, h0⟩ := two g
    have hf' := Settle.same_inner h₀.n5 hc₀ hc (inner_of h₀ hf)
    have hg' := Settle.same_inner h₀.n5 hc₀ hc (inner_of h₀ hg)
    have e1 := (hK f hf').2
    have e2 := (hK g hg').2
    have e3 := (hH f hf').trans (hH g hg').symm
    have e4 := level_colour (by rw [e1]; exact near f hf) (by rw [e2]; exact near g hg) e3
    have e5 : gap col x Ξ f = gap col x Ξ g := by unfold gap rowOf; rw [e3, e4]
    exact g0 (by rw [← e2, ← e5, e1, h0])

/-- If no follower has the colour of a leader, and all followers are on their rows, then the view of a leader is final under its true colour as well. -/
theorem final_absent (h : Team x col e) (home : ∀ b l, Leads x b l → (x l).1 = b) (hl : Leads x b l) (hI : InFinal n (palette col) (seenBy col x l a) Ξ)
    (h0 : ∀ f, Foll n (x f).1 → gap col x Ξ f = 0) (hno : ∀ β p, Leads x β p → ∀ f, Foll n (x f).1 → col f ≠ col p) :
    InFinal n (palette col) (seenBy col x l (col l)) Ξ := by
  have form : ∀ q ∈ seenBy col x l (col l), ∃ j, q = (x j, col j) := fun q hq => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨j, ?_⟩
    by_cases hj : j = l
    · simp [hj]
    · simp [hj]
  have rows : ∀ q ∈ seenBy col x l (col l), Foll n q.1.1 → off (palette col) Ξ q = 0 := fun q hq hf => by
    obtain ⟨j, rfl⟩ := form q hq
    exact h0 j hf
  refine ⟨fun q hq hf => ⟨by rw [rows q hq hf, abs_zero]; norm_num, fun hn => absurd (rows q hq hf) hn⟩, fun β hβ q hq hw => ?_⟩
  obtain ⟨j, rfl⟩ := form q hq
  have hj : Leads x β j := ⟨hβ, hw⟩
  have hk : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hb : row Ξ (palette col).card ≤ (x j).2 ∧ (x j).2 ≤ Ξ := by
    have hr : ∀ c : Fin m, row Ξ (palette col).card ≤ row Ξ (rk (palette col) c) ∧ row Ξ (rk (palette col) c) ≤ Ξ := fun c => by
      have h1 : (rk (palette col) c : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
      have h2 : (0 : ℝ) ≤ rk (palette col) c := Nat.cast_nonneg _
      unfold row; constructor <;> linarith
    rcases SevenSeenOver.home_place h (fun f hf => ne_of h hf hl) hI hj (home β j hj) with ⟨h1, -⟩ | h1 | ⟨h1, h2, -⟩ | ⟨-, h1, h2⟩
    · rw [h1]; exact hr _
    · rw [h1]; exact ⟨Service.row_card_le _ _, le_rfl⟩
    · exact ⟨(hr _).1.trans h1, h2⟩
    · exact ⟨h1, h2⟩
  refine .inr (.inr (.inr ⟨fun q hq hf => sub_eq_zero.1 (rows q hq hf), .inr ⟨fun q hq hf => ?_, home β j hj, hb.1, hb.2⟩⟩))
  obtain ⟨k, rfl⟩ := form q hq
  exact hno β j hj k hf

end static

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g : Fin w.1.n}
  {s t t₀ T N J : ℕ} {Ξ B H R : ℝ} {K : Fin w.1.n → ℝ → Prop} {a : Fin w.1.m}

theorem base_of_offs (hb : b ≠ 0) {u : ℝ} (h : offs b u = 0) : u = b := by
  rw [offs_end hb] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (Real.sign_eq_zero_iff.1 h) hb
  · linarith

theorem not_outside (hb : b ≠ 0) {u : ℝ} (h : offs b u ≤ 0) : ¬ Outside b u := by
  unfold Outside
  rw [ite_eq_right hb, ← offs_end hb]
  exact not_lt.2 h

/-- The leader is on its base column or outside, with its target; if the place is outside, so is the target. -/
def Rim (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1 ∧ (0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1)

/-- Places and targets of all followers have allowed heights. -/
def Field (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (K : Fin w.1.n → ℝ → Prop) (t : ℕ) : Prop :=
  ∀ f, Inner w.1.n (plc r α c t f).1 → K f (gap w.1.col (plc r α c t) Ξ f) ∧ K f ((tgt r α c t f).2 - rowOf w.1.col Ξ f)

theorem at_home (D : Duo r α c e b b' l l') (F : Field r α c Ξ K t) (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    AtHome w.1.col e Ξ K (plc r α c t) := by
  have hz : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 = 0 := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact h2
  have tm := team_le D fun β p hp => (hz β p hp).le
  exact ⟨tm, D.cells t, fun β p hp => base_of_offs (ne_zero D.n5 D.even hp.1) (hz β p hp), fun f hf => (F f (inner_of tm hf)).1⟩

/-- **A good look of a leader** while the leaders are on their base columns: it stays on its column, and does not go up if followers have the colours of both leaders. -/
theorem good_look (O : Opn r α c e b b' l l' T) (V : Held w.1.col e Ξ K) (ht : t ≤ T) (A : AtHome w.1.col e Ξ K (plc r α c t)) (hl : r.Looks t l')
    (hS : Snd w.1.col (plc r α c t) l') : (tgt r α c (t + 1) l').1 = b' ∧
      ((∀ β p, Leads (plc r α c t) β p → ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col p) → (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2) := by
  have D := O.duo
  obtain ⟨a, ha, X, hI⟩ := final_of_good A.team A.home (fun f hf => V.near (A.fits f hf)) (D.lead' t) hS
  obtain rfl := V.read A (D.lead' t) hI
  exact final_look A.team D.even (D.lead' t) A.home (D.look hl).2.2 (O.no_wait ht) ha hI (V.row A)

theorem rim_next (O : Opn r α c e b b' l l' T) (V : Held w.1.col e Ξ K) (ht : t ≤ T) (F : Field r α c Ξ K t) (h1 : Rim r α c b l t)
    (h2 : Rim r α c b' l' t) : Rim r α c b' l' (t + 1) := by
  have D := O.duo
  obtain ⟨R1, R2, R3⟩ := h2
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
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
    · have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.Duo.symm D |>.lead' t |> fun q => SevenMixed.out_not_snd q h D.b0 l' hS) h1.1
      have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l' hS) R1
      have h3 := (good_look O V ht (at_home D F z1 z2) hl hS).1
      rw [h3, z2, offs_base D.b0']
      exact ⟨le_rfl, le_rfl, id⟩
    · have h3 := (D.bad_mono hl ⟨V.noHome (D.cells t) fun f hf => (F f hf).1, hS⟩).1
      exact ⟨R1, (le_min (by norm_num) R1).trans h3, fun h => (lt_min (by norm_num) h).trans_le h3⟩

theorem field_next (O : Opn r α c e b b' l l' T) (V : Held w.1.col e Ξ K) (ht : t ≤ T) (F : Field r α c Ξ K t) (h1 : Rim r α c b l t)
    (h2 : Rim r α c b' l' t) : Field r α c Ξ K (t + 1) := by
  have D := O.duo
  intro f hf'
  have hf := D.inner t hf'
  obtain ⟨k1, k2⟩ := F f hf
  rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
  · have e3 : gap w.1.col (plc r α c (t + 1)) Ξ f =
        gap w.1.col (plc r α c t) Ξ f + β * ((tgt r α c t f).2 - rowOf w.1.col Ξ f - gap w.1.col (plc r α c t) Ξ f) := by
      unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
    rw [e2, e3]
    exact ⟨V.mix k1 k2 b0 b1, k2⟩
  · rw [e2]
    refine ⟨k1, ?_⟩
    have stay : tgt r α c (t + 1) f = plc r α c t f → K f ((tgt r α c (t + 1) f).2 - rowOf w.1.col Ξ f) := fun h => by rw [h]; exact k1
    have out : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → K f ((tgt r α c (t + 1) f).2 - rowOf w.1.col Ξ f) := by
      intro β p hp h3
      have hb := ne_zero D.n5 D.even hp.1
      rcases SevenMixed.rule_foll D.n5 (D.cells t) hf hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
      · exact stay h
      · exact absurd ⟨h, h'⟩ (O.no_wait ht)
      · exact stay h
      · refine absurd ?_ (h.1 β p hp).1
        unfold Outside
        rw [ite_eq_right hb, ← offs_end hb]; exact h3
    rcases h1.1.eq_or_lt with z1 | z1
    · rcases h2.1.eq_or_lt with z2 | z2
      · exact V.look (at_home D F z1.symm z2.symm) hf.foll hT
      · exact out (D.lead' t) z2
    · exact out (D.lead t) z1

/-- **What holds from `t₀` on** in an open run: the allowed heights are kept, and no leader goes inside. -/
structure Hold (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (Ξ : ℝ)
    (K : Fin w.1.n → ℝ → Prop) (B : ℝ) (N t₀ T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  held : Held w.1.col e Ξ K
  six : 6 ≤ w.1.n
  nonneg : 0 ≤ B
  rel : ∀ t ≤ T, SevenLooseBreak.Rel r α c B l t ∧ SevenLooseBreak.Rel r α c B l' t
  size : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)
  state : ∀ t, t₀ ≤ t → t ≤ T → Field r α c Ξ K t ∧ Rim r α c b l t ∧ Rim r α c b' l' t

namespace Hold

variable (C : Hold r α c e b b' l l' Ξ K B N t₀ T)
include C

theorem symm : Hold r α c e b' b l' l Ξ K B N t₀ T :=
  ⟨C.opn.symm, C.held, C.six, C.nonneg, fun t ht => (C.rel t ht).symm, C.size, fun t h1 h2 => ⟨(C.state t h1 h2).1, (C.state t h1 h2).2.symm⟩⟩

theorem no_home (h1 : t₀ ≤ t) (h2 : t ≤ T) : ¬ ∃ H, HomeX (plc r α c t) H :=
  C.held.noHome (C.opn.duo.cells t) fun f hf => ((C.state t h1 h2).1 f hf).1

/-- A leader outside ends the start, so the leader is on its base column with its target, up to `N + 3` epochs before the end. -/
theorem zero (h1 : t₀ ≤ t) (hE : r.EpochsBetween (N + 2 + 1) t T) : offs b' (plc r α c t l').1 = 0 ∧ offs b' (tgt r α c t l').1 = 0 := by
  have D := C.opn.duo
  obtain ⟨-, -, R1, R2, R3⟩ := C.state t h1 (epochs_le hE)
  have z : offs b' (tgt r α c t l').1 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) R2
    obtain ⟨u, E, hE⟩ := hE
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
    exact C.opn.outside_end C.nonneg C.rel (s := v) ⟨by rw [v3]; exact h, by rw [v4]; exact h⟩ (fun τ m1 m2 => C.no_home (by omega) m2) C.size
      (epochs_earlier v2.le hE)
  exact ⟨le_antisymm (not_lt.1 fun h => (R3 h).ne' z) R1, z⟩

theorem home (h1 : t₀ ≤ t) (hE : r.EpochsBetween (N + 2 + 1) t T) : AtHome w.1.col e Ξ K (plc r α c t) :=
  at_home C.opn.duo (C.state t h1 (epochs_le hE)).1 (C.symm.zero h1 hE).1 (C.zero h1 hE).1

/-- **A look of a leader without a good view brings it down** by at least one least move, and not below `Ξ - 3 κ - 3`; otherwise the start ends. -/
theorem blind (h1 : t₀ ≤ t) (hl : r.Looks t l') (hS : ¬ Snd w.1.col (plc r α c t) l') (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) :
    (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 - δ / α ∧ Ξ - 3 * (palette w.1.col).card - 3 < (tgt r α c (t + 1) l').2 := by
  have O := C.opn
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hT : t + 1 ≤ T := epochs_le hE
  have hno := C.no_home h1 (by omega : t ≤ T)
  have z := (C.zero h1 (epochs_earlier (Nat.le_succ t) hE)).1
  have near : ∀ {τ}, t₀ ≤ τ → τ ≤ T → ∀ g, Inner w.1.n (plc r α c τ g).1 → |(plc r α c τ g).2 - rowOf w.1.col Ξ g| ≤ 1 / 4 ∧
      |(tgt r α c τ g).2 - rowOf w.1.col Ξ g| ≤ 1 / 4 := fun m1 m2 g hg =>
    ⟨C.held.near ((C.state _ m1 m2).1 g hg).1, C.held.near ((C.state _ m1 m2).1 g hg).2⟩
  rcases O.break_leg (by omega) ⟨hl, hS, hno, O.no_wait (by omega)⟩ (by rw [z]; norm_num) with hf | ⟨-, h2, W, hW, h3⟩ | ⟨h2, h3, W, hW, h4⟩ | ⟨-, h2, -⟩
  · exact (O.finished_end C.nonneg C.rel hl hno hS hf C.size hE).elim
  · exfalso
    obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
    obtain ⟨u, E, hE⟩ := hE
    have := epochs_le hE
    obtain ⟨v, v1, v2, -, v3, v4, -⟩ := SevenLooseBreak.leg D hl E
    refine O.lost_end C.nonneg C.rel hg (s := v) (.inr (SevenLooseBreak.deep_iff.2 ?_)) C.size (epochs_earlier v2.le hE)
    rw [v3, v4, h3]
    have k0 := hW.2 g (D.inner t hg)
    have k1 := abs_le.1 (near h1 (by omega) g (D.inner t hg)).1
    have k2 := abs_le.1 (near (by omega : t₀ ≤ v) (by omega) g (D.inner v hg)).1
    have k3 := abs_le.1 (near (by omega : t₀ ≤ v) (by omega) g (D.inner v hg)).2
    exact ⟨⟨by linarith [k1.2, k2.1], by linarith [k1.2, k3.1]⟩, by linarith [k1.2, k2.1], by linarith [k1.2, k3.1]⟩
  · refine ⟨h3, ?_⟩
    obtain ⟨⟨g, hg, hgW⟩, -⟩ := hW
    have k1 := abs_le.1 (near h1 (by omega) g hg).1
    have k2 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    have k3 : rowOf w.1.col Ξ g = Ξ - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := rfl
    linarith [k1.1]
  · have z' := (C.zero (by omega : t₀ ≤ t + 1) hE).2
    have := D.step_pos
    linarith

/-- **A leader that never has a good view**: `J` least moves down, and the start ends. -/
theorem blind_end (hB : ∀ t, t₀ ≤ t → AtHome w.1.col e Ξ K (plc r α c t) → ¬ Snd w.1.col (plc r α c t) l') :
    ∀ (J s : ℕ), t₀ ≤ s → (tgt r α c s l').2 ≤ Ξ - 3 * (palette w.1.col).card - 3 + J * (δ / α) → r.EpochsBetween (J + (N + 2 + 1) + 1) s T → False := by
  have D := C.opn.duo
  have hρ := D.step_pos
  intro J
  induction J with
  | zero =>
    rintro s h1 h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, -⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _))
    obtain ⟨k1, k2⟩ := C.blind (by omega) v3 (hB v (by omega) (C.home (by omega) (epochs_earlier (Nat.le_succ v) E'))) E'
    rw [v4] at k1
    push_cast at h2
    linarith
  | succ J ih =>
    rintro s h1 h2 ⟨u, E, hE⟩
    obtain ⟨v, v1, v2, v3, v4, -⟩ := SevenLooseCut.next_look D E l'
    have E' := epochs_earlier (by omega : v + 1 ≤ u) (epochs_fewer hE (by omega : N + 2 + 1 ≤ _))
    obtain ⟨k1, k2⟩ := C.blind (by omega) v3 (hB v (by omega) (C.home (by omega) (epochs_earlier (Nat.le_succ v) E'))) E'
    rw [v4] at k1
    push_cast at h2
    refine ih (v + 1) (by omega) (by linarith) (epochs_earlier (by omega : v + 1 ≤ u) ?_)
    rw [show J + (N + 2 + 1) + 1 = J + 1 + (N + 2 + 1) by ring]; exact hE

/-- **While all leaders that look have good views the start ends**, by `over_of_final_six`. -/
theorem window {s₁ : ℕ} (h1 : t₀ ≤ s) (E : r.EpochsBetween (44 * SevenStartEnds.size δ w.1) s s₁) (hE : r.EpochsBetween (N + 2 + 1) s₁ T)
    (hG : ∀ t, s ≤ t → t < s₁ → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → Snd w.1.col (plc r α c t) p) : False := by
  have O := C.opn
  have D := O.duo
  have hT := epochs_le hE
  have Et : ∀ {t}, t ≤ s₁ → r.EpochsBetween (N + 2 + 1) t T := fun h => epochs_earlier h hE
  obtain ⟨u, hu, h⟩ := SevenSixService.over_of_final_six D.pos C.six D.even D.two D.adm O.frame E
    (fun p t m1 m2 hl => by
      obtain ⟨β, hp⟩ := hl.2.1
      exact SevenMixed.Duo.sees_iff.2 (.inr (hG t m1 m2 β p hp hl.1)))
    (fun t m1 m2 β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have z := C.symm.zero (by omega : t₀ ≤ t) (Et m2)
        exact ⟨not_outside D.b0 z.1.le, not_outside D.b0 z.2.le⟩
      · have z := C.zero (by omega : t₀ ≤ t) (Et m2)
        exact ⟨not_outside D.b0' z.1.le, not_outside D.b0' z.2.le⟩)
    (fun t m1 m2 β p hp hl => by
      have A := C.home (by omega : t₀ ≤ t) (Et m2.le)
      exact final_of_good A.team A.home (fun f hf => C.held.near (A.fits f hf)) hp (hG t m1 m2 β p hp hl))
  exact O.opn u (hu.trans hT) h

/-- The target of a leader never rises, if followers have the colours of both leaders. -/
theorem sinks (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) (h1 : t₀ ≤ s) :
    ∀ t, s ≤ t → r.EpochsBetween (N + 2 + 1) t T → (tgt r α c t l').2 ≤ (tgt r α c s l').2 := by
  have O := C.opn
  have D := O.duo
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ t ht ih =>
    intro hE
    have E' := epochs_earlier (Nat.le_succ t) hE
    refine le_trans ?_ (ih E')
    rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
    · rw [e2]
    rw [e0]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · refine (good_look O C.held (epochs_le E') (C.home (by omega) E') hl hS).2 fun β p hp => ?_
      obtain ⟨f, hf, hc⟩ := hP p ((D.third hp).imp And.right And.right)
      exact ⟨f, (D.inner t hf).foll, hc⟩
    · linarith [(C.blind (by omega) hl hS hE).1, D.step_pos]

/-- **The count of the looks without a good view**, for both leaders together. -/
theorem pair_end (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) :
    ∀ (M J J' s : ℕ), J + J' = M → t₀ ≤ s → (tgt r α c s l).2 ≤ Ξ - 3 * (palette w.1.col).card - 3 + J * (δ / α) →
      (tgt r α c s l').2 ≤ Ξ - 3 * (palette w.1.col).card - 3 + J' * (δ / α) →
      r.EpochsBetween (44 * SevenStartEnds.size δ w.1 + (M * (44 * SevenStartEnds.size δ w.1) + (N + 2 + 1))) s T → False := by
  have hP' : ∀ p, p = l' ∨ p = l → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p := fun p hp => hP p hp.symm
  have D := C.opn.duo
  have hρ := D.step_pos
  intro M
  induction M with
  | zero =>
    intro J J' s hM h1 h2 h3 hE
    obtain ⟨s₁, F₁, F₂⟩ := epochs_add _ hE
    obtain rfl : J = 0 := by omega
    obtain rfl : J' = 0 := by omega
    push_cast at h2 h3
    have F₃ := epochs_fewer F₂ (by omega : N + 2 + 1 ≤ _)
    refine C.window h1 F₁ F₃ fun t m1 m2 β p hp hl => ?_
    by_contra hS
    have E' := epochs_earlier (by omega : t + 1 ≤ s₁) F₃
    have E'' := epochs_earlier (Nat.le_succ t) E'
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨k1, k2⟩ := C.symm.blind (by omega) hl hS E'
      have k3 := C.symm.sinks hP' h1 t m1 E''
      rw [(D.look hl).1] at k3
      linarith
    · obtain ⟨k1, k2⟩ := C.blind (by omega) hl hS E'
      have k3 := C.sinks hP h1 t m1 E''
      rw [(D.look hl).1] at k3
      linarith
  | succ M ih =>
    intro J J' s hM h1 h2 h3 hE
    obtain ⟨s₁, F₁, F₂⟩ := epochs_add _ hE
    have F₃ := epochs_fewer F₂ (by omega : N + 2 + 1 ≤ _)
    refine C.window h1 F₁ F₃ fun t m1 m2 β p hp hl => ?_
    by_contra hS
    have E' := epochs_earlier (by omega : t + 1 ≤ s₁) F₃
    have E'' := epochs_earlier (Nat.le_succ t) E'
    have F₄ : r.EpochsBetween (44 * SevenStartEnds.size δ w.1 + (M * (44 * SevenStartEnds.size δ w.1) + (N + 2 + 1))) (t + 1) T := by
      refine epochs_earlier (by omega : t + 1 ≤ s₁) ?_
      rw [show 44 * SevenStartEnds.size δ w.1 + (M * (44 * SevenStartEnds.size δ w.1) + (N + 2 + 1)) =
        (M + 1) * (44 * SevenStartEnds.size δ w.1) + (N + 2 + 1) by ring]
      exact F₂
    have k5 := C.sinks hP h1 (t + 1) (by omega) E'
    have k6 := C.symm.sinks hP' h1 (t + 1) (by omega) E'
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨k1, k2⟩ := C.symm.blind (by omega) hl hS E'
      have k3 := C.symm.sinks hP' h1 t m1 E''
      rw [(D.look hl).1] at k3
      cases J with
      | zero => push_cast at h2; linarith
      | succ J => push_cast at h2; exact ih J J' (t + 1) (by omega) (by omega) (by linarith) (by linarith) F₄
    · obtain ⟨k1, k2⟩ := C.blind (by omega) hl hS E'
      have k3 := C.sinks hP h1 t m1 E''
      rw [(D.look hl).1] at k3
      cases J' with
      | zero => push_cast at h3; linarith
      | succ J' => push_cast at h3; exact ih J J' (t + 1) (by omega) (by omega) (by linarith) (by linarith) F₄

end Hold

/-- From one time to the whole open run. -/
theorem hold_of (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (V : Held w.1.col e Ξ K) (F : Field r α c Ξ K t₀) (h1 : Rim r α c b l t₀) (h2 : Rim r α c b' l' t₀) :
    Hold r α c e b b' l l' Ξ K (H + 4 * (palette w.1.col).card + 5) N t₀ T := by
  obtain ⟨hB, hR⟩ := O.rels hH
  refine ⟨O, V, hn, hB, hR, by linarith, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => ⟨F, h1, h2⟩
  | succ t ht ih =>
    intro hT
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    exact ⟨field_next O V (by omega) i1 i2 i3, rim_next O.symm V (by omega) i1 i3 i2, rim_next O V (by omega) i1 i2 i3⟩

/-- The number of epochs in the results: `J` least moves of each leader, `N` for a leader that is lost, `S` is `SevenStartEnds.size`. -/
def haltEpochs (J N S : ℕ) : ℕ := (2 * J + 1) * (44 * S) + J + N + 4

theorem rim_base (hb : b ≠ 0) (h1 : (plc r α c t l).1 = b) (h2 : (tgt r α c t l).1 = b) : Rim r α c b l t := by
  unfold Rim
  rw [h1, h2, offs_base hb]
  exact ⟨le_rfl, le_rfl, id⟩

/-- **Followers that are off their rows only as true callers, pending moves included: the start is over in time.**  Every even team of at least six robots in which followers
have the colours of both leaders.  All leaders are on their base columns, with their targets, at most `R` above `Ξ`. -/
theorem over_of_fit (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : R + 3 * (palette w.1.col).card + 3 ≤ J * (δ / α))
    (hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β ∧ (tgt r α c t p).2 ≤ Ξ + R)
    (hf : ∀ f, Inner w.1.n (plc r α c t f).1 → Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) Ξ f) ∧
      Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col Ξ f))
    (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have pres : ∀ i, ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col i := fun i => by
    rcases tm.foll_or i with hi | ⟨β, hi⟩
    · exact ⟨i, hi, rfl⟩
    · obtain ⟨f, h1, h2⟩ := hP i ((D.third hi).imp And.right And.right)
      exact ⟨f, (D.inner t h1).foll, h2⟩
  have hcol : ∃ f g, Foll w.1.n (plc r α c t f).1 ∧ Foll w.1.n (plc r α c t g).1 ∧ w.1.col f ≠ w.1.col g := by
    obtain ⟨i, j, hij⟩ := D.two
    obtain ⟨f, f1, f2⟩ := pres i
    obtain ⟨g, g1, g2⟩ := pres j
    exact ⟨f, g, f1, g1, by rw [f2, g2]; exact hij⟩
  obtain ⟨m1, m2, m3⟩ := hb b l (D.lead t)
  obtain ⟨m1', m2', m3'⟩ := hb b' l' (D.lead' t)
  have C := hold_of O hn hH hN (held_fit (Ξ := Ξ) tm (D.cells t) hn D.even hcol) hf (rim_base D.b0 m1 m2) (rim_base D.b0' m1' m2')
  refine C.pair_end hP (J + J) J J t rfl le_rfl (by linarith) (by linarith) (epochs_fewer hE ?_)
  unfold haltEpochs
  nlinarith

/-- **Every other leader has the colour of a leader whose colour no follower has.** -/
theorem absent_both (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (h : ¬ ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p) :
    ∀ β p, Leads (plc r α c t) β p → ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col p := by
  push Not at h
  obtain ⟨p, hp, hno⟩ := h
  have hno' : ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col p := fun f hf => hno f (D.inner 0 (inner_of tm hf))
  obtain ⟨j, hj, hc⟩ := tm.twice p
  have hj' : j = l ∨ j = l' := by
    rcases tm.foll_or j with h1 | ⟨β, h1⟩
    · exact absurd hc (hno' j h1)
    · exact (D.third h1).imp And.right And.right
  intro β q hq f hf
  have hq' : w.1.col q = w.1.col p := by
    rcases (D.third hq).imp And.right And.right with rfl | rfl <;> rcases hp with rfl | rfl <;> rcases hj' with rfl | rfl <;> first
      | rfl
      | exact hc
      | exact absurd rfl hj
  rw [hq']; exact hno' f hf

theorem halt_core (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : 4 * (palette w.1.col).card + 4 ≤ J * (δ / α)) (h : Halt r α c t)
    (hX : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ) (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  have hOt := hO' t (epochs_le hE)
  obtain ⟨h0, hb, -⟩ := id h
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have hl := D.lead t
  have near : ∀ f, Foll w.1.n (plc r α c t f).1 → |gap w.1.col (plc r α c t) Ξ f| ≤ 1 / 4 := fun f hf => by
    rw [← lev_gap]; exact final_near hX (inner_of tm hf) (ne_of tm hf hl)
  have high : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).2 ≤ Ξ + ((palette w.1.col).card + 1 / 2) := fun β p hp => by
    rw [h0]; linarith [(abs_le.1 (quiet_of tm (D.cells t) D.even hl hX hp).2).2]
  by_cases hfit : ∀ f, Foll w.1.n (plc r α c t f).1 → Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) Ξ f)
  · by_cases hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p
    · exact hO (over_of_fit D hn hF hH hN (R := (palette w.1.col).card + 1 / 2) (by linarith) hP (fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp, high β p hp⟩)
        (fun f hf => ⟨hfit f hf.foll, by rw [h0]; exact hfit f hf.foll⟩) hE)
    · have ab := absent_both D tm hP
      refine wrong_colour D h hOt (final_absent tm hb hl hX (fun f hf => ?_) ab) rfl
      by_contra h1
      obtain ⟨β, p, hp, hc, -⟩ := (hfit f hf).2 h1
      exact ab β p hp f hf hc.2.1
  · push Not at hfit
    obtain ⟨g, hg, hgF⟩ := hfit
    have g0 : gap w.1.col (plc r α c t) Ξ g ≠ 0 := fun h1 => hgF (by rw [h1]; exact .zero)
    obtain ⟨β, q, hq, hc, h3, h4⟩ := final_off hX (inner_of tm hg) (ne_of tm hg hl) (lev_ne g0)
    have ht := towards_lev h4
    by_cases hql : q = l
    swap
    · rw [ite_eq_right hql] at hc
      exact hgF ⟨near g hg, fun _ => ⟨β, q, hq, ⟨hg, hc.symm, fun k hk hkc => h3 k (ne_of tm hk hl) (inner_of tm hk) (hkc.trans hc)⟩, ht⟩⟩
    subst hql
    obtain rfl := tm.lead_base hq hl
    rw [ite_eq_left rfl] at hc
    have gl : w.1.col g ≠ w.1.col q := by rw [← hc]; exact wrong_colour D h hOt hX
    have V := held_frozen tm (D.cells t) hn D.even (reads_of_final tm hl hX) near hl hg g0 ht gl
    have hz : ∀ f, Inner w.1.n (plc r α c t f).1 → Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Ξ f = gap w.1.col (plc r α c t) Ξ f :=
      fun f hf => ⟨hf.foll, rfl⟩
    have C := hold_of O hn hH hN V (fun f hf => ⟨hz f hf, by rw [h0]; exact hz f hf⟩) (rim_base D.b0 (hb _ _ hl) (by rw [h0]; exact hb _ _ hl))
      (rim_base D.b0' (hb _ _ (D.lead' t)) (by rw [h0]; exact hb _ _ (D.lead' t)))
    refine C.blind_end (fun τ _ A hS => ?_) J t le_rfl (by linarith [high _ _ (D.lead' t)]) (epochs_fewer hE (by unfold haltEpochs; omega))
    -- the other leader sees the true colour of the leader that `g` calls
    obtain ⟨a', -, X, hI⟩ := final_of_good A.team A.home (fun f hf => V.near (A.fits f hf)) (D.lead' τ) hS
    obtain rfl := V.read A (D.lead' τ) hI
    have hgτ := (tm.same_foll A.team).2 hg
    have e1 := (A.fits g hgτ).2
    obtain ⟨β₁, q₁, hq₁, hc₁, -, h5⟩ := final_off hI (inner_of A.team hgτ) (ne_of A.team hgτ (D.lead' τ)) (lev_ne (by rw [e1]; exact g0))
    have h6 := towards_lev h5
    rw [e1] at h6
    obtain rfl := A.team.towards_one hq₁.1 hl.1 hgτ h6 (towards_same tm A.team hg ht) (mul_self_pos.2 g0)
    obtain rfl := A.team.lead_one hq₁ (D.lead τ)
    rw [ite_eq_right fun e2 => D.ne (A.team.lead_base (D.lead τ) (by rw [e2]; exact D.lead' τ))] at hc₁
    exact gl hc₁.symm

/-- **Item 1: after a halt the start is over in time**, for every even team of at least six robots and all colourings. -/
theorem over_after_halt (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : 4 * (palette w.1.col).card + 4 ≤ J * (δ / α)) (h : Halt r α c t)
    (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨-, -, β, p, hp, -, a, -, Ξ, hX⟩ := id h
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact halt_core D hn hF hH hN hJ h hX hE
  · exact halt_core D.symm hn hF hH.symm hN hJ h hX hE

/-- **A last step of a leader on its base column ends the start in time**, if all robots rest and all leaders are on their base columns: every even team of at least six
robots, all colourings.  Its good view is over at once or makes a halt. -/
theorem over_of_leadStep {β : ℝ} {p : Fin w.1.n} (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : 4 * (palette w.1.col).card + 4 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p)
    (hS : Snd w.1.col (plc r α c t) p) (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  rcases SevenLooseHalt.final_or_over D h0 hp hS with h | ⟨a, ha, X, hX⟩
  · exact ⟨t, epochs_le hE, h⟩
  · exact over_after_halt D hn hF hH hN hJ ⟨h0, hb, β, p, hp, hl, a, ha, X, hX⟩ hE

/-- **From the start, for every even team of at least six robots**: within `boundLast + haltEpochs` epochs the start is over, or there is a last step.  No case of a halt. -/
theorem start_over_or_lastStep (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : 4 * (palette w.1.col).card + 4 ≤ J * (δ / α))
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (boundLast w.1.n (palette w.1.col).card (δ / α) H N + haltEpochs J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t < T, LastStep r α c t := by
  obtain ⟨v, E₁, E₂⟩ := epochs_add _ hE
  have hv := epochs_le E₂
  rcases start_over_or_last D hn hF hH hN W E₁ with ⟨u, hu, h⟩ | ⟨t, ht, h | h⟩
  · exact .inl ⟨u, hu.trans hv, h⟩
  · exact .inr ⟨t, by omega, h⟩
  · exact .inl (over_after_halt D hn hF hH hN hJ h (epochs_earlier ht.le E₂))

/-- **A last step of a follower that reads its own colour ends the start in time**, if all robots rest and the leaders are on their base columns, at most `R` above the
reading: every even team of at least six robots, all colourings. -/
theorem over_of_call (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : R + 3 * (palette w.1.col).card + 4 ≤ J * (δ / α))
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (hc : SevenLooseCut.Called r α c t g)
    (hg : SevenNoSink.ReadAt r α c b b' l l' t g Ξ (w.1.col g)) (hL : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).2 ≤ Ξ + R)
    (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have fi : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun hf => D.inner 0 (inner_of tm hf)
  have co : ∀ {f}, Foll w.1.n (plc r α c t f).1 → (plc r α c 0 f).1 = (plc r α c t f).1 := fun hf => D.column 0 (inner_of tm hf)
  have ge : ∀ f, gap w.1.col (plc r α c t) Ξ f = (plc r α c t f).2 + rk (palette w.1.col) (w.1.col f) + 1 / 2 - Ξ := fun f => by
    unfold gap rowOf row; ring
  have near : ∀ f, Foll w.1.n (plc r α c t f).1 → |gap w.1.col (plc r α c t) Ξ f| ≤ 1 / 4 := fun f hf => by
    have := hg.near f (fi hf)
    rw [Function.update_eq_self] at this
    rw [ge]; exact this
  have ext : ∀ f, Foll w.1.n (plc r α c t f).1 → gap w.1.col (plc r α c t) Ξ f ≠ 0 → w.1.col f = w.1.col g ∧
      ∃ β, Base w.1.n β ∧ ∀ k, Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f → |(plc r α c t f).1 - β| ≤ |(plc r α c t k).1 - β| := by
    intro f hf h1
    have h2 := hg.ext f (fi hf) (by rw [Function.update_eq_self]; intro h2; exact h1 (by rw [ge, h2, sub_self]))
    rw [Function.update_eq_self] at h2
    refine ⟨h2.1, ?_⟩
    rcases h2.2 with ⟨-, h3⟩ | ⟨-, h3⟩
    · exact ⟨b, (D.lead t).1, fun k hk hkc => by rw [← co hf, ← co hk]; exact h3 k (fi hk) hkc⟩
    · exact ⟨b', (D.lead' t).1, fun k hk hkc => by rw [← co hf, ← co hk]; exact h3 k (fi hk) hkc⟩
  have hgf := hc.1.foll
  have hT := (D.look hc.2.1).2.2
  obtain ⟨f₀, f1, f2, f3⟩ := row_two tm hn D.even (fun f hf h1 => (ext f hf h1).2) (fun f k hf hk h1 h2 => (ext f hf h1).1.trans (ext k hk h2).1.symm) g
  rcases foll_reads tm D.even hgf hT hb (near g hgf) ⟨f₀, f1, f2, f3⟩ with hz | ⟨d, h1, h2, h3⟩
  · exact hc.2.2 hz
  have sh : ∀ f, gap w.1.col (plc r α c t) (Ξ + d) f = gap w.1.col (plc r α c t) Ξ f - d := fun f => by rw [gap_shift (Ξ := Ξ)]; ring
  have fit : ∀ f, Foll w.1.n (plc r α c t f).1 → Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) (Ξ + d) f) := fun f hf => by
    rw [sh]; exact ⟨h3 f hf, fun h4 => h1 f hf (sub_ne_zero.1 h4)⟩
  have hd : -(1 / 2) ≤ d := by linarith [(abs_le.1 (h3 g hgf)).2, (abs_le.1 (near g hgf)).1]
  by_cases hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p
  · exact hO (over_of_fit D hn hF hH hN (Ξ := Ξ + d) (R := R + 1 / 2) (by linarith) hP
      (fun β p hp => ⟨hb β p hp, by rw [h0]; exact hb β p hp, by rw [h0]; linarith [hL β p hp]⟩)
      (fun f hf => ⟨fit f hf.foll, by rw [h0]; exact fit f hf.foll⟩) hE)
  · -- nobody can be called
    have ab := absent_both D tm hP
    have none : ∀ f, Foll w.1.n (plc r α c t f).1 → ∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p f := fun f hf β p hp hq =>
      ab β p hp f hf hq.2.1
    obtain ⟨f, k1, k2, k3⟩ := free_ex tm hn D.even g
    have k4 := (fit_look tm D.even hgf hT hb (fit g hgf) ⟨f, k1, k2, (fit f k2).free k3, k3⟩).free (none g hgf)
    have k5 := (fit g hgf).free (none g hgf)
    have k6 : (plc r α c t g).2 - rowOf w.1.col (Ξ + d) g = 0 := k5
    have hc' : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    refine hc.2.2 (Prod.ext ?_ (by linarith))
    rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hc.1), Settle.inner_at D.n5 (D.cells t) hc.1]

end runs

end SevenHaltSix

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
