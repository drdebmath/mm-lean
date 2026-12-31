module

public import MobilityMatters.Survey.Separation.Async.SevenLooseInner
public import MobilityMatters.Survey.Separation.Async.SevenNotFull

@[expose] public section

/-!
# Loose even teams: after a halt, and the cases of a last step

Hub task 7483, after 7477.  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH).  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result**: the bound after a halt is proved for `Varied` teams only, and
there is no general bound after a last step.

`SevenLooseInner` ends at a **last step** (`LastStep`) or at a **halt** (`Halt`: all robots rest, all leaders are exactly on their base columns, one of them looks and sees a final phase).

## Results

1. **Two final views of the same places have one reading** (`same_reading`), whatever own colours the two leaders take.  Every even team of at least six robots.
2. **Two good views at rest end the start** (`over_of_two`).  So in an open halt one of the two leaders has no good view (`halt_blind`), and a final view takes a wrong own colour
   (`wrong_colour`).  All colourings.
3. **After a halt the start of a `Varied` team is over within `allEpochs` epochs** (`over_of_halt`).  The same holds after any time at which all robots rest and some leader has a good view
   (`over_of_good`); this covers a last step of a leader on its base column, if all robots rest.
4. **The cases of a last step** (`step_split`): a follower goes up, a follower goes down, or a leader moves on its base column.  For a `Varied` team at rest the start is over within `allEpochs`
   epochs after the step of a follower that reads its true colour (`over_of_true`).
5. **From the start, without the case of a halt**, for `Varied` teams (`start_over_or_step`): within `boundLast + allEpochs` epochs the start is over, or there is a last step.  If all robots rest
   at that last step, it is the step of a follower.

`Varied` (`SevenRowGroups.Varied`): in each half, for each colour `c`, at least two far followers do not have the colour `c`.  Such a team has at least ten robots.

## Why

* Take two readings `Ξ < Ξ'`.  Each follower is above its row under `Ξ` or below its row under `Ξ'`.  In one half two followers cannot both be below: they would have one colour, and both would be the
  closest one to their base.  So each half has a follower above its row under `Ξ`.  These two have one colour, and each is the closest one to the base of the *other* half.  That is impossible.
* A view shows the true colour of the *other* leader.  With one reading each leader is judged by the view of the other one, and the two views together give a final phase (`finish_of`).
* In a `Varied` team a final view at rest gives `SevenRowGroups.Rests` (`rests_of_final`), and `SevenNotFull.over_of_rests` ends it.

## The search

Programs outside the library (evidence, no proof), six robots.
* All halts with special stop heights, exact arithmetic modulo a prime.  Two colours: 13940 halts, 225894 open states after them; three colours: 22086 halts, 277742 open states.  No open state is
  stuck.  There are cycles, but none in which both leaders look.  The halts in which both leaders see a final phase are exactly those that are over at once.
* Random walks, cut at 600 events; "open" is a sampled test.  Between 0.7 % and 3.1 % of the walks of each kind reached the cut; they decide nothing.

| Start of the walks | Largest number of epochs after it | Most in one run |
|---|---|---|
| Last step, follower up | 11 | 4 |
| Last step, follower down | 11 | 3 |
| Last step, leader on its base column | 8 | 4 |
| Halt | 10 | 53 (each *Look* counts) |

So in the walks each kind of last step recurs.

## Status

`D : Duo` is an admitted run, even `n ≥ 5`, two colours, the two leaders.  *Frame* is `hF : IsFrame`.  *Varied* is `hR`.  *Rest* is `h0 : tgt = plc` at the time `t`.  *Size* is `hN` (and `hN'`), a lower
bound for the number `N` (`N'`).  *Epochs* is `hE`: that many epochs follow, up to `T`; the conclusion is `Over` at some time `u ≤ T`, which may be before `t`.

| Statement (with its hypotheses) | Status |
|---|---|
| `same_reading` (`h : Team`, `hc : Cells`, `6 ≤ n`, `n` even, two leaders `hp`, `hq`, two final views `hF`, `hF'`) | PROVED here |
| `over_of_two` (`D`, `6 ≤ n`, rest, `hS`, `hS'` good views of both leaders) | PROVED here |
| `halt_blind` (`D`, `6 ≤ n`, `hH : Halt`, `hO` not over); `wrong_colour` (`D`, `hH`, `hO`, `hX` a final view of `l`) | PROVED here |
| `step_split` (`D`, `h : LastStep`) | PROVED here |
| Item 1 for `Varied` teams: `over_of_halt` (`D`, frame, varied, size, `hH : Halt`, epochs) | PROVED here |
| `over_of_good` (`D`, frame, varied, size, rest, `hp` a leader, `hS` its good view, epochs) | PROVED here |
| `over_of_true` (`D`, frame, varied, rest, `hb` leaders on their base columns, `hg` the look reads the true colour, `hL` the leaders are within `R₀` of the reading, size, epochs) | PROVED here |
| `start_over_or_step` (`D`, `6 ≤ n`, frame, varied, `hH : Low`, sizes, `W` each leader inside or on its base column, epochs) | PROVED here |
| Item 1, a bound after a halt, for even teams that are not `Varied` (all with `n = 6, 8`) | OPEN; the search found no counterexample |
| Item 2, a bound after a last step while some robot has an old target, or after a follower took a wrong own colour | OPEN |
| Item 2, a bound on the number of last steps in one run | OPEN |
| Item 3, the start is over within a fixed number of epochs | OPEN |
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

namespace SevenLooseHalt

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix offs_end)
open SevenMixed (Snd Duo)
open SevenRowGroups (ne_zero Fol colOf fol_iff at_col Close Varied sg sg_point offs_base calm_self Shows)
open SevenRowsNear (foll_of)
open SevenSeenService (halfOf far mem_half)
open SevenSeenInside (lev seenBy mem_seenBy off_lev final_near final_off)
open SevenLooseBreak (Low)
open SevenLooseHalves (Nearest nearest_ex)
open SevenLoosePending (team_le)
open SevenLooseInner (LastStep Halt boundLast start_over_or_last)
open SevenRestsShared (allEpochs)

/-! ## Two final views of the same places -/

section views

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β Ξ Ξ' : ℝ} {p q i j f g : Fin n} {a a' : Fin m}

theorem inner_of (h : Team x col e) (hf : Foll n (x f).1) : Inner n (x f).1 := fun _ hb hw => h.not_foll ⟨hb, hw⟩ hf

/-- A follower is not the leader that looks. -/
theorem ne_of (h : Team x col e) (hf : Foll n (x f).1) (hp : Leads x b p) : f ≠ p := fun e' => h.not_foll hp (e' ▸ hf)

/-- All followers that are off their rows in one final view have one colour. -/
theorem one_colour (h : Team x col e) (hp : Leads x b p) (hF : InFinal n (palette col) (seenBy col x p a) Ξ) (hf : Foll n (x f).1) (hg : Foll n (x g).1)
    (h1 : lev col x f ≠ Ξ) (h2 : lev col x g ≠ Ξ) : col g = col f :=
  ((hF.1 _ (mem_seenBy (ne_of h hf hp)) hf).2 (by rw [off_lev]; exact sub_ne_zero.2 h1)).1 _ (mem_seenBy (ne_of h hg hp)) hg
    (by rw [off_lev]; exact sub_ne_zero.2 h2)

/-- **Each half has a follower above the lower one of two readings**: two followers of one half cannot both call their own leader. -/
theorem above_ex (h : Team x col e) (hc : Cells x e) (hn : 6 ≤ n) (hodd : ¬ Odd n) (hb : Base n β) (hp : Leads x b p)
    (hF : InFinal n (palette col) (seenBy col x p a) Ξ') (hlt : Ξ < Ξ') : ∃ g ∈ halfOf x β, Ξ < lev col x g := by
  by_contra hno
  push Not at hno
  obtain ⟨ν, _, N, q, hq, hne⟩ := nearest_ex h hc hn hodd hb
  have key : ∀ f ∈ halfOf x β, ∀ g ∈ halfOf x β, |(x f).1 - β| ≤ |(x g).1 - β| := by
    intro f hf g hg
    obtain ⟨f1, f2⟩ := mem_half.1 hf
    obtain ⟨g1, g2⟩ := mem_half.1 hg
    have l1 : lev col x f < Ξ' := (hno f hf).trans_lt hlt
    have l2 : lev col x g < Ξ' := (hno g hg).trans_lt hlt
    obtain ⟨β₁, q₁, hq₁, -, h3, h4 | h4⟩ := final_off hF (inner_of h f1) (ne_of h f1 hp) l1.ne
    · rw [own_unique hb hq₁.1 (h.onCol f1) f2 h4.2]
      exact h3 g (ne_of h g1 hp) (inner_of h g1) (one_colour h hp hF f1 g1 l1.ne l2.ne)
    · exact absurd h4.1 l1.not_gt
  exact absurd (N.min q hq hne) (not_lt.2 (key q hq ν N.mem))

theorem reading_le (h : Team x col e) (hc : Cells x e) (hn : 6 ≤ n) (hodd : ¬ Odd n) (hp : Leads x b p) (hq : Leads x b' q)
    (hF : InFinal n (palette col) (seenBy col x p a) Ξ) (hF' : InFinal n (palette col) (seenBy col x q a') Ξ') : Ξ' ≤ Ξ := by
  by_contra hlt
  push Not at hlt
  have h5 := h.n5
  have B : Base n (half n) := (base_even hodd).2 (.inl rfl)
  have B' : Base n (-half n) := (base_even hodd).2 (.inr rfl)
  obtain ⟨g, hg, l1⟩ := above_ex h hc hn hodd B hq hF' hlt
  obtain ⟨g', hg', l1'⟩ := above_ex h hc hn hodd B' hq hF' hlt
  obtain ⟨g1, g2⟩ := mem_half.1 hg
  obtain ⟨g1', g2'⟩ := mem_half.1 hg'
  have c1 := one_colour h hp hF g1 g1' l1.ne' l1'.ne'
  -- each of the two calls the leader of the other half, and is the closest one there
  have k1 : |(x g).1 - -half n| ≤ |(x g').1 - -half n| := by
    obtain ⟨β, i, hi, -, h3, h4 | h4⟩ := final_off hF (inner_of h g1) (ne_of h g1 hp) l1.ne'
    · exact absurd h4.1 l1.not_gt
    · rcases (base_even hodd).1 hi.1 with rfl | rfl
      · exact absurd g2 h4.2
      · exact h3 g' (ne_of h g1' hp) (inner_of h g1') c1
  have k2 : |(x g').1 - half n| ≤ |(x g).1 - half n| := by
    obtain ⟨β, i, hi, -, h3, h4 | h4⟩ := final_off hF (inner_of h g1') (ne_of h g1' hp) l1'.ne'
    · exact absurd h4.1 l1'.not_gt
    · rcases (base_even hodd).1 hi.1 with rfl | rfl
      · exact h3 g (ne_of h g1 hp) (inner_of h g1) c1.symm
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

/-- **Two final views of the same places have one reading**, whatever own colours the two leaders take: every even team of at least six robots. -/
theorem same_reading (h : Team x col e) (hc : Cells x e) (hn : 6 ≤ n) (hodd : ¬ Odd n) (hp : Leads x b p) (hq : Leads x b' q)
    (hF : InFinal n (palette col) (seenBy col x p a) Ξ) (hF' : InFinal n (palette col) (seenBy col x q a') Ξ') : Ξ = Ξ' :=
  le_antisymm (reading_le h hc hn hodd hq hp hF' hF) (reading_le h hc hn hodd hp hq hF hF')

/-- **Final views of both leaders at rest make a final phase**: each leader is judged by the view of the other one, which shows its true colour. -/
theorem finish_of (h : Team x col e) (hc : Cells x e) (hp : Leads x b p) (hq : Leads x b' q) (hne : p ≠ q) (hall : ∀ β j, Leads x β j → j = p ∨ j = q)
    (hF : InFinal n (palette col) (seenBy col x p a) Ξ) (hF' : InFinal n (palette col) (seenBy col x q a') Ξ) :
    Finish col x x Ξ ∧ Service.NotLow col x Ξ := by
  have ge : ∀ f, gap col x Ξ f = lev col x f - Ξ := fun f => by unfold gap lev rowOf row; ring
  have get : ∀ {i c}, ∀ s ∈ seenBy col x i c, Foll n s.1.1 → (∃ β, Leads x β i) → ∃ k, s = (x k, col k) ∧ Foll n (x k).1 := by
    intro i c s hs hf ⟨β, hi⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨k, by rw [ite_eq_right (ne_of h hf hi)], hf⟩
  -- a leader is seen by the other one
  have V : ∀ β j, Leads x β j → ∃ i c, (∃ β', Leads x β' i) ∧ j ≠ i ∧ InFinal n (palette col) (seenBy col x i c) Ξ := by
    intro β j hj
    rcases hall β j hj with rfl | rfl
    · exact ⟨q, a', ⟨b', hq⟩, hne, hF'⟩
    · exact ⟨p, a, ⟨b, hp⟩, hne.symm, hF⟩
  have done : ∀ {β j i c}, (∃ β', Leads x β' i) → Placed n (palette col) (seenBy col x i c) β Ξ (x j, col j) → LeadDone col x x Ξ β j := by
    rintro β j i c hi ⟨⟨s, hs, hf, hc⟩, e1, e2⟩
    obtain ⟨k, rfl, hk⟩ := get s hs hf hi
    exact ⟨⟨k, hk, hc⟩, Prod.ext e1 e2, rfl⟩
  have caller : ∀ f, Foll n (x f).1 → gap col x Ξ f ≠ 0 → ∃ β j, Leads x β j ∧ Caller col x β j f ∧ Towards x β f (gap col x Ξ f) := by
    intro f hf h0
    have hl : lev col x f ≠ Ξ := fun h' => h0 (by rw [ge, h', sub_self])
    have T : ∀ {β}, ((lev col x f < Ξ ∧ Own β (x f).1) ∨ (Ξ < lev col x f ∧ ¬ Own β (x f).1)) → Towards x β f (gap col x Ξ f) := by
      intro β ht
      rw [ge]
      exact ht.imp (fun h => ⟨sub_neg.2 h.1, h.2⟩) fun h => ⟨sub_pos.2 h.1, h.2⟩
    have C : ∀ {β j i c}, Leads x j i → col f = col c → (∀ k, k ≠ i → Inner n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|) → Caller col x β c f :=
      fun hi hc h3 => ⟨hf, hc, fun k hk hkc => h3 k (ne_of h hk hi) (inner_of h hk) (hkc.trans hc.symm)⟩
    obtain ⟨β, j, hj, hcj, h3, h4⟩ := final_off hF (inner_of h hf) (ne_of h hf hp) hl
    by_cases e1 : j = p
    · obtain ⟨β', j', hj', hcj', h3', h4'⟩ := final_off hF' (inner_of h hf) (ne_of h hf hq) hl
      by_cases e2 : j' = q
      · exfalso
        have e3 : β = β' := by
          rcases h4 with h4 | h4 <;> rcases h4' with h4' | h4'
          · exact own_unique hj.1 hj'.1 (h.onCol hf) h4.2 h4'.2
          · exact absurd h4.1 h4'.1.not_gt
          · exact absurd h4.1 h4'.1.not_gt
          · exact not_own_one hj.1 hj'.1 h4.2 h4'.2
        subst e3
        exact hne (e1.symm.trans ((SevenSpan.lead_one h.n5 hc hj hj').trans e2))
      · rw [ite_eq_right e2] at hcj'
        exact ⟨β', j', hj', C hq hcj'.symm h3', T h4'⟩
    · rw [ite_eq_right e1] at hcj
      exact ⟨β, j, hj, C hp hcj.symm h3, T h4⟩
  have turn : ∀ f, Foll n (x f).1 → gap col x Ξ f ≠ 0 → ∀ β j, Leads x β j →
      (0 < gap col x Ξ f → Own β (x f).1 → Caller col x β j f → LeadDone col x x Ξ β j) ∧ (col j < col f → LeadDone col x x Ξ β j) ∧
        (col f < col j → LeadWaits x x Ξ β j ∨ LeadDone col x x Ξ β j) := by
    intro f hf h0 β j hj
    obtain ⟨i, c, hi, hji, hG⟩ := V β j hj
    obtain ⟨β', hi'⟩ := id hi
    obtain ⟨-, -, hT⟩ := (hG.1 _ (mem_seenBy (ne_of h hf hi')) hf).2 h0
    obtain ⟨t1, t2, t3⟩ := hT β hj.1 _ (mem_seenBy hji) hj.2
    refine ⟨fun h1 h2 h3 => done hi (t1 h1 h2 h3.2.1.symm fun s hs hsf hsc => ?_), fun h1 => done hi (t2 h1),
      fun h1 => (t3 h1).symm.imp (fun h2 => ⟨h2, rfl⟩) (done hi)⟩
    obtain ⟨k, rfl, hk⟩ := get s hs hsf hi
    exact h3.2.2 k hk (Eq.trans hsc h3.2.1)
  have low : ∀ β j, Leads x β j → (LeadDone col x x Ξ β j ∨ LeadWaits x x Ξ β j ∨ LeadMoves col x x Ξ β j ∨ LeadHome col x x Ξ β j) ∧
      ((∀ f, Foll n (x f).1 → col f ≠ col j) → (x j).1 = β → row Ξ (palette col).card ≤ (x j).2) := by
    intro β j hj
    obtain ⟨i, c, hi, hji, hG⟩ := V β j hj
    obtain ⟨β', hi'⟩ := id hi
    have at0 : x j = (β, Ξ) → row Ξ (palette col).card ≤ (x j).2 := fun h' => by rw [h']; exact Service.row_card_le _ _
    rcases hG.2 β hj.1 _ (mem_seenBy hji) hj.2 with h1 | h1 | ⟨h1, h2, h3, s, hs, hsf, hsc, hsC, h4⟩ | ⟨h1, h2⟩
    · have h2 := done hi h1
      exact ⟨.inl h2, fun h3 => by obtain ⟨⟨f, hf, hfc⟩, -⟩ := h2; exact absurd hfc (h3 f hf)⟩
    · exact ⟨.inr (.inl ⟨h1, rfl⟩), fun _ _ => at0 h1⟩
    · obtain ⟨k, rfl, hk⟩ := get s hs hsf hi
      refine ⟨.inr (.inr (.inl ⟨h1, h1, h2, le_rfl, h3, k, ⟨hk, hsc, fun f hf hfc => ?_⟩, rfl, h4, hsC.2.2⟩)), fun h5 => absurd hsc (h5 k hk)⟩
      exact hsC.2.1 _ (mem_seenBy (ne_of h hf hi')) hf (Eq.trans hfc hsc.symm)
    · have R : ∀ f, Foll n (x f).1 → (x f).2 = rowOf col Ξ f ∧ x f = x f := fun f hf => ⟨h1 _ (mem_seenBy (ne_of h hf hi')) hf, rfl⟩
      rcases h2 with (h2 | ⟨s, hs, hsf, ho, ⟨σ, s0, s1, e1, e2⟩, -⟩) | ⟨h2, h3, h4, h5⟩
      · exact ⟨.inr (.inl ⟨h2, rfl⟩), fun _ _ => at0 h2⟩
      · obtain ⟨k, rfl, hk⟩ := get s hs hsf hi
        have e3 : x j = onWay β Ξ (signalFor col x β Ξ k) σ := by
          refine Prod.ext ?_ ?_
          · show (x j).1 = β + σ * ((signalFor col x β Ξ k).1 - β)
            have : (x j).1 - β = σ * ((signalFor col x β Ξ k).1 - β) := e1
            linarith
          · show (x j).2 = Ξ + σ * ((signalFor col x β Ξ k).2 - Ξ)
            have : (x j).2 - Ξ = σ * ((signalFor col x β Ξ k).2 - Ξ) := e2
            linarith
        refine ⟨.inr (.inr (.inr ⟨R, .inl ⟨k, hk, ho, σ, σ, s0, le_rfl, s1, e3, e3⟩⟩)), fun _ h6 => at0 ?_⟩
        rw [e3] at h6 ⊢
        exact Service.onWay_col h hj.1 hk ho s0 s1 h6
      · exact ⟨.inr (.inr (.inr ⟨R, .inr ⟨fun f hf => h2 _ (mem_seenBy (ne_of h hf hi')) hf, h3, h3, le_rfl, h5⟩⟩)), fun _ _ => h4⟩
  refine ⟨⟨fun f hf => ?_, fun f hf h0 => ?_, fun f hf h0 => ?_, fun f hf h0 β j hj ho hC => ?_, fun β j hj => (low β j hj).1, fun f hf h0 => ?_⟩,
    fun β j hj h1 h2 => (low β j hj).2 h1 h2⟩
  · have := final_near hF (inner_of h hf) (ne_of h hf hp)
    rw [← ge] at this
    exact ⟨rfl, this, this⟩
  · obtain ⟨β, j, hj, hC, hT⟩ := caller f hf h0
    exact ⟨β, j, hj, hC, hT, fun h' => absurd h' (by rw [sq]; exact lt_irrefl _)⟩
  · obtain ⟨β, j, hj, hC, hT⟩ := caller f hf h0
    exact ⟨β, j, hj, hC, hT, fun h' => absurd h' (by rw [sq]; exact lt_irrefl _)⟩
  · have h1 := h0.elim id id
    exact (turn f hf h1.ne' β j hj).1 h1 ho hC
  · have h1 := h0.elim id id
    refine ⟨fun g hg h2 => one_colour h hp hF hf hg (fun h' => h1 (by rw [ge, h', sub_self])) (fun h' => h2.elim id id (by rw [ge, h', sub_self])),
      fun β j hj => (turn f hf h1 β j hj).2⟩

/-- **A leader in a final view is at a quiet point near the reading**: seen by any leader, itself too. -/
theorem quiet_of (h : Team x col e) (hc : Cells x e) (hodd : ¬ Odd n) (hi : Leads x b i) (hF : InFinal n (palette col) (seenBy col x i a) Ξ) (hj : Leads x β j) :
    SevenRowGroups.Quiet e col β Ξ (x j) ∧ |(x j).2 - Ξ| ≤ (palette col).card + 1 / 2 := by
  have h5 := h.n5
  have hb0 := ne_zero h5 hodd hj.1
  have hon : (x j).1 = β → SevenRowGroups.Quiet e col β Ξ (x j) := fun h' => .inl (by rw [h', offs_base hb0])
  have hk : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hr : ∀ c : Fin m, row Ξ (palette col).card ≤ row Ξ (rk (palette col) c) := fun c => by
    have : (rk (palette col) c : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    unfold row; linarith
  have hd : row Ξ (palette col).card ≤ (x j).2 → (x j).2 ≤ Ξ → |(x j).2 - Ξ| ≤ (palette col).card + 1 / 2 := fun h1 h2 => by
    unfold row at h1; rw [abs_le]; constructor <;> linarith
  have mem : (x j, if j = i then a else col j) ∈ seenBy col x i a := Finset.mem_image_of_mem (fun k => (x k, if k = i then a else col k)) (Finset.mem_univ j)
  rcases hF.2 β hj.1 _ mem hj.2 with ⟨-, h1, h2⟩ | h1 | ⟨h1, h2, h3, -⟩ | ⟨-, (h1 | ⟨s, hs, hsf, ho, ⟨σ, s0, s1, e1, e2⟩, -⟩) | ⟨-, h1, h2, h3⟩⟩
  · have h2 : (x j).2 = row Ξ _ := h2
    exact ⟨hon h1, hd (by rw [h2]; exact hr _) (by rw [h2]; exact Service.row_card_le _ _)⟩
  · have h1 : x j = (β, Ξ) := h1
    exact ⟨hon (by rw [h1]), by rw [h1, sub_self, abs_zero]; linarith⟩
  · exact ⟨hon h1, hd ((hr _).trans h2) h3⟩
  · have h1 : x j = (β, Ξ) := h1
    exact ⟨hon (by rw [h1]), by rw [h1, sub_self, abs_zero]; linarith⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
    have hsf : Foll n (x k).1 := hsf
    have hk' := ne_of h hsf hi
    have hfk : Fol e k := (fol_iff h5 hc).2 (inner_of h hsf)
    have hck := at_col h5 hc hfk
    have es : sigOf n (palette col) β Ξ (x k, if k = i then a else col k) = sg e col β Ξ k := by
      rw [ite_eq_right hk']; unfold sigOf sg; rw [← hck]
    have e1 : (x j).1 - β = σ * ((sigOf n (palette col) β Ξ (x k, if k = i then a else col k)).1 - β) := e1
    have e2 : (x j).2 - Ξ = σ * ((sigOf n (palette col) β Ξ (x k, if k = i then a else col k)).2 - Ξ) := e2
    rw [es] at e1 e2
    have ho' : Own β (colOf e k) := by rw [← hck]; exact ho
    obtain ⟨g1, g2, g3, g4⟩ := sg_point (col := col) (Ξ := Ξ) h5 hodd hj.1 hfk ho'
    have e3 : offs β (x j).1 = σ * offs β (sg e col β Ξ k).1 := by rw [offs_end hb0, offs_end hb0, e1]; ring
    refine ⟨?_, ?_⟩
    · rcases s1.eq_or_lt with rfl | s1
      · exact .inr (.inr (.inr (.inr ⟨k, hfk, ho', Prod.ext (by linarith) (by linarith)⟩)))
      · refine .inr (.inr (.inr (.inl ?_)))
        have e4 : Ξ - (x j).2 = σ * (Ξ - (sg e col β Ξ k).2) := by linarith
        rw [e3, e4, mul_pow, mul_pow, ← mul_add, g4]
        nlinarith
    · rw [e2, abs_le]; constructor <;> nlinarith
  · exact ⟨hon h1, hd h2 h3⟩

end views

/-! ## Runs: good views while all robots rest -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' p : Fin w.1.n} {t s T N N' : ℕ} {β Ξ H R₀ : ℝ}

/-- In a good view no leader is outside. -/
theorem inside_of (D : Duo r α c e b b' l l') (hS : Snd w.1.col (plc r α c t) p) : ∀ β q, Leads (plc r α c t) β q → offs β (plc r α c t q).1 ≤ 0 := by
  intro β q hq
  obtain ⟨a, -, h1, -⟩ := hS
  have h2 : ¬ Outside β (plc r α c t q).1 := (h1 β hq.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)) hq.2).2
  have h3 := ne_zero D.n5 D.even hq.1
  unfold Outside at h2
  rw [ite_eq_right h3] at h2
  rw [offs_end h3]; exact not_lt.1 h2

/-- A good view of a service while all robots rest: the start is over.  Or the view is final. -/
theorem final_or_over (D : Duo r α c e b b' l l') (h0 : tgt r α c t = plc r α c t) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    Over r α c t ∨ ∃ a ∈ palette w.1.col, ∃ Ξ, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ := by
  have hin := inside_of D hS
  obtain ⟨a, ha, -, X, hX | hX⟩ := hS
  · have tm := team_le D hin
    obtain ⟨S, OO⟩ := SevenSeenService.serve_of tm hp hX
    have hO : Service.InOrder w.1.col (plc r α c t) (tgt r α c t) X := by rw [h0]; exact ⟨.inl ⟨S, OO⟩, SevenSeenService.serve_notLow tm S⟩
    exact .inl (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β q hq => tm.lead_near hq, X, hO⟩))
  · exact .inr ⟨a, ha, X, hX⟩

/-- **Two good views at rest end the start**: every even team of at least six robots. -/
theorem over_of_two (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (h0 : tgt r α c t = plc r α c t)
    (hS : Snd w.1.col (plc r α c t) l) (hS' : Snd w.1.col (plc r α c t) l') : Over r α c t := by
  have tm := team_le D (inside_of D hS)
  rcases final_or_over D h0 (D.lead t) hS with h | ⟨a, -, X, hX⟩
  · exact h
  rcases final_or_over D h0 (D.lead' t) hS' with h | ⟨a', -, X', hX'⟩
  · exact h
  obtain rfl := same_reading tm (D.cells t) hn D.even (D.lead t) (D.lead' t) hX hX'
  have hne : l ≠ l' := fun e1 => by
    have h1 := D.lead' t
    rw [← e1] at h1
    exact D.ne (wide_unique D.n5 (D.lead t).1 h1.1 (D.lead t).2 h1.2)
  obtain ⟨F, L⟩ := finish_of tm (D.cells t) (D.lead t) (D.lead' t) hne (fun β j hj => (D.third hj).imp And.right And.right) hX hX'
  have hO : Service.InOrder w.1.col (plc r α c t) (tgt r α c t) X := by rw [h0]; exact ⟨.inr F, L⟩
  exact .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β q hq => tm.lead_near hq, X, hO⟩)

/-- **In an open halt one leader has no good view**: every even team of at least six robots. -/
theorem halt_blind (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hH : Halt r α c t) (hO : ¬ Over r α c t) :
    ¬ Snd w.1.col (plc r α c t) l ∨ ¬ Snd w.1.col (plc r α c t) l' := by
  by_contra h
  push Not at h
  exact hO (over_of_two D hn hH.1 h.1 h.2)

/-- **In an open halt a final view takes a wrong own colour**: every even team of at least six robots.  `D.symm` gives the same for `l'`. -/
theorem wrong_colour {a : Fin w.1.m} (D : Duo r α c e b b' l l') (hH : Halt r α c t) (hO : ¬ Over r α c t)
    (hX : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ) : a ≠ w.1.col l := by
  rintro rfl
  have hin : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => by
    rw [hH.2.1 β p hp, offs_base (ne_zero D.n5 D.even hp.1)]
  have tm := team_le D hin
  have hne : l ≠ l' := fun e1 => by
    have h1 := D.lead' t
    rw [← e1] at h1
    exact D.ne (wide_unique D.n5 (D.lead t).1 h1.1 (D.lead t).2 h1.2)
  have same : ∀ p : Fin w.1.n, seenBy w.1.col (plc r α c t) p (w.1.col p) = Finset.univ.image fun j => (plc r α c t j, w.1.col j) := fun p =>
    Finset.image_congr fun j _ => by
      by_cases hj : j = p
      · simp [hj]
      · simp [hj]
  have hX' := hX
  rw [same l, ← same l'] at hX'
  obtain ⟨F, L⟩ := finish_of tm (D.cells t) (D.lead t) (D.lead' t) hne (fun β j hj => (D.third hj).imp And.right And.right) hX hX'
  have hI : Service.InOrder w.1.col (plc r α c t) (tgt r α c t) Ξ := by rw [hH.1]; exact ⟨.inr F, L⟩
  exact hO (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β q hq => tm.lead_near hq, Ξ, hI⟩))

/-- **The three cases of a last step**: a follower goes up, a follower goes down (all leaders are on their base columns), or a leader moves on its base column. -/
theorem step_split (D : Duo r α c e b b' l l') (h : LastStep r α c t) :
    ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ ∃ g, SevenLooseCut.Called r α c t g ∧
      ((plc r α c t g).2 < (tgt r α c (t + 1) g).2 ∨ (tgt r α c (t + 1) g).2 < (plc r α c t g).2)) ∨
    ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 = β ∧ r.Looks t p ∧ Snd w.1.col (plc r α c t) p ∧ (tgt r α c (t + 1) p).1 = β ∧
      (tgt r α c (t + 1) p).2 ≠ (plc r α c t p).2 := by
  rcases h with ⟨g, hg, hb⟩ | ⟨β, p, hp, h1, h2, h3, h4, h5⟩
  · refine .inl ⟨hb, g, hg, lt_or_gt_of_ne fun h6 => hg.2.2 (Prod.ext ?_ h6.symm)⟩
    have hc : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hg.1), Settle.inner_at D.n5 (D.cells t) hg.1]
  · exact .inr ⟨β, p, hp, h1, h2, h3, h5, fun h6 => h4 (Prod.ext (h5.trans h1.symm) h6)⟩

/-- **A final view while all robots rest gives `Rests`**, and the leaders are near the reading.  Every even team. -/
theorem rests_of_final {a : Fin w.1.m} (D : Duo r α c e b b' l l') (h0 : tgt r α c t = plc r α c t)
    (hin : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0) (hp : Leads (plc r α c t) β p)
    (hX : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ) :
    SevenRowGroups.Rests r α c e Ξ t ∧ ∀ β j, Leads (plc r α c t) β j → |(plc r α c t j).2 - Ξ| ≤ (palette w.1.col).card + 1 / 2 := by
  have tm := team_le D hin
  have C : Close e w.1.col Ξ (plc r α c t) :=
    SevenGoodViews.close_of_final (v := 0) D.n5 (D.cells t) hp SevenGoodForever.shows_seen (by rw [sub_zero]; exact hX)
  refine ⟨⟨C, ?_, fun β j hj => ?_⟩, fun β j hj => (quiet_of tm (D.cells t) D.even hp hX hj).2⟩
  · show Close e w.1.col Ξ (tgt r α c t)
    rw [h0]; exact C
  · show SevenRowGroups.Calm e w.1.col β Ξ (plc r α c t j) (tgt r α c t j)
    rw [h0]; exact calm_self (quiet_of tm (D.cells t) D.even hp hX hj).1

/-- **A good view while all robots rest ends the start of a `Varied` team**, within `allEpochs` epochs. -/
theorem over_of_good (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col)
    (hN : 8 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (h0 : tgt r α c t = plc r α c t)
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p)
    (hE : r.EpochsBetween (allEpochs w.1.n N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  rcases final_or_over D h0 hp hS with h | ⟨a, -, X, hX⟩
  · exact ⟨t, epochs_le hE, h⟩
  obtain ⟨hr, hh⟩ := rests_of_final D h0 (inside_of D hS) hp hX
  refine SevenNotFull.over_of_rests (R₀ := (palette w.1.col).card + 1 / 2) ⟨D.pos, D.adm, D.n5, D.two, D.even, D.stay⟩ hF hR (fun β j hj => ⟨hh β j hj, ?_⟩)
    (by linarith) hr hE
  show |(tgt r α c t j).2 - X| ≤ _
  rw [h0]; exact hh β j hj

/-- **After a halt the start of a `Varied` team is over within `allEpochs` epochs.** -/
theorem over_of_halt (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col)
    (hN : 8 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hH : Halt r α c t)
    (hE : r.EpochsBetween (allEpochs w.1.n N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨h0, hb, β, p, hp, -, a, ha, X, hX⟩ := hH
  have hin : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => by
    rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)]
  have tm := team_le D hin
  exact over_of_good D hF hR hN h0 hp ⟨a, ha, fun β' hb' q hq hw => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨tm.lead_near ⟨hb', hw⟩, fun ho => by
      have h1 : (plc r α c t j).1 = β' := hb β' j ⟨hb', hw⟩
      have ho : Outside β' (plc r α c t j).1 := ho
      unfold Outside at ho
      rw [ite_eq_right (ne_zero D.n5 D.even hb'), h1, sub_self, mul_zero] at ho
      exact lt_irrefl _ ho⟩, X, .inr hX⟩ hE

/-- **A last step of a follower that reads its own colour ends the start of a `Varied` team**, if all robots rest and the leaders are on their base columns.
`R₀` bounds the heights of the leaders. -/
theorem over_of_true (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col) {g : Fin w.1.n}
    (h0 : tgt r α c t = plc r α c t) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hg : SevenNoSink.ReadAt r α c b b' l l' t g Ξ (w.1.col g)) (hL : ∀ β p, Leads (plc r α c t) β p → |(plc r α c t p).2 - Ξ| ≤ R₀)
    (hN : 2 * (R₀ + 2 * (palette w.1.col).card + 2) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (allEpochs w.1.n N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  have fi : ∀ f, Fol e f → Inner w.1.n (plc r α c 0 f).1 := fun f hf => (fol_iff D.n5 (D.cells 0)).1 hf
  have co : ∀ f, Fol e f → (plc r α c 0 f).1 = colOf e f := fun f hf => at_col D.n5 (D.cells 0) hf
  have ge : ∀ f, (plc r α c t f).2 - rowOf w.1.col Ξ f = (plc r α c t f).2 + rk (palette w.1.col) (w.1.col f) + 1 / 2 - Ξ := fun f => by
    unfold rowOf row; ring
  have C : Close e w.1.col Ξ (plc r α c t) := by
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · have := hg.near f (fi f hf)
      rw [Function.update_eq_self] at this
      rw [ge]; exact this
    · by_contra hne
      have h1 := hg.ext f (fi f hf.1) (by
        rw [Function.update_eq_self]; intro h2; exact hne (sub_eq_zero.1 (by rw [ge, h2, sub_self])))
      rw [Function.update_eq_self] at h1
      rcases h1.2 with ⟨-, h2⟩ | ⟨-, h2⟩
      · obtain ⟨k, k1, k2, k3⟩ := hf.2 b (D.lead t).1
        have := h2 k (fi k k1) k2
        simp only [co f hf.1, co k k1] at this
        linarith
      · obtain ⟨k, k1, k2, k3⟩ := hf.2 b' (D.lead' t).1
        have := h2 k (fi k k1) k2
        simp only [co f hf.1, co k k1] at this
        linarith
  refine SevenNotFull.over_of_rests (R₀ := R₀) (Ξ := Ξ) ⟨D.pos, D.adm, D.n5, D.two, D.even, D.stay⟩ hF hR (fun β j hj => ⟨hL β j hj, ?_⟩) hN ⟨C, ?_, fun β j hj => ?_⟩ hE
  · show |(tgt r α c t j).2 - Ξ| ≤ _
    rw [h0]; exact hL β j hj
  · show Close e w.1.col Ξ (tgt r α c t)
    rw [h0]; exact C
  · show SevenRowGroups.Calm e w.1.col β Ξ (plc r α c t j) (tgt r α c t j)
    rw [h0]
    exact calm_self (.inl (by rw [hb β j hj, offs_base (ne_zero D.n5 D.even hj.1)]))

/-- **From the start, without the case of a halt**, for `Varied` teams: within `boundLast + allEpochs` epochs the start is over, or there is a last step.  If all robots rest at
this last step, then it is the step of a follower, and all leaders are on their base columns. -/
theorem start_over_or_step (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col)
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hN' : 8 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N' * (δ / α)) (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (boundLast w.1.n (palette w.1.col).card (δ / α) H N + allEpochs w.1.n N' (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t < T, LastStep r α c t ∧
      (tgt r α c t = plc r α c t → (∃ g, SevenLooseCut.Called r α c t g) ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) := by
  obtain ⟨v, E₁, E₂⟩ := epochs_add _ hE
  have hv := epochs_le E₂
  rcases start_over_or_last D hn hF hH hN W E₁ with ⟨u, hu, h⟩ | ⟨t, ht, h | h⟩
  · exact .inl ⟨u, hu.trans hv, h⟩
  · by_cases h0 : tgt r α c t = plc r α c t
    · rcases id h with ⟨g, hg, hb⟩ | ⟨β, p, hp, -, -, hS, -⟩
      · exact .inr ⟨t, by omega, h, fun _ => ⟨⟨g, hg⟩, hb⟩⟩
      · exact .inl (over_of_good D hF hR hN' h0 hp hS (epochs_earlier ht.le E₂))
    · exact .inr ⟨t, by omega, h, fun h1 => absurd h1 h0⟩
  · exact .inl (over_of_halt D hF hR hN' h (epochs_earlier ht.le E₂))

end runs

end SevenLooseHalt

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
