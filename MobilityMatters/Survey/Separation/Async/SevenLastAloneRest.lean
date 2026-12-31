module

public import MobilityMatters.Survey.Separation.Async.SevenLastAlone
public import MobilityMatters.Survey.Separation.Async.SevenLastTwoOld

@[expose] public section

/-!
# Even teams, `n ≥ 6`: a last step of a leader with one follower pending, less of case A2

Hub task 7708, after 7700 (`SevenLastAlone.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory
in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

`SevenLastAlone.over_or_left_alone` leaves five cases A1, A2, B, C, D at the first last step with moves pending.  In A2 all leaders are on their base columns with their targets, the step is that of a
leader `p`, exactly one follower `f` has an old target, and `Rests` names three kinds: (a) no follower has the colour of some leader; (b) some follower is off its row and `SevenHaltSix.Fit` forbids it;
(c) the target of `f` is at least `3/4` below its row and all other followers have one colour.  **Here (a) is closed in full, for every even `n ≥ 6`, also where (b) or (c) holds as well.  (b) is closed
for `n ≥ 8`, and for `n = 6` up to one kind of state, wherever (c) does not hold.  (c) stays open, only for an `f` whose colour none of the other followers has.**  So A2 does not go away, and A1, B, C, D are as before.

## Results

1. **No follower has the colour of some leader: the start is over in time** (`over_of_absentStep`), if a leader has a final view while one follower is pending, all leaders on their base columns with
   their targets.  This is A2(a).
2. **What is left of A2** (`over_or_far`): the colours of the leaders are `SevenLastPending.Present`, and one of two cases, listed below as A2.1 and A2.2.
3. **The reduction with less of A2** (`over_or_left_rest`), the new version of `over_or_left_alone`.
4. **All followers have one colour, and one target is far below** (`over_of_hue`): the start is over in time.
5. **A follower near its row on its way to an allowed height** (`over_of_landing`, `over_of_landing_absent`): its place may be forbidden.
6. `SevenLastAlone.over_of_absent` holds without its condition on the heights of the leaders (`over_of_quietRows`).

## Why

* **At most one follower is forbidden in a final view** (`one_wrong`).  Such a follower calls the looking leader `p` under the colour that `p` wrongly takes for its own, and it is the closest one of this
  colour; two followers cannot both be the closest.
* **(a) with a far target.**  Every colour has two robots.  If no follower has the colour of some leader, both leaders have one colour (`SevenHaltSix.absent_both`), so `f` has the colour of another
  follower.  If the followers beside `f` have one colour, then all followers have it.  A view of a service shows two colours of followers (`final_of_hue`), so there is none, and while `f` is `3/4` off its
  row there is no final view.  Both leaders are blind, and `SevenLastMono.blind_end` ends the start.
* **The followers beside `f` do not move** in this case (`still_look`): one that moves is called by a leader of its own colour, and there is none.
* **`f` itself is the forbidden one, and its target is allowed.**  Nothing else has to be excluded but that a leader goes away before `f` has landed.  With `Present` all followers within `1/4` of their
  rows are never all on one height, so there is no homecoming, and a leader outside ends the start; when `f` has landed, `SevenHaltSix.over_of_fit` applies.  Without `Present` nobody rises before
  the first look of `f`, so `SevenLooseReturn.Loose` lasts, and then all followers rest on their rows (`over_of_quietRows`).
* **Another follower `g` is the forbidden one.**  It rests, so its target is forbidden too: `SevenLastPlain.over_of_oldNear` if the target of `f` is allowed, else `SevenLastTwoOld.over_of_forbidden` with
  `M = {f}`.  This needs a follower beside `f` and `g` that is not `First` beside `f`; for `n ≥ 8` there is one.

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Frame* is `hF : IsFrame`.  *Low* is `hH`: in the frame each leader is at most `H` above each
follower.  *Sizes* are `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + cκ + d ≤ J(δ/α)`, with `κ` the number of colours and `(c, d)` as given.  *Epochs* is `hE`: that many epochs follow, up to `T`;
the conclusion is `Over` at some time `u ≤ T`, which may be before `t`.  *Home* is `hb`: each leader is on its base column and so is its target.  *Loose* is `L : SevenLooseReturn.Loose` at `t`.  *One
pending* is `hf`, `hft`, `rest`: `f` is a follower with an old target, all other followers rest.  *Final* is `hp`, `hX`: the leader `p` has a final view under `X`.  *Row* means the row under `X` or `Ξ`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_absentStep`** (A2(a)) | `D`, `6 ≤ n`, Frame, Low, Sizes `(8, 10)`, Loose, Home, One pending, Final, `hP` (not `Present`), Epochs (`aloneEpochs`) | PROVED here, over time |
| **`over_or_far`** | the same without `hP`: over, or A2.1 or A2.2 | PROVED here, over time; the two cases are OPEN |
| **`over_or_left_rest`** | `D`, `6 ≤ n`, Frame, Low, Sizes `(8, 10)`, `K : LooseOrder` at `s`, Epochs (`leftEpochs6 + 2 aloneEpochs`): over, or a first last step in A1, A2, B, C or D | PROVED here, over time; the five cases are OPEN |
| **`over_of_hue`** | `D`, `6 ≤ n`, Frame, Low, Sizes `(7, 8 + D₀)`, `hD` (`D₀` at least `κ + 1/2`), Home, Loose, `one` (all followers have one colour), `hf`, `rest` (the others rest, at most `1/4` off their rows), `hk`, `kf`, `k0` (`k` is one of them, on its row), `far`, `dp` (the target of `f` between `3/4` and `D₀` below its row), Epochs (`J + N + 5`) | PROVED here, over time |
| `over_of_landing` | `D`, `6 ≤ n`, Frame, Low, Sizes `(7, 8)`, Home, `hP` (`Present`), `hf`, `rest` (the others rest as `Fit` allows), `place` (`f` at most `1/4` off its row), `old` (its target is allowed), Epochs (`1 + haltEpochs`) | PROVED here, over time |
| `over_of_landing_absent` | `D`, `6 ≤ n`, Frame, Low, Sizes `(7, 8)`, Home, Loose, `ab` (`SevenLastAlone.Absent`), `hf`, `rest` (the others rest on their rows), `place` (as before), `old` (the target of `f` is on its row), Epochs (`2 + absentEpochs`) | PROVED here, over time |
| `over_of_quietRows` | `D`, `6 ≤ n`, Frame, Low, Sizes `(7, 8)`, `ab`, `S : SevenLastAlone.Quiet`, Epochs (`1 + absentEpochs`) | PROVED here, over time |
| `final_of_hue` | `Team`, `one` (all followers have one colour), `hp`, `hS` (a good view of a leader) | PROVED here, one view |
| `still_look` | `SevenLastTwoOld.Keel`, `Team`, `n` even, `home` (leaders on their base columns), `hF`, `small` (`i` less than `3/4` off its row), `none` (no leader has its colour), `hT` (its look) | PROVED here, one look |
| `one_wrong` | `Team`, `n` even, `hp`, `hI` (a final view), two followers that `Fit` forbids | PROVED here, one view |
| `rim_go` | `O : Opn`, `6 ≤ n`, `t ≤ T`, `R`, `R'` (both leaders `Rim`), `no` (no homecoming), `fin` (a good view of `l'` at home is final) | PROVED here, one event |
| `look_first`, `same_fst` | `D`; an epoch; a follower | PROVED here |
| `Ward.symm`, `none`, `keel`, `rest_next`, `early`, `blind`, `late` | `A : Ward`, `S : Hushed` (not for `symm`, `none`); `keel`, `none` a `Team`; `rest_next` `t ≤ T`; `early` `L : Loose`, `nl` (no look of `f` before `v`), epochs, `Q` (one colour, or `f` near its row with its target); `blind` `one`, `far` (the place of `f`); `late` also `hD`, `h0` (`f` rests), `low`, `dp` | PROVED here, over time |
| `Ward`, `Hushed` | | DEFINED: states inside the proofs, in no conclusion |

**Not covered here.**  At the first last step `t`, `Loose` holds, some robot has an old target, and one of these is true.

* **A1.**  As in `SevenLastAlone.lean`: a leader strictly inside its base column with its target on it, all followers exactly on their rows, at most one of them with an old target.  Nothing is proved on
  it here.  By hand, no Lean statement: the height of this target is less than `1/3` above and at most `1/3` below the level `X`, by the clauses that can give it (a level leg of the break, or
  the way home from a signal point); what this does not exclude is a call for a wrong rank before the leader leaves a signal point, or a far target of the pending follower, and these lead to A2.1.
* **A2.1.**  Home, the step of a leader `p` with a final view under `X`, one follower `f` pending, `Present`; the target of `f` is at least `3/4` below its row, all other followers have one colour, and `f`
  has another one.  So `f` is the only follower of its colour.  This includes the states in which some follower is forbidden.  It is the state of case D1 with the step of a leader in place of
  that of a follower.  What is missing is what follows a service that begins when `f` comes to the row `R` of the others, or to its own row under `R`, while both leaders are at `R`.
* **A2.2.**  `n = 6`, Home, the step of `p`, `f` pending, `Present`; another follower `g` rests at a height that `Fit` forbids, `Fit` forbids the target of `f` too, and each of the two others is
  the closest one of its colour, `f` left out, for a leader of this colour.  By hand, no Lean statement: here the followers can have a second reading, under which `g` is on its row.
* **B.**  Some leader has an old target off its base column, inside or outside: not touched.
* **C** and **D** as in `SevenLastSixAway.lean` (tasks 7709 and 7710).

Also not covered: that a run comes to `LooseOrder` from every entry to the start; what follows such a last step in the five cases, so a bound for the whole start; `n = 4`; odd teams; the correctness of
the whole program and the headline row for Theorem 2.  No admitted run that is never over is given, and none is excluded in the cases A1, A2, B, C, D.

No simulation and no search was run for this file; all statements marked PROVED are proofs.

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

namespace SevenLastAloneRest

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn Rel)
open SevenLoosePending (team_le)
open SevenLooseInner (LastStep row_ex)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseReturn (Loose LastRise)
open SevenOver (HomeX)
open SevenHaltSix
open SevenLastFalls (gap_eq look_read TwoBeside)
open SevenLastPending (Present TwoHues)
open SevenLastTwoOld (Keel)
open SevenLastAlone (home_of calm_of absentEpochs aloneEpochs over_of_absent Rests)

/-! ## One view -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {M : Finset (Fin n)} {β Ξ X ρ : ℝ} {p i f g k j : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **If all followers have one colour, a good view of a leader is one of the final phase**: a service shows two colours of followers. -/
theorem final_of_hue (h : Team x col e) (one : ∀ i j, Foll n (x i).1 → Foll n (x j).1 → col i = col j) (hp : Leads x β p) (hS : Snd col x p) :
    ∃ a ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x p a) X := by
  obtain ⟨c, hc, -, X, hX | hX⟩ := id hS
  swap
  · exact ⟨c, hc, X, hX⟩
  obtain ⟨z, hz, z', hz', hzF, hzF', hne⟩ := hX.1
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hz'
  refine absurd ?_ hne
  show (if j = p then c else col j) = if j' = p then c else col j'
  rw [ite_eq_right (ne_of h hzF hp), ite_eq_right (ne_of h hzF' hp)]
  exact one j j' hzF hzF'

/-- **A follower near its row whose colour no leader has stays at its height.** -/
theorem still_look (A : Keel M col x Ξ k j) (h : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hF : Foll n (x i).1)
    (small : |gap col x Ξ i| < 3 / 4) (none : ∀ β p, Leads x β p → col p ≠ col i) (hT : Turn col x i ρ z) : z.2 = (x i).2 := by
  rcases look_read h ho hF hT home with rfl | ⟨a, X, V, β, s, -, -, hz, -, hs'⟩
  · rfl
  obtain rfl := A.truth V hF small
  obtain rfl := A.level V hF
  have g0 : (x i).2 - row X (rk (palette col) (col i)) = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h0
    exact none β p hp hc
  have s0 : s = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, hc, -⟩ := hs' h0
    exact none β p hp hc
  rw [hz, s0, show row X (rk (palette col) (col i)) = (x i).2 by linarith]; ring

/-- **At most one follower is not `Fit` in a final view**: it is the closest one of the colour that the looking leader takes for its own. -/
theorem one_wrong (h : Team x col e) (ho : ¬ Odd n) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p a) X)
    (hf : Foll n (x f).1) (bf : ¬ Fit col x f (gap col x X f)) (hg : Foll n (x g).1) (bg : ¬ Fit col x g (gap col x X g)) : f = g := by
  have key : ∀ i, Foll n (x i).1 → ¬ Fit col x i (gap col x X i) → col i = a ∧ ∀ k, Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β| := by
    intro i hi hb
    have i0 : gap col x X i ≠ 0 := fun h0 => hb (by rw [h0]; exact .zero)
    obtain ⟨β', q, hq, hc, h3, h4⟩ := final_off hI (inner_of h hi) (ne_of h hi hp) (lev_ne i0)
    by_cases hqp : q = p
    · subst hqp
      obtain rfl : β' = β := wide_unique h.n5 hq.1 hp.1 hq.2 hp.2
      rw [ite_eq_left rfl] at hc
      exact ⟨hc.symm, fun k hk hkc => h3 k (ne_of h hk hp) (inner_of h hk) (hkc.trans hc)⟩
    · rw [ite_eq_right hqp] at hc
      refine absurd ⟨by rw [← lev_gap]; exact final_near hI (inner_of h hi) (ne_of h hi hp), fun _ => ⟨β', q, hq, ⟨hi, hc.symm, fun k hk hkc => ?_⟩, towards_lev h4⟩⟩ hb
      exact h3 k (ne_of h hk hp) (inner_of h hk) (hkc.trans hc)
  obtain ⟨c1, d1⟩ := key f hf bf
  obtain ⟨c2, d2⟩ := key g hg bg
  exact only_one h ho hp.1 hf hg (d1 g hg c2) (d2 f hf c1)

end static

/-! ## Runs -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β H X Ξ B D₀ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g p k j : Fin w.1.n}
  {s t τ u v T N J : ℕ} {a : Fin w.1.m} {x₀ : Fin w.1.n → ℝ × ℝ}

/-- The first look of a robot in an epoch. -/
theorem look_first (D : Duo r α c e b b' l l') (E : r.Epoch t u) (i : Fin w.1.n) : ∃ v, t ≤ v ∧ v < u ∧ r.Looks v i ∧ ∀ τ, t ≤ τ → τ < v → ¬ r.Looks τ i := by
  obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D E i
  have hex : ∃ v, t ≤ v ∧ r.Looks v i := ⟨q, q1, q3⟩
  obtain ⟨g1, g2⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, g1, (Nat.find_min' hex ⟨q1, q3⟩).trans_lt q2, g2, fun τ h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩

/-- **A leader does not go inside**, whatever the followers do, if there is no homecoming and its good views are those of a final phase. -/
theorem rim_go (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (ht : t ≤ T) (R : Rim r α c b l t) (R' : Rim r α c b' l' t) (no : ¬ ∃ H, HomeX (plc r α c t) H)
    (fin : Team (plc r α c t) w.1.col e → (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) → Snd w.1.col (plc r α c t) l' →
      ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) X) : Rim r α c b' l' (t + 1) := by
  have D := O.duo
  by_cases hS : Snd w.1.col (plc r α c t) l'
  swap
  · exact SevenLastMono.rim_quiet D R' ⟨no, hS⟩
  have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 l' hS) R.1
  have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l' hS) R'.1
  obtain ⟨tm, home⟩ := home_of D z1 z2
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact SevenReturns.offs_mix D.b0' _ _ _
    unfold Rim
    rw [e2, e3, z2, sub_zero, zero_add]
    exact ⟨mul_nonneg b0 R'.2.1, R'.2.1, fun h => (mul_pos_iff_of_pos_left (lt_of_le_of_ne b0 fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h)).1 h⟩
  · obtain ⟨a, ha, X, hI⟩ := fin tm home hS
    unfold Rim
    rw [e2, (final_look tm D.even (D.lead' t) home hT (O.no_wait ht) ha hI (row_ex tm (D.cells t) hn D.even (D.lead' t) hI)).1, z2, offs_base D.b0']
    exact ⟨le_rfl, le_rfl, id⟩

/-- A look of a follower keeps the abscissa. -/
theorem same_fst (D : Duo r α c e b b' l l') {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c t i).1) : (tgt r α c (t + 1) i).1 = (plc r α c t i).1 := by
  have hc' : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
  rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hi), Settle.inner_at D.n5 (D.cells t) hi]

/-! ## No follower has the colour of a leader, and one follower is pending -/

/-- What does not change: an open run in which no follower has the colour of a leader, one follower `f`, and the others at places `x₀` near their rows, `k` exactly on its row. -/
structure Ward (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' f k j : Fin w.1.n) (Ξ B : ℝ)
    (x₀ : Fin w.1.n → ℝ × ℝ) (N T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  six : 6 ≤ w.1.n
  absent : SevenLastAlone.Absent r α c l l'
  nonneg : 0 ≤ B
  rel : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t
  size : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)
  hf : Inner w.1.n (plc r α c 0 f).1
  hk : Inner w.1.n (plc r α c 0 k).1
  hj : Inner w.1.n (plc r α c 0 j).1
  kf : k ≠ f
  jf : j ≠ f
  jk : j ≠ k
  near : ∀ i, i ≠ f → Inner w.1.n (plc r α c 0 i).1 → |(x₀ i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4
  zero : (x₀ k).2 - rowOf w.1.col Ξ k = 0

/-- The followers other than `f` rest at `x₀`, and the leaders are on their base columns or outside. -/
structure Hushed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (x₀ : Fin w.1.n → ℝ × ℝ) (t : ℕ) : Prop where
  rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → plc r α c t i = x₀ i ∧ tgt r α c t i = x₀ i
  rim : Rim r α c b l t
  rim' : Rim r α c b' l' t

namespace Ward

variable (A : Ward r α c e b b' l l' f k j Ξ B x₀ N T)
include A

theorem symm : Ward r α c e b' b l' l f k j Ξ B x₀ N T :=
  ⟨A.opn.symm, A.six, A.absent.symm, A.nonneg, fun t ht => (A.rel t ht).symm, A.size, A.hf, A.hk, A.hj, A.kf, A.jf, A.jk, A.near, A.zero⟩

theorem none (tm : Team (plc r α c t) w.1.col e) {i : Fin w.1.n} (hi : Foll w.1.n (plc r α c t i).1) : ∀ β p, Leads (plc r α c t) β p → w.1.col p ≠ w.1.col i :=
  fun _ p hp hc => A.absent i (A.opn.duo.inner 0 (inner_of tm hi)) p ((A.opn.duo.third hp).imp And.right And.right) hc.symm

theorem keel (S : Hushed r α c b b' l l' f x₀ t) (tm : Team (plc r α c t) w.1.col e) : Keel {f} w.1.col (plc r α c t) Ξ k j := by
  have D := A.opn.duo
  have hk := D.inner t A.hk
  refine ⟨by simpa using A.kf, hk.foll, fun ⟨β, p, hp, hc, _⟩ => A.none tm hk.foll β p hp hc, ?_, by simpa using A.jf, (D.inner t A.hj).foll, A.jk, fun i hi hF => ?_⟩
  · unfold gap; rw [(S.rest k A.kf hk).1]; exact A.zero
  · have hi := (by simpa using hi : i ≠ f)
    unfold gap; rw [(S.rest i hi (inner_of tm hF)).1]; exact A.near i hi (D.inner 0 (inner_of tm hF))

/-- The followers other than `f` stay for ever. -/
theorem rest_next (S : Hushed r α c b b' l l' f x₀ t) (ht : t ≤ T) {i : Fin w.1.n} (hif : i ≠ f) (hi' : Inner w.1.n (plc r α c (t + 1) i).1) :
    plc r α c (t + 1) i = x₀ i ∧ tgt r α c (t + 1) i = x₀ i := by
  have D := A.opn.duo
  have hi := D.inner t hi'
  obtain ⟨k1, k2⟩ := S.rest i hif hi
  rcases D.one t i with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
  · exact ⟨by rw [e1, k2, k1]; exact mix_self _ _, e2.trans k2⟩
  · refine ⟨(congrFun e2 i).trans k1, ?_⟩
    rcases SevenLastMono.stay_or_home A.opn ht S.rim S.rim' hi hT with h | ⟨z1, z2⟩
    · exact h.trans k1
    · obtain ⟨tm, home⟩ := home_of D z1 z2
      have K := A.keel S tm
      rw [← k1]
      exact Prod.ext (same_fst D hi) (still_look K tm D.even home hi.foll ((K.near i (by simpa using hif) hi.foll).trans_lt (by norm_num)) (A.none tm hi.foll) hT)

/-- **Until `f` looks**: the others rest, there is no homecoming, and no leader goes inside.  All followers have one colour, or `f` is near its row, place and target. -/
theorem early (S : Hushed r α c b b' l l' f x₀ t) (L : Loose r α c b b' l l' t) (nl : ∀ τ, t ≤ τ → τ < v → ¬ r.Looks τ f) (hE : r.EpochsBetween (N + 2 + 1) v T)
    (Q : (∀ i j, Inner w.1.n (plc r α c 0 i).1 → Inner w.1.n (plc r α c 0 j).1 → w.1.col i = w.1.col j) ∨
      (|gap w.1.col (plc r α c t) Ξ f| ≤ 1 / 4 ∧ |(tgt r α c t f).2 - rowOf w.1.col Ξ f| ≤ 1 / 4)) :
    ∀ τ, t ≤ τ → τ ≤ v → Hushed r α c b b' l l' f x₀ τ ∧ Loose r α c b b' l l' τ ∧ tgt r α c τ f = tgt r α c t f ∧
      ((|gap w.1.col (plc r α c t) Ξ f| ≤ 1 / 4 ∧ |(tgt r α c t f).2 - rowOf w.1.col Ξ f| ≤ 1 / 4) → |gap w.1.col (plc r α c τ) Ξ f| ≤ 1 / 4) := by
  have D := A.opn.duo
  have hT := epochs_le hE
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => ⟨S, L, rfl, And.left⟩
  | succ τ hτ ih =>
    intro h
    obtain ⟨K, L, i1, i2⟩ := ih (by omega)
    have fin : ∀ {p}, (∃ β, Leads (plc r α c τ) β p) → Team (plc r α c τ) w.1.col e → (∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β) →
        Snd w.1.col (plc r α c τ) p → ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c τ) p a) X := fun ⟨β, hp⟩ tm home hS => by
      rcases Q with one | near
      · exact final_of_hue tm (fun i j hi hj => one i j (D.inner 0 (inner_of tm hi)) (D.inner 0 (inner_of tm hj))) hp hS
      · refine final_of_good tm home (Ξ := Ξ) (fun i hi => ?_) hp hS
        by_cases hif : i = f
        · rw [hif]; exact i2 near
        · exact (A.keel K tm).near i (by simpa using hif) hi
    have rest := fun i (hif : i ≠ f) hi' => A.rest_next K (by omega) hif hi'
    have no : ¬ LastRise r α c τ := fun ⟨g, hg, hl, h3, _⟩ => by
      by_cases hgf : g = f
      · exact nl τ hτ (by omega) (hgf ▸ hl)
      · rw [(rest g hgf (D.inner (τ + 1) hg)).2, (K.rest g hgf hg).1] at h3; exact lt_irrefl _ h3
    refine ⟨⟨rest, rim_go A.opn.symm A.six (by omega) K.rim' K.rim (L.no_home D) (fin ⟨b, D.lead τ⟩), rim_go A.opn A.six (by omega) K.rim K.rim' (L.no_home D) (fin ⟨b', D.lead' τ⟩)⟩,
      SevenLooseReturn.loose_step A.opn A.nonneg A.rel A.size (epochs_earlier h hE) L no, ?_⟩
    rcases D.one τ f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
    · refine ⟨e2.trans i1, fun near => ?_⟩
      have e3 : gap w.1.col (plc r α c (τ + 1)) Ξ f =
          gap w.1.col (plc r α c τ) Ξ f + β * ((tgt r α c τ f).2 - rowOf w.1.col Ξ f - gap w.1.col (plc r α c τ) Ξ f) := by
        unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
      have := SevenLastFalls.near_mix (q := 0) (by simpa using i2 near) (by simpa using near.2) b0 b1
      rw [e3, i1]; simpa using this
    · exact absurd hl (nl τ hτ (by omega))

/-- **`f` far off its row, all followers of one colour**: no homecoming, and no leader has a good view. -/
theorem blind (S : Hushed r α c b b' l l' f x₀ t) (one : ∀ i j, Inner w.1.n (plc r α c 0 i).1 → Inner w.1.n (plc r α c 0 j).1 → w.1.col i = w.1.col j)
    (far : gap w.1.col (plc r α c t) Ξ f ≤ -(3 / 4)) : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ∀ β p, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p := by
  have D := A.opn.duo
  have hk := D.inner t A.hk
  have hf := D.inner t A.hf
  refine ⟨fun ⟨H, hH, _⟩ => ?_, fun β p hp hS => ?_⟩
  · have k0 : gap w.1.col (plc r α c t) Ξ k = 0 := by unfold gap; rw [(S.rest k A.kf hk).1]; exact A.zero
    rw [gap_eq, hH k hk, one k f A.hk A.hf] at k0
    rw [gap_eq, hH f hf] at far
    linarith
  · have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 p hS) S.rim.1
    have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' p hS) S.rim'.1
    obtain ⟨tm, home⟩ := home_of D z1 z2
    obtain ⟨a, -, X, hI⟩ := final_of_hue tm (fun i j hi hj => one i j (D.inner 0 (inner_of tm hi)) (D.inner 0 (inner_of tm hj))) hp hS
    exact (A.keel S tm).no_final tm hf.foll (by rw [abs_of_nonpos (by linarith)]; linarith) hp hI

/-- **From the time at which `f` is far off its row**: it stays so, and the others rest. -/
theorem late (S : Hushed r α c b b' l l' f x₀ t) (one : ∀ i j, Inner w.1.n (plc r α c 0 i).1 → Inner w.1.n (plc r α c 0 j).1 → w.1.col i = w.1.col j)
    (hD : (palette w.1.col).card + 1 / 2 ≤ D₀) (h0 : tgt r α c t f = plc r α c t f) (far : gap w.1.col (plc r α c t) Ξ f ≤ -(3 / 4)) (low : (plc r α c t f).2 < Ξ - 1 / 4)
    (dp : -D₀ ≤ gap w.1.col (plc r α c t) Ξ f) : ∀ τ, t ≤ τ → τ ≤ T → Hushed r α c b b' l l' f x₀ τ ∧
      (gap w.1.col (plc r α c τ) Ξ f ≤ -(3 / 4) ∧ (plc r α c τ f).2 < Ξ - 1 / 4 ∧ -D₀ ≤ gap w.1.col (plc r α c τ) Ξ f) ∧
      ((tgt r α c τ f).2 - rowOf w.1.col Ξ f ≤ -(3 / 4) ∧ (tgt r α c τ f).2 < Ξ - 1 / 4 ∧ -D₀ ≤ (tgt r α c τ f).2 - rowOf w.1.col Ξ f) := by
  have D := A.opn.duo
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => ⟨S, ⟨far, low, dp⟩, by rw [h0]; exact ⟨far, low, dp⟩⟩
  | succ τ hτ ih =>
    intro h
    obtain ⟨K, ⟨p1, p2, p3⟩, q1, q2, q3⟩ := ih (by omega)
    obtain ⟨no, bl⟩ := A.blind K one p1
    refine ⟨⟨fun i hif hi' => A.rest_next K (by omega) hif hi', SevenLastMono.rim_quiet D.symm K.rim ⟨no, bl b l (D.lead τ)⟩,
      SevenLastMono.rim_quiet D K.rim' ⟨no, bl b' l' (D.lead' τ)⟩⟩, ?_⟩
    rcases D.one τ f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · have e3 : gap w.1.col (plc r α c (τ + 1)) Ξ f =
          gap w.1.col (plc r α c τ) Ξ f + β * ((tgt r α c τ f).2 - rowOf w.1.col Ξ f - gap w.1.col (plc r α c τ) Ξ f) := by
        unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
      have e4 : (plc r α c (τ + 1) f).2 = (plc r α c τ f).2 + β * ((tgt r α c τ f).2 - (plc r α c τ f).2) := by rw [e1]; rfl
      rw [e2, e3, e4]
      exact ⟨⟨SevenLastTwoOld.way_le p1 q1 b0 b1, SevenLastSixBelow.way_lt p2 q2 b0 b1, SevenLastSixBelow.way_ge p3 q3 b0 b1⟩, q1, q2, q3⟩
    · have hf := D.inner τ A.hf
      have e3 : gap w.1.col (plc r α c (τ + 1)) Ξ f = gap w.1.col (plc r α c τ) Ξ f := by rw [e2]
      rw [e3, congrFun e2 f]
      refine ⟨⟨p1, p2, p3⟩, ?_⟩
      rcases SevenLastMono.stay_or_home A.opn (by omega) K.rim K.rim' hf hT with h | ⟨z1, z2⟩
      · rw [h]; exact ⟨p1, p2, p3⟩
      · obtain ⟨tm, home⟩ := home_of D z1 z2
        obtain ⟨m1, -, -, m2, m3⟩ := (A.keel K tm).look_any tm D.even home hf.foll hT p2 p3 hD
        exact ⟨m1 p1, m2, m3⟩

end Ward

/-- **All followers have one colour, and one of them has an old target far below its row: the start is over in time.**  The others rest within `1/4` of their rows, one of them, `k`, exactly on its row. -/
theorem over_of_hue (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 + D₀ ≤ J * (δ / α))
    (hD : (palette w.1.col).card + 1 / 2 ≤ D₀) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (L : Loose r α c b b' l l' t)
    (one : ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → w.1.col i = w.1.col j) (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i ∧ |gap w.1.col (plc r α c t) Ξ i| ≤ 1 / 4)
    (hk : Inner w.1.n (plc r α c t k).1) (kf : k ≠ f) (k0 : gap w.1.col (plc r α c t) Ξ k = 0) (far : (tgt r α c t f).2 - rowOf w.1.col Ξ f ≤ -(3 / 4))
    (dp : -D₀ ≤ (tgt r α c t f).2 - rowOf w.1.col Ξ f) (hE : r.EpochsBetween (J + N + 5) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have one0 : ∀ i j, Inner w.1.n (plc r α c 0 i).1 → Inner w.1.n (plc r α c 0 j).1 → w.1.col i = w.1.col j := fun i j hi hj => one i j (D.inner t hi) (D.inner t hj)
  -- a leader with the colour of the followers would leave one colour only
  have ab : SevenLastAlone.Absent r α c l l' := by
    by_contra h
    have hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p := by
      by_contra hP
      refine h fun i hi p hp => ?_
      rcases hp with rfl | rfl
      · exact absent_both D tm hP b _ (D.lead t) i (D.inner t hi).foll
      · exact absent_both D tm hP b' _ (D.lead' t) i (D.inner t hi).foll
    have all : ∀ i, w.1.col i = w.1.col f := fun i => by
      rcases tm.foll_or i with hi | ⟨β, hi⟩
      · exact one i f (inner_of tm hi) hf
      · obtain ⟨g, hg, hc⟩ := hP i ((D.third hi).imp And.right And.right)
        rw [← hc]; exact one g f (D.inner t hg) hf
    obtain ⟨i, i', hne⟩ := D.two
    exact hne ((all i).trans (all i').symm)
  obtain ⟨j, jk, jf, -, hj⟩ := foll_ne tm hn D.even k f f
  have A : Ward r α c e b b' l l' f k j Ξ (H + 4 * (palette w.1.col).card + 5) (plc r α c t) N T :=
    ⟨O, hn, ab, hB, hR, by linarith, D.inner 0 hf, D.inner 0 hk, D.inner 0 (inner_of tm hj), kf, jf, jk, fun i hi hi' => (rest i hi (D.inner t hi')).2, k0⟩
  have S : Hushed r α c b b' l l' f (plc r α c t) t :=
    ⟨fun i hi hi' => ⟨rfl, (rest i hi hi').1⟩, rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2, rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2⟩
  rw [show J + N + 5 = J + (N + 2 + 1) + 1 + 1 by ring] at hE
  obtain ⟨u, E, hE⟩ := hE
  have hE : r.EpochsBetween (J + (N + 2 + 1) + 1) u T := hE
  obtain ⟨v, v1, v2, hl, nl⟩ := look_first D E f
  have hE' := epochs_earlier v2.le hE
  have hv := epochs_le hE'
  obtain ⟨S', -, e1, -⟩ := A.early S L nl (epochs_fewer hE' (by omega)) (.inl one0) v v1 le_rfl
  have e0 := (D.look hl).1
  have pv : plc r α c v f = tgt r α c t f := e0.symm.trans e1
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  have re : rowOf w.1.col Ξ f = Ξ - (rk (palette w.1.col) (w.1.col f) + 1 / 2) := rfl
  have G := A.late S' one0 hD e0 (by unfold gap; rw [pv]; exact far) (by rw [pv]; linarith) (by unfold gap; rw [pv]; exact dp)
  refine SevenLastMono.blind_end (F := Ξ - (palette w.1.col).card - 1 / 2 - D₀) (y := rowOf w.1.col Ξ k) O hB hR (by linarith) A.hk J v S'.rim'
    (fun τ h1 h2 => ?_) (fun τ h1 h2 i hi => ?_) (fun τ h1 h2 => ?_) ?_ hE'
  · obtain ⟨no, bl⟩ := A.blind (G τ h1 h2).1 one0 (G τ h1 h2).2.1.1
    exact ⟨no, bl b' l' (D.lead' τ)⟩
  · have h4 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    by_cases hif : i = f
    · subst hif
      have h3 := (G τ h1 h2).2.1.2.2
      rw [gap_eq] at h3; linarith
    · have h3 := (abs_le.1 (A.near i hif (D.inner 0 hi))).1
      rw [((G τ h1 h2).1.rest i hif hi).1]
      have re' : rowOf w.1.col Ξ i = Ξ - (rk (palette w.1.col) (w.1.col i) + 1 / 2) := rfl
      linarith
  · obtain ⟨h3, h4⟩ := (G τ h1 h2).1.rest k kf (D.inner τ A.hk)
    have h5 : (plc r α c t k).2 - rowOf w.1.col Ξ k = 0 := k0
    rw [h3, h4, h5, abs_zero]; norm_num
  · have h1 := ((hR v hv).2 k (D.inner v A.hk)).2.1
    have h3 : (plc r α c v k).2 = rowOf w.1.col Ξ k := by rw [(S'.rest k kf (D.inner v A.hk)).1]; exact sub_eq_zero.1 k0
    have h4 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := Nat.cast_nonneg _
    have re' : rowOf w.1.col Ξ k = Ξ - (rk (palette w.1.col) (w.1.col k) + 1 / 2) := rfl
    linarith

/-- **`SevenLastAlone.over_of_absent` without a condition on the heights of the leaders**: one epoch later no leader is below the lowest row, or it would never have a good view again. -/
theorem over_of_quietRows (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 ≤ J * (δ / α)) (ab : SevenLastAlone.Absent r α c l l')
    (S : SevenLastAlone.Quiet r α c b b' l l' X t) (hE : r.EpochsBetween (1 + absentEpochs J N) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add _ hE
  have hu' : u' ≤ u := hu'
  obtain ⟨T₁, E₁, E'⟩ := epochs_add _ (show r.EpochsBetween (J + 2 + (1 + (J + 2)) + ((N + 2 + 1) + (N + 2 + 1))) u T from hE)
  obtain ⟨T₂, E₂, E₃⟩ := epochs_add _ E'
  have g1 := epochs_le E₁
  have g2 := epochs_le E₂
  have E₀ := epochs_fewer E₁ (Nat.le_add_right (J + 2) _)
  have hJ' : H + 4 * (palette w.1.col).card + 5 + 3 * (palette w.1.col).card + 3 ≤ J * (δ / α) := by linarith
  have key : ∀ {b b' l l'} (O : Opn r α c e b b' l l' T) (_ : ∀ t ≤ T, Rel r α c (H + 4 * (palette w.1.col).card + 5) l t ∧ Rel r α c (H + 4 * (palette w.1.col).card + 5) l' t)
      (_ : SevenLastAlone.Absent r α c l l') (_ : SevenLastAlone.Quiet r α c b b' l l' X t), row X (palette w.1.col).card ≤ (plc r α c u l').2 := by
    intro b b' l l' O hR ab S
    have C := calm_of O hn ab hB0 hR (by linarith) E₂ E₃ S
    obtain ⟨q, q1, q2, -, q3, -⟩ := SevenLooseCut.next_look O.duo E l'
    have C' := calm_of O hn ab hB0 hR (by linarith) E₂ E₃ (C.state q q1 (by omega))
    refine C'.above (s₁ := u) ?_ (fun τ h1 h2 => C'.not_low hJ' h1 (epochs_earlier h2 E₀)) u (by omega) le_rfl
    rw [q3]
    exact C.not_low hJ' le_rfl (epochs_earlier (by omega) E₀)
  have C := calm_of O hn ab hB0 hR (by linarith) E₂ E₃ S
  exact hO (over_of_absent D hn hF hH hN hJ ab (C.state u (by have := E.1; omega) (by omega))
    ⟨key O.symm (fun t ht => (hR t ht).symm) ab.symm S.symm, key O hR ab S⟩ hE)

/-- **No follower has the colour of a leader, and one follower `f` near its row is on its way to it**; the others rest exactly on their rows.  The start is over in time. -/
theorem over_of_landing_absent (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (L : Loose r α c b b' l l' t) (ab : SevenLastAlone.Absent r α c l l')
    (hf : Inner w.1.n (plc r α c t f).1) (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i ∧ gap w.1.col (plc r α c t) Ξ i = 0)
    (place : |gap w.1.col (plc r α c t) Ξ f| ≤ 1 / 4) (old : (tgt r α c t f).2 - rowOf w.1.col Ξ f = 0) (hE : r.EpochsBetween (1 + (1 + absentEpochs J N)) t T) :
    ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨k, kf, -, -, hk⟩ := foll_ne tm hn D.even f f f
  obtain ⟨j, jk, jf, -, hj⟩ := foll_ne tm hn D.even k f f
  have hk := inner_of tm hk
  have A : Ward r α c e b b' l l' f k j Ξ (H + 4 * (palette w.1.col).card + 5) (plc r α c t) N T :=
    ⟨O, hn, ab, hB, hR, by linarith, D.inner 0 hf, D.inner 0 hk, D.inner 0 (inner_of tm hj), kf, jf, jk,
      fun i hi hi' => by have := (rest i hi (D.inner t hi')).2; unfold gap at this; rw [this, abs_zero]; norm_num, (rest k kf hk).2⟩
  have S : Hushed r α c b b' l l' f (plc r α c t) t :=
    ⟨fun i hi hi' => ⟨rfl, (rest i hi hi').1⟩, rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2, rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2⟩
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add _ hE
  have hu' : u' ≤ u := hu'
  obtain ⟨v, v1, v2, hl, nl⟩ := look_first D E f
  have hE' := epochs_earlier (by omega : v ≤ u) hE
  obtain ⟨S', L', e1, -⟩ := A.early S L nl (epochs_fewer hE' (by unfold absentEpochs; omega)) (.inr ⟨place, by rw [old, abs_zero]; norm_num⟩) v v1 le_rfl
  have e0 := (D.look hl).1
  refine hO (over_of_quietRows D hn hF hH hN hJ ab (X := Ξ) ⟨fun i hi => ?_, L', S'.rim, S'.rim'⟩ hE')
  by_cases hif : i = f
  · rw [hif]; exact ⟨e0, by unfold gap; rw [← e0, e1]; exact old⟩
  · obtain ⟨h1, h2⟩ := S'.rest i hif hi
    exact ⟨h2.trans h1.symm, by unfold gap; rw [h1]; exact (rest i hif (D.inner t hi)).2⟩

/-- **One follower `f` near its row is on its way to an allowed height**; the others rest as `Fit` allows, and followers have the colours of both leaders.  The place of `f` may be forbidden.
The start is over in time. -/
theorem over_of_landing (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hP : Present r α c l l')
    (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i ∧ Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) Ξ i))
    (place : |gap w.1.col (plc r α c t) Ξ f| ≤ 1 / 4) (old : Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col Ξ f))
    (hE : r.EpochsBetween (1 + haltEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have tm₀ := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨k, kf, hkF, hkN⟩ := free_ex tm₀ hn D.even f
  obtain ⟨j, jk, -, -, hj⟩ := foll_ne tm₀ hn D.even k k k
  have hk := inner_of tm₀ hkF
  have k0 : gap w.1.col (plc r α c t) Ξ k = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, hq, -⟩ := (rest k kf hk).2.2 h0
    exact hkN β p hp hq
  have free : ¬ SevenLastPending.First ∅ w.1.col (plc r α c t) k := fun ⟨β, p, hp, hc, h⟩ => hkN β p hp ⟨hkF, hc.symm, fun i hi hic => h i (Finset.notMem_empty i) hi (hic.trans hc)⟩
  -- all followers within `1/4` of their rows: no homecoming
  have noh : ∀ τ, (∀ i, Inner w.1.n (plc r α c τ i).1 → |gap w.1.col (plc r α c τ) Ξ i| ≤ 1 / 4) → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ near ⟨H, hH, _⟩ => by
    have all : ∀ i, w.1.col i = w.1.col f := fun i => by
      have foll : ∀ g, Inner w.1.n (plc r α c 0 g).1 → w.1.col g = w.1.col f := fun g hg =>
        level_colour (near g (D.inner τ hg)) (near f (D.inner τ hf)) ((hH g (D.inner τ hg)).trans (hH f (D.inner τ hf)).symm)
      rcases tm₀.foll_or i with hi | ⟨β, hi⟩
      · exact foll i (D.inner 0 (inner_of tm₀ hi))
      · obtain ⟨g, hg, hc⟩ := hP i ((D.third hi).imp And.right And.right)
        rw [← hc]; exact foll g hg
    obtain ⟨i, i', hne⟩ := D.two
    exact hne ((all i).trans (all i').symm)
  have G : ∀ τ, t ≤ τ → τ ≤ T → (∀ i, Inner w.1.n (plc r α c τ i).1 → |gap w.1.col (plc r α c τ) Ξ i| ≤ 1 / 4 ∧ (i ≠ f → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c τ) Ξ i)) ∧
      Fit w.1.col (plc r α c t) i ((tgt r α c τ i).2 - rowOf w.1.col Ξ i)) ∧ gap w.1.col (plc r α c τ) Ξ k = 0 ∧ (tgt r α c τ k).2 - rowOf w.1.col Ξ k = 0 ∧
      Rim r α c b l τ ∧ Rim r α c b' l' τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      refine fun _ => ⟨fun i hi => ?_, k0, by rw [(rest k kf hk).1]; exact k0, rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2, rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2⟩
      by_cases hif : i = f
      · subst hif; exact ⟨place, fun h => absurd rfl h, old⟩
      · obtain ⟨h1, h2⟩ := rest i hif hi
        exact ⟨h2.1, fun _ => h2, by rw [h1]; exact h2⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨F, k1, k2, R, R'⟩ := ih (by omega)
      have no := noh τ fun i hi => (F i hi).1
      have fin : ∀ {p}, (∃ β, Leads (plc r α c τ) β p) → Team (plc r α c τ) w.1.col e → (∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β) →
          Snd w.1.col (plc r α c τ) p → ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c τ) p a) X := fun ⟨β, hp⟩ tm home hS =>
        final_of_good tm home (Ξ := Ξ) (fun i hi => (F i (inner_of tm hi)).1) hp hS
      have step : ∀ i, Inner w.1.n (plc r α c τ i).1 → (|gap w.1.col (plc r α c (τ + 1)) Ξ i| ≤ 1 / 4 ∧ (i ≠ f → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c (τ + 1)) Ξ i)) ∧
          Fit w.1.col (plc r α c t) i ((tgt r α c (τ + 1) i).2 - rowOf w.1.col Ξ i)) ∧
          (i = k → gap w.1.col (plc r α c (τ + 1)) Ξ k = 0 ∧ (tgt r α c (τ + 1) k).2 - rowOf w.1.col Ξ k = 0) := by
        intro i hi
        obtain ⟨f1, f2, f3⟩ := F i hi
        rcases D.one τ i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
        · have e3 : gap w.1.col (plc r α c (τ + 1)) Ξ i =
              gap w.1.col (plc r α c τ) Ξ i + β * ((tgt r α c τ i).2 - rowOf w.1.col Ξ i - gap w.1.col (plc r α c τ) Ξ i) := by
            unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
          have := SevenLastFalls.near_mix (q := 0) (by simpa using f1) (by simpa using f3.1) b0 b1
          refine ⟨⟨by rw [e3]; simpa using this, fun hif => by rw [e3]; exact (f2 hif).mix f3 b0 b1, by rw [e2]; exact f3⟩, ?_⟩
          rintro rfl
          rw [e3, e2, k1, k2]; exact ⟨by ring, rfl⟩
        · have e3 : gap w.1.col (plc r α c (τ + 1)) Ξ i = gap w.1.col (plc r α c τ) Ξ i := by rw [e2]
          have f4 : Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c τ) Ξ i) := by rw [e0] at f3; exact f3
          suffices h5 : Fit w.1.col (plc r α c t) i ((tgt r α c (τ + 1) i).2 - rowOf w.1.col Ξ i) ∧ (i = k → (tgt r α c (τ + 1) k).2 - rowOf w.1.col Ξ k = 0) by
            refine ⟨⟨by rw [e3]; exact f1, fun _ => by rw [e3]; exact f4, h5.1⟩, ?_⟩
            rintro rfl
            exact ⟨by rw [e3]; exact k1, h5.2 rfl⟩
          rcases SevenLastMono.stay_or_home O (by omega) R R' hi hT with h | ⟨z1, z2⟩
          · rw [h]
            refine ⟨f4, ?_⟩
            rintro rfl
            rw [h]; exact k1
          · obtain ⟨tm, home⟩ := home_of D z1 z2
            have K : Keel ∅ w.1.col (plc r α c τ) Ξ k j := ⟨Finset.notMem_empty _, (D.inner τ hk).foll, fun h => free (h.same tm tm₀ (D.inner τ hk).foll), k1, Finset.notMem_empty _,
              (D.inner τ (inner_of tm₀ hj)).foll, jk, fun i _ hi => (F i (inner_of tm hi)).1⟩
            by_cases hik : i = k
            · subst hik
              have h0 := (K.look_near tm D.even home hi.foll (Finset.notMem_empty _) hT).2 rfl
              exact ⟨by rw [h0]; exact .zero, fun _ => h0⟩
            · refine ⟨(fit_look tm D.even hi.foll hT home (f4.same tm₀ tm) ⟨k, Ne.symm hik, K.fk, k1, fun β p hp hq => hkN β p ((tm.same_lead tm₀).2 hp) (tm.same_caller tm₀ hq)⟩).same tm tm₀,
                fun h => absurd h hik⟩
      have hk' := (step k (D.inner τ hk)).2 rfl
      exact ⟨fun i hi => (step i (D.inner τ hi)).1, hk'.1, hk'.2, rim_go O.symm hn (by omega) R' R no (fin ⟨b, D.lead τ⟩), rim_go O hn (by omega) R R' no (fin ⟨b', D.lead' τ⟩)⟩
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add _ hE
  have hu' : u' ≤ u := hu'
  obtain ⟨v, v1, v2, hl, pv, tv⟩ := SevenLooseCut.next_look D E f
  have hE' := epochs_earlier (by omega : v ≤ u) hE
  have hv := epochs_le hE'
  obtain ⟨F, -, -, R, R'⟩ := G v v1 hv
  have col : ∀ {b b' l l'} (O : Opn r α c e b b' l l' T) (_ : ∀ t ≤ T, Rel r α c (H + 4 * (palette w.1.col).card + 5) l t ∧ Rel r α c (H + 4 * (palette w.1.col).card + 5) l' t)
      (_ : Rim r α c b' l' v), offs b' (plc r α c v l').1 = 0 ∧ offs b' (tgt r α c v l').1 = 0 := by
    intro b b' l l' O hR R'
    have z : offs b' (tgt r α c v l').1 = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) R'.2.1
      obtain ⟨q, E, hq⟩ : r.EpochsBetween (N + 2 + 1) v T := epochs_fewer hE' (by unfold haltEpochs; omega)
      obtain ⟨q', q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look O.duo E l'
      exact O.outside_end hB hR (s := q') ⟨by rw [q3]; exact h, by rw [q4]; exact h⟩ (fun τ m1 m2 => noh τ fun i hi => ((G τ (by omega) m2).1 i hi).1) (by linarith)
        (epochs_earlier q2.le hq)
    exact ⟨le_antisymm (not_lt.1 fun h => (R'.2.2 h).ne' z) R'.1, z⟩
  obtain ⟨z1, z1'⟩ := col O.symm (fun t ht => (hR t ht).symm) R
  obtain ⟨z2, z2'⟩ := col O hR R'
  obtain ⟨tm, -⟩ := home_of D z1 z2
  have high : ∀ q, q = l ∨ q = l' → (tgt r α c v q).2 ≤ Ξ + (H + 4 * (palette w.1.col).card + 5) := fun q hq => by
    have k2 := (abs_le.1 (F k (D.inner v hk)).1).2
    have k3 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := Nat.cast_nonneg _
    rw [gap_eq] at k2
    rcases hq with rfl | rfl
    · linarith [((hR v hv).1 k (D.inner v hk)).2.1]
    · linarith [((hR v hv).2 k (D.inner v hk)).2.1]
  refine hO (over_of_fit D hn hF hH hN (Ξ := Ξ) (R := H + 4 * (palette w.1.col).card + 5) (by linarith) hP (fun β p hp => ?_) (fun i hi => ?_) hE')
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨base_of_offs D.b0 z1, base_of_offs D.b0 z1', high _ (.inl rfl)⟩
    · exact ⟨base_of_offs D.b0' z2, base_of_offs D.b0' z2', high _ (.inr rfl)⟩
  · obtain ⟨-, f2, f3⟩ := F i hi
    refine ⟨?_, f3.same tm₀ tm⟩
    by_cases hif : i = f
    · subst hif
      have : gap w.1.col (plc r α c v) Ξ i = (tgt r α c v i).2 - rowOf w.1.col Ξ i := by unfold gap; rw [pv, tv]
      rw [this]; exact f3.same tm₀ tm
    · exact (f2 hif).same tm₀ tm

/-! ## A last step of a leader with one follower pending -/

/-- **A final view of a leader with one follower `f` pending, all leaders on their base columns with their targets: over in time, or one of two cases.**  In both the colours of the leaders are
`Present`.  In the first one the target of `f` is at least `3/4` below its row, and all other followers have one colour, which `f` does not have.  In the second one `n = 6`, another follower `g`
rests at a forbidden height, the target of `f` is forbidden, and the two others are `First` beside `f`. -/
theorem over_or_far (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (L : Loose r α c b b' l l' t)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1) (hft : tgt r α c t f ≠ plc r α c t f)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (hp : Leads (plc r α c t) β p)
    (hX : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (hE : r.EpochsBetween (aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ (Present r α c l l' ∧
      (((tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4) ∧ ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ w.1.col f ∧
          ∀ j, j ≠ f → Inner w.1.n (plc r α c t j).1 → w.1.col i = w.1.col j) ∨
        (w.1.n = 6 ∧ ∃ g, g ≠ f ∧ Inner w.1.n (plc r α c t g).1 ∧ ¬ Fit w.1.col (plc r α c t) g (gap w.1.col (plc r α c t) X g) ∧
          ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f) ∧
          ∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → SevenLastPending.First {f} w.1.col (plc r α c t) i))) := by
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  have sink := L.sink f hf
  have near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun i hi => by
    rw [← lev_gap]; exact final_near hX hi (ne_of tm hi.foll hp)
  have wrong : ∀ {i j}, Inner w.1.n (plc r α c t i).1 → ¬ Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) → Inner w.1.n (plc r α c t j).1 →
      ¬ Fit w.1.col (plc r α c t) j (gap w.1.col (plc r α c t) X j) → i = j := fun hi h1 hj h2 => one_wrong tm D.even hp hX hi.foll h1 hj.foll h2
  have re : ∀ i, rowOf w.1.col X i = X - (rk (palette w.1.col) (w.1.col i) + 1 / 2) := fun i => rfl
  have r1 : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := fun i => by exact_mod_cast rk_pos (mem_palette w.1.col i)
  have ge : ∀ i, gap w.1.col (plc r α c t) X i = (plc r α c t i).2 - rowOf w.1.col X i := fun i => rfl
  have f1 := abs_le.1 (near f hf)
  have f2 := SevenLastPending.depth O (D.inner 0 hf) t (epochs_le hE)
  have dp : -((palette w.1.col).card + 1) ≤ (tgt r α c t f).2 - rowOf w.1.col X f := by rw [ge] at f1; linarith
  have up : (tgt r α c t f).2 - rowOf w.1.col X f ≤ 1 / 4 := by rw [ge] at f1; linarith
  -- a target that is the place is no old target
  have moved : ¬ (gap w.1.col (plc r α c t) X f = 0 ∧ (tgt r α c t f).2 - rowOf w.1.col X f = 0) := fun ⟨h1, h2⟩ => by
    have hc' : Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
    refine hft (Prod.ext ?_ (by rw [ge] at h1; linarith))
    rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hf), Settle.inner_at D.n5 (D.cells t) hf]
  have absent : ¬ Present r α c l l' → SevenLastAlone.Absent r α c l l' := fun hP i hi q hq => by
    rcases hq with rfl | rfl
    · exact absent_both D tm hP b _ (D.lead t) i (D.inner t hi).foll
    · exact absent_both D tm hP b' _ (D.lead' t) i (D.inner t hi).foll
  have none : ¬ Present r α c l l' → ∀ i, Inner w.1.n (plc r α c t i).1 → ∀ v, Fit w.1.col (plc r α c t) i v → v = 0 := fun hP i hi v h => by
    by_contra h0
    obtain ⟨β, q, hq, hc, -⟩ := h.2 h0
    exact absent_both D tm hP β q hq i hi.foll hc.2.1
  -- a follower beside `f` exactly on its row, and not `First`, if some follower beside `f` and `g` is not `First`
  have zero : ∀ {i}, Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) → ¬ SevenLastPending.First {f} w.1.col (plc r α c t) i → gap w.1.col (plc r α c t) X i = 0 :=
    fun {i} hi h hN => by
      by_contra h0
      obtain ⟨β, q, hq, hc, -⟩ := h.2 h0
      exact hN ⟨β, q, hq, hc.2.1.symm, fun k _ hk hkc => hc.2.2 k hk (hkc.trans hc.2.1)⟩
  have ex : ∀ g, (∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i)) →
      (∃ k, k ≠ f ∧ k ≠ g ∧ Inner w.1.n (plc r α c t k).1 ∧ ¬ SevenLastPending.First {f} w.1.col (plc r α c t) k) →
      ∃ k, k ≠ f ∧ k ≠ g ∧ Inner w.1.n (plc r α c t k).1 ∧ ¬ SevenLastPending.First {f} w.1.col (plc r α c t) k ∧ gap w.1.col (plc r α c t) X k = 0 := fun g hfit ⟨k, h1, h2, h3, h4⟩ =>
    ⟨k, h1, h2, h3, h4, zero h3 (hfit k h1 h2 h3) h4⟩
  -- the target far below, and all other followers of one colour
  have hue : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4) → ¬ TwoBeside r α c f → (∃ k, k ≠ f ∧ Inner w.1.n (plc r α c t k).1 ∧ gap w.1.col (plc r α c t) X k = 0) → False := by
    rintro far two ⟨k, kf, hk, k0⟩
    have one : ∀ i j, i ≠ f → j ≠ f → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → w.1.col i = w.1.col j := fun i j h1 h2 h3 h4 =>
      by_contra fun h => two ⟨i, j, h1, h2, D.inner 0 h3, D.inner 0 h4, h⟩
    by_cases hc : w.1.col f = w.1.col k
    · have all : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col k := fun i hi => by
        by_cases h : i = f
        · rw [h]; exact hc
        · exact one i k h kf hi hk
      exact hO (over_of_hue (J := J) (Ξ := X) (D₀ := (palette w.1.col).card + 1) D hn hF hH hN (by linarith) (by linarith) hb L (fun i j hi hj => (all i hi).trans (all j hj).symm) hf
        (fun i hif hi => ⟨rest i hif hi, near i hi⟩) hk kf k0 far dp (epochs_fewer hE (by unfold aloneEpochs; omega)))
    · have hP : Present r α c l l' := by
        by_contra hP
        obtain ⟨i, hi, hic⟩ := tm.twice f
        rcases tm.foll_or i with h | ⟨β, h⟩
        · exact hc (hic.symm.trans (one i k hi kf (inner_of tm h) hk))
        · exact absent_both D tm hP β i h f hf.foll hic.symm
      exact hx ⟨hP, .inl ⟨far, fun i hif hi => ⟨fun h => hc (h.symm.trans (one i k hif kf hi hk)), fun j hjf hj => one i j hif hjf hi hj⟩⟩⟩
  by_cases hw : ∃ g, g ≠ f ∧ Inner w.1.n (plc r α c t g).1 ∧ ¬ Fit w.1.col (plc r α c t) g (gap w.1.col (plc r α c t) X g)
  · -- some resting follower `g` is the wrong caller
    obtain ⟨g, hgf, hg, bg⟩ := hw
    have fit : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) := fun i hi hi' => by_contra fun h => hi (wrong hi' h hg bg)
    have bg' : ¬ Fit w.1.col (plc r α c t) g ((tgt r α c t g).2 - rowOf w.1.col X g) := by rw [rest g hgf hg]; exact bg
    by_cases ff : Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)
    · refine hO (SevenLastPlain.over_of_oldNear (J := J) D hn hF hH hN (Ξ := X) (by linarith) hb hg (fun i hi hi' => ⟨fit i hi hi', ?_⟩) ((near g hg).trans_lt (by norm_num))
        (by rw [rest g hgf hg]; exact (near g hg).trans_lt (by norm_num)) bg' (epochs_fewer hE (by unfold aloneEpochs; omega)))
      by_cases hif : i = f
      · rw [hif]; exact ff
      · rw [rest i hif hi']; exact fit i hi hi'
    obtain ⟨k, kf, kg, hk, kN, k0⟩ := ex g (fun i _ h2 h3 => fit i h2 h3) (by
      by_contra hk
      push Not at hk
      by_cases hP : Present r α c l l'
      swap
      · obtain ⟨k, k1, k2, -, k3⟩ := foll_ne tm hn D.even f g g
        obtain ⟨β, q, hq, hc, -⟩ := hk k k1 k2 (inner_of tm k3)
        exact absent_both D tm hP β q hq k k3 hc.symm
      by_cases h6 : w.1.n = 6
      · exact hx ⟨hP, .inr ⟨h6, g, hgf, hg, bg, ff, hk⟩⟩
      · have h8 : 8 ≤ w.1.n := by have := Nat.not_odd_iff_even.1 D.even; obtain ⟨q, hq⟩ := this; omega
        obtain ⟨k, k1, k2, k3⟩ := (SevenLastTwoOld.crowd_three (t := t) D h8 f g g).free (col := w.1.col) tm D.even
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at k1
        obtain ⟨β, q, hq, hc, h⟩ := hk k k1.1 k1.2.1 (inner_of tm k2)
        exact k3 ⟨β, q, hq, hc, fun i hi => h i fun h' => hi (by simp only [Finset.mem_singleton] at h'; simp [h'])⟩)
    have fb : ∀ {q} (_ : Inner w.1.n (plc r α c t q).1) (_ : ¬ Fit w.1.col (plc r α c t) q ((tgt r α c t q).2 - rowOf w.1.col X q))
        (_ : (TwoHues {f} w.1.col (plc r α c t) ∧ 3 / 4 ≤ |(tgt r α c t q).2 - rowOf w.1.col X q|) ∨
          ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| < 3 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col X i| < 3 / 4), False := fun hq hq' shut => by
      refine hO (SevenLastTwoOld.over_of_forbidden (J := J) (M := {f}) (k := k) (j := g) (Ξ := X) (D₀ := (palette w.1.col).card + 1) D hn hF hH hN (by linarith) (by linarith) hb
        (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact hf) hk (by simpa using kf) hg (by simpa using hgf) (Ne.symm kg) kN k0 (by rw [rest k kf hk]; exact k0)
        (fun i hi hi' => ?_) (fun i hi => ?_) (fun i hi => ?_) hq hq' shut (epochs_fewer hE (by unfold aloneEpochs; omega)))
      · rw [rest i (by simpa using hi) hi']; exact ⟨near i hi', near i hi'⟩
      · have h1 := (abs_le.1 (near i hi)).2
        rw [ge, re] at h1
        have h2 := r1 i
        by_cases hif : i = f
        · subst hif; exact ⟨by linarith, by linarith⟩
        · rw [rest i hif hi]; exact ⟨by linarith, by linarith⟩
      · have h1 := (abs_le.1 (near i hi)).1
        refine ⟨by linarith, ?_⟩
        by_cases hif : i = f
        · subst hif; exact dp
        · rw [rest i hif hi]; rw [ge] at h1; linarith
    by_cases far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)
    · by_cases two : TwoBeside r α c f
      · obtain ⟨i, j, h1, h2, h3, h4, h5⟩ := two
        exact fb hf ff (.inl ⟨⟨i, j, ⟨by simpa using h1, D.inner t h3⟩, ⟨by simpa using h2, D.inner t h4⟩, h5⟩, le_abs.2 (.inr (by linarith))⟩)
      · exact hue far two ⟨k, kf, hk, k0⟩
    · refine fb hg bg' (.inr fun i hi => ⟨(near i hi).trans_lt (by norm_num), ?_⟩)
      by_cases hif : i = f
      · subst hif; exact abs_lt.2 ⟨by linarith, by linarith⟩
      · rw [rest i hif hi]; exact (near i hi).trans_lt (by norm_num)
  · -- all followers beside `f` are allowed
    push Not at hw
    by_cases ff : Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)
    · by_cases hP : Present r α c l l'
      · exact hO (over_of_landing (J := J) (Ξ := X) D hn hF hH hN (by linarith) hb hP hf (fun i hi hi' => ⟨rest i hi hi', hw i hi hi'⟩) (near f hf) ff
          (epochs_fewer hE (by unfold aloneEpochs; omega)))
      · exact hO (over_of_landing_absent (J := J) (Ξ := X) D hn hF hH hN (by linarith) hb L (absent hP) hf (fun i hi hi' => ⟨rest i hi hi', none hP i hi' _ (hw i hi hi')⟩) (near f hf)
          (none hP f hf _ ff) (epochs_fewer hE (by unfold aloneEpochs; omega)))
    · by_cases hc : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4) → TwoBeside r α c f
      · exact hO (SevenLastPlain.over_of_anyOld (J := J) (D₀ := (palette w.1.col).card + 1) (Ξ := X) D hn hF hH hN (by linarith) (by linarith) hb hf
          (fun i hi hi' => ⟨hw i hi hi', by rw [rest i hi hi']; exact hw i hi hi'⟩) ⟨by linarith [f1.1], f1.2⟩ ⟨dp, by linarith⟩ hc ff
          (epochs_fewer hE (by unfold aloneEpochs; omega)))
      · push Not at hc
        obtain ⟨k, k1, k2, k3⟩ := (SevenLastSixAway.crowd_one D hn tm f).free (col := w.1.col) tm D.even
        have k1 := (by simpa using k1 : k ≠ f)
        exact hue hc.1 hc.2 ⟨k, k1, inner_of tm k2, zero (inner_of tm k2) (hw k k1 (inner_of tm k2)) k3⟩

/-- **A2(a) in full: no follower has the colour of some leader.**  A final view of a leader with one follower pending, all leaders on their base columns with their targets, ends the start in time. -/
theorem over_of_absentStep (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (L : Loose r α c b b' l l' t)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1) (hft : tgt r α c t f ≠ plc r α c t f)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (hp : Leads (plc r α c t) β p)
    (hX : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (hP : ¬ Present r α c l l')
    (hE : r.EpochsBetween (aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u :=
  (over_or_far D hn hF hH hN hJ L hb hf hft rest hp hX hE).resolve_right fun h => hP h.1

/-! ## The reduction with less of case A2 -/

/-- **`SevenLastAlone.over_or_left_alone` with less of A2**, every even `n ≥ 6`.  From `LooseOrder`, in time the start is over, or there is a first last step `t` with moves pending, and one of
these is true.
* (A1) as before.
* (A2) The step is that of a leader `p` with a final view under `X`, all leaders are on their base columns with their targets, exactly one follower `f` has an old target, the colours of the leaders
  are `Present`, and one of two: the target of `f` is at least `3/4` below its row and all other followers have one colour, not that of `f`; or `n = 6` and a second follower `g` rests at a forbidden
  height, the target of `f` is forbidden, and the two others are `First` beside `f`.
* (B), (C), (D) as before. -/
theorem over_or_left_rest (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLooseInner.LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastSixAway.leftEpochs6 w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1) +
      aloneEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → SevenLooseInner.LooseOrder r α c b b' l l' t) ∧ tgt r α c t ≠ plc r α c t ∧
      ((∃ β q X, Leads (plc r α c t) β q ∧ offs β (plc r α c t q).1 < 0 ∧ (tgt r α c t q).1 = β ∧
          (∀ i, Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0) ∧
          ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c t j ≠ plc r α c t j → i = j) ∨
        (∃ β p f X, Leads (plc r α c t) β p ∧ r.Looks t p ∧ (∀ β q, Leads (plc r α c t) β q → (plc r α c t q).1 = β ∧ (tgt r α c t q).1 = β) ∧
          Inner w.1.n (plc r α c t f).1 ∧ tgt r α c t f ≠ plc r α c t f ∧ (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) ∧
          (∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧ Present r α c l l' ∧
          (((tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4) ∧ ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ w.1.col f ∧
              ∀ j, j ≠ f → Inner w.1.n (plc r α c t j).1 → w.1.col i = w.1.col j) ∨
            (w.1.n = 6 ∧ ∃ g, g ≠ f ∧ Inner w.1.n (plc r α c t g).1 ∧ ¬ Fit w.1.col (plc r α c t) g (gap w.1.col (plc r α c t) X g) ∧
              ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f) ∧
              ∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → SevenLastPending.First {f} w.1.col (plc r α c t) i))) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧ SevenLastFalls.Views w.1.col (plc r α c t) g a X ∧
          SevenLastSixAway.Remains r α c l l' f g a X t) := by
  obtain ⟨T', E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  rcases SevenLastAlone.over_or_left_alone D hn hF hH hN hJ K E₁ with ⟨u, hu, h⟩ | ⟨t, t1, t2, hL, first, S, LO, h0, h⟩
  · exact .inl ⟨u, hu.trans hT, h⟩
  rcases h with h | ⟨β, p, f, X, hp, hl, hb, hf, hft, rest, ⟨a, ha, hX⟩, -⟩ | h
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inl h⟩
  · rcases over_or_far D hn hF hH hN hJ S hb hf hft rest hp hX (epochs_earlier t2 E₂) with h | ⟨hP, h⟩
    · exact .inl h
    · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inr (.inl ⟨β, p, f, X, hp, hl, hb, hf, hft, rest, ⟨a, ha, hX⟩, hP, h⟩)⟩
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inr (.inr h)⟩

end SevenLastAloneRest

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
