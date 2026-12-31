module

public import MobilityMatters.Survey.Separation.Async.SevenLastSixAway

@[expose] public section

/-!
# Even teams, `n ≥ 6`: a last step with two or more followers under way

Hub task 7701, after 7699 (`SevenLastSixAway.lean`) and 7661 (`SevenLastPending.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of
[Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no
survey row is booked.  **This is a partial result: case C of `SevenLastSixAway.over_or_left6` is reduced, not closed.**

Case C: at the first last step after `LooseOrder` two or more followers have old targets.  If cases A and B do not hold as well, all leaders are on their base columns with their targets and some
follower `g` is called; `g` takes a colour `a` for its own and reads a level `X` (`SevenLastFalls.Views`).  *Row* means the row under `X`; `offRows` is the set `M` of the followers whose target is
more than `1/4` off its row.

## Results

1. **A forbidden target ends the start** (`over_of_forbidden`), any number of old targets, every even `n ≥ 6`.  `SevenLastPending.over_of_far` asks for three followers with allowed targets
   (`Crowd`, `Tame`).  Here two are enough, `k` and `j`, both outside `M`: `k` rests on its row and is not `First` beside `M` (for no leader of its colour is it the closest one of that colour among
   the followers outside `M`).  The other followers outside `M` may have forbidden targets too, up to `1/4` off.  And two followers outside `M` have different colours, or no follower is `3/4` or
   more off its row.
2. **So several wrong targets less than `3/4` off their rows are no obstacle**, whatever the colours are, as long as there are such `k` and `j`.  This was open for two or more followers
   (`SevenLastPlain.lean`, status table).
3. **What is left of any number of old targets** (`over_or_many`): the start is over in time, or `RemainsMany` holds for what `g` reads.
4. **Two old targets, `n ≥ 8`** (`over_or_two_eight`): what is left are the conditions of case D (`SevenLastPending.Crosses`), for both pending followers at once.
5. **`over_or_left6` with case C reduced** (`over_or_left_two`), every even `n ≥ 6`, from `LooseOrder`.  Cases A, B and D are as before.

## Why

* **Every follower that moves reads the level rightly** (`Keel.level`).  If it read another level, `k` would be off its row, so `k` would be the closest one of its colour for a leader of this colour,
  also among the followers outside `M`.  Those outside `M`, and all that are less than `3/4` off their rows, then also read their own colour (`Keel.own`, `Keel.truth`).
* **A target `3/4` or more off its row** stays so (`Keel.look_any`), and once it is reached no leader has a final view (`Keel.no_final`); two colours outside `M` exclude a service.  So both leaders
  are blind, and a blind leader ends the start (`SevenLastMono.blind_end`).
* **All less than `3/4` off, one at a forbidden height**: this one stays where it lands, and then no follower moves any more (`Keel.frozen`).  When all rest, one of the two leaders is blind
  (`Keel.other_blind`).
* **A foreign colour is a far target**: if `g` takes a foreign colour for its own, its own place is at least `3/4` off its row, so `g` is in `M` and result 1 applies with `f = g`.

## How many old targets there can be (by hand, not in Lean)

`SevenLoosePending.HalfKept` has two alternatives for a half.  In the first one (`FitAt`) at most one follower has an old target, the nearest one.  In the second one (`KeptAt`) it says nothing
about the targets of followers, so any number of them may be pending.  So under `LooseOrder` there is in general one in each half, and more only in a half that is `KeptAt`.  Before the first last step a follower is called
only while its leader is strictly inside (`SevenLooseInner.called_inside`): each target given since then comes from a call at a signal point.  `HalfKept` is not used in the proofs here.

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Frame* is `hF : IsFrame`.  *Low* is `hH`: in the frame each leader is at most `H` above
each follower.  *Sizes* are `hN` and `hJ`, lower bounds for `N` and `J`.  *Home* is `hb`: all leaders are on their base columns with their targets, at any height.  *Sink* is `hS : AllSink`: no target
of a follower is above its place.  *Called* is `hc`: `g` gets a new target at `t`.  *Epochs* is `hE`: that many epochs follow, up to `T`; the conclusion is `Over` at some time `u ≤ T`, which may be
before `t`.  *Team*, *even*, *home*: a team in one view, `n` even, the leaders on their base columns.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_forbidden`** | `D`, `6 ≤ n`, Frame, Low, Sizes, `hD` (`D₀` at least `κ + 1/2`), Home, `hM` (`M` are followers), `hk`, `kM`, `hj`, `jM`, `ne` (`k`, `j` two followers outside `M`), `free` (`k` is not `First`), `k0`, `k1` (`k` on its row, place and target), `near` (those outside `M` at most `1/4` off, places and targets), `low` (all below `Ξ - 1/4`), `dp` (all at most `D₀` below their rows), `hf`, `bad` (`Fit` forbids the target of `f`), `shut` (two colours outside `M` and this target `3/4` off; or all less than `3/4` off, places and targets), Epochs (`J + N + 6`) | PROVED here, over time |
| **`over_or_many`** | `D`, `6 ≤ n`, Frame, Low, Sizes, Home, Sink, Called, Epochs (`oneEpochs`): over, or `RemainsMany` | PROVED here, over time; `RemainsMany` is OPEN |
| **`over_or_two_eight`** | the same with `8 ≤ n`, `hf`, `hf'` (two followers), `rest` (all others rest): over, or the conditions of case D for both | PROVED here, over time; what it leaves is OPEN |
| **`over_or_left_two`** | `D`, `6 ≤ n`, Frame, Low, Sizes, `K : LooseOrder` at `s`, Epochs (`leftEpochs`): over, or a first last step in case A, B, D or C with `RemainsMany` | PROVED here, over time; the four cases are OPEN |
| `rest_le_two` | `tm` (Team), `ho` (even), `h` (the first alternative of the second item of `RemainsMany`), `hp`, `hq`, `hs`, `qp`, `sp`, `sq` (three followers outside `offRows` that rest): `False` | PROVED here, one state |
| `crowd_three` | `D`, `8 ≤ n` | PROVED here, one state |
| `keel_of_three` | Team, even, three followers outside `M` with a property `Q` | PROVED here, one view |
| `Keel.own`, `Keel.level`, `Keel.truth` | `Keel`; a reading (`Views`) of a follower; for `own` it is outside `M`, for `truth` less than `3/4` off its row | PROVED here, one view |
| `Keel.look_near`, `Keel.look_any`, `Keel.frozen` | `Keel`, Team, even, home, a look of a follower: outside `M`; or below `Ξ - 1/4` and not too deep; or less than `3/4` off, with a forbidden height of `f` | PROVED here, one look |
| `Keel.small_final` | `Keel`, Team, home, all followers less than `3/4` off, a good view of a leader | PROVED here, one view |
| `Keel.wrong_caller`, `Keel.other_blind`, `Keel.no_final` | `Keel`, Team, a final view of a leader; a forbidden height of `f`, or for the last one a height `3/4` off; for `other_blind` also `Cells`, `6 ≤ n`, even, and two states with the same heights of the followers | PROVED here, one view |
| `Hull.*`, `Afloat.symm` | `A : Hull`, `S : Afloat` (not for `Hull.symm`), `t ≤ T`; for `no_home`, `rim_at`, `blind_ends`, `all_rest`, `ends` a forbidden height or target of `f`; for `holds`, `rim_at`, `blind_ends`, `all_rest`, `ends` epochs | PROVED here, over time |
| `way_le`, `mem_off` | two numbers at most `c`, a stop between them; none | PROVED here |
| `Keel`, `Hull`, `Afloat`, `offRows`, `RemainsMany`, `leftEpochs` | | DEFINED |
| Case C in full | | OPEN: the list below |

**Not covered here: what `RemainsMany` leaves of case C.**  If `g` reads its true colour, the colours of the leaders are `Present` and `Fit` forbids some target.  And one of these two is true:

* **(C1) No `k` and `j` as in result 1.**  Then at most two followers outside `offRows` rest (`rest_le_two`).  With two old targets this needs `n = 6`; for larger teams more followers are pending.
* **(C2) All followers outside `offRows` have one colour**, and `g` reads a foreign colour or some target is at least `3/4` below its row.  If `g` reads its true colour, this one colour is that of
  `g`, so every follower of another colour has an old target more than `1/4` off its row.  This is the open kind of case D, with several followers in place of `f`; for two of them and `n ≥ 8` see
  result 4.

In both, the last two items of `RemainsMany` say that `SevenLastPending.over_of_foreignCall`, `SevenLastPending.over_of_trueCall`, `SevenLastSixBelow.over_of_anchor` and
`SevenLastSixBelow.over_of_deep` do not apply.  `SevenLastSixBelow.near_ends6` and `deep_ends6` are the last two for `n = 6` and a team in which only one follower has another colour; they are used
through these, for the level `X` that `g` reads.

Also not covered: cases A, B and D of `over_or_left6` (hub tasks 7700 and 7698); that a run comes to `LooseOrder` from every entry to the start; what follows such a last step, so a bound for the
whole start; `n = 4`; odd teams; the correctness of the whole program and the headline row for Theorem 2.  It is not shown that a run from `LooseOrder` comes to a state with `RemainsMany`.  No
admitted run that is never over is given, and none is excluded in what is left.

No simulation and no search was run for this file; all statements are proofs.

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

namespace SevenLastTwoOld

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenReturns (offs_mix)
open SevenSeenInside (seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of ne_of)
open SevenOver (HomeX WaitX)
open SevenHaltSix (Fit Rim reads_of_final reads_eq row_two foll_ne final_of_good final_look towards_lev lev_ne level_colour)
open SevenLastFalls (Views look_read gap_eq rk_close)
open SevenLastPending (Tame TwoHues Barred Present)
open SevenLastSixBelow (Between way_lt way_gt way_ge)
open SevenLastSixAway (Remains)

/-! ## One view: a follower on its row that no leader can take for its caller -/

section static

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {M : Finset (Fin n)} {β Ξ X ρ D₀ : ℝ} {p p' i f k j : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **The follower `k` holds the level**: it is exactly on its row under `Ξ` and is not `First` beside `M`; `j` is another follower outside `M`, and those outside `M` are at most `1/4` off
their rows. -/
structure Keel (M : Finset (Fin n)) (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ : ℝ) (k j : Fin n) : Prop where
  kM : k ∉ M
  fk : Foll n (x k).1
  free : ¬ SevenLastPending.First M col x k
  zero : gap col x Ξ k = 0
  jM : j ∉ M
  fj : Foll n (x j).1
  ne : j ≠ k
  near : ∀ i, i ∉ M → Foll n (x i).1 → |gap col x Ξ i| ≤ 1 / 4

/-- Who is outside `M` reads its own colour. -/
theorem Keel.own (A : Keel M col x Ξ k j) (V : Views col x i a X) (hi : i ∉ M) (hF : Foll n (x i).1) : a = col i := by
  refine rk_close V.mem (mem_palette col i) ?_
  have o1 := abs_le.1 V.own.1
  have i1 := abs_le.1 (A.near i hi hF)
  have k0 := A.zero
  rw [gap_eq] at i1
  unfold row at o1
  rw [abs_lt]
  by_cases hk : k = i
  · subst hk
    have j1 := abs_le.1 (A.near j A.jM A.fj)
    have j2 := abs_le.1 (V.others j A.ne A.fj).1
    rw [SevenHaltSix.gap_shift (Ξ := Ξ)] at j2
    rw [gap_eq] at k0
    constructor <;> linarith [o1.1, o1.2, j1.1, j1.2, j2.1, j2.2]
  · have j2 := abs_le.1 (V.others k hk A.fk).1
    rw [SevenHaltSix.gap_shift (Ξ := Ξ), k0] at j2
    constructor <;> linarith [o1.1, o1.2, i1.1, i1.2, j2.1, j2.2]

/-- **Every follower that moves reads the level `Ξ`.** -/
theorem Keel.level (A : Keel M col x Ξ k j) (V : Views col x i a X) (hF : Foll n (x i).1) : X = Ξ := by
  have h : i ∈ M ∨ a = col i := by
    by_cases hi : i ∈ M
    · exact .inl hi
    · exact .inr (A.own V hi hF)
  by_contra hX
  have k1 : gap col x X k ≠ 0 := by rw [SevenHaltSix.gap_shift (Ξ := Ξ), A.zero, zero_sub]; exact neg_ne_zero.2 (sub_ne_zero.2 hX)
  by_cases hk : k = i
  · subst hk
    have ha : a = col k := h.resolve_left A.kM
    obtain ⟨β, p, hp, hc, -, H⟩ := V.own.2 (by rw [ha]; exact k1)
    refine A.free ⟨β, p, hp, hc.trans ha, fun q _ hq hqc => ?_⟩
    by_cases hqk : q = k
    · rw [hqk]
    · exact H q hqk hq (hqc.trans ha.symm)
  · obtain ⟨β, p, hp, hc, -, H, H'⟩ := (V.others k hk A.fk).2 k1
    refine A.free ⟨β, p, hp, hc, fun q hqM hq hqc => ?_⟩
    by_cases hqi : q = i
    · subst hqi
      exact H' ((h.resolve_left hqM).trans hqc)
    · exact H q hqi hq hqc

/-- Who is less than `3/4` off its row reads its own colour. -/
theorem Keel.truth (A : Keel M col x Ξ k j) (V : Views col x i a X) (hF : Foll n (x i).1) (small : |gap col x Ξ i| < 3 / 4) : a = col i := by
  obtain rfl := A.level V hF
  refine rk_close V.mem (mem_palette col i) ?_
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  obtain ⟨i1, i2⟩ := abs_lt.1 small
  rw [gap_eq] at i1 i2
  unfold row at o1 o2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem way_le {x y c s : ℝ} (hx : x ≤ c) (hy : y ≤ c) (s0 : 0 ≤ s) (s1 : s ≤ 1) : x + s * (y - x) ≤ c := by
  have := way_ge (neg_le_neg hx) (neg_le_neg hy) s0 s1
  linarith

/-- **A look of a follower outside `M`** leaves it near its row, and `k` exactly on it. -/
theorem Keel.look_near (A : Keel M col x Ξ k j) (h : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hF : Foll n (x i).1) (hi : i ∉ M)
    (hT : Turn col x i ρ z) : |z.2 - rowOf col Ξ i| ≤ 1 / 4 ∧ (i = k → z.2 - rowOf col Ξ i = 0) := by
  rcases look_read h ho hF hT home with rfl | ⟨a, X, V, β, s, b0, b1, hz, hs, hs'⟩
  · exact ⟨A.near _ hi hF, by rintro rfl; exact A.zero⟩
  obtain rfl := A.own V hi hF
  obtain rfl := A.level V hF
  have e1 : z.2 - rowOf col X i = gap col x X i + β * (s - gap col x X i) := by rw [hz]; unfold gap rowOf; ring
  refine ⟨?_, ?_⟩
  · have := SevenLastFalls.near_mix (q := 0) (by simpa using A.near i hi hF) (by simpa using hs) b0 b1
    rw [e1]; simpa using this
  · rintro rfl
    have s0 : s = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hc, H⟩ := hs' h0
      refine A.free ⟨β, p, hp, hc, fun q _ hq hqc => ?_⟩
      by_cases hqk : q = i
      · rw [hqk]
      · exact H q hqk hq hqc
    rw [e1, A.zero, s0]; ring

/-- **A look of any follower**: `3/4` or more off its row it stays so, on the same side; less than `3/4` off it stays so; it stays below `Ξ - 1/4`, and not too deep. -/
theorem Keel.look_any (A : Keel M col x Ξ k j) (h : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hF : Foll n (x i).1)
    (hT : Turn col x i ρ z) (low : (x i).2 < Ξ - 1 / 4) (deep : -D₀ ≤ gap col x Ξ i) (hD : (palette col).card + 1 / 2 ≤ D₀) :
    (gap col x Ξ i ≤ -(3 / 4) → z.2 - rowOf col Ξ i ≤ -(3 / 4)) ∧ (3 / 4 ≤ gap col x Ξ i → 3 / 4 ≤ z.2 - rowOf col Ξ i) ∧
      (|gap col x Ξ i| < 3 / 4 → |z.2 - rowOf col Ξ i| < 3 / 4) ∧ z.2 < Ξ - 1 / 4 ∧ -D₀ ≤ z.2 - rowOf col Ξ i := by
  rcases look_read h ho hF hT home with rfl | ⟨a, X, V, β, s, b0, b1, hz, hs, -⟩
  · exact ⟨id, id, id, low, deep⟩
  obtain rfl := A.level V hF
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have a1 : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos V.mem
  have a2 : (rk (palette col) a : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
  have i1 : (1 : ℝ) ≤ rk (palette col) (col i) := by exact_mod_cast rk_pos (mem_palette col i)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = rk (palette col) (col i) - rk (palette col) a := ⟨_, rfl⟩
  have e0 : (x i).2 - row X (rk (palette col) a) = gap col x X i - d := by rw [hd]; unfold gap rowOf row; ring
  have e1 : z.2 - rowOf col X i = gap col x X i + β * ((d + s) - gap col x X i) := by rw [hz, hd]; unfold gap rowOf row; ring
  rw [e0] at o1 o2
  have rows : d ≤ -1 ∨ d = 0 ∨ 1 ≤ d := by
    rcases Nat.lt_trichotomy (rk (palette col) (col i)) (rk (palette col) a) with hlt | h | hlt
    · left
      have : (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hlt
      linarith
    · right; left; rw [hd, h, sub_self]
    · right; right
      have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col i) := by exact_mod_cast hlt
      linarith
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, ?_, ?_⟩
  · rw [e1]; exact way_le h1 (by rcases rows with h | h | h <;> linarith) b0 b1
  · rw [e1]; exact way_ge h1 (by rcases rows with h | h | h <;> linarith) b0 b1
  · obtain ⟨g1, g2⟩ := abs_lt.1 h1
    have d0 : d = 0 := by rcases rows with h | h | h <;> first | exact h | (exfalso; linarith)
    rw [e1, d0, zero_add]
    exact abs_lt.2 ⟨way_gt g1 (by linarith) b0 b1, way_lt g2 (by linarith) b0 b1⟩
  · rw [hz]; exact way_lt low (by unfold row; linarith) b0 b1
  · rw [e1]; exact way_ge deep (by linarith) b0 b1

/-- **A follower at a forbidden height freezes every follower that is less than `3/4` off its row**, itself included. -/
theorem Keel.frozen (A : Keel M col x Ξ k j) (h : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hi : Foll n (x i).1)
    (hT : Turn col x i ρ z) (small : |gap col x Ξ i| < 3 / 4) (hf : Foll n (x f).1) (bad : ¬ Fit col x f (gap col x Ξ f)) : z = x i := by
  rcases look_read h ho hi hT home with hz | ⟨a, X, V, -⟩
  · exact hz
  exfalso
  obtain rfl := A.truth V hi small
  obtain rfl := A.level V hi
  by_cases hif : i = f
  · subst hif
    refine bad ⟨V.own.1, fun h0 => ?_⟩
    obtain ⟨β, p, hp, hc, ht, H⟩ := V.own.2 h0
    refine ⟨β, p, hp, ⟨hi, hc.symm, fun q hq hqc => ?_⟩, ht⟩
    by_cases hqi : q = i
    · rw [hqi]
    · exact H q hqi hq (hqc.trans hc)
  · obtain ⟨h1, h2⟩ := V.others f (Ne.symm hif) hf
    refine bad ⟨h1, fun h0 => ?_⟩
    obtain ⟨β, p, hp, hc, ht, H, H'⟩ := h2 h0
    refine ⟨β, p, hp, ⟨hf, hc.symm, fun q hq hqc => ?_⟩, ht⟩
    by_cases hqi : q = i
    · rw [hqi]; exact H' (by rw [← hqi]; exact hqc.trans hc)
    · exact H q hqi hq (hqc.trans hc)

/-- **A good view is final if all followers are less than `3/4` off their rows**, whatever the colours are. -/
theorem Keel.small_final (A : Keel M col x Ξ k j) (h : Team x col e) (home : ∀ b l, Leads x b l → (x l).1 = b) (small : ∀ i, Foll n (x i).1 → |gap col x Ξ i| < 3 / 4)
    (hp : Leads x β p) (hS : Snd col x p) : ∃ a ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x p a) X := by
  obtain ⟨a, ha, -, X, hX | hX⟩ := id hS
  swap
  · exact ⟨a, ha, X, hX⟩
  have good : ∀ i, Foll n (x i).1 → (x i).2 = X ∨ gap col x X i = 0 := fun i hi => SevenLastMono.service_good h hp hX hi fun b q hq _ => home b q hq
  obtain ⟨⟨q, hq, q', hq', hqF, hqF', hne⟩, -, -⟩ := hX
  by_cases hr : ∃ i, Foll n (x i).1 ∧ gap col x X i = 0
  · obtain ⟨i, hi, i0⟩ := hr
    refine final_of_good h home (Ξ := X) (fun f hf => ?_) hp hS
    have : gap col x X f = 0 := by
      refine (good f hf).resolve_left fun hfX => ?_
      have h1 := abs_lt.1 (small f hf)
      have h1' := abs_lt.1 (small i hi)
      have h2 : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette col f)
      have h3 : gap col x X f = rk (palette col) (col f) + 1 / 2 := by rw [gap_eq, hfX]; ring
      rw [SevenHaltSix.gap_shift (Ξ := Ξ)] at h3 i0
      linarith [h1.2, h1'.1]
    rw [this, abs_zero]; norm_num
  · exfalso
    push Not at hr
    have one : ∀ i, Foll n (x i).1 → col i = col k := fun i hi => by
      have h1 := (good i hi).resolve_right (hr i hi)
      have h2 := (good k A.fk).resolve_right (hr k A.fk)
      have h3 := small i hi
      have k0 := A.zero
      rw [gap_eq, h1] at h3
      rw [gap_eq, h2] at k0
      obtain ⟨h4, h5⟩ := abs_lt.1 h3
      exact rk_close (mem_palette col i) (mem_palette col k) (abs_lt.2 ⟨by linarith, by linarith⟩)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hq'
    refine hne ?_
    show (if i = p then a else col i) = if i' = p then a else col i'
    rw [ite_eq_right (ne_of h hqF hp), ite_eq_right (ne_of h hqF' hp), one i hqF, one i' hqF']

/-- **Who has a final view while some height is forbidden is called by a follower of another colour.** -/
theorem Keel.wrong_caller (A : Keel M col x Ξ k j) (h : Team x col e) (hf : Foll n (x f).1) (bad : ¬ Fit col x f (gap col x Ξ f)) (hp : Leads x β p)
    (hI : InFinal n (palette col) (seenBy col x p a) X) : ∃ g, Foll n (x g).1 ∧ gap col x X g ≠ 0 ∧ Towards x β g (gap col x X g) ∧ col g ≠ col p := by
  by_contra hno
  push Not at hno
  have fit : ∀ g, Foll n (x g).1 → Fit col x g (gap col x X g) := by
    intro g hg
    refine ⟨by rw [← lev_gap]; exact final_near hI (inner_of h hg) (ne_of h hg hp), fun h0 => ?_⟩
    obtain ⟨β', q, hq, hc, h3, h4⟩ := final_off hI (inner_of h hg) (ne_of h hg hp) (lev_ne h0)
    have ht := towards_lev h4
    have hqc : col g = col q := by
      by_cases hqp : q = p
      · subst hqp
        obtain rfl : β' = β := wide_unique h.n5 hq.1 hp.1 hq.2 hp.2
        exact hno g hg h0 ht
      · rw [ite_eq_right hqp] at hc; exact hc.symm
    exact ⟨β', q, hq, ⟨hg, hqc, fun i hi hic => h3 i (ne_of h hi hp) (inner_of h hi) (hic.trans hqc.symm)⟩, ht⟩
  have k1 : gap col x X k = 0 := by
    by_contra h0
    obtain ⟨β', q, hq, hc, -⟩ := (fit k A.fk).2 h0
    exact A.free ⟨β', q, hq, hc.2.1.symm, fun i _ hi hic => hc.2.2 i hi (hic.trans hc.2.1)⟩
  obtain rfl : X = Ξ := by
    rw [SevenHaltSix.gap_shift (Ξ := Ξ), A.zero] at k1
    linarith
  exact bad (fit f hf)

/-- **One of the two leaders is blind**: the followers have the same heights in `x` and `x'`; if `p` has a final view in `x`, the other leader has none in `x'`. -/
theorem Keel.other_blind (A : Keel M col x Ξ k j) (h : Team x col e) (h' : Team x' col e) (hc' : Cells x' e) (hn : 6 ≤ n) (ho : ¬ Odd n)
    (same : ∀ i, Foll n (x i).1 → (x' i).2 = (x i).2) (hf : Foll n (x f).1) (bad : ¬ Fit col x f (gap col x Ξ f)) {β' X' : ℝ} {a' : Fin m} (hp : Leads x β p)
    (hp' : Leads x' β' p') (hne : p ≠ p') (hI : InFinal n (palette col) (seenBy col x p a) X) (hI' : InFinal n (palette col) (seenBy col x' p' a') X') : False := by
  have sg : ∀ (Y : ℝ) i, Foll n (x i).1 → gap col x' Y i = gap col x Y i := fun Y i hi => by unfold gap; rw [same i hi]
  obtain ⟨g, hg, g0, gt, gc⟩ := A.wrong_caller h hf bad hp hI
  obtain rfl : X = X' := reads_eq h' hc' hn ho ((reads_of_final h hp hI).same h h' (sg X)) (reads_of_final h' hp' hI')
  have hg' := (h.same_foll h').2 hg
  have g0' : gap col x' X g ≠ 0 := by rw [sg X g hg]; exact g0
  obtain ⟨β₁, q, hq, hqc, -, h4⟩ := final_off hI' (inner_of h' hg') (ne_of h' hg' hp') (lev_ne g0')
  have ht := towards_lev h4
  rw [sg X g hg] at ht
  obtain rfl := h'.towards_one hq.1 hp.1 hg' ht (SevenHaltSix.towards_same h h' hg gt) (mul_self_pos.2 g0)
  obtain rfl := h'.lead_one hq ((h.same_lead h').2 hp)
  rw [ite_eq_right hne] at hqc
  exact gc hqc.symm

/-- **A follower `3/4` off its row excludes every final view.** -/
theorem Keel.no_final (A : Keel M col x Ξ k j) (h : Team x col e) (hf : Foll n (x f).1) (far : 3 / 4 ≤ |gap col x Ξ f|) (hp : Leads x β p) :
    ¬ InFinal n (palette col) (seenBy col x p a) X := fun hI => by
  have k1 := final_near hI (inner_of h A.fk) (ne_of h A.fk hp)
  have f1 := final_near hI (inner_of h hf) (ne_of h hf hp)
  rw [lev_gap, SevenHaltSix.gap_shift (Ξ := Ξ)] at k1 f1
  rw [A.zero] at k1
  obtain ⟨k1, k2⟩ := abs_le.1 k1
  obtain ⟨f1, f2⟩ := abs_le.1 f1
  have : |gap col x Ξ f| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- **Of three followers outside `M` that are in `Q` one is not `First`.** -/
theorem keel_of_three {Q : Fin n → Prop} (h : Team x col e) (ho : ¬ Odd n) {p q s : Fin n} (hp : p ∉ M ∧ Inner n (x p).1 ∧ Q p) (hq : q ∉ M ∧ Inner n (x q).1 ∧ Q q)
    (hs : s ∉ M ∧ Inner n (x s).1 ∧ Q s) (qp : q ≠ p) (sp : s ≠ p) (sq : s ≠ q) :
    ∃ k j, k ∉ M ∧ Inner n (x k).1 ∧ Q k ∧ ¬ SevenLastPending.First M col x k ∧ j ∉ M ∧ Inner n (x j).1 ∧ j ≠ k := by
  obtain ⟨k, hk, hkF, hkN⟩ := SevenLastPending.Crowd.free (M := Finset.univ.filter fun i => i ∈ M ∨ ¬ Q i) (x := x) (col := col)
    ⟨p, q, s, ⟨by simp [hp.1, hp.2.2], hp.2.1⟩, ⟨by simp [hq.1, hq.2.2], hq.2.1⟩, ⟨by simp [hs.1, hs.2.2], hs.2.1⟩, qp, sp, sq⟩ h ho
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hk
  have hN : ¬ SevenLastPending.First M col x k := fun ⟨β, u, hu, hc, H⟩ => hkN ⟨β, u, hu, hc, fun i hi => H i fun h => hi (by simp [h])⟩
  by_cases hpk : p = k
  · exact ⟨k, q, hk.1, inner_of h hkF, hk.2, hN, hq.1, hq.2.1, fun h => qp (h.trans hpk.symm)⟩
  · exact ⟨k, p, hk.1, inner_of h hkF, hk.2, hN, hp.1, hp.2.1, hpk⟩

end static

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i k j : Fin w.1.n}
  {s t t₀ u T N J : ℕ} {Ξ X B D₀ H : ℝ} {M : Finset (Fin w.1.n)} {x₀ : Fin w.1.n → ℝ × ℝ}

/-- What does not change: an open run, the set `M` of followers, and `k`, `j` outside `M`. -/
structure Hull (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' k j : Fin w.1.n) (M : Finset (Fin w.1.n))
    (x₀ : Fin w.1.n → ℝ × ℝ) (B D₀ : ℝ) (N T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  six : 6 ≤ w.1.n
  nonneg : 0 ≤ B
  rel : ∀ t ≤ T, SevenLooseBreak.Rel r α c B l t ∧ SevenLooseBreak.Rel r α c B l' t
  size : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)
  team : Team x₀ w.1.col e
  folls : ∀ f ∈ M, Inner w.1.n (plc r α c 0 f).1
  ik : Inner w.1.n (plc r α c 0 k).1
  ij : Inner w.1.n (plc r α c 0 j).1
  kM : k ∉ M
  jM : j ∉ M
  ne : j ≠ k
  free : ¬ SevenLastPending.First M w.1.col x₀ k
  deep : (palette w.1.col).card + 1 / 2 ≤ D₀

/-- **The state that lasts**: `k` rests on its row under `Ξ`; the followers outside `M` are near their rows with their targets; all are below `Ξ - 1/4` and not too deep; the leaders are on their
base columns or outside; and two followers outside `M` have different colours, or all followers are less than `3/4` off their rows, places and targets. -/
structure Afloat (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' k : Fin w.1.n) (M : Finset (Fin w.1.n)) (Ξ D₀ : ℝ) (t : ℕ) : Prop where
  k0 : gap w.1.col (plc r α c t) Ξ k = 0
  k1 : (tgt r α c t k).2 - rowOf w.1.col Ξ k = 0
  near : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4
  low : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < Ξ - 1 / 4 ∧ (tgt r α c t i).2 < Ξ - 1 / 4
  dp : ∀ i, Inner w.1.n (plc r α c t i).1 → -D₀ ≤ gap w.1.col (plc r α c t) Ξ i ∧ -D₀ ≤ (tgt r α c t i).2 - rowOf w.1.col Ξ i
  rim : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  rim' : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  shut : (∃ i i', i ∉ M ∧ i' ∉ M ∧ Inner w.1.n (plc r α c 0 i).1 ∧ Inner w.1.n (plc r α c 0 i').1 ∧ w.1.col i ≠ w.1.col i') ∨
    ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| < 3 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| < 3 / 4

theorem Afloat.symm (S : Afloat r α c b b' l l' k M Ξ D₀ t) : Afloat r α c b' b l' l k M Ξ D₀ t := ⟨S.k0, S.k1, S.near, S.low, S.dp, S.rim', S.rim, S.shut⟩

namespace Hull

variable (A : Hull r α c e b b' l l' k j M x₀ B D₀ N T)
include A

theorem symm : Hull r α c e b' b l' l k j M x₀ B D₀ N T :=
  ⟨A.opn.symm, A.six, A.nonneg, fun t ht => (A.rel t ht).symm, A.size, A.team, A.folls, A.ik, A.ij, A.kM, A.jM, A.ne, A.free, A.deep⟩

theorem keel (S : Afloat r α c b b' l l' k M Ξ D₀ t) (tm : Team (plc r α c t) w.1.col e) : Keel M w.1.col (plc r α c t) Ξ k j := by
  have D := A.opn.duo
  have hk := (D.inner t A.ik).foll
  exact ⟨A.kM, hk, fun h => A.free (h.same tm A.team hk), S.k0, A.jM, (D.inner t A.ij).foll, A.ne, fun i hi hF => (S.near i hi (inner_of tm hF)).1⟩

theorem home_at (S : Afloat r α c b b' l l' k M Ξ D₀ t) (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ Keel M w.1.col (plc r α c t) Ξ k j := by
  have K := SevenHaltSix.at_home (Ξ := Ξ) (K := fun _ _ => True) A.opn.duo (fun _ _ => ⟨trivial, trivial⟩) h1 h2
  exact ⟨K.team, K.home, A.keel S K.team⟩

theorem zero_of_good (S : Afloat r α c b b' l l' k M Ξ D₀ t) (hS : Snd w.1.col (plc r α c t) i) : offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := A.opn.duo
  exact ⟨le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 i hS) S.rim.1,
    le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' i hS) S.rim'.1⟩

/-- **A good view of a leader is one of the final phase.** -/
theorem final_at (S : Afloat r α c b b' l l' k M Ξ D₀ t) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X := by
  have D := A.opn.duo
  obtain ⟨z1, z2⟩ := A.zero_of_good S hS
  obtain ⟨tm, home, K⟩ := A.home_at S z1 z2
  rcases S.shut with ⟨i, i', h1, h2, h3, h4, h5⟩ | h
  · exact SevenLastPending.good_final tm home (.inl ⟨i, i', ⟨h1, D.inner t h3⟩, ⟨h2, D.inner t h4⟩, h5⟩) ⟨k, K.kM, K.fk, K.zero⟩ K.near
      (fun f hf => (S.low f (D.inner t (A.folls f hf))).1) hp hS
  · exact K.small_final tm home (fun i hi => (h i (inner_of tm hi)).1) hp hS

/-- Once a follower is at a forbidden height, there is no homecoming. -/
theorem no_home (S : Afloat r α c b b' l l' k M Ξ D₀ t) (hf : Inner w.1.n (plc r α c 0 f).1) (bad : ¬ Fit w.1.col x₀ f (gap w.1.col (plc r α c t) Ξ f)) :
    ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH, -⟩
  have D := A.opn.duo
  rcases S.shut with ⟨i, i', h1, h2, h3, h4, h5⟩ | h
  · exact h5 (level_colour (S.near i h1 (D.inner t h3)).1 (S.near i' h2 (D.inner t h4)).1 ((hH i (D.inner t h3)).trans (hH i' (D.inner t h4)).symm))
  · have k0 := S.k0
    have f1 := (h f (D.inner t hf)).1
    have e1 := (hH k (D.inner t A.ik)).trans (hH f (D.inner t hf)).symm
    have e2 : gap w.1.col (plc r α c t) Ξ f = rk (palette w.1.col) (w.1.col f) - rk (palette w.1.col) (w.1.col k) := by
      rw [gap_eq] at k0 ⊢
      linarith
    have hc : w.1.col f = w.1.col k := rk_close (mem_palette _ _) (mem_palette _ _) (by rw [← e2]; exact f1.trans (by norm_num))
    rw [hc, sub_self] at e2
    exact bad (by rw [e2]; exact Fit.zero)

/-- **A look of a leader does not send it inside.** -/
theorem rim_step (S : Afloat r α c b b' l l' k M Ξ D₀ t) (ht : t ≤ T) : 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := A.opn.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    rw [e2, e3]
    exact ⟨by nlinarith [S.rim'.1, S.rim'.2], S.rim'.2⟩
  rw [e2]
  refine ⟨S.rim'.1, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨z1, z2⟩ := A.zero_of_good S hS
    obtain ⟨tm, home, -⟩ := A.home_at S z1 z2
    obtain ⟨a, ha, X, hI⟩ := A.final_at S (D.lead' t) hS
    obtain ⟨Q1, Q2⟩ := reads_of_final tm (D.lead' t) hI
    obtain ⟨i, -, hi, i0⟩ := row_two tm A.six D.even (fun f hf h0 => (Q1 f hf h0).imp fun _ h => ⟨h.1, h.2.1⟩) Q2 l'
    rw [(final_look tm D.even (D.lead' t) home (D.look hl).2.2 (A.opn.no_wait ht) ha hI ⟨i, hi, i0⟩).1, offs_base D.b0']
  · by_cases hH : ∃ H, HomeX (plc r α c t) H
    · rcases D.symm.good (s := t) (T := t + 1) (fun τ h1 h2 _ => by
          obtain rfl : τ = t := by omega
          exact SevenMixed.Duo.sees_iff.2 (.inl hH)) le_rfl (Nat.lt_succ_self t) hl with ⟨H, -, β, b0, b1, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]
        show 0 ≤ offs b' ((plc r α c t l').1 + β * (b' - (plc r α c t l').1))
        rw [offs_mix D.b0', offs_base D.b0']
        nlinarith [S.rim'.1]
      · rw [h]; exact S.rim'.1
      · exact absurd h hS
    · exact (le_min (by norm_num) S.rim'.1).trans (D.bad_mono hl ⟨hH, hS⟩).1

/-- A follower that looks while a leader is outside stays. -/
theorem home_or_stay (S : Afloat r α c b b' l l' k M Ξ D₀ t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1)
    (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) :
    tgt r α c (t + 1) i = plc r α c t i ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := A.opn.duo
  have out : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → tgt r α c (t + 1) i = plc r α c t i := by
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

/-- One event of a follower, in heights above its row. -/
theorem event (S : Afloat r α c b b' l l' k M Ξ D₀ t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1) :
    (∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ tgt r α c (t + 1) i = tgt r α c t i ∧ (tgt r α c t i = plc r α c t i → plc r α c (t + 1) i = plc r α c t i) ∧
      gap w.1.col (plc r α c (t + 1)) Ξ i = gap w.1.col (plc r α c t) Ξ i + β * ((tgt r α c t i).2 - rowOf w.1.col Ξ i - gap w.1.col (plc r α c t) Ξ i)) ∨
    (tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) i = plc r α c t i ∧ (tgt r α c (t + 1) i = plc r α c t i ∨
      (offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0) ∧ Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i))) := by
  rcases A.opn.duo.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
  · refine .inl ⟨β, b0, b1, e2, fun h => by rw [e1, h, mix_self], ?_⟩
    unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
  · exact .inr ⟨e0, congrFun e2 i, (A.home_or_stay S ht hi hT).imp id fun h => ⟨h, hT⟩⟩

/-- **One event keeps the state.** -/
theorem next (S : Afloat r α c b b' l l' k M Ξ D₀ t) (ht : t ≤ T) : Afloat r α c b b' l l' k M Ξ D₀ (t + 1) := by
  have D := A.opn.duo
  have hk := D.inner t A.ik
  have kk : gap w.1.col (plc r α c (t + 1)) Ξ k = 0 ∧ (tgt r α c (t + 1) k).2 - rowOf w.1.col Ξ k = 0 := by
    rcases A.event S ht hk with ⟨β, b0, b1, e1, -, e2⟩ | ⟨-, e2, h | ⟨⟨z1, z2⟩, hT⟩⟩
    · rw [e1, e2, S.k0, S.k1]; exact ⟨by ring, rfl⟩
    · rw [h]; unfold gap; rw [e2]; exact ⟨S.k0, S.k0⟩
    · obtain ⟨tm, home, K⟩ := A.home_at S z1 z2
      exact ⟨by unfold gap; rw [e2]; exact S.k0, (K.look_near tm D.even home hk.foll A.kM hT).2 rfl⟩
  have near : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c (t + 1)) Ξ i| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4 := by
    intro i hiM hi
    obtain ⟨h1, h2⟩ := S.near i hiM hi
    rcases A.event S ht hi with ⟨β, b0, b1, e1, -, e2⟩ | ⟨-, e2, h | ⟨⟨z1, z2⟩, hT⟩⟩
    · rw [e1, e2]
      have := SevenLastFalls.near_mix (q := 0) (by simpa using h1) (by simpa using h2) b0 b1
      exact ⟨by simpa using this, h2⟩
    · rw [h]; unfold gap; rw [e2]; exact ⟨h1, h1⟩
    · obtain ⟨tm, home, K⟩ := A.home_at S z1 z2
      exact ⟨by unfold gap; rw [e2]; exact h1, (K.look_near tm D.even home hi.foll hiM hT).1⟩
  have rest : ∀ i, Inner w.1.n (plc r α c t i).1 → ((plc r α c (t + 1) i).2 < Ξ - 1 / 4 ∧ (tgt r α c (t + 1) i).2 < Ξ - 1 / 4) ∧
      (-D₀ ≤ gap w.1.col (plc r α c (t + 1)) Ξ i ∧ -D₀ ≤ (tgt r α c (t + 1) i).2 - rowOf w.1.col Ξ i) ∧
      (|gap w.1.col (plc r α c t) Ξ i| < 3 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| < 3 / 4 →
        |gap w.1.col (plc r α c (t + 1)) Ξ i| < 3 / 4 ∧ |(tgt r α c (t + 1) i).2 - rowOf w.1.col Ξ i| < 3 / 4) := by
    intro i hi
    obtain ⟨l1, l2⟩ := S.low i hi
    obtain ⟨d1, d2⟩ := S.dp i hi
    rcases A.event S ht hi with ⟨β, b0, b1, e1, -, e2⟩ | ⟨-, e2, h | ⟨⟨z1, z2⟩, hT⟩⟩
    · have e3 : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by unfold gap at e2; linarith
      rw [e1, e2, e3]
      refine ⟨⟨way_lt l1 l2 b0 b1, l2⟩, ⟨way_ge d1 d2 b0 b1, d2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
      obtain ⟨p1, p2⟩ := abs_lt.1 h1
      obtain ⟨p3, p4⟩ := abs_lt.1 h2
      exact abs_lt.2 ⟨way_gt p1 p3 b0 b1, way_lt p2 p4 b0 b1⟩
    · rw [h]; unfold gap; rw [e2]; exact ⟨⟨l1, l1⟩, ⟨d1, d1⟩, fun h => ⟨h.1, h.1⟩⟩
    · obtain ⟨tm, home, K⟩ := A.home_at S z1 z2
      obtain ⟨-, -, k1, k2, k3⟩ := K.look_any tm D.even home hi.foll hT l1 d1 A.deep
      unfold gap; rw [e2]; exact ⟨⟨l1, k2⟩, ⟨d1, k3⟩, fun h => ⟨h.1, k1 h.1⟩⟩
  exact ⟨kk.1, kk.2, fun i hiM hi => near i hiM (D.inner t hi), fun i hi => (rest i (D.inner t hi)).1, fun i hi => (rest i (D.inner t hi)).2.1,
    A.symm.rim_step S.symm ht, A.rim_step S ht, S.shut.imp id fun h i hi => (rest i (D.inner t hi)).2.2 (h i (D.inner t hi))⟩

theorem keeps (S : Afloat r α c b b' l l' k M Ξ D₀ s) : ∀ t, s ≤ t → t ≤ T → Afloat r α c b b' l l' k M Ξ D₀ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih => exact fun h => A.next (ih (by omega)) (by omega)

/-- **What the target of `f` keeps, its place gets within one epoch.** -/
theorem holds {P : ℝ → Prop} (S : Afloat r α c b b' l l' k M Ξ D₀ s) (hf : Inner w.1.n (plc r α c 0 f).1)
    (cv : ∀ v v' β : ℝ, P v → P v' → 0 ≤ β → β ≤ 1 → P (v + β * (v' - v)))
    (look : ∀ t z, Afloat r α c b b' l l' k M Ξ D₀ t → Team (plc r α c t) w.1.col e → (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) →
      Turn w.1.col (plc r α c t) f (δ / α) z → P (gap w.1.col (plc r α c t) Ξ f) → P (z.2 - rowOf w.1.col Ξ f))
    (h : P ((tgt r α c s f).2 - rowOf w.1.col Ξ f)) (E : r.Epoch s u) : ∀ t, u ≤ t → t ≤ T → P (gap w.1.col (plc r α c t) Ξ f) := by
  have D := A.opn.duo
  have k1 : ∀ t, s ≤ t → t ≤ T → P ((tgt r α c t f).2 - rowOf w.1.col Ξ f) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h
    | succ t ht ih =>
      intro hT
      have i1 := ih (by omega)
      have S' := A.keeps S t ht (by omega)
      rcases A.event S' (by omega) (D.inner t hf) with ⟨-, -, -, e1, -, -⟩ | ⟨e0, -, h | ⟨⟨z1, z2⟩, hTu⟩⟩
      · rw [e1]; exact i1
      · rw [h, ← e0]; exact i1
      · obtain ⟨tm, home, -⟩ := A.home_at S' z1 z2
        exact look t _ S' tm home hTu (by rw [e0] at i1; exact i1)
  obtain ⟨q, q1, q2, -, q3, -⟩ := SevenLooseCut.next_look D E f
  have key : ∀ t, q ≤ t → t ≤ T → P (gap w.1.col (plc r α c t) Ξ f) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; unfold gap; rw [q3]; exact h
    | succ t ht ih =>
      intro hT
      have i1 := ih (by omega)
      rcases A.event (A.keeps S t (by omega) (by omega)) (by omega) (D.inner t hf) with ⟨β, b0, b1, -, -, e2⟩ | ⟨-, e2, -⟩
      · rw [e2]; exact cv _ _ _ i1 (k1 t (by omega) (by omega)) b0 b1
      · unfold gap; rw [e2]; exact i1
  exact fun t ht => key t (by omega)

/-- **A leader outside has its target outside**, one epoch after a follower is at a forbidden height for ever. -/
theorem rim_at (S : Afloat r α c b b' l l' k M Ξ D₀ s) (hf : Inner w.1.n (plc r α c 0 f).1)
    (bad : ∀ t, s ≤ t → t ≤ T → ¬ Fit w.1.col x₀ f (gap w.1.col (plc r α c t) Ξ f)) (E : r.Epoch s u) (hu : u ≤ T) : Rim r α c b' l' u := by
  have D := A.opn.duo
  obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E l'
  have key : ∀ t, q ≤ t → t ≤ T → 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _ h; rw [q4, ← q3]; exact h
    | succ t ht ih =>
      intro hT
      have S' := A.keeps S t (by omega) (by omega)
      have h := ih (by omega)
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
          rw [e1]; exact offs_mix D.b0' _ _ _
        rw [e2, e3]
        intro h3
        by_contra h4
        have h5 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 h4) S'.rim'.2
        have h6 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h' => h4 (h h')) S'.rim'.1
        rw [h5, h6] at h3
        simp at h3
      · rw [e2]
        intro h3
        have hS : ¬ Snd w.1.col (plc r α c t) l' := SevenMixed.out_not_snd (D.lead' t) h3 D.b0' l'
        exact (lt_min (by norm_num) h3).trans_le (D.bad_mono hl ⟨A.no_home S' hf (bad t (by omega) (by omega)), hS⟩).1
  have S' := A.keeps S u E.1 hu
  exact ⟨S'.rim'.1, S'.rim'.2, key u (by omega) hu⟩

/-- **A blind leader ends the start.** -/
theorem blind_ends (S : Afloat r α c b b' l l' k M Ξ D₀ s) (hf : Inner w.1.n (plc r α c 0 f).1) (R : Rim r α c b' l' s)
    (bad : ∀ t, s ≤ t → t ≤ T → ¬ Fit w.1.col x₀ f (gap w.1.col (plc r α c t) Ξ f)) (hB : ∀ τ, s ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l')
    (hJ : B + 3 * (palette w.1.col).card + 3 + D₀ ≤ J * (δ / α)) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have D := A.opn.duo
  have hu := epochs_le hE
  refine SevenLastMono.blind_end (F := Ξ - (palette w.1.col).card - 1 / 2 - D₀) (y := rowOf w.1.col Ξ k) A.opn A.nonneg A.rel A.size A.ik J s R
    (fun τ h1 h2 => ⟨A.no_home (A.keeps S τ h1 h2) hf (bad τ h1 h2), hB τ h1 h2⟩) (fun τ h1 h2 i hi => ?_) (fun τ h1 h2 => ?_) ?_ hE
  · have h3 := ((A.keeps S τ h1 h2).dp i hi).1
    have h4 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    rw [gap_eq] at h3; linarith
  · have K := A.keeps S τ h1 h2
    have h3 : (plc r α c τ k).2 - rowOf w.1.col Ξ k = 0 := K.k0
    rw [h3, K.k1, abs_zero]; norm_num
  · have h1 := ((A.rel s hu).2 k (D.inner s A.ik)).2.1
    have h2 := (S.low k (D.inner s A.ik)).1
    linarith

/-- **While a follower is at a forbidden height and all are near their rows, all followers rest** one epoch later, for ever. -/
theorem all_rest (S : Afloat r α c b b' l l' k M Ξ D₀ s) (hf : Inner w.1.n (plc r α c 0 f).1)
    (bad : ∀ t, s ≤ t → t ≤ T → ¬ Fit w.1.col x₀ f (gap w.1.col (plc r α c t) Ξ f))
    (small : ∀ t, s ≤ t → t ≤ T → ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| < 3 / 4) (E : r.Epoch s u) (hu : u ≤ T)
    (hi : Inner w.1.n (plc r α c 0 i).1) : ∀ t, u ≤ t → t ≤ T → plc r α c t i = plc r α c u i := by
  have D := A.opn.duo
  obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E i
  have key : ∀ t, q ≤ t → t ≤ T → plc r α c t i = plc r α c q i ∧ tgt r α c t i = plc r α c q i := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, q4.trans q3.symm⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨i1, i2⟩ := ih (by omega)
      have S' := A.keeps S t (by omega) (by omega)
      have hi' := D.inner t hi
      rcases A.event S' (by omega) hi' with ⟨-, -, -, e1, e2, -⟩ | ⟨-, e2, h | ⟨⟨z1, z2⟩, hTu⟩⟩
      · exact ⟨(e2 (i2.trans i1.symm)).trans i1, e1.trans i2⟩
      · exact ⟨e2.trans i1, h.trans i1⟩
      · obtain ⟨tm, home, K⟩ := A.home_at S' z1 z2
        exact ⟨e2.trans i1, (K.frozen tm D.even home hi'.foll hTu (small t (by omega) (by omega) i hi') (D.inner t hf).foll
          fun h => bad t (by omega) (by omega) (h.same tm A.team)).trans i1⟩
  exact fun t h1 h2 => (key t (by omega) h2).1.trans (key u (by omega) hu).1.symm

/-- **One forbidden target ends the start.** -/
theorem ends (S : Afloat r α c b b' l l' k M Ξ D₀ t) (hf : Inner w.1.n (plc r α c 0 f).1) (bad : ¬ Fit w.1.col x₀ f ((tgt r α c t f).2 - rowOf w.1.col Ξ f))
    (far : (∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| < 3 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| < 3 / 4) ∨
      3 / 4 ≤ |(tgt r α c t f).2 - rowOf w.1.col Ξ f|)
    (hJ : B + 3 * (palette w.1.col).card + 3 + D₀ ≤ J * (δ / α)) (hE : r.EpochsBetween (J + N + 6) t T) : False := by
  have D := A.opn.duo
  rw [show J + N + 6 = J + (N + 2 + 1) + 1 + 1 + 1 by ring] at hE
  obtain ⟨u₁, E₁, u₂, E₂, hE⟩ := hE
  have hE : r.EpochsBetween (J + (N + 2 + 1) + 1) u₂ T := hE
  have hu₂ := epochs_le hE
  have g1 := E₁.1
  have g2 := E₂.1
  have S₁ := A.keeps S u₁ g1 (by omega)
  have S₂ := A.keeps S u₂ (by omega) hu₂
  by_cases hd : 3 / 4 ≤ |(tgt r α c t f).2 - rowOf w.1.col Ξ f|
  · -- far off its row: no leader has a good view any more
    have key : ∀ τ, u₁ ≤ τ → τ ≤ T → 3 / 4 ≤ |gap w.1.col (plc r α c τ) Ξ f| := by
      rcases le_abs.1 hd with hd | hd
      · have := A.holds (P := fun v => 3 / 4 ≤ v) S hf (fun v v' β h1 h2 b0 b1 => way_ge h1 h2 b0 b1)
          (fun τ z S' tm home hT h1 => ((A.keel S' tm).look_any tm D.even home (D.inner τ hf).foll hT (S'.low f (D.inner τ hf)).1 (S'.dp f (D.inner τ hf)).1 A.deep).2.1 h1) hd E₁
        exact fun τ h1 h2 => le_abs.2 (.inl (this τ h1 h2))
      · have := A.holds (P := fun v => v ≤ -(3 / 4)) S hf (fun v v' β h1 h2 b0 b1 => way_le h1 h2 b0 b1)
          (fun τ z S' tm home hT h1 => ((A.keel S' tm).look_any tm D.even home (D.inner τ hf).foll hT (S'.low f (D.inner τ hf)).1 (S'.dp f (D.inner τ hf)).1 A.deep).1 h1)
          (by linarith) E₁
        exact fun τ h1 h2 => le_abs.2 (.inr (by linarith [this τ h1 h2]))
    have bad' : ∀ τ, u₁ ≤ τ → τ ≤ T → ¬ Fit w.1.col x₀ f (gap w.1.col (plc r α c τ) Ξ f) := fun τ h1 h2 h => by linarith [key τ h1 h2, h.1]
    refine A.blind_ends S₂ hf (A.rim_at S₁ hf bad' E₂ hu₂) (fun τ h1 h2 => bad' τ (by omega) h2) (fun τ h1 h2 hS => ?_) hJ hE
    have S' := A.keeps S τ (by omega) h2
    obtain ⟨a, -, X, hI⟩ := A.final_at S' (D.lead' τ) hS
    obtain ⟨z1, z2⟩ := A.zero_of_good S' hS
    obtain ⟨tm, -, K⟩ := A.home_at S' z1 z2
    exact K.no_final tm (D.inner τ hf).foll (key τ (by omega) h2) (D.lead' τ) hI
  · -- all are near their rows: they freeze, and one leader is blind
    have sm := far.resolve_right hd
    have small : ∀ τ, t ≤ τ → τ ≤ T → ∀ i, Inner w.1.n (plc r α c τ i).1 → |gap w.1.col (plc r α c τ) Ξ i| < 3 / 4 := by
      have step : ∀ τ, t ≤ τ → τ ≤ T → ∀ i, Inner w.1.n (plc r α c τ i).1 → |gap w.1.col (plc r α c τ) Ξ i| < 3 / 4 ∧ |(tgt r α c τ i).2 - rowOf w.1.col Ξ i| < 3 / 4 := by
        intro τ hτ
        induction τ, hτ using Nat.le_induction with
        | base => exact fun _ => sm
        | succ τ hτ ih =>
          intro hT i hi
          have hi' := D.inner τ hi
          obtain ⟨h1, h2⟩ := ih (by omega) i hi'
          have S' := A.keeps S τ hτ (by omega)
          rcases A.event S' (by omega) hi' with ⟨β, b0, b1, e1, -, e2⟩ | ⟨-, e2, h | ⟨⟨z1, z2⟩, hTu⟩⟩
          · obtain ⟨p1, p2⟩ := abs_lt.1 h1
            obtain ⟨p3, p4⟩ := abs_lt.1 h2
            rw [e1, e2]
            exact ⟨abs_lt.2 ⟨way_gt p1 p3 b0 b1, way_lt p2 p4 b0 b1⟩, h2⟩
          · rw [h]; unfold gap; rw [e2]; exact ⟨h1, h1⟩
          · obtain ⟨tm, home, K⟩ := A.home_at S' z1 z2
            unfold gap; rw [e2]
            exact ⟨h1, (K.look_any tm D.even home hi'.foll hTu (S'.low i hi').1 (S'.dp i hi').1 A.deep).2.2.1 h1⟩
      exact fun τ h1 h2 i hi => (step τ h1 h2 i hi).1
    have land := A.holds (P := fun v => v = (tgt r α c t f).2 - rowOf w.1.col Ξ f) S hf (fun v v' β h1 h2 _ _ => by rw [h1, h2]; ring)
      (fun τ z S' tm home hT h1 => by
        have hf' := (D.inner τ hf).foll
        rw [(A.keel S' tm).frozen tm D.even home hf' hT (by rw [h1]; exact not_le.1 hd) hf' (by rw [h1]; exact fun h => bad (h.same tm A.team))]
        exact h1) rfl E₁
    have bad' : ∀ τ, u₁ ≤ τ → τ ≤ T → ¬ Fit w.1.col x₀ f (gap w.1.col (plc r α c τ) Ξ f) := fun τ h1 h2 => by rw [land τ h1 h2]; exact bad
    have rest := fun i (hi : Inner w.1.n (plc r α c 0 i).1) => A.all_rest S₁ hf bad' (fun τ h1 h2 => small τ (by omega) h2) E₂ hu₂ hi
    have one : (∀ τ, u₂ ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l') ∨ ∀ τ, u₂ ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l := by
      by_contra hno
      push Not at hno
      obtain ⟨⟨τ, h1, h2, hS⟩, τ', h1', h2', hS'⟩ := hno
      have K := A.keeps S τ (by omega) h2
      have K' := A.keeps S τ' (by omega) h2'
      obtain ⟨z1, z2⟩ := A.zero_of_good K hS
      obtain ⟨z1', z2'⟩ := A.zero_of_good K' hS'
      obtain ⟨tm, -, Q⟩ := A.home_at K z1 z2
      obtain ⟨tm', -, -⟩ := A.home_at K' z1' z2'
      obtain ⟨a, -, X, hI⟩ := A.final_at K (D.lead' τ) hS
      obtain ⟨a', -, X', hI'⟩ := A.final_at K' (D.lead τ') hS'
      have hne : l' ≠ l := fun h => D.ne (wide_unique D.n5 (D.lead τ).1 (D.lead' τ).1 (D.lead τ).2 (h ▸ (D.lead' τ).2))
      refine Q.other_blind tm tm' (D.cells τ') A.six D.even (fun i hi => ?_) (D.inner τ hf).foll (fun h => bad' τ (by omega) h2 (h.same tm A.team)) (D.lead' τ)
        (D.lead τ') hne hI hI'
      have hi := D.inner 0 (inner_of tm hi)
      rw [rest i hi τ h1 h2, rest i hi τ' h1' h2']
    have b₂ : ∀ τ, u₂ ≤ τ → τ ≤ T → ¬ Fit w.1.col x₀ f (gap w.1.col (plc r α c τ) Ξ f) := fun τ h1 h2 => bad' τ (by omega) h2
    rcases one with h | h
    · exact A.blind_ends S₂ hf (A.rim_at S₁ hf bad' E₂ hu₂) b₂ h hJ hE
    · exact A.symm.blind_ends S₂.symm hf (A.symm.rim_at S₁.symm hf bad' E₂ hu₂) b₂ h hJ hE

end Hull

/-- The followers whose target is more than `1/4` off its row under `X`. -/
def offRows (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Finset (Fin w.1.n) :=
  Finset.univ.filter fun i => Inner w.1.n (plc r α c t i).1 ∧ 1 / 4 < |(tgt r α c t i).2 - rowOf w.1.col X i|

theorem mem_off : i ∈ offRows r α c X t ↔ Inner w.1.n (plc r α c t i).1 ∧ 1 / 4 < |(tgt r α c t i).2 - rowOf w.1.col X i| := by simp [offRows]

/-- **A forbidden target ends the start in time**, every even `n ≥ 6`, any number of old targets.  `M` is a set of followers; `k` and `j` are two others, `k` is on its row with its target and is not
`First` beside `M`; the followers outside `M` are at most `1/4` off their rows, places and targets.  `Fit` forbids the target of some `f`; and two followers outside `M` have different colours, or
all followers are less than `3/4` off their rows, places and targets.  Both leaders are on their base columns with their targets, at any height. -/
theorem over_of_forbidden (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 + D₀ ≤ J * (δ / α))
    (hD : (palette w.1.col).card + 1 / 2 ≤ D₀) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (hM : ∀ i ∈ M, Inner w.1.n (plc r α c t i).1) (hk : Inner w.1.n (plc r α c t k).1) (kM : k ∉ M) (hj : Inner w.1.n (plc r α c t j).1) (jM : j ∉ M) (ne : j ≠ k)
    (free : ¬ SevenLastPending.First M w.1.col (plc r α c t) k) (k0 : gap w.1.col (plc r α c t) Ξ k = 0) (k1 : (tgt r α c t k).2 - rowOf w.1.col Ξ k = 0)
    (near : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4)
    (low : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < Ξ - 1 / 4 ∧ (tgt r α c t i).2 < Ξ - 1 / 4)
    (dp : ∀ i, Inner w.1.n (plc r α c t i).1 → -D₀ ≤ gap w.1.col (plc r α c t) Ξ i ∧ -D₀ ≤ (tgt r α c t i).2 - rowOf w.1.col Ξ i)
    (hf : Inner w.1.n (plc r α c t f).1) (bad : ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col Ξ f))
    (shut : (TwoHues M w.1.col (plc r α c t) ∧ 3 / 4 ≤ |(tgt r α c t f).2 - rowOf w.1.col Ξ f|) ∨
      ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| < 3 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| < 3 / 4)
    (hE : r.EpochsBetween (J + N + 6) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have A : Hull r α c e b b' l l' k j M (plc r α c t) (H + 4 * (palette w.1.col).card + 5) D₀ N T :=
    ⟨O, hn, hB, hR, by linarith, tm, fun i hi => D.inner 0 (hM i hi), D.inner 0 hk, D.inner 0 hj, kM, jM, ne, free, hD⟩
  have rim : ∀ {β p}, β ≠ 0 → Leads (plc r α c t) β p → 0 ≤ offs β (plc r α c t p).1 ∧ 0 ≤ offs β (tgt r α c t p).1 := fun {β p} h0 hp => by
    rw [(hb β p hp).1, (hb β p hp).2, offs_base h0]; exact ⟨le_rfl, le_rfl⟩
  have S : Afloat r α c b b' l l' k M Ξ D₀ t := ⟨k0, k1, near, low, dp, rim D.b0 (D.lead t), rim D.b0' (D.lead' t),
    shut.imp (fun ⟨⟨i, i', ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, _⟩ => ⟨i, i', h1, h3, D.inner 0 h2, D.inner 0 h4, h5⟩) id⟩
  exact A.ends S (D.inner 0 hf) bad (shut.symm.imp id And.right) (by linarith) hE

/-! ## Case C -/

/-- **What is left of a last step of a follower `g` with any number of old targets**, in terms of what `g` reads (the colour `a`, the level `X`).  With `M` the followers whose target is more than
`1/4` off its row (`offRows`):
* some target is forbidden, if `g` reads its true colour;
* outside `M` no two followers are such that one of them rests and is not `First` beside `M`; **or** all followers outside `M` have one colour, and `g` reads a foreign colour or some target is at
  least `3/4` below its row;
* no set of followers that leaves out a `Crowd` whose targets are `Tame`, and that holds `g` or a target `3/4` below its row, is `Barred`;
* if the colours of the leaders are `Present`, no resting follower `u` that is `Between` is on its row while a follower of another colour is near its row with its target; and none is on its row with
  a leader below it, place and target, while one follower `f` of the only other colour is far below and all others are near their rows, places and targets. -/
def RemainsMany (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  (a = w.1.col g → Present r α c l l' ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)) ∧
  ((¬ ∃ k j, k ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧ ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k ∧
      j ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t j).1 ∧ j ≠ k) ∨
    (¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧
      (a = w.1.col g → ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)))) ∧
  (∀ M : Finset (Fin w.1.n), (∀ f ∈ M, Inner w.1.n (plc r α c t f).1) → SevenLastPending.Crowd M (plc r α c t) →
    (∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → Tame M w.1.col (plc r α c t) i ((tgt r α c t i).2 - rowOf w.1.col X i)) → (a ≠ w.1.col g → g ∈ M) →
    (a = w.1.col g → ∃ f ∈ M, (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) → ¬ Barred r α c l l' M X (plc r α c t) t) ∧
  (Present r α c l l' → ∀ u, Inner w.1.n (plc r α c t u).1 → Between w.1.col (plc r α c t) u → tgt r α c t u = plc r α c t u → gap w.1.col (plc r α c t) X u = 0 →
    (∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ w.1.col u → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 → 1 / 4 < |(tgt r α c t i).2 - rowOf w.1.col X i|) ∧
    ∀ f, Inner w.1.n (plc r α c t f).1 → u ≠ f → (∀ i, w.1.col i = w.1.col u ∨ w.1.col i = w.1.col f) →
      (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col X i| ≤ 1 / 4) →
      (plc r α c t f).2 < (plc r α c t u).2 - 1 / 2 → (tgt r α c t f).2 < (plc r α c t u).2 - 1 / 2 → (tgt r α c t f).2 - rowOf w.1.col X f < -(1 / 4) →
      ∀ p, p = l ∨ p = l' → ¬ ((plc r α c t p).2 < (plc r α c t u).2 ∧ (tgt r α c t p).2 < (plc r α c t u).2))

/-- **A last step of a follower `g` with any number of old targets of followers**, every even `n ≥ 6`: the start is over in time, or `RemainsMany` holds for what `g` reads.  All leaders are on their
base columns with their targets; no target of a follower is above its place. -/
theorem over_or_many (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hS : AllSink r α c t) (hc : SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (SevenLastPending.oneEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ a X, Views w.1.col (plc r α c t) g a X ∧ RemainsMany r α c l l' g a X t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  unfold SevenLastPending.oneEpochs at hE
  have hE₁ := epochs_fewer hE (Nat.le_add_right _ _)
  have hE₂ := epochs_fewer hE (Nat.le_add_left _ _)
  have hE₃ : r.EpochsBetween (J + N + 5) t T := epochs_fewer hE₂ (by omega)
  have tT := epochs_le hE
  have hb₀ := fun β p hp => (hb β p hp).1
  have tm := team_le D fun β p hp => (by rw [hb₀ β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have hO' := hO
  push Not at hO'
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  rcases look_read tm D.even hc.1.foll (D.look hc.2.1).2.2 hb₀ with h | ⟨a, X, V, β, s, -, -, hz, -, hs⟩
  · exact hc.2.2 h
  refine hx ⟨a, X, V, ?_⟩
  have eg := (D.look hc.2.1).1
  have r0 : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) ∧ (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := fun i =>
    ⟨by exact_mod_cast rk_pos (mem_palette w.1.col i), by exact_mod_cast rk_le _ _⟩
  have ra1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have ra2 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  -- with a foreign colour `g` itself is far off its row
  have gfar : a ≠ w.1.col g → 3 / 4 ≤ |(tgt r α c t g).2 - rowOf w.1.col X g| := fun ha => by
    have e1 : (tgt r α c t g).2 - rowOf w.1.col X g = (plc r α c t g).2 - row X (rk (palette w.1.col) a) + (rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) a) := by
      rw [eg]; unfold rowOf row; ring
    rw [e1]
    rcases Nat.lt_trichotomy (rk (palette w.1.col) (w.1.col g)) (rk (palette w.1.col) a) with hlt | h | hlt
    · have : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast hlt
      exact le_abs.2 (.inr (by linarith))
    · exact absurd (rk_eq_of_mem V.mem (mem_palette w.1.col g) h.symm) ha
    · have : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast hlt
      exact le_abs.2 (.inl (by linarith))
  -- the places: near the rows, but for `g` with a foreign colour
  have pl : ∀ i, Inner w.1.n (plc r α c t i).1 → (i = g → a = w.1.col g) → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun i hi h => by
    by_cases hig : i = g
    · have := V.own.1
      rw [h hig] at this
      rw [hig]; exact this
    · exact (V.others i hig hi.foll).1
  have low : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < X - 1 / 4 ∧ (tgt r α c t i).2 < X - 1 / 4 := fun i hi => by
    have h1 : (plc r α c t i).2 < X - 1 / 4 := by
      by_cases hig : i = g
      · rw [hig]; unfold row at o2; linarith
      · have h2 := (abs_le.1 (pl i hi fun h => absurd h hig)).2
        rw [gap_eq] at h2; linarith [(r0 i).1]
    exact ⟨h1, (hS i hi).trans_lt h1⟩
  have dp : ∀ i, Inner w.1.n (plc r α c t i).1 →
      -((palette w.1.col).card + 1 : ℝ) ≤ gap w.1.col (plc r α c t) X i ∧ -((palette w.1.col).card + 1 : ℝ) ≤ (tgt r α c t i).2 - rowOf w.1.col X i := fun i hi => by
    by_cases hig : i = g
    · have h1 : -((palette w.1.col).card + 1 : ℝ) ≤ gap w.1.col (plc r α c t) X g := by
        rw [gap_eq]; unfold row at o1; linarith [(r0 g).1]
      rw [hig, eg]; exact ⟨h1, h1⟩
    · have h2 := (abs_le.1 (pl i hi fun h => absurd h hig)).1
      have h3 := SevenLastPending.depth O (D.inner 0 hi) t tT
      refine ⟨by linarith, ?_⟩
      have h4 : gap w.1.col (plc r α c t) X i = (plc r α c t i).2 - rowOf w.1.col X i := rfl
      linarith
  have one : a = w.1.col g → Present r α c l l' ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f) := fun ha => by
    subst ha
    have fit := fun i (hi : Foll w.1.n (plc r α c t i).1) => SevenLastPending.fit_views hc.1.foll V hi
    have hP : Present r α c l l' := by
      by_contra hP
      -- no leader has the colour of a follower, so `g` would stay
      have ab := SevenHaltSix.absent_both D tm hP
      have g0 : gap w.1.col (plc r α c t) X g = 0 := by
        by_contra h1
        obtain ⟨β, p, hp, hq, -⟩ := (fit g hc.1.foll).2 h1
        exact ab β p hp g hc.1.foll hq.2.1
      have s0 : s = 0 := by
        by_contra h1
        obtain ⟨β, p, hp, hq, -⟩ := hs h1
        exact ab β p hp g hc.1.foll hq.symm
      have g1 : (plc r α c t g).2 = row X (rk (palette w.1.col) (w.1.col g)) := sub_eq_zero.1 g0
      have hc' : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
      refine hc.2.2 (Prod.ext ?_ (by rw [hz, s0, ← g1]; ring))
      rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hc.1), Settle.inner_at D.n5 (D.cells t) hc.1]
    refine ⟨hP, ?_⟩
    by_contra all
    push Not at all
    have hg1 := (abs_le.1 (fit g hc.1.foll).1).2
    rw [gap_eq] at hg1
    refine hO (SevenHaltSix.over_of_fit D hn hF hH hN (Ξ := X) (R := H + 4 * (palette w.1.col).card + 5) (by linarith) hP (fun β p hp => ⟨(hb β p hp).1, (hb β p hp).2, ?_⟩)
      (fun k hk => ⟨fit k hk.foll, all k hk⟩) hE₁)
    have := hR t tT
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [(this.1 g hc.1).2.1, (r0 g).1]
    · linarith [(this.2 g hc.1).2.1, (r0 g).1]
  refine ⟨one, ?_, fun M hM C old hgM hfM bar => ?_, fun hP u hu mid ut u0 => ⟨fun i hi ne h1 => not_le.1 fun h2 => ?_, fun f hf huf two near gp gt gl p hp hU => ?_⟩⟩
  · by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    obtain ⟨k, j, kM, hk, kt, free, jM, hj, ne⟩ := not_not.1 h1
    -- outside `offRows` the reading is that of the true colours
    have out : ∀ i, i ∉ offRows r α c X t → Inner w.1.n (plc r α c t i).1 → |(tgt r α c t i).2 - rowOf w.1.col X i| ≤ 1 / 4 := fun i hi hi' =>
      not_lt.1 fun h => hi (mem_off.2 ⟨hi', h⟩)
    have own : g ∉ offRows r α c X t → a = w.1.col g := fun hg => by
      by_contra ha
      linarith [out g hg hc.1, gfar ha]
    have k0 : gap w.1.col (plc r α c t) X k = 0 := by
      by_contra h0
      by_cases hkg : k = g
      · have ha := own (by rw [← hkg]; exact kM)
        rw [hkg] at h0 free
        obtain ⟨β, p, hp, hq, -, K⟩ := V.own.2 (by rw [ha]; exact h0)
        refine free ⟨β, p, hp, hq.trans ha, fun q _ hq' hqc => ?_⟩
        by_cases hqg : q = g
        · rw [hqg]
        · exact K q hqg hq' (hqc.trans ha.symm)
      · obtain ⟨β, p, hp, hq, -, K, K'⟩ := (V.others k hkg hk.foll).2 h0
        refine free ⟨β, p, hp, hq, fun q hqM hq' hqc => ?_⟩
        by_cases hqg : q = g
        · subst hqg; exact K' ((own hqM).trans hqc)
        · exact K q hqg hq' hqc
    have near : ∀ i, i ∉ offRows r α c X t → Inner w.1.n (plc r α c t i).1 →
        |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col X i| ≤ 1 / 4 := fun i hi hi' =>
      ⟨pl i hi' fun h => own (by rw [← h]; exact hi), out i hi hi'⟩
    have go := fun (f : Fin w.1.n) hf bad shut => hO (over_of_forbidden (M := offRows r α c X t) (k := k) (j := j) (f := f) (D₀ := (palette w.1.col).card + 1) (Ξ := X) D hn hF hH hN
      (by linarith) (by linarith) hb (fun i hi => (mem_off.1 hi).1) hk kM hj jM ne free k0 (by rw [kt]; exact k0) near low dp hf bad shut hE₂)
    by_cases far : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ 3 / 4 ≤ |(tgt r α c t f).2 - rowOf w.1.col X f|
    · obtain ⟨f, hf, hd⟩ := far
      refine go f hf (fun h => by linarith [h.1]) (.inl ⟨?_, hd⟩)
      by_contra two
      refine h2 ⟨two, fun ha => ⟨f, hf, ?_⟩⟩
      have h3 := (abs_le.1 (pl f hf fun _ => ha)).2
      have h4 : gap w.1.col (plc r α c t) X f = (plc r α c t f).2 - rowOf w.1.col X f := rfl
      have h5 := hS f hf
      rcases le_abs.1 hd with h | h <;> linarith
    · push Not at far
      have ha : a = w.1.col g := by
        by_contra ha
        exact absurd (gfar ha) (not_le.2 (far g hc.1))
      obtain ⟨-, f, hf, bad⟩ := one ha
      exact go f hf bad (.inr fun i hi => ⟨(pl i hi fun _ => ha).trans_lt (by norm_num), far i hi⟩)
  · by_cases ha : a = w.1.col g
    · obtain ⟨f, hf, far⟩ := hfM ha
      subst ha
      exact hO (SevenLastPending.over_of_trueCall D hn hF hH hN (by linarith) hb hS hc.1 V hM C bar old hf far hE₃)
    · exact hO (SevenLastPending.over_of_foreignCall D hn hF hH hN (by linarith) hb hS hc.2.1 V ha (hgM ha) hM C bar old hE₃)
  · exact hO (SevenLastSixBelow.over_of_anchor (J := J) (D₀ := (palette w.1.col).card + 1) (Ξ := X) D hn hF hH hN (by linarith) (by linarith) hP hb hu hi ne mid u0
      (by rw [ut]; exact u0) h1 h2 low dp (epochs_fewer hE (by omega)))
  · obtain ⟨k, ku, kf, -, hk⟩ := foll_ne tm hn D.even u f f
    rcases hp with rfl | rfl
    · exact hO (SevenLastSixBelow.over_of_deep (D₀ := (palette w.1.col).card + 1) (Ξ := X) D.symm hF hH.symm hN (by linarith) (fun q hq => hP q hq.symm) two hb hu hf
        (inner_of tm hk) ku kf huf mid u0 ut near ⟨gp, gt⟩ gl (dp f hf) hU hE₃)
    · exact hO (SevenLastSixBelow.over_of_deep (D₀ := (palette w.1.col).card + 1) (Ξ := X) D hF hH hN (by linarith) hP two hb hu hf
        (inner_of tm hk) ku kf huf mid u0 ut near ⟨gp, gt⟩ gl (dp f hf) hU hE₃)

/-- **If the first alternative of `RemainsMany` holds, at most two followers outside `offRows` rest.** -/
theorem rest_le_two (tm : Team (plc r α c t) w.1.col e) (ho : ¬ Odd w.1.n)
    (h : ¬ ∃ k j, k ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧ ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k ∧
      j ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t j).1 ∧ j ≠ k) {p q s : Fin w.1.n}
    (hp : p ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t p).1 ∧ tgt r α c t p = plc r α c t p)
    (hq : q ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t q).1 ∧ tgt r α c t q = plc r α c t q)
    (hs : s ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t s).1 ∧ tgt r α c t s = plc r α c t s) (qp : q ≠ p) (sp : s ≠ p) (sq : s ≠ q) : False :=
  h (keel_of_three (Q := fun i => tgt r α c t i = plc r α c t i) tm ho hp hq hs qp sp sq)

/-- With at least eight robots there are three followers beside `f`, `f'` and `g`. -/
theorem crowd_three (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (f f' g : Fin w.1.n) : SevenLastPending.Crowd {f, f', g} (plc r α c t) := by
  have pick : ∀ i j, ∃ s, s ∉ ({i, j, f, f', g, l, l'} : Finset (Fin w.1.n)) := fun i j => by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (Fin w.1.n)) ⊆ {i, j, f, f', g, l, l'} := fun p _ => hcon p
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_six))
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  have inn : ∀ s, s ≠ l → s ≠ l' → Inner w.1.n (plc r α c t s).1 := fun s h1 h2 β hβ hw => by
    rcases D.third (t := t) ⟨hβ, hw⟩ with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h1 h, h2 h]
  obtain ⟨p, hp⟩ := pick f f
  obtain ⟨q, hq⟩ := pick p p
  obtain ⟨s, hs⟩ := pick p q
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq hs
  exact ⟨p, q, s, ⟨by simp [hp], inn p hp.2.2.2.2.2.1 hp.2.2.2.2.2.2⟩, ⟨by simp [hq], inn q hq.2.2.2.2.2.1 hq.2.2.2.2.2.2⟩,
    ⟨by simp [hs], inn s hs.2.2.2.2.2.1 hs.2.2.2.2.2.2⟩, hq.1, hs.1, hs.2.1⟩

/-- **Two old targets, `n ≥ 8`**: only `f` and `f'` are pending beside the called follower `g`.  The start is over in time, or, for what `g` reads: all followers beside `f`, `f'` and `g` have one
colour; if the colours of the leaders are `Present`, no leader is, with its target, under their row `R`; and the way of `f`, and that of `f'`, comes to `R`, up to `1/4`, or to its own row under
`R`; and `g` reads a foreign colour, or some target is at least `3/4` below its row.  These are the conditions of case D (`SevenLastPending.Crosses`), for both pending followers. -/
theorem over_or_two_eight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hS : AllSink r α c t) (hc : SevenLooseCut.Called r α c t g)
    {f' : Fin w.1.n} (hf : Inner w.1.n (plc r α c t f).1) (hf' : Inner w.1.n (plc r α c t f').1)
    (rest : ∀ i, i ≠ f → i ≠ f' → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i)
    (hE : r.EpochsBetween (SevenLastPending.oneEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ a X, Views w.1.col (plc r α c t) g a X ∧
      (a = w.1.col g → Present r α c l l' ∧ ∃ h, Inner w.1.n (plc r α c t h).1 ∧ (tgt r α c t h).2 - rowOf w.1.col X h ≤ -(3 / 4)) ∧
      ∃ i, i ∉ ({f, f', g} : Finset (Fin w.1.n)) ∧ Inner w.1.n (plc r α c t i).1 ∧
        (∀ i', i' ∉ ({f, f', g} : Finset (Fin w.1.n)) → Inner w.1.n (plc r α c t i').1 → w.1.col i' = w.1.col i) ∧
        (Present r α c l l' → ∀ p, p = l ∨ p = l' → ¬ ((plc r α c t p).2 < rowOf w.1.col X i ∧ (tgt r α c t p).2 < rowOf w.1.col X i)) ∧
        ∀ h, h = f ∨ h = f' → (rowOf w.1.col X i - 1 / 4 ≤ (plc r α c t h).2 ∧ (tgt r α c t h).2 ≤ rowOf w.1.col X i + 1 / 4) ∨
          (rowOf w.1.col (rowOf w.1.col X i) h ≤ (plc r α c t h).2 ∧ (tgt r α c t h).2 ≤ rowOf w.1.col (rowOf w.1.col X i) h) := by
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  refine (over_or_many D (by omega) hF hH hN hJ hb hS hc hE).imp id ?_
  rintro ⟨a, X, V, R1, R2, R3, -⟩
  have C := crowd_three (t := t) D n8 f f' g
  have calm : ∀ i, i ∉ ({f, f', g} : Finset (Fin w.1.n)) → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i ∧
      Tame {f, f', g} w.1.col (plc r α c t) i ((tgt r α c t i).2 - rowOf w.1.col X i) := fun i hi hi' => by
    have h1 := hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
    have h2 := rest i h1.1 h1.2.1 hi'
    exact ⟨h2, by rw [h2]; exact SevenLastPending.tame_views V (by simp) hi hi'.foll⟩
  have quiet : ∀ i, i ∉ ({f, f', g} : Finset (Fin w.1.n)) → Inner w.1.n (plc r α c t i).1 → i ∉ offRows r α c X t := fun i hi hi' h => by
    linarith [(mem_off.1 h).2, (calm i hi hi').2.1]
  obtain ⟨p, q, s, ⟨p1, p2⟩, ⟨q1, q2⟩, ⟨s1, s2⟩, qp, sp, sq⟩ := id C
  obtain ⟨two, far⟩ := R2.resolve_left fun h => rest_le_two tm D.even h ⟨quiet p p1 p2, p2, (calm p p1 p2).1⟩ ⟨quiet q q1 q2, q2, (calm q q1 q2).1⟩
    ⟨quiet s s1 s2, s2, (calm s s1 s2).1⟩ qp sp sq
  have col : ∀ i, i ∉ ({f, f', g} : Finset (Fin w.1.n)) → Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col p := fun i hi hi' => by_contra fun h =>
    two ⟨i, p, ⟨quiet i hi hi', hi'⟩, ⟨quiet p p1 p2, p2⟩, h⟩
  have row : ∀ i, i ∉ ({f, f', g} : Finset (Fin w.1.n)) → Inner w.1.n (plc r α c t i).1 → rowOf w.1.col X i = rowOf w.1.col X p := fun i hi hi' => by
    unfold rowOf; rw [col i hi hi']
  have bar : ¬ Barred r α c l l' {f, f', g} X (plc r α c t) t := by
    refine R3 _ (fun h hh => ?_) C (fun i hi hi' => (calm i hi hi').2) (fun _ => by simp) fun ha => ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      exacts [hf, hf', hc.1]
    · obtain ⟨h, h1, h2⟩ := far ha
      refine ⟨h, by_contra fun h3 => ?_, h2⟩
      linarith [(abs_le.1 (calm h h3 h1).2.1).1]
  refine ⟨a, X, V, fun ha => ⟨(R1 ha).1, far ha⟩, p, p1, p2, col, fun hP u hu hU => bar (.inr (.inl ⟨hP, ?_⟩)), fun h hh => ?_⟩
  · have : SevenLastPending.Sunken r α c u {f, f', g} X (plc r α c t) t := ⟨fun i hi hi' => by rw [row i hi hi']; exact hU.1, fun i hi hi' => by rw [row i hi hi']; exact hU.2⟩
    rcases hu with rfl | rfl
    exacts [.inl this, .inr this]
  · have hi : Inner w.1.n (plc r α c t h).1 := by rcases hh with rfl | rfl <;> assumption
    refine SevenLastPending.cross_of (fun hB => bar (.inr (.inr ⟨h, by rcases hh with rfl | rfl <;> simp, fun i hi hi' => ?_⟩))) (hS h hi)
    rw [row i hi hi']; exact hB

/-- The number of epochs that `over_or_left_two` needs. -/
def leftEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ := SevenLastSixAway.leftEpochs6 n κ ρ H J N S + SevenLastPending.oneEpochs J N S

/-- **`SevenLastSixAway.over_or_left6` with case C reduced**, every even `n ≥ 6`: from `LooseOrder`, in time the start is over, or there is a first last step `t` as there, in case A, B or D, or in
case C with `RemainsMany`: then all leaders are on their base columns with their targets, a follower `g` is called, two followers `i`, `j` have old targets, and `RemainsMany` holds for what `g`
reads. -/
theorem over_or_left_two (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLooseInner.LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → SevenLooseInner.LooseOrder r α c b b' l l' t) ∧ tgt r α c t ≠ plc r α c t ∧
      ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ g a X i j, SevenLooseCut.Called r α c t g ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧
          i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j ∧
          Views w.1.col (plc r α c t) g a X ∧ RemainsMany r α c l l' g a X t) ∨
        ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧ Views w.1.col (plc r α c t) g a X ∧ Remains r α c l l' f g a X t) := by
  obtain ⟨u, E₁, E₂⟩ := epochs_add _ hE
  have hu := epochs_le E₂
  rcases SevenLastSixAway.over_or_left6 D hn hF hH hN hJ K E₁ with ⟨v, hv, h⟩ | ⟨t, t1, t2, hL, first, S, LO, h0, h⟩
  · exact .inl ⟨v, hv.trans hu, h⟩
  refine or_iff_not_imp_left.2 fun hO => ⟨t, t1, t2.trans hu, hL, first, S, LO, h0, ?_⟩
  by_cases x1 : ∃ g, SevenLooseCut.Called r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  swap
  · exact .inl x1
  by_cases x2 : ∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β
  · exact .inr (.inl x2)
  rcases h with h | h | ⟨i, j, h1, h2, h3, h4, h5⟩ | h
  · exact absurd x1 h
  · exact absurd h x2
  · obtain ⟨g, hc, hb₀⟩ := x1
    have hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β := fun β p hp => ⟨hb₀ β p hp, by_contra fun h => x2 ⟨β, p, hp, h⟩⟩
    rcases over_or_many D hn hF hH hN hJ hb S.sink hc (epochs_earlier t2 E₂) with h | ⟨a, X, V, h⟩
    · exact absurd h hO
    · exact .inr (.inr (.inl ⟨g, a, X, i, j, hc, hb, h1, h2, h3, h4, h5, V, h⟩))
  · exact .inr (.inr (.inr h))

end runs

end SevenLastTwoOld

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
