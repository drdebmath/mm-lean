module

public import MobilityMatters.Survey.Separation.Async.SevenLastBareJoin

@[expose] public section

/-!
# Even teams, `n ≥ 8`: C2 with the true colour, three or more colours; only the last rank of exactly three colours is left

Hub task 7826, after 7820 (`SevenLastBareJoin.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

`t` is the first last step after a time at which all robots rest.  Both leaders are on their base columns with their targets, and the follower `g` looks and is called; it reads its own colour and the level `X`.  A target is *old*
if it is not the place of the robot.  `offRows` is the set of the followers whose target is more than `1/4` off its row under `X`.  `HueLeft` (task 7820) says: the followers outside `offRows` have one colour, and some target is
`3/4` or more below its row.  C1 (`SevenLastManyPlaces.C1`) says: there are not a resting follower outside `offRows` that is not `First` and one more follower outside `offRows`.

## Which step of the two-colour proof fails

`SevenLastTrueMixed.lean` closes this case for two colours, because all pending followers then have one colour and so one row.  This is used in `rank_other`, in the exact heights of the leaders (`gate_exact`), in
`SevenLastManyStates.called_level` (a call reads rank `1` or `2`), and in the invariants `Crew` and `Inv`.  With three colours the pending followers can have two colours, and these four steps have no meaning.  What stays is
`SevenLastTrueLeft.no_call` (a leader has the colour of `g`) and `SevenLastManyHues.lower_of_nearer`; this file uses both.

## Results, every even `n ≥ 8`

1. **A follower that is `Aside` ends the start** (`over_of_asideFollower`, even `n ≥ 6`): as `SevenLastTwoOld.over_of_forbidden`, but in place of two colours outside `M` a follower of `M` has its place and its target on one side of each row
   on which a service can want it.
2. **`HueLeft` needs exactly three colours** (`Root.three_hues`), if there are not only two.  Every follower of another colour than `g` is in `offRows`, and `offRows` has at most two followers of each half.
3. **If the colour of `g` does not have the last rank, the start is over in time** (`Root.aside_ex` with item 1), unless C1 holds.
4. **What is left of `HueLeft`** is `HueLast`: three colours, `g` has the last one, C1 does not hold, and each of the three or four followers of the other colours has an old target at most `1/4` above the row of `g`, or lower
   (`LastRank`).  With eight robots the leaders have two colours.
5. **The join** (`over_or_hueLast`, `over_or_crowdLast`, `over_or_huesLast`): over in time, or `HueLast`, or `EightLeft`.  The part of `HueLeft` with C1 needs eight robots and is in `EightLeft`.
6. **Four or more colours**: only `EightLeft` is left of case C (`CrowdLast.eight`), and for `n ≥ 10` nothing (`over_of_four`).

## Why

A pending follower was last called at some level `Y`, and its target is not under the lowest row under `Y` (`level_of_call`).  No follower of either half is above `Y`, then or later; and if the follower is not the nearest one of its
half, then `Y ≥ X - 1/4` (`Root.floor_far`).  So if `g` has rank `1`, a follower of another colour that is not the nearest one of its half has its target over its own row under the row of `g`; if `g` has rank `2`, a follower of
rank `3` has, since one of rank `1` shows that `Y ≥ X - 7/4`.  Its place and its target are both under the row of `g`, so it is `Aside`.  If `g` has rank `3`, the followers of `offRows` start above the row of `g`, and they are `Aside`
only if their targets are above it too.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Bounds* are `hF : IsFrame` (a frame at the start), `hH : Low` (at the start no leader is more than `H`
over a robot), `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`, `κ` the number of colours.  *Rooted* is `K : RestRooted` at `s`.  *First* is `st : s ≤ t`, `St : LastStep` at `t` and `first` (no last step from
`s` on before `t`).  *Home* is `home`: all leaders and their targets are on the base columns at `t`.  *Root* is `R : Root`: an open run up to `T`, `8 ≤ n`, `t ≤ T`, a rest at `s₀ ≤ t`, the events of both halves from `s₀` to `t`
(`Side`), no leader outside, and no target of a follower above its place at `t`.  *Reads* is `call` (`g` is called at `t`) and `V : Views` with the colour of `g` and `X`; *One* is `one` (not two colours outside `offRows`); *Lead* is
`lead` (a leader has the colour of `g`).  *Epochs* is `hE`: that many epochs follow, up to `T`; "over in time" is `Over` at some `u ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_asideFollower`** (item 1) | Duo, `6 ≤ n`, `hF`, `hH`, `hN`, `hJ : H + 7κ + 8 + D₀ ≤ J(δ/α)`, `hD : κ + 1/2 ≤ D₀`, Home (`hb`), `hM` (`M` has only followers), two followers `k`, `j` outside `M` (`hk kM hj jM ne`), `free` (`k` is not `First`), `k0 k1` (`k` on its row with its target), `near`, `low`, `dp` (the heights), `inM`, `out` (`j₁` in `M` is `Aside`), `hf`, `far` (a target `3/4` off its row), Epochs: `J + N + 6` from `t` | PROVED, over time |
| **`over_or_hueLast`** (item 5) | Duo, `8 ≤ n`, Bounds, Rooted, First, `many` (three or more colours), Home, `call`, Epochs: `statesEpochs + SevenLastManyEightRest.restEpochs` from `s` | PROVED, over time; `HueLast` and `EightLeft` are OPEN |
| **`over_or_crowdLast`** (item 5) | Duo, `8 ≤ n`, Bounds, Rooted, First, `two` (two followers have old targets), Home, `call`, Epochs as before | PROVED, over time; `CrowdLast` is OPEN |
| **`over_or_huesLast`** (item 5) | Duo, `8 ≤ n`, Bounds, Rooted, Epochs: `SevenLastBareJoin.bareEpochs` from `s` | PROVED, over time; `HuesLast` is OPEN |
| **`over_of_four`** (item 6) | Duo, `10 ≤ n`, Bounds, Rooted, First, `four` (four or more colours), Home, `call`, Epochs as for `over_or_hueLast` | PROVED, over time |
| `CrowdLast.eight` | `h : CrowdLast`, `four` | PROVED |
| `CrowdLast.crowd`, `HueLast.hue`, `HueLast.three` | `h : CrowdLast`; `h : HueLast` | PROVED |
| **`Root.last_rank`** (items 2-4) | Root, `hH hN hJ`, Home, `many`, Reads, One, `far` (a target `3/4` or more below its row), `free` (not C1), Epochs: `J + N + 6` from `t` | PROVED: `LastRank` |
| `Root.three_hues` | Root, `many`, Reads, One, Lead | PROVED, one state |
| `Root.counts` | Root, Reads, One, Lead | PROVED, one state |
| `Root.aside_ex` | Root, `three` (three colours), `few`, Reads, One, Lead, `nl` (the colour of `g` has not rank `3`) | PROVED, one state |
| `Root.low_of` | Root, `last`, `three`, Reads, One, `hf` (a follower of another colour), `h` (it is not `Aside`) | PROVED, one state |
| `Root.other_lead` | Root, `n = 8`, `three`, Reads, One, `free` | PROVED, one state |
| `Root.off_two` | Root, `hg` (`g` is a follower), `V` | PROVED, one state |
| `Root.floor`, `Root.floor_any`, `Root.floor_far` | Root, a pending follower (`hf`, `old`); for `floor_any` another follower; for `floor_far` also `hg`, `V` and that it is not the nearest one of its half | PROVED |
| `level_of_call` | `O : Opn`, `8 ≤ n`, `t ≤ T`, `S`, `S'` (both halves), `s₀ ≤ x < t`, `JK` (no leader outside from `s₀` to `t`), a call of `f` at `x` | PROVED |
| `Root.g_out`, `Root.foreign_off`, `Root.aside_of` | Root, Reads; for the last two One, and for the last a `SameBand` for the row of `g` | PROVED, one state |
| `Root.symm`, `team₀`, `team`, `half`, `far_eq`, `halves`, `split` | Root | PROVED, one state |
| `Bay.*`, `BayState.symm` | `A : Bay`, `S : BayState` (the invariant of `over_of_asideFollower`), and what each one names | PROVED |
| `rk_max`, `rk_min`, `others_ge`, `mem_foreign`, `off_old`, `lead_or` | a palette; two robots for each colour (`two`); one state | PROVED |
| `Bay`, `BayState`, `Root`, `foreign`, `LastRank`, `HueLast`, `CrowdLast`, `HuesLast` | | DEFINED |

`Bay` and `BayState` follow `SevenLastTwoOld.Hull` and `Afloat` step by step: the condition `shut` is a field of `Afloat`, and `Aside` is not one of its two cases.

**Computation, no proof.**  Scripted runs with `n = 8`, about five CPU-minutes, none of it used in a proof: with three colours 218 of 1050 last steps were of the kind `HueLeft`, 128 of them with C1; `g` had the last rank in these
128 only.  The filter did not ask for two robots of each colour, so these counts include teams that the model excludes.  All the continuations that were tried were over after at most eight epochs, a few of them without a certificate.

**Not covered here.**

* **`HueLast`**: exactly three colours, `g` has the last rank, C1 does not hold, and each follower of another colour has an old target at most `1/4` above the row of `g` or under it.  It is not shown that it occurs, nor that it cannot,
  nor what follows it.  Two kinds are left: one leader has another colour than `g` (`n ≥ 8`), or both leaders have the colour of `g` (`n ≥ 10`).
* **`EightLeft`**, C1 with `n = 8` and three or more colours, when none of the four states of `SevenLastManyEightRest.Ready` occurs in time (task 7819).  The part of `HueLeft` with C1 is in it and is not closed here.
* **`StopLeft`**, any palette, as in `SevenLastBareJoin.lean`: `OutFar` and `InLess` (both leaders home, the target of one off its column) and `StepLeft` (a last step of a leader with two or more old targets of followers).
* The cases are not shown to be disjoint, and no run is given in Lean that reaches one of them or that is never over.
* A start that is not `RestRooted`; a start with a leader outside; what a run does after a case that is left.
* The numbers of epochs are not claimed to be sharp.
* `n = 4` and `n = 6` (but for `over_of_asideFollower`); odd teams; what comes after the start is over (`Over` is not separation).
* So the correctness of the program for even teams stays open, and so does the headline row for Theorem 2.  The printed program of the paper is not formalised here.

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

namespace SevenLastHueLeft

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenReturns (offs_mix)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseHalt (inner_of)
open SevenOver (HomeX)
open SevenHaltSix (Rim reads_of_final row_two final_look)
open SevenSeenInside (seenBy)
open SevenLastFalls (Views look_read gap_eq)
open SevenLastPending (Aside Present)
open SevenLastSixBelow (way_lt way_gt way_ge)
open SevenLastTwoOld (Hull Keel offRows mem_off)

/-! ## 1. A follower that is `Aside` ends the start -/

section aside

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f i k j j₁ : Fin w.1.n}
  {s t u T N J : ℕ} {Ξ B D₀ H : ℝ} {M : Finset (Fin w.1.n)} {x₀ : Fin w.1.n → ℝ × ℝ}

/-- What does not change: `SevenLastTwoOld.Hull`, that is an open run, the set `M` of followers, and `k`, `j` outside `M`; and `j₁` in `M`. -/
structure Bay (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' k j j₁ : Fin w.1.n) (M : Finset (Fin w.1.n))
    (x₀ : Fin w.1.n → ℝ × ℝ) (B D₀ : ℝ) (N T : ℕ) : Prop extends Hull r α c e b b' l l' k j M x₀ B D₀ N T where
  inM : j₁ ∈ M
  cells : Cells x₀ e

/-- **The state that lasts**: as `SevenLastTwoOld.Afloat`, but in place of two colours outside `M` the follower `j₁` of `M` is `Aside`. -/
structure BayState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' k j₁ : Fin w.1.n) (M : Finset (Fin w.1.n)) (x₀ : Fin w.1.n → ℝ × ℝ) (Ξ D₀ : ℝ) (t : ℕ) : Prop where
  k0 : gap w.1.col (plc r α c t) Ξ k = 0
  k1 : (tgt r α c t k).2 - rowOf w.1.col Ξ k = 0
  near : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4
  low : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < Ξ - 1 / 4 ∧ (tgt r α c t i).2 < Ξ - 1 / 4
  dp : ∀ i, Inner w.1.n (plc r α c t i).1 → -D₀ ≤ gap w.1.col (plc r α c t) Ξ i ∧ -D₀ ≤ (tgt r α c t i).2 - rowOf w.1.col Ξ i
  rim : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  rim' : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  out : Aside r α c j₁ M Ξ x₀ t

theorem BayState.symm (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t) : BayState r α c b' b l' l k j₁ M x₀ Ξ D₀ t := ⟨S.k0, S.k1, S.near, S.low, S.dp, S.rim', S.rim, S.out⟩

namespace Bay

variable (A : Bay r α c e b b' l l' k j j₁ M x₀ B D₀ N T)
include A

theorem symm : Bay r α c e b' b l' l k j j₁ M x₀ B D₀ N T :=
  ⟨⟨A.opn.symm, A.six, A.nonneg, fun t ht => (A.rel t ht).symm, A.size, A.team, A.folls, A.ik, A.ij, A.kM, A.jM, A.ne, A.free, A.deep⟩, A.inM, A.cells⟩

/-- The column of a follower does not change. -/
theorem back {i : Fin w.1.n} (hi : Inner w.1.n (plc r α c 0 i).1) : Inner w.1.n (x₀ i).1 := Settle.same_inner A.opn.duo.n5 (A.opn.duo.cells 0) A.cells hi

theorem keel (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t) (tm : Team (plc r α c t) w.1.col e) : Keel M w.1.col (plc r α c t) Ξ k j := by
  have D := A.opn.duo
  have hk := (D.inner t A.ik).foll
  exact ⟨A.kM, hk, fun h => A.free (h.same tm A.team hk), S.k0, A.jM, (D.inner t A.ij).foll, A.ne, fun i hi hF => (S.near i hi (inner_of tm hF)).1⟩

theorem home_at (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t) (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ Keel M w.1.col (plc r α c t) Ξ k j := by
  have K := SevenHaltSix.at_home (Ξ := Ξ) (K := fun _ _ => True) A.opn.duo (fun _ _ => ⟨trivial, trivial⟩) h1 h2
  exact ⟨K.team, K.home, A.keel S K.team⟩

theorem zero_of_good (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t) (hS : Snd w.1.col (plc r α c t) i) : offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := A.opn.duo
  exact ⟨le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 i hS) S.rim.1,
    le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' i hS) S.rim'.1⟩

/-- **A good view of a leader is one of the final phase.** -/
theorem final_at (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X := by
  have D := A.opn.duo
  obtain ⟨z1, z2⟩ := A.zero_of_good S hS
  obtain ⟨tm, home, K⟩ := A.home_at S z1 z2
  have hj := (D.inner t (A.folls j₁ A.inM)).foll
  exact SevenLastPending.good_final tm home (.inr (.inr ⟨j₁, A.inM, hj, fun i hi hi' => S.out.ne hi (A.back (D.inner 0 hi'))⟩)) ⟨k, K.kM, K.fk, K.zero⟩ K.near
    (fun f hf => (S.low f (D.inner t (A.folls f hf))).1) hp hS

/-- There is no homecoming: `j₁` is not at the height of `k`. -/
theorem no_home (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH, -⟩
  have D := A.opn.duo
  have k0 : (plc r α c t k).2 = rowOf w.1.col Ξ k := sub_eq_zero.1 S.k0
  have hk : Inner w.1.n (x₀ k).1 := A.back A.ik
  exact (S.out.ne A.kM hk).1 (((hH j₁ (D.inner t (A.folls j₁ A.inM))).trans (hH k (D.inner t A.ik)).symm).trans k0)

/-- **A look of a leader does not send it inside.** -/
theorem rim_step (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t) (ht : t ≤ T) : 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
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
theorem home_or_stay (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1)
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
theorem event (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1) :
    (∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ tgt r α c (t + 1) i = tgt r α c t i ∧ (tgt r α c t i = plc r α c t i → plc r α c (t + 1) i = plc r α c t i) ∧
      gap w.1.col (plc r α c (t + 1)) Ξ i = gap w.1.col (plc r α c t) Ξ i + β * ((tgt r α c t i).2 - rowOf w.1.col Ξ i - gap w.1.col (plc r α c t) Ξ i)) ∨
    (tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) i = plc r α c t i ∧ (tgt r α c (t + 1) i = plc r α c t i ∨
      (offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0) ∧ Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i))) := by
  rcases A.opn.duo.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
  · refine .inl ⟨β, b0, b1, e2, fun h => by rw [e1, h, mix_self], ?_⟩
    unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
  · exact .inr ⟨e0, congrFun e2 i, (A.home_or_stay S ht hi hT).imp id fun h => ⟨h, hT⟩⟩

/-- **One event leaves `j₁` aside**: a way stays in its band, and a look goes near a row that is near its place. -/
theorem out_step (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t) (ht : t ≤ T) : Aside r α c j₁ M Ξ x₀ (t + 1) := by
  have D := A.opn.duo
  intro i hi hi'
  have L := S.out i hi hi'
  rcases D.one t j₁ with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
  · rw [e1, e2]; exact L.mix b0 b1
  rw [e2]
  have hf := D.inner t (A.folls j₁ A.inM)
  rcases A.home_or_stay S ht hf hT with h | ⟨z1, z2⟩
  · rw [h]; exact L.same
  obtain ⟨tm, home, K⟩ := A.home_at S z1 z2
  rcases look_read tm D.even hf.foll hT home with h | ⟨a, X, V, β, s, b0, b1, hz, hs, -⟩
  · rw [h]; exact L.same
  obtain rfl := K.level V hf.foll
  have o1 := V.own.1
  have e3 : (plc r α c t j₁).2 - row X (rk (palette w.1.col) a) = (plc r α c t j₁).2 - rowOf w.1.col X j₁ - (rk (palette w.1.col) (w.1.col j₁) - rk (palette w.1.col) a) := by
    unfold rowOf row; ring
  rw [e3] at o1
  have e4 : (tgt r α c (t + 1) j₁).2 - rowOf w.1.col X j₁ = (plc r α c t j₁).2 - rowOf w.1.col X j₁ +
      β * (rk (palette w.1.col) (w.1.col j₁) - rk (palette w.1.col) a + s - ((plc r α c t j₁).2 - rowOf w.1.col X j₁)) := by
    rw [hz]; unfold rowOf row; ring
  refine SevenLastPending.SameBand.look (.inr ⟨a, V.mem, ?_, o1⟩) L
  rw [e4]; exact SevenLastFalls.near_mix o1 (by rw [add_sub_cancel_left]; exact hs) b0 b1

/-- **One event keeps the state.** -/
theorem next (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t) (ht : t ≤ T) : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ (t + 1) := by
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
      -D₀ ≤ gap w.1.col (plc r α c (t + 1)) Ξ i ∧ -D₀ ≤ (tgt r α c (t + 1) i).2 - rowOf w.1.col Ξ i := by
    intro i hi
    obtain ⟨l1, l2⟩ := S.low i hi
    obtain ⟨d1, d2⟩ := S.dp i hi
    rcases A.event S ht hi with ⟨β, b0, b1, e1, -, e2⟩ | ⟨-, e2, h | ⟨⟨z1, z2⟩, hT⟩⟩
    · have e3 : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by unfold gap at e2; linarith
      rw [e1, e2, e3]
      exact ⟨⟨way_lt l1 l2 b0 b1, l2⟩, way_ge d1 d2 b0 b1, d2⟩
    · rw [h]; unfold gap; rw [e2]; exact ⟨⟨l1, l1⟩, d1, d1⟩
    · obtain ⟨tm, home, K⟩ := A.home_at S z1 z2
      obtain ⟨-, -, -, k2, k3⟩ := K.look_any tm D.even home hi.foll hT l1 d1 A.deep
      unfold gap; rw [e2]; exact ⟨⟨l1, k2⟩, d1, k3⟩
  exact ⟨kk.1, kk.2, fun i hiM hi => near i hiM (D.inner t hi), fun i hi => (rest i (D.inner t hi)).1, fun i hi => (rest i (D.inner t hi)).2,
    A.symm.rim_step S.symm ht, A.rim_step S ht, A.out_step S ht⟩

theorem keeps (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ s) : ∀ t, s ≤ t → t ≤ T → BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih => exact fun h => A.next (ih (by omega)) (by omega)

/-- **What the target of `f` keeps, its place gets within one epoch.** -/
theorem holds {P : ℝ → Prop} (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ s) (hf : Inner w.1.n (plc r α c 0 f).1)
    (cv : ∀ v v' β : ℝ, P v → P v' → 0 ≤ β → β ≤ 1 → P (v + β * (v' - v)))
    (look : ∀ t z, BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t → Team (plc r α c t) w.1.col e → (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) →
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

/-- **A leader outside has its target outside** one epoch later. -/
theorem rim_at (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ s) (E : r.Epoch s u) (hu : u ≤ T) : Rim r α c b' l' u := by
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
        exact (lt_min (by norm_num) h3).trans_le (D.bad_mono hl ⟨A.no_home S', hS⟩).1
  have S' := A.keeps S u E.1 hu
  exact ⟨S'.rim'.1, S'.rim'.2, key u (by omega) hu⟩

/-- **A blind leader ends the start.** -/
theorem blind_ends (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ s) (R : Rim r α c b' l' s)
    (hB : ∀ τ, s ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l')
    (hJ : B + 3 * (palette w.1.col).card + 3 + D₀ ≤ J * (δ / α)) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have D := A.opn.duo
  have hu := epochs_le hE
  refine SevenLastMono.blind_end (F := Ξ - (palette w.1.col).card - 1 / 2 - D₀) (y := rowOf w.1.col Ξ k) A.opn A.nonneg A.rel A.size A.ik J s R
    (fun τ h1 h2 => ⟨A.no_home (A.keeps S τ h1 h2), hB τ h1 h2⟩) (fun τ h1 h2 i hi => ?_) (fun τ h1 h2 => ?_) ?_ hE
  · have h3 := ((A.keeps S τ h1 h2).dp i hi).1
    have h4 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    rw [gap_eq] at h3; linarith
  · have K := A.keeps S τ h1 h2
    have h3 : (plc r α c τ k).2 - rowOf w.1.col Ξ k = 0 := K.k0
    rw [h3, K.k1, abs_zero]; norm_num
  · have h1 := ((A.rel s hu).2 k (D.inner s A.ik)).2.1
    have h2 := (S.low k (D.inner s A.ik)).1
    linarith

/-- **A follower aside and a target `3/4` or more off its row end the start.** -/
theorem ends (S : BayState r α c b b' l l' k j₁ M x₀ Ξ D₀ t) (hf : Inner w.1.n (plc r α c 0 f).1) (hd : 3 / 4 ≤ |(tgt r α c t f).2 - rowOf w.1.col Ξ f|)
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
  have key : ∀ τ, u₁ ≤ τ → τ ≤ T → 3 / 4 ≤ |gap w.1.col (plc r α c τ) Ξ f| := by
    rcases le_abs.1 hd with hd | hd
    · have := A.holds (P := fun v => 3 / 4 ≤ v) S hf (fun v v' β h1 h2 b0 b1 => way_ge h1 h2 b0 b1)
        (fun τ z S' tm home hT h1 => ((A.keel S' tm).look_any tm D.even home (D.inner τ hf).foll hT (S'.low f (D.inner τ hf)).1 (S'.dp f (D.inner τ hf)).1 A.deep).2.1 h1) hd E₁
      exact fun τ h1 h2 => le_abs.2 (.inl (this τ h1 h2))
    · have := A.holds (P := fun v => v ≤ -(3 / 4)) S hf (fun v v' β h1 h2 b0 b1 => SevenLastTwoOld.way_le h1 h2 b0 b1)
        (fun τ z S' tm home hT h1 => ((A.keel S' tm).look_any tm D.even home (D.inner τ hf).foll hT (S'.low f (D.inner τ hf)).1 (S'.dp f (D.inner τ hf)).1 A.deep).1 h1)
        (by linarith) E₁
      exact fun τ h1 h2 => le_abs.2 (.inr (by linarith [this τ h1 h2]))
  refine A.blind_ends S₂ (A.rim_at S₁ E₂ hu₂) (fun τ h1 h2 hS => ?_) hJ hE
  have S' := A.keeps S τ (by omega) h2
  obtain ⟨a, -, X, hI⟩ := A.final_at S' (D.lead' τ) hS
  obtain ⟨z1, z2⟩ := A.zero_of_good S' hS
  obtain ⟨tm, -, K⟩ := A.home_at S' z1 z2
  exact K.no_final tm (D.inner τ hf).foll (key τ (by omega) h2) (D.lead' τ) hI

end Bay

/-- **A follower aside ends the start in time**, every even `n ≥ 6`, any number of old targets and of colours.  As `SevenLastTwoOld.over_of_forbidden`, but in place of two colours outside `M` a follower `j₁` of `M` is `Aside`:
its place and its target are on the same side of the row of each follower outside `M`, and of its own row under that one.  `k` and `j` are two followers outside `M`; `k` is on its row with its target and is not `First`;
the followers outside `M` are at most `1/4` off their rows, places and targets; and some target is `3/4` or more off its row. -/
theorem over_of_asideFollower (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 + D₀ ≤ J * (δ / α))
    (hD : (palette w.1.col).card + 1 / 2 ≤ D₀) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (hM : ∀ i ∈ M, Inner w.1.n (plc r α c t i).1) (hk : Inner w.1.n (plc r α c t k).1) (kM : k ∉ M) (hj : Inner w.1.n (plc r α c t j).1) (jM : j ∉ M) (ne : j ≠ k)
    (free : ¬ SevenLastPending.First M w.1.col (plc r α c t) k) (k0 : gap w.1.col (plc r α c t) Ξ k = 0) (k1 : (tgt r α c t k).2 - rowOf w.1.col Ξ k = 0)
    (near : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) Ξ i| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4)
    (low : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < Ξ - 1 / 4 ∧ (tgt r α c t i).2 < Ξ - 1 / 4)
    (dp : ∀ i, Inner w.1.n (plc r α c t i).1 → -D₀ ≤ gap w.1.col (plc r α c t) Ξ i ∧ -D₀ ≤ (tgt r α c t i).2 - rowOf w.1.col Ξ i)
    (inM : j₁ ∈ M) (out : Aside r α c j₁ M Ξ (plc r α c t) t) (hf : Inner w.1.n (plc r α c t f).1) (far : 3 / 4 ≤ |(tgt r α c t f).2 - rowOf w.1.col Ξ f|)
    (hE : r.EpochsBetween (J + N + 6) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB, hR⟩ := O.rels hH
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have A : Bay r α c e b b' l l' k j j₁ M (plc r α c t) (H + 4 * (palette w.1.col).card + 5) D₀ N T :=
    ⟨⟨O, hn, hB, hR, by linarith, tm, fun i hi => D.inner 0 (hM i hi), D.inner 0 hk, D.inner 0 hj, kM, jM, ne, free, hD⟩, inM, D.cells t⟩
  have rim : ∀ {β p}, β ≠ 0 → Leads (plc r α c t) β p → 0 ≤ offs β (plc r α c t p).1 ∧ 0 ≤ offs β (tgt r α c t p).1 := fun {β p} h0 hp => by
    rw [(hb β p hp).1, (hb β p hp).2, offs_base h0]; exact ⟨le_rfl, le_rfl⟩
  exact A.ends ⟨k0, k1, near, low, dp, rim D.b0 (D.lead t), rim D.b0' (D.lead' t), out⟩ (D.inner 0 hf) far (by linarith) hE

end aside

/-! ## 2. Ranks and colours of one state -/

section state

variable {n m : ℕ} {col : Fin n → Fin m} {a c : Fin m}

/-- The last colour of a palette has the rank `card`. -/
theorem rk_max (K : Finset (Fin m)) (hK : K.Nonempty) : rk K (K.max' hK) = K.card := by
  unfold rk
  rw [Finset.filter_true_of_mem fun x hx => K.le_max' x hx]

/-- The first colour of a palette has the rank `1`. -/
theorem rk_min (K : Finset (Fin m)) (hK : K.Nonempty) : rk K (K.min' hK) = 1 := by
  unfold rk
  rw [show K.filter (· ≤ K.min' hK) = {K.min' hK} from ?_, Finset.card_singleton]
  ext x
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun h => le_antisymm h.2 (K.min'_le x h.1), fun h => by rw [h]; exact ⟨K.min'_mem hK, le_rfl⟩⟩

/-- **Two robots for each colour**: the robots of other colours than `a` are at least `2 (κ - 1)`. -/
theorem others_ge (two : ∀ i, ∃ k, k ≠ i ∧ col k = col i) (a : Fin m) (ha : a ∈ palette col) : 2 * ((palette col).card - 1) ≤ (Finset.univ.filter fun i => col i ≠ a).card := by
  have h1 : ∀ i ∈ Finset.univ.filter fun i => col i ≠ a, col i ∈ (palette col).erase a := fun i hi =>
    Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hi).2, mem_palette col i⟩
  rw [Finset.card_eq_sum_card_fiberwise h1, ← Finset.card_erase_of_mem ha, mul_comm, ← smul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun c hc => ?_
  obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hc
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h3
  obtain ⟨k, hk, hki⟩ := two i
  refine Finset.one_lt_card.2 ⟨i, ?_, k, ?_, hk.symm⟩
  · simp [h2]
  · simp [hki, h2]

end state

/-! ## 3. The first last step after a rest -/

section runs

open SevenSeenService (halfOf mem_half below far same_half sigD)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLooseCut (inA)
open SevenLastBadInside (gate)
open SevenLastManyStates (Side Rung side_of pending_call sees_of_gate Sees)
open SevenLastManyHues (lower_of_nearer)
open SevenLastManyHuesSmall (rung_of_call only_bases)
open SevenLastPending (TwoHues SameBand)
open SevenLastManyPlaces (C1)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i k p ν ν' : Fin w.1.n}
  {s₀ s t x T N J : ℕ} {H X : ℝ} {M : Finset (Fin w.1.n)}

/-- **The level of a call before the first last step**, any number of colours, for a follower of the half of `b'`: no follower of either half is above it, then or later. -/
theorem level_of_call (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tT : t ≤ T) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t) (h0 : s₀ ≤ x) (h1 : x < t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (hf : f ∈ halfOf (plc r α c s₀) b') (hc : SevenLooseCut.Called r α c x f) :
    ∃ Y, (∀ q, q ∈ halfOf (plc r α c s₀) b ∨ q ∈ halfOf (plc r α c s₀) b' → (plc r α c t q).2 ≤ Y) ∧ Y - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (x + 1) f).2 ∧
      ∀ q ∈ halfOf (plc r α c s₀) b', far (plc r α c s₀) b' q < far (plc r α c s₀) b' f → (plc r α c t q).2 ≤ Y - below w.1.col q := by
  have D := O.duo
  have hC := rung_of_call D S' hf h0 h1 hc
  obtain ⟨hi, hlk, hz⟩ := hc
  obtain ⟨-, -, hT⟩ := D.look hlk
  have F := S'.flow
  have G := S.flow
  obtain ⟨X, k, k1, k2, p1, p2, oth, near, le, land⟩ := hC
  have hin := (JK x h0 h1.le).all D
  have tm := team_le D hin
  have tm₀ := team_le D ((JK s₀ le_rfl (h0.trans h1.le)).all D)
  have colm : ∀ {γ q}, q ∈ halfOf (plc r α c s₀) γ → (plc r α c x q).1 = (plc r α c s₀ q).1 := fun {γ q} hq => D.column x fun β hβ hw => tm₀.not_foll ⟨hβ, hw⟩ (mem_half.1 hq).1
  have hh : ∀ γ, halfOf (plc r α c x) γ = halfOf (plc r α c s₀) γ := fun γ => by ext q; rw [same_half tm₀ tm, mem_half]
  obtain ⟨c0, c1, -⟩ := F.sg.pos f hf k k1 k2
  have c3 := F.sg.third hf k1 k2
  have ins : offs b' (plc r α c x l').1 < 0 := by linarith
  obtain ⟨d, hd, hdf, X₀, hG⟩ := (gate tm (O.no_wait (h1.le.trans tT)) (SevenLooseOver.no_home hin D.even D.n5) hi.foll hT).resolve_left hz
  obtain ⟨-, -, see⟩ := sees_of_gate (ν := ν) tm D.even n8 (D.lead x) (D.lead' x) D.ne ins (JK x h0 h1.le).1.1 (by rw [hh]; exact hf) hd hdf hG (Ξ := X) (by linarith) (by linarith)
    (fun q hq hqf => oth q (by rwa [hh] at hq) hqf) (by rw [hh]; exact G.mem) (fun q hq hne => by
      rw [hh] at hq
      have := G.min q hq hne
      unfold far at this ⊢
      rwa [colm hq, colm G.mem])
  have b0 : ∀ q, (0 : ℝ) ≤ below w.1.col q := fun q => by unfold below; positivity
  have k3 : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
  refine ⟨X, fun q hq => ?_, by linarith, fun q hq hlt => (F.anti hq h0 h1.le le_rfl).trans_eq (near q hq hlt)⟩
  rcases hq with hq | hq
  · refine (G.anti hq h0 h1.le le_rfl).trans ?_
    rcases see q (by rw [hh]; exact hq) with h | h | ⟨-, h, -⟩
    · exact h.le
    · exact h.trans_le (by linarith [b0 q])
    · exact h
  · refine (F.anti hq h0 h1.le le_rfl).trans ?_
    by_cases hqf : q = f
    · rw [hqf]; exact le
    · rcases oth q hq hqf with h | h
      · exact h.le
      · exact h.trans_le (by linarith [b0 q])

/-- What is known at the first last step `t` after a rest at `s₀`. -/
structure Root (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' ν ν' : Fin w.1.n) (s₀ t T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  eight : 8 ≤ w.1.n
  le : t ≤ T
  late : s₀ ≤ t
  still : tgt r α c s₀ = plc r α c s₀
  side : Side r α c b l ν s₀ t
  side' : Side r α c b' l' ν' s₀ t
  ind : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v
  sink : SevenLoosePending.AllSink r α c t

namespace Root

variable (R : Root r α c b b' e l l' ν ν' s₀ t T)
include R

theorem symm : Root r α c b' b e l' l ν' ν s₀ t T := ⟨R.opn.symm, R.eight, R.le, R.late, R.still, R.side', R.side, fun v h1 h2 => (R.ind v h1 h2).symm, R.sink⟩

theorem team₀ : Team (plc r α c s₀) w.1.col e := team_le R.opn.duo ((R.ind s₀ le_rfl R.late).all R.opn.duo)

theorem team : Team (plc r α c t) w.1.col e := team_le R.opn.duo ((R.ind t R.late le_rfl).all R.opn.duo)

theorem half {q : Fin w.1.n} : q ∈ halfOf (plc r α c s₀) β ↔ q ∈ halfOf (plc r α c t) β := by rw [same_half R.team₀ R.team, mem_half]

theorem far_eq {q : Fin w.1.n} (hq : q ∈ halfOf (plc r α c s₀) β) : far (plc r α c t) β q = far (plc r α c s₀) β q := by
  unfold far
  rw [R.opn.duo.column t fun γ hγ hw => R.team₀.not_foll ⟨hγ, hw⟩ (mem_half.1 hq).1]

/-- A follower is in one of the halves. -/
theorem halves {q : Fin w.1.n} (hq : Foll w.1.n (plc r α c t q).1) : q ∈ halfOf (plc r α c t) b ∨ q ∈ halfOf (plc r α c t) b' :=
  (SevenLastCaseOne.half_own R.opn.duo (plc r α c t q).1).imp (fun h => mem_half.2 ⟨hq, h⟩) fun h => mem_half.2 ⟨hq, h⟩

/-- **The target of a pending follower is not deep**: for some level `Y` that no follower is above, it is not under the lowest row; and the nearer followers of its half are not above their rows under `Y`. -/
theorem floor (hf : f ∈ halfOf (plc r α c t) b') (old : tgt r α c t f ≠ plc r α c t f) :
    ∃ Y, (∀ q, Foll w.1.n (plc r α c t q).1 → (plc r α c t q).2 ≤ Y) ∧ Y - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t f).2 ∧
      ∀ q ∈ halfOf (plc r α c t) b', far (plc r α c t) b' q < far (plc r α c t) b' f → (plc r α c t q).2 ≤ Y - below w.1.col q := by
  obtain ⟨x, h0, h1, call, h4⟩ := pending_call R.opn.duo R.late R.still (inner_of R.team (mem_half.1 hf).1) old
  obtain ⟨Y, h5, h6, h7⟩ := level_of_call R.opn R.eight R.le R.side R.side' h0 h1 R.ind (R.half.2 hf) call
  refine ⟨Y, fun q hq => h5 q ((R.halves hq).imp R.half.2 R.half.2), by rwa [h4] at h6, fun q hq hlt => h7 q (R.half.2 hq) ?_⟩
  rwa [R.far_eq (R.half.2 hq), R.far_eq (R.half.2 hf)] at hlt

/-- **At most two followers of the half of `b'` have a target more than `1/4` off its row**, if `g` reads its own colour: the nearest one, and one more. -/
theorem off_two (hg : Foll w.1.n (plc r α c t g).1) (V : Views w.1.col (plc r α c t) g (w.1.col g) X) :
    ∃ q₀, ∀ q ∈ halfOf (plc r α c t) b', q ∈ offRows r α c X t → q = ν' ∨ q = q₀ := by
  obtain ⟨q₀, W⟩ := lower_of_nearer (X := X) R.opn.duo R.side' R.team₀ R.team R.late R.still R.sink
  refine ⟨q₀, fun q hq hM => ?_⟩
  by_contra hno
  obtain ⟨h1, h2⟩ := not_or.1 hno
  have pl : ∀ i, Foll w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun i hi => (SevenLastPending.fit_views hg V hi).1
  have F := R.side'.flow
  obtain ⟨hi, hd⟩ := mem_off.1 hM
  have g1 := abs_le.1 (pl q hi.foll)
  have eg : gap w.1.col (plc r α c t) X q = (plc r α c t q).2 - rowOf w.1.col X q := rfl
  have old : tgt r α c t q ≠ plc r α c t q := fun h => by
    rw [h, ← eg] at hd
    exact absurd hd (not_lt.2 (pl q hi.foll))
  have hν := R.half.1 F.mem
  have k1 := (W q hq h2 old ν' hν (by rw [R.far_eq F.mem, R.far_eq (R.half.2 hq)]; exact F.min q (R.half.2 hq) h1)).2
  have k2 := abs_le.1 (pl ν' (mem_half.1 hν).1)
  have k3 := R.sink q hi
  exact absurd hd (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))

end Root

/-- The followers whose colour is not that of `g`. -/
def foreign (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (t : ℕ) : Finset (Fin w.1.n) :=
  Finset.univ.filter fun i => Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col g

theorem mem_foreign : i ∈ foreign r α c g t ↔ Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col g := by simp [foreign]

/-- **What is left of `HueLeft`**, for the robot `g` that looks at the last step `t` and the level `X` that it reads.
There are exactly three colours, and `g` has the last one (`three`, `last`).  A leader has the colour of `g` (`lead`), and with eight robots the other leader has not (`other`).  Each follower of another colour has an old target,
which is at most `1/4` above the row of `g` or under it (`low`); there are three or four of them (`few`), at most two in each half (`half`).  And C1 does not hold (`free`). -/
structure LastRank (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  three : (palette w.1.col).card = 3
  last : rk (palette w.1.col) (w.1.col g) = 3
  lead : ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = w.1.col g
  other : w.1.n = 8 → ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p ≠ w.1.col g
  low : ∀ f ∈ foreign r α c g t, tgt r α c t f ≠ plc r α c t f ∧ (tgt r α c t f).2 ≤ rowOf w.1.col X g + 1 / 4
  few : 3 ≤ (foreign r α c g t).card ∧ (foreign r α c g t).card ≤ 4
  half : ∀ β, Base w.1.n β → (foreign r α c g t ∩ halfOf (plc r α c t) β).card ≤ 2
  free : ¬ C1 r α c X t

/-- A follower of `offRows` has an old target. -/
theorem off_old (hg : Foll w.1.n (plc r α c t g).1) (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (hi : i ∈ offRows r α c X t) : tgt r α c t i ≠ plc r α c t i := fun h => by
  obtain ⟨h1, h2⟩ := mem_off.1 hi
  rw [h] at h2
  exact absurd h2 (not_lt.2 (SevenLastPending.fit_views hg V h1.foll).1)

/-- **A robot that is no leader is a follower.** -/
theorem lead_or (h : ¬ Inner w.1.n (plc r α c t i).1) : ∃ β, Leads (plc r α c t) β i := by
  unfold Inner at h
  push Not at h
  obtain ⟨β, h1, h2⟩ := h
  exact ⟨β, h1, h2⟩

namespace Root

variable (R : Root r α c b b' e l l' ν ν' s₀ t T)
include R

/-- The nearest follower of the half of `b'` apart, no target is under `X - κ - 3/4`. -/
theorem floor_far (hg : Foll w.1.n (plc r α c t g).1) (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (hf : f ∈ halfOf (plc r α c t) b') (fν : f ≠ ν') (old : tgt r α c t f ≠ plc r α c t f) :
    X - (palette w.1.col).card - 3 / 4 ≤ (tgt r α c t f).2 := by
  have F := R.side'.flow
  have hν := R.half.1 F.mem
  obtain ⟨Y, -, h1, h2⟩ := R.floor hf old
  have h3 := h2 ν' hν (by rw [R.far_eq F.mem, R.far_eq (R.half.2 hf)]; exact F.min f (R.half.2 hf) fν)
  have h4 := (abs_le.1 (SevenLastPending.fit_views hg V (mem_half.1 hν).1).1).1
  have h5 : gap w.1.col (plc r α c t) X ν' = (plc r α c t ν').2 - (X - below w.1.col ν') := rfl
  linarith

/-- The first part of `floor`, for each half. -/
theorem floor_any (hf : Foll w.1.n (plc r α c t f).1) (old : tgt r α c t f ≠ plc r α c t f) {q : Fin w.1.n} (hq : Foll w.1.n (plc r α c t q).1) :
    (plc r α c t q).2 - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t f).2 := by
  rcases R.halves hf with h | h
  · obtain ⟨Y, h1, h2, -⟩ := R.symm.floor h old
    linarith [h1 q hq]
  · obtain ⟨Y, h1, h2, -⟩ := R.floor h old
    linarith [h1 q hq]

/-- `g` rests near its row, so it is not in `offRows`. -/
theorem g_out (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X) : g ∉ offRows r α c X t := fun h => by
  have h1 := (mem_off.1 h).2
  rw [(R.opn.duo.look call.2.1).1] at h1
  exact absurd h1 (not_lt.2 V.own.1)

/-- **The followers of other colours are all in `offRows`**, if those outside have one colour. -/
theorem foreign_off (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (hi : i ∈ foreign r α c g t) :
    i ∈ offRows r α c X t := by
  obtain ⟨h1, h2⟩ := mem_foreign.1 hi
  by_contra h
  exact one ⟨i, g, ⟨h, h1⟩, ⟨R.g_out call V, call.1⟩, h2⟩

/-- **The numbers of followers of other colours**: at least `2 (κ - 1) - 1` if a leader has the colour of `g`, at most two in each half. -/
theorem counts (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t))
    (lead : ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = w.1.col g) : 2 * ((palette w.1.col).card - 1) ≤ (foreign r α c g t).card + 1 ∧
      (foreign r α c g t ∩ halfOf (plc r α c t) b).card ≤ 2 ∧ (foreign r α c g t ∩ halfOf (plc r α c t) b').card ≤ 2 := by
  have D := R.opn.duo
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨β, p, hp, hc⟩ := lead
    refine (others_ge R.team.twice (w.1.col g) (mem_palette _ _)).trans ?_
    obtain ⟨q, hq⟩ : ∃ q, ∀ i, w.1.col i ≠ w.1.col g → ¬ Inner w.1.n (plc r α c t i).1 → i = q := by
      have ne : ∀ i, w.1.col i ≠ w.1.col g → i ≠ p := fun i h h' => h (by rw [h', hc])
      rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · refine ⟨l', fun i h1 h2 => ?_⟩
        obtain ⟨γ, h3⟩ := lead_or h2
        exact (D.third h3).elim (fun h => absurd h.2 (ne i h1)) And.right
      · refine ⟨l, fun i h1 h2 => ?_⟩
        obtain ⟨γ, h3⟩ := lead_or h2
        exact (D.third h3).elim And.right fun h => absurd h.2 (ne i h1)
    refine (Finset.card_le_card (t := insert q (foreign r α c g t)) fun i hi => ?_).trans (Finset.card_insert_le _ _)
    have h1 := (Finset.mem_filter.1 hi).2
    by_cases h2 : Inner w.1.n (plc r α c t i).1
    · exact Finset.mem_insert_of_mem (mem_foreign.2 ⟨h2, h1⟩)
    · rw [hq i h1 h2]; exact Finset.mem_insert_self _ _
  · obtain ⟨q₀, h⟩ := R.symm.off_two call.1.foll V
    refine (Finset.card_le_card (t := {ν, q₀}) fun i hi => ?_).trans Finset.card_le_two
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hi
    simpa using h i h2 (R.foreign_off call V one h1)
  · obtain ⟨q₀, h⟩ := R.off_two call.1.foll V
    refine (Finset.card_le_card (t := {ν', q₀}) fun i hi => ?_).trans Finset.card_le_two
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hi
    simpa using h i h2 (R.foreign_off call V one h1)

theorem split : foreign r α c g t = (foreign r α c g t ∩ halfOf (plc r α c t) b) ∪ (foreign r α c g t ∩ halfOf (plc r α c t) b') := by
  ext i
  simp only [Finset.mem_union, Finset.mem_inter]
  exact ⟨fun h => (R.halves (mem_foreign.1 h).1.foll).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩, fun h => h.elim And.left And.left⟩

/-- **`HueLeft` needs exactly three colours** if there are not only two, and then three or four followers have other colours than `g`. -/
theorem three_hues (many : 3 ≤ (palette w.1.col).card) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t))
    (lead : ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = w.1.col g) : (palette w.1.col).card = 3 ∧ 3 ≤ (foreign r α c g t).card ∧ (foreign r α c g t).card ≤ 4 := by
  obtain ⟨h1, h2, h3⟩ := R.counts call V one lead
  have h4 : (foreign r α c g t).card ≤ 4 := by
    rw [R.split]; exact (Finset.card_union_le _ _).trans (by omega)
  omega

/-- A follower of another colour, by the row of `g`: in one band of heights it is `Aside`. -/
theorem aside_of (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t))
    (h : SameBand (rowOf w.1.col X g) (rowOf w.1.col (rowOf w.1.col X g) f) (plc r α c t f).2 (tgt r α c t f).2) : Aside r α c f (offRows r α c X t) X (plc r α c t) t := fun k hk hi => by
  have h1 : w.1.col k = w.1.col g := by
    by_contra h1
    exact hk (R.foreign_off call V one (mem_foreign.2 ⟨hi, h1⟩))
  have h2 : rowOf w.1.col X k = rowOf w.1.col X g := by unfold rowOf; rw [h1]
  rw [h2]; exact h

/-- **If the colour of `g` has not the last rank, some follower is `Aside`**, three colours. -/
theorem aside_ex (three : (palette w.1.col).card = 3) (few : 3 ≤ (foreign r α c g t).card) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (lead : ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = w.1.col g) (nl : rk (palette w.1.col) (w.1.col g) ≠ 3) :
    ∃ f ∈ offRows r α c X t, Aside r α c f (offRows r α c X t) X (plc r α c t) t := by
  have D := R.opn.duo
  have hg := call.1.foll
  have g1 : 1 ≤ rk (palette w.1.col) (w.1.col g) := rk_pos (mem_palette _ _)
  have g3 : rk (palette w.1.col) (w.1.col g) ≤ 3 := three ▸ rk_le _ _
  have pl : ∀ i, Foll w.1.n (plc r α c t i).1 → |(plc r α c t i).2 - (X - rk (palette w.1.col) (w.1.col i) - 1 / 2)| ≤ 1 / 4 := fun i hi => by
    have := (SevenLastPending.fit_views hg V hi).1
    rw [gap_eq] at this
    rwa [show ∀ y k : ℝ, y - (X - k - 1 / 2) = y + k + 1 / 2 - X from fun y k => by ring]
  have eA : rowOf w.1.col X g = X - rk (palette w.1.col) (w.1.col g) - 1 / 2 := by unfold rowOf row; ring
  have eB : ∀ f, rowOf w.1.col (rowOf w.1.col X g) f = X - rk (palette w.1.col) (w.1.col g) - 1 / 2 - rk (palette w.1.col) (w.1.col f) - 1 / 2 := fun f => by unfold rowOf row; ring
  have c3 : ((palette w.1.col).card : ℝ) = 3 := by exact_mod_cast three
  -- a follower below the row of `g` whose target is over its row under the row of `g`
  have fin : ∀ f ∈ foreign r α c g t, rk (palette w.1.col) (w.1.col g) < rk (palette w.1.col) (w.1.col f) →
      X - rk (palette w.1.col) (w.1.col g) - 1 / 2 - rk (palette w.1.col) (w.1.col f) - 1 / 2 < (tgt r α c t f).2 → ∃ f ∈ offRows r α c X t, Aside r α c f (offRows r α c X t) X (plc r α c t) t := fun f hf h1 h2 => by
    have hi := (mem_foreign.1 hf).1
    have h3 := R.sink f hi
    have h4 := abs_le.1 (pl f hi.foll)
    have h5 : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast h1
    refine ⟨f, R.foreign_off call V one hf, R.aside_of call V one (.inr (.inl ?_))⟩
    rw [eB, eA]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have olds : ∀ f ∈ foreign r α c g t, tgt r α c t f ≠ plc r α c t f := fun f hf => off_old hg V (R.foreign_off call V one hf)
  rcases (by omega : rk (palette w.1.col) (w.1.col g) = 1 ∨ rk (palette w.1.col) (w.1.col g) = 2) with h1 | h2
  · -- rank `1`: a follower that is not the nearest one of its half
    obtain ⟨f, hf, h⟩ : ∃ f ∈ foreign r α c g t, (f ∈ halfOf (plc r α c t) b ∧ f ≠ ν) ∨ (f ∈ halfOf (plc r α c t) b' ∧ f ≠ ν') := by
      by_contra hno
      push Not at hno
      have : (foreign r α c g t).card ≤ 2 := (Finset.card_le_card (t := {ν, ν'}) fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact (R.halves (mem_foreign.1 hi).1.foll).imp (hno i hi).1 (hno i hi).2).trans Finset.card_le_two
      omega
    have h3 : X - (palette w.1.col).card - 3 / 4 ≤ (tgt r α c t f).2 := by
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact R.symm.floor_far hg V h h' (olds f hf)
      · exact R.floor_far hg V h h' (olds f hf)
    have h4 : 1 < rk (palette w.1.col) (w.1.col f) := by
      have := rk_pos (mem_palette w.1.col f)
      have : rk (palette w.1.col) (w.1.col f) ≠ rk (palette w.1.col) (w.1.col g) := fun h => (mem_foreign.1 hf).2 (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) h)
      omega
    have h5 : (2 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast h4
    refine fin f hf (by omega) ?_
    rw [h1]; push_cast; linarith
  · -- rank `2`: a follower of rank `3`, and one of rank `1` that is high
    have ex : ∀ a ∈ palette w.1.col, a ≠ w.1.col g → ∃ f ∈ foreign r α c g t, w.1.col f = a := fun a ha hne => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨k, hk, hki⟩ := R.team.twice i
      by_contra hno
      push Not at hno
      have li : ∀ j, w.1.col j = w.1.col i → ∃ β, Leads (plc r α c t) β j := fun j hj => lead_or fun h => hno j (mem_foreign.2 ⟨h, by rw [hj]; exact hne⟩) hj
      obtain ⟨β₁, u1⟩ := li i rfl
      obtain ⟨β₂, u2⟩ := li k hki
      obtain ⟨β, p, hp, hc⟩ := lead
      have pi : p ≠ i := fun h => hne (by rw [← h, hc])
      have pk : p ≠ k := fun h => hne (by rw [← hki, ← h, hc])
      rcases D.third u1 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rcases D.third u2 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rcases D.third hp with ⟨-, h3⟩ | ⟨-, h3⟩ <;> first
        | exact hk (h2.trans h1.symm)
        | exact pi (h3.trans h1.symm)
        | exact pk (h3.trans h2.symm)
    have hK : (palette w.1.col).Nonempty := ⟨_, mem_palette w.1.col g⟩
    have m1 := rk_max _ hK
    have m2 := rk_min _ hK
    obtain ⟨f, hf, ef⟩ := ex _ (Finset.max'_mem _ hK) fun h => by rw [h] at m1; omega
    obtain ⟨q, hq, eq⟩ := ex _ (Finset.min'_mem _ hK) fun h => by rw [h] at m2; omega
    rw [← ef, three] at m1
    rw [← eq] at m2
    have h3 := R.floor_any (mem_foreign.1 hf).1.foll (olds f hf) (mem_foreign.1 hq).1.foll
    have h4 := (abs_le.1 (pl q (mem_foreign.1 hq).1.foll)).1
    refine fin f hf (by omega) ?_
    rw [m2] at h4
    rw [h2, m1]; push_cast at h4 ⊢; linarith

/-- **With the last rank a follower of another colour that is not `Aside` has its target at most `1/4` above the row of `g`.** -/
theorem low_of (last : rk (palette w.1.col) (w.1.col g) = 3) (three : (palette w.1.col).card = 3) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (hf : f ∈ foreign r α c g t) (h : ¬ Aside r α c f (offRows r α c X t) X (plc r α c t) t) :
    (tgt r α c t f).2 ≤ rowOf w.1.col X g + 1 / 4 := by
  by_contra h1
  obtain ⟨h2, h3⟩ := mem_foreign.1 hf
  refine h (R.aside_of call V one (.inl ⟨?_, not_le.1 h1⟩))
  have h4 := (abs_le.1 (SevenLastPending.fit_views call.1.foll V h2.foll).1).1
  have h5 : rk (palette w.1.col) (w.1.col f) ≤ 2 := by
    have : rk (palette w.1.col) (w.1.col f) ≤ 3 := three ▸ rk_le _ _
    have : rk (palette w.1.col) (w.1.col f) ≠ rk (palette w.1.col) (w.1.col g) := fun h => h3 (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) h)
    omega
  have h6 : (rk (palette w.1.col) (w.1.col f) : ℝ) ≤ 2 := by exact_mod_cast h5
  rw [gap_eq] at h4
  unfold rowOf row
  rw [last]; push_cast; linarith

/-- **Eight robots: if both leaders have the colour of `g`, C1 holds.**  Each half has two followers of other colours, so only one of the colour of `g`, and this one is `First`. -/
theorem other_lead (n8 : w.1.n = 8) (three : (palette w.1.col).card = 3) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (free : ¬ C1 r α c X t) : ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p ≠ w.1.col g := by
  by_contra hno
  push Not at hno
  have D := R.opn.duo
  have tm := R.team
  obtain ⟨-, c1, c2⟩ := R.counts call V one ⟨b, l, D.lead t, hno b l (D.lead t)⟩
  have h4 : 4 ≤ (foreign r α c g t).card := by
    refine (by omega : 4 ≤ 2 * ((palette w.1.col).card - 1)).trans ((others_ge tm.twice (w.1.col g) (mem_palette _ _)).trans (Finset.card_le_card fun i hi => ?_))
    have h1 := (Finset.mem_filter.1 hi).2
    refine mem_foreign.2 ⟨?_, h1⟩
    by_contra h2
    obtain ⟨β, h3⟩ := lead_or h2
    exact h1 (hno β i h3)
  have hs : (foreign r α c g t).card ≤ (foreign r α c g t ∩ halfOf (plc r α c t) b).card + (foreign r α c g t ∩ halfOf (plc r α c t) b').card :=
    (congrArg Finset.card R.split).trans_le (Finset.card_union_le _ _)
  obtain ⟨k, j, kM, hk, -, kF, -⟩ := not_not.1 free
  have col1 : ∀ i, i ∉ offRows r α c X t → Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col g := fun i hi hi' => by
    by_contra h
    exact hi (R.foreign_off call V one (mem_foreign.2 ⟨hi', h⟩))
  have kg := col1 k kM hk
  -- the half of `k` holds a nearer follower of the same colour, and two others
  have key : ∀ {γ γ' p}, Leads (plc r α c t) γ p → Base w.1.n γ' → (∀ i, ¬ (i ∈ halfOf (plc r α c t) γ ∧ i ∈ halfOf (plc r α c t) γ')) → 2 ≤ (foreign r α c g t ∩ halfOf (plc r α c t) γ).card →
      k ∈ halfOf (plc r α c t) γ → False := fun {γ γ' p} hp hγ' dis two hkγ => by
    refine kF ⟨γ, p, hp, (hno γ p hp).trans kg.symm, fun q hq hqF hqc => not_lt.1 fun hlt => ?_⟩
    have hqγ : q ∈ halfOf (plc r α c t) γ := mem_half.2 ⟨hqF, by_contra fun h => absurd hlt (not_lt.2 (own_closer hp.1 (tm.onCol hk.foll) (mem_half.1 hkγ).2 h).le)⟩
    have hqk : q ≠ k := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have e1 : 4 ≤ (halfOf (plc r α c t) γ).card := by
      have h1 : Disjoint (foreign r α c g t ∩ halfOf (plc r α c t) γ) {q, k} := Finset.disjoint_left.2 fun i hi hi' => by
        have h2 := (mem_foreign.1 (Finset.mem_inter.1 hi).1).2
        rcases Finset.mem_insert.1 hi' with rfl | h
        · exact h2 (hqc.trans kg)
        · exact h2 (by rw [Finset.mem_singleton.1 h]; exact kg)
      have h2 : (foreign r α c g t ∩ halfOf (plc r α c t) γ) ∪ {q, k} ⊆ halfOf (plc r α c t) γ := Finset.union_subset Finset.inter_subset_right fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | h
        · exact hqγ
        · rw [Finset.mem_singleton.1 h]; exact hkγ
      have h3 := Finset.card_le_card h2
      rw [Finset.card_union_of_disjoint h1, Finset.card_pair hqk] at h3
      omega
    have e2 := SevenLateSignals.half_three tm D.even (by omega) hγ'
    have e3 : (halfOf (plc r α c t) γ ∪ halfOf (plc r α c t) γ' ∪ {l, l'}).card ≤ 8 := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin, n8])
    have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (h ▸ (D.lead' t).2))
    have nf : ∀ {i β'}, i ∈ halfOf (plc r α c t) β' → i ∉ ({l, l'} : Finset (Fin w.1.n)) := fun {i β'} hi hi' => by
      have h1 := (mem_half.1 hi).1
      rcases Finset.mem_insert.1 hi' with rfl | h
      · exact tm.not_foll (D.lead t) h1
      · rw [Finset.mem_singleton.1 h] at h1
        exact tm.not_foll (D.lead' t) h1
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun i hi => (Finset.mem_union.1 hi).elim nf nf), Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun i h1 h2 => dis i ⟨h1, h2⟩), Finset.card_pair ll] at e3
    omega
  have dis : ∀ i, ¬ (i ∈ halfOf (plc r α c t) b ∧ i ∈ halfOf (plc r α c t) b') := fun i ⟨h1, h2⟩ =>
    D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 h1).1) (mem_half.1 h1).2 (mem_half.1 h2).2)
  rcases R.halves hk.foll with h | h
  · exact key (D.lead t) (D.lead' t).1 dis (by omega) h
  · exact key (D.lead' t) (D.lead t).1 (fun i h => dis i h.symm) (by omega) h

/-- **`HueLeft` without C1, three or more colours, at the first last step after a rest: an open run is in the state `LastRank`.** -/
theorem last_rank (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (many : 3 ≤ (palette w.1.col).card) (call : SevenLooseCut.Called r α c t g)
    (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (far : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4))
    (free : ¬ C1 r α c X t) (hE : r.EpochsBetween (J + N + 6) t T) : LastRank r α c g X t := by
  have D := R.opn.duo
  have hg := call.1.foll
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have lead : ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = w.1.col g := by
    by_contra no
    push Not at no
    exact SevenLastTrueLeft.no_call R.team D R.eight (fun β p hp => (home β p hp).1) call V no
  obtain ⟨three, few⟩ := R.three_hues many call V one lead
  have fit := fun i (hi : Foll w.1.n (plc r α c t i).1) => SevenLastPending.fit_views hg V hi
  have none : ∀ j ∈ offRows r α c X t, ¬ Aside r α c j (offRows r α c X t) X (plc r α c t) t := fun j₁ inM out => by
    obtain ⟨k, j, kM, hk, kt, kF, jM, hj, ne⟩ := not_not.1 free
    obtain ⟨f, hf, hd⟩ := far
    have k0 : gap w.1.col (plc r α c t) X k = 0 := (SevenLastPending.tame_fit (M := offRows r α c X t) (fit k hk.foll)).free kF
    have r0 : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := fun i => by exact_mod_cast rk_pos (mem_palette w.1.col i)
    refine absurd (over_of_asideFollower (M := offRows r α c X t) (D₀ := (palette w.1.col).card + 1) (Ξ := X) D (by linarith [R.eight]) R.opn.2 hH hN (by linarith) (by linarith) home (fun i hi => (mem_off.1 hi).1) hk kM hj jM ne kF k0
      (by rw [kt]; exact k0) (fun i hi hi' => ⟨(fit i hi'.foll).1, not_lt.1 fun h => hi (mem_off.2 ⟨hi', h⟩)⟩) (fun i hi => ?_) (fun i hi => ?_) inM out hf (le_abs.2 (.inr (by linarith))) hE) fun ⟨u, hu, h⟩ => R.opn.3 u hu h
    · have h1 := (abs_le.1 (fit i hi.foll).1).2
      have h2 := R.sink i hi
      rw [gap_eq] at h1
      constructor <;> linarith [r0 i]
    · have h1 := (abs_le.1 (fit i hi.foll).1).1
      have h2 := SevenLastPending.depth R.opn (D.inner 0 hi) t R.le
      have h3 : gap w.1.col (plc r α c t) X i = (plc r α c t i).2 - rowOf w.1.col X i := rfl
      constructor <;> linarith
  have last : rk (palette w.1.col) (w.1.col g) = 3 := by
    by_contra nl
    obtain ⟨f, h1, h2⟩ := R.aside_ex three few.1 call V one lead nl
    exact none f h1 h2
  have cs := R.counts call V one lead
  refine ⟨three, last, lead, fun n8 => R.other_lead n8 three call V one free, fun f hf => ?_, few, fun β hβ => ?_, free⟩
  · have h1 := R.foreign_off call V one hf
    exact ⟨off_old hg V h1, R.low_of last three call V one hf (none f h1)⟩
  · rcases only_bases D.even (D.lead t).1 (D.lead' t).1 D.ne hβ with rfl | rfl
    exacts [cs.2.1, cs.2.2]

end Root

/-! ## 4. The join -/

open SevenLastJoined (TwoPending Stop first_same)
open SevenLastOutsideOld (RestRooted)
open SevenLastManyStates (statesEpochs)
open SevenLastManyHuesSmall (EightLeft order_of_calls)
open SevenLastManyEightRest (over_or_never_ready)
open SevenLastBareJoin (HueLeft CrowdLeft StopLeft HuesLeft bareEpochs)

/-- **The smaller residual**: `SevenLastBareJoin.HueLeft` with `LastRank` for the same `g` and `X`. -/
def HueLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∃ g X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g (w.1.col g) X ∧ ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧
    (∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) ∧ LastRank r α c g X t

/-- It is part of `HueLeft`. -/
theorem HueLast.hue (h : HueLast r α c t) : HueLeft r α c t := by
  obtain ⟨g, X, h1, h2, h3, h4, -⟩ := h
  exact ⟨g, X, h1, h2, h3, h4⟩

/-- It needs three colours. -/
theorem HueLast.three (h : HueLast r α c t) : (palette w.1.col).card = 3 := by
  obtain ⟨g, X, -, -, -, -, h⟩ := h
  exact h.three

/-- **What is left of case C, three or more colours**: as `SevenLastBareJoin.CrowdLeft`, with `HueLast` in place of `HueLeft`. -/
structure CrowdLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (J N s T t : ℕ) : Prop where
  many : 3 ≤ (palette w.1.col).card
  two : TwoPending r α c t
  home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β
  call : ∃ g, SevenLooseCut.Called r α c t g
  kind : HueLast r α c t ∨ (EightLeft r α c l l' s T ∧
    ∀ τ, r.EpochsBetween (SevenLastManyEightRest.restEpochs J N) τ T → ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ)

/-- It is part of `CrowdLeft`. -/
theorem CrowdLast.crowd (h : CrowdLast r α c b b' l l' J N s T t) : CrowdLeft r α c b b' l l' J N s T t := ⟨h.many, h.two, h.home, h.call, h.kind.imp HueLast.hue id⟩

/-- **From a rest, every even `n ≥ 8`, three or more colours**: at the first last step both leaders are on their base columns with their targets, two followers have old targets, and a follower is called.  Then the start is over in
time, or `HueLast`, or `EightLeft`: the part of `HueLeft` with C1 needs eight robots, and it has all that `EightLeft` asks. -/
theorem over_or_hueLast (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (many : 3 ≤ (palette w.1.col).card)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ HueLast r α c t ∨ EightLeft r α c l l' s T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D n8 hF hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  unfold statesEpochs SevenLastManyEightRest.restEpochs SevenLastAloneAfter.darkEpochs at hE
  -- the number of epochs is large, and Lean must not compute it
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  rw [Nat.add_assoc] at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  obtain ⟨s₁, s1, -, -, t', t0, tT, hL, first₁, -, h⟩ := (left T₁ (epochs_earlier h1 hE₁)).resolve_left fun ⟨u, hu, h⟩ => hO ⟨u, hu.trans T1, h⟩
  obtain rfl : t' = t := first_same st St first (not_lt.1 fun h5 => h4 t' t0 h5 hL) hL fun v h5 h6 => first₁ v (s1.trans (h1.trans h5)) h6
  have tT' : t' ≤ T := tT.trans T1
  rcases h with h | ⟨β, p, hp, h⟩ | ⟨-, JK, g, a, X, i, j, cg, -, -, -, -, -, V, Q, -, -, h⟩
  · exact (h (call.imp fun g hg => ⟨hg, fun β p hp => (home β p hp).1⟩)).elim
  · exact (h (home β p hp).2).elim
  have JK' := fun v h5 h6 => JK v (s1.trans h5) h6
  have first₀ := fun v h5 h6 => first₁ v (s1.trans h5) h6
  have hE₃ : r.EpochsBetween (N + 2 + 1) t' T := epochs_earlier tT (epochs_fewer hE₂ (by omega))
  have hE₄ : r.EpochsBetween (J + N + 6) t' T := epochs_earlier tT (epochs_fewer hE₂ (by omega))
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE₃ t0 still JK' first₀
  obtain ⟨ν, S⟩ := side_of O.symm n8 hH.symm hN hE₃ t0 still (fun v h1 h2 => ⟨(JK' v h1 h2).1.symm, (JK' v h1 h2).2.symm⟩) first₀
  have R : Root r α c b b' e l l' ν ν' s₀ t' T := ⟨O, n8, tT', t0, still, S, S', fun v h1 h2 => (JK' v h1 h2).1, (JK' t' t0 le_rfl).2.loose.sink⟩
  by_cases c1 : C1 r α c X t'
  · have n9 : w.1.n < 10 := not_le.1 fun n10 => SevenLastManyHuesSmall.no_c1_of_ten O n10 hH hN t0 still JK' first₀ V hE₃ c1
    have ev := D.even
    have three : ∀ f f', ∃ i, i ≠ f ∧ i ≠ f' ∧ Inner w.1.n (plc r α c t' i).1 ∧ tgt r α c t' i ≠ plc r α c t' i := by
      rcases h with ⟨-, three, -⟩ | ⟨rfl, one, -⟩
      · exact three
      intro f f'
      have lead : ∃ β p, Leads (plc r α c t') β p ∧ w.1.col p = w.1.col g := by
        by_contra no
        push Not at no
        exact SevenLastTrueLeft.no_call R.team D n8 (fun β p hp => (home β p hp).1) cg V no
      have h3 := (R.three_hues many cg V one lead).2.1
      obtain ⟨i, hi, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card ((Finset.card_le_two (a := f) (b := f')).trans_lt h3)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact ⟨i, hn.1, hn.2, (mem_foreign.1 hi).1, off_old cg.1.foll V (R.foreign_off cg V one hi)⟩
    refine .inr (.inr ⟨by rw [Nat.odd_iff] at ev; omega, t', st, tT', St, first, home, g, a, X, cg, V, Q, c1, three, s₀, h1, still, fun β hβ f hf k hk hkf x y h5 h6 h7 cf => ?_⟩)
    rcases only_bases D.even (D.lead t').1 (D.lead' t').1 D.ne hβ with rfl | rfl
    · exact order_of_calls D S hf hk hkf h5 h6 h7 cf
    · exact order_of_calls D S' hf hk hkf h5 h6 h7 cf
  · rcases h with ⟨h, -⟩ | ⟨rfl, one, far⟩
    · exact (c1 h).elim
    · exact .inr (.inl ⟨g, X, cg, V, one, far, R.last_rank hH hN hJ home many cg V one far c1 hE₄⟩)

/-- **`SevenLastBareJoin.over_or_crowd` again, with the smaller residual**: over in time, or `CrowdLast`. -/
theorem over_or_crowdLast (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (two : TwoPending r α c t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ CrowdLast r α c b b' l l' J N s T t := by
  rcases SevenLastBareJoin.over_or_crowd D n8 hF hH hN hJ K st St first two home call hE with h | C
  · exact .inl h
  rcases over_or_never_ready D n8 hF hH hN hJ K hE with h | ⟨calm, -⟩
  · exact .inl h
  exact (over_or_hueLast D n8 hF hH hN hJ K st St first C.many home call hE).imp_right fun h => ⟨C.many, two, home, call, h.imp_right fun h => ⟨h, calm⟩⟩

/-- **Four or more colours: only `EightLeft` is left of case C**, so eight robots. -/
theorem CrowdLast.eight (h : CrowdLast r α c b b' l l' J N s T t) (four : 4 ≤ (palette w.1.col).card) : EightLeft r α c l l' s T :=
  h.kind.elim (fun h => absurd h.three (by omega)) And.left

/-- **Four or more colours and ten or more robots: case C is closed.**  A first last step of this kind after a rest ends the start in time. -/
theorem over_of_four (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (four : 4 ≤ (palette w.1.col).card)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N) s T) :
    ∃ u ≤ T, Over r α c u :=
  (over_or_hueLast D (by omega) hF hH hN hJ K st St first (by omega) home call hE).resolve_right fun h =>
    h.elim (fun h => absurd h.three (by omega)) fun h => absurd h.1 (by omega)

/-- `SevenLastBareJoin.HuesLeft` with `CrowdLast` in place of `CrowdLeft`. -/
def HuesLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (J N s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ (StopLeft r α c e b b' l l' s₀ t ∨ CrowdLast r α c b b' l l' J N s T t)

/-- **From a rest, every even `n ≥ 8`, any palette**: over in time, or `HuesLast` at the first last step. -/
theorem over_or_huesLast (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ HuesLast r α c e b b' l l' J N s T := by
  rcases SevenLastBareJoin.over_or_huesLeft D n8 hF hH hN hJ K hE with h | ⟨s₀, t, tT, S, h | C⟩
  · exact .inl h
  · exact .inr ⟨s₀, t, tT, S, .inl h⟩
  have crowd := over_or_crowdLast (t := t) (T := T) D n8 hF hH hN hJ K S.late S.step (fun v h1 h2 => S.first v (S.root.trans h1) h2) C.two C.home C.call
  unfold bareEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize SevenLastJoined.joinedEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE
  generalize statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N = L₂ at hE crowd
  generalize SevenLastHomeRest.restEpochs J N (SevenStartEnds.size δ w.1) = L₃ at hE
  exact (crowd (epochs_fewer hE (by omega))).imp_right fun h => ⟨s₀, t, tT, S, .inr h⟩

end runs

end SevenLastHueLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
