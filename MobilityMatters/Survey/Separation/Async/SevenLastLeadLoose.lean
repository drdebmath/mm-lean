module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeadHues

@[expose] public section

/-!
# Even teams, two colours: `LeadLoose` is over in time for `n ≥ 10`, and what is left for `n = 8`

Hub task 7934, after 7912 (`SevenLastLeadHues.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **`LeadLoose` is closed for every even `n ≥ 10`; for `n = 8` it is open, with a smaller residual.**

`SevenLastLeadHues.LeadLoose` is a state at the first last step `t` after a rest at `s₀`: both leaders are on their base columns with their targets, a leader makes the last step from a final view of the level `X`, the leaders have
different colours, and for no colour `a` is it true that all followers of the colour `a` are in `offRows` (target more than `1/4` off the row) and all others are on their rows.

## Results

1. **The split** (`split`): in a `LeadLoose` state each half has a follower outside `offRows`, and one of two kinds holds.  (A) `Firsts`: every resting follower exactly on its row and outside `offRows` is `SevenLastPending.First`.  (B) `Sinks`:
   all followers of a leader's colour `a` are in `offRows`, and some follower of the other colour is off its row.
2. **(A) cannot occur for `n ≥ 10`** (`Firsts.none`), at a time `t` as in `Scene`.
3. **(B) with `a` of rank `2` cannot occur**, every even `n ≥ 8` (`Field.no_two`).
4. **(B) with `a` of rank `1`**: over in time for every even `n ≥ 10`, and for `n = 8` except for `Narrow` (`Field.dim`, `Field.hush`, `Field.left`, `Field.wide`).
5. So **`LeadLoose` ends the start in time for `n ≥ 10`** (`over_of_leadLoose`), and `start_or_astray` is `start_or_bareLoose` without the disjunct `LeadLoose`.
6. **The smaller residual** `LeadEight`, a condition on one state: `n = 8`, and (A) or `Narrow`; part of `LeadLoose` (`LeadEight.loose`).  Reductions `over_or_leadEight`, `over_or_bareEight`, `start_or_bareEight`.  A state of kind (B) at such a
   `t` is not over at `t` (`Field.not_over`), so the reduction does not only take out states that are over already.  It is not claimed that such a state occurs.

## Why

**(A).**  Each half has at least four followers (`half_four`), so there are at least eight.  Each is of one of three sorts.
* Off its row: then it is the closest one of its colour to a base whose leader is seen in this colour (`off_gap`); at most one for each base.
* On its row and at rest: then it is `First`; at most one for each base.
* On its row and pending: at most two in each half, and if two, both have rank `1` and no follower of the half is under its row (`two_pend`, from `pair`).
So all these bounds are sharp.  The one that is off its row for the base `b'` is then in the other half and has rank `2`; the same for `b`; so the two have one colour, and each would have to be closer to the base of the other half than the
other one, which is false.

**(B), general.**  A follower of the other colour is on its row or under it, and if under it, it is the closest one of its half among those of its colour (`Field.under`), since each half has one of them.

**(B), rank `2`.**  In a half with a follower `g` of the colour `a`, `g` is the nearest one, all others were never called, and they are on `X - 3/2` (`Field.data`).  If both halves have one, no follower of the other colour is off its row.  If only the
half of `b'` has one, the call of `g` shows that `l` is not above `X - 3/2`, a second pending follower of the half of `b` (`TwoPending`) and `stop_apart` bring `l` under it, and the final view leaves only `X - 5/2` for `l`; but then only the nearest
follower of that half was called, and no such call leads `l` there (`Field.lone`).

**(B), rank `1`.**  All followers of the other colour rest (`Field.quiet`).  Let `p` be the leader of the colour `a`.
* If those of the other colour in the half of `p` are on their rows, the state `SevenLastLeadHues.Dim` holds after the last step, and `Dim.ends` applies (`Field.up`, `Field.dim`).
* Else one of them, `g`, is under its row.  If its half has a second one, `j`, it is on its row, so `g` and `j` have different heights for one colour.  If the other half has two, the leader of this colour never sees `g` or `j` as the closest one, so no
  follower that looks while the leaders are at home moves (`Band.frozen`), only the leader `p` can have a good view (`Hush.bright`), and `SevenLastAloneAfter.dark_over` applies to the other leader (`Hush.ends`).
* Each half has at most two followers of the colour `a` (`Field.few`), so for `n ≥ 10` each half has two of the other colour (`Field.wide`).

## Status table

*Flow* is `F : Flow` of `SevenLastHomeInside.lean`, one half from the rest `s₀` to `t`, in numbers.  *Scene* is `Z : SevenLastLeadThin.Scene`: the run is open up to `T`, `n ≥ 8`, two colours, both `Side`s from the rest `s₀` to `t ≤ T`,
leaders `Indoors`.  *Duo* is `D : Duo`: an admitted run, `n ≥ 5` even, a pair of bases with their leaders; *Open* is `O : Opn`: *Duo*, a frame at the start, and the start is not over up to `T`.  *Bounds*: `hF` (frame), `hH : Low`,
`hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `hJ : H + 8 κ + 10 ≤ J δ/α`, `κ` the number of colours; *Bounds-*: the same without `hF`.  *Two colours*: `card`.  *Stop*: `S : Stop`, `t` is the first last step after the rest at `s₀`.  *Team* is `tm : Team`
at `t`.  *At home*: the leaders are on their base columns at `t`; *Home*: with their targets.  *Final*: a leader has a final view of the level `X`, seeing itself in some colour.  *Present*: the colour of each leader occurs among the followers.
*Field* is `W : Field`: *Scene*, no target of a follower above its place (`sink`), `TwoPending`, *Home*, the conclusion of `stop_apart` (`ap`), *Final*, the colour `a` in the palette, all its followers in `offRows` (`off`) and at least one (`some`),
and a follower of another colour in each half (`hm`, `hm'`).  *Rank `x`*: `ra`, the colour `a` has rank `x`.  *Part*: `part`, some follower of another colour than `a` is off its row.  *Hues*: `cl`, `cl'`: `l'` has the colour `a` and `l` has not
(in `Field.hush`: `l` has it and `l'` has not).  *Band* is `M : Band`: rank `1` for `a`, `2` for the others, `l` of the colour `a`, `l'` not, `g ≠ j` in the half of `b` and `u ≠ v` in the one of `b'`, all four not of the colour `a`, and `k` of the
colour `a`.

| Statement | Hypotheses | Status |
|---|---|---|
| `pair` | *Flow*, `three` (a third follower), `nn` (the leader has no target outside), `M = 2`, `s₀ ≤ t`, `i`, `j` of the half, `i` nearer, `yi`, `yj` (on their rows under `L`), `pi`, `pj` (pending) | PROVED, numbers |
| `all_under` | *Flow*, `M = 2`, `s₀ ≤ t`, `k` of the half, not the nearest one, of rank `2`, `yk` (on its row or lower), `pk` (pending), `low` (the half is at `L - 5/4` or lower), `floor` (the nearest one is at most `1/4` under its row) | PROVED, numbers |
| `off_gap` | *Team*, *Final* (any colour), `i` a follower off its row | PROVED, one state |
| `half_four` | *Team*, `n` even, `n ≥ 10`, a base | PROVED, one state |
| **`split`** | `L : LeadLoose`, *Team* | PROVED, one state |
| `nown`, `closer`, `at_t`, `sent` | *Scene*; followers of the named halves; `sent`: a follower with an old target | PROVED |
| `gap_below`, `off_gap_eq` | none | PROVED |
| `two_pend` | *Scene*, `i ≠ j` of the half of `b'`, on their rows (`gi`, `gj`), with old targets (`oi`, `oj`) | PROVED |
| **`Firsts.none`** | `Firsts`, *Scene*, `n ≥ 10`, `Viewed` | PROVED: impossible |
| `Field.symm`, `.tm`, `.near`, `.deep`, `.dips`, `.same`, `.under`, `.one_off`, `.all`, `.spot`, `.lead` | *Field*; `near`: a follower; `deep`: one of the colour `a`; `same`: two colours of the palette other than `a`; `under`, `one_off`: followers of one half and of another colour than `a` | PROVED |
| `Field.below2`, `.data`, `.lone` | *Field*, *Rank 2*; `data`: `g` of the half of `b'` and of the colour `a`; `lone`: `data` (the conclusion of `Field.data` for the others of the half), `old` (the nearest one is pending) | PROVED |
| **`Field.no_two`** | *Field*, *Rank 2*, *Part*, `g` of the half of `b'` and of the colour `a` | PROVED: impossible |
| `Band.gap2`, `.same`; `Band.closer` | *Band*, colours other than `a`; `closer`: *Duo*, *Team*, a follower of each half | PROVED |
| `Band.frozen` | *Band*, *Duo*, *Team*, *At home*, `Hush`, `i` a follower, `hT : Turn` of `i` | PROVED, one look |
| `Hush.no_home`; `Hush.bright` | `Hush`, *Duo*, *Band*; `bright`: a leader with a good view | PROVED |
| `Hush.next` | `Hush`, *Open*, *Band*, `t ≤ T` | PROVED, one event |
| **`Hush.ends`** | `Hush` at `s`, *Open*, *Band*, *Two colours*, *Bounds-*, `darkEpochs J N` epochs from `s` to `T` | PROVED: the start cannot stay open |
| `Field.below1`, `.quiet`, `.floor`, `.low`, `.few` | *Field*, *Rank 1*; `quiet`: `k` of the half of `b'`, not of the colour `a`; `floor`: `g` of the half of `b'`, of the colour `a`; `low`: a follower | PROVED |
| `Field.flat` | *Field*, *Part*, a follower of the colour `a` | PROVED, one state |
| **`Field.hush`** | *Field*, *Rank 1*, *Bounds-*, *Hues*, `g ≠ j` of the half of `b` and `u ≠ v` of the one of `b'`, none of the colour `a`, `low` (`g` is under its row), `darkEpochs J N` epochs from `t` to `T` | PROVED: the start cannot stay open |
| `Field.up` | *Field*, *Rank 1*, *Part*, `St : LeadStep`, *Hues*, `row'` (the followers of another colour in the half of `b'` are on `X - 5/2`) | PROVED |
| **`Field.dim`** | as `Field.up`, *Bounds-*, `1 + darkEpochs J N` epochs from `t` to `T` | PROVED: the start cannot stay open |
| `Field.left` | *Field*, *Rank 1*, *Part*, `St : LeadStep`, *Bounds-*, *Hues*, `1 + darkEpochs J N` epochs from `t` to `T` | PROVED |
| `Field.wide` | *Field*, *Rank 1*, `n ≥ 10` | PROVED |
| `Field.not_over` | *Field* | PROVED |
| `LeadEight.loose`; `BareEight.loose`; `BareEight.astray` | `LeadEight`; `BareEight`; `BareEight` and `n ≥ 10` | PROVED: containments |
| **`over_or_leadEight`** | *Duo*, `n ≥ 8`, *Bounds*, *Two colours*, *Stop*, `two : TwoPending`, *Home*, `St : LeadStep`, `L : LeadLoose`, *Present*, `twoEpochs J N` epochs from `t` to `T` | PROVED, over time; `LeadEight` is OPEN |
| **`over_of_leadLoose`** | the same with `n ≥ 10` | PROVED, over time |
| **`over_or_bareEight`**, **`start_or_bareEight`** | *Duo*, `n ≥ 8`, *Bounds*, *Two colours*; `K : RestRooted` at `s`, or `W` (no leader outside at time `0`); `eightEpochs` epochs | PROVED, over time; `BareEight` is OPEN |
| **`start_or_astray`** | *Duo*, `n ≥ 10`, *Bounds*, *Two colours*, `W`, `eightEpochs` epochs from `0` to `T` | PROVED, over time; `BareAstray` is OPEN |
| `Viewed`, `Firsts`, `Sinks`, `Field`, `Band`, `Hush`, `Narrow`, `LeadEight`, `BareAstray`, `BareEight`, `eightEpochs` | | DEFINED |

All of this is proof; no computer search was used.  `Field.lone`, `Field.up`, `Field.dim` and `Field.not_over` follow `SevenLastLeadFew.Two.called`, `SevenLastLeadOne.One.high` with `SevenLastLeadHues.lead_up`, `one_ends` and `Parted.not_over`, which ask
that all followers of the other colour are on their rows; `Hush` follows `SevenLastLeadHues.Sunk`.

**Not covered here.**

* **`LeadEight`: `n = 8`**, two colours, leaders of different colours.  Kind (A), `Firsts`: the count above does not exclude it.  Kind (B), `Narrow`: rank `1` sinks, a follower of the other colour is under its row in the half of the leader of the colour
  that sinks, and one half has only one follower of the other colour.
* Whether `LeadHues` and `Parted` hold together in a state that a run reaches at such a `t`, and whether `LeadEight`, or kind (B) with rank `1`, occurs, is not known.
* **`BareAstray`**: `Astray` with `HomeSmall`, so **`OutFar` and `InLess`**, as `SevenLastBareJoin.lean` leaves them, for every even `n ≥ 8`.
* **`LeadBad` with three or more colours**, and **`WithinBad`** (kind (W), three or more colours): nothing new is proved.
* A start that is not `RestRooted`; a start with a leader outside; what a run does after a case that is left.
* The numbers of epochs are sums, not claimed to be sharp.
* `n = 4` and `n = 6`; odd teams; what comes after the start is over (`Over` is not separation).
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

namespace SevenLastLeadLoose

open SevenSpan (plc tgt)
open SevenMixed (Duo Turn Snd)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink)
open SevenLooseHalt (inner_of ne_of)
open SevenHaltSix (lev_ne only_one)
open SevenLooseHalves (folls mem_folls)
open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastPending (Present TwoHues)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyStates (Side side_of pending_call)
open SevenLastManyLeader (Sent levels)
open SevenLastTrueLeft (home_down unsent)
open SevenLastJoined (Stop TwoPending LeadStep Astray)
open SevenLastLeadRest (stop_apart)
open SevenLastLeadBad (lead_spot)
open SevenLastLeadFew (twoEpochs)
open SevenLastLeadHues (row_below rank_other no_homeX Parted LeadLoose BareLoose looseEpochs)
open SevenOver (HomeX WaitX)
open SevenLastAloneAfter (Dark darkEpochs)
open SevenLastManyAfter (mix_up mix_dn mix_up' mix_dn')

/-! ## 1. One half in numbers -/

section numbers

open SevenLastHomeInside (Flow Cal)
open SevenLastManyStates (sank wrong_one)
open SevenLastManyLeader (top_of)
open SevenLastManyHuesSmall (no_nearer)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν i j k : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ} {L : ℝ}

/-- **Two pending followers `i`, `j` of one half, both exactly on their rows under `L`**, `i` nearer than `j`: `i` is the nearest one, both have rank `1`, and all others of the half are on their rows or over them. -/
theorem pair (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P' w) (hM : M = 2) (st : s₀ ≤ t)
    (hi : i ∈ H) (hj : j ∈ H) (ij : κ i < κ j) (yi : y t i = L - ρ i) (yj : y t j = L - ρ j) (pi : z t i < y t i) (pj : z t j < y t j) :
    i = ν ∧ ρ i = 3 / 2 ∧ ρ j = 3 / 2 ∧ ∀ u ∈ H, u ≠ i → u ≠ j → L - ρ u ≤ y t u := by
  obtain ⟨q₀, W⟩ := wrong_one F three nn
  obtain ⟨x, x1, x2, hc, zi⟩ := F.last hi st le_rfl pi
  obtain ⟨x', x1', x2', hc', zj⟩ := F.last hj st le_rfl pj
  have jν : j ≠ ν := fun h => by
    by_cases h' : i = ν
    · rw [h, h'] at ij; exact lt_irrefl _ ij
    · rw [h] at ij; exact lt_asymm ij (F.min i hi h')
  obtain ⟨Y, m, m1, m2, -, -, oth, near, -, land⟩ := id hc'
  have m3 : (m : ℝ) ≤ 2 := by rw [hM] at m2; exact_mod_cast m2
  have nν := near ν F.mem (F.min j hj jν)
  have hY : L ≤ Y := by
    have h1 := near i hi ij
    have h2 := F.anti hi x1' x2'.le le_rfl
    linarith
  have jq : j = q₀ := by
    by_contra h
    have := W j hj jν h x' x1' x2' (by rw [zj (x' + 1) (by omega) (by omega)]; exact hc')
    rw [zj (x' + 1) (by omega) (by omega)] at this
    linarith
  have right : ∀ u ∈ H, u ≠ ν → u ≠ j → ∀ xu, s₀ ≤ xu → xu < t → Cal H ρ κ M C S u (y xu) (P xu) (v xu) (z (xu + 1) u) → L - ρ u ≤ z (xu + 1) u := fun u hu uν uj xu a1 a2 hcu => by
    by_contra h
    have h1 := W u hu uν (jq ▸ uj) xu a1 a2 hcu
    obtain ⟨Yu, k', -, -, -, -, -, nearu, -, -⟩ := id hcu
    have h2 := nearu ν F.mem (F.min u hu uν)
    rcases Nat.lt_or_ge x' xu with h3 | h3
    · rcases lt_trichotomy (κ u) (κ j) with h4 | h4 | h4
      · exact no_nearer F hj hu h4 x1' hc' h3.le a2.le hcu
      · exact uj (F.fan.key u hu j hj h4)
      · have h5 := nearu j hj h4
        have h6 := F.anti hj a1 a2.le le_rfl
        linarith
    · have := F.anti F.mem a1 h3 x2'.le
      linarith
  have iν : i = ν := by
    by_contra h
    have h1 := zi (x + 1) (by omega) (by omega)
    have := right i hi h (fun h => by rw [h] at ij; exact lt_irrefl _ ij) x x1 x2 (by rw [h1]; exact hc)
    rw [h1] at this; linarith
  have rk2 : ∀ g ∈ H, ρ g < 5 / 2 → ρ g = 3 / 2 := fun g hg h => by
    have h1 := F.sg.rk1 g hg
    have h2 := F.sg.row g hg
    have h3 : rnk g < 2 := by
      have : (rnk g : ℝ) < 2 := by linarith
      exact_mod_cast this
    have h4 : rnk g = 1 := by omega
    rw [h2, h4]; norm_num
  have r5 : ρ ν ≤ 5 / 2 := by
    have h2 := F.sg.row ν F.mem
    have h3 : (rnk ν : ℝ) ≤ 2 := by exact_mod_cast hM ▸ F.sg.rkM ν F.mem
    linarith
  have top := top_of F hM three hj jν x1' x2' hc' nν r5 oth
  refine ⟨iν, rk2 i hi (by rw [← iν] at top; linarith), rk2 j hj (by linarith), fun u hu ui uj => ?_⟩
  by_contra h
  have h1 : L - ρ u ≤ y x' u := by
    have := (F.sg.nums hu).2.2.2
    rcases oth u hu uj with h1 | h1 <;> linarith
  obtain ⟨xu, a1, a2, hcu, le⟩ := sank F hu x1' x2'.le le_rfl (by linarith)
  have := right u hu (iν ▸ ui) uj xu a1 a2 hcu
  linarith

/-- **A pending follower `k` of rank `2` that is not the nearest one**, on its row under `L` or lower: all others of the half are under their rows. -/
theorem all_under (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hM : M = 2) (st : s₀ ≤ t) (hk : k ∈ H) (kν : k ≠ ν) (rk' : ρ k = 5 / 2) (yk : y t k ≤ L - 5 / 2) (pk : z t k < y t k)
    (low : ∀ j ∈ H, y t j ≤ L - 5 / 4) (floor : L - ρ ν - 1 / 4 ≤ y t ν) : ∀ j ∈ H, j ≠ k → y t j < L - ρ j := by
  obtain ⟨x, x1, x2, hc, -⟩ := F.last hk st le_rfl pk
  obtain ⟨Y, m, m1, m2, -, -, oth, near, -, land⟩ := id hc
  have m3 : (m : ℝ) ≤ 2 := by rw [hM] at m2; exact_mod_cast m2
  have nν := near ν F.mem (F.min k hk kν)
  have aν := F.anti F.mem x1 x2.le le_rfl
  have hY : Y < L := by linarith
  intro j hj jk
  have aj := F.anti hj x1 x2.le le_rfl
  rcases oth j hj jk with h | h
  swap
  · linarith
  exfalso
  have rj := (F.sg.nums hj).2.2.2
  have kj : κ k < κ j := by
    rcases lt_trichotomy (κ k) (κ j) with h1 | h1 | h1
    · exact h1
    · exact absurd (F.fan.key k hk j hj h1).symm jk
    · have := near j hj h1; linarith
  obtain ⟨x', a1, a2, hc', -⟩ := sank F hj x1 x2.le le_rfl (by linarith [low j hj])
  rcases Nat.lt_or_ge x x' with h1 | h1
  · obtain ⟨Y', _, -, -, -, -, -, near', -⟩ := hc'
    have b1 := near' k hk kj
    have b2 := near' ν F.mem (F.min j hj fun h' => by rw [h'] at kj; exact lt_asymm kj (F.min k hk kν))
    have b3 := F.anti hk a1 a2.le le_rfl
    have b4 := F.anti F.mem x1 h1.le a2.le
    linarith
  · exact no_nearer F hj hk kj a1 hc' h1 x2.le hc

end numbers

/-! ## 2. A final view, one configuration -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β X : ℝ} {p i : Fin n} {d : Fin m}

/-- Who is off its row in a final view is the closest one of its colour to a base whose leader is seen in this colour: under its row in its own half, over it in the other one. -/
theorem off_gap (tm : Team x col e) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p d) X) (hi : Inner n (x i).1) (h0 : gap col x X i ≠ 0) :
    ∃ γ q, Leads x γ q ∧ (if q = p then d else col q) = col i ∧ (∀ k, Inner n (x k).1 → col k = col i → |(x i).1 - γ| ≤ |(x k).1 - γ|) ∧
      ((gap col x X i < 0 ∧ Own γ (x i).1) ∨ (0 < gap col x X i ∧ ¬ Own γ (x i).1)) := by
  obtain ⟨γ, q, hq, h1, h2, h3⟩ := final_off hI hi (ne_of tm hi.foll hp) (lev_ne h0)
  rw [← sub_neg, ← sub_pos (b := X), lev_gap] at h3
  exact ⟨γ, q, hq, h1, fun k hk hc => h2 k (ne_of tm hk.foll hp) hk hc, h3⟩

/-- For even `n ≥ 10` each half has four followers. -/
theorem half_four (h : Team x col e) (ho : ¬ Odd n) (hn : 10 ≤ n) (hb : Base n b) : 4 ≤ (halfOf x b).card := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hr : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∃ g : Fin 4 → ℕ, Function.Injective g ∧ ∀ j, g j < n ∧ ¬ Base n ((g j : ℝ) - half n) ∧ Own b ((g j : ℝ) - half n) := by
    rcases (base_even ho).1 hb with rfl | rfl
    · refine ⟨fun j => n - 5 + j, fun j j' h1 => Fin.ext (by simp only at h1; omega), fun j => ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = n - 5 + (j : ℕ) := ⟨_, rfl⟩
      have hj := j.isLt
      have a1 : n ≤ y + 5 := by omega
      have a2 : y + 2 ≤ n := by omega
      have a1 : (n : ℝ) ≤ y + 5 := by exact_mod_cast a1
      have a2 : (y : ℝ) + 2 ≤ n := by exact_mod_cast a2
      simp only [← hy]
      refine ⟨by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith
      · unfold Own; rw [hh]; exact mul_nonneg (by linarith) (by linarith)
    · refine ⟨fun j => 1 + j, fun j j' h1 => Fin.ext (by simp only at h1; omega), fun j => ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = 1 + (j : ℕ) := ⟨_, rfl⟩
      have hj := j.isLt
      have a1 : 1 ≤ y := by omega
      have a2 : y ≤ 4 := by omega
      have a1 : (1 : ℝ) ≤ y := by exact_mod_cast a1
      have a2 : (y : ℝ) ≤ 4 := by exact_mod_cast a2
      simp only [← hy]
      refine ⟨by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith
      · unfold Own; rw [hh]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  obtain ⟨g, hg, hi⟩ := key
  choose f hf ef using fun j => h.foll_at (hi j).1 (hi j).2.1
  have inj : Function.Injective f := fun j j' h1 => hg (by
    have := (ef j).symm.trans ((congrArg (fun y => (x y).1) h1).trans (ef j'))
    exact_mod_cast (by linarith : (g j : ℝ) = g j'))
  have := Finset.card_le_card (show Finset.univ.image f ⊆ halfOf x b from fun y hy => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact mem_half.2 ⟨hf j, by rw [ef j]; exact (hi j).2.2⟩)
  rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at this

end static

/-! ## 3. The two kinds of `LeadLoose` -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g h i j k p q u v ν ν' : Fin w.1.n} {s₀ s t T N J : ℕ} {H X R : ℝ} {a d : Fin w.1.m}

/-- A leader has at `t` a final view of the level `X`, seeing itself in some colour of the palette. -/
def Viewed (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop :=
  ∃ β p d, Leads (plc r α c t) β p ∧ d ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X

/-- **Kind (A)**, one configuration: every follower at rest exactly on its row under `X` is `First` beside `offRows`. -/
def Firsts (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop :=
  ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 → SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k

/-- **Kind (B)**, one configuration: all followers of the colour `a`, the one of a leader, are in `offRows`; those outside have one colour; some follower of another colour than `a` is off its row; and some target is `3/4` or more
under its row. -/
structure Sinks (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (l l' : Fin w.1.n) (a : Fin w.1.m) (t : ℕ) : Prop where
  ld : a = w.1.col l ∨ a = w.1.col l'
  off : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → i ∈ offRows r α c X t
  hue : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)
  part : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ gap w.1.col (plc r α c t) X i ≠ 0
  low : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)

/-- **The split of `LeadLoose` into the kinds (A) and (B)**, under the level of a final view; in each half some follower is outside `offRows`. -/
theorem split (L : LeadLoose r α c b b' l l' t) (tm : Team (plc r α c t) w.1.col e) : ∃ X, Viewed r α c X t ∧ (∃ k ∈ halfOf (plc r α c t) b, k ∉ offRows r α c X t) ∧
    (∃ k ∈ halfOf (plc r α c t) b', k ∉ offRows r α c X t) ∧ (Firsts r α c X t ∨ ∃ a, Sinks r α c X l l' a t) := by
  obtain ⟨⟨⟨-, X, hv, -, hm, hm', kind, -⟩, hne⟩, no⟩ := L
  refine ⟨X, hv, hm, hm', kind.imp (fun h => h.2) fun ⟨hue, low⟩ => ?_⟩
  obtain ⟨k, hk, kM⟩ := hm
  have hk := inner_of tm (mem_half.1 hk).1
  obtain ⟨a, ld, ak⟩ : ∃ a, (a = w.1.col l ∨ a = w.1.col l') ∧ a ≠ w.1.col k := by
    by_cases h : w.1.col l = w.1.col k
    · exact ⟨_, .inr rfl, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨_, .inl rfl, h⟩
  have off : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → i ∈ offRows r α c X t := fun i hi hc => by_contra fun h =>
    hue ⟨i, k, ⟨h, hi⟩, ⟨kM, hk⟩, by rw [hc]; exact ak⟩
  refine ⟨a, ld, off, hue, by_contra fun h => ?_, low⟩
  push Not at h
  exact no X hv a (by rcases ld with rfl | rfl <;> exact mem_palette _ _) ⟨h, off⟩

/-- **What is known at the last step `t`**, for the level `X` of a final view of `p`, if the followers of the colour `a` are all in `offRows` and each half has a follower of another colour.  `ap` is what a `Stop` gives. -/
structure Field (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' ν ν' : Fin w.1.n) (s₀ t T : ℕ) (X β : ℝ) (p : Fin w.1.n) (d a : Fin w.1.m) : Prop where
  Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T
  sink : AllSink r α c t
  two : TwoPending r α c t
  home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β
  ap : ∀ R, (∀ i, Inner w.1.n (plc r α c t i).1 → R + 5 / 4 ≤ (plc r α c t i).2 + below w.1.col i) → ∀ β p f k, Leads (plc r α c t) β p → f ∈ halfOf (plc r α c t) β → tgt r α c t f ≠ plc r α c t f →
    k ∈ halfOf (plc r α c t) β → k ≠ f → (plc r α c t k).2 = R → (plc r α c t p).2 < R ∨ R + 3 / 4 < (plc r α c t p).2
  hp : Leads (plc r α c t) β p
  hd : d ∈ palette w.1.col
  hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X
  am : a ∈ palette w.1.col
  off : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → i ∈ offRows r α c X t
  some : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i = a
  hm : ∃ k ∈ halfOf (plc r α c s₀) b, w.1.col k ≠ a
  hm' : ∃ k ∈ halfOf (plc r α c s₀) b', w.1.col k ≠ a

/-- In one half: no follower of it is in the other one. -/
theorem nown (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (hk : k ∈ halfOf (plc r α c s₀) b) : ¬ Own b' (plc r α c t k).1 := fun h =>
  Z.opn.duo.ne (own_unique (Z.opn.duo.lead t).1 (Z.opn.duo.lead' t).1 ((Z.team Z.late le_rfl).onCol (Z.inner hk t).foll) (Z.own hk) h)

/-- The followers of the half of `b'` are closer to `b'` than those of the other half. -/
theorem closer (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (hj : j ∈ halfOf (plc r α c s₀) b') (hk : k ∈ halfOf (plc r α c s₀) b) : |(plc r α c t j).1 - b'| < |(plc r α c t k).1 - b'| :=
  SevenOwnRank.own_closer (Z.team Z.late le_rfl) Z.opn.duo.even (Z.opn.duo.lead' t).1 (Z.inner hj t).foll (Z.inner hk t).foll (Z.own hj) (nown Z hk)

/-- The halves at `s₀` and at `t` are the same. -/
theorem at_t (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) {γ : ℝ} (hk : k ∈ halfOf (plc r α c s₀) γ) : k ∈ halfOf (plc r α c t) γ :=
  mem_half.2 ((same_half (Z.team le_rfl Z.late) (Z.team Z.late le_rfl)).1 hk)

theorem gap_below (x : Fin w.1.n → ℝ × ℝ) : gap w.1.col x X i = (x i).2 + below w.1.col i - X := by
  unfold gap; rw [row_below]; ring

theorem off_gap_eq (x : Fin w.1.n → ℝ × ℝ) : off (palette w.1.col) X (x i, w.1.col i) = gap w.1.col x X i := by unfold off gap rowOf row; ring

/-- A follower with an old target was called. -/
theorem sent (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (hi : Inner w.1.n (plc r α c t i).1) (old : tgt r α c t i ≠ plc r α c t i) : Sent r α c s₀ t i := by
  obtain ⟨x, x1, x2, x3, x4⟩ := pending_call Z.opn.duo Z.late Z.still hi old
  exact ⟨x, x1, x2, x3, by rw [x4]⟩

/-! ## 4. Kind (A): a count -/

/-- **At most two followers of a half are pending exactly on their rows**; if there are two, both have rank `1` and all others of the half are on their rows or over them. -/
theorem two_pend (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (hi : i ∈ halfOf (plc r α c s₀) b') (hj : j ∈ halfOf (plc r α c s₀) b') (ij : i ≠ j)
    (gi : gap w.1.col (plc r α c t) X i = 0) (gj : gap w.1.col (plc r α c t) X j = 0) (oi : tgt r α c t i ≠ plc r α c t i) (oj : tgt r α c t j ≠ plc r α c t j) :
    (i = ν' ∨ j = ν') ∧ rk (palette w.1.col) (w.1.col i) = 1 ∧ ∀ u ∈ halfOf (plc r α c s₀) b', u ≠ i → u ≠ j → 0 ≤ gap w.1.col (plc r α c t) X u := by
  have F := Z.side'.flow
  have D := Z.opn.duo
  have pend : ∀ {k}, k ∈ halfOf (plc r α c s₀) b' → tgt r α c t k ≠ plc r α c t k → (tgt r α c t k).2 < (plc r α c t k).2 := fun hk ho =>
    lt_of_le_of_ne (F.sink t Z.late le_rfl _ hk) (SevenLastManyTrue.height_ne D (Z.inner hk t) ho)
  have yy : ∀ {k}, gap w.1.col (plc r α c t) X k = 0 → (plc r α c t k).2 = X - below w.1.col k := fun h => by rw [gap_below] at h; linarith
  have r1 : ∀ {k}, below w.1.col k = 3 / 2 → rk (palette w.1.col) (w.1.col k) = 1 := fun {k} h => by
    unfold below at h
    have : (rk (palette w.1.col) (w.1.col k) : ℝ) = 1 := by linarith
    exact_mod_cast this
  rcases lt_trichotomy (far (plc r α c s₀) b' i) (far (plc r α c s₀) b' j) with h | h | h
  · obtain ⟨h1, h2, -, h4⟩ := pair F Z.side'.three Z.side'.nn Z.card Z.late hi hj h (yy gi) (yy gj) (pend hi oi) (pend hj oj)
    exact ⟨.inl h1, r1 h2, fun u hu ui uj => by have := h4 u hu ui uj; rw [gap_below]; linarith⟩
  · exact absurd (F.fan.key i hi j hj h) ij
  · obtain ⟨h1, -, h2, h4⟩ := pair F Z.side'.three Z.side'.nn Z.card Z.late hj hi h (yy gj) (yy gi) (pend hj oj) (pend hi oi)
    exact ⟨.inr h1, r1 h2, fun u hu ui uj => by have := h4 u hu uj ui; rw [gap_below]; linarith⟩

/-- **Kind (A) is impossible for `n ≥ 10`.** -/
theorem Firsts.none (A : Firsts r α c X t) (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (n10 : 10 ≤ w.1.n) (hv : Viewed r α c X t) : False := by
  have D := Z.opn.duo
  have tm := Z.team Z.late le_rfl
  obtain ⟨β, p, d, hp, -, hI⟩ := hv
  have hU : ∀ {k γ}, k ∈ halfOf (plc r α c s₀) γ → Inner w.1.n (plc r α c t k).1 := fun h => Z.inner h t
  -- for a base `γ`: those off their rows, those that are `First`, and those pending on their rows
  set Nf : ℝ → Finset (Fin w.1.n) := fun γ => Finset.univ.filter fun i => Inner w.1.n (plc r α c t i).1 ∧ gap w.1.col (plc r α c t) X i ≠ 0 ∧ ∃ q, Leads (plc r α c t) γ q ∧ (if q = p then d else w.1.col q) = w.1.col i ∧
    (∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col i → |(plc r α c t i).1 - γ| ≤ |(plc r α c t k).1 - γ|) ∧
      ((gap w.1.col (plc r α c t) X i < 0 ∧ Own γ (plc r α c t i).1) ∨ (0 < gap w.1.col (plc r α c t) X i ∧ ¬ Own γ (plc r α c t i).1)) with hNf
  set Ef : ℝ → Finset (Fin w.1.n) := fun γ => Finset.univ.filter fun i => (Inner w.1.n (plc r α c t i).1 ∧ i ∉ offRows r α c X t) ∧ ∃ q, Leads (plc r α c t) γ q ∧ w.1.col q = w.1.col i ∧
    ∀ k, k ∉ offRows r α c X t → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col i → |(plc r α c t i).1 - γ| ≤ |(plc r α c t k).1 - γ| with hEf
  set Pf : ℝ → Finset (Fin w.1.n) := fun γ => (halfOf (plc r α c s₀) γ).filter fun i => gap w.1.col (plc r α c t) X i = 0 ∧ tgt r α c t i ≠ plc r α c t i with hPf
  have cN : ∀ γ, (Nf γ).card ≤ 1 := fun γ => Finset.card_le_one.2 fun i hi j hj => by
    obtain ⟨-, i1, -, q, hq, i2, i3, -⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, j1, -, q', hq', j2, j3, -⟩ := Finset.mem_filter.1 hj
    obtain rfl := tm.lead_one hq hq'
    have hc := i2.symm.trans j2
    exact only_one tm D.even hq.1 i1.foll j1.foll (i3 j j1 hc.symm) (j3 i i1 hc)
  have cE : ∀ γ, (Ef γ).card ≤ 1 := fun γ => Finset.card_le_one.2 fun i hi j hj => by
    obtain ⟨-, ⟨i1, iM⟩, q, hq, i2, i3⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, ⟨j1, jM⟩, q', hq', j2, j3⟩ := Finset.mem_filter.1 hj
    obtain rfl := tm.lead_one hq hq'
    have hc := i2.symm.trans j2
    exact only_one tm D.even hq.1 i1.foll j1.foll (i3 j jM j1.foll hc.symm) (j3 i iM i1.foll hc)
  have cP : ∀ {b b' : ℝ} {l l' ν ν' : Fin w.1.n}, SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T → (Pf b').card ≤ 2 := fun {b b' l l' ν ν'} Z => by
    by_contra h
    obtain ⟨i, hi, j, hj, k, hk, ij, ik, jk⟩ := Finset.two_lt_card.1 (not_le.1 h)
    obtain ⟨hi, i1, i2⟩ := Finset.mem_filter.1 hi
    obtain ⟨hj, j1, j2⟩ := Finset.mem_filter.1 hj
    obtain ⟨hk, k1, k2⟩ := Finset.mem_filter.1 hk
    rcases (two_pend Z hi hj ij i1 j1 i2 j2).1 with rfl | rfl
    · rcases (two_pend Z hj hk jk j1 k1 j2 k2).1 with rfl | rfl
      exacts [ij rfl, ik rfl]
    · rcases (two_pend Z hi hk ik i1 k1 i2 k2).1 with rfl | rfl
      exacts [ij rfl, jk rfl]
  have tm₀ := Z.team le_rfl Z.late
  have disj : Disjoint (halfOf (plc r α c s₀) b) (halfOf (plc r α c s₀) b') := Finset.disjoint_left.2 fun k h h' => nown Z h (Z.own h')
  have cover : halfOf (plc r α c s₀) b ∪ halfOf (plc r α c s₀) b' ⊆ ((Nf b ∪ Nf b') ∪ (Ef b ∪ Ef b')) ∪ (Pf b ∪ Pf b') := fun k hk => by
    have hi : Inner w.1.n (plc r α c t k).1 := (Finset.mem_union.1 hk).elim hU hU
    by_cases h0 : gap w.1.col (plc r α c t) X k = 0
    · by_cases ho : tgt r α c t k = plc r α c t k
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        have kM : k ∉ offRows r α c X t := fun h => by
          have h1 := (mem_off.1 h).2
          have h2 : (plc r α c t k).2 - rowOf w.1.col X k = 0 := h0
          rw [ho, h2, abs_zero] at h1; linarith
        obtain ⟨γ, q, hq, h1, h2⟩ := A k kM hi ho h0
        have h3 : k ∈ Ef γ := Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hi, kM⟩, q, hq, h1, h2⟩
        rcases D.third hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [Finset.mem_union_left _ h3, Finset.mem_union_right _ h3]
      · refine Finset.mem_union_right _ ((Finset.mem_union.1 hk).elim (fun h => Finset.mem_union_left _ ?_) fun h => Finset.mem_union_right _ ?_)
        exacts [Finset.mem_filter.2 ⟨h, h0, ho⟩, Finset.mem_filter.2 ⟨h, h0, ho⟩]
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      obtain ⟨γ, q, hq, h1, h2, h3⟩ := off_gap tm hp hI hi h0
      have h3 : k ∈ Nf γ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, h0, q, hq, h1, h2, h3⟩
      rcases D.third hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [Finset.mem_union_left _ h3, Finset.mem_union_right _ h3]
  have h1 := Finset.card_le_card cover
  rw [Finset.card_union_of_disjoint disj] at h1
  have h2 := half_four tm₀ D.even n10 (D.lead t).1
  have h3 := half_four tm₀ D.even n10 (D.lead' t).1
  have u1 := Finset.card_union_le ((Nf b ∪ Nf b') ∪ (Ef b ∪ Ef b')) (Pf b ∪ Pf b')
  have u2 := Finset.card_union_le (Nf b ∪ Nf b') (Ef b ∪ Ef b')
  have u3 := Finset.card_union_le (Nf b) (Nf b')
  have u4 := Finset.card_union_le (Ef b) (Ef b')
  have u5 := Finset.card_union_le (Pf b) (Pf b')
  have a1 := cN b
  have a2 := cN b'
  have a3 := cE b
  have a4 := cE b'
  have a5 := cP Z
  have a6 := cP Z.symm
  -- all bounds are sharp
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < (Nf b).card by omega)
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < (Nf b').card by omega)
  -- who is off its row for `b'` is in the half of `b`, with rank `2`
  have key : ∀ {b b' : ℝ} {l l' ν ν' : Fin w.1.n}, SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T → 1 < (Pf b').card → ∀ j ∈ Nf b', j ∈ halfOf (plc r α c s₀) b ∧ rk (palette w.1.col) (w.1.col j) = 2 ∧
      ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col j → |(plc r α c t j).1 - b'| ≤ |(plc r α c t k).1 - b'| := fun {b b' l l' ν ν'} Z hP j hj => by
    obtain ⟨-, j1, j0, q, hq, j2, j3, j4⟩ := Finset.mem_filter.1 hj
    obtain ⟨u, hu, v, hv, uv⟩ := Finset.one_lt_card.1 hP
    obtain ⟨hu, u1, u2⟩ := Finset.mem_filter.1 hu
    obtain ⟨hv, v1, v2⟩ := Finset.mem_filter.1 hv
    obtain ⟨-, u3, all⟩ := two_pend Z hu hv uv u1 v1 u2 v2
    have jo : ¬ Own b' (plc r α c t j).1 := fun h => by
      rcases j4 with ⟨h4, -⟩ | ⟨-, h4⟩
      · exact absurd (all j (Z.mem j1 h) (fun h' => j0 (h' ▸ u1)) fun h' => j0 (h' ▸ v1)) (not_le.2 h4)
      · exact h4 h
    have jb := (Z.split j1).resolve_right fun h => jo (Z.own h)
    refine ⟨jb, ?_, j3⟩
    have h5 := rk_pos (mem_palette w.1.col j)
    have h6 := rk_le (palette w.1.col) (w.1.col j)
    rw [Z.card] at h6
    have h7 : rk (palette w.1.col) (w.1.col j) ≠ 1 := fun h => absurd (j3 u (Z.inner hu t) (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (u3.trans h.symm))) (not_le.2 (closer Z hu jb))
    omega
  obtain ⟨jb, j2, -⟩ := key Z (by omega) j hj
  obtain ⟨ib, i2, i3⟩ := key Z.symm (by omega) i hi
  exact absurd (i3 j (hU jb) (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (j2.trans i2.symm))) (not_le.2 (closer Z.symm jb ib))

/-! ## 5. Kind (B), what holds for each rank -/

namespace Field

open SevenLastTwoOld (offRows)

theorem symm (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) : Field r α c e b' b l' l ν' ν s₀ t T X β p d a :=
  ⟨W.Z.symm, W.sink, W.two, W.home, W.ap, W.hp, W.hd, W.hI, W.am, W.off, W.some, W.hm', W.hm⟩

theorem tm (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) : Team (plc r α c t) w.1.col e := W.Z.team W.Z.late le_rfl

/-- Every follower is at most `1/4` off its row. -/
theorem near (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (hi : Inner w.1.n (plc r α c t i).1) : X - below w.1.col i - 1 / 4 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ X - below w.1.col i + 1 / 4 := by
  have h1 := final_near W.hI hi (ne_of W.tm hi.foll W.hp)
  rw [lev_gap, gap_below] at h1
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  constructor <;> linarith

/-- The target of a follower of the colour `a` is more than `1/4` under its row. -/
theorem deep (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (hi : Inner w.1.n (plc r α c t i).1) (hc : w.1.col i = a) : (tgt r α c t i).2 < X - below w.1.col i - 1 / 4 := by
  have h4 := (mem_off.1 (W.off i hi hc)).2
  have h5 := W.sink i hi
  have h6 := (W.near hi).2
  rw [row_below] at h4
  rcases lt_abs.1 h4 with h | h <;> linarith

theorem dips (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) : SevenLastLeadThin.Dips r α c X a t := ⟨fun _ hi => (W.near hi).1, fun _ hi hc => W.deep hi hc⟩

/-- The colours other than `a` are one colour. -/
theorem same (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) {d d' : Fin w.1.m} (h : d ∈ palette w.1.col) (h' : d' ∈ palette w.1.col) (ha : d ≠ a) (ha' : d' ≠ a) : d = d' := by
  have h1 := rk_pos W.am
  have h2 := rk_le (palette w.1.col) a
  rw [W.Z.card] at h2
  rcases (by omega : rk (palette w.1.col) a = 1 ∨ rk (palette w.1.col) a = 2) with h3 | h3
  · exact rk_eq_of_mem h h' ((rank_other W.Z.card (.inl ⟨rfl, rfl⟩) W.am h3 _ h ha).trans (rank_other W.Z.card (.inl ⟨rfl, rfl⟩) W.am h3 _ h' ha').symm)
  · exact rk_eq_of_mem h h' ((rank_other W.Z.card (.inr ⟨rfl, rfl⟩) W.am h3 _ h ha).trans (rank_other W.Z.card (.inr ⟨rfl, rfl⟩) W.am h3 _ h' ha').symm)

/-- **A follower of another colour is on its row or under it, and if it is under it, it is the closest one of its half among them.** -/
theorem under (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (hi : i ∈ halfOf (plc r α c s₀) b') (hc : w.1.col i ≠ a) :
    (plc r α c t i).2 = X - below w.1.col i ∨ ((plc r α c t i).2 < X - below w.1.col i ∧ ∀ k ∈ halfOf (plc r α c s₀) b', w.1.col k ≠ a → far (plc r α c s₀) b' i ≤ far (plc r α c s₀) b' k) := by
  have Z := W.Z
  have D := Z.opn.duo
  have hin := Z.inner hi t
  by_cases h0 : gap w.1.col (plc r α c t) X i = 0
  · left; rw [gap_below] at h0; linarith
  right
  obtain ⟨γ, q, hq, -, h2, h3⟩ := off_gap W.tm W.hp W.hI hin h0
  have eq : ∀ k, w.1.col k ≠ a → w.1.col k = w.1.col i := fun k hk => W.same (mem_palette _ _) (mem_palette _ _) hk hc
  rcases h3 with ⟨h3, ho⟩ | ⟨h3, ho⟩
  · obtain rfl : γ = b' := own_unique hq.1 (D.lead' t).1 (W.tm.onCol hin.foll) ho (Z.own hi)
    refine ⟨by rw [gap_below] at h3; linarith, fun k hk hkc => ?_⟩
    rw [Z.far_eq hi, Z.far_eq hk]
    exact h2 k (Z.inner hk t) (eq k hkc)
  · exfalso
    rcases D.third hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · obtain ⟨k, hk, hkc⟩ := W.hm
      exact absurd (h2 k (Z.inner hk t) (eq k hkc)) (not_le.2 (closer Z.symm hk hi))
    · exact ho (Z.own hi)

/-- Two different followers of one half and of another colour than `a` are not both off their rows. -/
theorem one_off (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (hi : i ∈ halfOf (plc r α c s₀) b') (hc : w.1.col i ≠ a) (hj : j ∈ halfOf (plc r α c s₀) b') (hc' : w.1.col j ≠ a) (ij : i ≠ j) :
    (plc r α c t i).2 = X - below w.1.col i ∨ (plc r α c t j).2 = X - below w.1.col j := by
  rcases W.under hi hc with h | ⟨-, h⟩
  · exact .inl h
  rcases W.under hj hc' with h' | ⟨-, h'⟩
  · exact .inr h'
  exact absurd (W.Z.side'.flow.fan.key i hi j hj (le_antisymm (h j hj hc') (h' i hi hc))) ij

/-- Every colour occurs among the followers. -/
theorem all (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) : ∀ d ∈ palette w.1.col, ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = d := fun d hd => by
  by_cases h : d = a
  · obtain ⟨i, hi, hc⟩ := W.some
    exact ⟨i, hi.foll, hc.trans h.symm⟩
  · obtain ⟨k, hk, hkc⟩ := W.hm
    exact ⟨k, (W.Z.inner hk t).foll, W.same (mem_palette _ _) hd hkc h⟩

theorem spot (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) : ∃ d ∈ palette w.1.col, (plc r α c t l').2 = row X (rk (palette w.1.col) d) ∨ (plc r α c t l').2 = X ∨ (row X (rk (palette w.1.col) d) ≤ (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ X ∧
    ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = d ∧ (f ∈ halfOf (plc r α c s₀) b' → (plc r α c t f).2 = X - below w.1.col f - 1 / 4) ∧ (f ∈ halfOf (plc r α c s₀) b → (plc r α c t f).2 = X - below w.1.col f + 1 / 4)) := by
  have hl := W.Z.opn.duo.lead' t
  obtain ⟨d, hd, h | h | ⟨h, h', f, hf, hfd, h1, h2, -⟩⟩ := lead_spot W.tm W.hp W.hd W.hI W.all hl (W.home _ _ hl).1
  · exact ⟨d, hd, .inl h⟩
  · exact ⟨d, hd, .inr (.inl h)⟩
  · refine ⟨d, hd, .inr (.inr ⟨h, h', f, inner_of W.tm hf, hfd, fun ho => ?_, fun ho => ?_⟩)⟩
    · have := h1 (W.Z.own ho); rw [gap_below] at this; linarith
    · have := h2 (nown W.Z ho); rw [gap_below] at this; linarith

/-! ## 6. Kind (B), the colour of rank `2` sinks: impossible -/

theorem below2 (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 2) : (∀ i, w.1.col i = a → below w.1.col i = 5 / 2) ∧ ∀ i, w.1.col i ≠ a → below w.1.col i = 3 / 2 :=
  ⟨fun i h => by unfold below; rw [h, ra]; norm_num, fun i h => by unfold below; rw [rank_other W.Z.card (.inr ⟨rfl, rfl⟩) W.am ra _ (mem_palette _ _) h]; norm_num⟩

/-- **Rank `2`, a half with a follower of the colour `a`**: it is the nearest one, and all others were never called and are on their rows. -/
theorem data (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 2) (hg : g ∈ halfOf (plc r α c s₀) b') (hc : w.1.col g = a) :
    g = ν' ∧ (∃ Y, Y < X - 1 / 4 ∧ ((plc r α c t l).2 ≤ Y ∨ SevenLastManyLeader.Twin r α c b ν s₀ t Y) ∧ Y = X - 3 / 2) ∧
      ∀ k ∈ halfOf (plc r α c s₀) b', k ≠ ν' → w.1.col k ≠ a ∧ ¬ Sent r α c s₀ t k ∧ tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 = X - 3 / 2 := by
  have Z := W.Z
  have F := Z.side'.flow
  obtain ⟨q₀, lv, rs⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
  obtain ⟨b2, b1⟩ := W.below2 ra
  have h6 := (W.near (Z.inner F.mem t)).1
  have key : ∀ k ∈ halfOf (plc r α c s₀) b', w.1.col k = a → k = ν' := fun k hk hc => by_contra fun h1 => by
    have h2 := (W.near (Z.inner hk t)).1
    have h3 := W.deep (Z.inner hk t) hc
    have hs : Sent r α c s₀ t k := by_contra fun hs => by rw [rs k hk hs] at h3; linarith
    obtain ⟨Y, V⟩ := lv k hk hs
    have h4 := V.tgt
    have h5 := V.near ν' F.mem (F.min k hk h1)
    rw [b2 k hc] at h3
    linarith
  obtain rfl := key g hg hc
  have g1 := (W.near (Z.inner hg t)).1
  have g2 := W.deep (Z.inner hg t) hc
  rw [b2 g hc] at g1 g2
  have un : ∀ k ∈ halfOf (plc r α c s₀) b', k ≠ g → ¬ Sent r α c s₀ t k := fun k hk h hs => by
    obtain ⟨Y, V⟩ := lv k hk hs
    have h4 := V.top h
    have h5 := V.near g F.mem (F.min k hk h)
    rw [b2 g hc] at h5
    linarith
  obtain ⟨Y, V⟩ := lv g hg (sent Z (Z.inner hg t) fun h => by rw [h] at g2; linarith)
  have hY := V.tgt
  have at_ : ∀ k ∈ halfOf (plc r α c s₀) b', k ≠ g → w.1.col k ≠ a ∧ (plc r α c t k).2 = Y := fun k hk h => by
    have hk' : w.1.col k ≠ a := fun h' => h (key k hk h')
    refine ⟨hk', ((V.oth k hk h).resolve_left (un k hk h)).resolve_right fun h' => ?_⟩
    have := (W.near (Z.inner hk t)).1
    rw [b1 k hk'] at this h'; linarith
  obtain ⟨k, hk, kg⟩ := Z.side'.ex
  obtain ⟨f, hf, fg, fk⟩ := Z.side'.three k hk kg
  obtain ⟨k1, k2⟩ := at_ k hk kg
  obtain ⟨f1, f2⟩ := at_ f hf fg
  have eY : Y = X - 3 / 2 := by
    rcases W.one_off hk k1 hf f1 fk.symm with h | h
    · rw [b1 k k1, k2] at h; exact h
    · rw [b1 f f1, f2] at h; exact h
  exact ⟨rfl, ⟨Y, by linarith, V.lead, eY⟩, fun k hk h => ⟨(at_ k hk h).1, un k hk h, rs k hk (un k hk h), (at_ k hk h).2.trans eY⟩⟩

/-- **Rank `2`, a half whose nearest follower alone was called**, the others are on `X - 3/2`: its leader is between `X - 2` and `X - 3/2`; or it is at `X - 1/3` or higher and the target of the nearest follower at `X - 5/2` or
higher.  This is `SevenLastLeadFew.Two.called` with a lower floor of the followers. -/
theorem lone (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 2) (data : ∀ k ∈ halfOf (plc r α c s₀) b', k ≠ ν' → w.1.col k ≠ a ∧ ¬ Sent r α c s₀ t k ∧ tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 = X - 3 / 2)
    (old : tgt r α c t ν' ≠ plc r α c t ν') : (X - 2 < (plc r α c t l').2 ∧ (plc r α c t l').2 < X - 3 / 2) ∨ (X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 5 / 2 ≤ (tgt r α c t ν').2) := by
  have Z := W.Z
  have F := Z.side'.flow
  obtain ⟨b2, b1⟩ := W.below2 ra
  have home := (W.home _ _ (Z.opn.duo.lead' t)).1
  have hin : ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) b', Inner w.1.n (plc r α c v q).1 := fun v _ _ q hq => Z.inner hq v
  have anti : ∀ g ∈ folls (plc r α c s₀), ∀ v v', s₀ ≤ v → v ≤ v' → v' ≤ t → (plc r α c v' g).2 ≤ (plc r α c v g).2 := fun g hg v v' h1 h2 h3 =>
    (Z.split (Z.opn.duo.inner t (mem_folls.1 hg))).elim (fun h => Z.side.flow.anti h h1 h2 h3) fun h => F.anti h h1 h2 h3
  have floor : ∀ v, s₀ ≤ v → v ≤ t → ∀ g ∈ folls (plc r α c s₀), X - 11 / 4 ≤ (plc r α c v g).2 := fun v h1 h2 g hg => by
    have h3 := anti g hg v t h1 h2 le_rfl
    have h4 := (W.near (Z.opn.duo.inner t (mem_folls.1 hg))).1
    by_cases h : w.1.col g = a
    · rw [b2 g h] at h4; linarith
    · rw [b1 g h] at h4; linarith
  obtain ⟨x, x1, x2, x3, x4⟩ := pending_call Z.opn.duo Z.late Z.still (Z.inner F.mem t) old
  obtain ⟨Y, k, ⟨k1, k2⟩, ⟨p1, p2⟩, oth, -, land, -⟩ := Z.call_cross x1 x2 F.mem x3
  obtain ⟨q, hq, qν⟩ := Z.side'.ex
  have flat : ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) b', q ≠ ν' → below w.1.col q = 3 / 2 ∧ (plc r α c v q).2 = X - 3 / 2 := fun v h1 h2 q hq h => by
    obtain ⟨d0, d1, d2, d3⟩ := data q hq h
    exact ⟨b1 q d0, (unsent Z.opn.duo Z.side' Z.still hin hq d1 d2 h1 h2).trans d3⟩
  obtain ⟨c0, c1, c2⟩ := F.sg.pos ν' F.mem k k1 k2
  obtain ⟨f1, f2⟩ := flat x x1 x2.le q hq qν
  rw [x4] at land
  have h1 := oth q hq qν
  rw [f1, f2] at h1
  rcases h1 with h1 | h1
  · left
    have rν : 3 / 2 ≤ below w.1.col ν' := (F.sg.nums F.mem).2.2.2
    have := SevenLastLeadFew.lone_low (Y₀ := X - 3 / 2) F x1 x2.le flat ⟨hq, qν⟩ rν (fun v h1 h2 g hg => by linarith [floor v h1 h2 g hg]) anti (by rw [p1]; exact c0)
      (by rw [p2, ← h1]; linarith) (by rw [home, offs_base Z.opn.duo.b0', neg_zero])
    exact ⟨by linarith [this.1], this.2⟩
  · right
    have c3 := F.sg.third F.mem k1 k2
    have := (SevenLastLeadFew.hold (R := X - 3 / 2) F x1 hq f1 (fun w h1 h2 => (flat w h1 h2 q hq qν).2) (by rw [p2]; linarith) t x2.le le_rfl).1
    exact ⟨by linarith, by linarith⟩

/-- **The colour of rank `2` cannot sink if some follower of the other colour is off its row** (each even `n ≥ 8`). -/
theorem no_two (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 2) (part : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ gap w.1.col (plc r α c t) X i ≠ 0)
    (hg : g ∈ halfOf (plc r α c s₀) b') (hc : w.1.col g = a) : False := by
  have Z := W.Z
  have D := Z.opn.duo
  have F := Z.side'.flow
  have G := Z.side.flow
  obtain ⟨b2, b1⟩ := W.below2 ra
  obtain ⟨rfl, ⟨Y, -, ld, eY⟩, dt⟩ := W.data ra hg hc
  obtain ⟨i, hi, hic, hi0⟩ := part
  rw [gap_below, b1 i hic] at hi0
  have ib : i ∈ halfOf (plc r α c s₀) b := (Z.split hi).resolve_right fun h => hi0 (by rw [(dt i h fun h' => hic (h' ▸ hc)).2.2.2]; ring)
  have hno : ∀ k ∈ halfOf (plc r α c s₀) b, w.1.col k ≠ a := fun k hk hkc => by
    obtain ⟨rfl, -, dt'⟩ := W.symm.data ra hk hkc
    exact hi0 (by rw [(dt' i ib fun h' => hic (h' ▸ hkc)).2.2.2]; ring)
  have mu : ∀ k ∈ halfOf (plc r α c s₀) b, k ≠ ν → (plc r α c t k).2 = X - 3 / 2 := fun k hk h => by
    rcases W.symm.under hk (hno k hk) with h1 | ⟨-, h1⟩
    · rw [b1 k (hno k hk)] at h1; exact h1
    · exact absurd (h1 ν G.mem (hno ν G.mem)) (not_le.2 (G.min k hk h))
  have nν := (W.near (Z.inner G.mem t)).1
  rw [b1 ν (hno ν G.mem)] at nν
  have g1 := (W.near (Z.inner hg t)).1
  have g2 := W.deep (Z.inner hg t) hc
  rw [b2 g hc] at g1 g2
  have old : tgt r α c t g ≠ plc r α c t g := fun h => by rw [h] at g2; linarith
  have la : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → i = g := fun i hi h => (Z.split hi).elim (fun h' => absurd h (hno i h')) fun h' => by_contra fun h'' => (dt i h' h'').1 h
  have rows : ∀ d ∈ palette w.1.col, (d = a ∧ row X (rk (palette w.1.col) d) = X - 5 / 2) ∨ (d ≠ a ∧ row X (rk (palette w.1.col) d) = X - 3 / 2) := fun d hd => by
    by_cases h : d = a
    · left; refine ⟨h, ?_⟩; rw [h, ra]; unfold row; norm_num
    · right; refine ⟨h, ?_⟩; rw [rank_other Z.card (.inr ⟨rfl, rfl⟩) W.am ra d hd h]; unfold row; norm_num
  -- the leader of the half of `g`
  obtain ⟨v1, v2⟩ := (W.lone ra dt old).resolve_right fun h => by linarith [h.2]
  have yg : (plc r α c t g).2 = X - 11 / 4 := by
    obtain ⟨d, hd, h | h | ⟨-, -, f, hf, hfd, h1, h2⟩⟩ := W.spot
    · rcases rows d hd with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] at h <;> linarith
    · linarith
    · by_cases hfa : w.1.col f = a
      · obtain rfl := la f hf hfa
        rw [h1 hg, b2 f hc]; ring
      · exfalso
        rcases Z.split hf with h' | h'
        · have h3 := h2 h'
          rcases W.symm.under h' hfa with h4 | ⟨h4, -⟩ <;> linarith
        · have h3 := h1 h'
          rw [(dt f h' fun h'' => hfa (h'' ▸ hc)).2.2.2, b1 f hfa] at h3
          linarith
  -- the leader of the other half is not above `X - 3/2`
  have top : (plc r α c t l).2 ≤ X - 3 / 2 := by
    rcases ld with h | ⟨-, h, -⟩ <;> linarith
  -- a pending follower of the other half
  obtain ⟨j, hj, jo⟩ : ∃ j ∈ halfOf (plc r α c s₀) b, tgt r α c t j ≠ plc r α c t j := by
    obtain ⟨i, j, ij, hi, hj, oi, oj⟩ := W.two
    have h1 : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → i ≠ g → i ∈ halfOf (plc r α c s₀) b := fun i hi oi h => (Z.split hi).resolve_right fun h' => oi (dt i h' h).2.2.1
    by_cases h : i = g
    · exact ⟨j, h1 j hj oj fun h' => ij (h.trans h'.symm), oj⟩
    · exact ⟨i, h1 i hi oi h, oi⟩
  obtain ⟨k, hk, kν, kj⟩ : ∃ k ∈ halfOf (plc r α c s₀) b, k ≠ ν ∧ k ≠ j := by
    by_cases h : j = ν
    · obtain ⟨q, hq, h'⟩ := Z.side.ex
      exact ⟨q, hq, h', h ▸ h'⟩
    · exact Z.side.three j hj h
  have lt : (plc r α c t l).2 < X - 3 / 2 :=
    (W.ap (X - 3 / 2) (fun i hi => by linarith [(W.near hi).1]) _ _ _ _ (D.lead t) (at_t Z hj) jo (at_t Z hk) kj (mu k hk kν)).resolve_right fun h => by linarith
  have eq : (plc r α c t l).2 = X - 5 / 2 := by
    obtain ⟨d, hd, h | h | ⟨h, -, f, hf, hfd, h1, h2⟩⟩ := W.symm.spot
    · rcases rows d hd with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] at h <;> linarith
    · linarith
    · exfalso
      rcases rows d hd with ⟨h', -⟩ | ⟨-, h'⟩
      · obtain rfl := la f hf (hfd.trans h')
        have := h2 hg
        rw [yg, b2 f hc] at this; linarith
      · linarith
  obtain ⟨q₂, lv, rs⟩ := levels Z.symm.opn Z.eight Z.card Z.le Z.late Z.side' Z.side Z.symm.ins Z.still
  have un : ∀ k ∈ halfOf (plc r α c s₀) b, k ≠ ν → ¬ Sent r α c s₀ t k := fun k hk h hs => by
    obtain ⟨Y, V⟩ := lv k hk hs
    have := V.low h
    rw [b1 ν (hno ν G.mem)] at this; linarith
  obtain rfl : j = ν := by_contra fun h => jo (rs j hj (un j hj h))
  rcases W.symm.lone ra (fun k hk h => ⟨hno k hk, un k hk h, rs k hk (un k hk h), mu k hk h⟩) jo with h | h <;> linarith [h.1]

end Field

/-! ## 7. A state without a good view of one leader -/

/-- **The team for `Hush`**: `l'` has not the colour `a`, and its colour is the one of `g`, `j`, `u`, `v`; `g` and `j` are in the half of `l`, `u` and `v` in the one of `l'`; `k` has the colour `a` of `l`. -/
structure Band (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (b b' : ℝ) (l l' g j u v k : Fin w.1.n) : Prop where
  ra : rk (palette w.1.col) a = 1
  rm : ∀ d ∈ palette w.1.col, d ≠ a → rk (palette w.1.col) d = 2
  cl : w.1.col l = a
  cl' : w.1.col l' ≠ a
  hg : Inner w.1.n (plc r α c 0 g).1 ∧ w.1.col g ≠ a ∧ Own b (plc r α c 0 g).1
  hj : Inner w.1.n (plc r α c 0 j).1 ∧ w.1.col j ≠ a ∧ Own b (plc r α c 0 j).1
  hu : Inner w.1.n (plc r α c 0 u).1 ∧ w.1.col u ≠ a ∧ Own b' (plc r α c 0 u).1
  hv : Inner w.1.n (plc r α c 0 v).1 ∧ w.1.col v ≠ a ∧ Own b' (plc r α c 0 v).1
  hk : Inner w.1.n (plc r α c 0 k).1 ∧ w.1.col k = a
  gj : g ≠ j
  uv : u ≠ v

/-- **The state from the last step on**: `j` rests on its row `X - 5/2`, `g` rests at `h` under it, at most `1/4`; no place and no target of a follower is under `X - 5`; no leader goes in or up. -/
structure Hush (r : SepERun (axesAt δ) program w.1 w.junk) (α c X h : ℝ) (b b' : ℝ) (l l' g j : Fin w.1.n) (t : ℕ) : Prop where
  mg : (plc r α c t g).2 = h ∧ (tgt r α c t g).2 = h
  mj : (plc r α c t j).2 = X - 5 / 2 ∧ (tgt r α c t j).2 = X - 5 / 2
  low : ∀ i, Inner w.1.n (plc r α c t i).1 → X - 5 ≤ (plc r α c t i).2 ∧ X - 5 ≤ (tgt r α c t i).2
  hh : X - 11 / 4 ≤ h ∧ h < X - 5 / 2
  lead : SevenLastLeadOne.Lead r α c X b l t
  lead' : SevenLastLeadOne.Lead r α c X b' l' t

namespace Band

theorem gap2 (M : Band r α c a b b' l l' g j u v k) {x : Fin w.1.n → ℝ × ℝ} (h : w.1.col i ≠ a) : gap w.1.col x X i = (x i).2 + 5 / 2 - X := by
  rw [SevenLastFalls.gap_eq, M.rm _ (mem_palette _ _) h]; push_cast; ring

theorem same (M : Band r α c a b b' l l' g j u v k) (h : w.1.col i ≠ a) (h' : w.1.col p ≠ a) : w.1.col i = w.1.col p :=
  rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ((M.rm _ (mem_palette _ _) h).trans (M.rm _ (mem_palette _ _) h').symm)

/-- `u` and `v` are closer to the base of `l'` than `g` and `j`. -/
theorem closer (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hi : Inner w.1.n (plc r α c 0 i).1) (ho : Own b' (plc r α c 0 i).1) (hf : Inner w.1.n (plc r α c 0 f).1) (ho' : Own b (plc r α c 0 f).1) :
    |(plc r α c t i).1 - b'| < |(plc r α c t f).1 - b'| :=
  SevenOwnRank.own_closer tm D.even (D.lead' t).1 (D.inner t hi).foll (D.inner t hf).foll (by rw [D.column t hi]; exact ho) fun h =>
    D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (D.inner t hf).foll) (by rw [D.column t hf]; exact ho') h)

/-- **While both leaders are at home, a follower that looks stays**: the others of `g` and `j` are seen on their rows, since `l'` alone has their colour and `u` or `v` is closer to its base. -/
theorem frozen (M : Band r α c a b b' l l' g j u v k) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) {h : ℝ} (S : Hush r α c X h b b' l l' g j t)
    (hi : Inner w.1.n (plc r α c t i).1) {ρ : ℝ} {z : ℝ × ℝ} (hT : Turn w.1.col (plc r α c t) i ρ z) : z.2 = (plc r α c t i).2 := by
  rcases SevenLastFalls.look_read tm D.even hi.foll hT home with rfl | ⟨d, Y, V, -⟩
  · rfl
  exfalso
  obtain ⟨g1, -⟩ := S.mg
  obtain ⟨j1, -⟩ := S.mj
  obtain ⟨h1, h2⟩ := S.hh
  -- nobody of the half of `l` is the closest one to the base of `l'`
  have no : ∀ f, Inner w.1.n (plc r α c 0 f).1 → Own b (plc r α c 0 f).1 → ∀ d, d ∈ palette w.1.col → d ≠ a → ¬ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = d ∧ ∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → w.1.col k = d →
      |(plc r α c t f).1 - β| ≤ |(plc r α c t k).1 - β| := by
    rintro f hf ho d hd hda ⟨β, p, hp, hpc, hcl⟩
    have e : ∀ q, w.1.col q ≠ a → w.1.col q = d := fun q hq => rk_eq_of_mem (mem_palette _ _) hd ((M.rm _ (mem_palette _ _) hq).trans (M.rm d hd hda).symm)
    rcases D.third hp with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact hda (hpc.symm.trans M.cl)
    · by_cases hui : u = i
      · exact absurd (hcl v (fun h => M.uv (hui.trans h.symm)) (D.inner t M.hv.1).foll (e v M.hv.2.1)) (not_le.2 (closer D tm M.hv.1 M.hv.2.2 hf ho))
      · exact absurd (hcl u hui (D.inner t M.hu.1).foll (e u M.hu.2.1)) (not_le.2 (closer D tm M.hu.1 M.hu.2.2 hf ho))
  have g0 : ∀ f, f ≠ i → Inner w.1.n (plc r α c 0 f).1 → w.1.col f ≠ a → Own b (plc r α c 0 f).1 → (plc r α c t f).2 + 5 / 2 - Y = 0 := fun f hfi hf hc ho => by
    rw [← M.gap2 (x := plc r α c t) hc]
    by_contra h0
    obtain ⟨β, p, hp, hpc, -, hcl, -⟩ := (V.others f hfi (D.inner t hf).foll).2 h0
    exact no f hf ho _ (mem_palette _ _) hc ⟨β, p, hp, hpc, hcl⟩
  have own := abs_le.1 V.own.1
  have row0 : d ≠ a → Inner w.1.n (plc r α c 0 i).1 → Own b (plc r α c 0 i).1 → (plc r α c t i).2 = Y - 5 / 2 := fun hda hf ho => by
    by_contra h0
    obtain ⟨β, p, hp, hpc, -, hcl⟩ := V.own.2 fun h => h0 (by
      rw [sub_eq_zero.1 h, M.rm d V.mem hda]; unfold row; norm_num)
    exact no i hf ho d V.mem hda ⟨β, p, hp, hpc, hcl⟩
  have r1 : d = a → row Y (rk (palette w.1.col) d) = Y - 3 / 2 := fun h => by rw [h, M.ra]; unfold row; norm_num
  by_cases hgi : g = i
  · subst hgi
    have := g0 j M.gj.symm M.hj.1 M.hj.2.1 M.hj.2.2
    by_cases hda : d = a
    · rw [r1 hda] at own; linarith [own.1]
    · linarith [row0 hda M.hg.1 M.hg.2.2]
  · have a1 := g0 g hgi M.hg.1 M.hg.2.1 M.hg.2.2
    by_cases hji : j = i
    · subst hji
      by_cases hda : d = a
      · rw [r1 hda] at own; linarith [own.2]
      · linarith [row0 hda M.hj.1 M.hj.2.2]
    · linarith [g0 j hji M.hj.1 M.hj.2.1 M.hj.2.2]

end Band

namespace Hush

theorem no_home {h : ℝ} (S : Hush r α c X h b b' l l' g j t) (D : Duo r α c e b b' l l') (M : Band r α c a b b' l l' g j u v k) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h1, -⟩
  linarith [h1 g (D.inner t M.hg.1), h1 j (D.inner t M.hj.1), S.mg.1, S.mj.1, S.hh.2]

/-- **A good view of a leader is a final view of `l`**, both leaders are at home, and `g` or `j` is on its row in it. -/
theorem bright {h : ℝ} (S : Hush r α c X h b b' l l' g j t) (D : Duo r α c e b b' l l') (M : Band r α c a b b' l l' g j u v k) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ p = l ∧ ∃ d ∈ palette w.1.col, ∃ Y, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) Y ∧
      ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Y f = 0 := by
  have le : ∀ β q, Leads (plc r α c t) β q → offs β (plc r α c t q).1 ≤ 0 := fun β q hq => not_lt.1 fun h => SevenMixed.out_not_snd hq h (ne_zero D.n5 D.even hq.1) p hS
  have tm := team_le D le
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β q hq => by
    refine SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (le β q hq) ?_)
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.lead.out, S.lead'.out]
  have hg := D.inner t M.hg.1
  have hj := D.inner t M.hj.1
  obtain ⟨g1, -⟩ := S.mg
  obtain ⟨j1, -⟩ := S.mj
  obtain ⟨h1, h2⟩ := S.hh
  obtain ⟨d, hd, -, Y, hI | hI⟩ := hS
  · exfalso
    have a1 := SevenLastMono.service_good tm hp hI hg.foll fun β q hq _ => home β q hq
    have a2 := SevenLastMono.service_good tm hp hI hj.foll fun β q hq _ => home β q hq
    rw [M.gap2 M.hg.2.1] at a1
    rw [M.gap2 M.hj.2.1] at a2
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> linarith
  -- who of `g` and `j` is off its row is the closest one to the base of `l`, and `l` sees itself in its colour
  have off : ∀ f, Inner w.1.n (plc r α c 0 f).1 → w.1.col f ≠ a → Own b (plc r α c 0 f).1 → gap w.1.col (plc r α c t) Y f ≠ 0 →
      p = l ∧ ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col f → |(plc r α c t f).1 - b| ≤ |(plc r α c t i).1 - b| := fun f hf hc ho h0 => by
    obtain ⟨γ, q, hq, a1, a2, -⟩ := off_gap tm hp hI (D.inner t hf) h0
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact ⟨by_contra fun h => hc (by rw [ite_eq_right (Ne.symm h), M.cl] at a1; exact a1.symm), a2⟩
    · exact absurd (a2 u (D.inner t M.hu.1) (M.same M.hu.2.1 hc)) (not_le.2 (Band.closer D tm M.hu.1 M.hu.2.2 hf ho))
  by_cases a1 : gap w.1.col (plc r α c t) Y g = 0
  · have a2 : gap w.1.col (plc r α c t) Y j ≠ 0 := fun a2 => by
      rw [M.gap2 M.hg.2.1] at a1; rw [M.gap2 M.hj.2.1] at a2; linarith
    exact ⟨tm, home, (off j M.hj.1 M.hj.2.1 M.hj.2.2 a2).1, d, hd, Y, hI, g, hg.foll, a1⟩
  · obtain ⟨pl, c1⟩ := off g M.hg.1 M.hg.2.1 M.hg.2.2 a1
    refine ⟨tm, home, pl, d, hd, Y, hI, j, hj.foll, by_contra fun a2 => ?_⟩
    obtain ⟨-, c2⟩ := off j M.hj.1 M.hj.2.1 M.hj.2.2 a2
    exact M.gj (only_one tm D.even (D.lead t).1 hg.foll hj.foll (c1 j hj (M.same M.hj.2.1 M.hg.2.1)) (c2 g hg (M.same M.hg.2.1 M.hj.2.1)))

theorem next {h : ℝ} (S : Hush r α c X h b b' l l' g j t) (O : Opn r α c e b b' l l' T) (M : Band r α c a b b' l l' g j u v k) (ht : t ≤ T) : Hush r α c X h b b' l l' g j (t + 1) := by
  have D := O.duo
  have hH := S.no_home D M
  have L := S.lead
  have L' := S.lead'
  have out : ∀ β q, Leads (plc r α c t) β q → 0 ≤ offs β (plc r α c t q).1 := fun β q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [L.out, L'.out]
  have ev : ∀ i, Inner w.1.n (plc r α c t i).1 → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) ∧ (tgt r α c (t + 1) i).2 = (tgt r α c t i).2) ∨
      ((plc r α c (t + 1) i).2 = (plc r α c t i).2 ∧ (tgt r α c (t + 1) i).2 = (plc r α c t i).2) := fun i hi => by
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · exact .inl ⟨β, b0, b1, by rw [e1, SevenOver.part_snd], by rw [e2]⟩
    refine .inr ⟨by rw [e1], ?_⟩
    by_cases ho : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · obtain ⟨β, p, hp, h⟩ := ho
      rw [SevenLastMono.out_stay O ht hi hT hp h]
    · push Not at ho
      exact M.frozen D (team_le D ho) (fun β q hq => SevenHaltSix.base_of_offs (ne_zero D.n5 D.even hq.1) (le_antisymm (ho β q hq) (out β q hq))) S hi hT
  have keep : ∀ i y, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = y ∧ (tgt r α c t i).2 = y → (plc r α c (t + 1) i).2 = y ∧ (tgt r α c (t + 1) i).2 = y := fun i y hi ⟨h1, h2⟩ => by
    rcases ev i hi with ⟨β, -, -, e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, h1, h2]; exact ⟨by ring, rfl⟩
    · rw [e1, e2]; exact ⟨h1, h1⟩
  refine ⟨keep g h (D.inner t M.hg.1) S.mg, keep j _ (D.inner t M.hj.1) S.mj, fun i hi => ?_, S.hh, ?_, ?_⟩
  · have hi := D.inner t hi
    obtain ⟨h1, h2⟩ := S.low i hi
    rcases ev i hi with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact ⟨mix_up b0 b1 h1 h2, h2⟩
    · rw [e1, e2]; exact ⟨h1, h1⟩
  · refine SevenLastLeadHues.lead_next D.symm L hH fun hS hT => ?_
    obtain ⟨tm, home, -, d, hd, Y, hI, hex⟩ := S.bright D M (D.lead t) hS
    obtain ⟨z1, z2⟩ := SevenHaltSix.final_look tm D.even (D.lead t) home hT (O.no_wait ht) hd hI hex
    refine ⟨home _ _ (D.lead t), z1, z2 fun β q hq => ?_⟩
    by_cases hc : w.1.col q = a
    · exact ⟨k, (D.inner t M.hk.1).foll, M.hk.2.trans hc.symm⟩
    · exact ⟨g, (D.inner t M.hg.1).foll, M.same M.hg.2.1 hc⟩
  · refine SevenLastLeadHues.lead_next D L' hH fun hS hT => ?_
    exact absurd ((S.bright D M (D.lead' t) hS).2.2.1 ▸ M.cl) M.cl'

/-- **From this state the start is over in time**: `l'` never has a good view. -/
theorem ends {h : ℝ} (S : Hush r α c X h b b' l l' g j s) (O : Opn r α c e b b' l l' T) (M : Band r α c a b b' l l' g j u v k) (card : (palette w.1.col).card = 2) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := O.duo
  have all : ∀ τ, s ≤ τ → τ ≤ T → Hush r α c X h b b' l l' g j τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O M (by omega)
  have L := S.lead'
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by rw [card]; norm_num
  have h0 := hH.1
  obtain ⟨τ, h2, h3⟩ := SevenLastAloneAfter.dark_over (F := X - 5) (y := X - 5 / 2) (k := j) (s := s) D O.frame hH hN hJ M.hj.1
    ⟨fun τ h1 h2 => (all τ h1 h2).no_home D M, fun τ h1 h2 hS => absurd (((all τ h1 h2).bright D M (D.lead' τ) hS).2.2.1 ▸ M.cl) M.cl',
      fun τ h1 h2 i hi => ((all τ h1 h2).low i hi).1, fun τ h1 h2 => (all τ h1 h2).mj⟩
    (by rw [hκ]; constructor <;> linarith [L.top, L.down]) hE
  exact O.opn τ h2 h3

end Hush

/-! ## 8. Kind (B), the colour of rank `1` sinks -/

namespace Field

theorem below1 (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 1) : (∀ i, w.1.col i = a → below w.1.col i = 3 / 2) ∧ ∀ i, w.1.col i ≠ a → below w.1.col i = 5 / 2 :=
  ⟨fun i h => by unfold below; rw [h, ra]; norm_num, fun i h => by unfold below; rw [rank_other W.Z.card (.inl ⟨rfl, rfl⟩) W.am ra _ (mem_palette _ _) h]; norm_num⟩

/-- **The followers of the other colour rest** (rank `1` sinks). -/
theorem quiet (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 1) (hk : k ∈ halfOf (plc r α c s₀) b') (hc : w.1.col k ≠ a) : tgt r α c t k = plc r α c t k := by
  have Z := W.Z
  have D := Z.opn.duo
  have F := Z.side'.flow
  obtain ⟨b1, b2⟩ := W.below1 ra
  by_contra old
  have pend : (tgt r α c t k).2 < (plc r α c t k).2 := lt_of_le_of_ne (F.sink t Z.late le_rfl k hk) (SevenLastManyTrue.height_ne D (Z.inner hk t) old)
  have hy : ∀ {i}, i ∈ halfOf (plc r α c s₀) b' → w.1.col i ≠ a → (plc r α c t i).2 ≤ X - 5 / 2 := fun {i} hi hic => by
    rcases W.under hi hic with h | ⟨h, -⟩ <;> rw [b2 i hic] at h <;> linarith
  have k1 := (W.near (Z.inner hk t)).1
  rw [b2 k hc] at k1
  have k2 := hy hk hc
  by_cases kν : k = ν'
  swap
  · -- all others of the half are under their rows
    have un := all_under F Z.card Z.late hk kν (b2 k hc) k2 pend (L := X) (fun j hj => by
      by_cases h : w.1.col j = a
      · have := (W.near (Z.inner hj t)).2; rw [b1 j h] at this; linarith
      · linarith [hy hj h]) (W.near (Z.inner F.mem t)).1
    obtain ⟨f, hf, fν, fk⟩ := Z.side'.three k hk kν
    have neg : ∀ {i}, i ∈ halfOf (plc r α c s₀) b' → i ≠ k → gap w.1.col (plc r α c t) X i < 0 := fun {i} hi h => by
      have := un i hi h; rw [gap_below]; linarith
    have cl : ∀ {i}, i ∈ halfOf (plc r α c s₀) b' → i ≠ k → ∀ m, Inner w.1.n (plc r α c t m).1 → w.1.col m = w.1.col i → |(plc r α c t i).1 - b'| ≤ |(plc r α c t m).1 - b'| := fun {i} hi h => by
      obtain ⟨γ, q, hq, -, h2, h3⟩ := off_gap W.tm W.hp W.hI (Z.inner hi t) (neg hi h).ne
      rcases h3 with ⟨-, ho⟩ | ⟨h3, -⟩
      · rwa [own_unique hq.1 (D.lead' t).1 (W.tm.onCol (Z.inner hi t).foll) ho (Z.own hi)] at h2
      · linarith [neg hi h]
    have fi := Z.inner hf t
    have νi := Z.inner F.mem t
    have e1 := SevenLooseHalt.one_colour W.tm W.hp W.hI fi.foll νi.foll (lev_ne (neg hf fk).ne) (lev_ne (neg F.mem (Ne.symm kν)).ne)
    exact fν (only_one W.tm D.even (D.lead' t).1 fi.foll νi.foll (cl hf fk ν' νi e1) (cl F.mem (Ne.symm kν) f fi e1.symm))
  subst kν
  obtain ⟨q₀, lv, rs⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
  have un : ∀ q ∈ halfOf (plc r α c s₀) b', q ≠ k → ¬ Sent r α c s₀ t q := fun q hq h hs => by
    obtain ⟨Y, V⟩ := lv q hq hs
    have h1 := V.near k hk (F.min q hq h)
    have h2 := V.top h
    rw [b2 k hc] at h1; linarith
  obtain ⟨q, hq, qk⟩ := Z.side'.ex
  have qc : w.1.col q ≠ a := fun h => by
    have h1 := (W.near (Z.inner hq t)).1
    have h2 := W.deep (Z.inner hq t) h
    rw [rs q hq (un q hq qk)] at h2; linarith
  have yq : (plc r α c t q).2 = X - 5 / 2 := by
    rcases W.under hq qc with h | ⟨-, h⟩
    · rw [b2 q qc] at h; exact h
    · exact absurd (h k hk hc) (not_le.2 (F.min q hq qk))
  obtain ⟨Y, V⟩ := lv k hk (sent Z (Z.inner hk t) old)
  have h1 := V.tgt
  have eY : Y = X - 5 / 2 := by
    rcases (V.oth q hq qk).resolve_left (un q hq qk) with h | h
    · rw [yq] at h; exact h.symm
    · rw [yq, b2 q qc] at h; linarith
  have v1 : (plc r α c t l').2 ≤ X - 5 / 2 := by
    rcases V.lead' with h | ⟨h, -⟩
    · linarith
    · rw [rank_other Z.card (.inl ⟨rfl, rfl⟩) W.am ra _ (mem_palette _ _) hc] at h; omega
  have v2 := (W.ap (X - 5 / 2) (fun i hi => by linarith [(W.near hi).1]) _ _ _ _ (D.lead' t) (at_t Z hk) old (at_t Z hq) qk yq).resolve_right fun h => by linarith
  have rows : ∀ d ∈ palette w.1.col, X - 5 / 2 ≤ row X (rk (palette w.1.col) d) := fun d hd => by
    have h1 := rk_le (palette w.1.col) d
    rw [Z.card] at h1
    have h1 : (rk (palette w.1.col) d : ℝ) ≤ 2 := by exact_mod_cast h1
    unfold row; linarith
  obtain ⟨d, hd, h | h | ⟨h, -⟩⟩ := W.spot
  · linarith [rows d hd]
  · linarith
  · linarith [rows d hd]

/-- The targets of the colour `a` are not under `X - 5`. -/
theorem floor (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 1) (hg : g ∈ halfOf (plc r α c s₀) b') (hc : w.1.col g = a) : X - 5 ≤ (tgt r α c t g).2 := by
  have Z := W.Z
  have F := Z.side'.flow
  have h1 := (W.near (Z.inner hg t)).1
  have h2 := W.deep (Z.inner hg t) hc
  rw [(W.below1 ra).1 g hc] at h1 h2
  obtain ⟨x, x1, x2, ⟨Y, m, c1, c2, -, -, -, -, le, land⟩, -⟩ := F.last hg Z.late le_rfl (h2.trans_le h1)
  have m3 : (m : ℝ) ≤ 2 := by rw [Z.card] at c2; exact_mod_cast c2
  have h3 := F.anti hg x1 x2.le le_rfl
  linarith

/-- The leader `l'` at the last step. -/
theorem lead (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) : SevenLastLeadOne.Lead r α c X b' l' t := by
  have Z := W.Z
  have D := Z.opn.duo
  obtain ⟨h1, h2⟩ := W.home _ _ (D.lead' t)
  refine ⟨by rw [h1, offs_base D.b0'], by rw [h1, h2, offs_base D.b0']; exact min_le_right _ _, ?_, ?_⟩
  · rcases home_down Z.side'.flow Z.late (by simp only [h1, offs_base D.b0', neg_zero]) (by simp only [h2, offs_base D.b0', neg_zero]) with h | h
    exacts [h.le, h.1]
  · obtain ⟨d, -, h | h | ⟨-, h, -⟩⟩ := W.spot
    · have : (0 : ℝ) ≤ rk (palette w.1.col) d := Nat.cast_nonneg _
      rw [h]; unfold row; linarith
    · exact h.le
    · exact h

/-- Places and targets of all followers, rank `1`. -/
theorem low (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 1) (hi : Inner w.1.n (plc r α c t i).1) : X - 5 ≤ (plc r α c t i).2 ∧ X - 5 ≤ (tgt r α c t i).2 := by
  have h1 := (W.near hi).1
  obtain ⟨b1, b2⟩ := W.below1 ra
  by_cases hc : w.1.col i = a
  · rw [b1 i hc] at h1
    exact ⟨by linarith, (W.Z.split hi).elim (fun h => W.symm.floor ra h hc) fun h => W.floor ra h hc⟩
  · rw [b2 i hc] at h1
    have h2 : tgt r α c t i = plc r α c t i := (W.Z.split hi).elim (fun h => W.symm.quiet ra h hc) fun h => W.quiet ra h hc
    rw [h2]; constructor <;> linarith

/-- **Rank `1`, a follower `g` of the other colour is under its row in the half of the leader of the colour `a`**: over in time, if this half has a second follower `j` of the other colour and the other half has two, `u` and `v`. -/
theorem hush (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 1) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (cl : w.1.col l = a) (cl' : w.1.col l' ≠ a) (hg : g ∈ halfOf (plc r α c s₀) b ∧ w.1.col g ≠ a) (low : gap w.1.col (plc r α c t) X g < 0)
    (hj : j ∈ halfOf (plc r α c s₀) b ∧ w.1.col j ≠ a) (gj : g ≠ j) (hu : u ∈ halfOf (plc r α c s₀) b' ∧ w.1.col u ≠ a) (hv : v ∈ halfOf (plc r α c s₀) b' ∧ w.1.col v ≠ a) (uv : u ≠ v)
    (hE : r.EpochsBetween (darkEpochs J N) t T) : False := by
  have Z := W.Z
  have D := Z.opn.duo
  obtain ⟨b1, b2⟩ := W.below1 ra
  have at0 : ∀ {γ i}, i ∈ halfOf (plc r α c s₀) γ → Inner w.1.n (plc r α c 0 i).1 ∧ Own γ (plc r α c 0 i).1 := fun {γ i} hi => by
    have h := Z.inner hi 0
    exact ⟨h, by rw [← D.column t h]; exact Z.own hi⟩
  obtain ⟨k, hk, kc⟩ := W.some
  rw [gap_below, b2 g hg.2] at low
  have g1 := (W.near (Z.inner hg.1 t)).1
  rw [b2 g hg.2] at g1
  have jy : (plc r α c t j).2 = X - 5 / 2 := by
    rcases W.symm.one_off hg.1 hg.2 hj.1 hj.2 gj with h | h
    · rw [b2 g hg.2] at h; linarith
    · rw [b2 j hj.2] at h; exact h
  exact Hush.ends (X := X) (h := (plc r α c t g).2) (g := g) (j := j)
    ⟨⟨rfl, by rw [W.symm.quiet ra hg.1 hg.2]⟩, ⟨jy, by rw [W.symm.quiet ra hj.1 hj.2]; exact jy⟩, fun i hi => W.low ra hi, ⟨by linarith, by linarith⟩, W.symm.lead, W.lead⟩ Z.opn
    (⟨ra, rank_other Z.card (.inl ⟨rfl, rfl⟩) W.am ra, cl, cl', ⟨(at0 hg.1).1, hg.2, (at0 hg.1).2⟩, ⟨(at0 hj.1).1, hj.2, (at0 hj.1).2⟩, ⟨(at0 hu.1).1, hu.2, (at0 hu.1).2⟩, ⟨(at0 hv.1).1, hv.2, (at0 hv.1).2⟩,
      ⟨D.inner 0 hk, kc⟩, gj, uv⟩ : Band r α c a b b' l l' g j u v k) Z.card hH hN hJ hE

end Field

namespace Field

/-- If a follower of another colour is off its row, those of the colour `a` are on their rows. -/
theorem flat (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (part : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ gap w.1.col (plc r α c t) X i ≠ 0) (hi : Inner w.1.n (plc r α c t i).1) (hc : w.1.col i = a) :
    (plc r α c t i).2 = X - below w.1.col i := by
  obtain ⟨q, hq, qc, q0⟩ := part
  by_contra h
  have h0 : gap w.1.col (plc r α c t) X i ≠ 0 := fun h' => h (by rw [gap_below] at h'; linarith)
  exact qc ((SevenLooseHalt.one_colour W.tm W.hp W.hI hi.foll hq.foll (lev_ne h0) (lev_ne q0)).trans hc)

/-- Few followers of a half have the colour `a` of rank `1`. -/
theorem few (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 1) : ∃ i j, ∀ k ∈ halfOf (plc r α c s₀) b', w.1.col k = a → k = i ∨ k = j := by
  obtain ⟨i, j, h⟩ := SevenLastLeadThin.Dips.few W.Z W.dips (W.below1 ra).1
  exact ⟨i, j, fun k hk hc => h k (W.Z.inner hk t) (W.Z.own hk) hc⟩

/-- **The leader `l'` of the colour `a` is at `X - 3/2` or higher and rests**, if the followers of the other colour in its half are on their rows: `SevenLastLeadOne.One.high` and `SevenLastLeadHues.lead_up`, with a follower off its row in
the other half. -/
theorem up (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 1) (part : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ gap w.1.col (plc r α c t) X i ≠ 0) (St : LeadStep r α c t)
    (cl : w.1.col l ≠ a) (cl' : w.1.col l' = a) (row' : ∀ k ∈ halfOf (plc r α c s₀) b', w.1.col k ≠ a → (plc r α c t k).2 = X - 5 / 2) : X - 3 / 2 ≤ (plc r α c t l').2 ∧ (tgt r α c t l').2 = (plc r α c t l').2 := by
  have Z := W.Z
  have D := Z.opn.duo
  have F := Z.side'.flow
  have tm := W.tm
  obtain ⟨b1, b2⟩ := W.below1 ra
  have h2 := W.home _ _ (D.lead' t)
  obtain ⟨m, hm, mc⟩ := W.hm'
  have hmi := Z.inner hm t
  have flat : ∀ {i}, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → (plc r α c t i).2 = X - 3 / 2 := fun hi hc => by rw [W.flat part hi hc, b1 _ hc]
  by_cases hex : ∃ g ∈ halfOf (plc r α c s₀) b', w.1.col g = a
  · obtain ⟨g, hg, hc⟩ := hex
    have R : SevenLastLeadOne.Rows (halfOf (plc r α c s₀) b') (below w.1.col) (far (plc r α c s₀) b') (fun g => (plc r α c t g).2) (fun g => (tgt r α c t g).2) X fun g => w.1.col g = a :=
      ⟨fun q hq h => by
        have h1 := flat (Z.inner hq t) h
        have h3 := W.deep (Z.inner hq t) h
        rw [b1 q h] at h3
        exact ⟨b1 q h, by simp only [h1]; linarith, by simp only [h1]; linarith, by linarith⟩, fun q hq h => ⟨b2 q h, row' q hq h⟩, fun i hi k hk ci ck h => by
        simp only [flat (Z.inner hi t) ci] at h; exact absurd h (lt_irrefl _)⟩
    have high : X - 7 / 12 ≤ (plc r α c t l').2 := by
      obtain ⟨q₀, lv, rs⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
      by_cases hs : ∃ q ∈ halfOf (plc r α c s₀) b', q ≠ ν' ∧ Sent r α c s₀ t q
      · obtain ⟨q, hq, qν, hs⟩ := hs
        obtain ⟨Y, V⟩ := lv q hq hs
        have h1 := V.low qν
        have h3 := (W.near (Z.inner F.mem t)).1
        linarith
      · push Not at hs
        have key : ∀ q ∈ halfOf (plc r α c s₀) b', w.1.col q = a → q = ν' := fun q hq h => by_contra fun h' => by
          have h1 := (W.near (Z.inner hq t)).1
          have h3 := W.deep (Z.inner hq t) h
          rw [rs q hq (hs q hq h')] at h3; linarith
        have hν := key g hg hc
        have mν : m ≠ ν' := fun h => mc (by rw [h, ← hν]; exact hc)
        have := SevenLastLeadOne.high_lone F Z.late R (by rw [← hν]; exact hc) hm mc fun w h1 h2 =>
          (unsent D Z.side' Z.still (fun v _ _ q hq => Z.inner hq v) hm (hs m hm mν) (rs m hm (hs m hm mν)) h1 h2).trans (row' m hm mc)
        linarith
    exact ⟨by linarith, SevenLastLeadOne.no_dive F Z.card Z.late R hm mc hg hc (by simp only [h2.1, offs_base D.b0', neg_zero]) (by simp only [h2.2, offs_base D.b0', neg_zero]) high⟩
  push Not at hex
  suffices high : X - 3 / 2 ≤ (plc r α c t l').2 by
    refine ⟨high, ?_⟩
    obtain ⟨q, hq, qν⟩ := Z.side'.ex
    exact SevenLastLeadHues.no_dive_two F Z.late hq qν (b2 _ (hex _ F.mem)) (row' q hq (hex _ hq)) Z.card (by simp only [h2.1, offs_base D.b0', neg_zero]) (by simp only [h2.2, offs_base D.b0', neg_zero]) high
  have rm := rank_other Z.card (.inl ⟨rfl, rfl⟩) W.am ra
  obtain ⟨k, hk, kc⟩ := W.some
  obtain ⟨γ, p₀, d₀, X₀, hp₀, -, -, hrest, hd₀, hI₀, hne, -⟩ := St
  obtain rfl : X₀ = X := SevenHaltSix.reads_eq tm (D.cells t) (by have := Z.eight; omega) D.even (SevenHaltSix.reads_of_final tm hp₀ hI₀) (SevenHaltSix.reads_of_final tm W.hp W.hI)
  have np : ∀ {f}, Foll w.1.n (plc r α c t f).1 → f ≠ p₀ := fun hf => ne_of tm hf hp₀
  have ra' : row X₀ (rk (palette w.1.col) a) = X₀ - 3 / 2 := by rw [ra]; unfold row; norm_num
  have g0 : ∀ {f}, f ∈ halfOf (plc r α c s₀) b' → gap w.1.col (plc r α c t) X₀ f = 0 := fun {f} hf => by rw [gap_below, row' f hf (hex f hf), b2 f (hex f hf)]; ring
  have hpl := SevenSeenOver.home_place tm (fun f hf => np hf) hI₀ (D.lead' t) h2.1
  by_cases hca : (if l' = p₀ then d₀ else w.1.col l') = a
  · rw [hca, ra'] at hpl
    rcases hpl with ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
    · exact h.ge
    · rw [h]; linarith
    · exact h
    · exact absurd (by rw [ite_eq_right (np hk.foll)]; exact kc) (h k hk.foll)
  by_contra low
  have hlp : l' = p₀ := by_contra fun h => hca (by rw [ite_eq_right h]; exact cl')
  subst hlp
  simp only [ite_true] at hca hpl
  have same : ∀ {i}, w.1.col i ≠ a → w.1.col i = d₀ := fun h => W.same (mem_palette _ _) hd₀ h hca
  have hy : (plc r α c t l').2 = row X₀ (rk (palette w.1.col) d₀) ∨ (plc r α c t l').2 = X₀ := by
    rcases hpl with ⟨h, -⟩ | h | ⟨-, -, f, hf, hfc, hC, h4⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · exfalso
      rw [ite_eq_right (np hf)] at hfc hC h4
      have hf' : f ∈ halfOf (plc r α c s₀) b' := (Z.split (inner_of tm hf)).resolve_left fun h => absurd (hC.2.1 _ (SevenSeenInside.mem_seenBy (np hmi.foll)) hmi.foll ((same mc).trans hfc.symm)) (not_le.2 (closer Z hm h))
      rw [off_gap_eq, g0 hf'] at h4; norm_num at h4
    · exact absurd (by rw [ite_eq_right (np hmi.foll)]; exact same mc) (h m hmi.foll)
  rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨-, -, -, hT⟩
  · exact hne (e2.trans hrest)
  have hin : ∀ b l, Leads (plc r α c t) b l → ¬ Outside b (plc r α c t l).1 := fun β q hq => by
    rw [(W.home β q hq).1]; unfold Outside
    rw [ite_eq_right (ne_zero D.n5 D.even hq.1), sub_self, mul_zero]; exact lt_irrefl _
  obtain ⟨zt, β', -, -, hz, -, hcase⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) hT (no_homeX fun β q hq => (W.home β q hq).1) (Z.opn.no_wait Z.le) hin hd₀ hI₀ ⟨m, hmi.foll, g0 hm⟩
  rcases hcase with ⟨h | ⟨b₁, l₁, hl₁, hb₁, h⟩, -⟩ | ⟨-, -, ⟨f, hf, hF, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩⟩
  · exact h h2.1
  · rcases D.third hl₁ with ⟨-, rfl⟩ | ⟨h', -⟩
    · exact h m hmi.foll ((same mc).trans (same cl).symm)
    · exact hb₁ h'
  · have hf' := inner_of tm hf
    rcases hF with ⟨ho, h1⟩ | ⟨ho, h1⟩
    · rw [g0 (Z.mem hf' ho)] at h1; norm_num at h1
    · have hfb : f ∈ halfOf (plc r α c s₀) b := (Z.split hf').resolve_right fun h => ho (Z.own h)
      rw [gap_below] at h1
      by_cases hfa : w.1.col f = a
      · linarith [W.flat part hf' hfa]
      · rcases W.symm.under hfb hfa with h | ⟨h, -⟩ <;> linarith
  · refine hne (hz.trans ?_)
    rw [h]; unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · rcases hy with hy | hy
    · exact h _ (rk_pos hd₀) (rk_le _ _) hy
    · exact low (by rw [hy]; linarith)

/-- **Rank `1`, the followers of the other colour in the half of the leader `l'` of the colour `a` are on their rows**: over in time, each even `n ≥ 8`. -/
theorem dim (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 1) (part : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ gap w.1.col (plc r α c t) X i ≠ 0) (St : LeadStep r α c t)
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (cl : w.1.col l ≠ a) (cl' : w.1.col l' = a)
    (row' : ∀ k ∈ halfOf (plc r α c s₀) b', w.1.col k ≠ a → (plc r α c t k).2 = X - 5 / 2) (hE : r.EpochsBetween (1 + darkEpochs J N) t T) : False := by
  have Z := W.Z
  have D := Z.opn.duo
  have tm := W.tm
  obtain ⟨b1, b2⟩ := W.below1 ra
  obtain ⟨high, rest⟩ := W.up ra part St cl cl' row'
  obtain ⟨g, hg, gmin⟩ := ((halfOf (plc r α c s₀) b).filter fun i => w.1.col i ≠ a).exists_min_image (fun i => far (plc r α c s₀) b i) (by
    obtain ⟨k, hk, hc⟩ := W.hm; exact ⟨k, Finset.mem_filter.2 ⟨hk, hc⟩⟩)
  obtain ⟨hg, gc⟩ := Finset.mem_filter.1 hg
  obtain ⟨j, hj, jc⟩ := W.hm'
  obtain ⟨k, hk, kc⟩ := W.some
  have hgi := Z.inner hg t
  have hji := Z.inner hj t
  have jg : j ≠ g := fun h => nown Z hg (Z.own (h ▸ hj))
  have near : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → i ≠ g → |(plc r α c t g).1 - b| < |(plc r α c t i).1 - b| := fun i hi hc hig => by
    rcases Z.split hi with h | h
    · rw [← Z.far_eq hg, ← Z.far_eq h]
      exact lt_of_le_of_ne (gmin i (Finset.mem_filter.2 ⟨h, hc⟩)) fun h' => hig (Z.side.flow.fan.key i h g hg h'.symm)
    · exact closer Z.symm hg h
  have M : SevenLastLeadHues.Mix r α c a b b' l l' g j k := ⟨ra, rank_other Z.card (.inl ⟨rfl, rfl⟩) W.am ra, cl, cl', ⟨D.inner 0 hgi, gc⟩, ⟨D.inner 0 hji, jc⟩, ⟨D.inner 0 hk, kc⟩, jg, by rw [← D.column t (D.inner 0 hgi)]; exact Z.own hg,
    by rw [← D.column t (D.inner 0 hji)]; exact Z.own hj, fun i hi hc h => by rw [← D.column t (D.inner 0 hgi), ← D.column t hi]; exact near i (D.inner t hi) hc h⟩
  have qt : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → tgt r α c t i = plc r α c t i := fun i hi hc => (Z.split hi).elim (fun h => W.symm.quiet ra h hc) fun h => W.quiet ra h hc
  have mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → i ≠ g → (plc r α c t i).2 = X - 5 / 2 := fun i hi hc hig => by
    rcases Z.split hi with h | h
    · rcases W.symm.under h hc with h' | ⟨-, h'⟩
      · rw [b2 i hc] at h'; exact h'
      · have h3 := h' g hg gc
        rw [Z.far_eq hg, Z.far_eq h] at h3
        exact absurd h3 (not_le.2 (near i hi hc hig))
    · exact row' i h hc
  have flat : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → (plc r α c t i).2 = X - 3 / 2 := fun i hi hc => by rw [W.flat part hi hc, b1 _ hc]
  have mg := W.near hgi
  rw [b2 g gc] at mg
  have mg : X - 11 / 4 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ X - 9 / 4 := ⟨by linarith [mg.1], by linarith [mg.2]⟩
  exact SevenLastLeadHues.Dim.ends (X := X) (g := g) (j := j) (k := k)
    ⟨⟨mu, mg, fun i hi hc => by rw [flat i hi hc]; linarith, .inr (flat k hk kc).le⟩, fun i hi hc h => by rw [qt i hi hc]; exact mu i hi hc h, by rw [qt g hgi gc]; exact mg,
      fun i hi hc => ⟨⟨(W.low ra hi).2, by have := W.deep hi hc; rw [b1 i hc] at this; linarith⟩, (W.low ra hi).1⟩, W.symm.lead, W.lead, .inl ⟨high, by rw [rest]; exact high⟩⟩ Z.opn M Z.card hH hN hJ hE

/-- **Rank `1`, what is left**: a follower of the other colour is under its row in the half of the leader `l'` of the colour `a`, and one half has only one follower of the other colour. -/
theorem left (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 1) (part : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ gap w.1.col (plc r α c t) X i ≠ 0) (St : LeadStep r α c t)
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (cl : w.1.col l ≠ a) (cl' : w.1.col l' = a)
    (hE : r.EpochsBetween (1 + darkEpochs J N) t T) : (∃ g ∈ halfOf (plc r α c s₀) b', w.1.col g ≠ a ∧ gap w.1.col (plc r α c t) X g < 0) ∧
      ((∃ i ∈ halfOf (plc r α c s₀) b, ∀ k ∈ halfOf (plc r α c s₀) b, w.1.col k ≠ a → k = i) ∨ ∃ i ∈ halfOf (plc r α c s₀) b', ∀ k ∈ halfOf (plc r α c s₀) b', w.1.col k ≠ a → k = i) := by
  obtain ⟨-, b2⟩ := W.below1 ra
  have deep : ∃ g ∈ halfOf (plc r α c s₀) b', w.1.col g ≠ a ∧ gap w.1.col (plc r α c t) X g < 0 := by
    by_contra hno
    push Not at hno
    refine W.dim ra part St hH hN hJ cl cl' (fun k hk hc => ?_) hE
    rcases W.under hk hc with h | ⟨h, -⟩
    · rw [b2 k hc] at h; exact h
    · have := hno k hk hc; rw [gap_below] at this; linarith
  refine ⟨deep, by_contra fun hno => ?_⟩
  obtain ⟨g, hg, gc, g0⟩ := deep
  obtain ⟨u, hu, uc⟩ := W.hm
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  obtain ⟨v, hv, vc, vu⟩ := h1 u hu
  obtain ⟨j, hj, jc, jg⟩ := h2 g hg
  exact W.symm.hush ra hH.symm hN hJ cl' cl ⟨hg, gc⟩ g0 ⟨hj, jc⟩ (Ne.symm jg) ⟨hu, uc⟩ ⟨hv, vc⟩ (Ne.symm vu) (epochs_fewer hE (by omega))

/-- For `n ≥ 10` each half has two followers of the other colour. -/
theorem wide (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) (ra : rk (palette w.1.col) a = 1) (n10 : 10 ≤ w.1.n) : ¬ ∃ i ∈ halfOf (plc r α c s₀) b', ∀ k ∈ halfOf (plc r α c s₀) b', w.1.col k ≠ a → k = i := by
  rintro ⟨i, -, h⟩
  obtain ⟨u, v, h'⟩ := W.few ra
  have h1 := half_four (W.Z.team le_rfl W.Z.late) W.Z.opn.duo.even n10 (W.Z.opn.duo.lead' t).1
  have h2 := Finset.card_le_card (show halfOf (plc r α c s₀) b' ⊆ {i, u, v} from fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hc : w.1.col k = a
    · exact .inr (h' k hk hc)
    · exact .inl (h k hk hc))
  have h3 := Finset.card_le_three (a := i) (b := u) (c := v)
  omega

/-- **Such a state is not over**: both leaders are at home, and some follower has its target more than `1/4` under its row (as `SevenLastLeadHues.Parted.not_over`). -/
theorem not_over (W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a) : ¬ Over r α c t := by
  have D := W.Z.opn.duo
  have tm := W.tm
  obtain ⟨i, hi, hc⟩ := W.some
  have h1 := (W.near hi).1
  have h3 := W.deep hi hc
  have home := fun β q hq => (W.home β q hq).1
  rintro (h | h | ⟨H, h, -⟩)
  · obtain ⟨-, -, Ξ, ⟨Sv, -⟩ | F, -⟩ := (Service.clean_iff D.n5 D.two w.2.2.2).1 h
    · rcases (Sv.foll i hi.foll).2 with ⟨h4, -⟩ | ⟨-, -, -, β', q, hq, ho, h5, -⟩
      · have h4 : tgt r α c t i = plc r α c t i := h4
        rw [h4] at h3; linarith
      · change plc r α c t q = signalFor w.1.col (plc r α c t) β' Ξ i at h5
        have z := (tm.way_facts (col := w.1.col) (Ξ := Ξ) hq.1 hi.foll ho zero_le_one le_rfl).2.2.2.2.2.1 (by rw [onWay_one, ← h5]; exact home _ _ hq)
        exact one_ne_zero z
    · have R : SevenHaltSix.Reads w.1.col (plc r α c t) Ξ := ⟨fun f hf h0 => by
          obtain ⟨β', q, hq, hq', hto, -⟩ := F.back f hf h0
          exact ⟨β', hq.1, fun k hk hkc => hq'.2.2 k hk (hkc.trans hq'.2.1), hto⟩, fun f g hf hg h1 h2 => (F.order g hg (.inl h2)).1 f hf (.inl h1)⟩
      obtain rfl : Ξ = X := SevenHaltSix.reads_eq tm (D.cells t) (by have := W.Z.eight; omega) D.even R (SevenHaltSix.reads_of_final tm W.hp W.hI)
      have h4 : |(tgt r α c t i).2 - rowOf w.1.col Ξ i| ≤ 1 / 4 := (F.foll i hi.foll).2.2
      rw [row_below] at h4
      linarith [(abs_le.1 h4).1]
  · have h4 : offs b (plc r α c t l).1 = 2 / 5 := (h b l (D.lead t)).1.1
    rw [home _ _ (D.lead t), offs_base D.b0] at h4; norm_num at h4
  · exact no_homeX home (SevenMixed.home_x.1 ⟨H, h⟩)

end Field

/-! ## 9. The smaller residual: `n = 8` only -/

/-- **Kind (B) as it is left**, one configuration: `Sinks` for a colour `a` of rank `1`; in the half of a leader of the colour `a` a follower of another colour is under its row; and one half has only one follower of another
colour than `a`. -/
structure Narrow (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (l l' : Fin w.1.n) (a : Fin w.1.m) (t : ℕ) : Prop where
  sinks : Sinks r α c X l l' a t
  ra : rk (palette w.1.col) a = 1
  deep : ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ ∃ g ∈ halfOf (plc r α c t) β, w.1.col g ≠ a ∧ gap w.1.col (plc r α c t) X g < 0
  thin : ∃ β, Base w.1.n β ∧ ∃ i ∈ halfOf (plc r α c t) β, ∀ k ∈ halfOf (plc r α c t) β, w.1.col k ≠ a → k = i

/-- **What is left of `LeadLoose`**: `n = 8`, and for the level of a final view kind (A) or `Narrow`.  A condition on one state. -/
def LeadEight (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  LeadLoose r α c b b' l l' t ∧ w.1.n = 8 ∧ ∃ X, Viewed r α c X t ∧ (Firsts r α c X t ∨ ∃ a, Narrow r α c X l l' a t)

/-- `LeadEight` is part of `LeadLoose`. -/
theorem LeadEight.loose (h : LeadEight r α c b b' l l' t) : LeadLoose r α c b b' l l' t := h.1

/-- **The step**: at a `Stop` with both leaders at home, `LeadLoose` is over in time, or it is `LeadEight`. -/
theorem over_or_leadEight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (two : TwoPending r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (St : LeadStep r α c t) (L : LeadLoose r α c b b' l l' t) (pres : Present r α c l l')
    (hE : r.EpochsBetween (twoEpochs J N) t T) : (∃ x ≤ T, Over r α c x) ∨ LeadEight r α c b b' l l' t := by
  by_cases hno : ∃ x ≤ T, Over r α c x
  · exact .inl hno
  right
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun x h1 h2 => hno ⟨x, h1, h2⟩⟩
  have st : s₀ ≤ t := S.root.trans S.late
  have JK := S.order fun β p h => by rw [(home β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  have E₁ : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold twoEpochs darkEpochs; omega)
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN E₁ st S.rest JK S.first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN E₁ st S.rest (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) S.first
  have Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T := ⟨O, n8, card, epochs_le hE, st, S₁, S', fun v h1 h2 => (JK v h1 h2).1, S.rest⟩
  have tm := Z.team st le_rfl
  have hne := L.1.2
  have ten : ¬ 10 ≤ w.1.n → w.1.n = 8 := fun h => by
    have := D.even
    rw [Nat.odd_iff] at this; omega
  obtain ⟨X, hv, hm, hm', A | ⟨a, B⟩⟩ := split L tm
  · exact ⟨L, ten fun h => A.none Z h hv, X, hv, .inl A⟩
  obtain ⟨β, p, d, hp, hd, hI⟩ := id hv
  have am : a ∈ palette w.1.col := by rcases B.ld with rfl | rfl <;> exact mem_palette _ _
  have some : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i = a := by
    rcases B.ld with h | h
    · obtain ⟨g, hg, hgc⟩ := pres l (.inl rfl)
      exact ⟨g, D.inner t hg, hgc.trans h.symm⟩
    · obtain ⟨g, hg, hgc⟩ := pres l' (.inr rfl)
      exact ⟨g, D.inner t hg, hgc.trans h.symm⟩
  have back : ∀ {γ k}, k ∈ halfOf (plc r α c t) γ → k ∈ halfOf (plc r α c s₀) γ := fun hk => (same_half (Z.team le_rfl st) tm).2 (mem_half.1 hk)
  have conv : ∀ {γ}, (∃ k ∈ halfOf (plc r α c t) γ, k ∉ offRows r α c X t) → ∃ k ∈ halfOf (plc r α c s₀) γ, w.1.col k ≠ a := fun {γ} ⟨k, hk, ho⟩ =>
    ⟨k, back hk, fun h => ho (B.off k (inner_of tm (mem_half.1 hk).1) h)⟩
  have W : Field r α c e b b' l l' ν ν' s₀ t T X β p d a := ⟨Z, S.loose.sink, two, home, fun R reach β p f k hp hf old hk kf k0 => stop_apart O Z.le S JK reach hp hf old hk kf k0, hp, hd, hI, am, B.off, some, conv hm, conv hm'⟩
  have ra : rk (palette w.1.col) a = 1 := by
    have h1 := rk_pos am
    have h2 := rk_le (palette w.1.col) a
    rw [card] at h2
    by_contra h
    have ra : rk (palette w.1.col) a = 2 := by omega
    obtain ⟨g, hg, hc⟩ := some
    rcases Z.split hg with h | h
    · exact W.symm.no_two ra B.part h hc
    · exact W.no_two ra B.part h hc
  have base := (D.lead t).1
  have base' := (D.lead' t).1
  have key : (∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ ∃ g ∈ halfOf (plc r α c s₀) β, w.1.col g ≠ a ∧ gap w.1.col (plc r α c t) X g < 0) ∧
      ((∃ i ∈ halfOf (plc r α c s₀) b, ∀ k ∈ halfOf (plc r α c s₀) b, w.1.col k ≠ a → k = i) ∨ ∃ i ∈ halfOf (plc r α c s₀) b', ∀ k ∈ halfOf (plc r α c s₀) b', w.1.col k ≠ a → k = i) := by
    rcases B.ld with h | h
    · obtain ⟨h1, h2⟩ := W.symm.left ra B.part St hH.symm hN hJ (fun h' => hne (h.symm.trans h'.symm)) h.symm hE
      exact ⟨⟨b, l, D.lead t, h.symm, h1⟩, h2.symm⟩
    · obtain ⟨h1, h2⟩ := W.left ra B.part St hH hN hJ (fun h' => hne (h'.trans h)) h.symm hE
      exact ⟨⟨b', l', D.lead' t, h.symm, h1⟩, h2⟩
  obtain ⟨⟨γ, q, hq, hqc, g, hg, gc, g0⟩, thin⟩ := key
  refine ⟨L, ten fun h => thin.elim (W.symm.wide ra h) (W.wide ra h), X, hv, .inr ⟨a, B, ra, ⟨γ, q, hq, hqc, g, at_t Z hg, gc, g0⟩, ?_⟩⟩
  rcases thin with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact ⟨b, base, i, at_t Z hi, fun k hk => h k (back hk)⟩
  · exact ⟨b', base', i, at_t Z hi, fun k hk => h k (back hk)⟩

/-- **`LeadLoose` for `n ≥ 10`** ends the start in time. -/
theorem over_of_leadLoose (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (two : TwoPending r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (St : LeadStep r α c t) (L : LeadLoose r α c b b' l l' t) (pres : Present r α c l l')
    (hE : r.EpochsBetween (twoEpochs J N) t T) : ∃ x ≤ T, Over r α c x :=
  (over_or_leadEight D (by omega) hF hH hN hJ card S two home St L pres hE).resolve_right fun h => by have := h.2.1; omega

/-! ## 10. The reductions -/

/-- The first part of `BareLoose`: `Astray` with a small half. -/
def BareAstray (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ Astray r α c s₀ t ∧ (SevenLastBareJoin.HomeSmall r α c b b' l l' t ∨ SevenLastBareJoin.HomeSmall r α c b' b l' l t)

/-- **What is left with two colours**: `BareLoose` with `LeadEight` in the place of `LeadLoose`. -/
def BareEight (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  BareAstray r α c b b' l l' s T ∨ ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧
    (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧ LeadEight r α c b b' l l' t ∧ Present r α c l l'

/-- `BareEight` is part of `BareLoose`. -/
theorem BareEight.loose (h : BareEight r α c b b' l l' s T) : BareLoose r α c b b' l l' s T := by
  rcases h with ⟨s₀, t, tT, S, h⟩ | ⟨s₀, t, tT, S, two, quiet, home, St, L, pres⟩
  exacts [⟨s₀, t, tT, S, .inl h⟩, ⟨s₀, t, tT, S, .inr ⟨two, quiet, home, St, L.loose, pres⟩⟩]

/-- For `n ≥ 10` only the `Astray` part is left. -/
theorem BareEight.astray (h : BareEight r α c b b' l l' s T) (n10 : 10 ≤ w.1.n) : BareAstray r α c b b' l l' s T :=
  h.resolve_right fun ⟨_, _, _, _, _, _, _, _, L, _⟩ => by have := L.2.1; omega

/-- The epochs of the reductions. -/
def eightEpochs (n κ : ℕ) (d H : ℝ) (J N S : ℕ) : ℕ := looseEpochs n κ d H J N S + twoEpochs J N

/-- **From a rest, every even `n ≥ 8`, two colours**: over in time, or `BareEight` at the first last step. -/
theorem over_or_bareEight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (hE : r.EpochsBetween (eightEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ x ≤ T, Over r α c x) ∨ BareEight r α c b b' l l' s T := by
  have left := fun T' => SevenLastLeadHues.over_or_bareLoose (T := T') D n8 hF hH hN hJ card K
  unfold eightEpochs at hE
  generalize looseEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨x, hx, h⟩ | ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩
  · exact .inl ⟨x, hx.trans T1, h⟩
  · exact .inr (.inl ⟨s₀, t, tT.trans T1, S, h⟩)
  · exact (over_or_leadEight D n8 hF hH hN hJ card S two home St L pres (epochs_earlier tT hE₂)).imp id fun h => .inr ⟨s₀, t, tT.trans T1, S, two, quiet, home, St, h, pres⟩

/-- **The same from the start of a run** in a frame with no leader outside at time `0`. -/
theorem start_or_bareEight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) (hE : r.EpochsBetween (eightEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ x ≤ T, Over r α c x) ∨ BareEight r α c b b' l l' 0 T := by
  have left := over_or_bareEight D n8 hF hH hN hJ card
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize eightEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

/-- **`start_or_bareLoose` without `LeadLoose`, every even `n ≥ 10`**: over in time, or the first last step is `Astray` with a small half. -/
theorem start_or_astray (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) (hE : r.EpochsBetween (eightEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ x ≤ T, Over r α c x) ∨ BareAstray r α c b b' l l' 0 T :=
  (start_or_bareEight D (by omega) hF hH hN hJ card W hE).imp id fun h => h.astray n10

end run
end SevenLastLeadLoose
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
