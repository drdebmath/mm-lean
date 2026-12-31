module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCutsWay

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `CutsWay` is cut to `CutsDown`

Hub task 7999, after 7982 (`SevenLastHomeOutCutsWay.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task (`l'` at its end with an old target outside, while a follower of its half that is shielded from both leaders goes down from
`H`) is closed: over in time, for every even `n ≥ 8` and any number of colours, so also for two.  Items (2) to (5) are open.  `CutsDown` is not shown to end, nor shown to be impossible.

## Results

In 1 to 3, `l'` is exactly at its end `(b', H)`, and its old target is outside, level with `H`; in 4 it is outside already.  A follower is *shielded* from a leader if another follower with the colour of that leader is nearer to its base (`CutsRestShield`).

1. **`cutsDown_ends`**: in `CutsWay`, if some follower of the half of `l'` is shielded from both leaders, the start is over in time (`2 + goneEpochs` epochs).
2. **`cutsDown_call`, `cutsDown_look`**: while `l'` waits at its end, a follower of the half of `l` that is called and gets a new target finds all nearer followers of its half exactly on their rows under `H`.
3. **`cutsDown_own`**: in a final view that moves a follower `i` of the half of `l`, the shielded follower `f` of the other half is exactly on its row, `i` obeys only its own leader `l`, and it goes to the row of the colour of `l` or up to `1/4` below it.
4. **`CutsDownSplit.ends`**: `l'` is outside, and two followers are strictly separated by a height, each with its target: over in time, whatever `l` does.
5. **`CutsDown`**, a condition on one state: `CutsWay` (a field, so the containment holds by definition); and `bare`: if `l'` is at its end with its target outside, no follower of its half is shielded from both leaders.  `cutsDown_of`: `CutsWay` is over in time, or it is
   `CutsDown` at the same time.  By `CutsDown.last_one`, if a follower of the half of `l` has the colour of `l`, a follower of the half of `l'` with the colour of `l'` is the farthest one of that half.
6. **`cutsDown_rising`, `cutsDown_rising_two`**: from `Rising`, over in time, or a `Reunion` or `CutsDown`; with exactly two colours only `CutsDown`.
7. **The residual** (`cutsDown_over_or_home`): `cutsWay_over_or_home` with `CutsDown` in place of `CutsWay`.  It is contained in the old one (`CutsDownHome.way`).

**What is smaller.**  In `CutsWay` with `l'` at its end and its target outside, a follower of its half that is shielded from both leaders could go down from `H` to `H - o/4` or lower.  Now there is no such follower.  The states taken out are over in time.  In an open run no
state is over, so these are not states that are over already.  No run that reaches one of them is given, and it is not shown that one exists.

## Why

* **`f` only goes down.**  While `l'` waits, `f` gets no new target (`cutsRest_still`).  In a final view of a follower of the half of `l` it is exactly on its row, so the level that is read never rises.
* **The half of `l`.**  All its followers are on `H` at the start, with targets within `1/4` of `H`.  It is shielded from `l'` by the follower that shields `f`.  So in a final view one of its followers moves only for `l`, as the closest one of the colour of `l`.
* **A follower `v` that rests on `H` until `l'` leaves** excludes every homecoming (`CutsRestAbove`).  `v` can move by a call, or by a final view.
* **A call.**  Since `l'` is at `(b', H)` and `l` is not above `H`, the open gate of the called follower shows the service on `H`.  `l` is on the ray for it, so the nearer followers are on their rows.  Then the nearest one, `g`, is `3/2` below `H`; by the first point it stays
  `1` or more below `H` (`CutsDownLow`), and `l'` leaves more than `3/4` above it (`CutsWayOut`).
* **A final view of `v`** is excluded if a nearer follower has the colour of `l`, or if a witness `q` of another colour is near `H` (`CutsDownCast`).  Else the three colours are `c, c`, colour of `l`, from the base outwards (`CutsDownOdd`).  Then the view that moves `v`
  needs `g` at least `3/4` below `H`, while `i` stays at most `1/4` below `H` (`CutsDownPart`): the two are apart, and no homecoming can come (`CutsDownSplit`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where it is named.  *Eight* is `n8 : 8 ≤ n`.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Epochs* is `hE`, the number of epochs that is named in the last column.  *Hues* is `hu` (two followers have different colours).  *Wait* is
`W : CutsDownWait` (`l'` is at `(b', H)` with the target `P`, and `f` does not go up); *Out* is `P0` (`P` is outside, at the height `H`).  *Shielded* is `hf` (`f` is in the half of `l'`), `h1`, `h2` (`f` is shielded from `l` and from `l'`).  *Base* is `C : CutsDownBase` (Shielded, and
`g` is in the half of `l`).  *Home* is `home` (both leaders are on their base columns), with `tm : Team`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`cutsDown_over_or_home`** | Duo, Eight, `hF : IsFrame`, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders exactly on their base columns at `t`), `off` (the target of a leader is off its base column), Epochs | PROVED: over in time, or `CutsDownHome` for one of the two leaders; `cutsDownHomeEpochs` |
| `CutsDownHome.way`, `CutsDownBack.way`, `CutsDownLeaves.way` | `h`, the new residual | PROVED: contained in `CutsWayHome`, `CutsWayBack`, `CutsWayLeaves` |
| `cutsDownBack_of`, `cutsDownLeaves_of` | `h : CutsWayBack` (`CutsWayLeaves`) up to `T₁`, Open, Eight, Low, Epochs from `T₁` | PROVED: `CutsDownBack` (`CutsDownLeaves`); `1 + (1 + goneEpochs)` |
| **`cutsDown_rising_two`** | Open, Eight, `h2` (exactly two colours), Low, `h : Rising` at `s`, Epochs | PROVED: `CutsDown` at some `u`; `cutsDownRisingEpochs` |
| **`cutsDown_rising`** | Open, Eight, Low, `h : Rising` at `s`, Epochs | PROVED: `Reunion` or `CutsDown` at some `u`; `cutsDownRisingEpochs` |
| `CutsDown.last_one` | `h : CutsDown` at `t`, Duo, `p`, `o` (`l'` is at its end with its target outside), `hi`, `ci` (`i` is in the half of `l` and has its colour), `hj`, `cj` (`j` is in the half of `l'` and has its colour), `hf` (`f` is in the half of `l'`) | PROVED: `f` is not farther than `j` |
| **`cutsDown_of`** | `h : CutsWay` at `t`, Open, Eight, Low, Epochs | PROVED: `CutsDown` at `t`; `1 + (1 + goneEpochs)` |
| **`cutsDown_ends`** | `h : CutsWay` at `t`, Open, Eight, `p`, `o` (`l'` is at its end with its target outside), Shielded, Low, Epochs | PROVED: contradiction, so over in time; `1 + (1 + goneEpochs)` |
| `cutsDown_cast` | `h : CutsWay` at `t`, Duo, Eight, `tm : Team`, Shielded | PROVED: followers for `CutsDownCast` or `CutsDownOdd` exist |
| `cutsDown_cast_shield` | Duo, Shielded, `hv`, `sh` (`v` is in the half of `l` and shielded from `l`) | PROVED |
| `cutsDown_three`, `cutsDown_dist` | Duo, `tm : Team`; Eight, or two different followers `i`, `j` of the half of `l` | PROVED |
| **`cutsDown_cast_ends`** | Open, Hues, `C : CutsDownCast`, Wait and `S : CutsDownHigh` at `s`, Out, Low, Epochs | PROVED: contradiction; `1 + (1 + goneEpochs)` |
| **`cutsDown_odd_ends`** | Open, Hues, `C : CutsDownOdd`, Wait and `S : CutsDownPair` at `s`, Out, Low, Epochs | PROVED: contradiction; `1 + (1 + goneEpochs)` |
| `cutsDown_wait_ends` | Open, Base, `hv`, `hi` (`v`, `i` are followers), Wait at `s`, Out, `S0`, `next`, `leave` (a condition that lasts during the wait and gives `CutsDownGone` after it), Low, Epochs | PROVED: contradiction; `1 + (1 + goneEpochs)` |
| `CutsDownLow.leaves` | `S : CutsDownLow`, Open, `ht`, `hg` (`g` is in the half of `l`), Out, `h`, `m` (`l'` is outside at the height `H` with the target `P`) | PROVED: `CutsWayOut` |
| **`CutsDownSplit.ends`** | `S : CutsDownSplit` at `s`, Open, `hg`, `hi` (`g`, `i` are followers), Low, Epochs | PROVED: contradiction; `goneEpochs` |
| `CutsDownSplit.next` | `S : CutsDownSplit`, Open, `ht`, `hg`, `hi` | PROVED, one event |
| `CutsDownPair.next`, `CutsDownPart.next` | the state, Wait, Open, `ht`, Hues, `C : CutsDownOdd` | PROVED, one event |
| `CutsDownHigh.next` | `S : CutsDownHigh`, Wait, Open, `ht`, Hues, `C : CutsDownCast` | PROVED, one event |
| `CutsDownHigh.rests`, `CutsDownHigh.stays` | `S : CutsDownHigh`, Wait, Open, `ht`, `C : CutsDownCast` | PROVED, one event |
| `CutsDownLow.next` | `S : CutsDownLow`, Wait, Open, `ht`, Base | PROVED, one event |
| `CutsDownWait.next`, `CutsDownWait.near` | Wait, Open, `ht`, Base; for `near` also `h` (the target of `g` is at most `1/4` above it) | PROVED, one event |
| `CutsDownWait.above`, `CutsDownWait.below` | Wait, Open, `ht`, `h` (the bound `y` holds), `fin` (final views keep it), `hg`; for `above` also `L : CutsDownLead`, `hv`, `vH` (a follower is at most `1/2` below `H`), `hj`, `gj` (`j` is farther than `g`) | PROVED, one event |
| `CutsDownOdd.shown`, `CutsDownOdd.sees` | `C : CutsDownOdd`, Duo, Home, `hl` (the follower looks); for `shown` also `hj`, `jv` (`j` is in the half of `l` and is not `v`) | PROVED, one look |
| `cutsDown_falls` | `u` (as `h` of `near`), `h` (`g` is on its row under `H`), `z` (`l` is inside) | PROVED: `CutsDownLow` |
| `CutsDownLead.next` | `S : CutsDownLead`, Open, `ht`, Hues, `pl` (`l'` is at its end), `hv`, `vH` (a follower is at most `1/2` below `H`) | PROVED, one event |
| **`cutsDown_own`** | Duo, Home, Shielded, `hi` (`i` is in the half of `l`), `hl` (`i` looks) | PROVED, one look |
| **`cutsDown_look`** | Open, `ht`, `pl`, `hi`, `hl` | PROVED, one look |
| `cutsDown_other`, `cutsDown_ne` | Duo, `hf`, `h2`, `hi`; two followers of the two halves | PROVED |
| `cutsDown_rows`, `cutsDown_row_eq` | two rows under one height that are close | PROVED: numbers |
| **`cutsDown_call`** | `h : Team`, `hc : Cells`, `ho` (`n` is even), `n6 : 6 ≤ n`, `hl`, `hl'` (the leaders), `pl`, `low` (`l` is not above `H`), `hv`, `vH` (a follower is at most `1/2` below `H`), `hi`, `own`, `k1`, `k2`, `hs`, `others` (the call of `i`), `hT`, `hz` (`i` gets a new target) | PROVED, one look |
| `cutsDown_final` | `h : Team`, `ho`, `hi`, `hT`, `home`, `sh` (from each leader `i` is shielded, or it is `l`, the leader of the half of `i`) | PROVED, one look |
| `cutsDown_view` | `h : Team`, `ho`, `hi`, `hT`, `home` | PROVED, one look |
| `CutsDownBase`, `CutsDownCast`, `CutsDownOdd`, `CutsDownWait`, `CutsDownHigh`, `CutsDownLow`, `CutsDownPair`, `CutsDownPart`, `CutsDownLead`, `CutsDownSplit`, `CutsDownGone`, `CutsDown`, `CutsDownLeaves`, `CutsDownBack`, `CutsDownHome`, `cutsDownRisingEpochs`, `cutsDownHomeEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Proofs that are repeated.**  `cutsDown_view` follows `cutsRest_view` of `SevenLastHomeOutCutsRest.lean`, with another last fact; section 6 follows section 5 of `SevenLastHomeOutCutsWay.lean` with the new state.  The files before this one are accepted and were not changed.

**Not covered here.**

* **`CutsDown`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none.  In `CutsDown` there are left:
  - `l'` at its end with an old target `o` outside, `0 < o ≤ 2/5`, an old target of a follower that does not fit, and no follower of the half of `l'` shielded from both leaders (item (2)).  What blocks: the proof here uses `f` to bound the level that is read, and its shield to
    keep the half of `l` from obeying `l'`; both are missing;
  - `l'` at rest at its end, and an old target of a follower that does not fit (item (3));
  - `l'` at its end with an old target inside, or straight down (while its half does not hold `H`);
  - `l'` strictly inside, with any target at most `2/5` outside, or not outside (item (3)).

  If the half of `l` is not `Mixed`, the look may still be one of `l'` with a follower more than `1/4` below `H` (item (4)); it is closed only together with the case of 1.
* **A run that reaches `CutsWay` or `CutsDown`** (item (5)): none is given.
* **`Reunion`**: taken over from `SevenLastHomeOutHalf.lean`; its own task.
* **`Inside`**: taken over as it is; its own task.
* **A false start** (`SomeFalse`), of either leader, taken over as it is; and `Falsely`, with the leaders `Apart` and the half of `l` not `Mixed`.
* **`OldFoll`**, an old target of a follower, taken over as it is; its own task.
* Whether `CutsDownBack` occurs at a first last step.
* **The target of `l'` strictly inside at `t`**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; its own task.  If the targets of both leaders are off their base columns, `CutsDownHome` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutCutsDown

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeOld (in_of_snd)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll)
open SevenLastHomeOutFalse (Mixed)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutArrived (Rising Inside breaks_at)
open SevenLastHomeOutHalf (Reunion)
open SevenLastHomeOutRegained (no_signal_home)
open SevenLastHomeOutCuts
open SevenLastHomeOutCutsEnd (Outward high_ends course_level row_under)
open SevenLastHomeOutCutsLast (CutsLast)
open SevenLastHomeOutCutsRest
open SevenLastHomeOutCutsWay
open SevenLastHomeOutSpoiled (Spoils Stays)
open SevenLastHomeOutHalfway (Crew Middle)

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ H b b' Ξ : ℝ} {i l l' v : Fin n} {k : ℕ} {z : ℝ × ℝ}

/-- **One look of a follower while the leaders are on their base columns**: `cutsRest_view`, with another last fact.  If the follower gives a last signal upwards (`0 < s`), then the leader that it calls is not the one of its own half. -/
theorem cutsDown_view (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧ |s| ≤ 1 / 4 ∧
      (s ≠ 0 → ∃ β p, Leads x β p ∧ col p = a ∧ (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) ∧ (0 < s → ¬ Own β (x i).1)) := by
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
  have needs : ∀ β, Needs n (palette col) W X (x i).1 a β → ∃ p, Leads x β p ∧ col p = a ∧
      (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) := by
    rintro β ⟨hβ, hcl, q, hq, q1, q2, -⟩
    rw [hWd] at hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · have q1 : (x i).1 = β := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq
      have q1 : (x p).1 = β := q1
      have nr : Near (x p).1 β := by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num
      exact ⟨p, ⟨hβ, wide_of_near nr⟩, q2, fun k hk hf hc => hcl _ (mem hk) hf hc⟩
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
  rcases hS with ⟨⟨⟨β', hN⟩, -⟩, ⟨-, ⟨-, ht⟩ | ⟨no, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
  · exact .inr ⟨a, _, V, β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), by norm_num [abs_of_pos], fun _ => by
      obtain ⟨p, h1, h2, h3⟩ := needs β' hN
      exact ⟨β', p, h1, h2, h3, fun h => absurd h (by norm_num)⟩⟩
  · exact .inr ⟨a, _, V, β, 1 / 4, b0, b1, aim _ (by rw [ht]), by norm_num [abs_of_pos], fun _ => by
      obtain ⟨p, h1, h2, h3⟩ := needs β' hN
      exact ⟨β', p, h1, h2, h3, fun _ h => no ⟨β', hN, h⟩⟩⟩
  · exact .inl (stay ht)
  · exact .inr ⟨a, _, V, β, 0, b0, b1, aim _ (by rw [ht, add_zero]), by norm_num, fun h => absurd rfl h⟩


/-- **A follower that is shielded from the leader of the other half** keeps its height in a look with the leaders on their base columns, or it is the closest follower of the colour of its own leader (`col p`), it reads this colour as its own, and goes towards
the row of this colour or `1/4` below it. -/
theorem cutsDown_final (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (sh : ∀ β p, Leads x β p → CutsRestShade x col β p i ∨ (Own β (x i).1 ∧ p = l)) :
    z.2 = (x i).2 ∨ ∃ X, Views col x i (col l) X ∧ (∃ β, Leads x β l ∧ ∀ k, k ≠ i → Foll n (x k).1 → col k = col l → |(x i).1 - β| ≤ |(x k).1 - β|) ∧
      ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) (col l)) + s - (x i).2) ∧ -(1 / 4) ≤ s ∧ s ≤ 0 := by
  rcases cutsDown_view h ho hi hT home with hz | ⟨a, X, V, β, s, b0, b1, ez, s1, hs⟩
  · exact .inl (by rw [hz])
  have own : ∀ β p, Leads x β p → col p = a → (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) → Own β (x i).1 ∧ p = l := fun β p hp hc K => by
    rcases sh β p hp with ⟨j, j1, j2, j3, j4⟩ | h
    · exact absurd (K j j1 j2 (j3.trans hc)) (not_le.2 j4)
    · exact h
  have main : ∀ β p, Leads x β p → col p = a → (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) → s ≤ 0 →
      z.2 = (x i).2 ∨ ∃ X, Views col x i (col l) X ∧ (∃ β, Leads x β l ∧ ∀ k, k ≠ i → Foll n (x k).1 → col k = col l → |(x i).1 - β| ≤ |(x k).1 - β|) ∧
      ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) (col l)) + s - (x i).2) ∧ -(1 / 4) ≤ s ∧ s ≤ 0 := by
    intro γ p hp hc K s0
    obtain ⟨-, rfl⟩ := own γ p hp hc K
    subst hc
    exact .inr ⟨X, V, ⟨γ, hp, K⟩, β, s, b0, b1, ez, (abs_le.1 s1).1, s0⟩
  by_cases h0 : s = 0
  · by_cases g0 : (x i).2 - row X (rk (palette col) a) = 0
    · left
      rw [ez, h0, add_zero, show row X (rk (palette col) a) - (x i).2 = 0 by linarith]; ring
    · obtain ⟨γ, p, hp, hc, -, K⟩ := V.own.2 g0
      exact main γ p hp hc K h0.le
  · obtain ⟨γ, p, hp, hc, K, up⟩ := hs h0
    exact main γ p hp hc K (not_lt.1 fun h => up h (own γ p hp hc K).1)

/-- **A call beside a leader at its end.**  `l'` is exactly at `(b', H)`; `l` is strictly inside and not above `H`, exactly on a signal point for the follower `i` of its half; `i` gets a new target; and some follower is at most `1/2` below `H`.  Then all followers that are
nearer to `b` than `i` are exactly on their rows under `H`. -/
theorem cutsDown_call (h : Team x col e) (hc : Settle.Cells x e) (ho : ¬ Odd n) (n6 : 6 ≤ n) (hl : Leads x b l) (hl' : Leads x b' l') (pl : x l' = (b', H)) (low : (x l).2 ≤ H) (hv : Foll n (x v).1) (vH : H - 1 / 2 ≤ (x v).2)
    (hi : Foll n (x i).1) (own : Own b (x i).1) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hs : x l = sig n (palette col).card b Ξ (x i).1 k)
    (others : ∀ g, Foll n (x g).1 → Own b (x g).1 → g ≠ i → (x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g) (hT : Turn col x i ρ z) (hz : z ≠ x i) :
    ∀ g, Foll n (x g).1 → Own b (x g).1 → |(x g).1 - b| < |(x i).1 - b| → (x g).2 = rowOf col H g := by
  have n5 := h.n5
  have fol : ∀ {j}, Foll n (x j).1 → SevenRowGroups.Fol e j := fun hj => (SevenRowGroups.fol_iff n5 hc).2 (inner_of h hj)
  have at' : ∀ {j}, Foll n (x j).1 → (x j).1 = SevenRowGroups.colOf e j := fun hj => SevenRowGroups.at_col n5 hc (fol hj)
  have C : SevenPoor.Called e col x b i Ξ k := by
    refine ⟨hl.1, ⟨fol hi, by rw [← at' hi]; exact own⟩, k1, k2, ⟨l, hl, by rw [hs, at' hi]⟩, fun g gi hg => ?_⟩
    have hg' := (SevenRowGroups.fol_iff n5 hc).1 hg.1
    exact others g hg'.foll (by rw [at' hg'.foll]; exact hg.2) gi
  obtain ⟨S, Y, hV, hP, hX⟩ := SevenLooseOver.gate_of_move n5 ho hc C hT hz
  have hY := SevenPoor.one_height n6 ho hc C hV hP hX
  have b0 := SevenRowGroups.ne_zero n5 ho hl.1
  have b0' := SevenRowGroups.ne_zero n5 ho hl'.1
  obtain ⟨s1, s2, s3, s4⟩ := SevenRowGroups.sig_point (Ξ := Ξ) n5 ho hl.1 (h.onCol hi) own hi k1 k2
  rw [← hs] at s1 s2 s3 s4
  -- the level is `H`
  have eH : Ξ = H := by
    rcases hX with hX | hX
    · obtain ⟨c, hcS, -⟩ := hV.all l'
      rcases hX.2.2 b' hl'.1 _ hcS hl'.2 with q | ⟨q, hq, hqf, hqo, ⟨s, -, -, q1, q2⟩, -⟩
      · have q : (x l').2 - (x i).2 = Y := congrArg Prod.snd q
        rw [pl] at q
        simp only at q
        linarith
      · obtain ⟨j, ej, -⟩ := hV.back q hq
        have on : OnCol n q.1.1 := by rw [ej]; exact h.onCol (by rw [ej] at hqf; exact hqf)
        have no : (sigOf n (palette col) b' Y q).1 ≠ b' := SevenMixed.sig_off hl'.1 on hqo hqf (rk_pos (hP q hq)) (rk_le _ _)
        have q1 : (x l').1 - b' = s * ((sigOf n (palette col) b' Y q).1 - b') := q1
        rw [pl, sub_self] at q1
        have s0 : s = 0 := (mul_eq_zero.1 q1.symm).resolve_right (sub_ne_zero.2 no)
        have q2 : (x l').2 - (x i).2 - Y = s * ((sigOf n (palette col) b' Y q).2 - Y) := q2
        rw [s0, pl] at q2
        simp only at q2
        linarith
    · exfalso
      obtain ⟨c, hcS, -⟩ := hV.all v
      have q := (abs_le.1 (hX.1 _ hcS hv).1).2
      have q : (x v).2 - (x i).2 - (Y - ((rk (palette col) c : ℝ) + 1 / 2)) ≤ 1 / 4 := q
      have k0 : (1 : ℝ) ≤ rk (palette col) c := by exact_mod_cast rk_pos (hP _ hcS)
      linarith
  -- `l` is on the ray for `i`
  rcases SevenLooseOver.view_reach b0 hl s1 hV hX with q | ⟨q, hq, hqf, hqo, ⟨s, u0, u1, q1, q2⟩, near⟩
  · exfalso
    have q : (x l).1 = b := congrArg Prod.fst q
    rw [q, offs_base b0] at s1
    exact lt_irrefl _ s1
  obtain ⟨j, ej, -⟩ := hV.back q hq
  have fj : Foll n (x j).1 := by rw [ej] at hqf; exact hqf
  have oj : Own b (x j).1 := by rw [ej] at hqo; exact hqo
  have sg : sigOf n (palette col) b Y q = sig n (palette col).card b Y (x j).1 (rk (palette col) q.2) := by unfold sigOf; rw [ej]
  obtain ⟨-, -, -, t4⟩ := SevenRowGroups.sig_point (Ξ := Y) n5 ho hl.1 (h.onCol fj) oj fj (rk_pos (hP q hq)) (rk_le (palette col) q.2)
  rw [sg] at q1 q2
  have q1 : (x l).1 - b = s * ((sig n (palette col).card b Y (x j).1 (rk (palette col) q.2)).1 - b) := q1
  have q2 : (x l).2 - (x i).2 - Y = s * ((sig n (palette col).card b Y (x j).1 (rk (palette col) q.2)).2 - Y) := q2
  have q3 : offs b (x l).1 = s * offs b (sig n (palette col).card b Y (x j).1 (rk (palette col) q.2)).1 := by rw [SevenReturns.offs_end b0, SevenReturns.offs_end b0, q1]; ring
  have q4 : Ξ - (x l).2 = s * (Y - (sig n (palette col).card b Y (x j).1 (rk (palette col) q.2)).2) := by linarith
  have u2 : s = 1 := by
    have : s ^ 2 = 1 := by
      rw [q3, q4] at s4
      linear_combination 9 * s4 - 9 * s ^ 2 * t4
    nlinarith
  rw [u2, one_mul] at q1 q2
  have ep : sig n (palette col).card b Ξ (SevenRowGroups.colOf e i) k = sig n (palette col).card b Ξ (SevenRowGroups.colOf e j) (rk (palette col) q.2) := by
    have e1 := SevenRowGroups.sig_shift (n := n) (palette col).card b Ξ (x i).2 (x j).1 (rk (palette col) q.2)
    rw [← at' hi, ← at' fj, ← hs]
    rw [← hY] at e1
    have a1 := congrArg Prod.fst e1
    have a2 := congrArg Prod.snd e1
    simp only at a1 a2
    exact Prod.ext (by linarith) (by linarith)
  obtain ⟨-, rfl, -⟩ := SevenPoor.sig_eq (col := col) hl.1 C.mem ⟨fol fj, by rw [← at' fj]; exact oj⟩ ⟨k1, k2⟩ ⟨rk_pos (hP q hq), rk_le _ _⟩ ep
  intro g gf go gn
  obtain ⟨c, gS, gc⟩ := hV.all g
  have gc := gc (inner_of h gf) fun h => by rw [h] at gn; exact lt_irrefl _ gn
  subst gc
  have R := near _ gS gf go (by rw [ej]; exact gn)
  have R : (x g).2 - (x i).2 = Y - ((rk (palette col) (col g) : ℝ) + 1 / 2) := R
  show (x g).2 = H - ((rk (palette col) (col g) : ℝ) + 1 / 2)
  linarith

/-- Two rows under one height that are less than `1` apart are one row. -/
theorem cutsDown_row_eq {X : ℝ} (h : |rowOf col X i - rowOf col X l| < 1) : rowOf col X i = rowOf col X l := by
  unfold rowOf row at h ⊢
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have a1 : rk (palette col) (col i) < rk (palette col) (col l) + 1 := by exact_mod_cast (by linarith : (rk (palette col) (col i) : ℝ) < rk (palette col) (col l) + 1)
  have a2 : rk (palette col) (col l) < rk (palette col) (col i) + 1 := by exact_mod_cast (by linarith : (rk (palette col) (col l) : ℝ) < rk (palette col) (col i) + 1)
  rw [(by omega : rk (palette col) (col i) = rk (palette col) (col l))]

/-- If the rows of two robots under one height are both within `1/4` of `H`, the robots have one colour. -/
theorem cutsDown_rows {X : ℝ} (h1 : |H - rowOf col X l| ≤ 1 / 4) (h2 : |rowOf col X i - H| ≤ 1 / 4) : col i = col l := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  have e := cutsDown_row_eq (abs_lt.2 ⟨by linarith, by linarith⟩ : |rowOf col X i - rowOf col X l| < 1)
  unfold rowOf row at e
  exact rk_inj (mem_palette col i) (mem_palette col l) (by exact_mod_cast (by linarith : (rk (palette col) (col i) : ℝ) = rk (palette col) (col l)))

end static
section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j v q : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B X : ℝ} {P : ℝ × ℝ}

/-! ## 2. Looks of the half of `l`, while `l'` waits at its end -/

/-- A follower that is shielded from `l'` in the half of `l'` shields the whole half of `l` from `l'`. -/
theorem cutsDown_other (D : Duo r α c e b b' l l') (hf : InHalf r α c b' f) (h2 : CutsRestShield r α c b' l' f) (hi : InHalf r α c b i) : CutsRestShield r α c b' l' i := by
  obtain ⟨j, -, j2, j3, j4⟩ := h2
  have on : ∀ {g}, Fo r α c g → OnCol w.1.n (plc r α c 0 g).1 := fun hg => ⟨e _, (e _).2, Settle.inner_at D.n5 (D.cells 0) hg⟩
  exact cutsRest_shield D.symm ⟨j2, by_contra fun h => lt_asymm j4 (own_closer (D.lead' 0).1 (on hf.1) hf.2 h)⟩ j3 hi

/-- No follower is in both halves. -/
theorem cutsDown_ne (D : Duo r α c e b b' l l') (hi : InHalf r α c b i) (hj : InHalf r α c b' j) : i ≠ j := fun h =>
  D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e i, (e i).2, Settle.inner_at D.n5 (D.cells 0) hi.1⟩ hi.2 (h ▸ hj.2))

/-- **A look of a follower of the half of `l`, while `l'` is at its end**: it stays, or both leaders are on their base columns, or it is called: then it does not go up, `l` is strictly inside, and if some follower is at most `1/2` below `H` and `l` is not above `H`, then all followers
that are nearer to `b` are on their rows under `H`. -/
theorem cutsDown_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (pl : plc r α c t l' = (b', H)) (hi : InHalf r α c b i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ (Team (plc r α c t) w.1.col e ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
      ((tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ offs b (plc r α c t l).1 < 0 ∧ ∀ v, Fo r α c v → H - 1 / 2 ≤ (plc r α c t v).2 → (plc r α c t l).2 ≤ H →
        ∀ g, InHalf r α c b g → |(plc r α c 0 g).1 - b| < |(plc r α c 0 i).1 - b| → (plc r α c t g).2 = rowOf w.1.col H g) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi.1
  have z' : offs b' (plc r α c t l').1 = 0 := by rw [pl]; exact offs_base D.b0'
  by_cases st : tgt r α c (t + 1) i = plc r α c t i
  · exact .inl (by rw [st])
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · exact absurd (SevenLastHomeOutRising.home_stay hi' hT hH.choose_spec) st
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact absurd (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z) st
  have tm := SevenLastMono.team_in D z z'.le
  have own : Own b (plc r α c t i).1 := by rw [D.column t hi.1]; exact hi.2
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | h | ⟨β, p, hp, ho, Ξ, k, k1, k2, hs, others, -, -, z2⟩
  · exact absurd h st
  · exact .inr (.inl ⟨tm, h⟩)
  · right; right
    obtain rfl := own_unique hp.1 (D.lead t).1 (tm.onCol hi'.foll) ho own
    obtain rfl := Settle.lead_one D.n5 (D.cells t) hp (D.lead t)
    have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at sg
    refine ⟨z2, sg, fun v hv vH low g hg gn => ?_⟩
    exact cutsDown_call tm (D.cells t) D.even (by have := D.n5; have := D.even; rcases Nat.lt_or_ge w.1.n 6 with h | h
                                                  · exact absurd ⟨2, by omega⟩ D.even
                                                  · exact h) hp (D.lead' t) pl low (D.inner t hv).foll vH hi'.foll own k1 k2 hs others hT st g (D.inner t hg.1).foll
      (by rw [D.column t hg.1]; exact hg.2) (by rw [D.column t hg.1, D.column t hi.1]; exact gn)

/-- **A final view of a follower `i` of the half of `l`**, beside a follower `f` of the half of `l'` that is shielded from both leaders: `i` keeps its height; or `f` is exactly on its row under `X`, `i` is the closest one with the colour of `l`, within `1/4` of the row
of this colour, and goes towards it or up to `1/4` below it; and each other follower of the half of `l` is exactly on its row, or it has the colour of `l` and is not farther than `i`. -/
theorem cutsDown_own (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (hf : InHalf r α c b' f)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b' l' f) (hi : InHalf r α c b i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ ∃ X, (plc r α c t f).2 = rowOf w.1.col X f ∧
      (∀ k, k ≠ i → Fo r α c k → w.1.col k = w.1.col l → |(plc r α c 0 i).1 - b| ≤ |(plc r α c 0 k).1 - b|) ∧ |(plc r α c t i).2 - rowOf w.1.col X l| ≤ 1 / 4 ∧
      (∀ j, InHalf r α c b j → j ≠ i → (plc r α c t j).2 = rowOf w.1.col X j ∨ (w.1.col j = w.1.col l ∧ |(plc r α c 0 j).1 - b| ≤ |(plc r α c 0 i).1 - b|)) ∧
      ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + β * (rowOf w.1.col X l + s - (plc r α c t i).2) ∧ -(1 / 4) ≤ s ∧ s ≤ 0 := by
  have fo : ∀ {j}, Fo r α c j → Foll w.1.n (plc r α c t j).1 := fun hj => (D.inner t hj).foll
  have col0 : ∀ {j}, Fo r α c j → (plc r α c t j).1 = (plc r α c 0 j).1 := fun hj => D.column t hj
  have base : ∀ {β}, Leads (plc r α c t) β l → β = b := fun h => tm.lead_base h (D.lead t)
  rcases cutsDown_final (l := l) tm D.even (fo hi.1) (D.look hl).2.2 home (fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨by rw [col0 hi.1]; exact hi.2, rfl⟩
    · exact .inl ((cutsDown_other D hf h2 hi).shade D hi.1 t)) with h | ⟨X, V, ⟨β, hβ, K⟩, m⟩
  · exact .inl h
  obtain rfl := base hβ
  have K : ∀ k, k ≠ i → Fo r α c k → w.1.col k = w.1.col l → |(plc r α c 0 i).1 - β| ≤ |(plc r α c 0 k).1 - β| := fun k k1 k2 k3 => by
    have := K k k1 (fo k2) k3
    rwa [col0 hi.1, col0 k2] at this
  refine .inr ⟨X, ?_, K, V.own.1, fun j hj ji => ?_, m⟩
  · by_contra h0
    obtain ⟨γ, p, hp, pc, -, C, C'⟩ := (V.others f (cutsDown_ne D hi hf).symm (fo hf.1)).2 (sub_ne_zero.2 h0)
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨j, j1, j2, j3, j4⟩ := h1
      by_cases ji : j = i
      · subst ji
        have := C' pc
        rw [col0 hf.1, col0 hi.1] at this
        linarith
      · have := C j ji (fo j2) (j3.trans pc)
        rw [col0 hf.1, col0 j2] at this
        linarith
    · obtain ⟨j, j1, j2, j3, j4⟩ := h2
      have on : OnCol w.1.n (plc r α c 0 f).1 := ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) hf.1⟩
      have hj : InHalf r α c γ j := ⟨j2, by_contra fun h => lt_asymm j4 (own_closer (D.lead' 0).1 on hf.2 h)⟩
      have := C j (cutsDown_ne D hi hj).symm (fo j2) (j3.trans pc)
      rw [col0 hf.1, col0 j2] at this
      linarith
  · by_cases h0 : gap w.1.col (plc r α c t) X j = 0
    · exact .inl (sub_eq_zero.1 h0)
    obtain ⟨γ, p, hp, pc, -, C, C'⟩ := (V.others j ji (fo hj.1)).2 h0
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := C' pc
      rw [col0 hj.1, col0 hi.1] at this
      exact .inr ⟨pc.symm, this⟩
    · exfalso
      obtain ⟨k, k1, k2, k3, k4⟩ := h2
      have on : OnCol w.1.n (plc r α c 0 f).1 := ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) hf.1⟩
      have hk : InHalf r α c γ k := ⟨k2, by_contra fun h => lt_asymm k4 (own_closer (D.lead' 0).1 on hf.2 h)⟩
      have q := C k (cutsDown_ne D hi hk).symm (fo k2) (k3.trans pc)
      rw [col0 hj.1, col0 k2] at q
      have on' : OnCol w.1.n (plc r α c 0 k).1 := ⟨e k, (e k).2, Settle.inner_at D.n5 (D.cells 0) k2⟩
      exact absurd q (not_le.2 (own_closer (D.lead' 0).1 on' hk.2 fun h => cutsDown_ne D hj ⟨hj.1, h⟩ rfl))

/-- **If `l` or its target is inside, neither is above `H`.** -/
def CutsDownLead (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  offs b (plc r α c t l).1 < 0 ∨ offs b (tgt r α c t l).1 < 0 → (plc r α c t l).2 ≤ H ∧ (tgt r α c t l).2 ≤ H

/-- **One event for `l`**, while `l'` is at its end and a follower `v` is at most `1/2` below `H`: a good view that sends `l` inside is one of the service on `H`. -/
theorem CutsDownLead.next (S : CutsDownLead r α c b H l t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hu : Hues r α c) (pl : plc r α c t l' = (b', H)) (hv : Fo r α c v)
    (vH : H - 1 / 2 ≤ (plc r α c t v).2) : CutsDownLead r α c b H l (t + 1) := by
  have D := O.duo
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · have k1 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
    have k2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
    intro h
    rw [e2] at h ⊢
    have h' : offs b (plc r α c t l).1 < 0 ∨ offs b (tgt r α c t l).1 < 0 := by
      by_contra h0
      push Not at h0
      rcases h with h | h
      · rw [k1] at h
        nlinarith [mul_nonneg b0 h0.2, mul_nonneg (sub_nonneg.2 b1) h0.1]
      · linarith [h0.2]
    obtain ⟨a1, a2⟩ := S h'
    refine ⟨?_, a2⟩
    rw [k2]
    nlinarith [mul_nonneg b0 (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1)]
  intro h
  rw [e1] at h ⊢
  by_cases hH : ∃ X, HomeX (plc r α c t) X
  · exfalso
    obtain ⟨X, hX⟩ := hH
    have a1 := (hX.2.1 b l (D.lead t)).1.1
    have a2 := (SevenLastHomeOutBack.look_home D.symm hl hX).1.1.1
    rcases h with h | h <;> linarith
  by_cases hS : Snd w.1.col (plc r α c t) l
  swap
  · obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, hS⟩
    have a1 : offs b (plc r α c t l).1 < 0 := by
      by_contra h0
      have := (le_min (by norm_num) (not_lt.1 h0)).trans m1
      rcases h with h | h <;> linarith
    have a2 := (S (.inl a1)).1
    exact ⟨a2, m2.trans a2⟩
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have kv : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col v) := by exact_mod_cast rk_pos (mem_palette w.1.col v)
  by_cases fin : ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l a) X
  · exfalso
    obtain ⟨a, ha, X, hF⟩ := fin
    rcases lt_or_ge (offs b (plc r α c t l).1) 0 with a1 | a1
    · obtain ⟨rows, -, disc, -⟩ := SevenLastInsideOld.ray_of_final tm (D.cells t) D.even (D.lead t) (D.lead t) a1 hF
      have h3 : (plc r α c t v).2 - rowOf w.1.col X v = 0 := rows v (D.inner t hv).foll
      have h4 := (S (.inl a1)).1
      have h5 : rowOf w.1.col X v = X - ((rk (palette w.1.col) (w.1.col v) : ℝ) + 1 / 2) := rfl
      nlinarith [sq_nonneg (offs b (plc r α c t l).1)]
    · have hx : (plc r α c t l).1 = b := SevenReturns.offs_inj D.b0 ((le_antisymm z a1).trans (offs_base D.b0).symm)
      have h0 : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = 0 := by
        obtain ⟨f, f', h1, h2, ne⟩ := hu
        by_contra h0
        push Not at h0
        have mem : ∀ {j}, Fo r α c j → (plc r α c t j, w.1.col j) ∈ SevenSeenInside.seenBy w.1.col (plc r α c t) l a := fun hj =>
          SevenSeenInside.mem_seenBy (SevenLooseHalt.ne_of tm (D.inner t hj).foll (D.lead t))
        have f1 := (D.inner t h1).foll
        have f2 := (D.inner t h2).foll
        exact ne (((hF.1 _ (mem h2) f2).2 (h0 f' f2)).1 _ (mem h1) f1 (h0 f f1))
      obtain ⟨zt, s, -, -, ez, -, h'⟩ := SevenSeenOver.lead_go tm D.even (D.lead t) hT hH (O.no_wait ht) (fun γ q hq => by
        rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [SevenLastHomeOld.not_out D.b0 z, SevenLastHomeOld.not_out D.b0' z']) ha hF h0
      have h1 : zt.1 = b := by rcases h' with ⟨-, h'⟩ | ⟨-, h', -⟩ <;> [rw [h']; exact h']
      have h2 : (tgt r α c (t + 1) l).1 = b := by
        rw [ez]; show (plc r α c t l).1 + s * (zt.1 - (plc r α c t l).1) = b
        rw [h1, hx]; ring
      rw [h2, hx, offs_base D.b0] at h
      rcases h with h | h <;> exact lt_irrefl _ h
  obtain ⟨a, ha, -, X, hI | hF⟩ := id hS
  swap
  · exact absurd ⟨a, ha, X, hF⟩ fin
  obtain ⟨h1, h2⟩ := SevenLastHomeOutRest.serve_top tm (D.lead t) hI (D.lead' t) (by rw [pl])
  rw [pl] at h1
  obtain rfl : H = X := h1
  refine ⟨h2, ?_⟩
  obtain ⟨Sv, -⟩ := SevenSeenService.lead_look tm (D.lead t) hT hI fin
  obtain ⟨f, hf, hfo, x, y, -, -, y0, -, -, ey, -⟩ := Sv.lead b l (D.lead t)
  rw [Function.update_self] at ey
  have sg := (SevenRowGroups.sig_point (Ξ := H) D.n5 D.even (D.lead t).1 (tm.onCol hf) hfo hf (rk_pos (mem_palette w.1.col f)) (rk_le _ _)).2.1
  have ey := congrArg Prod.snd ey
  have ey : (tgt r α c (t + 1) l).2 = H + y * ((sig w.1.n (palette w.1.col).card b H (plc r α c t f).1 (rk (palette w.1.col) (w.1.col f))).2 - H) := ey
  rw [ey]
  nlinarith [mul_nonneg y0 (sub_nonneg.2 sg.le)]

/-! ## 3. The state while `l'` waits at its end -/

/-- **What is fixed in the run**: `f`, in the half of `l'`, is shielded from both leaders; and `g` is in the half of `l`. -/
structure CutsDownBase (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g : Fin w.1.n) : Prop where
  foll : InHalf r α c b' f
  sh : CutsRestShield r α c b l f
  sh' : CutsRestShield r α c b' l' f
  near : InHalf r α c b g

/-- **First kind of colours**: `CutsDownBase`; `v` is in the half of `l`, farther from `b` than `g`; and `v` is shielded from `l`, or there is a witness: a third follower `q` of this half, farther than `g`, whose colour is not the one of `l`; and if `v` has the colour of
`l`, then `q` is nearer than `v`. -/
structure CutsDownCast (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g v q : Fin w.1.n) : Prop extends CutsDownBase r α c b b' l l' f g where
  mem : InHalf r α c b v
  lt : |(plc r α c 0 g).1 - b| < |(plc r α c 0 v).1 - b|
  kind : CutsRestShield r α c b l v ∨ ((InHalf r α c b q ∧ q ≠ v) ∧ |(plc r α c 0 g).1 - b| < |(plc r α c 0 q).1 - b| ∧ w.1.col q ≠ w.1.col l ∧
    (w.1.col v = w.1.col l → |(plc r α c 0 q).1 - b| < |(plc r α c 0 v).1 - b|))

/-- **Second kind of colours**: `CutsDownBase`; `g`, `v`, `i` are in the half of `l`, from its base outwards; `g` and `v` have one colour, which is not the one of `l`; and `i` has the colour of `l`. -/
structure CutsDownOdd (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g v i : Fin w.1.n) : Prop extends CutsDownBase r α c b b' l l' f g where
  mem : InHalf r α c b v
  mem' : InHalf r α c b i
  lt : |(plc r α c 0 g).1 - b| < |(plc r α c 0 v).1 - b|
  lt' : |(plc r α c 0 v).1 - b| < |(plc r α c 0 i).1 - b|
  same : w.1.col g = w.1.col v
  ne : w.1.col v ≠ w.1.col l
  own : w.1.col i = w.1.col l

/-- **`l'` waits** at its end `(b', H)` with its target `P`, and `f` does not go up. -/
structure CutsDownWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (l' f : Fin w.1.n) (P : ℝ × ℝ) (t : ℕ) : Prop where
  place : plc r α c t l' = (b', H)
  aim : tgt r α c t l' = P
  down : (tgt r α c t f).2 ≤ (plc r α c t f).2

/-- **First state**: `v` rests on `H`, the witness is within `1/4` of `H`, the target of `g` is at most `1/4` above it, and `l` is not inside above `H`. -/
structure CutsDownHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l g v q : Fin w.1.n) (t : ℕ) : Prop where
  rest : (plc r α c t v).2 = H ∧ (tgt r α c t v).2 = H
  band : CutsRestShield r α c b l v ∨ (|(plc r α c t q).2 - H| ≤ 1 / 4 ∧ |(tgt r α c t q).2 - H| ≤ 1 / 4)
  up : (tgt r α c t g).2 ≤ (plc r α c t g).2 + 1 / 4
  lead : CutsDownLead r α c b H l t

/-- **Second state**: `g` is `1` or more below `H` with its target, and stays so, since the row of the colour of `l` that is read by the height of `f` is `1` or more below `H` too, or `g` is `5/4` or more below `H`; and `l` does not go in. -/
structure CutsDownLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l f g : Fin w.1.n) (t : ℕ) : Prop where
  low : (plc r α c t g).2 ≤ H - 1 ∧ (tgt r α c t g).2 ≤ H - 1
  level : ((plc r α c t g).2 ≤ H - 5 / 4 ∧ (tgt r α c t g).2 ≤ H - 5 / 4) ∨
    (plc r α c t f).2 + rk (palette w.1.col) (w.1.col f) - rk (palette w.1.col) (w.1.col l) ≤ H - 1
  out : Outward r α c b l t

/-- **One event for `f`**: it does not go up. -/
theorem CutsDownWait.next (S : CutsDownWait r α c b' H l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : CutsDownBase r α c b b' l l' f g) :
    (tgt r α c (t + 1) f).2 ≤ (plc r α c (t + 1) f).2 ∧ (plc r α c (t + 1) f).2 ≤ (plc r α c t f).2 := by
  have h := S.down
  rcases O.duo.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have k : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [e1]; rfl
    rw [e2, k]
    constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)]
  · rw [e1]; exact ⟨(cutsRest_still O ht S.place C.foll C.sh C.sh' hl).le, le_rfl⟩

/-- **One event for `v`** in the first state: it still rests on `H`, or `g` is on its row under `H` and `l` is inside. -/
theorem CutsDownHigh.rests (S : CutsDownHigh r α c b H l g v q t) (W : CutsDownWait r α c b' H l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : CutsDownCast r α c b b' l l' f g v q) :
    ((plc r α c (t + 1) v).2 = H ∧ (tgt r α c (t + 1) v).2 = H) ∨ ((plc r α c t g).2 = rowOf w.1.col H g ∧ offs b (plc r α c t l).1 < 0) := by
  have D := O.duo
  obtain ⟨h1, h2⟩ := S.rest
  rcases D.one t v with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · left
    have k : (plc r α c (t + 1) v).2 = (plc r α c t v).2 + β * ((tgt r α c t v).2 - (plc r α c t v).2) := by rw [e1]; rfl
    rw [e2, k, h1, h2]; exact ⟨by ring, rfl⟩
  rw [e1]
  rcases cutsDown_look O ht W.place C.mem hl with h | ⟨tm, home⟩ | ⟨-, z, h⟩
  · exact .inl ⟨h1, h.trans h1⟩
  swap
  · exact .inr ⟨h v C.mem.1 (by linarith) (S.lead (.inl z)).1 g C.near C.lt, z⟩
  left
  refine ⟨h1, ?_⟩
  rcases cutsDown_own D tm home C.foll C.sh C.sh' C.mem hl with h | ⟨X, -, K, own, others, -⟩
  · exact h.trans h1
  exfalso
  rcases C.kind with ⟨j, j1, j2, j3, j4⟩ | ⟨⟨k1, k2⟩, -, k4, -⟩
  · exact absurd (K j j1 j2 j3) (not_le.2 j4)
  rcases S.band with ⟨j, j1, j2, j3, j4⟩ | ⟨m1, -⟩
  · exact absurd (K j j1 j2 j3) (not_le.2 j4)
  rcases others q k1 k2 with h | ⟨h, -⟩
  · refine k4 ?_
    rw [h] at m1
    rw [h1] at own
    exact cutsDown_rows own m1
  · exact k4 h

/-- **One event for the witness** in the first state. -/
theorem CutsDownHigh.stays (S : CutsDownHigh r α c b H l g v q t) (W : CutsDownWait r α c b' H l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : CutsDownCast r α c b b' l l' f g v q) :
    (CutsRestShield r α c b l v ∨ (|(plc r α c (t + 1) q).2 - H| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) q).2 - H| ≤ 1 / 4)) ∨ ((plc r α c t g).2 = rowOf w.1.col H g ∧ offs b (plc r α c t l).1 < 0) := by
  have D := O.duo
  rcases C.kind with h | ⟨⟨k1, k2⟩, k3, k4, k5⟩
  · exact .inl (.inl h)
  rcases S.band with h | ⟨m1, m2⟩
  · exact .inl (.inl h)
  rcases D.one t q with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · refine .inl (.inr ?_)
    have k : (plc r α c (t + 1) q).2 = (plc r α c t q).2 + β * ((tgt r α c t q).2 - (plc r α c t q).2) := by rw [e1]; rfl
    refine ⟨?_, by rw [e2]; exact m2⟩
    obtain ⟨a1, a2⟩ := abs_le.1 m1
    obtain ⟨a3, a4⟩ := abs_le.1 m2
    have b1' := sub_nonneg.2 b1
    rw [k]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [e1]
  rcases cutsDown_look O ht W.place k1 hl with h | ⟨tm, home⟩ | ⟨-, z, h⟩
  · exact .inl (.inr ⟨m1, by rw [h]; exact m1⟩)
  swap
  · exact .inr ⟨h v C.mem.1 (by linarith [S.rest.1]) (S.lead (.inl z)).1 g C.near k3, z⟩
  refine .inl (.inr ⟨m1, ?_⟩)
  rcases cutsDown_own D tm home C.foll C.sh C.sh' k1 hl with h | ⟨X, -, -, own, others, β, s, b0, b1, ez, s0, s1⟩
  · rw [h]; exact m1
  rcases others v C.mem k2.symm with h | ⟨h, h'⟩
  swap
  · exact absurd h' (not_le.2 (k5 h))
  rw [S.rest.1] at h
  obtain ⟨a1, a2⟩ := abs_le.1 own
  obtain ⟨a3, a4⟩ := abs_le.1 m1
  have e : rowOf w.1.col X v = rowOf w.1.col X l := by
    refine cutsDown_row_eq ?_
    rw [← h]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  rw [e] at h
  rw [← h] at ez
  have b1' := sub_nonneg.2 b1
  rw [ez]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- **One event for the target of `g`**: it stays at most `1/4` above `g`. -/
theorem CutsDownWait.near (W : CutsDownWait r α c b' H l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : CutsDownBase r α c b b' l l' f g)
    (h : (tgt r α c t g).2 ≤ (plc r α c t g).2 + 1 / 4) : (tgt r α c (t + 1) g).2 ≤ (plc r α c (t + 1) g).2 + 1 / 4 := by
  have D := O.duo
  rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have k : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
    rw [e2, k]
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)]
  rw [e1]
  rcases cutsDown_look O ht W.place C.near hl with h | ⟨tm, home⟩ | ⟨h, -⟩
  · linarith
  · rcases cutsDown_own D tm home C.foll C.sh C.sh' C.near hl with h | ⟨X, -, -, own, -, β, s, b0, b1, ez, s0, s1⟩
    · linarith
    · have a1 := (abs_le.1 own).1
      rw [ez]
      nlinarith [mul_nonneg b0 (by linarith : 0 ≤ 1 / 4 - (rowOf w.1.col X l + s - (plc r α c t g).2))]
  · linarith

/-- **The second state starts** when `g` is on its row under `H` and `l` is inside. -/
theorem cutsDown_falls (u : (tgt r α c t g).2 ≤ (plc r α c t g).2 + 1 / 4) (h : (plc r α c t g).2 = rowOf w.1.col H g) (z : offs b (plc r α c t l).1 < 0) :
    CutsDownLow r α c b H l f g t := by
  have k := row_under (w := w) H g
  exact ⟨⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩, fun h => absurd h z.le.not_gt⟩

/-- **One event in the second state.** -/
theorem CutsDownLow.next (S : CutsDownLow r α c b H l f g t) (W : CutsDownWait r α c b' H l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : CutsDownBase r α c b b' l l' f g) :
    CutsDownLow r α c b H l f g (t + 1) := by
  have D := O.duo
  obtain ⟨p1, p2⟩ := S.low
  have dn := (W.next O ht C).2
  have nh : ¬ ∃ X, HomeX (plc r α c t) X := fun ⟨X, hX⟩ => by
    have a1 := hX.1 g (D.inner t C.near.1)
    have a2 := (hX.2.1 b' l' (D.lead' t)).2
    rw [W.place] at a2
    simp only [offs_base D.b0'] at a2
    linarith
  have out := cutsRest_outward S.out D nh
  have keep : (plc r α c (t + 1) f).2 + rk (palette w.1.col) (w.1.col f) - rk (palette w.1.col) (w.1.col l) ≤
      (plc r α c t f).2 + rk (palette w.1.col) (w.1.col f) - rk (palette w.1.col) (w.1.col l) := by linarith
  have mix : ∀ {β y p z : ℝ}, 0 ≤ β → β ≤ 1 → p ≤ y → z ≤ y → p + β * (z - p) ≤ y := fun b0 b1 h1 h2 => by
    nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
  rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have k : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
    refine ⟨by rw [e2, k]; exact ⟨mix b0 b1 p1 p2, p2⟩, ?_, out⟩
    rw [e2, k]
    exact S.level.imp (fun ⟨h1, h2⟩ => ⟨mix b0 b1 h1 h2, h2⟩) keep.trans
  have sink : (tgt r α c (t + 1) g).2 ≤ (plc r α c t g).2 → CutsDownLow r α c b H l f g (t + 1) := fun h => by
    refine ⟨by rw [e1]; exact ⟨p1, h.trans p1⟩, ?_, out⟩
    rw [e1]
    exact S.level.imp (fun ⟨h1, _⟩ => ⟨h1, h.trans h1⟩) id
  rcases cutsDown_look O ht W.place C.near hl with h | ⟨tm, home⟩ | ⟨h, -⟩
  · exact sink h.le
  swap
  · exact sink h
  rcases cutsDown_own D tm home C.foll C.sh C.sh' C.near hl with h | ⟨X, ef, -, own, -, β, s, b0, b1, ez, s0, s1⟩
  · exact sink h.le
  have a1 := (abs_le.1 own).1
  have r1 : rowOf w.1.col X f = X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) := rfl
  have r2 : rowOf w.1.col X l = X - ((rk (palette w.1.col) (w.1.col l) : ℝ) + 1 / 2) := rfl
  have lv : (plc r α c t f).2 + rk (palette w.1.col) (w.1.col f) - rk (palette w.1.col) (w.1.col l) ≤ H - 1 := by
    rcases S.level with ⟨h, -⟩ | h
    · linarith
    · exact h
  exact ⟨by rw [e1, ez]; exact ⟨p1, mix b0 b1 p1 (by linarith)⟩, .inr (keep.trans lv), out⟩

/-- **One event in the first state**: it lasts, but for the place of `l'`, or the second state holds already. -/
theorem CutsDownHigh.next (S : CutsDownHigh r α c b H l g v q t) (W : CutsDownWait r α c b' H l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hu : Hues r α c) (C : CutsDownCast r α c b b' l l' f g v q) :
    CutsDownHigh r α c b H l g v q (t + 1) ∨ CutsDownLow r α c b H l f g t := by
  rcases S.rests W O ht C with h1 | ⟨h, z⟩
  swap
  · exact .inr (cutsDown_falls S.up h z)
  rcases S.stays W O ht C with h2 | ⟨h, z⟩
  swap
  · exact .inr (cutsDown_falls S.up h z)
  exact .inl ⟨h1, h2, W.near O ht C.toCutsDownBase S.up, S.lead.next O ht hu W.place C.mem.1 (by linarith [S.rest.1])⟩

/-- **First state for the second kind of colours**: `v` rests on `H`; `g` and its target are not above `H`; `i` and its target are at most `1/4` below `H`; the target of `g` is at most `1/4` above it, and not above it if the row of its colour is under the one of the
colour of `l`; and `l` is not inside above `H`. -/
structure CutsDownPair (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l g v i : Fin w.1.n) (t : ℕ) : Prop where
  rest : (plc r α c t v).2 = H ∧ (tgt r α c t v).2 = H
  top : (plc r α c t g).2 ≤ H ∧ (tgt r α c t g).2 ≤ H
  high : H - 1 / 4 ≤ (plc r α c t i).2 ∧ H - 1 / 4 ≤ (tgt r α c t i).2
  up : (tgt r α c t g).2 ≤ (plc r α c t g).2 + 1 / 4
  sink : rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col v) → (tgt r α c t g).2 ≤ (plc r α c t g).2
  lead : CutsDownLead r α c b H l t

/-- **Second state for the second kind of colours**: `g` is `3/4` or more below `H`, `v` at most `1/2` and `i` at most `1/4`, each with its target; and the row of the colour of `g` and `v` is under the one of the colour of `l`. -/
structure CutsDownPart (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l g v i : Fin w.1.n) (t : ℕ) : Prop where
  rank : rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col v)
  low : (plc r α c t g).2 ≤ H - 3 / 4 ∧ (tgt r α c t g).2 ≤ H - 3 / 4
  mid : H - 1 / 2 ≤ (plc r α c t v).2 ∧ H - 1 / 2 ≤ (tgt r α c t v).2
  high : H - 1 / 4 ≤ (plc r α c t i).2 ∧ H - 1 / 4 ≤ (tgt r α c t i).2
  up : (tgt r α c t g).2 ≤ (plc r α c t g).2 + 1 / 4
  lead : CutsDownLead r α c b H l t

/-- **One event for a follower `j` of the half of `l`** beside a bound `y` that its place and its target keep: it is enough to look at its final views, if `g` is nearer to `b` than `j`; or else `g` is on its row under `H` and `l` is inside. -/
theorem CutsDownWait.above {y : ℝ} (W : CutsDownWait r α c b' H l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (L : CutsDownLead r α c b H l t) (hv : Fo r α c v) (vH : H - 1 / 2 ≤ (plc r α c t v).2)
    (hg : InHalf r α c b g) (hj : InHalf r α c b j) (gj : |(plc r α c 0 g).1 - b| < |(plc r α c 0 j).1 - b|) (h : y ≤ (plc r α c t j).2 ∧ y ≤ (tgt r α c t j).2)
    (fin : r.Looks t j → Team (plc r α c t) w.1.col e → (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) → y ≤ (tgt r α c (t + 1) j).2) :
    (y ≤ (plc r α c (t + 1) j).2 ∧ y ≤ (tgt r α c (t + 1) j).2) ∨ ((plc r α c t g).2 = rowOf w.1.col H g ∧ offs b (plc r α c t l).1 < 0) := by
  have D := O.duo
  obtain ⟨h1, h2⟩ := h
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have k : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
    rw [e2, k]
    exact .inl ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)], h2⟩
  rw [e1]
  rcases cutsDown_look O ht W.place hj hl with h | ⟨tm, home⟩ | ⟨-, z, h⟩
  · exact .inl ⟨h1, by rw [h]; exact h1⟩
  · exact .inl ⟨h1, fin hl tm home⟩
  · exact .inr ⟨h v hv vH (L (.inl z)).1 g hg gj, z⟩

/-- **One event for `g`** beside an upper bound `y`. -/
theorem CutsDownWait.below {y : ℝ} (W : CutsDownWait r α c b' H l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : InHalf r α c b g) (h : (plc r α c t g).2 ≤ y ∧ (tgt r α c t g).2 ≤ y)
    (fin : r.Looks t g → Team (plc r α c t) w.1.col e → (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) → (tgt r α c (t + 1) g).2 ≤ y) :
    (plc r α c (t + 1) g).2 ≤ y ∧ (tgt r α c (t + 1) g).2 ≤ y := by
  obtain ⟨h1, h2⟩ := h
  rcases O.duo.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have k : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
    rw [e2, k]
    exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)], h2⟩
  rw [e1]
  rcases cutsDown_look O ht W.place hg hl with h | ⟨tm, home⟩ | ⟨h, -⟩
  · exact ⟨h1, by rw [h]; exact h1⟩
  · exact ⟨h1, fin hl tm home⟩
  · exact ⟨h1, h.trans h1⟩

/-- **What `v` shows to `g` and to `i`** for the second kind of colours: in a final view of one of them that does not keep the height, `v` is exactly on its row, and the row of the colour of `l` is `d` above it, where `d` is the difference of the ranks. -/
theorem CutsDownOdd.shown (C : CutsDownOdd r α c b b' l l' f g v i) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hj : InHalf r α c b j) (jv : v ≠ j) (hl : r.Looks t j) :
    (tgt r α c (t + 1) j).2 = (plc r α c t j).2 ∨ ∃ A, A = (plc r α c t v).2 + rk (palette w.1.col) (w.1.col v) - rk (palette w.1.col) (w.1.col l) ∧ |(plc r α c t j).2 - A| ≤ 1 / 4 ∧
      ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (t + 1) j).2 = (plc r α c t j).2 + β * (A + s - (plc r α c t j).2) ∧ -(1 / 4) ≤ s ∧ s ≤ 0 := by
  rcases cutsDown_own D tm home C.foll C.sh C.sh' hj hl with h | ⟨X, -, -, own, others, m⟩
  · exact .inl h
  rcases others v C.mem jv with h | ⟨h, -⟩
  · refine .inr ⟨_, ?_, own, m⟩
    rw [h]; unfold rowOf row; ring
  · exact absurd h C.ne

/-- **What `g` and `i` show to `v`** for the second kind of colours: in a final view of `v` that does not keep the height, `i` is exactly on the row of the colour of `l`, and `g` is exactly on its row, which is `d` below. -/
theorem CutsDownOdd.sees (C : CutsDownOdd r α c b b' l l' f g v i) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hl : r.Looks t v) :
    (tgt r α c (t + 1) v).2 = (plc r α c t v).2 ∨ ((plc r α c t i).2 = (plc r α c t g).2 + rk (palette w.1.col) (w.1.col v) - rk (palette w.1.col) (w.1.col l) ∧ |(plc r α c t v).2 - (plc r α c t i).2| ≤ 1 / 4 ∧
      ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (t + 1) v).2 = (plc r α c t v).2 + β * ((plc r α c t i).2 + s - (plc r α c t v).2) ∧ -(1 / 4) ≤ s ∧ s ≤ 0) := by
  have ne : ∀ {i j}, |(plc r α c 0 i).1 - b| < |(plc r α c 0 j).1 - b| → i ≠ j := fun h e' => by rw [e'] at h; exact lt_irrefl _ h
  rcases cutsDown_own D tm home C.foll C.sh C.sh' C.mem hl with h | ⟨X, -, -, own, others, m⟩
  · exact .inl h
  right
  have h1 : (plc r α c t i).2 = rowOf w.1.col X l := by
    rcases others i C.mem' (ne C.lt').symm with h | ⟨-, h⟩
    · rw [h]; unfold rowOf; rw [C.own]
    · exact absurd h (not_le.2 C.lt')
  have h2 : (plc r α c t g).2 = rowOf w.1.col X v := by
    rcases others g C.near (ne C.lt) with h | ⟨h, -⟩
    · rw [h]; unfold rowOf; rw [C.same]
    · exact absurd (C.same.symm.trans h) C.ne
  rw [h1, h2]
  exact ⟨by unfold rowOf row; ring, own, m⟩

/-- **One event in the first state**: it lasts, or the state `CutsDownPart` or `CutsDownLow` holds already. -/
theorem CutsDownPair.next (S : CutsDownPair r α c b H l g v i t) (W : CutsDownWait r α c b' H l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hu : Hues r α c) (C : CutsDownOdd r α c b b' l l' f g v i) :
    CutsDownPair r α c b H l g v i (t + 1) ∨ CutsDownPart r α c b H l g v i t ∨ CutsDownLow r α c b H l f g t := by
  have D := O.duo
  have ne : ∀ {i j}, |(plc r α c 0 i).1 - b| < |(plc r α c 0 j).1 - b| → i ≠ j := fun h e' => by rw [e'] at h; exact lt_irrefl _ h
  obtain ⟨h1, h2⟩ := S.rest
  have vH : H - 1 / 2 ≤ (plc r α c t v).2 := by linarith
  -- the ranks
  have dn : rk (palette w.1.col) (w.1.col v) ≠ rk (palette w.1.col) (w.1.col l) := fun h => C.ne (rk_inj (mem_palette _ _) (mem_palette _ _) h)
  have rank : ∀ {A y : ℝ}, A = y + rk (palette w.1.col) (w.1.col v) - rk (palette w.1.col) (w.1.col l) →
      (rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col v) ∧ y + 1 ≤ A) ∨ (¬ rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col v) ∧ A ≤ y - 1) := fun {A y} h => by
    rcases lt_or_gt_of_ne dn with k | k
    · have : (rk (palette w.1.col) (w.1.col v) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast k
      exact .inr ⟨k.le.not_gt, by linarith⟩
    · have : (rk (palette w.1.col) (w.1.col l) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col v) := by exact_mod_cast k
      exact .inl ⟨k, by linarith⟩
  have part : ((plc r α c t i).2 = (plc r α c t g).2 + rk (palette w.1.col) (w.1.col v) - rk (palette w.1.col) (w.1.col l) ∧ |(plc r α c t v).2 - (plc r α c t i).2| ≤ 1 / 4) → CutsDownPart r α c b H l g v i t := fun ⟨k1, k2⟩ => by
    rw [h1] at k2
    obtain ⟨k3, k4⟩ := abs_le.1 k2
    rcases rank k1 with ⟨k5, k6⟩ | ⟨-, k6⟩
    · have := S.sink k5
      exact ⟨k5, ⟨by linarith, by linarith⟩, ⟨vH, by linarith⟩, S.high, S.up, S.lead⟩
    · linarith [S.top.1]
  -- the follower `v`
  have hv : ((plc r α c (t + 1) v).2 = H ∧ (tgt r α c (t + 1) v).2 = H) ∨ CutsDownPart r α c b H l g v i t ∨ CutsDownLow r α c b H l f g t := by
    rcases D.one t v with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k : (plc r α c (t + 1) v).2 = (plc r α c t v).2 + β * ((tgt r α c t v).2 - (plc r α c t v).2) := by rw [e1]; rfl
      rw [e2, k, h1, h2]; exact .inl ⟨by ring, rfl⟩
    rw [e1]
    rcases cutsDown_look O ht W.place C.mem hl with h | ⟨tm, home⟩ | ⟨-, z, h⟩
    · exact .inl ⟨h1, h.trans h1⟩
    · rcases C.sees D tm home hl with h | ⟨k1, k2, -⟩
      · exact .inl ⟨h1, h.trans h1⟩
      · exact .inr (.inl (part ⟨k1, k2⟩))
    · exact .inr (.inr (cutsDown_falls S.up (h v C.mem.1 vH (S.lead (.inl z)).1 g C.near C.lt) z))
  rcases hv with hv | hv
  swap
  · exact .inr hv
  -- the follower `i`
  rcases W.above O ht S.lead C.mem.1 vH C.near C.mem' (C.lt.trans C.lt') S.high (fun hl tm home => by
    rcases C.shown D tm home C.mem' (ne C.lt') hl with h | ⟨A, eA, k2, β, s, b0, b1, ez, s0, -⟩
    · rw [h]; exact S.high.1
    · rw [h1] at eA
      have k3 := (abs_le.1 k2).2
      have k4 := S.high.1
      rcases rank eA with ⟨-, k6⟩ | ⟨-, k6⟩
      · rw [ez]
        nlinarith [mul_nonneg b0 (by linarith : 0 ≤ A + s - (H - 1 / 4)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 k4)]
      · linarith) with hi | ⟨h, z⟩
  swap
  · exact .inr (.inr (cutsDown_falls S.up h z))
  -- the follower `g`
  have hg := W.below O ht C.near S.top fun hl tm home => by
    rcases C.shown D tm home C.near (ne C.lt).symm hl with h | ⟨A, eA, k2, β, s, b0, b1, ez, -, s1⟩
    · rw [h]; exact S.top.1
    · rw [h1] at eA
      have k3 := (abs_le.1 k2).1
      have k4 := S.top.1
      rcases rank eA with ⟨-, k6⟩ | ⟨-, k6⟩
      · linarith
      · rw [ez]
        nlinarith [mul_nonneg b0 (by linarith : 0 ≤ H - (A + s)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 k4)]
  refine .inl ⟨hv, hg, hi, W.near O ht C.toCutsDownBase S.up, fun k => ?_, S.lead.next O ht hu W.place C.mem.1 vH⟩
  have sk := S.sink k
  rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have k : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
    rw [e2, k]
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 sk)]
  rw [e1]
  rcases cutsDown_look O ht W.place C.near hl with h | ⟨tm, home⟩ | ⟨h, -⟩
  · exact h.le
  · rcases C.shown D tm home C.near (ne C.lt).symm hl with h | ⟨A, eA, k2, -⟩
    · exact h.le
    · rw [h1] at eA
      have k3 := (abs_le.1 k2).1
      have k4 := S.top.1
      rcases rank eA with ⟨-, k6⟩ | ⟨k5, -⟩
      · linarith
      · exact absurd k k5
  · exact h

/-- **One event in the second state**: it lasts, or `CutsDownLow` holds already. -/
theorem CutsDownPart.next (S : CutsDownPart r α c b H l g v i t) (W : CutsDownWait r α c b' H l' f P t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hu : Hues r α c) (C : CutsDownOdd r α c b b' l l' f g v i) :
    CutsDownPart r α c b H l g v i (t + 1) ∨ CutsDownLow r α c b H l f g t := by
  have D := O.duo
  have ne : ∀ {i j}, |(plc r α c 0 i).1 - b| < |(plc r α c 0 j).1 - b| → i ≠ j := fun h e' => by rw [e'] at h; exact lt_irrefl _ h
  have d1 : (rk (palette w.1.col) (w.1.col l) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col v) := by exact_mod_cast S.rank
  have v1 := S.mid.1
  have i1 := S.high.1
  have g1 := S.low.1
  rcases W.above O ht S.lead C.mem.1 v1 C.near C.mem C.lt S.mid (fun hl tm home => by
    rcases C.sees D tm home hl with h | ⟨-, -, β, s, b0, b1, ez, s0, -⟩
    · rw [h]; exact v1
    · rw [ez]
      nlinarith [mul_nonneg b0 (by linarith : 0 ≤ (plc r α c t i).2 + s - (H - 1 / 2)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 v1)]) with hv | ⟨h, z⟩
  swap
  · exact .inr (cutsDown_falls S.up h z)
  rcases W.above O ht S.lead C.mem.1 v1 C.near C.mem' (C.lt.trans C.lt') S.high (fun hl tm home => by
    rcases C.shown D tm home C.mem' (ne C.lt') hl with h | ⟨A, eA, -, β, s, b0, b1, ez, s0, -⟩
    · rw [h]; exact i1
    · rw [ez]
      nlinarith [mul_nonneg b0 (by linarith : 0 ≤ A + s - (H - 1 / 4)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i1)]) with hi | ⟨h, z⟩
  swap
  · exact .inr (cutsDown_falls S.up h z)
  refine .inl ⟨S.rank, W.below O ht C.near S.low fun hl tm home => ?_, hv, hi, W.near O ht C.toCutsDownBase S.up, S.lead.next O ht hu W.place C.mem.1 v1⟩
  rcases C.shown D tm home C.near (ne C.lt).symm hl with h | ⟨A, eA, k2, -⟩
  · rw [h]; exact g1
  · linarith [(abs_le.1 k2).1]

/-! ## 4. `l'` leaves its end -/

/-- **`l'` is outside, and two followers are apart**: `g` is not above `y` and `i` is above `y`, each with its target. -/
structure CutsDownSplit (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' y : ℝ) (l' g i : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1
  low : (plc r α c t g).2 ≤ y ∧ (tgt r α c t g).2 ≤ y
  high : y < (plc r α c t i).2 ∧ y < (tgt r α c t i).2

/-- **The state lasts**: the targets of the followers stay, so no homecoming comes, and `l'` stays outside. -/
theorem CutsDownSplit.next {y : ℝ} (S : CutsDownSplit r α c b' y l' g i t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) (hi : Fo r α c i) :
    (¬ ∃ X, HomeX (plc r α c t) X) ∧ CutsDownSplit r α c b' y l' g i (t + 1) := by
  have D := O.duo
  obtain ⟨o1, o2⟩ := S.out
  obtain ⟨g1, g2⟩ := S.low
  obtain ⟨i1, i2⟩ := S.high
  have nh : ¬ ∃ X, HomeX (plc r α c t) X := fun ⟨X, hX⟩ => by
    have := hX.1 g (D.inner t hg)
    have := hX.1 i (D.inner t hi)
    linarith
  obtain ⟨β, ⟨b0, b1⟩, e1, e2⟩ := cutsWay_frozen O ht hg o1
  obtain ⟨γ, ⟨c0, c1⟩, e3, e4⟩ := cutsWay_frozen O ht hi o1
  refine ⟨nh, ?_, ?_, ?_⟩
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, by rw [e2]; exact o2⟩
      rw [e1]
      show 0 < offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']; exact SevenGoodForever.lt_mix b0 b1 o1 o2
    · rw [e1]
      exact ⟨o1, (lt_min (by norm_num) o1).trans_le (D.bad_mono hl ⟨nh, SevenMixed.out_not_snd (D.lead' t) o1 D.b0' l'⟩).1⟩
  · rw [e1, e2]
    exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 g2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 g1)], g2⟩
  · rw [e3, e4]
    exact ⟨SevenGoodForever.lt_mix c0 c1 i1 i2, i2⟩

/-- **From this state the start is over in time**, whatever `l` does. -/
theorem CutsDownSplit.ends {y : ℝ} (S : CutsDownSplit r α c b' y l' g i s) (O : Opn r α c e b b' l l' T) (hg : Fo r α c g) (hi : Fo r α c i) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have run : ∀ t, s ≤ t → t ≤ T → CutsDownSplit r α c b' y l' g i t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => ((ih (by omega)).next O (by omega) hg hi).2
  exact cutsWay_blind O (fun τ a1 a2 => ⟨((run τ a1 a2).next O a2 hg hi).1, (run τ a1 a2).out.1⟩) hg hB hN hJ hE

/-- `l'` has left its end: it is outside at the height `H`, with its target, in one of the three states that end. -/
def CutsDownGone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H : ℝ) (l l' g v i : Fin w.1.n) (t : ℕ) : Prop :=
  CutsRestAbove r α c b' H l' v t ∨ (∃ a, CutsWayOut r α c b b' a (H - 1) l l' g t) ∨ CutsDownSplit r α c b' (H - 3 / 4) l' g i t

/-- **The frame of the wait.**  `l'` is at its end with an old target outside, level with `H`.  If a condition `S` lasts while `l'` waits, and gives `CutsDownGone` when `l'` has left, then the start is over in time. -/
theorem cutsDown_wait_ends {S : ℕ → Prop} (O : Opn r α c e b b' l l' T) (C : CutsDownBase r α c b b' l l' f g) (hv : Fo r α c v) (hi : Fo r α c i) (W : CutsDownWait r α c b' H l' f P s) (P0 : 0 < offs b' P.1 ∧ P.2 = H) (S0 : S s)
    (next : ∀ t ≤ T, CutsDownWait r α c b' H l' f P t → S t → S (t + 1))
    (leave : ∀ t ≤ T, (0 < offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 = H) → tgt r α c t l' = P → S t → CutsDownGone r α c b b' H l l' g v i t) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look D E l'
  have all : ∀ t, s ≤ t → t ≤ T → (CutsDownWait r α c b' H l' f P t ∧ S t) ∨ ∃ τ, τ ≤ t ∧ CutsDownGone r α c b b' H l l' g v i τ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl ⟨W, S0⟩
    | succ t ht ih =>
      intro h
      rcases ih (by omega) with ⟨W, S⟩ | ⟨τ, k1, k2⟩
      swap
      · exact .inr ⟨τ, by omega, k2⟩
      have S' := next t (by omega) W S
      obtain ⟨m1, m2 | ⟨m2, m3, m4⟩⟩ := cutsRest_leave D W.place W.aim ⟨P0.1, P0.2.le⟩
      · exact .inl ⟨⟨m2, m1, (W.next O (by omega) C).1⟩, S'⟩
      · exact .inr ⟨t + 1, le_rfl, leave (t + 1) h ⟨m2, le_antisymm m4 (P0.2 ▸ m3)⟩ m1 S'⟩
  rcases all x x1 (by omega) with ⟨W', -⟩ | ⟨τ, h1, h2 | ⟨a, h2⟩ | h2⟩
  · have q := W'.place
    rw [x3, W.aim] at q
    have h0 := P0.1
    rw [q, offs_base D.b0'] at h0
    exact lt_irrefl _ h0
  · exact h2.ends O hv hB hN hJ (epochs_earlier (by omega : τ ≤ u) hE)
  · exact h2.ends O C.near.1 hB hN hJ (epochs_fewer (epochs_earlier (by omega : τ ≤ u) hE) (by omega))
  · exact h2.ends O C.near.1 hi hB hN hJ (epochs_fewer (epochs_earlier (by omega : τ ≤ u) hE) (by omega))

/-- In the state `CutsDownLow` with `l'` outside at the height `H` no homecoming can come. -/
theorem CutsDownLow.leaves (S : CutsDownLow r α c b H l f g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : InHalf r α c b g) (P0 : 0 < offs b' P.1 ∧ P.2 = H)
    (h : 0 < offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 = H) (m : tgt r α c t l' = P) : ∃ a, CutsWayOut r α c b b' a (H - 1) l l' g t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨k1, k2⟩ := cutsWay_span O hg.1 t ht
  refine ⟨min (plc r α c t g).2 (tgt r α c t g).2, ⟨h.1, by rw [m]; exact P0.1⟩, ⟨min_le_left _ _, min_le_right _ _⟩, ?_, .inl ⟨⟨S.low, S.out⟩, ?_, ?_⟩⟩
  · rcases min_choice (plc r α c t g).2 (tgt r α c t g).2 with h | h <;> rw [h] <;> constructor <;> linarith
  · rw [h.2]; linarith
  · rw [m, P0.2]; linarith

/-- **`l'` at its end with an old target outside, level with `H`, and the first kind of colours**: over in time. -/
theorem cutsDown_cast_ends (O : Opn r α c e b b' l l' T) (hu : Hues r α c) (C : CutsDownCast r α c b b' l l' f g v q) (W : CutsDownWait r α c b' H l' f P s) (P0 : 0 < offs b' P.1 ∧ P.2 = H)
    (S : CutsDownHigh r α c b H l g v q s) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) s T) : False := by
  refine cutsDown_wait_ends (i := v) (S := fun t => CutsDownHigh r α c b H l g v q t ∨ CutsDownLow r α c b H l f g t) O C.toCutsDownBase C.mem.1 C.mem.1 W P0 (.inl S)
    (fun t ht W S => ?_) (fun t ht h m S => ?_) hB hN hJ hE
  · rcases S with S | S
    · exact (S.next W O ht hu C).imp id fun S => S.next W O ht C.toCutsDownBase
    · exact .inr (S.next W O ht C.toCutsDownBase)
  · rcases S with S | S
    · exact .inl ⟨⟨h.1, h.2.le⟩, by rw [m]; exact ⟨P0.1, P0.2.le⟩, S.rest.1.ge, S.rest.2.ge⟩
    · exact .inr (.inl (S.leaves O ht C.near P0 h m))

/-- **`l'` at its end with an old target outside, level with `H`, and the second kind of colours**: over in time. -/
theorem cutsDown_odd_ends (O : Opn r α c e b b' l l' T) (hu : Hues r α c) (C : CutsDownOdd r α c b b' l l' f g v i) (W : CutsDownWait r α c b' H l' f P s) (P0 : 0 < offs b' P.1 ∧ P.2 = H)
    (S : CutsDownPair r α c b H l g v i s) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) s T) : False := by
  refine cutsDown_wait_ends (S := fun t => CutsDownPair r α c b H l g v i t ∨ CutsDownPart r α c b H l g v i t ∨ CutsDownLow r α c b H l f g t) O C.toCutsDownBase C.mem.1 C.mem'.1 W P0 (.inl S)
    (fun t ht W S => ?_) (fun t ht h m S => ?_) hB hN hJ hE
  · have late : CutsDownPart r α c b H l g v i t ∨ CutsDownLow r α c b H l f g t → CutsDownPart r α c b H l g v i (t + 1) ∨ CutsDownLow r α c b H l f g (t + 1) := fun S => by
      rcases S with S | S
      · exact (S.next W O ht hu C).imp id fun S => S.next W O ht C.toCutsDownBase
      · exact .inr (S.next W O ht C.toCutsDownBase)
    rcases S with S | S
    · exact (S.next W O ht hu C).imp id late
    · exact .inr (late S)
  · rcases S with S | S | S
    · exact .inl ⟨⟨h.1, h.2.le⟩, by rw [m]; exact ⟨P0.1, P0.2.le⟩, S.rest.1.ge, S.rest.2.ge⟩
    · exact .inr (.inr ⟨⟨h.1, by rw [m]; exact P0.1⟩, S.low, by linarith [S.high.1], by linarith [S.high.2]⟩)
    · exact .inr (.inl (S.leaves O ht C.near P0 h m))

/-! ## 5. The choice of the followers, and the cut of `CutsWay` -/

/-- Two followers of one half have different distances from its base. -/
theorem cutsDown_dist (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hi : InHalf r α c b i) (hj : InHalf r α c b j) (ij : i ≠ j) :
    |(plc r α c 0 i).1 - b| < |(plc r α c 0 j).1 - b| ∨ |(plc r α c 0 j).1 - b| < |(plc r α c 0 i).1 - b| := by
  refine lt_or_gt_of_ne fun h => ij ?_
  have hi' := (D.inner t hi.1).foll
  have hj' := (D.inner t hj.1).foll
  rw [← D.column t hi.1, ← D.column t hj.1] at h
  exact tm.foll_inj hi' hj' (dist_one D.even (D.lead 0).1 (tm.onCol hi') (tm.onCol hj') h)

/-- Three followers of the half of `l`, in order. -/
theorem cutsDown_three (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) : ∃ p q k, (InHalf r α c b p ∧ InHalf r α c b q ∧ InHalf r α c b k) ∧
    |(plc r α c 0 p).1 - b| < |(plc r α c 0 q).1 - b| ∧ |(plc r α c 0 q).1 - b| < |(plc r α c 0 k).1 - b| := by
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  obtain ⟨p, hp, q, hq, k, hk, pq, pk, qk⟩ := Finset.two_lt_card.1 (by omega : 2 < (SevenSeenService.halfOf (plc r α c t) b).card)
  have get : ∀ {j}, j ∈ SevenSeenService.halfOf (plc r α c t) b → InHalf r α c b j := fun {j} hj => by
    obtain ⟨k3, k4⟩ := SevenSeenService.mem_half.1 hj
    have k5 := inner_of tm k3
    exact ⟨D.inner 0 k5, by rw [D.column 0 k5]; exact k4⟩
  have hp := get hp
  have hq := get hq
  have hk := get hk
  rcases cutsDown_dist D tm hp hq pq with a1 | a1 <;> rcases cutsDown_dist D tm hp hk pk with a2 | a2 <;> rcases cutsDown_dist D tm hq hk qk with a3 | a3
  · exact ⟨p, q, k, ⟨hp, hq, hk⟩, a1, a3⟩
  · exact ⟨p, k, q, ⟨hp, hk, hq⟩, a2, a3⟩
  · exact (lt_asymm (a1.trans a3) a2).elim
  · exact ⟨k, p, q, ⟨hk, hp, hq⟩, a2, a1⟩
  · exact ⟨q, p, k, ⟨hq, hp, hk⟩, a1, a2⟩
  · exact (lt_asymm (a3.trans a1) a2).elim
  · exact ⟨q, k, p, ⟨hq, hk, hp⟩, a3, a2⟩
  · exact ⟨k, q, p, ⟨hk, hq, hp⟩, a3, a1⟩

/-- A follower of the half of `l` that is shielded from `l` makes a cast. -/
theorem cutsDown_cast_shield (D : Duo r α c e b b' l l') (hf : InHalf r α c b' f) (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b' l' f) (hv : InHalf r α c b v)
    (sh : CutsRestShield r α c b l v) : ∃ g, CutsDownCast r α c b b' l l' f g v v := by
  obtain ⟨j, -, j2, -, j4⟩ := id sh
  have on : OnCol w.1.n (plc r α c 0 v).1 := ⟨e v, (e v).2, Settle.inner_at D.n5 (D.cells 0) hv.1⟩
  exact ⟨j, ⟨hf, h1, h2, ⟨j2, by_contra fun h => lt_asymm j4 (own_closer (D.lead 0).1 on hv.2 h)⟩⟩, hv, j4, .inl sh⟩

/-- **The choice**: in `CutsWay`, beside a follower `f` of the half of `l'` that is shielded from both leaders, there are followers of the first or of the second kind of colours, and `v` rests on `H`; for the second kind `g` rests on `H` too. -/
theorem cutsDown_cast (h : CutsWay r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (hf : InHalf r α c b' f)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b' l' f) :
    (∃ g v q, CutsDownCast r α c b b' l l' f g v q ∧ ((plc r α c t v).2 = H ∧ (tgt r α c t v).2 = H) ∧ InHalf r α c b q) ∨
      ∃ g v i, CutsDownOdd r α c b b' l l' f g v i ∧ ((plc r α c t g).2 = H ∧ (tgt r α c t g).2 = H) ∧ (plc r α c t v).2 = H ∧ (tgt r α c t v).2 = H := by
  have K := h.rest.last.ends.cuts
  have shield : ∀ {v}, InHalf r α c b v → ((plc r α c t v).2 = H ∧ (tgt r α c t v).2 = H) → CutsRestShield r α c b l v →
      ∃ g v q, CutsDownCast r α c b b' l l' f g v q ∧ ((plc r α c t v).2 = H ∧ (tgt r α c t v).2 = H) ∧ InHalf r α c b q := fun {v} hv rv sh => by
    obtain ⟨g, C⟩ := cutsDown_cast_shield D hf h1 h2 hv sh
    exact ⟨g, v, v, C, rv, hv⟩
  have ne : ∀ {i j}, |(plc r α c 0 i).1 - b| < |(plc r α c 0 j).1 - b| → i ≠ j := fun h e' => by rw [e'] at h; exact lt_irrefl _ h
  by_cases hM : Mixed r α c b
  · -- the whole half rests on `H`
    left
    have S := K.mixed hM
    have rest : ∀ {j}, InHalf r α c b j → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H := fun {j} hj => by
      rcases S.kept.1 j hj.1 with k | k
      · obtain ⟨p, p', a1, a2, a3, a4, a5⟩ := hM j
        exact k.2 (.inl ⟨p, p', a1, a2, a3.1, a4.1, a5⟩)
      · exact absurd rfl (cutsDown_ne D hj ⟨hj.1, k.1⟩)
    obtain ⟨p, q, k, ⟨hp, hq, hk⟩, a1, a2⟩ := cutsDown_three D n8 tm
    by_cases hc : w.1.col q = w.1.col l
    · exact shield hk (rest hk) ⟨q, ne a2, hq.1, hc, a2⟩
    · exact ⟨p, k, q, ⟨⟨hf, h1, h2, hp⟩, hk, a1.trans a2, .inr ⟨⟨hq, ne a2⟩, a1, hc, fun _ => a2⟩⟩, rest hk, hq⟩
  obtain ⟨g, g', C, S⟩ := K.state hM
  rcases C.kind with ⟨-, p, k, ⟨hp, cp⟩, ⟨hk, ck⟩, a1, a2⟩ | ⟨gg, cc, i, hi, ci⟩
  · left
    by_cases hc : w.1.col g = w.1.col l
    · exact shield C.mg (S.rest g (.inl rfl)) ⟨p, ne a1, hp.1, cp.trans hc, a1⟩
    · exact ⟨p, g, k, ⟨⟨hf, h1, h2, hp⟩, C.mg, a1, .inr ⟨⟨hk, (ne a2).symm⟩, a1.trans a2, fun h => hc (ck.symm.trans h), fun h => absurd h hc⟩⟩, S.rest g (.inl rfl), hk⟩
  obtain ⟨u, v, hu, hv, uv, cu, ru, rv, ciu⟩ : ∃ u v, InHalf r α c b u ∧ InHalf r α c b v ∧ |(plc r α c 0 u).1 - b| < |(plc r α c 0 v).1 - b| ∧ w.1.col u = w.1.col v ∧
      ((plc r α c t u).2 = H ∧ (tgt r α c t u).2 = H) ∧ ((plc r α c t v).2 = H ∧ (tgt r α c t v).2 = H) ∧ w.1.col i ≠ w.1.col v := by
    rcases cutsDown_dist D tm C.mg C.mg' gg with a | a
    · exact ⟨g, g', C.mg, C.mg', a, cc.symm, S.rest g (.inl rfl), S.rest g' (.inr rfl), fun h => ci (h.trans cc)⟩
    · exact ⟨g', g, C.mg', C.mg, a, cc, S.rest g' (.inr rfl), S.rest g (.inl rfl), ci⟩
  by_cases hc : w.1.col v = w.1.col l
  · exact .inl (shield hv rv ⟨u, ne uv, hu.1, cu.trans hc, uv⟩)
  by_cases a1 : ∃ x, InHalf r α c b x ∧ |(plc r α c 0 x).1 - b| < |(plc r α c 0 u).1 - b|
  · obtain ⟨x, hx, a1⟩ := a1
    exact .inl ⟨x, v, u, ⟨⟨hf, h1, h2, hx⟩, hv, a1.trans uv, .inr ⟨⟨hu, ne uv⟩, a1, fun h => hc (cu.symm.trans h), fun h => absurd h hc⟩⟩, rv, hu⟩
  push Not at a1
  by_cases a2 : ∃ x, InHalf r α c b x ∧ x ≠ u ∧ x ≠ v ∧ w.1.col x ≠ w.1.col l
  · obtain ⟨x, hx, xu, xv, cx⟩ := a2
    have a3 := (cutsDown_dist D tm hu hx xu.symm).resolve_right (not_lt.2 (a1 x hx))
    exact .inl ⟨u, v, x, ⟨⟨hf, h1, h2, hu⟩, hv, uv, .inr ⟨⟨hx, xv⟩, a3, cx, fun h => absurd h hc⟩⟩, rv, hx⟩
  push Not at a2
  have iu : i ≠ u := fun h => ciu (by rw [h, cu])
  have iv : i ≠ v := fun h => ciu (by rw [h])
  have cl := a2 i hi iu iv
  rcases cutsDown_dist D tm hi hv iv with a3 | a3
  · exact .inl (shield hv rv ⟨i, iv, hi.1, cl, a3⟩)
  · exact .inr ⟨u, v, i, ⟨⟨hf, h1, h2, hu⟩, hv, hi, uv, a3, cu, hc, cl⟩, ru, rv⟩

/-- **`l'` at its end with an old target outside, in `CutsWay`; one follower of its half is shielded from both leaders**: over in time, for every even `n ≥ 8` and any colours. -/
theorem cutsDown_ends (h : CutsWay r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) (hf : InHalf r α c b' f)
    (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b' l' f) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) t T) : False := by
  have D := O.duo
  have S := h.rest.last.ends.cuts.spoilt.toSpoils
  have tm := SevenLastMono.team_in D (by rw [S.rest.1, offs_base D.b0]) (by rw [p, offs_base D.b0'] : offs b' (plc r α c t l').1 ≤ 0)
  have q := course_level h.rest.last.ends.cuts.course D p o
  obtain ⟨d1, d2⟩ := h.down p o f hf h1 h2
  have Sv : Serve w.1.col (plc r α c t) (plc r α c t) H := by
    refine (S.serv.1.resolve_right fun F => ?_).1
    obtain ⟨j, -, -, ⟨hj, -⟩, -⟩ := cutsDown_three D n8 tm
    have h1 := (abs_le.1 (F.foll j (D.inner t hj.1).foll).2.1).2
    have h2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
    have h3 := (abs_le.1 (S.half j hj).1).1
    unfold gap rowOf row at h1
    linarith
  have half : ∀ {j}, InHalf r α c b j → (plc r α c t j).2 = H := fun {j} hj => by
    have ff := (D.inner t hj.1).foll
    have k1 := row_under (w := w) H j
    have k2 := (abs_le.1 (S.half j hj).1).1
    rcases (Sv.foll j ff).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, p, hp, ho, hs, -⟩
    · exact h
    · linarith
    · exfalso
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact no_signal_home tm D.even hp.1 S.rest.1 ff ho hs
      · exact cutsDown_ne D hj ⟨hj.1, by rw [← D.column t hj.1]; exact ho⟩ rfl
  have hu : Hues r α c := by
    obtain ⟨p, p', f1, f2, ne⟩ := Sv.two
    exact ⟨p, p', D.inner 0 (inner_of tm f1), D.inner 0 (inner_of tm f2), ne⟩
  have W : CutsDownWait r α c b' H l' f (tgt r α c t l') t := ⟨p, rfl, by rw [d1]; linarith⟩
  have up : ∀ {j}, InHalf r α c b j → (tgt r α c t j).2 ≤ (plc r α c t j).2 + 1 / 4 := fun hj => by
    have := (abs_le.1 (S.half _ hj).2).2
    rw [half hj]; linarith
  have L : CutsDownLead r α c b H l t := fun _ => by rw [S.rest.1, S.rest.2]; exact ⟨le_rfl, le_rfl⟩
  rcases cutsDown_cast h D n8 tm hf h1 h2 with ⟨g, v, q', C, rv, hq⟩ | ⟨g, v, i, C, rg, rv⟩
  · exact cutsDown_cast_ends O hu C W ⟨o, q⟩ ⟨rv, .inr (S.half q' hq), up C.near, L⟩ hB hN hJ hE
  · have hi := (abs_le.1 (S.half i C.mem').2).1
    exact cutsDown_odd_ends O hu C W ⟨o, q⟩ ⟨rv, ⟨rg.1.le, rg.2.le⟩, ⟨by rw [half C.mem']; linarith, by linarith⟩, up C.near, fun _ => by rw [rg.1, rg.2], L⟩ hB hN hJ hE

/-- **The residual of `CutsWay`, a condition on one state** (and on the columns and colours, which never change): `CutsWay`; and if `l'` is exactly at its end with its target outside, then no follower of its half is shielded from both leaders. -/
structure CutsDown (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  way : CutsWay r α c b b' l l' H t
  bare : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → ∀ f, InHalf r α c b' f → CutsRestShield r α c b l f → ¬ CutsRestShield r α c b' l' f

/-- **`CutsWay` is over in time, or it is `CutsDown`** at the same time. -/
theorem cutsDown_of (h : CutsWay r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) t T) :
    CutsDown r α c b b' l l' H t :=
  ⟨h, fun p o _ hf h1 h2 => cutsDown_ends h O n8 p o hf h1 h2 hB hN hJ hE⟩

/-- **What `CutsDown` says about the colours**, while `l'` is at its end with its target outside: if a follower of the half of `l` has the colour of `l`, then a follower of the half of `l'` with the colour of `l'` is the farthest one of this half (so there is at most one). -/
theorem CutsDown.last_one (h : CutsDown r α c b b' l l' H t) (D : Duo r α c e b b' l l') (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1) (hi : InHalf r α c b i)
    (ci : w.1.col i = w.1.col l) (hj : InHalf r α c b' j) (cj : w.1.col j = w.1.col l') (hf : InHalf r α c b' f) : |(plc r α c 0 f).1 - b'| ≤ |(plc r α c 0 j).1 - b'| :=
  not_lt.1 fun k => h.bare p o f hf (cutsRest_shield D hi ci hf) ⟨j, fun h => by rw [h] at k; exact lt_irrefl _ k, hj.1, cj, k⟩

/-- The epochs of `cutsDown_rising`. -/
@[irreducible] def cutsDownRisingEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsWayRisingEpochs n κ ρ B J N S + (1 + (1 + goneEpochs J N))

/-- **From `Rising`: over in time, or a `Reunion`, or `CutsDown`.** -/
theorem cutsDown_rising (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsDownRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ CutsDown r α c b b' l l' H u) := by
  unfold cutsDownRisingEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h0 := epochs_le hE₂
  obtain ⟨u, h1, h2, h3⟩ := cutsWay_rising (O.mono h0) n8 hB hN hJ h hE₁
  exact ⟨u, h1, h2.trans h0, h3.imp id fun h3 => cutsDown_of h3 O n8 hB hN hJ (epochs_earlier h2 hE₂)⟩

/-- **With exactly two colours only `CutsDown` is left.** -/
theorem cutsDown_rising_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsDownRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ CutsDown r α c b b' l l' H u := by
  obtain ⟨u, h1, h3, ⟨X, h4⟩ | h4⟩ := cutsDown_rising O n8 hB hN hJ h hE
  · have := h4.apart.three h.hues
    omega
  · exact ⟨u, h1, h3, h4⟩

/-! ## 6. The residual of case B with both leaders home -/

/-- **`CutsWayLeaves` with `CutsDown` in place of `CutsWay`.** -/
def CutsDownLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧
    (Inside r α c b b' l l' H τ ∨ (Hues r α c ∧ ((∃ X, Reunion r α c b b' l l' X τ) ∨ CutsDown r α c b b' l l' H τ)))

/-- `CutsDownLeaves` is contained in `CutsWayLeaves`. -/
theorem CutsDownLeaves.way (h : CutsDownLeaves r α c b b' l l' H s T) : CutsWayLeaves r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => k.way⟩⟩

/-- `CutsWayLeaves` up to `T₁`, and `1 + (1 + goneEpochs)` more: `CutsDownLeaves`. -/
theorem cutsDownLeaves_of (h : CutsWayLeaves r α c b b' l l' H s T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) T₁ T) :
    CutsDownLeaves r α c b b' l l' H s T := by
  have h0 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3⟩
  · exact .inl ⟨τ, a1, a2.trans h0, a3⟩
  · exact .inr ⟨τ, a1, a2.trans h0, a3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => cutsDown_of k O n8 hB hN hJ (epochs_earlier a2 hE)⟩⟩

/-- **`CutsWayBack` with `CutsDownLeaves` in place of `CutsWayLeaves`.** -/
structure CutsDownBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CutsDownLeaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `CutsDownBack` is contained in `CutsWayBack`. -/
theorem CutsDownBack.way (h : CutsDownBack r α c b b' l l' X t T) : CutsWayBack r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.way⟩⟩, k'⟩) id⟩

/-- `CutsWayBack` up to `T₁`, and `1 + (1 + goneEpochs)` more: `CutsDownBack`. -/
theorem cutsDownBack_of (h : CutsWayBack r α c b b' l l' X t T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) T₁ T) :
    CutsDownBack r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, k⟩, k'⟩ | ⟨⟨H, h5, h6, τ, h7, h8, h9⟩, k2⟩
  · exact .inl ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, cutsDownLeaves_of a3 O n8 hB hN hJ hE⟩⟩, k'⟩
  · exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `CutsDownBack`, or `InLess` as it is. -/
def CutsDownHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (CutsDownBack r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`CutsDownHome` is contained in `CutsWayHome`**, the residual of task 7982. -/
theorem CutsDownHome.way (h : CutsDownHome r α c b b' l l' t T) : CutsWayHome r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp CutsDownBack.way id⟩

/-- The epochs of `cutsDown_over_or_home`. -/
def cutsDownHomeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsWayHomeEpochs n κ ρ B J N S + (1 + (1 + goneEpochs J N))

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `CutsDownHome` for one of the leaders.  This is `cutsWay_over_or_home` with `CutsDown` in place of `CutsWay`. -/
theorem cutsDown_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (cutsDownHomeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ CutsDownHome r α c b b' l l' t T ∨ CutsDownHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold cutsDownHomeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases cutsWay_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => cutsDownBack_of h O n8 hB hN hJ hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => cutsDownBack_of h O.symm n8 hB.symm hN hJ hE₂) id⟩)

end time
end SevenLastHomeOutCutsDown
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
