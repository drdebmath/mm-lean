module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutBlot
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRejoin

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Ripe`

Hub task 7928, after 7913 (`SevenLastHomeOutBlot.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: for leaders that are `Apart`, neither inside, the cases (ii) and (iv) of `Ripe` end in time or come to case (i).  Case (i) is left as it is, and so are (ii) and (iv) with a leader inside, but for one condition.
The new residual `Rind` is a condition on one state and its event, and is contained in `Ripe`.

The words of `SevenLastHomeOutBlot.lean` are used.  A *homecoming* (`HomeX`), a *good view* (`Snd`: a service or a final phase), a *final view* (`SeesFinal`).  *Mostly*: every follower rests on `H`, or is in the half of `l` and was called down.  *Sinking*: `l'` is not inside and not above `H`, and its target is not
inside and below `H`.  The leaders are `Apart` if they share a colour that no follower has.  No leader is inside, with place and target: `Free`.  *Over in time*: the run is over after the given number of epochs.  `Ripe` has three cases:
(i) `l'` looks from its end `(b', H)` with the good view of a service that the targets do not fit; (ii) `l'` rests at its end, and it has a final view or a follower reads a final phase, beside a follower that is not `Near` `H`; (iv) *Sinking* and `Late`, with a final view of `l'` or a follower that reads.

## Results

1. **`ripe_serves`**: from a `Ripe` state with leaders `Apart` and `Free`, over in time, or at the same time or later `l'` looks from its end `(b', H)` and reads a service that is not a final phase (**`Serves`**), still *Mostly*.  This is case (i) (`ripe_of_serves`).  So for such leaders (ii) and (iv) are not cases of their own.
   They are *not* shown to be over: they may come to (i), and nothing is proved from (i) on.
2. **`ripe_rind`**: from any `Ripe`, over in time, or a **`Rind`** at the same time or later: `Ripe`, and `Serves` if the leaders are `Apart` and `Free`, and `l'` is not `Shut` (7922) if they are `Apart`.
3. **What is left of (iv)** (`Rind.sunk`): the leader `l` is inside, with its place or its target, and every follower has its place or its target at most `1/4` under its own row, or higher; these are the rows that put the followers of the half of `l'` on `H`.
4. `over_or_homeRind` puts 2 into case B with both leaders home.

## Why

* **A follower that takes the colour of the leaders for its own** while *Mostly* holds and no leader is inside: over in time (`read_over`).  By its view the followers of the half of `l'` have one colour, so three of them are `Seated` (7922) under a height `Z`, and it goes to within `1/4` of the row of the leaders under `Z`.  Then no leader ever has a good
  view, and there is no homecoming (`stray_over`): a final view would have it within `1/4` of its own row, which is at least `1` away; in a view of a service all followers would be on the top or on their rows, which does not fit.  All other looks keep *Mostly* (`mostly_keep`).
* **`free_serves`**: a final view of `l'` leaves a follower `f` far under `H`, on a later row (`deep_ex`).  As long as no leader reads a service, nobody is inside, *Mostly* lasts and `f` stays low; `SevenLastHomeOutHalf.apart_ends` ends this in time.  At the first view of a service both leaders are at their ends on `H` and `f` is on its row
  under `H`, more than `1/4` under its row under `Z`.  If `l'` reads, this is `Serves`.
* **If `l` reads** (`after_service`), look at the old target of `l'`.  Outside: `out_ends`.  On the base column under `H`: `lag_ends`.  Above `H`: at its next look `l'` is on its base column and `3/4` or more above `f`, has no good view, and goes outside (`high_out`), `out_ends`.  At its end: it stays there up to its next look, wherever `l` goes; then it reads a service, or
  goes outside or down, and `past_ends` or `lag_ends` applies.
* **Leader inside**: `shut_ends` of 7922 holds with `l` anywhere; it gives the third field of `Rind`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written.  *Eight* is `n8 : 8 ≤ n`.
*Two colours* is `hu : Hues` (two followers have different colours).  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Mostly* is `F : Mostly`, *Apart* is `A : Apart`, *Free* is `Fr : Free`.  *Trio* is `C : Trio … g k q` (three followers of the half of `l'`), *One colour* is `c1`, `c2`
(or `e1`, `e2`: `k` and `q` have the colour of `g`).  *Seated* is `S : Seated … Z g k q`.  `hf`, `hi`, `hj`, `fg`: that robot is a follower.  *Reads* is `V : Views` (the follower `i` takes the colour of the leaders for its own, on the height `X`).
`hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeRind`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeRind` for one of the two leaders; the epochs of `over_or_homeRipe`, `+ rindEpochs` |
| `HomeRind.homeRipe`; `OutRind.outRipe`; `RindLeft.left`; **`Rind.ripe`** (a field) | `h`, the smaller residual | PROVED: the residual of 7913, at the same times |
| `outRind_of`; `rindLeft_of` | Open, Eight, Low, `h : OutRipe` up to `σ`; `h : RipeLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutRind`; `RindLeft`; `rindEpochs` |
| **`ripe_rind`** | `h : Ripe`, Open, Eight, Low, `hE` | PROVED: `Rind` at some time from `s` on; `rindEpochs` |
| **`ripe_serves`** | `h : Ripe`, Open, Eight, Low, Apart, Free, `hE` | PROVED: `Serves`, still Mostly, at some time from `s` on; `1 + serveEpochs` |
| **`Rind.sunk`** | `h : Rind`, Duo, Eight, `lt` (the target of `l'` is below `H`) | PROVED: 3 above, one state |
| `ripe_of_serves` | Mostly, `R : Serves`, Open, `ht`, Eight, Two colours | PROVED: `Ripe` at the same time |
| **`free_serves`** | Open, Eight, Two colours, Low, Apart, Free, Mostly, Trio, One colour, `hf`, `L : FarUnder` (`f`), `rf` (the row of `f` is `1` or more under `H`), `hE` | PROVED: as `ripe_serves`; `serveEpochs` |
| `after_service` | Open, Eight, Two colours, Low, Apart, Mostly, Trio, One colour, `hf`, `rf`, `low` (place and target of `f` are more than `1/4` under its row), `p1`, `p2` (both leaders are at their ends on `H`), `z2` (the target of `l'` is not inside), `hE` | PROVED: the same; `1 + goneEpochs` |
| **`read_over`** | Open, Eight, Two colours, Low, Apart, Mostly at `t`, Free at `t + 1`, `hi`, `hl` (`i` looks), Reads, `h2` (its new target is within `1/4` of the row of the leaders), `hE` | PROVED: contradiction; `blindEpochs` |
| **`stray_over`** | Open, Eight, Low, Apart, Free, Seated, `hi`, `h1`, `h2` (place and target of `i` are within `1/4` of the row of the leaders under `Z`), `hE` | PROVED: contradiction; `blindEpochs` |
| `mostly_keep` | Mostly, Open, `ht`, Apart, `h0` (`l'` is not inside), `hH` (no homecoming) | PROVED: Mostly at `t + 1`, or a follower Reads, one event |
| `foll_apart` | Open, `ht`, Apart, `h0`, `hH`, `hi`, `hl` (`i` looks) | PROVED: it keeps its height, or goes down in the half of `l`, or Reads, one look |
| `free_quiet`; `aim_same` | Duo, `hi`, `hl` (the follower `i` looks), and `F : Free`; `hp : Leads` | PROVED: Free at `t + 1`; the leader keeps its target |
| `seat_of` | Mostly, Duo, Two colours, Trio, One colour | PROVED: Seated under `topOf w g H` |
| `seat_level` | Seated, Duo, Apart, `tm : Team`, `hp : Leads`, `hF : InFinal` | PROVED: the final phase is read on `Z` |
| `seat_no_final` | Seated, Duo, Apart, `hp : Leads`, `hS : Snd`, `hf`, `off` (`f` is more than `1/4` off its row) | PROVED: no final view |
| `seat_read` | `hg` (`g` is on its row under `Z`), Duo, Apart, `V : Views`, `fg`, `gi : g ≠ i` | PROVED: `X = Z` |
| `read_far` | Duo, Apart, Reads, `hj`, `ji : j ≠ i` | PROVED: `j` is `3/4` or more above or below `i` |
| `mostly_top` | Mostly, `hj` | PROVED: bounds for the height of `j` |
| `read_down` | `h : Team`, `ho` (`n` is even), `hi`, `hT : Turn` (one look), `home` (each leader is on its base column) | PROVED: what a follower does that takes the colour `a` for its own, one look |
| `high_out` | `hn : 5 ≤ n`, `hl : Leads`, `hb : b ≠ 0`, `hρ`, `hT : Turn` (one look), `hH`, `hWt`, `hS` (no homecoming, no waiting, no good view), `o` (on the base column), `hf` (`f` is `Inner`), `hi` (more than `3/4` above `f`) | PROVED: the target is outside, one look |
| `Serves`, `Rind`, `RindLeft`, `OutRind`, `HomeRind`, `serveEpochs`, `rindEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.
`read_down` repeats the proof of `SevenLastFalls.look_read` with one more clause, and `high_out` follows `SevenLastHomeOutReunion.break_high` with one low follower in place of all followers on one height; those files are not changed.

**Not covered here.**

* **`Rind`**, its cases.  Nothing is proved from it on; neither a run with it is given, nor a proof that there is none:
  * (i) `l'` looks from its end with the good view of a service on `H`, and the places and targets do not fit this service: **no progress**, any colours, `Apart` or not;
  * (ii) `l'` rests at its end and has a final view itself, or a follower reads a final phase, beside a follower that is not `Near` `H`: left if the leaders are not `Apart`, or if a leader is inside with its place or its target (then, if they are `Apart`, `l'` is not `Shut`);
  * (iv) with `Late` (the leaders are `Apart`): left if `l` is inside with its place or its target, and then with the condition of `Rind.sunk` on the followers.  So the second half of item (1) of the task, a leader inside, is **not closed**.
* That case (i) comes again and again is not excluded: `ripe_serves` ends at the *next* such view, not at the last one.
* **Strictness**: `Rind` is contained in `Ripe`; that a `Ripe` that is not a `Rind` occurs in a run is not proved.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 7913 as they are; later results on them are not joined here.
* Whether `OutRind` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomeRind` is stated for one only.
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

namespace SevenLastHomeOutRipe

/-! ## 1. One look: a follower with the colour of the leaders, and a leader high above a follower -/

section static

open Settle (Cells)
open SevenReturns (offs_mix)
open SevenSpan (plc tgt)
open SevenMixed (Snd Turn)
open SevenLooseHalt (inner_of)
open SevenOver (HomeX WaitX)
open SevenLastFalls (Views)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ : ℝ} {i f : Fin n} {z : ℝ × ℝ}

/-- **One look of a follower `i` while the leaders are on their base columns**, `SevenLastFalls.look_read` with one more clause: if `i` takes the colour of both leaders for its own, no other follower has it, and the leader of its half is not on the row
of this colour, then `i` does not go up. -/
theorem read_down (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ (∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧ |s| ≤ 1 / 4 ∧
      (s ≠ 0 → ∃ β p, Leads x β p ∧ col p = a)) ∧
      ((∀ β p, Leads x β p → col p = a) → (∀ f, f ≠ i → Foll n (x f).1 → col f ≠ a) → ∀ β p, Leads x β p → Own β (x i).1 → (x p).2 ≠ row X (rk (palette col) a) → z.2 ≤ (x i).2) := by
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
  have need : (∀ β p, Leads x β p → col p = a) → (∀ f, f ≠ i → Foll n (x f).1 → col f ≠ a) → ∀ β p, Leads x β p → (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) → Needs n (palette col) W X (x i).1 a β := by
    intro c1 c2 β p hp hne
    have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
    refine ⟨hp.1, fun q' hq' hf hc => ?_, _, mem hpi, home β p hp, c1 β p hp, fun h' => hne ?_⟩
    · rw [hWd] at hq'
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · exact le_rfl
      · obtain ⟨j, hj, rfl⟩ := (hQ q').1 hq'
        exact absurd hc (c2 j hj hf)
    · have h' : (x p).2 - (x i).2 = row X (rk (palette col) a) := h'
      unfold row at h' ⊢; linarith
  have lowOff : (∀ β p, Leads x β p → col p = a) → ¬ LowerOff n (palette col) W X a := by
    rintro c1 ⟨b₁, hb₁, q, hq, hn, hlt, -⟩
    rw [hWd] at hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact lt_irrefl _ hlt
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      have : col j = a := c1 b₁ j ⟨hb₁, wide_of_near hn⟩
      exact absurd hlt (by simp only [this]; exact lt_irrefl _)
  have ow := V.own.1
  rcases hS with ⟨⟨⟨β', hN⟩, -⟩, ⟨-, ⟨-, ht⟩ | ⟨hno, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨hno, ht⟩
  · have ez := aim (-(1 / 4)) (by rw [ht]; ring)
    refine .inr ⟨a, _, V, ⟨β, -(1 / 4), b0, b1, ez, by norm_num [abs_of_pos], fun _ => ?_⟩, fun _ _ _ _ _ _ _ => ?_⟩
    · obtain ⟨β, p, h1, h2, -⟩ := needs β' hN; exact ⟨β, p, h1, h2⟩
    · rw [ez]
      nlinarith [mul_nonneg b0 (show 0 ≤ (x i).2 - (row (X + (x i).2) (rk (palette col) a) + -(1 / 4)) by linarith [(abs_le.1 ow).1])]
  · refine .inr ⟨a, _, V, ⟨β, 1 / 4, b0, b1, aim _ (by rw [ht]), by norm_num [abs_of_pos], fun _ => ?_⟩, fun c1 c2 β p hp hown hne => ?_⟩
    · obtain ⟨β, p, h1, h2, -⟩ := needs β' hN; exact ⟨β, p, h1, h2⟩
    · exact absurd ⟨β, need c1 c2 β p hp hne, hown⟩ hno
  · exact .inl (stay ht)
  · refine .inr ⟨a, _, V, ⟨β, 0, b0, b1, aim _ (by rw [ht, add_zero]), by norm_num, fun h => absurd rfl h⟩, fun c1 c2 β p hp hown hne => ?_⟩
    exact absurd ⟨⟨β, need c1 c2 β p hp hne⟩, lowOff c1⟩ hno

/-- **One bad look of a leader on its base column, more than `3/4` above some follower**: its target is outside. -/
theorem high_out (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hρ : 0 < ρ) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i)
    (o : offs b (x i).1 = 0) (hf : Inner n (x f).1) (hi : (x f).2 + 3 / 4 < (x i).2) : 0 < offs b z.1 := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, hs⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hWt
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨-, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  have hfi : f ≠ i := fun h => hf b' hb' (h ▸ hw')
  have hw := hlow _ (inner_tidy (hQ.mem hfi) hf) hf.foll
  change w ≤ (x f).2 - (x i).2 at hw
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have βp : 0 < β := by
    rcases b0.eq_or_lt with h | h
    · exfalso
      rcases hd with h' | h'
      · linarith
      · have : z = x i := by rw [hz, ← h]; unfold partWay; exact Prod.ext (by simp) (by simp)
        rw [this] at h'
        have h0 : Service.sqDist (x i) (x i) = 0 := by unfold Service.sqDist; ring
        rw [h0] at h'
        nlinarith [mul_pos hρ hρ]
    · exact h
  have e1 : offs b' z.1 = offs b' (x i).1 + β * (offs b' t.1 - offs b' (x i).1) := by
    rw [hz]; unfold partWay; simp only; exact offs_mix hb _ _ _
  have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := SevenReturns.offs_half hb
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h5, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h6, -⟩⟩⟩
  · rw [o] at h; norm_num at h
  · linarith
  · rw [e1, half, o]; linarith
  · exact absurd ⟨by rw [o]; norm_num, by linarith⟩ h6

end static

section time

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues one_hue)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (At SomeFalse OldFoll AllAt Trio trio_ex)
open SevenLastHomeOutFalse (gap_final)
open SevenLastHomeOutArrived (Rising)
open SevenLastHomeOutHalfway (Lift Apart)
open SevenLastHomeOutCrossing (Mostly Sinking bad_end trio_two foll_rest)
open SevenLastHomeOutHalf (Free Dark leadRow leadRow_far leadRow_sub rowOf_sub view_exact look_apart rest_next reunion_of rows_good apart_ends apartEpochs blindEpochs steepMoves off_one near_final lead_col abs_mix
  floor)
open SevenLastHomeOutSpoilt (rest_view)
open SevenLastHomeOutStain (Late Blot below_of)
open SevenLastHomeOutBlot
open SevenLastHomeOutRejoin (Seated topOf row_topOf three_of_level lag_ends out_ends past_ends low_next Shut shut_ends)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j p : Fin w.1.n}
  {s t u v σ T T₁ N J τ : ℕ} {H B X Y Z β : ℝ}

/-! ## 2. One event -/

/-- **One look of a follower**, the leaders `Apart`, `l'` not inside and `l` anywhere: it stays at its height; or it is in the half of `l` and goes down; or both leaders are on their base columns and it takes their colour for its own, and if it is in the
half of `l`, then `l` is on the row of its colour. -/
theorem foll_apart (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (h0 : 0 ≤ offs b' (plc r α c t l').1) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hi : Fo r α c i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ (Own b (plc r α c 0 i).1 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) ∨
      (((plc r α c t l).1 = b ∧ (plc r α c t l').1 = b') ∧ ∃ X, Views w.1.col (plc r α c t) i (w.1.col l) X ∧ |(tgt r α c (t + 1) i).2 - leadRow w l X| ≤ 1 / 4 ∧
        (Own b (plc r α c 0 i).1 → (plc r α c t l).2 = leadRow w l X)) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi
  have col0 : (plc r α c 0 i).1 = (plc r α c t i).1 := D.column 0 hi'
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z])
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z'])
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' h0).trans (offs_base D.b0').symm)
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | home | ⟨β, p, hp, ow, Ξ, κ, k1, k2, pt, -, -, -, low⟩
  · exact .inl (by rw [h])
  swap
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨by rw [col0]; exact ow, low⟩)
    · exact absurd ((congrArg Prod.fst pt).symm.trans home') (SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) ow hi'.foll k1 k2)
  rcases read_down tm D.even hi'.foll hT home with h | ⟨a, X, V, ⟨γ, σ, g0, g1, ez, hs, hs0⟩, down⟩
  · exact .inl (by rw [h])
  by_cases ha : a = w.1.col l
  · subst ha
    by_cases hd : Own b (plc r α c 0 i).1 ∧ (plc r α c t l).2 ≠ leadRow w l X
    · exact .inr (.inl ⟨hd.1, down (fun β p hp => lead_col D A hp) (fun f _ hf => A.2 f (D.inner 0 (SevenLooseHalt.inner_of tm hf))) b l (D.lead t) (by rw [← col0]; exact hd.1) hd.2⟩)
    refine .inr (.inr ⟨⟨home b l (D.lead t), home'⟩, X, V, ?_, fun h => by_contra fun h' => hd ⟨h, h'⟩⟩)
    have o := V.own.1
    unfold leadRow
    generalize row X (rk (palette w.1.col) (w.1.col l)) = R at o ez ⊢
    obtain ⟨a1, a2⟩ := abs_le.1 o
    obtain ⟨a3, a4⟩ := abs_le.1 hs
    rw [ez, show (plc r α c t i).2 + γ * (R + σ - (plc r α c t i).2) - R = ((plc r α c t i).2 - R) + γ * (σ - ((plc r α c t i).2 - R)) by ring]
    exact abs_le.2 (SevenLastHomeFew.hull a1 a2 a3 a4 g0 g1)
  · left
    have no : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → False := fun β p hp h => ha (h.symm.trans (lead_col D A hp))
    have k1 : σ = 0 := by
      by_contra h
      obtain ⟨β, p, hp, hc⟩ := hs0 h
      exact no β p hp hc
    have k2 : (plc r α c t i).2 - row X (rk (palette w.1.col) a) = 0 := by
      by_contra h
      obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h
      exact no β p hp hc
    rw [ez, k1]; linear_combination -γ * k2

/-- A follower of `Mostly` is not more than `1/4` above `H`, and not above `H` if two other followers have different colours. -/
theorem mostly_top (F : Mostly r α c b H t) (hj : Fo r α c j) : (plc r α c t j).2 ≤ H + 1 / 4 ∧ (SevenLastHomeOutLess.Two r α c j → (plc r α c t j).2 ≤ H) := by
  rcases F j hj with ⟨⟨h1, -⟩, h3⟩ | ⟨-, -, h3, h4⟩
  · exact ⟨by linarith [(abs_le.1 h1).2], fun h => (h3 (.inl h)).1.le⟩
  · exact ⟨h3, h4⟩

/-- **One event keeps `Mostly`**, the leaders `Apart` and `l'` not inside, unless a follower takes the colour of the leaders for its own. -/
theorem mostly_keep (F : Mostly r α c b H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (h0 : 0 ≤ offs b' (plc r α c t l').1) (hH : ¬ ∃ H, HomeX (plc r α c t) H) :
    Mostly r α c b H (t + 1) ∨ ∃ i X, Fo r α c i ∧ r.Looks t i ∧ ((plc r α c t l).1 = b ∧ (plc r α c t l').1 = b') ∧ Views w.1.col (plc r α c t) i (w.1.col l) X ∧
      |(tgt r α c (t + 1) i).2 - leadRow w l X| ≤ 1 / 4 ∧ (Own b (plc r α c 0 i).1 → (plc r α c t l).2 = leadRow w l X) := by
  have D := O.duo
  by_contra no
  rw [not_or] at no
  obtain ⟨no, nr⟩ := no
  refine no fun j hj => ?_
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have e1' : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
    unfold SevenLastHomeOutLess.Near SevenLastHomeOutFalse.Sent
    rw [e2, e1']
    rcases F j hj with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3, h4⟩
    · left
      refine ⟨⟨?_, h2⟩, fun h => ?_⟩
      · rw [show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) - H = ((plc r α c t j).2 - H) + β * (((tgt r α c t j).2 - H) - ((plc r α c t j).2 - H)) by ring]
        exact abs_mix h1 h2 b0 b1
      · obtain ⟨h4, h5⟩ := h3 h
        rw [h4, h5]; exact ⟨by ring, rfl⟩
    · right
      have k1 := mul_nonneg b0 (sub_nonneg.2 h2)
      have k2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)
      exact ⟨h1, by linarith, by linarith, fun h => by linarith [h4 h]⟩
  · have tp := mostly_top F hj
    unfold SevenLastHomeOutLess.Near SevenLastHomeOutFalse.Sent
    rw [e1]
    rcases foll_apart O ht A h0 hH hj hl with h | ⟨h1, h2⟩ | ⟨h1, X, h2, h3, h4⟩
    · rw [h]
      exact (F j hj).imp (fun k => ⟨⟨k.1.1, k.1.1⟩, fun k' => ⟨(k.2 k').1, (k.2 k').1⟩⟩) fun k => ⟨k.1, le_rfl, k.2.2⟩
    · exact .inr ⟨h1, h2, tp⟩
    · exact absurd ⟨j, X, hj, hl, h1, h2, h3, h4⟩ nr

/-- While a follower looks, the leaders keep their targets. -/
theorem aim_same (D : Duo r α c e b b' l l') (hi : Fo r α c i) (hl : r.Looks t i) (hp : Leads (plc r α c t) β p) : tgt r α c (t + 1) p = tgt r α c t p := by
  rcases D.one t p with ⟨_, -, -, -, e2⟩ | ⟨hl', -⟩
  · exact e2
  · obtain rfl := SevenNoSink.looks_same hl hl'
    exact absurd hp.2 (D.inner t hi β hp.1)

theorem free_quiet (F : Free r α c b b' l l' t) (D : Duo r α c e b b' l l') (hi : Fo r α c i) (hl : r.Looks t i) : Free r α c b b' l l' (t + 1) := by
  unfold SevenLastHomeOutHalf.Free
  rw [(D.look hl).2.1, aim_same D hi hl (D.lead t), aim_same D hi hl (D.lead' t)]
  exact F

/-! ## 3. Three followers of the half of `l'` on one row -/

/-- `Mostly`, and the three followers have one colour: they are `Seated`. -/
theorem seat_of (F : Mostly r α c b H t) (D : Duo r α c e b b' l l') (hu : Hues r α c) (C : Trio r α c b' g k q) (e1 : w.1.col k = w.1.col g) (e2 : w.1.col q = w.1.col g) :
    Seated r α c b' (topOf w g H) g k q t := by
  have two : ∀ {j}, g ≠ j → w.1.col j = w.1.col g → SevenLastHomeOutLess.Two r α c j := fun {j} gj ej => by
    obtain ⟨x, hx, ne⟩ : ∃ x, Fo r α c x ∧ w.1.col x ≠ w.1.col g := by
      obtain ⟨x, x', hx, hx', hc⟩ := hu
      by_cases h : w.1.col x = w.1.col g
      · exact ⟨x', hx', fun h' => hc (h.trans h'.symm)⟩
      · exact ⟨x, hx, h⟩
    exact ⟨g, x, gj, fun h => ne (by rw [h, ej]), C.foll.1, hx, ne.symm⟩
  exact three_of_level C e1 e2 ((F.near D C.foll.1 C.own.1).2 (.inl (trio_two C hu).1)) ((F.near D C.foll.2.1 C.own.2.1).2 (.inl (two C.ne.1 e1)))
    ((F.near D C.foll.2.2 C.own.2.2).2 (.inl (two C.ne.2.1.symm e2)))

/-- Beside them every final view of a leader reads `Z`. -/
theorem seat_level {a : Fin w.1.m} (S : Seated r α c b' Z g k q t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Y) : Y = Z := by
  by_cases h : (plc r α c t g).2 = rowOf w.1.col Y g
  · have := rowOf_sub (w := w) Z Y g
    rw [S.rest.1.1] at h; linarith
  by_cases h' : (plc r α c t k).2 = rowOf w.1.col Y k
  · have := rowOf_sub (w := w) Z Y k
    rw [S.rest.2.1.1] at h'; linarith
  exact absurd (off_one D A tm hp hF S.foll.1 h S.foll.2.1 h') S.ne.1

/-- A follower more than `1/4` off its row: no leader has a final view. -/
theorem seat_no_final (S : Seated r α c b' Z g k q t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) (hf : Fo r α c f)
    (off : 1 / 4 < |(plc r α c t f).2 - rowOf w.1.col Z f|) : ¬ SeesFinal r α c t p := by
  rintro ⟨a, -, Y, hF⟩
  obtain ⟨z, z'⟩ := in_of_snd D hS
  obtain rfl := seat_level S D A (SevenLastMono.team_in D z z') hp hF
  exact absurd (near_final D hp hF hf) (not_le.2 off)

/-- The height that a follower reads beside them is `Z`. -/
theorem seat_read {a : Fin w.1.m} (hg : (plc r α c t g).2 = rowOf w.1.col Z g) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (V : Views w.1.col (plc r α c t) i a X) (fg : Fo r α c g) (gi : g ≠ i) : X = Z := by
  have h1 := view_exact D A V fg gi
  have h2 := rowOf_sub (w := w) Z X g
  linarith

/-! ## 4. A follower by the row of the leaders -/

/-- **A follower `i` is by the row of the leaders, place and target**, beside three `Seated` followers, the leaders `Apart` and neither inside: over in time.  No leader ever has a good view, and there is no homecoming. -/
theorem stray_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (Fr : Free r α c b b' l l' s) (S : Seated r α c b' Z g k q s) (hi : Fo r α c i)
    (h1 : |(plc r α c s i).2 - leadRow w l Z| ≤ 1 / 4) (h2 : |(tgt r α c s i).2 - leadRow w l Z| ≤ 1 / 4) (hE : r.EpochsBetween (blindEpochs J N) s T) : False := by
  have D := O.duo
  have fg := S.foll.1
  have farg := leadRow_far A fg Z
  have fari := leadRow_far A hi Z
  have gi : g ≠ i := by
    rintro rfl
    rw [S.rest.1.1] at h1; linarith
  have calm : ∀ {t}, Seated r α c b' Z g k q t → |(plc r α c t i).2 - leadRow w l Z| ≤ 1 / 4 → ¬ ∃ H, HomeX (plc r α c t) H := fun {t} S h1 => by
    rintro ⟨X, hX⟩
    rw [hX.1 i (D.inner t hi), ← hX.1 g (D.inner t fg), S.rest.1.1] at h1
    linarith
  have dark : ∀ {t}, t ≤ T → Free r α c b b' l l' t → Seated r α c b' Z g k q t → |(plc r α c t i).2 - leadRow w l Z| ≤ 1 / 4 →
      ∀ β p, Leads (plc r α c t) β p → r.Looks t p → ¬ Snd w.1.col (plc r α c t) p := fun {t} ht Fr S h1 β p hp hl hS => by
    have nf := seat_no_final S D A hp hS hi (by
      by_contra h
      have h := not_lt.1 h
      rw [abs_sub_comm] at h
      have := abs_add_le (rowOf w.1.col Z i - (plc r α c t i).2) ((plc r α c t i).2 - leadRow w l Z)
      rw [sub_add_sub_cancel] at this
      linarith)
    obtain ⟨X, hX⟩ := reunion_of O ht A Fr hp hl hS nf
    rcases hX.view with h | ⟨-, on, -⟩
    · exact calm S h1 ⟨X, h⟩
    have og := on g fg
    have oi := on i hi
    rw [S.rest.1.1] at og
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    have rl : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast rk_pos (mem_palette w.1.col l)
    have e1 := rowOf_sub (w := w) Z X g
    have e2 := rowOf_sub (w := w) Z X i
    rcases og with og | og <;> rcases oi with oi | oi
    · rw [oi, ← og] at h1; linarith
    · rw [oi] at a1 a2
      unfold leadRow at a1 a2
      unfold rowOf at og a1 a2
      unfold row at og a1 a2
      rcases le_or_gt (rk (palette w.1.col) (w.1.col l)) (rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col i)) with h | h
      · have : (rk (palette w.1.col) (w.1.col l) : ℝ) ≤ rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col i) := by exact_mod_cast h
        linarith
      · have : (rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col i) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast h
        linarith
    · unfold leadRow row at a1 a2; linarith
    · rw [show (plc r α c t i).2 = rowOf w.1.col Z i by linarith] at h1; linarith
  have run : ∀ t, s ≤ t → t ≤ T → Free r α c b b' l l' t ∧ Seated r α c b' Z g k q t ∧ |(plc r α c t i).2 - leadRow w l Z| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - leadRow w l Z| ≤ 1 / 4 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨Fr, S, h1, h2⟩
    | succ t ht ih =>
      intro hh
      obtain ⟨Fr, S, h1, h2⟩ := ih (by omega)
      have tT : t ≤ T := by omega
      have K : Dark r α c t t := ⟨fun τ a1 a2 => by obtain rfl := le_antisymm a2 a1; exact calm S h1,
        fun τ a1 a2 β p hp hl hS => by obtain rfl := le_antisymm a2 a1; exact absurd hS (dark tT Fr S h1 β p hp hl)⟩
      refine ⟨Fr.next O tT n8 A K, S.next O tT A Fr.2.1, ?_⟩
      rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e2, e1]
        refine ⟨?_, h2⟩
        show |(plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) - leadRow w l Z| ≤ 1 / 4
        rw [show (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) - leadRow w l Z =
          ((plc r α c t i).2 - leadRow w l Z) + β * (((tgt r α c t i).2 - leadRow w l Z) - ((plc r α c t i).2 - leadRow w l Z)) by ring]
        exact abs_mix h1 h2 b0 b1
      · rw [e1]
        refine ⟨h1, ?_⟩
        rcases look_apart O tT A Fr hi hl with h | ⟨X, ⟨-, -, V⟩, -, h⟩
        · rw [h]; exact h1
        · obtain rfl := seat_read S.rest.1.1 D A V fg gi
          exact h
  exact SevenLastHomeAlone.blind_over (g := g) (y := rowOf w.1.col Z g) O hB hN hJ fg (fun τ a1 a2 => calm (run τ a1 a2).2.1 (run τ a1 a2).2.2.1)
    (fun τ a1 a2 hl => dark a2 (run τ a1 a2).1 (run τ a1 a2).2.1 (run τ a1 a2).2.2.1 b' l' (D.lead' τ) hl) (fun τ a1 a2 => (run τ a1 a2).2.1.rest.1) hE

/-- Whoever takes the colour of the leaders for its own is not by another follower. -/
theorem read_far (D : Duo r α c e b b' l l') (A : Apart r α c l l') (V : Views w.1.col (plc r α c t) i (w.1.col l) X) (hj : Fo r α c j) (ji : j ≠ i) : 3 / 4 ≤ |(plc r α c t j).2 - (plc r α c t i).2| := by
  have h1 := view_exact D A V hj ji
  have h2 := leadRow_far A hj X
  have h3 : |(plc r α c t i).2 - leadRow w l X| ≤ 1 / 4 := V.own.1
  have := abs_add_le ((plc r α c t j).2 - (plc r α c t i).2) ((plc r α c t i).2 - leadRow w l X)
  rw [sub_add_sub_cancel, h1] at this
  rw [h1]; linarith

/-- **A follower takes the colour of the leaders for its own while `Mostly` holds**, and afterwards no leader is inside: over in time. -/
theorem read_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Mostly r α c b H t) (Fr : Free r α c b b' l l' (t + 1)) (hi : Fo r α c i) (hl : r.Looks t i)
    (V : Views w.1.col (plc r α c t) i (w.1.col l) X) (h2 : |(tgt r α c (t + 1) i).2 - leadRow w l X| ≤ 1 / 4) (hE : r.EpochsBetween (blindEpochs J N) (t + 1) T) : False := by
  have D := O.duo
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have tT : t ≤ T := (Nat.le_succ t).trans (epochs_le hE)
  have e0 := (D.look hl).2.1
  have by1 : ∀ {j}, Fo r α c j → Own b' (plc r α c 0 j).1 → |(plc r α c t j).2 - H| ≤ 1 / 4 := fun hj oj => (F.near D hj oj).1.1
  have gH : (plc r α c t g).2 = H := (F.holds D hu C).1.1
  have gi : g ≠ i := by
    rintro rfl
    have := read_far D A V C.foll.2.1 C.ne.1.symm
    rw [gH] at this; linarith [by1 C.foll.2.1 C.own.2.1]
  have oth : ∀ {j}, Fo r α c j → Own b' (plc r α c 0 j).1 → j ≠ i := fun {j} hj oj => by
    rintro rfl
    have := read_far D A V C.foll.1 gi
    rw [gH, abs_sub_comm] at this; linarith [by1 hj oj]
  have gap0 : ∀ {j}, Fo r α c j → j ≠ i → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 := fun hj ji => by
    unfold gap; rw [view_exact D A V hj ji, sub_self, abs_zero]; norm_num
  have hue : ∀ {j}, Fo r α c j → Own b' (plc r α c 0 j).1 → w.1.col j = w.1.col g := fun hj oj => one_hue (gap0 hj (oth hj oj)) (gap0 C.foll.1 gi) (by rw [gH]; exact by1 hj oj)
  have S := seat_of F D hu C (hue C.foll.2.1 C.own.2.1) (hue C.foll.2.2 C.own.2.2)
  obtain rfl := seat_read S.rest.1.1 D A V C.foll.1 gi
  have h0 : 0 ≤ offs b' (plc r α c t l').1 := by have := Fr.2.1; rwa [e0] at this
  exact stray_over O n8 hB hN hJ A Fr (S.next O tT A h0) hi (by rw [e0]; exact V.own.1) h2 hE

/-! ## 5. Neither leader inside: over in time, or `l'` reads a service from its end -/

/-- `l'` looks from its end `(b', H)` and has a good view that is not final, so the view of a service. -/
def Serves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  (r.Looks t l' ∧ Snd w.1.col (plc r α c t) l') ∧ plc r α c t l' = (b', H) ∧ ¬ SeesFinal r α c t l'

/-- The epochs of `free_serves`; `S` is `SevenStartEnds.size`. -/
def serveEpochs (J N S : ℕ) : ℕ := apartEpochs J N S + (1 + goneEpochs J N)

/-- **`l` reads a service on `H` while both leaders are at their ends, and a follower `f` is far under its row**: over in time, or `l'` reads a service from its end. -/
theorem after_service (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Mostly r α c b H v) (C : Trio r α c b' g k q) (c1 : w.1.col k = w.1.col g) (c2 : w.1.col q = w.1.col g)
    (hf : Fo r α c f) (rf : rowOf w.1.col (topOf w g H) f ≤ H - 1) (low : (plc r α c v f).2 < rowOf w.1.col (topOf w g H) f - 1 / 4 ∧ (tgt r α c v f).2 < rowOf w.1.col (topOf w g H) f - 1 / 4)
    (p1 : plc r α c v l = (b, H)) (p2 : plc r α c v l' = (b', H)) (z2 : 0 ≤ offs b' (tgt r α c v l').1) (hE : r.EpochsBetween (1 + goneEpochs J N) v T) :
    ∃ τ, v ≤ τ ∧ τ ≤ T ∧ Mostly r α c b H τ ∧ Serves r α c b' l' H τ := by
  have D := O.duo
  have rg : rowOf w.1.col (topOf w g H) g = H := row_topOf rfl
  generalize hZ : topOf w g H = Z at rf low rg
  have S : Seated r α c b' Z g k q v := hZ ▸ seat_of F D hu C c1 c2
  have fg := C.foll.1
  have fgn : f ≠ g := fun h => by have := rf; rw [h, rg] at this; linarith
  have o2 : offs b' (plc r α c v l').1 = 0 := by rw [p2]; exact offs_base D.b0'
  have hE' := epochs_fewer hE (Nat.le_add_left _ _)
  have far : 3 / 4 ≤ |rowOf w.1.col Z f - 1 / 4 - leadRow w l Z| := by
    rcases le_abs.1 (leadRow_far A hf Z) with h | h
    · exact le_abs.2 (.inl (by linarith))
    · exact le_abs.2 (.inr (by linarith))
  have calm : ∀ {t}, (plc r α c t g).2 = H → (plc r α c t f).2 < rowOf w.1.col Z f - 1 / 4 → ¬ ∃ H, HomeX (plc r α c t) H := fun {t} h1 h2 => by
    rintro ⟨X, hX⟩
    have a1 := hX.1 g (D.inner t fg)
    have a2 := hX.1 f (D.inner t hf)
    linarith
  have nofin : ∀ {t β p}, Seated r α c b' Z g k q t → (plc r α c t f).2 < rowOf w.1.col Z f - 1 / 4 → Leads (plc r α c t) β p → Snd w.1.col (plc r α c t) p → ¬ SeesFinal r α c t p := fun {t β p} S h2 hp hS =>
    seat_no_final S D A hp hS hf (lt_abs.2 (.inr (by linarith)))
  rcases z2.lt_or_eq with z | z
  · exact (out_ends O hB hN hJ A S o2.ge z (.inr ⟨f, hf, by rw [rg]; linarith, by rw [rg]; linarith⟩) hE').elim
  have hz1 : (tgt r α c v l').1 = b' := offs_inj D.b0' (z.symm.trans (offs_base D.b0').symm)
  rcases lt_trichotomy (tgt r α c v l').2 H with y | y | y
  · exact (lag_ends O hB hN hJ A S o2.ge (by rw [rg]; exact below_of ⟨z2, y⟩) hf low hE').elim
  · -- `l'` rests at its end
    have hz : tgt r α c v l' = (b', H) := Prod.ext hz1 y
    by_contra no
    push Not at no
    obtain ⟨T₂, ⟨u', E, hu'⟩, hE₂⟩ := epochs_add 1 hE
    have hu' : u' ≤ T₂ := hu'
    have T2 := epochs_le hE₂
    -- the way of `l`: its target is not inside, or it is inside, or it is still at its end
    let Way : ℕ → Prop := fun t => 0 ≤ offs b (tgt r α c t l).1 ∨ offs b (plc r α c t l).1 < 0 ∨ plc r α c t l = (b, H)
    let Inv : ℕ → Prop := fun t => Mostly r α c b H t ∧ ((plc r α c t f).2 < rowOf w.1.col Z f - 1 / 4 ∧ (tgt r α c t f).2 < rowOf w.1.col Z f - 1 / 4) ∧
      (plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)) ∧ Way t
    -- `l'` does not look before `T₂`
    have still : ∀ t, v ≤ t → t < T₂ → Inv t → ¬ r.Looks t l' := by
      rintro t h1 h2 ⟨F, L, ⟨q1, q2⟩, -⟩ hl
      have tT : t ≤ T := by omega
      have S : Seated r α c b' Z g k q t := hZ ▸ seat_of F D hu C c1 c2
      have gH : (plc r α c t g).2 = H := S.rest.1.1.trans rg
      have hH := calm gH L.1
      have hS : ¬ Snd w.1.col (plc r α c t) l' := fun hS => no t h1 tT F ⟨⟨hl, hS⟩, q1, nofin S L.1 (D.lead' t) hS⟩
      obtain ⟨q3, h⟩ := bad_end O tT hl hH hS fg gH q1
      have o : 0 ≤ offs b' (plc r α c t l').1 := by rw [q1, offs_base D.b0']
      have S' := S.next O tT A o
      have L' := low_next S O tT A hf fgn far L
      have o' : 0 ≤ offs b' (plc r α c (t + 1) l').1 := by rw [q3, offs_base D.b0']
      have hG := epochs_earlier (show t + 1 ≤ T₂ by omega) hE₂
      rcases h with h | h
      · exact past_ends O hB hN hJ A S' o' (by rw [rg]; exact h) hG
      · exact lag_ends O hB hN hJ A S' o' (by rw [rg]; exact below_of h.2) hf L' hG
    have step : ∀ t, v ≤ t → t < T₂ → Inv t → Inv (t + 1) := by
      intro t h1 h2 I
      have nl := still t h1 h2 I
      obtain ⟨F, L, ⟨q1, q2⟩, W⟩ := I
      have tT : t ≤ T := by omega
      have S : Seated r α c b' Z g k q t := hZ ▸ seat_of F D hu C c1 c2
      have gH : (plc r α c t g).2 = H := S.rest.1.1.trans rg
      have hH := calm gH L.1
      have o : 0 ≤ offs b' (plc r α c t l').1 := by rw [q1, offs_base D.b0']
      have q' : plc r α c (t + 1) l' = (b', H) ∧ tgt r α c (t + 1) l' = (b', H) := by
        rcases D.one t l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
        · rw [e1, e2, q1, q2]; exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
        · exact absurd hl nl
      have W' : Way (t + 1) := by
        show 0 ≤ offs b (tgt r α c (t + 1) l).1 ∨ offs b (plc r α c (t + 1) l).1 < 0 ∨ plc r α c (t + 1) l = (b, H)
        rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2]
          by_cases hz : 0 ≤ offs b (tgt r α c t l).1
          · exact .inl hz
          have hz := not_le.1 hz
          have em : offs b (partWay (plc r α c t l) (tgt r α c t l) β).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := offs_mix D.b0 _ _ _
          rcases b0.eq_or_lt with h | bp
          · have : partWay (plc r α c t l) (tgt r α c t l) β = plc r α c t l := by rw [← h]; unfold partWay; exact Prod.ext (by simp) (by simp)
            rw [this]; exact W.imp_left fun h => h
          have hp : offs b (plc r α c t l).1 ≤ 0 := by
            rcases W with h | h | h
            · linarith
            · exact h.le
            · rw [h, offs_base D.b0]
          exact .inr (.inl (by rw [em]; nlinarith [mul_pos bp (neg_pos.2 hz), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 hp)]))
        · rw [e1]
          rcases lt_or_ge (offs b (plc r α c t l).1) 0 with hp | hp
          · exact .inr (.inl hp)
          by_cases hS : Snd w.1.col (plc r α c t) l
          · obtain ⟨z, z'⟩ := in_of_snd D hS
            have tm := SevenLastMono.team_in D z z'
            have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z hp).trans (offs_base D.b0).symm)
            obtain ⟨a, ha, -, Y, hI | hF⟩ := id hS
            · have t1 := (SevenLastHomeOutRest.serve_top tm (D.lead t) hI (D.lead t) home).1
              have t2 := (SevenLastHomeOutRest.serve_top tm (D.lead t) hI (D.lead' t) (by rw [q1])).1
              rw [q1] at t2
              exact .inr (.inr (Prod.ext home (t1.trans t2.symm)))
            · exact absurd ⟨a, ha, Y, hF⟩ (nofin S L.1 (D.lead t) hS)
          · exact .inl ((le_min (by norm_num) hp).trans (D.symm.bad_mono hl ⟨hH, hS⟩).1)
      refine ⟨?_, low_next S O tT A hf fgn far L, q', W'⟩
      rcases mostly_keep F O tT A o hH with h | ⟨i, X, hi, hl, ⟨hb, -⟩, V, bd, own⟩
      · exact h
      exfalso
      have hG : r.EpochsBetween (blindEpochs J N) (t + 1) T := epochs_fewer (epochs_earlier (show t + 1 ≤ T₂ by omega) hE₂) (by unfold goneEpochs blindEpochs; omega)
      have ob : offs b (plc r α c t l).1 = 0 := by rw [hb]; exact offs_base D.b0
      by_cases hz : 0 ≤ offs b (tgt r α c t l).1
      · exact read_over O n8 hu hB hN hJ A F (free_quiet ⟨⟨ob.ge, hz⟩, o, by rw [q2, offs_base D.b0']⟩ D hi hl) hi hl V bd hG
      rcases W with h | h | h
      · exact hz h
      · linarith
      -- `l` is at its end, so the reader is in the half of `l'`, where everybody is by `H`
      have gi : g ≠ i := by
        rintro rfl
        have := read_far D A V C.foll.2.1 C.ne.1.symm
        rw [gH] at this; linarith [(F.near D C.foll.2.1 C.own.2.1).1.1]
      obtain rfl := seat_read S.rest.1.1 D A V fg gi
      have farg := leadRow_far A fg X
      rw [rg] at farg
      rcases F i hi with n | n
      · have := read_far D A V fg gi
        rw [gH, abs_sub_comm] at this; linarith [n.1.1]
      · have := own n.1
        rw [h] at this
        have this : H = leadRow w l X := this
        rw [← this, sub_self, abs_zero] at farg; linarith
    have run : ∀ t, v ≤ t → t ≤ T₂ → Inv t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => ⟨F, low, ⟨p2, hz⟩, .inr (.inr p1)⟩
      | succ t ht ih => exact fun h => step t ht (by omega) (ih (by omega))
    obtain ⟨u, u1, u2, ul, -⟩ := SevenLooseCut.next_look D E l'
    exact still u u1 (by omega) (run u u1 (by omega)) ul
  · -- `l'` goes up: at its next look it goes out
    exfalso
    obtain ⟨T₂, ⟨u', E, hu'⟩, hE₂⟩ := epochs_add 1 hE
    have hu' : u' ≤ T₂ := hu'
    have T2 := epochs_le hE₂
    let Inv : ℕ → Prop := fun t => Seated r α c b' Z g k q t ∧ ((plc r α c t f).2 < rowOf w.1.col Z f - 1 / 4 ∧ (tgt r α c t f).2 < rowOf w.1.col Z f - 1 / 4) ∧
      0 ≤ offs b' (plc r α c t l').1 ∧ tgt r α c t l' = tgt r α c v l'
    have still : ∀ t, v ≤ t → t < T₂ → Inv t → ¬ r.Looks t l' := by
      rintro t h1 h2 ⟨S, L, o, q2⟩ hl
      have tT : t ≤ T := by omega
      obtain ⟨e0, e1, hT⟩ := D.look hl
      have q1 : plc r α c t l' = tgt r α c v l' := e0.symm.trans q2
      have gH : (plc r α c t g).2 = H := S.rest.1.1.trans rg
      have hH := calm gH L.1
      have home' : (plc r α c t l').1 = b' := by rw [q1]; exact hz1
      have hS : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
        obtain ⟨z, z'⟩ := in_of_snd D hS
        have tm := SevenLastMono.team_in D z z'
        have hL := D.lead' t
        obtain ⟨a, ha, -, Y, hI | hF⟩ := id hS
        swap
        · exact nofin S L.1 hL hS ⟨a, ha, Y, hF⟩
        have top := (SevenLastHomeOutRest.serve_top tm hL hI hL home').1
        rw [q1] at top
        have og : Own b' (plc r α c t g).1 := by rw [D.column t (D.inner 0 fg)]; exact C.own.1
        have hY : Y = Z := by
          rcases SevenLastMono.service_good tm hL hI (D.inner t fg).foll (fun β p hp ho => by
            rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (own_unique hp.1 hL.1 (tm.onCol (D.inner t fg).foll) ho og) D.ne
            · exact home') with h | h
          · linarith
          · unfold gap at h
            have := rowOf_sub (w := w) Y Z g
            linarith
        subst hY
        have rfY := rowOf_le w.1.col Y f
        obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hL hI
        rcases (Sv.foll f (D.inner t hf).foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩
        · linarith [L.1]
        · linarith [L.1]
        · have h3 := (Sv.foll f (D.inner t hf).foll).2
          rcases h3 with ⟨-, h3 | h3⟩ | ⟨h3, h4, -⟩ <;> linarith [L.1]
      have ρ0 : 0 < δ / α := div_pos D.pos (D.stay t).1
      have out := high_out D.n5 (D.lead' t) D.b0' ρ0 hT hH (O.no_wait tT) hS (by rw [home']; exact offs_base D.b0') (D.inner t hf) (by rw [q1]; linarith [L.1])
      have S' := S.next O tT A o
      have L' := low_next S O tT A hf fgn far L
      exact out_ends O hB hN hJ A S' (by rw [e1]; exact o) out (.inr ⟨f, hf, by rw [rg]; linarith [L'.1], by rw [rg]; linarith [L'.2]⟩) (epochs_earlier (show t + 1 ≤ T₂ by omega) hE₂)
    have run : ∀ t, v ≤ t → t ≤ T₂ → Inv t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => ⟨S, low, o2.ge, rfl⟩
      | succ t ht ih =>
        intro h
        have I := ih (by omega)
        have nl := still t ht (by omega) I
        obtain ⟨S, L, o, q2⟩ := I
        have tT : t ≤ T := by omega
        refine ⟨S.next O tT A o, low_next S O tT A hf fgn far L, ?_⟩
        rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
        · rw [e2, e1]
          refine ⟨?_, q2⟩
          have o' : 0 ≤ offs b' (tgt r α c t l').1 := by rw [q2]; exact z2
          show 0 ≤ offs b' ((plc r α c t l').1 + β * ((tgt r α c t l').1 - (plc r α c t l').1))
          rw [offs_mix D.b0']; nlinarith [mul_nonneg b0 o', mul_nonneg (sub_nonneg.2 b1) o]
        · exact absurd hl nl
    obtain ⟨u, u1, u2, ul, -⟩ := SevenLooseCut.next_look D E l'
    exact still u u1 (by omega) (run u u1 (by omega)) ul

/-- **Leaders `Apart`, neither inside, `Mostly`, three followers of one colour in the half of `l'`, and a follower of a later row far under `H`**: over in time, or at some time `l'` reads a service on `H` from its end, still `Mostly`. -/
theorem free_serves (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (Fr : Free r α c b b' l l' s) (F : Mostly r α c b H s) (C : Trio r α c b' g k q) (c1 : w.1.col k = w.1.col g)
    (c2 : w.1.col q = w.1.col g) (hf : Fo r α c f) (L : FarUnder r α c H f s) (rf : rowOf w.1.col (topOf w g H) f ≤ H - 1) (hE : r.EpochsBetween (serveEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Mostly r α c b H τ ∧ Serves r α c b' l' H τ := by
  have D := O.duo
  have fg := C.foll.1
  have rg : rowOf w.1.col (topOf w g H) g = H := row_topOf rfl
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have T1 := epochs_le hE₂
  have calm : ∀ {t}, Mostly r α c b H t → FarUnder r α c H f t → ¬ ∃ H, HomeX (plc r α c t) H := fun {t} F L => by
    rintro ⟨X, hX⟩
    have a1 := hX.1 g (D.inner t fg)
    have a2 := hX.1 f (D.inner t hf)
    have a3 : (plc r α c t g).2 = H := (F.holds D hu C).1.1
    linarith [L.1]
  let Good : ℕ → Prop := fun t => ∀ β p, Leads (plc r α c t) β p → r.Looks t p → Snd w.1.col (plc r α c t) p → SeesFinal r α c t p
  let Inv : ℕ → Prop := fun t => Free r α c b b' l l' t ∧ Mostly r α c b H t ∧ FarUnder r α c H f t
  have dark : ∀ {t}, Inv t → Good t → Dark r α c t t := fun {t} I G =>
    ⟨fun τ a1 a2 => by obtain rfl := le_antisymm a2 a1; exact calm I.2.1 I.2.2, fun τ a1 a2 => by obtain rfl := le_antisymm a2 a1; exact G⟩
  have step : ∀ {t}, t < T₁ → Inv t → Good t → Inv (t + 1) := fun {t} h I G => by
    have Fr' := I.1.next O (by omega) n8 A (dark I G)
    obtain ⟨Fr, F, L⟩ := I
    rcases mostly_keep F O (by omega) A Fr.2.1 (calm F L) with F' | ⟨i, X, hi, hl, -, V, bd, -⟩
    · exact ⟨Fr', F', L.next D hf F'⟩
    · exact (read_over O n8 hu hB hN hJ A F Fr' hi hl V bd (epochs_fewer (epochs_earlier (show t + 1 ≤ T₁ by omega) hE₂) (by unfold goneEpochs blindEpochs; omega))).elim
  have run : ∀ t, s ≤ t → t ≤ T₁ → (∀ τ, s ≤ τ → τ < t → Good τ) → Inv t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ _ => ⟨Fr, F, L⟩
    | succ t ht ih => exact fun h G => step (by omega) (ih (by omega) fun τ a1 a2 => G τ a1 (by omega)) (G t ht (by omega))
  by_cases hv : ∃ v, s ≤ v ∧ v ≤ T₁ ∧ ¬ Good v
  swap
  · have G : ∀ τ, s ≤ τ → τ ≤ T₁ → Good τ := fun τ a1 a2 => by_contra fun h => hv ⟨τ, a1, a2, h⟩
    refine (apart_ends (O.mono T1) n8 hB hN hJ A Fr ⟨fun τ a1 a2 => ?_, fun τ a1 a2 => G τ a1 a2⟩ hE₁).elim
    have I := run τ a1 a2 fun σ b1 b2 => G σ b1 (by omega)
    exact calm I.2.1 I.2.2
  obtain ⟨v1, v2, v3⟩ := Nat.find_spec hv
  have mn := fun τ (h : τ < Nat.find hv) => Nat.find_min hv h
  generalize Nat.find hv = v at v1 v2 v3 mn
  obtain ⟨Fr, F, L⟩ := run v v1 v2 fun τ a1 a2 => by_contra fun h => mn τ a2 ⟨a1, by omega, h⟩
  have vT : v ≤ T := v2.trans T1
  simp only [Good] at v3
  push Not at v3
  obtain ⟨β, p, hp, hl, hS, nf⟩ := v3
  obtain ⟨X, hX⟩ := reunion_of O vT A Fr hp hl hS nf
  rcases hX.view with h | ⟨⟨q1, q2⟩, on, -⟩
  · exact absurd ⟨X, h⟩ (calm F L)
  have gH : (plc r α c v g).2 = H := (F.holds D hu C).1.1
  have κ0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have rk1 : ∀ j, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := fun j => by exact_mod_cast rk_pos (mem_palette w.1.col j)
  obtain rfl : X = H := by
    rcases on g fg with h | h
    · linarith
    exfalso
    have hX' : H + 3 / 2 ≤ X := by have := rk1 g; unfold rowOf row at h; linarith
    refine nf (rows_good D A (fun j hj => (on j hj).resolve_left fun h => ?_) (fun γ m hm => ?_) p).2
    · linarith [(mostly_top F hj).1]
    · have fl : floor w X ≤ X := by unfold SevenLastHomeOutHalf.floor row; linarith
      rcases D.third hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [q1]; exact ⟨rfl, fl, le_rfl⟩
      · rw [q2]; exact ⟨rfl, fl, le_rfl⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · exact ⟨v, v1, vT, F, ⟨hl, hS⟩, q2, nf⟩
  -- `f` is on its row under `X`
  have ef : (plc r α c v f).2 = rowOf w.1.col X f := (on f hf).resolve_left fun h => by linarith [L.1]
  have tf : (tgt r α c v f).2 ≤ (plc r α c v f).2 := by
    rcases F f hf with n | n
    · linarith [(abs_le.1 n.1.1).1, L.1]
    · exact n.2.1
  have rel := rowOf_sub (w := w) (topOf w g X) X f
  have rel' : topOf w g X - X = rk (palette w.1.col) (w.1.col g) + 1 / 2 := by unfold topOf; ring
  have := rk1 g
  obtain ⟨τ, h1, h2, h3⟩ := after_service O n8 hu hB hN hJ A F C c1 c2 hf rf ⟨by linarith, by linarith⟩ q1 q2 Fr.2.2 (epochs_earlier v2 hE₂)
  exact ⟨τ, v1.trans h1, h2, h3⟩

/-! ## 6. The residual -/

/-- **The residual, a condition on one state and its event**: `Ripe`; and if the leaders are `Apart` and neither is inside, `l'` looks from its end `(b', H)` and reads a service, not a final phase (`Serves`); and if they are `Apart`, `l'` is not `Shut`. -/
structure Rind (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  ripe : Ripe r α c b b' l l' H t
  free : Apart r α c l l' → Free r α c b b' l l' t → Serves r α c b' l' H t
  shut : Apart r α c l l' → ¬ Shut r α c b' l' t

/-- The epochs of `ripe_rind`; `S` is `SevenStartEnds.size`. -/
def rindEpochs (J N S : ℕ) : ℕ := (1 + serveEpochs J N S) + goneEpochs J N

/-- **From `Ripe`, the leaders `Apart` and neither inside**: over in time, or `l'` reads a service on `H` from its end, still `Mostly`. -/
theorem ripe_serves (h : Ripe r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (Fr : Free r α c b b' l l' s) (hE : r.EpochsBetween (1 + serveEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Mostly r α c b H τ ∧ Serves r α c b' l' H τ := by
  have D := O.duo
  have hu := h.blot.stain.hues
  have F := h.blot.stain.foll
  have sT := epochs_le hE
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have gH : (plc r α c s g).2 = H := (F.holds D hu C).1.1
  rcases h.who with ⟨hl, hS⟩ | ⟨-, i, a, Z, ⟨inn, hl, ne⟩, -⟩
  · by_cases hF : SeesFinal r α c s l'
    · obtain ⟨a, -, Y, hF⟩ := hF
      have hL := D.lead' s
      obtain ⟨f, hf, L⟩ := deep_ex F D n8 hu hL hF
      have hue : ∀ {j}, Fo r α c j → Own b' (plc r α c 0 j).1 → w.1.col j = w.1.col g := fun hj oj =>
        one_hue (gap_final D hL hF hj) (gap_final D hL hF C.foll.1) (by rw [gH]; exact (F.near D hj oj).1.1)
      have c1 := hue C.foll.2.1 C.own.2.1
      have c2 := hue C.foll.2.2 C.own.2.2
      obtain ⟨z, z'⟩ := in_of_snd D hS
      obtain rfl := seat_level (seat_of F D hu C c1 c2) D A (SevenLastMono.team_in D z z') hL hF
      refine free_serves O n8 hu hB hN hJ A Fr F C c1 c2 hf L ?_ (epochs_fewer hE (Nat.le_add_left _ _))
      have n1 := (abs_le.1 (near_final D hL hF hf)).1
      have lt : rowOf w.1.col (topOf w g H) f < H := by linarith [L.1]
      unfold rowOf row topOf at lt ⊢
      have : (rk (palette w.1.col) (w.1.col g) : ℝ) < rk (palette w.1.col) (w.1.col f) := by linarith
      have : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast this
      linarith
    · obtain ⟨X, hX⟩ := reunion_of O sT A Fr (D.lead' s) hl hS hF
      have low := h.blot.stain.base.2
      have q2 : plc r α c s l' = (b', X) ∧ X = H := by
        rcases hX.view with hH | ⟨⟨-, q2⟩, on, -⟩
        · have a1 := hH.1 g (D.inner s C.foll.1)
          have hx : X = H := a1.symm.trans gH
          have base := h.blot.stain.base.1
          have a2 := (hH.2.1 b' l' (D.lead' s)).2
          rw [base, offs_base D.b0'] at a2
          exact ⟨Prod.ext base (by simpa using a2), hx⟩
        · refine ⟨q2, ?_⟩
          rw [q2] at low
          have low : X ≤ H := low
          rcases on g C.foll.1 with h | h
          · linarith
          · linarith [rowOf_le w.1.col X g]
      exact ⟨s, le_rfl, sT, F, ⟨hl, hS⟩, by rw [q2.1, q2.2], hF⟩
  · exfalso
    have hi : Fo r α c i := D.inner 0 inn
    have e1 := (D.look hl).2.1
    rcases look_apart O sT A Fr hi hl with h | ⟨X, ⟨-, -, V⟩, -, bd⟩
    · refine ne ?_
      have := foll_rest (H := (plc r α c s i).2) (t := s + 1) D hi ⟨by rw [e1], h⟩
      rwa [e1] at this
    · obtain ⟨x, ⟨x', E, hx⟩, hE'⟩ := epochs_add 1 hE
      have hx : x' ≤ x := hx
      obtain ⟨v, v1, v2, -⟩ := SevenLooseCut.next_look D E i
      exact read_over O n8 hu hB hN hJ A F (free_quiet Fr D hi hl) hi hl V bd (epochs_fewer (epochs_earlier (show s + 1 ≤ x by omega) hE') (by unfold serveEpochs goneEpochs blindEpochs; omega))

/-- `Mostly` and `Serves` make a `Ripe` state, case (i). -/
theorem ripe_of_serves (F : Mostly r α c b H t) (R : Serves r α c b' l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) : Ripe r α c b b' l l' H t := by
  obtain ⟨⟨hl, hS⟩, hp, nf⟩ := R
  have hz : tgt r α c t l' = (b', H) := (O.duo.look hl).1.trans hp
  exact ⟨⟨rest_view F ⟨hp, hz⟩ O ht n8 hu hl hS, fun lt => by rw [hz] at lt; exact absurd lt (lt_irrefl _)⟩, .inl ⟨hl, hS⟩, fun _ _ _ h => absurd h nf⟩

/-- **From `Ripe`**: over in time, or `Rind` at the same time or later. -/
theorem ripe_rind (h : Ripe r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (rindEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Rind r α c b b' l l' H τ := by
  have D := O.duo
  unfold rindEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have T1 := epochs_le hE₂
  have shut : ∀ {τ}, τ ≤ T₁ → Ripe r α c b b' l l' H τ → Apart r α c l l' → ¬ Shut r α c b' l' τ := fun {τ} a R A S =>
    shut_ends O hB hN hJ A (by rw [R.blot.stain.base.1, offs_base D.b0']) S (epochs_earlier a hE₂)
  by_cases h' : Apart r α c l l' ∧ Free r α c b b' l l' s
  · obtain ⟨τ, a1, a2, F, R⟩ := ripe_serves h (O.mono T1) n8 hB hN hJ h'.1 h'.2 hE₁
    have K := ripe_of_serves F R O (a2.trans T1) n8 h.blot.stain.hues
    exact ⟨τ, a1, a2.trans T1, K, fun _ _ => R, shut a2 K⟩
  · exact ⟨s, le_rfl, (epochs_le hE₁).trans T1, h, fun A Fr => absurd ⟨A, Fr⟩ h', shut (epochs_le hE₁) h⟩

/-- **Case (iv) in the residual**: if the target of `l'` is below `H`, then the leader `l` is inside, with its place or with its target, and every follower has its place or its target at most `1/4` under its own row; the rows are those that put the followers of the half of `l'` on `H`. -/
theorem Rind.sunk (h : Rind r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (lt : (tgt r α c t l').2 < H) :
    (offs b (plc r α c t l).1 < 0 ∨ offs b (tgt r α c t l).1 < 0) ∧
      ∃ g, (Fo r α c g ∧ Own b' (plc r α c 0 g).1) ∧ ∀ f, Fo r α c f → rowOf w.1.col (topOf w g H) f - 1 / 4 ≤ (plc r α c t f).2 ∨ rowOf w.1.col (topOf w g H) f - 1 / 4 ≤ (tgt r α c t f).2 := by
  have L := h.ripe.blot.sunk lt
  have St := h.ripe.blot.stain
  have A := L.apart
  have S : Sinking r α c b' l' H t := by
    rcases St.why with ⟨hr, -⟩ | ⟨S, -⟩
    · rw [hr.2] at lt; exact absurd lt (lt_irrefl _)
    · exact S
  constructor
  · by_contra no
    push Not at no
    obtain ⟨⟨hl, -⟩, hp, -⟩ := h.free A ⟨no, S.1.1, S.2.1⟩
    rw [(D.look hl).1, hp] at lt
    exact lt_irrefl _ lt
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have same : ∀ {j}, Fo r α c j → Own b' (plc r α c 0 j).1 → w.1.col j = w.1.col g := fun {j} hj oj => by
    by_contra h
    exact L.one ⟨j, g, ⟨hj, oj⟩, ⟨C.foll.1, C.own.1⟩, h⟩
  refine ⟨g, ⟨C.foll.1, C.own.1⟩, fun f hf => ?_⟩
  by_contra no
  push Not at no
  exact h.shut A ⟨_, g, k, q, seat_of St.foll D St.hues C (same C.foll.2.1 C.own.2.1) (same C.foll.2.2 C.own.2.2), .inr (.inr (.inr ⟨by rw [row_topOf rfl]; exact below_of S.2, f, hf, no⟩))⟩

/-! ## 7. Case B with both leaders home -/

/-- `RipeLeft` with `Rind` in place of `Ripe`. -/
def RindLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Rind r α c b b' l l' H τ)

theorem RindLeft.left (h : RindLeft r α c b b' l l' H s T) : RipeLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Rind.ripe⟩

theorem rindLeft_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : RipeLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (rindEpochs J N (SevenStartEnds.size δ w.1)) σ T) : RindLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · obtain ⟨x, x1, x2, x3⟩ := ripe_rind h3 O n8 hB hN hJ (epochs_earlier h2 hE)
    exact .inr ⟨x, h1.trans x1, x2, .inr (.inr x3)⟩

/-- **`OutRipe` with `Rind` in place of `Ripe`.** -/
structure OutRind (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ RindLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutRind` is contained in `OutRipe`.** -/
theorem OutRind.outRipe (h : OutRind r α c b b' l l' X t T) : OutRipe r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outRind_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutRipe r α c b b' l l' X t σ) (hE : r.EpochsBetween (rindEpochs J N (SevenStartEnds.size δ w.1)) σ T) : OutRind r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, rindLeft_of O n8 hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutRind`, or `InLess` as it is. -/
def HomeRind (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRind r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeRind` is contained in `HomeRipe`.** -/
theorem HomeRind.homeRipe (h : HomeRind r α c b b' l l' t T) : HomeRipe r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutRind.outRipe id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeRind` for one of the leaders. -/
theorem over_or_homeRind (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + rindEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeRind r α c b b' l l' t T ∨ HomeRind r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeRipe D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outRind_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outRind_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time

end SevenLastHomeOutRipe

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
