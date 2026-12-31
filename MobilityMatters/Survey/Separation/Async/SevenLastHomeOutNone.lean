module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFoll
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutArrived

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: can all followers be off `H` with their targets?

Hub task 7863, after 7853 (`SevenLastHomeOutFoll.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: case (c) of `OldFoll` is excluded if every last signal between the first last step and the homecoming is read with the right
colour; with a foreign reading it stays open.

The first last step is at `t`: both leaders are exactly on their base columns, and `l'` has its target outside, on its height `h'` (`OutLeft`).  At `σ` there is a homecoming on `H`, and `l'` looked at none between `t` and `σ`.  **Case (c)**: at `σ`
no follower has its target on `H`.  A **`Misread`** at `v` is a call at `v` (a follower looks and gets a new target) with both leaders on their base columns in which what the follower sees also fits a colour that it does not have (the definition does not say that the new target comes from this reading).

## Results

1. **`misread_of_none`**: in case (c) there is a `Misread` at some `v` with `t ≤ v < σ`.  So without a foreign reading in this time case (c) does not occur.
2. **The residual** (`over_or_outNone`, and `over_or_homeNone` for case B with both leaders home): over in time, or `OutNone`: as `OutFoll`, but with such a `Misread` in case (c).  `OutNone` is contained in `OutFoll` (`OutNone.outFoll`).
3. **`two_rest`**: at `t` two followers of the half of `l'` rest, or the call at `t` is a `Misread`.
4. **`risen`**, whatever is read: if some follower of the half of `l'` rests at `t`, then at some time from `t` to any homecoming no follower is more than `3/4` below `h'`, and `l'` is outside then or no follower is more than `1/10` below `h'`.

## Why

* **`HalfKept` holds at `t`** also with the target of `l'` outside (`halfKept_at`).  So all followers of the half of `l'` but the nearest one rest at `t`, and there are two of them for `n ≥ 8`; or the nearest one is so low that it is off its row
  by more than `1/4`, and then it is the follower that is called at `t`, by a foreign reading.
* **The leader.**  Before the first homecoming `l'` looks only from outside.  It leaves its height `h'` only if the lowest follower is at `h' - 3/4` or higher; or more than `2/5` outside, or `2/5` outside beside `l` at `2/5`.  From the last two it
  comes to no homecoming (`Astray`): two leaders at `2/5` would wait, and a leader that comes back to `2/5` is more than `1` below a follower of its half.
* **Two followers `k`, `k'` that rest at `t`** are both called before `σ` in case (c).  At the later one of their last calls each is near its row, and `H` is near both; so they have one colour `a` (`one_colour`).  A true call that moves a follower is
  of the closest one of the colour of a leader (`Calls.close`).  So both leaders have the colour `a`, one of the two followers is the closest of this colour to `b'` and the other one to `b` (`Pair`).
* **All other followers only go down** from `t` on (`others_sink`).  The closest one to `b'`, if it is more than `3/4` below `h'`, never goes up, because this needs `l'` on its row (`Pair.first`); the closest one to `b`, if it is there, does not
  get above `h' - 3/4` (`Pair.second`).  But `OutLeft` has a follower more than `3/4` below `h'` at `t`, so by `risen` it is the closest one to `b`, and `H ≤ h' - 3/4`.  The last call of the closest one to `b'` comes before the time of `risen`, and
  puts `H` at `h' - 1/4` or higher.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with a bound by `T` on the time in question.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low, `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Eight* is `n8 : 8 ≤ n`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t`
and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Out* is `out` (the target of `l'` is outside at `t`).  *Calm* is `calm` (`l'` looks at
no homecoming from `t` on before the end of the time in question); *Before* is `before` (there is no homecoming in this time).  *True* is `true_` (no `Misread` from `t` on before `σ`).  `hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeNone`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeNone` for one of the two leaders; `noneEpochs` |
| **`over_or_outNone`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutNone`; `noneEpochs` |
| `outNone_of` | Open, Eight, Low, Rooted, `hE`, Home, Read, `h : OutFoll` | PROVED: `OutNone`; `outEpochs N` |
| `OutNone.outFoll` | `h : OutNone` | PROVED: `OutFoll` |
| **`misread_of_none`** | Open, Eight, Low, Rooted, `hE`, Home, Read, `h : OutLeft`, `tσ`, `hT` (`t ≤ σ ≤ T`), `hH : HomeX` at `σ`, Calm up to `σ`, `none` (no follower has its target on `H` at `σ`) | PROVED: a `Misread` from `t` on before `σ`; `outEpochs N` |
| **`two_rest`** | Open, Eight, Low, Rooted, `hE`, Home, Read, `low` (`l'` is at `X - 3/4` or lower) | PROVED: two resting followers of the half of `l'`, or a `Misread` at `t`; `outEpochs N` |
| **`halfKept_at`** | Open, `hn : 6 ≤ n`, Low, Rooted, `hE` | PROVED: `HalfKept` for the half of `l'` at `t`; `outEpochs N` |
| **`risen`** | Open, `tσ`, `hT`, Home, Out, `level` (the target of `l'` is on its height), `hH : HomeX` at `σ`, `hk`, `ho`, `rest` (a follower of the half of `l'` that rests at `t`) | PROVED: `Risen`, over time |
| `Astray.next` | Open, `A : Astray` at `τ`, `hτ`, `hx`, `hT` (`t ≤ τ < x ≤ T`), Home, Out, Before, `hk`, `ho`, `rest` | PROVED: `Risen` or `Astray` at `τ + 1` |
| `near_aim` | Open, `home'`, Out, Calm, `hk`, `ho`, `rest` | PROVED, over time |
| `aim_out`; `still_or_out`; `out_on` | Duo, Out, Calm; `still_or_out` also `home'`; `out_on` also `tu`, `hu` (`l'` is outside at `u ≥ t`) | PROVED, over time |
| `no_return` | Duo, `home'`, Before | PROVED, over time |
| `Wideout.next`; `not_both` | Duo, `h : Wideout`, `hH` (no homecoming); Open, `h`, `h'` (both leaders `2/5` outside or more) | PROVED, one event; one state |
| `others_sink` | Open, `A : Pair`, `place` (`l'` is not inside from `t` to `σ`), True, `hi`, `h1`, `h2` (a follower not of the pair), `sink` (its target is not above it at `t`) | PROVED, over time |
| `Pair.first`; `Pair.second` | Duo, `A : Pair`, `hl'` (`l'` is at the height `h'`), `C : Calls`; `Pair.second` also `h` (`k₂` is at `h' - 3/4` or lower) | PROVED, one look |
| `Pair.not_far`, `close_one` | Duo, and as stated | PROVED |
| **`one_colour`** | Duo, `hk`, `ne` (two followers), `L`, `L'` (their last calls), `vu` (their order), `C`, `C'` (both are true), `h`, `h'` (both are at `H` at `σ`), `z` (the target of the first is not `H`) | PROVED |
| `rest_or_last` | Duo, `rest` (the follower rests at `t`) | PROVED, over time |
| **`kind`** | Open, `h0` (`l'` is not inside), `hi`, `hl` (a follower looks) | PROVED, one look |
| `Calls.near`, `Calls.close` | `C : Calls`; `Calls.close` also `hz` (the height of the target is new) | PROVED, one look |
| `look_why_set` | `h : Team`, `ho` (`n` even), `hi`, `hT` (a look of a follower), `home` (all leaders on their base columns) | PROVED, one look |
| `half_next`, `kept_next`, `leg_or_out` | Open, `hn : 6 ≤ n`, `hB0`, `hR`, `hN`, `hE` (bounds and epochs), `J`, `J'` (`Placed` at `t` and `t + 1`), `hL` (no last step at `t`); for the first two `S : AllSink` and the state at `t`; `leg_or_out` a look of `l'` | PROVED, one event |
| `called_inside`, `nearest_at`, `nums_at`, `Placed.symm`, `Placed.all`, `Risen.mono` | as stated | PROVED |
| `Placed`, `Calm`, `Wideout`, `Risen`, `Astray`, `Misread`, `Close`, `Calls`, `Last`, `Pair`, `OutNone`, `HomeNone`, `noneEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  `look_why_set` has the proof of `SevenLastHueAfter.look_set` and says more; section 2 up to `half_next` has the proofs of `SevenLooseInner.lean` under weaker hypotheses (no
condition on the targets of the leaders).  Those accepted files are not changed.

**Not covered here.**

* **Case (c) with a `Misread`** from `t` on before `σ`: it is neither excluded nor is a run with it given.  From it on only `Back` is known, as in `SevenLastHomeOutFoll.lean`: the height of the leader that is back is not shown to be `H`, nothing is
  said about the other leader but that it is not outside, and nothing is shown to be over in time.  Which follower misreads, and what it reads, is not said.  This includes the `Misread` at `t` itself, which `OutLeft` allows (`Foreign`).
* **`Meets`**, cases (a) and (b) with a follower that rests on `H`: taken over as it is; it is its own task.
* **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader; taken over as they are, each is its own task.
* **`OldLead`** (an old target of `l`, all followers at rest) and **`Falsely`** are taken over as they are.
* `OutNone` is contained in `OutFoll`; that it is strictly smaller is not proved.  Whether `OutNone` occurs at a first last step is not known.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeNone` is stated for one only.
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

namespace SevenLastHomeOutNone

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLooseBreak (Low Opn Rel)
open SevenLastFalls (Views rk_close)

/-! ## 1. One look of a follower -/

section views

open SevenLooseHalt (inner_of)
open SevenLastFalls (gap_eq)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ : ℝ} {i : Fin n} {z : ℝ × ℝ}

/-- **One look of a follower, with its reason**: `SevenLastHueAfter.look_set`, whose proof is followed, but also a call `1/4` above the row says where the leaders are: at the level or on one of the rows. -/
theorem look_why_set (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧
      ((s = -(1 / 4) ∧ (∃ β p, Leads x β p ∧ col p = a ∧ Own β (x i).1 ∧ (x p).2 ≠ row X (rk (palette col) a) ∧ SevenLastDown.Closest x col a i β) ∧
          ∀ β p, Leads x β p → (x p).2 = X ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x p).2 = row X k) ∨
        ((s = 1 / 4 ∧ ∃ β p, Leads x β p ∧ col p = a ∧ ¬ Own β (x i).1 ∧ SevenLastDown.Closest x col a i β) ∧
          ∀ β p, Leads x β p → (x p).2 = X ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x p).2 = row X k) ∨
        (s = 0 ∧ ((∃ β q, Leads x β q ∧ col q < a ∧ (x q).2 ≠ row X (rk (palette col) (col q))) ∨
          ∀ β p, Leads x β p → col p = a → SevenLastDown.Closest x col a i β → (x p).2 = row X (rk (palette col) a)))) := by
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
  have needs : ∀ β, Needs n (palette col) W X (x i).1 a β → ∃ p, Leads x β p ∧ col p = a ∧ (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) ∧
      ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β| := by
    rintro β ⟨hβ, hcl, q, hq, q1, q2, q3⟩
    have hq' := hq
    rw [hWd] at hq'
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · have q1 : (x i).1 = β := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq'
      have q1 : (x p).1 = β := q1
      have q3 : (x p).2 - (x i).2 ≠ row X (rk (palette col) a) := q3
      exact ⟨p, ⟨hβ, by rw [q1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩, q2, fun h => q3 (by rw [h]; unfold row; ring),
        fun k hk hf hc => hcl _ (mem hk) hf hc⟩
  have back : ∀ β p, Leads x β p → col p = a → (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) → (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) →
      Needs n (palette col) W X (x i).1 a β := fun β p hp hc hne hk => by
    have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
    refine ⟨hp.1, fun q hq hf hqc => ?_, _, mem hpi, home β p hp, hc, fun h => hne ?_⟩
    · rw [hWd] at hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact le_rfl
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
        by_cases ji : j = i
        · subst ji; exact le_rfl
        · exact hk j ji hf hqc
    · have h : (x p).2 - (x i).2 = row X (rk (palette col) a) := h
      unfold row at h ⊢; linarith
  have low : LowerOff n (palette col) W X a ↔ ∃ β q, Leads x β q ∧ col q < a ∧ (x q).2 ≠ row (X + (x i).2) (rk (palette col) (col q)) := by
    constructor
    · rintro ⟨β, hβ, q, hq, q1, q2, q3⟩
      rw [hWd] at hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd q1 (hi β hβ)
      · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq
        have q3 : (x p).2 - (x i).2 ≠ row X (rk (palette col) (col p)) := q3
        exact ⟨β, p, ⟨hβ, wide_of_near q1⟩, q2, fun h => q3 (by rw [h]; unfold row; ring)⟩
    · rintro ⟨β, p, hp, q2, q3⟩
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      refine ⟨β, hp.1, _, mem hpi, h.lead_near hp, q2, fun h => q3 ?_⟩
      have h : (x p).2 - (x i).2 = row X (rk (palette col) (col p)) := h
      unfold row at h ⊢; linarith
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold row; ring
  have settled : Three.Settled n (palette col) W X a → ∀ {β p}, Leads x β p → (x p).2 = X + (x i).2 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x p).2 = row (X + (x i).2) k := by
    intro hSt β p hp
    have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
    rcases (hSt.1 β hp.1 _ (mem hpi) (h.lead_near hp)).2 with h | ⟨k, k1, k2, h⟩
    · have h : (x p).2 - (x i).2 = X := h
      exact .inl (by linarith)
    · have h : (x p).2 - (x i).2 = row X k := h
      exact .inr ⟨k, k1, k2, by unfold row at h ⊢; linarith⟩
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
  rcases hS with ⟨⟨⟨β', hN⟩, nL⟩, ⟨hSt, ⟨⟨β'', hN', hO⟩, ht⟩ | ⟨nO, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨nN, ht⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := needs β'' hN'
    exact .inr ⟨a, _, V, β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), .inl ⟨rfl, ⟨β'', p, h1, h2, hO, h3, h4⟩, fun β q hq => settled hSt hq⟩⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := needs β' hN
    exact .inr ⟨a, _, V, β, 1 / 4, b0, b1, aim _ (by rw [ht]), .inr (.inl ⟨⟨rfl, β', p, h1, h2, fun h => nO ⟨β', hN, h⟩, h4⟩, fun β q hq => settled hSt hq⟩)⟩
  · exact .inl (stay ht)
  · refine .inr ⟨a, _, V, β, 0, b0, b1, aim _ (by rw [ht, add_zero]), .inr (.inr ⟨rfl, ?_⟩)⟩
    by_cases hL : LowerOff n (palette col) W X a
    · exact .inl (low.1 hL)
    · exact .inr fun β p hp hc hk => by_contra fun h => nN ⟨⟨β, back β p hp hc h hk⟩, hL⟩

end views

/-! ## 2. The pending moves of a half, whatever the targets of the leaders are -/

section half

open Settle (mix_le)
open SevenReturns (offs_end)
open SevenRowGroups (ne_zero fol_iff at_col on_col foll_far)
open SevenSeenService (halfOf sigD below far mem_half same_half)
open SevenLooseCut (Fan inA fan_of)
open SevenLooseHalves (Fit Kept Leg Nearest nearest_ex folls mem_folls FitAt KeptAt Beside offs_way)
open SevenLoosePending (AllSink HalfKept team_le sigNum_eq folls_eq kept_of_call)
open SevenLooseInner (LastStep GoOut out_of leg_base kept_out fit_out)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g q ν : Fin w.1.n}
  {s t u T T₁ N : ℕ} {H X B a : ℝ}

/-- No leader is outside at `t`.  Nothing is said of the targets (`SevenLooseInner.Indoors` asks that they are not outside either). -/
def Placed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop := offs b (plc r α c t l).1 ≤ 0 ∧ offs b' (plc r α c t l').1 ≤ 0

theorem Placed.symm (h : Placed r α c b b' l l' t) : Placed r α c b' b l' l t := ⟨h.2, h.1⟩

theorem Placed.all (h : Placed r α c b b' l l' t) (D : Duo r α c e b b' l l') : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => by
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h.1, h.2]

/-- **A follower of the half of `l'` is called only while `l'` is strictly inside**, unless there is a last step. -/
theorem called_inside (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (J : Placed r α c b b' l l' t) (hL : ¬ LastStep r α c t) (hg : g ∈ halfOf (plc r α c t) b')
    (hC : SevenLooseCut.Called r α c t g) : offs b' (plc r α c t l').1 < 0 := by
  have D := O.duo
  have hin := J.all D
  obtain ⟨hi, hl, hz⟩ := hC
  rcases SevenSeenService.foll_look (team_le D hin) (O.no_wait ht) (SevenLooseOver.no_home hin D.even D.n5) hi.foll (D.look hl).2.2 with h | h | ⟨β, p, hp, hown, X, k, k1, k2, hs, -⟩
  · exact absurd h hz
  · exact absurd (.inl ⟨g, ⟨hi, hl, hz⟩, h⟩) hL
  · obtain rfl : β = b' := own_unique hp.1 (D.lead' t).1 ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) hi⟩ hown (mem_half.1 hg).2
    obtain rfl := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
    have hf := (fol_iff D.n5 (D.cells t)).2 hi
    rw [hs, at_col D.n5 (D.cells t) hf]
    exact (SevenRowGroups.sig_point D.n5 D.even hp.1 (on_col g) (by rw [← at_col D.n5 (D.cells t) hf]; exact hown) (foll_far hf hp.1) k1 k2).1

/-- The half of a leader and its nearest follower stay the same. -/
theorem nearest_at {t' : ℕ} (D : Duo r α c e b b' l l') (J : Placed r α c b b' l l' t) (J' : Placed r α c b b' l l' t') (V : Nearest (plc r α c t) w.1.col b' ν a) :
    halfOf (plc r α c t') b' = halfOf (plc r α c t) b' ∧ Nearest (plc r α c t') w.1.col b' ν a := by
  have h1 := team_le D (J.all D)
  have h2 := team_le D (J'.all D)
  have hh : halfOf (plc r α c t') b' = halfOf (plc r α c t) b' := by
    ext g; rw [same_half h1 h2, mem_half]
  have hc : ∀ g ∈ halfOf (plc r α c t) b', (plc r α c t' g).1 = (plc r α c t g).1 := fun g hg => by
    have hi : Inner w.1.n (plc r α c t g).1 := fun β hβ hw => h1.not_foll ⟨hβ, hw⟩ (mem_half.1 hg).1
    rw [D.column t' (D.inner 0 hi), D.column t (D.inner 0 hi)]
  refine ⟨hh, by rw [hh]; exact V.mem, fun g hg hne => ?_, ?_, fun g hg hne => ?_⟩
  · rw [hh] at hg
    have := V.min g hg hne
    unfold far at this ⊢
    rwa [hc ν V.mem, hc g hg]
  · rw [(sigNum_eq (hc ν V.mem)).1, (sigNum_eq (hc ν V.mem)).2, hc ν V.mem]; exact V.own
  · rw [hh] at hg
    rw [hc g hg]; exact V.oth g hg hne

/-- The numbers of the half of `l'`. -/
theorem nums_at (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (J : Placed r α c b b' l l' t) (V : Nearest (plc r α c t) w.1.col b' ν a) :
    Fan (halfOf (plc r α c t) b') (inA w.1.col (plc r α c t) b') (sigD w.1.col (plc r α c t) b') (below w.1.col) (far (plc r α c t) b') ∧
      (∀ g ∈ halfOf (plc r α c t) b', Inner w.1.n (plc r α c t g).1) ∧ (∀ g ∈ halfOf (plc r α c t) b', g ≠ ν → inA w.1.col (plc r α c t) b' g < a) ∧
      ∀ g ∈ halfOf (plc r α c t) b', sigD w.1.col (plc r α c t) b' g ≤ 1 / 3 := by
  have h₀ := team_le D (J.all D)
  have F := fan_of h₀ D.even hn (D.lead' t).1 D.b0'
  refine ⟨F, fun g hg β hβ hw => h₀.not_foll ⟨hβ, hw⟩ (mem_half.1 hg).1, fun g hg hne => ?_, fun g hg => ?_⟩
  · have h3 := V.oth g hg hne _ 0 (rk_pos (mem_palette w.1.col g)) (rk_le _ _)
    rw [offs_end D.b0'] at h3
    exact h3
  · obtain ⟨p1, p2⟩ := F.pos g hg
    nlinarith [F.norm g hg]

/-- **One *Look* of the leader `l'`, inside or on its base column**: a `Leg`, or it goes out from its base column. -/
theorem leg_or_out (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) (J : Placed r α c b b' l l' t)
    (J' : Placed r α c b b' l l' (t + 1)) (hL : ¬ LastStep r α c t) (hl : r.Looks t l') (e1 : plc r α c (t + 1) l' = plc r α c t l') :
    Leg (halfOf (plc r α c t) b') (folls (plc r α c t)) (inA w.1.col (plc r α c t) b') (sigD w.1.col (plc r α c t) b') (below w.1.col) (far (plc r α c t) b')
        (fun g => (plc r α c t g).2) (δ / α) (-offs b' (plc r α c t l').1) (plc r α c t l').2 (-offs b' (tgt r α c (t + 1) l').1) (tgt r α c (t + 1) l').2 ∨
      (offs b' (plc r α c t l').1 = 0 ∧ GoOut (halfOf (plc r α c t) b') (inA w.1.col (plc r α c t) b') (sigD w.1.col (plc r α c t) b') (below w.1.col) (far (plc r α c t) b')
        (fun g => (plc r α c t g).2) (δ / α) (plc r α c t l').2 (-offs b' (tgt r α c (t + 1) l').1) (tgt r α c (t + 1) l').2) := by
  have D := O.duo
  rcases J.2.lt_or_eq with h | h
  · exact .inl (SevenLooseHalves.leg_ev O hB0 hR (s := t) (T₁ := t + 1) (fun v h1 h2 => by
      obtain rfl | rfl : v = t ∨ v = t + 1 := by omega
      · exact ⟨J.1, h⟩
      · exact ⟨J'.1, by rw [e1]; exact h⟩) hN hE le_rfl (Nat.lt_succ_self t) hl)
  have hin := J.all D
  have hx : (plc r α c t l').1 = b' := SevenOver.offs_zero h
  have hT := (D.look hl).2.2
  by_cases hz : tgt r α c (t + 1) l' = plc r α c t l'
  · exact .inl (.inl ⟨by rw [hz], by rw [hz]⟩)
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · exact .inr ⟨h, out_of (team_le D hin) (D.cells t) hn D.even (D.lead' t) D.b0' D.step_pos hT hS hin hx hz fun h1 => hL (.inr ⟨b', l', D.lead' t, hx, hl, hS, hz, h1⟩)⟩
  · rcases leg_base (I := folls (plc r α c t)) D.n5 D.even (D.lead' t) D.b0' hT hS hin fun g => mem_folls with ⟨Z, hZ, h3⟩ | h3
    · exact (O.finished_end hB0 hR hl (SevenLooseOver.no_home hin D.even D.n5) hS (.inr ⟨Z, hZ, .inl h3⟩) hN hE).elim
    · exact .inl h3

/-- **`Kept` lasts, also through an inner return**, unless there is a last step. -/
theorem kept_next (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) (J : Placed r α c b b' l l' t)
    (J' : Placed r α c b b' l l' (t + 1)) (hL : ¬ LastStep r α c t) (S : AllSink r α c t) (V : Nearest (plc r α c t) w.1.col b' ν a) (K : KeptAt r α c b' l' ν a t) :
    KeptAt r α c b' l' ν a (t + 1) := by
  have D := O.duo
  obtain ⟨F, hi, ha, hd⟩ := nums_at D hn J V
  have d2 := (S.fall D (hi ν V.mem)).1
  unfold KeptAt at K ⊢
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2, -⟩
  · rw [e2, e1, offs_way D.b0']
    exact K.move b0 b1 d2
  · have K₀ := K
    rw [(D.look hl).1] at K₀
    have K₁ : Kept (below w.1.col ν) a (-offs b' (plc r α c t l').1) (plc r α c t l').2 (-offs b' (tgt r α c (t + 1) l').1) (tgt r α c (t + 1) l').2 (plc r α c t ν).2 := by
      rcases leg_or_out O hn hB0 hR hN hE J J' hL hl (congrFun e2 l') with h | ⟨-, h⟩
      · exact Kept.look (y := fun g => (plc r α c t g).2) K₀ F V.mem (fun g hg => mem_folls.2 (hi g hg)) V.min ha hd h
      · exact kept_out (y := fun g => (plc r α c t g).2) K₀ F V.mem V.min ha hd h
    rw [e2]; exact K₁

/-- **`HalfKept` lasts, also through an inner return**, unless there is a last step. -/
theorem half_next (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) (J : Placed r α c b b' l l' t)
    (J' : Placed r α c b b' l l' (t + 1)) (hL : ¬ LastStep r α c t) (S : AllSink r α c t) (K : HalfKept r α c b' l' t) : HalfKept r α c b' l' (t + 1) := by
  have D := O.duo
  have ht : t ≤ T := by have := epochs_le hE; omega
  obtain ⟨ν, a, V, K⟩ := K
  obtain ⟨hh, V'⟩ := nearest_at (t' := t + 1) D J J' V
  have kept : KeptAt r α c b' l' ν a t → HalfKept r α c b' l' (t + 1) := fun K => ⟨ν, a, V', .inr (kept_next O hn hB0 hR hN hE J J' hL S V K)⟩
  have beside : offs b' (plc r α c t l').1 < 0 → Beside r α c b b' l l' t t := fun h v h1 h2 => by
    obtain rfl : v = t := by omega
    exact ⟨J.1, h⟩
  by_cases hc : ∃ g ∈ halfOf (plc r α c t) b', g ≠ ν ∧ SevenLooseCut.Called r α c t g
  · obtain ⟨g, hg, hne, hC⟩ := hc
    exact kept (kept_of_call D hn (beside (called_inside O ht J hL hg hC)) le_rfl V hg hne hC (K.imp_left And.left))
  rcases K with ⟨K, hw⟩ | K
  swap
  · exact kept K
  obtain ⟨F, hi, ha, hd⟩ := nums_at D hn J V
  have hI : halfOf (plc r α c t) b' ⊆ folls (plc r α c t) := fun g hg => mem_folls.2 (hi g hg)
  have hq : ∃ q ∈ halfOf (plc r α c t) b', q ≠ ν := by
    obtain ⟨ν₁, a₁, V₁, q₁, hq₁, hne⟩ := nearest_ex (team_le D (J.all D)) (D.cells t) hn D.even (D.lead' t).1
    by_cases h : q₁ = ν
    · exact ⟨ν₁, V₁.mem, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨q₁, hq₁, h⟩
  obtain ⟨q, hq⟩ := hq
  have hτ : 0 < sigD w.1.col (plc r α c t) b' ν / inA w.1.col (plc r α c t) b' ν := div_pos (F.pos ν V.mem).2 (F.pos ν V.mem).1
  -- the others of the half rest
  have rest : ∀ g ∈ halfOf (plc r α c t) b', g ≠ ν → tgt r α c (t + 1) g = plc r α c (t + 1) g ∧ plc r α c (t + 1) g = plc r α c t g := fun g hg hne => by
    rcases D.one t g with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e3 : plc r α c (t + 1) g = plc r α c t g := by rw [e1, hw g hg hne]; exact mix_self _ _
      exact ⟨by rw [e2, e3, hw g hg hne], e3⟩
    · rw [e1]
      refine ⟨?_, rfl⟩
      by_contra h; exact hc ⟨g, hg, hne, hi g hg, hl, h⟩
  refine ⟨ν, a, V', .inl ⟨?_, fun g hg hne => (rest g (by rw [← hh]; exact hg) hne).1⟩⟩
  have hcol : (plc r α c (t + 1) ν).1 = (plc r α c t ν).1 := by rw [D.column (t + 1) (D.inner 0 (hi ν V.mem)), D.column t (D.inner 0 (hi ν V.mem))]
  unfold FitAt at K ⊢
  rw [hh, folls_eq D (t := t + 1) (s := t), (sigNum_eq hcol).1, (sigNum_eq hcol).2]
  -- the leader
  have S1 : Fit (halfOf (plc r α c t) b') (folls (plc r α c t)) (below w.1.col) (fun g => (plc r α c t g).2) ν (sigD w.1.col (plc r α c t) b' ν / inA w.1.col (plc r α c t) b' ν) a
      (-offs b' (plc r α c (t + 1) l').1) (plc r α c (t + 1) l').2 (-offs b' (tgt r α c (t + 1) l').1) (tgt r α c (t + 1) l').2 (tgt r α c t ν).2 := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2, -⟩
    · rw [e2, e1, offs_way D.b0']
      exact K.move hτ b0 b1
    · rw [e1] at K
      rw [e2]
      rcases leg_or_out O hn hB0 hR hN hE J J' hL hl (congrFun e2 l') with h | ⟨h0, h⟩
      · exact K.look F V.mem hI V.min hq ha hd rfl h
      · exact fit_out K (by rw [h0, neg_zero]) F V.mem V.min hq ha hd rfl h
  -- the followers go on
  have S2 := S1.fall (y' := fun g => (plc r α c (t + 1) g).2) (hI V.mem) (fun g hg => (S.fall D (mem_folls.1 hg)).1) (S.fall D (hi ν V.mem)).2
    fun g hg hne => by simp only [(rest g hg hne).2]
  -- a call of `ν`
  rcases D.one t ν with ⟨-, -, -, -, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e2]; exact S2
  refine S2.call F.row ?_
  by_cases hz : tgt r α c (t + 1) ν = plc r α c t ν
  · left; rw [hz, e1]
  have W := beside (called_inside O ht J hL V.mem ⟨hi ν V.mem, hl, hz⟩)
  rcases SevenLooseHalves.call_in D W le_rfl le_rfl hl V.mem with h | ⟨X, k, hK, hs, m1, m2, -⟩
  · exact absurd h hz
  obtain ⟨o1, o2, o3, o4⟩ := V.own k X hK.pos hK.le
  rw [← hs] at o1 o2 o3 o4
  refine .inr ⟨by rw [e1]; exact o1, X, fun g hg hne => ?_, by simp only [e1]; exact m1, by rw [e1]; exact o3, by rw [e1]; exact o2, ?_⟩
  · simp only [e1]; exact hK.rest g hne (SevenLooseHalves.half_at D W le_rfl le_rfl hg).2.2.1
  · rw [e1]
    refine o4.imp_left fun h => ?_
    have h3 : (k : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col ν) := by exact_mod_cast h
    unfold row at m2
    unfold SevenSeenService.below; linarith

/-- **`HalfKept` at the first last step after a rest**, also with targets of leaders outside.  (`SevenLastPending.order_at` asks that no target of a leader is outside at `t`.) -/
theorem halfKept_at (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) : HalfKept r α c b' l' t := by
  have D := O.duo
  obtain ⟨hB0, hR⟩ := O.rels hB
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨s₀, h1, h2, -, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)
  have hN' : B + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have L := SevenLooseReturn.loose_on (N := N) O hB0 hR hN' hE' h2.loose (fun v a1 a2 h => h4 v a1 a2 (SevenLooseInner.LastRise.last h))
  have P : ∀ v, s₀ ≤ v → v ≤ t → Placed r α c b b' l l' v := fun v a1 a2 => by
    have h : ¬ (0 < offs b (plc r α c v l).1 ∨ 0 < offs b' (plc r α c v l').1) := fun h => by
      obtain ⟨y, hy, h⟩ := SevenLooseReturn.over_of_place_out D O.frame hB hN (L v a1 a2) h (epochs_earlier a2 hE)
      exact O.opn y hy h
    exact ⟨not_lt.1 fun k => h (.inl k), not_lt.1 fun k => h (.inr k)⟩
  have key : ∀ v, s₀ ≤ v → v ≤ t → HalfKept r α c b' l' v := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => h2.half'
    | succ v hv ih =>
      intro h
      exact half_next O hn hB0 hR hN' (epochs_earlier h hE') (P v hv (by omega)) (P (v + 1) (by omega) h) (h4 v hv (by omega)) (L v hv (by omega)).sink (ih (by omega))
  exact key t h1 le_rfl

end half

section time

open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutFoll (Out)
open SevenLastHomeOutCalled (look_half apart)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastOutsideOld (RestRooted)
open SevenLooseInner (LastStep)
open SevenSeenService (halfOf mem_half)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i k k' f g : Fin w.1.n}
  {s t u v x σ T N J τ : ℕ} {H B X h h' : ℝ} {a : Fin w.1.m}

/-! ## 3. The leader `l'` on its way out -/

/-- No look of `l'` from `t` on before `x` is at a homecoming. -/
def Calm (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l' : Fin w.1.n) (t x : ℕ) : Prop := ∀ v, t ≤ v → v < x → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H

/-- **The target of `l'` stays outside** until it looks at a homecoming.  (A step inside the proof of `SevenLastHomeOutBack.over_or_called`.) -/
theorem aim_out (D : Duo r α c e b b' l l') (out : 0 < offs b' (tgt r α c t l').1) (calm : Calm r α c l' t x) : ∀ τ, t ≤ τ → τ ≤ x → 0 < offs b' (tgt r α c τ l').1 := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => out
  | succ τ hτ ih =>
    intro a
    have i := ih (by omega)
    rcases D.one τ l' with ⟨β, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
    · rw [e2]; exact i
    · rw [e0] at i
      exact (lt_min (by norm_num) i).trans_le (D.bad_mono hl ⟨calm τ hτ (by omega) hl, SevenMixed.out_not_snd (D.lead' τ) i D.b0' l'⟩).1

/-- **`l'` stands still or is outside.** -/
theorem still_or_out (D : Duo r α c e b b' l l') (home' : (plc r α c t l').1 = b') (out : 0 < offs b' (tgt r α c t l').1) (calm : Calm r α c l' t x) :
    ∀ τ, t ≤ τ → τ ≤ x → plc r α c τ l' = plc r α c t l' ∨ 0 < offs b' (plc r α c τ l').1 := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => .inl rfl
  | succ τ hτ ih =>
    intro a
    have z := aim_out D out calm τ hτ (by omega)
    rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
    swap
    · rw [e1]; exact ih (by omega)
    have o : offs b' (plc r α c (τ + 1) l').1 = offs b' (plc r α c τ l').1 + β * (offs b' (tgt r α c τ l').1 - offs b' (plc r α c τ l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    rcases ih (by omega) with h | h
    · rcases b0.eq_or_lt with h0 | h0
      · left; rw [e1, ← h0, h]; unfold partWay; simp
      · right; rw [o, h, home', offs_base D.b0']; nlinarith
    · right; rw [o]
      have := SevenLooseHalves.lt_mix b0 b1 h z
      exact this

/-- `l'` stays outside until it looks at a homecoming. -/
theorem out_on (D : Duo r α c e b b' l l') (out : 0 < offs b' (tgt r α c t l').1) (calm : Calm r α c l' t x) (tu : t ≤ u) (hu : 0 < offs b' (plc r α c u l').1) :
    ∀ τ, u ≤ τ → τ ≤ x → 0 < offs b' (plc r α c τ l').1 := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => hu
  | succ τ hτ ih =>
    intro a
    have z := aim_out D out calm τ (by omega) (by omega)
    rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1]
      show 0 < offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']
      exact SevenLooseHalves.lt_mix b0 b1 (ih (by omega)) z
    · rw [e1]; exact ih (by omega)

/-- **A leader that is outside does not aim nearer than `2/5`, or than its place**, before any homecoming. -/
theorem no_return (D : Duo r α c e b b' l l') (home' : (plc r α c t l').1 = b') (before : ∀ v, t ≤ v → v < x → ¬ ∃ H, HomeX (plc r α c v) H) :
    ∀ τ, t ≤ τ → τ ≤ x → 0 < offs b' (plc r α c τ l').1 → min (2 / 5) (offs b' (plc r α c τ l').1) ≤ offs b' (tgt r α c τ l').1 := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => intro _ h; rw [home', offs_base D.b0'] at h; exact absurd h (lt_irrefl _)
  | succ τ hτ ih =>
    intro a h
    rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have o : offs b' (plc r α c (τ + 1) l').1 = offs b' (plc r α c τ l').1 + β * (offs b' (tgt r α c τ l').1 - offs b' (plc r α c τ l').1) := by
        rw [e1]; exact offs_mix D.b0' _ _ _
      rw [e2]
      rw [o] at h ⊢
      obtain ⟨p, hp⟩ : ∃ p, p = offs b' (plc r α c τ l').1 := ⟨_, rfl⟩
      obtain ⟨z, hz⟩ : ∃ z, z = offs b' (tgt r α c τ l').1 := ⟨_, rfl⟩
      have ih := ih (by omega)
      rw [← hp, ← hz] at ih h ⊢
      rcases lt_or_ge 0 p with p0 | p0
      · rcases min_le_iff.1 (ih p0) with h1 | h1
        · exact (min_le_left _ _).trans h1
        · exact (min_le_right _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)])
      · refine (min_le_right _ _).trans ?_
        have : 0 < z := by
          by_contra hz0
          nlinarith [mul_nonneg b0 (neg_nonneg.2 (not_lt.1 hz0)), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 p0)]
        nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 (p0.trans this.le))]
    · rw [e1] at h ⊢
      exact (D.bad_mono hl ⟨before τ hτ (by omega), SevenMixed.out_not_snd (D.lead' τ) h D.b0' l'⟩).1

/-- Place and target of the leader `l'` are `2/5` outside or more. -/
def Wideout (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (τ : ℕ) : Prop := 2 / 5 ≤ offs b' (plc r α c τ l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c τ l').1

theorem Wideout.next (h : Wideout r α c b' l' τ) (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c τ) H) : Wideout r α c b' l' (τ + 1) := by
  obtain ⟨h1, h2⟩ := h
  rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · refine ⟨?_, by rw [e2]; exact h2⟩
    rw [e1]
    show 2 / 5 ≤ offs b' (_ + β * (_ - _))
    rw [offs_mix D.b0']
    exact SevenLastSixBelow.way_ge h1 h2 b0 b1
  · refine ⟨by rw [e1]; exact h1, ?_⟩
    have h3 := (D.bad_mono hl ⟨hH, SevenMixed.out_not_snd (D.lead' τ) (lt_of_lt_of_le (by norm_num) h1) D.b0' l'⟩).1
    rwa [min_eq_left h1] at h3

/-- **Two leaders `2/5` outside or more are at no homecoming**: they would wait. -/
theorem not_both (O : Opn r α c e b b' l l' T) (ht : τ ≤ T) (h : 2 / 5 ≤ offs b (plc r α c τ l).1) (h' : 2 / 5 ≤ offs b' (plc r α c τ l').1) : ¬ HomeX (plc r α c τ) H := fun hH => by
  have D := O.duo
  refine O.no_wait ht ⟨H + 1 / 10, fun β p hp => ?_, fun f hf => by rw [hH.1 f hf]; linarith⟩
  obtain ⟨⟨-, k2⟩, k3⟩ := hH.2.1 β p hp
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := le_antisymm k2 h; exact ⟨this, by rw [k3, this]; norm_num⟩
  · have := le_antisymm k2 h'; exact ⟨this, by rw [k3, this]; norm_num⟩

/-- **A follower of the half of `l'` that rests at `t` has its target within `1/2` of its place** until `l'` looks at a homecoming, whatever it reads. -/
theorem near_aim (O : Opn r α c e b b' l l' T) (hx : x ≤ T) (home' : (plc r α c t l').1 = b') (out : 0 < offs b' (tgt r α c t l').1) (calm : Calm r α c l' t x)
    (hk : Fo r α c k) (ho : Own b' (plc r α c 0 k).1) (rest : tgt r α c t k = plc r α c t k) : ∀ τ, t ≤ τ → τ ≤ x → |(tgt r α c τ k).2 - (plc r α c τ k).2| ≤ 1 / 2 := by
  have D := O.duo
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => intro _; rw [rest, sub_self, abs_zero]; norm_num
  | succ τ hτ ih =>
    intro a
    rcases D.one τ k with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have : (tgt r α c (τ + 1) k).2 - (plc r α c (τ + 1) k).2 = (1 - β) * ((tgt r α c τ k).2 - (plc r α c τ k).2) := by rw [e1, e2]; unfold partWay; ring
      rw [this, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
      nlinarith [ih (by omega), abs_nonneg ((tgt r α c τ k).2 - (plc r α c τ k).2)]
    · rw [e1]
      have h0 : 0 ≤ offs b' (plc r α c τ l').1 := by
        rcases still_or_out D home' out calm τ hτ (by omega) with h | h
        · rw [h, home', offs_base D.b0']
        · exact h.le
      rcases look_half O (by omega) h0 hk ho hl with h | ⟨a, X, V, β, s, b0, b1, hz, hs, -⟩
      · rw [h, sub_self, abs_zero]; norm_num
      · obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
        obtain ⟨s1, s2⟩ := abs_le.1 hs
        rw [hz, add_sub_cancel_left, abs_mul, abs_of_nonneg b0]
        have : |row X (rk (palette w.1.col) a) + s - (plc r α c τ k).2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        nlinarith [abs_nonneg (row X (rk (palette w.1.col) a) + s - (plc r α c τ k).2)]

/-- At some time from `t` to `x` no follower is more than `3/4` below the height `h'`, and `l'` is outside, or no follower is more than `1/10` below `h'`. -/
def Risen (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (h' : ℝ) (t x : ℕ) : Prop :=
  ∃ u, t ≤ u ∧ u ≤ x ∧ (∀ f, Fo r α c f → h' - 3 / 4 ≤ (plc r α c u f).2) ∧ (0 < offs b' (plc r α c u l').1 ∨ ∀ f, Fo r α c f → h' - 1 / 10 ≤ (plc r α c u f).2)

theorem Risen.mono (h : Risen r α c b' l' h' t u) (hx : u ≤ x) : Risen r α c b' l' h' t x := by
  obtain ⟨y, h1, h2, h3⟩ := h; exact ⟨y, h1, h2.trans hx, h3⟩

/-- **Where `l'` is before the first homecoming**, if the followers have not `Risen`: on its height; or both leaders are `2/5` outside or more; or it is farther outside; or it is outside and more than `1` below the follower `k`, place and target. -/
def Astray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' k : Fin w.1.n) (h' : ℝ) (τ : ℕ) : Prop :=
  ((plc r α c τ l').2 = h' ∧ (tgt r α c τ l').2 = h') ∨ (Wideout r α c b l τ ∧ Wideout r α c b' l' τ) ∨ (2 / 5 < offs b' (plc r α c τ l').1 ∧ 2 / 5 < offs b' (tgt r α c τ l').1) ∨
    (Wideout r α c b' l' τ ∧ ∃ m, ((plc r α c τ l').2 ≤ m ∧ (tgt r α c τ l').2 ≤ m) ∧ m + 1 ≤ (plc r α c τ k).2 ∧ m + 1 ≤ (tgt r α c τ k).2)

/-- One event for `Astray`. -/
theorem Astray.next (A : Astray r α c b b' l l' k h' τ) (O : Opn r α c e b b' l l' T) (hτ : t ≤ τ) (hx : τ < x) (hT : x ≤ T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (out : 0 < offs b' (tgt r α c t l').1) (before : ∀ v, t ≤ v → v < x → ¬ ∃ H, HomeX (plc r α c v) H) (hk : Fo r α c k) (ho : Own b' (plc r α c 0 k).1)
    (rest : tgt r α c t k = plc r α c t k) : Risen r α c b' l' h' t (τ + 1) ∨ Astray r α c b b' l l' k h' (τ + 1) := by
  have D := O.duo
  have calm : Calm r α c l' t x := fun v h1 h2 _ => before v h1 h2
  have hH := before τ hτ hx
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  -- a look of `l'` from its height, or farther outside
  have looks : r.Looks τ l' → ((plc r α c τ l').2 = h' ∨ 2 / 5 < offs b' (plc r α c τ l').1) → Risen r α c b' l' h' t (τ + 1) ∨ Astray r α c b b' l l' k h' (τ + 1) := by
    intro hl A
    obtain ⟨e0, e1, -⟩ := D.look hl
    have z := aim_out D out calm τ hτ hx.le
    rw [e0] at z
    obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, k1, k2, -⟩ := SevenLastHomeOutArrived.breaks_at O (by omega) hl hH (SevenMixed.out_not_snd (D.lead' τ) z D.b0' l')
    rw [← e1] at k1 k2
    have P1 : (plc r α c (τ + 1) l') = plc r α c τ l' := by rw [e1]
    -- it keeps its height
    have level : h₁ = (plc r α c τ l').2 → (plc r α c τ l').2 = h' → Astray r α c b b' l l' k h' (τ + 1) := fun e3 e4 => by
      refine .inl ⟨by rw [P1]; exact e4, ?_⟩
      rw [k2, P1, e3, e4]; ring
    have away : 2 / 5 < offs b' (plc r α c τ l').1 → 2 / 5 < o₁ → Astray r α c b b' l l' k h' (τ + 1) := fun e3 e4 => by
      refine .inr (.inr (.inl ⟨by rw [P1]; exact e3, ?_⟩))
      rw [k1, P1]; exact SevenLooseHalves.lt_mix b0 b1 e3 e4
    rcases hA with ⟨⟨a1, a2⟩, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨⟨a1, a0⟩, a2, a3⟩ | ⟨⟨a1, a0⟩, a2, a3, a4⟩
    · rcases A with A | A
      swap
      · exact absurd a1 A.ne'
      rcases a3 with a3 | ⟨β', q, hq, hne, q1, -⟩
      · exact .inr (level a3 A)
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      swap
      · exact absurd rfl hne
      have q2 : offs β' (plc r α c (τ + 1) q).1 = 2 / 5 := by rw [e1]; exact q1
      have q3 := no_return D.symm home before (τ + 1) (by omega) (by omega) (by rw [q2]; norm_num)
      rw [q2, min_self] at q3
      refine .inr (.inr (.inl ⟨⟨q2.ge, q3⟩, by rw [P1]; exact a1.ge, ?_⟩))
      rw [k1, P1, a2, a1]; linarith
    · rcases A with A | A
      · exact .inr (level a3 A)
      · exact absurd a1 A.ne'
    · rcases A with A | A
      · exact .inr (level a3 A)
      refine .inr (.inr (.inr (.inr ⟨⟨by rw [P1]; exact A.le, ?_⟩, (plc r α c τ l').2, ⟨by rw [P1], ?_⟩, ?_, ?_⟩)))
      · rw [k1, P1]; exact SevenLastSixBelow.way_ge A.le a2.ge b0 b1
      · rw [k2, P1, a3]; linarith
      · rw [e1]; linarith [hW k (D.inner τ hk)]
      · have := (abs_le.1 (near_aim O hT home' out calm hk ho rest (τ + 1) (by omega) (by omega))).1
        rw [e1] at this
        linarith [hW k (D.inner τ hk)]
    · rcases A with A | A
      · exact .inr (level a3 A)
      · exact absurd a1 (not_lt.2 A.le)
    · rcases lt_or_gt_of_ne a1 with h | h
      · rcases A with A | A
        swap
        · exact absurd h (not_lt.2 A.le)
        have : (plc r α c τ l').2 ≤ W + 3 / 4 := not_lt.1 fun h3 => a0 ⟨h, h3⟩
        exact .inl ⟨τ, hτ, by omega, fun f hf => by linarith [hW f (D.inner τ hf)], .inl z⟩
      · exact .inr (away h (by rw [a3]; exact h))
  rcases A with ⟨A1, A2⟩ | ⟨A1, A2⟩ | ⟨A1, A2⟩ | ⟨A1, m, ⟨m1, m2⟩, m3, m4⟩
  · rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
    · refine .inr (.inl ⟨?_, by rw [e2]; exact A2⟩)
      rw [e1]; show _ + β * (_ - _) = h'; rw [A1, A2]; ring
    · exact looks hl (.inl A1)
  · exact .inr (.inr (.inl ⟨A1.next D.symm hH, A2.next D hH⟩))
  · rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
    · refine .inr (.inr (.inr (.inl ⟨?_, by rw [e2]; exact A2⟩)))
      rw [e1]
      show 2 / 5 < offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']
      exact SevenLooseHalves.lt_mix b0 b1 A1 A2
    · exact looks hl (.inr A1)
  · have z : 0 < offs b' (plc r α c τ l').1 := lt_of_lt_of_le (by norm_num) A1.1
    refine .inr (.inr (.inr (.inr ⟨A1.next D hH, m, ?_, ?_⟩)))
    · rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · exact ⟨by rw [e1]; exact SevenLastTwoOld.way_le m1 m2 b0 b1, by rw [e2]; exact m2⟩
      · exact ⟨by rw [e1]; exact m1, (D.bad_mono hl ⟨hH, SevenMixed.out_not_snd (D.lead' τ) z D.b0' l'⟩).2.trans m1⟩
    · rcases D.one τ k with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · exact ⟨by rw [e1]; exact SevenLastSixBelow.way_ge m3 m4 b0 b1, by rw [e2]; exact m4⟩
      · have h3 : Out r α c b b' l l' τ := .inr z
        exact ⟨by rw [e1]; exact m3, by rw [h3.still O (by omega) hk hl]; exact m3⟩

/-- **From the departure of `l'` to a homecoming the followers have `Risen`**: `l'` goes out on its height `h'` with the target outside; at some time up to the homecoming no follower is more than `3/4` below `h'`. -/
theorem risen (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (tσ : t ≤ σ) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (out : 0 < offs b' (tgt r α c t l').1)
    (level : (tgt r α c t l').2 = (plc r α c t l').2) (hH : HomeX (plc r α c σ) H) (hk : Fo r α c k) (ho : Own b' (plc r α c 0 k).1) (rest : tgt r α c t k = plc r α c t k) :
    Risen r α c b' l' (plc r α c t l').2 t σ := by
  have D := O.duo
  have hx : ∃ x, t ≤ x ∧ ∃ H, HomeX (plc r α c x) H := ⟨σ, tσ, H, hH⟩
  obtain ⟨x, hx'⟩ : ∃ x, x = Nat.find hx := ⟨_, rfl⟩
  obtain ⟨x1, H', x2⟩ : t ≤ x ∧ ∃ H, HomeX (plc r α c x) H := hx' ▸ Nat.find_spec hx
  have xσ : x ≤ σ := hx' ▸ Nat.find_min' hx ⟨tσ, H, hH⟩
  have before : ∀ v, t ≤ v → v < x → ¬ ∃ H, HomeX (plc r α c v) H := fun v a1 a2 a3 => Nat.find_min hx (hx' ▸ a2) ⟨a1, a3⟩
  have main : ∀ τ, t ≤ τ → τ ≤ x → Risen r α c b' l' (plc r α c t l').2 t τ ∨ Astray r α c b b' l l' k (plc r α c t l').2 τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inr (.inl ⟨rfl, level⟩)
    | succ τ hτ ih =>
      intro a
      rcases ih (by omega) with h | h
      · exact .inl (h.mono (by omega))
      · exact h.next O hτ (by omega) (by omega) home home' out before hk ho rest
  refine Risen.mono (u := x) ?_ xσ
  obtain ⟨⟨k1, k2⟩, k3⟩ := x2.2.1 b' l' (D.lead' x)
  rcases main x x1 le_rfl with h | ⟨h, -⟩ | ⟨h1, h2⟩ | ⟨h, -⟩ | ⟨-, m, ⟨m1, -⟩, m3, -⟩
  · exact h
  · have : ∀ f, Fo r α c f → (plc r α c t l').2 - 1 / 10 ≤ (plc r α c x f).2 := fun f hf => by rw [x2.1 f (D.inner x hf)]; linarith
    exact ⟨x, x1, le_rfl, fun f hf => by linarith [this f hf], .inr this⟩
  · exact absurd x2 (not_both O (by omega) h1.1 h2.1)
  · exact absurd h (not_lt.2 k2)
  · rw [x2.1 k (D.inner x hk)] at m3
    linarith

/-! ## 4. Calls of followers with both leaders home -/

/-- **A call with a foreign reading** at `v`: the follower `i` looks with all leaders exactly on their base columns, gets a new target, and its view also fits (`Views`) a colour `a` that it does not have.  That the new target comes from this reading is not stated. -/
def Misread (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (v : ℕ) : Prop :=
  SevenLooseCut.Called r α c v i ∧ (∀ β p, Leads (plc r α c v) β p → (plc r α c v p).1 = β) ∧ ∃ a X, a ≠ w.1.col i ∧ Views w.1.col (plc r α c v) i a X

/-- The follower `k` is as near to `β` as every other follower of the colour `a`.  (Followers keep their columns, so the time does not matter.) -/
def Close (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (β : ℝ) (k : Fin w.1.n) : Prop :=
  ∀ f, f ≠ k → Fo r α c f → w.1.col f = a → |(plc r α c 0 k).1 - β| ≤ |(plc r α c 0 f).1 - β|

/-- What a true call says, see `kind`. -/
def Calls (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (i : Fin w.1.n) (v : ℕ) (X : ℝ) (R z : ℝ) : Prop :=
  Views w.1.col (plc r α c v) i (w.1.col i) X ∧ R = row X (rk (palette w.1.col) (w.1.col i)) ∧
    ((plc r α c v i).2 ≠ R → ∃ β p, Leads (plc r α c v) β p ∧ w.1.col p = w.1.col i ∧ Towards (plc r α c v) β i ((plc r α c v i).2 - R) ∧ Close r α c (w.1.col i) β i) ∧
    ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z = (plc r α c v i).2 + β * (R + s - (plc r α c v i).2) ∧
      (((s = -(1 / 4) ∧ ∃ β p, Leads (plc r α c v) β p ∧ w.1.col p = w.1.col i ∧ Own β (plc r α c v i).1 ∧ Close r α c (w.1.col i) β i) ∧
          ∀ β p, Leads (plc r α c v) β p → (plc r α c v p).2 = X ∨ ∃ k : ℕ, (plc r α c v p).2 = row X k) ∨
        ((s = 1 / 4 ∧ ∃ β p, Leads (plc r α c v) β p ∧ w.1.col p = w.1.col i ∧ ¬ Own β (plc r α c v i).1 ∧ Close r α c (w.1.col i) β i) ∧
          ∀ β p, Leads (plc r α c v) β p → (plc r α c v p).2 = X ∨ ∃ k : ℕ, (plc r α c v p).2 = row X k) ∨
        (s = 0 ∧ ((∃ β q, Leads (plc r α c v) β q ∧ w.1.col q ≠ w.1.col i) ∨
          ∀ β p, Leads (plc r α c v) β p → w.1.col p = w.1.col i → Close r α c (w.1.col i) β i → (plc r α c v p).2 = R)))

/-- **One look of a follower** while the place of `l'` is on its base column or outside: it keeps its height; or it is in the other half and goes down; or it is a `Misread`; or it is a true call with both leaders home. -/
theorem kind (O : Opn r α c e b b' l l' T) (ht : v ≤ T) (h0 : 0 ≤ offs b' (plc r α c v l').1) (hi : Fo r α c i) (hl : r.Looks v i) :
    (tgt r α c (v + 1) i).2 = (plc r α c v i).2 ∨ (¬ Own b' (plc r α c 0 i).1 ∧ (tgt r α c (v + 1) i).2 ≤ (plc r α c v i).2) ∨ Misread r α c i v ∨
      ((offs b (plc r α c v l).1 ≤ 0 ∧ offs b' (plc r α c v l').1 ≤ 0) ∧ ∃ X R, Calls r α c i v X R (tgt r α c (v + 1) i).2) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner v hi
  rcases lt_or_ge 0 (offs b (plc r α c v l).1) with z | z
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead v) z])
  rcases lt_or_ge 0 (offs b' (plc r α c v l').1) with z' | z'
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' v) z'])
  by_cases h2 : (tgt r α c (v + 1) i).2 = (plc r α c v i).2
  · exact .inl h2
  have tm := SevenLastMono.team_in D z z'
  have hb' : (plc r α c v l').1 = b' := SevenReturns.offs_inj D.b0' ((le_antisymm z' h0).trans (offs_base D.b0').symm)
  have hH : ¬ ∃ H, HomeX (plc r α c v) H := by
    rintro ⟨H, hH⟩
    obtain ⟨β, p, hp, hne⟩ := hH.2.2
    have h1 := (hH.2.1 β p hp).1.1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (SevenReturns.offs_inj D.b0 ((le_antisymm z h1).trans (offs_base D.b0).symm))
    · exact hne hb'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | home | ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, -, -, -, h3⟩
  · exact .inl (by rw [h])
  swap
  · refine .inr (.inl ⟨fun ho => ?_, h3⟩)
    have hβ : β = b' := own_unique hp.1 (D.lead' v).1 (tm.onCol hi'.foll) hoβ (by rw [D.column v hi]; exact ho)
    subst hβ
    rcases D.third hp with ⟨h, -⟩ | ⟨-, rfl⟩
    · exact D.ne h.symm
    · exact SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) hoβ hi'.foll k1 k2 ((congrArg Prod.fst hs).symm.trans hb')
  rcases look_why_set tm D.even hi'.foll hT home with h | ⟨a, X, V, β, s, b0, b1, hz, hs⟩
  · exact .inl (by rw [h])
  by_cases ha : a = w.1.col i
  swap
  · exact .inr (.inr (.inl ⟨⟨hi', hl, fun h => h2 (by rw [h])⟩, home, a, X, ha, V⟩))
  subst ha
  have cl : ∀ {β}, SevenLastDown.Closest (plc r α c v) w.1.col (w.1.col i) i β ↔ Close r α c (w.1.col i) β i := fun {β} => by
    constructor
    · intro h f hf hfo hc
      have := h f hf (D.inner v hfo).foll hc
      rwa [D.column v hi, D.column v hfo] at this
    · intro h f hf hfo hc
      have hfo' : Fo r α c f := D.inner 0 (SevenLooseHalt.inner_of tm hfo)
      have := h f hf hfo' hc
      rwa [D.column v hi, D.column v hfo']
  refine .inr (.inr (.inr ⟨⟨z, z'⟩, X, _, V, rfl, fun h => ?_, β, s, b0, b1, hz, ?_⟩))
  · obtain ⟨β', p, hp, hc, ht, h⟩ := V.own.2 (sub_ne_zero.2 h)
    exact ⟨β', p, hp, hc, ht, cl.1 h⟩
  · rcases hs with ⟨h1, ⟨β', p, hp, hc, hO, -, hcl⟩, hS⟩ | ⟨⟨h1, β', p, hp, hc, hO, hcl⟩, hS⟩ | ⟨h1, hs⟩
    · exact .inl ⟨⟨h1, β', p, hp, hc, hO, cl.1 hcl⟩, fun β' p hp => (hS β' p hp).imp id fun ⟨k, _, _, h⟩ => ⟨k, h⟩⟩
    · exact .inr (.inl ⟨⟨h1, β', p, hp, hc, hO, cl.1 hcl⟩, fun β' p hp => (hS β' p hp).imp id fun ⟨k, _, _, h⟩ => ⟨k, h⟩⟩)
    · exact .inr (.inr ⟨h1, hs.imp (fun ⟨β', q, hq, h, _⟩ => ⟨β', q, hq, h.ne⟩) fun h β' p hp hc hcl => h β' p hp hc (cl.2 hcl)⟩)

/-- The numbers of a true call: place and target are within `1/4` of the row. -/
theorem Calls.near {R z : ℝ} (C : Calls r α c i v X R z) : |(plc r α c v i).2 - R| ≤ 1 / 4 ∧ |z - R| ≤ 1 / 4 := by
  obtain ⟨V, rfl, -, β, s, b0, b1, rfl, hs⟩ := C
  have o := V.own.1
  have hs' : |s| ≤ 1 / 4 := by
    rcases hs with ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num [abs_le]
  obtain ⟨o1, o2⟩ := abs_le.1 o
  obtain ⟨s1, s2⟩ := abs_le.1 hs'
  exact ⟨o, abs_le.2 ⟨by linarith [SevenLastSixBelow.way_ge (x := (plc r α c v i).2) (y := row X (rk (palette w.1.col) (w.1.col i)) + s) (c := row X (rk (palette w.1.col) (w.1.col i)) - 1 / 4) (by linarith) (by linarith) b0 b1],
    by linarith [SevenLastTwoOld.way_le (x := (plc r α c v i).2) (y := row X (rk (palette w.1.col) (w.1.col i)) + s) (c := row X (rk (palette w.1.col) (w.1.col i)) + 1 / 4) (by linarith) (by linarith) b0 b1]⟩⟩

/-- **A true call that changes the height is of the closest follower of the colour of a leader.** -/
theorem Calls.close {R z : ℝ} (C : Calls r α c i v X R z) (hz : z ≠ (plc r α c v i).2) : ∃ β p, Leads (plc r α c v) β p ∧ w.1.col p = w.1.col i ∧ Close r α c (w.1.col i) β i := by
  obtain ⟨V, -, h, β, s, b0, b1, rfl, hs⟩ := C
  rcases hs with ⟨⟨-, β', p, hp, hc, -, h⟩, -⟩ | ⟨⟨-, β', p, hp, hc, -, h⟩, -⟩ | ⟨rfl, -⟩
  · exact ⟨β', p, hp, hc, h⟩
  · exact ⟨β', p, hp, hc, h⟩
  · by_cases h1 : (plc r α c v i).2 = R
    · exact absurd (by rw [h1]; ring) hz
    · obtain ⟨β', p, hp, hc, -, h⟩ := h h1
      exact ⟨β', p, hp, hc, h⟩

/-- **The last call of `k` before `τ`**, at `v`: from then on `k` goes to its target `z` of that look, which is not at the height that it had. -/
structure Last (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (k : Fin w.1.n) (v τ : ℕ) : Prop where
  lt : v < τ
  look : r.Looks v k
  new : (tgt r α c (v + 1) k).2 ≠ (plc r α c v k).2
  aim : (tgt r α c τ k).2 = (tgt r α c (v + 1) k).2
  way : ∀ x, v ≤ x → x ≤ τ → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c x k).2 = (plc r α c v k).2 + β * ((tgt r α c (v + 1) k).2 - (plc r α c v k).2)) ∧
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c τ k).2 = (plc r α c x k).2 + β * ((tgt r α c (v + 1) k).2 - (plc r α c x k).2)

/-- A follower that rests at `t` rests at `τ`, or has a last call from `t` on. -/
theorem rest_or_last (D : Duo r α c e b b' l l') (rest : (tgt r α c t k).2 = (plc r α c t k).2) : ∀ τ, t ≤ τ → (tgt r α c τ k).2 = (plc r α c τ k).2 ∨ ∃ v, t ≤ v ∧ Last r α c k v τ := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact .inl rest
  | succ τ hτ ih =>
    rcases D.one τ k with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · have p : (plc r α c (τ + 1) k).2 = (plc r α c τ k).2 + β * ((tgt r α c τ k).2 - (plc r α c τ k).2) := by rw [e1]; rfl
      rcases ih with h | ⟨v, hv, L⟩
      · left; rw [e2, p, h]; ring
      right
      refine ⟨v, hv, by have := L.lt; omega, L.look, L.new, by rw [e2]; exact L.aim, fun x h1 h2 => ?_⟩
      rcases Nat.lt_or_ge τ x with h3 | h3
      · obtain rfl : x = τ + 1 := by omega
        obtain ⟨⟨γ, g0, g1, h4⟩, -⟩ := L.way τ L.lt.le le_rfl
        refine ⟨⟨γ + β - γ * β, by nlinarith [mul_nonneg b0 (sub_nonneg.2 g1)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 g1)], ?_⟩, 0, le_rfl, zero_le_one, by ring⟩
        rw [p, L.aim, h4]; ring
      · obtain ⟨h4, γ, g0, g1, h5⟩ := L.way x h1 h3
        refine ⟨h4, γ + β - γ * β, by nlinarith [mul_nonneg b0 (sub_nonneg.2 g1)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 g1)], ?_⟩
        rw [p, L.aim, h5]; ring
    · by_cases h : (tgt r α c (τ + 1) k).2 = (plc r α c τ k).2
      · left; rw [h, e1]
      · refine .inr ⟨τ, hτ, by omega, hl, h, rfl, fun x h1 h2 => ?_⟩
        have hx : plc r α c x k = plc r α c τ k := by
          obtain rfl | rfl : x = τ ∨ x = τ + 1 := by omega
          · rfl
          · rw [e1]
        rw [hx, e1]
        exact ⟨⟨0, le_rfl, zero_le_one, by ring⟩, 0, le_rfl, zero_le_one, by ring⟩

/-! ## 5. Two followers with true last calls -/

/-- **Two followers that are at one height `H` on their last ways, both after true calls and neither at its target, have one colour**: at the later call each is within `1/4` of its row, and two rows are `1` apart. -/
theorem one_colour (D : Duo r α c e b b' l l') (hk : Fo r α c k) (ne : k ≠ k') (L : Last r α c k v σ) (L' : Last r α c k' u σ) (vu : v ≤ u) {X X' R R' : ℝ}
    (C : Calls r α c k v X R (tgt r α c (v + 1) k).2) (C' : Calls r α c k' u X' R' (tgt r α c (u + 1) k').2) (h : (plc r α c σ k).2 = H) (h' : (plc r α c σ k').2 = H)
    (z : (tgt r α c σ k).2 ≠ H) : w.1.col k = w.1.col k' := by
  obtain ⟨c1, c2⟩ := C.near
  obtain ⟨d1, d2⟩ := C'.near
  obtain ⟨⟨β, b0, b1, p1⟩, γ, g0, g1, p2⟩ := L.way u vu L'.lt.le
  obtain ⟨-, γ', g0', g1', p3⟩ := L'.way u le_rfl L'.lt.le
  have q := (C'.1.others k ne (D.inner u hk).foll).1
  have hR := C'.2.1
  rw [L.aim] at z
  rw [h] at p2
  rw [h'] at p3
  obtain ⟨c1, c1'⟩ := abs_le.1 c1
  obtain ⟨c2, c2'⟩ := abs_le.1 c2
  obtain ⟨d1, d1'⟩ := abs_le.1 d1
  obtain ⟨d2, d2'⟩ := abs_le.1 d2
  -- `H` is within `1/4` of the row of `k'`
  have H1 : R' - 1 / 4 ≤ H := by rw [p3]; exact SevenLastSixBelow.way_ge (by linarith) (by linarith) g0' g1'
  have H2 : H ≤ R' + 1 / 4 := by rw [p3]; exact SevenLastTwoOld.way_le (by linarith) (by linarith) g0' g1'
  -- `H` is less than `1/2` from the place of `k` at the later call
  obtain ⟨y, hy⟩ : ∃ y, y = (plc r α c u k).2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (tgt r α c (v + 1) k).2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (plc r α c v k).2 := ⟨_, rfl⟩
  unfold gap at q
  rw [← hy, ← hZ, ← hP] at p1
  rw [← hy, ← hZ] at p2
  rw [← hy] at q
  rw [← hP] at c1 c1'
  rw [← hZ] at c2 c2' z
  have g2 : γ < 1 := lt_of_le_of_ne g1 fun h => z (by rw [p2, h]; ring)
  have y1 : R - 1 / 4 ≤ y := by rw [p1]; exact SevenLastSixBelow.way_ge (by linarith) (by linarith) b0 b1
  have y2 : y ≤ R + 1 / 4 := by rw [p1]; exact SevenLastTwoOld.way_le (by linarith) (by linarith) b0 b1
  have k1 : |H - y| < 1 / 2 := by
    rw [p2, add_sub_cancel_left, abs_mul, abs_of_nonneg g0]
    have : |Z - y| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (Z - y)]
  obtain ⟨k1, k2⟩ := abs_lt.1 k1
  obtain ⟨q1, q2⟩ := abs_le.1 q
  refine rk_close (mem_palette w.1.col k) (mem_palette w.1.col k') (abs_lt.2 ?_)
  rw [hR] at H1 H2
  unfold rowOf at q1 q2
  unfold row at H1 H2 q1 q2
  constructor <;> linarith

/-! ## 6. The two closest followers -/

/-- **The two followers that are left**: `k₁` and `k₂` are in the half of `l'`; both leaders and both followers have the colour `a`; `k₁` is the closest of this colour to `b'`, and `k₂` to `b`. -/
structure Pair (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' k₁ k₂ : Fin w.1.n) (a : Fin w.1.m) : Prop where
  foll : Fo r α c k₁ ∧ Fo r α c k₂
  own : Own b' (plc r α c 0 k₁).1 ∧ Own b' (plc r α c 0 k₂).1
  ne : k₁ ≠ k₂
  hue : (w.1.col k₁ = a ∧ w.1.col k₂ = a) ∧ w.1.col l = a ∧ w.1.col l' = a
  near : Close r α c a b' k₁
  far : Close r α c a b k₂

variable {k₁ k₂ : Fin w.1.n}

/-- Two followers of the colour `a` are not both closest to one base. -/
theorem close_one (D : Duo r α c e b b' l l') (hf : Fo r α c f) (hg : Fo r α c g) (cf : w.1.col f = a) (cg : w.1.col g = a) {β : ℝ} (hβ : β = b ∨ β = b') (h : Close r α c a β f)
    (h' : Close r α c a β g) : f = g := by
  by_contra ne
  exact apart D hf hg ne hβ (le_antisymm (h g (Ne.symm ne) hg cg) (h' f ne hf cf))

/-- **Every other follower only goes down** from `t` on, without a `Misread`. -/
theorem others_sink (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (A : Pair r α c b b' l l' k₁ k₂ a) (place : ∀ τ, t ≤ τ → τ ≤ σ → 0 ≤ offs b' (plc r α c τ l').1)
    (true_ : ∀ v i, t ≤ v → v < σ → ¬ Misread r α c i v) (hi : Fo r α c i) (h1 : i ≠ k₁) (h2 : i ≠ k₂) (sink : (tgt r α c t i).2 ≤ (plc r α c t i).2) :
    ∀ τ, t ≤ τ → τ ≤ σ → (tgt r α c τ i).2 ≤ (plc r α c τ i).2 ∧ (plc r α c τ i).2 ≤ (plc r α c t i).2 := by
  have D := O.duo
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => ⟨sink, le_rfl⟩
  | succ τ hτ ih =>
    intro a'
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases D.one τ i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have p : (plc r α c (τ + 1) i).2 = (plc r α c τ i).2 + β * ((tgt r α c τ i).2 - (plc r α c τ i).2) := by rw [e1]; rfl
      rw [e2, p]
      exact ⟨SevenLastSixBelow.way_ge i1 le_rfl b0 b1, (SevenLastTwoOld.way_le le_rfl i1 b0 b1).trans i2⟩
    · rw [e1]
      refine ⟨?_, i2⟩
      rcases kind O (by omega) (place τ hτ (by omega)) hi hl with h | ⟨-, h⟩ | h | ⟨-, X, R, C⟩
      · exact h.le
      · exact h
      · exact absurd h (true_ τ i hτ (by omega))
      · by_contra hlt
        obtain ⟨β, p, hp, hc, hcl⟩ := C.close (not_le.1 hlt).ne'
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have ci : w.1.col i = a := hc.symm.trans A.hue.2.1
          rw [ci] at hcl
          exact h2 (close_one D hi A.foll.2 ci A.hue.1.2 (.inl rfl) hcl A.far)
        · have ci : w.1.col i = a := hc.symm.trans A.hue.2.2
          rw [ci] at hcl
          exact h1 (close_one D hi A.foll.1 ci A.hue.1.1 (.inr rfl) hcl A.near)

/-- `k₁` is not the closest to `b`, and `k₂` not to `b'`. -/
theorem Pair.not_far (A : Pair r α c b b' l l' k₁ k₂ a) (D : Duo r α c e b b' l l') : ¬ Close r α c a b k₁ ∧ ¬ Close r α c a b' k₂ :=
  ⟨fun h => A.ne (close_one D A.foll.1 A.foll.2 A.hue.1.1 A.hue.1.2 (.inl rfl) h A.far), fun h => A.ne (close_one D A.foll.1 A.foll.2 A.hue.1.1 A.hue.1.2 (.inr rfl) A.near h)⟩

/-- **A true call of `k₁`**, with `l'` on its base column at the height `h'`: `k₁` is within `1/4` below its row `R`; it goes down, not more than to `1/4` below `R`, and `R` is `h'` or at a distance from `h'` of the form `m` or `m + 1/2`, so
not in `(h' - 1, h')`; or it goes up, and then `R = h'`. -/
theorem Pair.first (A : Pair r α c b b' l l' k₁ k₂ a) (D : Duo r α c e b b' l l') {R z : ℝ} (hl' : (plc r α c v l').2 = h') (C : Calls r α c k₁ v X R z) :
    (plc r α c v k₁).2 ≤ R ∧ R - 1 / 4 ≤ (plc r α c v k₁).2 ∧ R - 1 / 4 ≤ z ∧ ((z ≤ (plc r α c v k₁).2 ∧ (h' ≤ R ∨ R ≤ h' - 1)) ∨ (R = h' ∧ (plc r α c v k₁).2 ≤ z)) := by
  have n1 := A.not_far D
  obtain ⟨o1, o2⟩ := C.near
  obtain ⟨V, hR, hown, β, s, b0, b1, rfl, hs⟩ := C
  rw [A.hue.1.1] at hown hs hR
  have ho : Own b' (plc r α c v k₁).1 := by rw [D.column v A.foll.1]; exact A.own.1
  have low : (plc r α c v k₁).2 ≤ R := by
    by_contra h
    push Not at h
    obtain ⟨β', p, hp, -, ht, hcl⟩ := hown h.ne'
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact n1.1 hcl
    · rcases ht with ⟨h1, -⟩ | ⟨-, h1⟩
      · linarith
      · exact h1 ho
  obtain ⟨o1, -⟩ := abs_le.1 o1
  obtain ⟨o2, -⟩ := abs_le.1 o2
  refine ⟨low, by linarith, by linarith, ?_⟩
  rcases hs with ⟨⟨rfl, -⟩, hS⟩ | ⟨⟨-, β', p, hp, -, hO, hcl⟩, -⟩ | ⟨rfl, hs⟩
  · refine .inl ⟨SevenLastTwoOld.way_le le_rfl (by linarith) b0 b1, ?_⟩
    rcases hS b' l' (D.lead' v) with h | ⟨k, h⟩
    · right
      have : (0 : ℝ) ≤ rk (palette w.1.col) a := Nat.cast_nonneg _
      have h1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos (A.hue.1.1 ▸ mem_palette w.1.col k₁)
      rw [hl'] at h
      unfold row at hR; linarith
    · rw [hl'] at h
      unfold row at hR h
      rcases Nat.lt_or_ge k (rk (palette w.1.col) a) with h1 | h1
      · right
        have : (k : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h1
        linarith
      · left
        have : (rk (palette w.1.col) a : ℝ) ≤ k := by exact_mod_cast h1
        linarith
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hcl n1.1
    · exact absurd ho hO
  · refine .inr ⟨?_, SevenLastSixBelow.way_ge le_rfl (by linarith) b0 b1⟩
    rcases hs with ⟨β', q, hq, hne⟩ | hs
    · rcases D.third hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact absurd A.hue.2.1 hne
      · exact absurd A.hue.2.2 hne
    · exact (hs b' l' (D.lead' v) A.hue.2.2 A.near).symm.trans hl'

/-- **A true call of `k₂`** from `h' - 3/4` or lower, with `l'` on its base column at the height `h'`, has its target there too. -/
theorem Pair.second (A : Pair r α c b b' l l' k₁ k₂ a) (D : Duo r α c e b b' l l') {R z : ℝ} (hl' : (plc r α c v l').2 = h') (C : Calls r α c k₂ v X R z)
    (h : (plc r α c v k₂).2 ≤ h' - 3 / 4) : z ≤ h' - 3 / 4 := by
  have n1 := A.not_far D
  obtain ⟨o1, -⟩ := C.near
  obtain ⟨V, hR, hown, β, s, b0, b1, rfl, hs⟩ := C
  rw [A.hue.1.2] at hown hs hR
  have ho : Own b' (plc r α c v k₂).1 := by rw [D.column v A.foll.2]; exact A.own.2
  have low : R ≤ (plc r α c v k₂).2 := by
    by_contra h
    push Not at h
    obtain ⟨β', p, hp, -, ht, hcl⟩ := hown h.ne
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ht with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact D.ne (own_unique hp.1 (D.lead' v).1 ⟨e k₂, (e k₂).isLt, Settle.inner_at D.n5 (D.cells v) (D.inner v A.foll.2)⟩ h1 ho)
      · linarith
    · exact n1.2 hcl
  refine SevenLastTwoOld.way_le h ?_ b0 b1
  rcases hs with ⟨⟨rfl, -⟩, -⟩ | ⟨⟨hs0, -⟩, hS⟩ | ⟨rfl, -⟩
  · linarith
  · have hs4 : s ≤ 1 / 4 := hs0.le
    rcases hS b' l' (D.lead' v) with h1 | ⟨k, h1⟩
    · have h2 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos (A.hue.1.1 ▸ mem_palette w.1.col k₁)
      rw [hl'] at h1
      unfold row at hR; linarith
    · rw [hl'] at h1
      unfold row at hR h1
      have h3 : k < rk (palette w.1.col) a := by
        by_contra h3
        have : (rk (palette w.1.col) a : ℝ) ≤ k := by exact_mod_cast not_lt.1 h3
        linarith
      have : (k : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h3
      linarith
  · linarith

/-! ## 7. Case (c) of `OldFoll` needs a foreign reading -/

/-- **At the first last step, both leaders home and `l'` at `X - 3/4` or lower: two followers of the half of `l'` rest**, or the call at `t` is a `Misread`. -/
theorem two_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (low : (plc r α c t l').2 ≤ X - 3 / 4) :
    (∃ i, Misread r α c i t) ∨ ∃ k k', k ≠ k' ∧ (Fo r α c k ∧ Fo r α c k') ∧ (Own b' (plc r α c 0 k).1 ∧ Own b' (plc r α c 0 k').1) ∧
      tgt r α c t k = plc r α c t k ∧ tgt r α c t k' = plc r α c t k' := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have fo : ∀ {g}, g ∈ halfOf (plc r α c t) b' → Fo r α c g ∧ Own b' (plc r α c 0 g).1 := fun {g} hg => by
    have h1 := SevenLooseHalt.inner_of tm (mem_half.1 hg).1
    exact ⟨D.inner 0 h1, by rw [D.column 0 h1]; exact (mem_half.1 hg).2⟩
  obtain ⟨ν, a, V, h⟩ := halfKept_at O (by omega) hB hN K st first hE
  rcases h with ⟨-, h⟩ | h
  · right
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
    have h4 : 1 < ((halfOf (plc r α c t) b').erase ν).card := by rw [Finset.card_erase_of_mem V.mem]; omega
    obtain ⟨k, hk, k', hk', ne⟩ := Finset.one_lt_card.1 h4
    obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hk
    obtain ⟨k3, k4⟩ := Finset.mem_erase.1 hk'
    exact ⟨k, k', ne, ⟨(fo k2).1, (fo k4).1⟩, ⟨(fo k2).2, (fo k4).2⟩, h k k2 k1, h k' k4 k3⟩
  · left
    have h1 : (plc r α c t ν).2 + SevenSeenService.below w.1.col ν ≤ (plc r α c t l').2 + 1 / 3 := h.1
    have h2 : ¬ |gap w.1.col (plc r α c t) X ν| ≤ 1 / 4 := fun h2 => by
      have := (abs_le.1 h2).1
      unfold gap rowOf row at this
      unfold SevenSeenService.below at h1
      linarith
    have hν := D.inner t (fo V.mem).1
    rcases SevenLastHomeStrip.near_of_reads D home home' R with h3 | ⟨i, a, hc, hV, ha, -, h3⟩
    · exact absurd (h3 ν hν) h2
    · exact ⟨i, hc, SevenLastHomeStrip.homes D home home', a, X, ha, hV⟩

/-- **Case (c) of `OldFoll` needs a foreign reading.**  At the first last step `t` both leaders are home, and `l'` has its target outside, on its height, as in `OutLeft`.  At `σ` there is a homecoming, `l'` looked at none before it, and no follower
has its target on `H`.  Then from `t` on, before `σ`, some follower got a target by a `Misread`. -/
theorem misread_of_none (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) (tσ : t ≤ σ) (hT : σ ≤ T) (hH : HomeX (plc r α c σ) H)
    (calm : Calm r α c l' t σ) (none : ∀ f, Fo r α c f → (tgt r α c σ f).2 ≠ H) : ∃ v i, t ≤ v ∧ v < σ ∧ Misread r α c i v := by
  have D := O.duo
  by_contra hno
  have true_ : ∀ v i, t ≤ v → v < σ → ¬ Misread r α c i v := fun v i h1 h2 h3 => hno ⟨v, i, h1, h2, h3⟩
  have pl : ∀ f, Fo r α c f → (plc r α c σ f).2 = H := fun f hf => hH.1 f (D.inner σ hf)
  obtain ⟨g, hg', deep⟩ := h.deep
  have hg : Fo r α c g := D.inner 0 hg'
  have still := still_or_out D home' h.out calm
  have place : ∀ τ, t ≤ τ → τ ≤ σ → 0 ≤ offs b' (plc r α c τ l').1 := fun τ h1 h2 => by
    rcases still τ h1 h2 with h | h
    · rw [h, home', offs_base D.b0']
    · exact h.le
  have at_home : ∀ τ, t ≤ τ → τ ≤ σ → offs b' (plc r α c τ l').1 ≤ 0 → (plc r α c τ l').2 = (plc r α c t l').2 := fun τ h1 h2 h3 => by
    rcases still τ h1 h2 with h | h
    · rw [h]
    · exact absurd h (not_lt.2 h3)
  have tσ' : t < σ := by
    refine lt_of_le_of_ne tσ fun h => ?_
    subst h
    have h1 := (hH.2.1 b' l' (D.lead' t)).2
    rw [home', offs_base D.b0'] at h1
    linarith [pl g hg]
  -- the last call of a follower that rests at `t`
  have last : ∀ k, Fo r α c k → Own b' (plc r α c 0 k).1 → tgt r α c t k = plc r α c t k → ∃ v, t ≤ v ∧ Last r α c k v σ ∧ offs b' (plc r α c v l').1 ≤ 0 ∧
      ∃ X R, Calls r α c k v X R (tgt r α c (v + 1) k).2 := fun k hk ho rest => by
    rcases rest_or_last D (congrArg Prod.snd rest) σ tσ with h | ⟨v, hv, L⟩
    · exact absurd (h.trans (pl k hk)) (none k hk)
    · refine ⟨v, hv, L, ?_⟩
      rcases kind O (L.lt.le.trans hT) (place v hv L.lt.le) hk L.look with h | ⟨h, -⟩ | h | ⟨⟨-, h1⟩, h2⟩
      · exact absurd h L.new
      · exact absurd ho h
      · exact absurd h (true_ v k hv L.lt)
      · exact ⟨h1, h2⟩
  -- the pair
  have fin : ∀ k₁ k₂ a, Pair r α c b b' l l' k₁ k₂ a → tgt r α c t k₁ = plc r α c t k₁ → tgt r α c t k₂ = plc r α c t k₂ → False := by
    intro k₁ k₂ a A rest₁ rest₂
    obtain ⟨u, tu, uσ, hu, hu'⟩ := risen O hT tσ home home' h.out h.level hH A.foll.1 A.own.1 rest₁
    by_cases g1 : g = k₁
    · subst g1
      have : ∀ τ, t ≤ τ → τ ≤ σ → (plc r α c τ g).2 ≤ (plc r α c t g).2 ∧ (tgt r α c τ g).2 ≤ (plc r α c t g).2 := by
        intro τ hτ
        induction τ, hτ using Nat.le_induction with
        | base => exact fun _ => ⟨le_rfl, by rw [rest₁]⟩
        | succ τ hτ ih =>
          intro a'
          obtain ⟨i1, i2⟩ := ih (by omega)
          rcases D.one τ g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
          · exact ⟨by rw [e1]; exact SevenLastTwoOld.way_le i1 i2 b0 b1, by rw [e2]; exact i2⟩
          · rw [e1]
            refine ⟨i1, ?_⟩
            rcases kind O (by omega) (place τ hτ (by omega)) hg hl with h | ⟨h, -⟩ | h | ⟨⟨-, h1⟩, X, R, C⟩
            · rw [h]; exact i1
            · exact absurd A.own.1 h
            · exact absurd h (true_ τ g hτ (by omega))
            · obtain ⟨-, c1, -, ⟨c2, -⟩ | ⟨c2, -⟩⟩ := A.first D (at_home τ hτ (by omega) h1) C
              · exact c2.trans i1
              · linarith
      linarith [(this u tu uσ).1, hu g hg]
    by_cases g2 : g = k₂
    swap
    · have sink := (SevenLastHomeJoin.at_step O (by omega) hB hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))).1 g hg'
      linarith [(others_sink O hT A place true_ hg g1 g2 sink u tu uσ).2, hu g hg]
    subst g2
    have low : ∀ τ, t ≤ τ → τ ≤ σ → (plc r α c τ g).2 ≤ (plc r α c t l').2 - 3 / 4 ∧ (tgt r α c τ g).2 ≤ (plc r α c t l').2 - 3 / 4 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => ⟨by linarith, by rw [rest₂]; linarith⟩
      | succ τ hτ ih =>
        intro a'
        obtain ⟨i1, i2⟩ := ih (by omega)
        rcases D.one τ g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · exact ⟨by rw [e1]; exact SevenLastTwoOld.way_le i1 i2 b0 b1, by rw [e2]; exact i2⟩
        · rw [e1]
          refine ⟨i1, ?_⟩
          rcases kind O (by omega) (place τ hτ (by omega)) hg hl with h | ⟨h, -⟩ | h | ⟨⟨-, h1⟩, X, R, C⟩
          · rw [h]; exact i1
          · exact absurd A.own.2 h
          · exact absurd h (true_ τ g hτ (by omega))
          · exact A.second D (at_home τ hτ (by omega) h1) C i1
    have Hl : H ≤ (plc r α c t l').2 - 3 / 4 := (pl g hg).symm.trans_le (low σ tσ le_rfl).1
    have ou : 0 < offs b' (plc r α c u l').1 := hu'.resolve_right fun h => by linarith [h g hg, (low u tu uσ).1]
    obtain ⟨v, tv, L, hv, X, R, C⟩ := last k₁ A.foll.1 A.own.1 rest₁
    have vu : v < u := by
      by_contra h1
      exact absurd (out_on D h.out calm tu ou v (not_lt.1 h1) L.lt.le) (not_lt.2 hv)
    obtain ⟨c1, c2, c3, c4⟩ := A.first D (at_home v tv L.lt.le hv) C
    obtain ⟨β, b0, b1, y1⟩ := (L.way u vu.le uσ).1
    obtain ⟨γ, d0, d1, y2⟩ := (L.way σ L.lt.le le_rfl).1
    have H1 : R - 1 / 4 ≤ H := by rw [← pl k₁ A.foll.1, y2]; exact SevenLastSixBelow.way_ge c2 c3 d0 d1
    rcases c4 with ⟨c4, c5⟩ | ⟨c4, -⟩
    · have : (plc r α c u k₁).2 ≤ R := by rw [y1]; exact SevenLastTwoOld.way_le c1 (c4.trans c1) b0 b1
      have h2 := hu k₁ A.foll.1
      rcases c5 with c5 | c5 <;> linarith
    · linarith
  rcases two_rest O n8 hB hN K st first hE home home' R h.low with ⟨i, h1⟩ | ⟨k, k', ne, ⟨fk, fk'⟩, ⟨ok, ok'⟩, rk, rk'⟩
  · exact true_ t i le_rfl tσ' h1
  obtain ⟨v, -, L, -, X₁, R₁, C⟩ := last k fk ok rk
  obtain ⟨v', -, L', -, X₂, R₂, C'⟩ := last k' fk' ok' rk'
  have hue : w.1.col k = w.1.col k' := by
    rcases le_total v v' with h | h
    · exact one_colour D fk ne L L' h C C' (pl k fk) (pl k' fk') (none k fk)
    · exact (one_colour D fk' ne.symm L' L h C' C (pl k' fk') (pl k fk) (none k' fk')).symm
  obtain ⟨β, p, hp, hc, hcl⟩ := C.close L.new
  obtain ⟨β', p', hp', hc', hcl'⟩ := C'.close L'.new
  rw [← hue] at hcl' hc'
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases D.third hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ne (close_one D fk fk' rfl hue.symm (.inl rfl) hcl hcl')
  · exact fin k' k _ ⟨⟨fk', fk⟩, ⟨ok', ok⟩, ne.symm, ⟨⟨hue.symm, rfl⟩, hc, hc'⟩, hcl', hcl⟩ rk' rk
  · exact fin k k' _ ⟨⟨fk, fk'⟩, ⟨ok, ok'⟩, ne, ⟨⟨rfl, hue.symm⟩, hc', hc⟩, hcl, hcl'⟩ rk rk'
  · exact ne (close_one D fk fk' rfl hue.symm (.inr rfl) hcl hcl')

/-! ## 8. The residual -/

open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutFoll (OutFoll HomeFoll FollLeft follEpochs over_or_outFoll over_or_homeFoll)

/-- **What is left of `OutFoll`**: as `OutFoll`, but if no follower has its target on `H` at the homecoming at `σ`, a follower got a target by a `Misread` from `t` on, before `σ`. -/
structure OutNone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, (FollLeft r α c b b' l l' H σ T ∧ ((∀ f, Fo r α c f → (tgt r α c σ f).2 ≠ H) → ∃ v i, t ≤ v ∧ v < σ ∧ Misread r α c i v)) ∨ SevenLastHomeOutCalled.OldLead r α c b b' l l' H σ T) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      SevenLastHomeOutBack.Falsely r α c b b' l l' σ T)

/-- **`OutNone` is contained in `OutFoll`.** -/
theorem OutNone.outFoll (h : OutNone r α c b b' l l' X t T) : OutFoll r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp And.left id⟩, h4⟩) id⟩

/-- The epochs of `over_or_outNone`. -/
def noneEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := follEpochs n κ ρ B J N S + SevenLooseReturn.outEpochs N

/-- `OutFoll` in an open run is `OutNone`. -/
theorem outNone_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutFoll r α c b b' l l' X t T) : OutNone r α c b b' l l' X t T := by
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3⟩, h4, h5.imp (fun ⟨⟨H, h5⟩, calm, h6⟩ => ⟨⟨H, h5.imp (fun F => ⟨F, fun none => ?_⟩) id⟩, calm, h6⟩) id⟩
  exact misread_of_none O n8 hB hN K st first hE home home' R h.old.old.old (by omega) h3 F.old.1.home calm none

/-- **`OutLeft` at the first last step: over in time or `OutNone`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outNone (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutNone r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold noneEpochs at hE
  exact (over_or_outFoll D n8 hF hB hN hJ K st first (epochs_fewer hE (by omega)) home home' R h).imp id
    (outNone_of O n8 hB hN K st first (epochs_fewer hE (by omega)) home home' R)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutNone`, or `InLess` as it is. -/
def HomeNone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutNone r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeNone` for one of the leaders. -/
theorem over_or_homeNone (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (noneEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeNone r α c b b' l l' t T ∨ HomeNone r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold noneEpochs at hE
  have hE' : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by omega)
  have K' : RestRooted r α c b' b l' l s := by
    obtain ⟨s₀, h1, h2, h3⟩ := K
    exact ⟨s₀, h1, h2.symm, h3⟩
  rcases over_or_homeFoll D n8 hF hB hN hJ K st first St home home' off (epochs_fewer hE (by omega)) with h | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, h.imp (outNone_of O n8 hB hN K st first hE' home home' R) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (outNone_of O.symm n8 hB.symm hN K' st first hE' home' home R) id⟩)

end time
end SevenLastHomeOutNone
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
