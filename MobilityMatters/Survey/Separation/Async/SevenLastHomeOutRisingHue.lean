module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCutsOccur

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Rising` with three or more colours

Hub task 8119, after 8101 (`SevenLastHomeOutCutsOccur.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: `Rising` in the residual is excluded for any number of colours, *unless one boundary event comes before it*, `RisingHueBrim`, a condition on one look.  Whether that event leads to `Rising` is open.

Task 8101 left `Rising` with three or more colours: all robots are on `H`, `l'` looks with a good view, and `l`, exactly at `(b, H)`, has an old target straight above.  Its proof used one look of `l` only.  Here the way of `l'` is followed from the first last step `t` to the homecoming `σ` at which it is called home.

## Results

1. **`risingHue_called`**: let `t` be the first last step, with the target of `l'` outside (`OutLeft`), and let `l'` be called home at `σ` with all followers at rest on `H`.  Then there is a false start (`SomeFalse`), or a `RisingHueBrim` between `t` and `σ`.
   So without this event neither `Rising` nor `Inside` is needed in the residual: only a false start is left (`RisingHueLeaves.falsely`).  This holds for any number of colours, two included.
2. **`RisingHueBrim`**, the boundary event: `l'` is still exactly on its base column, at the height `h`, and a follower `g` more than `3/4` under it looks and gets a target at `h - 3/4` or higher.  By `risingHue_brim` both leaders are then on their base columns, `g` reads a level `X` and takes the colour `a` of a
   leader for its own, and, with `ν` the row of `a` under `X`: either `h = ν + 1`, the target of `g` is *exactly* `h - 3/4`, and both leaders are at `X` or on rows; or `ν + 1/2 < h ≤ ν + 3/4`.  If both leaders have one colour that no follower has, `a` is not the colour of `g` (`RisingHueBrim.wrong`).
3. **`risingHue_over_or_home`**: `cutsOccur_over_or_home` with `RisingHueHome` in place of `CutsOccurHome`.  The branch `CutsOccurLeaves` (with `Inside`, `Reunion` and `CutsOccur`) is left only after a `RisingHueBrim` between `t` and `σ`.
   `RisingHueHome` is contained in `CutsOccurHome` (`RisingHueHome.older`); what it takes out is every run with `CutsOccurLeaves` and no such event, for which `risingHue_called` gives a false start.  The number of epochs is larger than in `cutsOccur_over_or_home`, by `risingHueCallEpochs`.

## Why

An old target of `l` strictly inside or straight above comes from a *good* look at some `y`, and `l` is on its base column from `y` to `σ` (`risingHue_good`).  At `y` no leader is outside, and once `l'` is outside it stays outside before `σ` (`risingHue_out`).  So `l` is on its base column whenever `l'` is outside, and
the break rule never lets `l'` go down to the height of `l`.  Then `l'` keeps to `RisingHueWay` (`RisingHueWay.next`): level at `h` with a follower more than `3/4` below it; or more than `2/5` outside; or outside and at least `1` below all followers.  None of the three is a homecoming on `H` (`RisingHueWay.no_home`).
A follower stays while a leader is outside, so the first case can end only by a look of the low follower while `l'` is still on its base column: `RisingHueBrim`.
The other old targets of `l` are settled by accepted lemmas: outside is over in time (`SevenLastHomeOutCalled.past_ends`), straight down gives a false start (`SevenLastHomeOutCalled.meet`).

## Status

Hypotheses with a name.  *Duo*: `D : Duo` (an admitted run, `n ≥ 5` even, two colours at least, the leaders `l`, `l'` with the bases `b`, `b'`).  *Open*: `O : Opn` (Duo, the start is a frame, and the run is not `Over` up to `T`), with `ht : t ≤ T` where a time `t` occurs.  *Eight*: `n8 : 8 ≤ n`.  *Bounds*: `hB : Low`, `hN`, `hJ` (the sizes).
*Rooted*: `K : RestRooted` (a rest as origin, no last step since), `st : s ≤ t`, `first` (no last step from `s` to `t`).  *Epochs*: `hE`, enough epochs up to `T`.  *Calm*: `calm` (no look of `l'` at a homecoming in the time named).  *NoBrim*: `no` (no `RisingHueBrim` in the time named).

| Statement | Hypotheses | Status |
|---|---|---|
| `risingHue_read` | `h : Team`, `ho` (`n` even), `hi` (`i` a follower), `hT : Turn` (its look), `home` (leaders on their base columns) | PROVED, one look |
| `risingHue_lift` | the same, `hl` (a leader `l`), `low` (`i` more than `3/4` under `l`), `high` (the target at most `3/4` under `l`) | PROVED, one look |
| `risingHue_look` | Open, `hl` (`l'` looks) | PROVED, one look |
| `risingHue_level` | Open | PROVED, over time |
| `risingHue_good` | Open; at `t`: `l` on its base column, its target strictly inside or straight above | PROVED, over time |
| `RisingHueBrim.wrong` | `h : RisingHueBrim`, `k : CutsOccurHue` | PROVED, colours only |
| `RisingHueBrim.rise` | `h : RisingHueBrim`, Duo | PROVED, one state |
| **`risingHue_brim`** | Open, `hg` (`g` a follower), `hl` (it looks), `home'` (`l'` on its base column), `out` (its target outside, on its height), `low`, `high` (as in `risingHue_lift`, for `g` and `l'`) | PROVED, one look |
| `RisingHueWay.nonneg` | `S : RisingHueWay` | PROVED, one state |
| `RisingHueWay.no_home` | `S : RisingHueWay`, Duo, `F : AllAt` on `H` | PROVED, one state |
| `risingHue_foll` | Open, `out` (`l'` outside), `hf` (`f` a follower), `h1`, `h2` (`q` at most its place and its target) | PROVED, one event |
| **`RisingHueWay.next`** | `S : RisingHueWay`, Open, Calm at `t`, `one` (`l` on its base column, or `l'` not outside), NoBrim at `t` | PROVED, one event |
| `risingHue_out` | Open, `st`, Calm from `s` to `t`, `o`, `o'` (place and target of `l'` outside at `s`) | PROVED, over time |
| **`risingHue_none`** | Open, `tσ : t ≤ σ`, `hσ : σ ≤ T`; at `t`: `home'`, `out`, `level` (the target of `l'` on its height), `deep` (a follower more than `3/4` below, place and target); Calm and NoBrim from `t` to `σ`; at `σ`: `F : AllAt`, `hl` (`l` on its base column), `old` (its target strictly inside or straight above) | PROVED, over time |
| **`risingHue_called`** | Open, Eight, Bounds, Rooted, `home'` (`l'` on its base column at `t`), `L : OutLeft` at `t`, `tσ : t ≤ σ`, Calm from `t` to `σ`, `C : Called` at `σ`, `F : AllAt` at `σ`, Epochs from `σ` | PROVED, over time |
| `RisingHueLeaves.older`, `RisingHueBack.older`, `RisingHueHome.older` | `h`, the smaller residual | PROVED: contained in the old one |
| `RisingHueLeaves.falsely` | `h : RisingHueLeaves`, NoBrim from `t` to `σ` | PROVED |
| `risingHueBack_of` | `h : OutLast` up to `T₁`, Open, Eight, Bounds, Rooted, `home'`, Epochs from `T₁` to `T` | PROVED, over time |
| **`risingHue_over_or_home`** | Duo, Eight, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (a target of a leader is off its base column), Epochs | PROVED, over time; `RisingHueHome` is OPEN |
| `RisingHueBrim`, `RisingHueWay`, `RisingHueLeaves`, `RisingHueBack`, `RisingHueHome` | | DEFINED |

## Not covered

* **After a `RisingHueBrim`**, for any number of colours: whether this event occurs between `t` and `σ`, and whether `Rising` or `Inside`, and then `Reunion` or `CutsOccur`, comes after it.  Neither a run nor a proof is given.  `Rising` still needs `CutsOccurHue` and three or more colours there (`cutsOccur_rising`).
* **`Rising` in an open run outside this residual** (not after the first last step with the target of `l'` outside): only `cutsOccur_rising` is known.
* **Item (2) of the task**, the first case of `CutsOccur.left` (the nearest follower of the half of `l'` on its row and the target of `l'` outside): not treated; it is left only after a `RisingHueBrim`.
* **The other parts of the residual are as before, for any number of colours**: `SomeFalse` (a false start), `OldFoll` (an old target of a follower at the homecoming), `Falsely` (with `Apart`, and the half of `l` not `Mixed`), and `InLess` (the target of `l'` inside at `t`).
* `n = 6`, odd teams, and starts without a frame.

No search was made: everything here is a proof.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189: the program of Theorem 2 (bases p. 187; rows, signals and last signals p. 188), of which this is a revision.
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

namespace SevenLastHomeOutRisingHue

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastOutsideOld (RestRooted)
open SevenReturns (offs_mix offs_inj)
open SevenRowGroups (offs_base)
open SevenLastFalls (Views)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Falsely Past)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll Beneath)
open SevenLastHomeOutFalse (Mixed)
open SevenLastHomeOutHalfway (Apart)
open SevenLastHomeOutArrived (Rising Inside Left)
open SevenLastHomeOutCutsHueSink
open SevenLastHomeOutCutsOccur

/-! ## 1. One look of a follower, with the heights of the leaders -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ : ℝ} {i : Fin n} {z : ℝ × ℝ}

/-- **One look of a follower while the leaders are on their base columns.**  This is `SevenLastFalls.look_read` with one more fact: the target `1/4` *above* the row is given only if both leaders are at `X` or on a row under `X`. -/
theorem risingHue_read (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (z.2 = (x i).2 + β * (row X (rk (palette col) a) - (x i).2) ∨
      z.2 = (x i).2 + β * (row X (rk (palette col) a) - 1 / 4 - (x i).2) ∨
      (z.2 = (x i).2 + β * (row X (rk (palette col) a) + 1 / 4 - (x i).2) ∧ (∃ β p, Leads x β p ∧ col p = a) ∧
        ∀ b l, Leads x b l → (x l).2 = X ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x l).2 = row X k)) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := SevenLooseHalt.inner_of h hi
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
  have needs : ∀ β, Needs n (palette col) W X (x i).1 a β → ∃ β p, Leads x β p ∧ col p = a := by
    rintro β ⟨hβ, -, q, hq, q1, q2, -⟩
    have hq' := hq
    rw [hWd] at hq'
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · have q1 : (x i).1 = β := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq'
      have q1 : (x p).1 = β := q1
      exact ⟨β, p, ⟨hβ, by rw [q1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩, q2⟩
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
  rcases hS with ⟨⟨⟨β', hN⟩, -⟩, ⟨hSt, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
  · refine .inr ⟨a, _, V, β, b0, b1, .inr (.inl ?_)⟩
    have := aim (-(1 / 4)) (by rw [ht]; ring)
    rw [this]; ring
  · refine .inr ⟨a, _, V, β, b0, b1, .inr (.inr ⟨aim _ (by rw [ht]), needs β' hN, fun b l hl => ?_⟩)⟩
    have hli : l ≠ i := fun e' => h.not_foll hl (e' ▸ hi)
    rcases (hSt.1 b hl.1 _ (mem hli) (h.lead_near hl)).2 with k | ⟨k, k1, k2, k3⟩
    · have k : (x l).2 - (x i).2 = X := k
      exact .inl (by linarith)
    · have k3 : (x l).2 - (x i).2 = row X k := k3
      refine .inr ⟨k, k1, k2, ?_⟩
      unfold row at k3 ⊢; linarith
  · exact .inl (stay ht)
  · refine .inr ⟨a, _, V, β, b0, b1, .inl ?_⟩
    have := aim 0 (by rw [ht, add_zero])
    rw [this]; ring

/-- **A look that lifts `i` from more than `3/4` under the height `h` of a leader to `h - 3/4` or higher**, in numbers: `ν` is the row that `i` takes for its own.  Either `h` is exactly one row above `ν`, the target is exactly `3/4` below `h`, and
the leaders are at `X` or on rows; or `h` is off the rows, between `1/2` and `3/4` above `ν`. -/
theorem risingHue_lift (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) {b : ℝ} {l : Fin n} (hl : Leads x b l)
    (low : (x i).2 + 3 / 4 < (x l).2) (high : (x l).2 ≤ z.2 + 3 / 4) :
    ∃ a X, Views col x i a X ∧ (∃ β p, Leads x β p ∧ col p = a) ∧
      (((x l).2 = row X (rk (palette col) a) + 1 ∧ z.2 + 3 / 4 = (x l).2 ∧ ∀ b l, Leads x b l → (x l).2 = X ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x l).2 = row X k) ∨
        (row X (rk (palette col) a) + 1 / 2 < (x l).2 ∧ z.2 ≤ row X (rk (palette col) a))) := by
  rcases risingHue_read h ho hi hT home with hz | ⟨a, X, V, β, b0, b1, hz⟩
  · rw [hz] at high; linarith
  have h1 := abs_le.1 V.own.1
  have mono : ∀ {c : ℝ}, (x i).2 + β * (c - (x i).2) ≤ max (x i).2 c := fun {c} => by
    rcases le_total (x i).2 c with k | k
    · rw [max_eq_right k]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 k)]
    · rw [max_eq_left k]; nlinarith [mul_nonneg b0 (sub_nonneg.2 k)]
  have up : ∀ {c : ℝ}, z.2 = (x i).2 + β * (c - (x i).2) → z.2 ≤ c := fun {c} hc => by
    have := mono (c := c)
    rw [← hc] at this
    rcases le_max_iff.1 this with k | k
    · linarith
    · exact k
  rcases hz with hz | hz | ⟨hz, hp, hs⟩
  · have k := up hz
    obtain ⟨β', p, hp, hc, -⟩ := V.own.2 (by intro k0; linarith)
    exact ⟨a, X, V, ⟨β', p, hp, hc⟩, .inr ⟨by linarith [h1.1], k⟩⟩
  · have k := up hz
    linarith [h1.1]
  · have k := up hz
    have r1 : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos V.mem
    have key : (x l).2 = row X (rk (palette col) a) + 1 := by
      rcases hs b l hl with q | ⟨j, -, -, q⟩
      · unfold row at *; linarith [h1.1]
      · have q1 : (j : ℝ) + 1 / 2 < rk (palette col) a := by unfold row at *; linarith [h1.1]
        have q2 : (rk (palette col) a : ℝ) ≤ j + 1 := by unfold row at *; linarith
        have q3 : j < rk (palette col) a := by exact_mod_cast (by linarith : (j : ℝ) < rk (palette col) a)
        have q4 : rk (palette col) a ≤ j + 1 := by exact_mod_cast q2
        have q5 : rk (palette col) a = j + 1 := by omega
        rw [q, q5]; unfold row; push_cast; ring
    exact ⟨a, X, V, hp, .inl ⟨key, by linarith, hs⟩⟩

end places

/-! ## 2. The old target of a leader on its base column -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g : Fin w.1.n}
  {s t v T T₁ N J σ τ : ℕ} {H B X h : ℝ}

/-- **One look of `l'`**: towards the home place on its base column; or a good view, and the target is not outside; or neither, and the target is not higher and not further in than `2/5` or the place. -/
theorem risingHue_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') :
    (∃ H, HomeX (plc r α c t) H ∧ ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + a * (0 - offs b' (plc r α c t l').1) ∧
      (tgt r α c (t + 1) l').2 = (plc r α c t l').2 + a * (H - (plc r α c t l').2)) ∨
    (Snd w.1.col (plc r α c t) l' ∧ offs b' (tgt r α c (t + 1) l').1 ≤ 0) ∨
    (min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2) := by
  have D := O.duo
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H, hH⟩ := hH
    obtain ⟨H', hH', a, a0, a1, hz⟩ := SevenLastMono.home_look D.n5 (D.lead' t) hH (D.look hl).2.2
    refine .inl ⟨H', hH', a, a0, a1, ?_, by rw [hz]; rfl⟩
    rw [hz]
    show offs b' (_ + a * (b' - _)) = _
    rw [offs_mix D.b0', offs_base D.b0']
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · exact .inr (.inl ⟨hS, SevenLastHomeOutArrived.good_in O ht hl hH hS⟩)
  · exact .inr (.inr (D.bad_mono hl ⟨hH, hS⟩))

/-- **Two facts of all times**: a target of `l'` outside is not above its place; and from outside it is never sent inside. -/
theorem risingHue_level (O : Opn r α c e b b' l l' T) : ∀ t ≤ T, (0 < offs b' (tgt r α c t l').1 → (tgt r α c t l').2 ≤ (plc r α c t l').2) ∧
    (0 < offs b' (plc r α c t l').1 → 0 ≤ offs b' (tgt r α c t l').1) := by
  have D := O.duo
  intro t
  induction t with
  | zero => intro _; rw [O.idle]; exact ⟨fun _ => le_rfl, le_of_lt⟩
  | succ t ih =>
    intro ht
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
        rw [e1]; exact offs_mix D.b0' _ _ _
      have k2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
      rw [e2, k1, k2]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 (i1 h))]
      · by_contra k
        push Not at k
        have k3 : offs b' (plc r α c t l').1 ≤ 0 := not_lt.1 fun h => absurd (i2 h) (not_le.2 k)
        nlinarith [mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 k3), mul_nonneg b0 (neg_nonneg.2 k.le)]
    · rw [e1]
      rcases risingHue_look O (by omega) hl with ⟨H, hH, a, a0, a1, q1, q2⟩ | ⟨hS, q⟩ | ⟨q1, q2⟩
      · obtain ⟨⟨p1, -⟩, p2⟩ := hH.2.1 b' l' (D.lead' t)
        rw [q1, q2]
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · nlinarith [mul_nonneg a0 p1]
        · nlinarith [mul_nonneg (sub_nonneg.2 a1) p1]
      · exact ⟨fun h => absurd h (not_lt.2 q), fun h => absurd hS (SevenMixed.out_not_snd (D.lead' t) h D.b0' l')⟩
      · exact ⟨fun _ => q2, fun h => (lt_min (by norm_num) h).le.trans q1⟩

/-- **An old target strictly inside or straight above comes from a good look**: if `l` is on its base column at `t` with such a target, then it looked at some earlier `y` with a good view, and it is on its base column from `y` to `t`. -/
theorem risingHue_good (O : Opn r α c e b b' l l' T) : ∀ t ≤ T, offs b (plc r α c t l).1 = 0 →
    (offs b (tgt r α c t l).1 < 0 ∨ (offs b (tgt r α c t l).1 = 0 ∧ (plc r α c t l).2 < (tgt r α c t l).2)) →
    ∃ y < t, r.Looks y l ∧ Snd w.1.col (plc r α c y) l ∧ ∀ v, y ≤ v → v ≤ t → offs b (plc r α c v l).1 = 0 := by
  have D := O.duo
  intro t
  induction t with
  | zero =>
    intro _ h1 h2
    rw [O.idle] at h2
    rcases h2 with h2 | h2
    · exact absurd h1 h2.ne
    · exact absurd h2.2 (lt_irrefl _)
  | succ t ih =>
    intro ht h1 h2
    have grow : ∀ {y}, (∀ v, y ≤ v → v ≤ t → offs b (plc r α c v l).1 = 0) → ∀ v, y ≤ v → v ≤ t + 1 → offs b (plc r α c v l).1 = 0 := fun k v v1 v2 => by
      rcases Nat.lt_or_ge t v with h | h
      · obtain rfl : v = t + 1 := by omega
        exact h1
      · exact k v v1 h
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k1 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by
        rw [e1]; exact offs_mix D.b0 _ _ _
      have k2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
      rw [k1] at h1
      rw [e2, k2] at h2
      have o := (risingHue_level O.symm t (by omega)).2
      have h3 : offs b (plc r α c t l).1 = 0 ∧ (offs b (tgt r α c t l).1 < 0 ∨ (offs b (tgt r α c t l).1 = 0 ∧ (plc r α c t l).2 < (tgt r α c t l).2)) := by
        rcases h2 with h2 | ⟨h2, h4⟩
        · have p1 : offs b (plc r α c t l).1 ≤ 0 := not_lt.1 fun h => absurd (o h) (not_le.2 h2)
          refine ⟨?_, .inl h2⟩
          by_contra ne
          have p2 := lt_of_le_of_ne p1 ne
          rcases b0.eq_or_lt with k | k
          · rw [← k] at h1; linarith
          · nlinarith [mul_pos k (neg_pos.2 h2), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 p1)]
        · rw [h2] at h1
          have lt : β < 1 := lt_of_le_of_ne b1 fun h => by rw [h] at h4; linarith
          have k3 : (1 - β) * offs b (plc r α c t l).1 = 0 := by linarith
          refine ⟨(mul_eq_zero.1 k3).resolve_left (by linarith), .inr ⟨h2, ?_⟩⟩
          by_contra k
          nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 (not_lt.1 k))]
      obtain ⟨y, y1, y2, y3, y4⟩ := ih (by omega) h3.1 h3.2
      exact ⟨y, by omega, y2, y3, grow y4⟩
    · rw [e1] at h1 h2
      refine ⟨t, by omega, hl, ?_, grow fun v v1 v2 => by rw [le_antisymm v2 v1]; exact h1⟩
      rcases risingHue_look O.symm (by omega) hl with ⟨H, hH, a, a0, a1, q1, q2⟩ | ⟨hS, -⟩ | ⟨q1, q2⟩
      · exfalso
        obtain ⟨-, p2⟩ := hH.2.1 b l (D.lead t)
        rw [h1] at q1 p2
        have p3 : (plc r α c t l).2 = H := by rw [p2]; ring
        rw [p3] at q2
        rcases h2 with h2 | ⟨-, h2⟩
        · rw [q1] at h2; norm_num at h2
        · rw [q2, p3] at h2; norm_num at h2
      · exact hS
      · exfalso
        rw [h1] at q1
        norm_num at q1
        rcases h2 with h2 | ⟨-, h2⟩ <;> linarith

/-! ## 3. The way of `l'` before the homecoming -/

/-- **The boundary event**, a condition on one look: both leaders are exactly on their base columns, the target of `l'` is outside on its height, and a follower `g` more than `3/4` under `l'` looks and is lifted to `3/4` under `l'` or higher.  `g` reads the level `X` and takes `a` for
its own colour, which is the colour of a leader.  Then `l'` is exactly one row above the row of `a`, the target of `g` is exactly `3/4` under `l'`, and both leaders are at `X` or on rows; or `l'` is between `1/2` and `3/4` above the row of `a`. -/
structure RisingHueBrim (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop where
  look : Fo r α c g ∧ r.Looks t g
  home : (plc r α c t l).1 = b ∧ (plc r α c t l').1 = b'
  out : 0 < offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 = (plc r α c t l').2
  views : Views w.1.col (plc r α c t) g a X
  hue : w.1.col l = a ∨ w.1.col l' = a
  low : (plc r α c t g).2 + 3 / 4 < (plc r α c t l').2
  lift : ((plc r α c t l').2 = row X (rk (palette w.1.col) a) + 1 ∧ (tgt r α c (t + 1) g).2 + 3 / 4 = (plc r α c t l').2 ∧
      ∀ p, p = l ∨ p = l' → (plc r α c t p).2 = X ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ (plc r α c t p).2 = row X k) ∨
    (row X (rk (palette w.1.col) a) + 1 / 2 < (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ row X (rk (palette w.1.col) a) + 3 / 4 ∧
      (plc r α c t l').2 ≤ (tgt r α c (t + 1) g).2 + 3 / 4 ∧ (tgt r α c (t + 1) g).2 ≤ row X (rk (palette w.1.col) a))

/-- **If both leaders have one colour that no follower has, `g` takes a wrong colour for its own** in the boundary event. -/
theorem RisingHueBrim.wrong {a : Fin w.1.m} (h : RisingHueBrim r α c b b' l l' g a X t) (k : CutsOccurHue r α c l l') : w.1.col g ≠ a := fun e => by
  rcases h.hue with q | q
  · exact k.2 g h.look.1 (e.trans q.symm)
  · exact k.2 g h.look.1 (e.trans (q.symm.trans k.1.symm))

/-- The boundary event is a last signal that lifts, `SevenLooseReturn.LastRise`. -/
theorem RisingHueBrim.rise {a : Fin w.1.m} (h : RisingHueBrim r α c b b' l l' g a X t) (D : Duo r α c e b b' l l') : LastRise r α c t := by
  refine ⟨g, D.inner t h.look.1, h.look.2, ?_, fun β p hp => ?_⟩
  · have := h.low
    rcases h.lift with ⟨-, k, -⟩ | ⟨-, -, k, -⟩ <;> linarith
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h.home.1, h.home.2]

/-- **A follower that is lifted to `3/4` under `l'` or higher**, from more than `3/4` under it, while `l'` is on its base column with its target outside on its height: the boundary event. -/
theorem risingHue_brim (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) (hl : r.Looks t g) (home' : (plc r α c t l').1 = b')
    (out : 0 < offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 = (plc r α c t l').2) (low : (plc r α c t g).2 + 3 / 4 < (plc r α c t l').2) (high : (plc r α c t l').2 ≤ (tgt r α c (t + 1) g).2 + 3 / 4) :
    ∃ a X, RisingHueBrim r α c b b' l l' g a X t := by
  have D := O.duo
  have hT := (D.look hl).2.2
  have hi := D.inner t hg
  have ne : tgt r α c (t + 1) g ≠ plc r α c t g := fun h => by rw [h] at high; linarith
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, hH⟩ => ne (SevenLastHomeOutRising.home_stay hi hT hH)
  have z : offs b (plc r α c t l).1 ≤ 0 := not_lt.1 fun h => ne (SevenLastInsideOld.out_still O ht hi hT (D.lead t) h)
  have z' : offs b' (plc r α c t l').1 ≤ 0 := by rw [home', offs_base D.b0']
  have tm := SevenLastMono.team_in D z z'
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
    rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi.foll hT with h | h | ⟨-, -, -, -, Ξ, k, -, -, -, -, -, -, c3⟩
    · exact absurd h ne
    · exact h
    · linarith
  obtain ⟨a, X, V, ⟨β, p, hp, hc⟩, h⟩ := risingHue_lift tm D.even hi.foll hT home (D.lead' t) low high
  refine ⟨a, X, ⟨hg, hl⟩, ⟨home b l (D.lead t), home'⟩, out, V, ?_, low, ?_⟩
  · rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [.inl hc, .inr hc]
  · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · refine .inl ⟨h1, h2, fun p hp => ?_⟩
      rcases hp with rfl | rfl
      exacts [h3 b _ (D.lead t), h3 b' _ (D.lead' t)]
    · exact .inr ⟨h1, by linarith, high, h2⟩

/-- **The way of `l'` from its height `h`**: level at `h` with its target outside and a follower more than `3/4` below, place and target; or place and target more than `2/5` outside; or outside and at least `1` below all followers. -/
def RisingHueWay (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop :=
  ((0 ≤ offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) ∧ ((plc r α c t l').2 = h ∧ (tgt r α c t l').2 = h) ∧
    ∃ g, Fo r α c g ∧ (plc r α c t g).2 + 3 / 4 < h ∧ (tgt r α c t g).2 + 3 / 4 < h) ∨
  (2 / 5 < offs b' (plc r α c t l').1 ∧ 2 / 5 < offs b' (tgt r α c t l').1) ∨
  ((0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1) ∧ (tgt r α c t l').2 ≤ (plc r α c t l').2 ∧
    ∀ f, Fo r α c f → (plc r α c t l').2 + 1 ≤ (plc r α c t f).2 ∧ (plc r α c t l').2 + 1 ≤ (tgt r α c t f).2)

theorem RisingHueWay.nonneg (S : RisingHueWay r α c b' l' h t) : 0 ≤ offs b' (plc r α c t l').1 := by
  rcases S with ⟨⟨k, -⟩, -⟩ | ⟨k, -⟩ | ⟨⟨k, -⟩, -⟩ <;> linarith

/-- **There is no homecoming on this way** on a height where all followers rest. -/
theorem RisingHueWay.no_home (S : RisingHueWay r α c b' l' h t) (D : Duo r α c e b b' l l') (F : AllAt r α c H t) : ¬ HomeX (plc r α c t) H := fun hH => by
  obtain ⟨⟨p1, p2⟩, p3⟩ := hH.2.1 b' l' (D.lead' t)
  rcases S with ⟨-, ⟨k1, -⟩, g, hg, k2, -⟩ | ⟨k, -⟩ | ⟨-, -, k⟩
  · have := (F g hg).1
    linarith
  · linarith
  · obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
    have k1 := (k g hg).1
    have := (F g hg).1
    linarith

/-- One event of a follower while `l'` is outside: place and target stay above a common lower bound. -/
theorem risingHue_foll (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (out : 0 < offs b' (plc r α c t l').1) (hf : Fo r α c f) {q : ℝ} (h1 : q ≤ (plc r α c t f).2) (h2 : q ≤ (tgt r α c t f).2) :
    q ≤ (plc r α c (t + 1) f).2 ∧ q ≤ (tgt r α c (t + 1) f).2 := by
  have D := O.duo
  rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · have k : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [e1]; rfl
    rw [e2, k]
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1), mul_nonneg b0 (sub_nonneg.2 h2)], h2⟩
  · rw [SevenLastInsideOld.out_still O ht (D.inner t hf) hT (D.lead' t) out, e1]
    exact ⟨h1, h1⟩

/-- **One event**: `l'` stays on this way if it does not look at a homecoming, if `l` is on its base column or `l'` is not outside, and if there is no boundary event. -/
theorem RisingHueWay.next (S : RisingHueWay r α c b' l' h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (calm : r.Looks t l' → ¬ ∃ H, HomeX (plc r α c t) H)
    (one : offs b (plc r α c t l).1 = 0 ∨ offs b' (plc r α c t l').1 ≤ 0) (no : ¬ ∃ g a X, RisingHueBrim r α c b b' l l' g a X t) : RisingHueWay r α c b' l' h (t + 1) := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  -- a move of `l'`
  have mv : ∀ {β}, plc r α c (t + 1) l' = partWay (plc r α c t l') (tgt r α c t l') β →
      offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) ∧
        (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := fun e1 => by
    rw [e1]; exact ⟨offs_mix D.b0' _ _ _, rfl⟩
  have mix : ∀ {q u v β : ℝ}, 0 ≤ β → β ≤ 1 → q < u → q < v → q < u + β * (v - u) := fun {q u v β} b0 b1 h1 h2 => by
    rcases b0.eq_or_lt with k | k
    · rw [← k]; linarith
    · nlinarith [mul_pos k (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h1).le]
  rcases S with ⟨⟨o1, o2⟩, ⟨h1, h2⟩, g, hg, g1, g2⟩ | ⟨o1, o2⟩ | ⟨⟨o1, o2⟩, h2, k⟩
  · -- the low follower
    have G : (plc r α c (t + 1) g).2 + 3 / 4 < h ∧ (tgt r α c (t + 1) g).2 + 3 / 4 < h := by
      rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
      · have q : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
        rw [e2, q]
        refine ⟨?_, g2⟩
        have := mix (q := -(h - 3 / 4)) (u := -(plc r α c t g).2) (v := -(tgt r α c t g).2) b0 b1 (by linarith) (by linarith)
        linarith
      · rw [e1]
        refine ⟨g1, ?_⟩
        rcases o1.eq_or_lt with z | z
        · by_contra q
          push Not at q
          have home' : (plc r α c t l').1 = b' := offs_inj D.b0' (z.symm.trans (offs_base D.b0').symm)
          exact no ⟨g, risingHue_brim O ht hg hl home' ⟨o2, h2.trans h1.symm⟩ (by rw [h1]; exact g1) (by rw [h1]; exact q)⟩
        · rw [SevenLastInsideOld.out_still O ht (D.inner t hg) hT (D.lead' t) z]; exact g1
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · obtain ⟨m1, m2⟩ := mv e1
      refine .inl ⟨⟨?_, by rw [e2]; exact o2⟩, ⟨by rw [m2, h1, h2]; ring, by rw [e2]; exact h2⟩, g, hg, G⟩
      rw [m1]; nlinarith [mul_nonneg b0 o2.le, mul_nonneg (sub_nonneg.2 b1) o1]
    · have out : 0 < offs b' (plc r α c t l').1 := by rw [← e0]; exact o2
      have hS := SevenMixed.out_not_snd (col := w.1.col) (D.lead' t) out D.b0' l'
      obtain ⟨W, -, hlo, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := SevenLastHomeOutArrived.breaks_at O ht hl (calm hl) hS
      have hW := hlo g (D.inner t hg)
      have level : 0 < o₁ → h₁ = (plc r α c t l').2 → RisingHueWay r α c b' l' h (t + 1) := fun a1 a2 => by
        refine .inl ⟨⟨by rw [e1]; exact o1, by rw [q1]; exact mix b0 b1 out a1⟩, ⟨by rw [e1]; exact h1, ?_⟩, g, hg, G⟩
        rw [q2, a2, h1]; ring
      rcases hA with ⟨⟨a1, a2⟩, a3⟩ | ⟨-, a2, a3⟩ | ⟨-, a2, a3⟩ | ⟨-, a2, a3⟩ | ⟨⟨a1, a2⟩, -, a3, -⟩
      · rcases a3 with a3 | ⟨β', q, hq, hne, a4, -⟩
        · exact level (by rw [a2]; exact out) a3
        · exfalso
          rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
          · rw [one.resolve_right (not_le.2 out)] at a4; norm_num at a4
          · exact hne rfl
      · exact level (by rw [a2]; norm_num) a3
      · exact level (by rw [a2]; norm_num) a3
      · exact level (by rw [a2]; norm_num) a3
      · have a4 : 2 / 5 < offs b' (plc r α c t l').1 := lt_of_le_of_ne (not_lt.1 fun a4 => a2 ⟨a4, by rw [h1]; linarith⟩) (Ne.symm a1)
        refine .inr (.inl ⟨by rw [e1]; exact a4, ?_⟩)
        rw [q1, a3]; linarith
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · obtain ⟨m1, -⟩ := mv e1
      exact .inr (.inl ⟨by rw [m1]; exact mix b0 b1 o1 o2, by rw [e2]; exact o2⟩)
    · have out : 0 < offs b' (plc r α c t l').1 := by linarith
      have hS := SevenMixed.out_not_snd (col := w.1.col) (D.lead' t) out D.b0' l'
      obtain ⟨W, -, hlo, o₁, h₁, β, b0, b1, hA, q1, q2, -⟩ := SevenLastHomeOutArrived.breaks_at O ht hl (calm hl) hS
      rcases hA with ⟨⟨a1, -⟩, -⟩ | ⟨a1, -⟩ | ⟨a1, a2, a3⟩ | ⟨⟨a1, -⟩, -⟩ | ⟨-, -, a3, -⟩
      · linarith
      · linarith
      · refine .inr (.inr ⟨⟨by rw [e1]; exact out, by rw [q1, a2]; exact mix b0 b1 out (by norm_num)⟩, by rw [e1, q2, a3]; linarith, fun f hf => ?_⟩)
        have k1 := hlo f (D.inner t hf)
        have k2 := (SevenLastHomeOutCutsWay.cutsWay_span O hf t ht).2
        rw [congrFun e1 l']
        exact risingHue_foll O ht out hf (q := (plc r α c t l').2 + 1) (by linarith) (by linarith)
      · linarith
      · refine .inr (.inl ⟨by rw [e1]; exact o1, ?_⟩)
        rw [q1, a3]; linarith
  · have down : (plc r α c (t + 1) l').2 ≤ (plc r α c t l').2 → ∀ f, Fo r α c f →
        (plc r α c (t + 1) l').2 + 1 ≤ (plc r α c (t + 1) f).2 ∧ (plc r α c (t + 1) l').2 + 1 ≤ (tgt r α c (t + 1) f).2 := fun q f hf => by
      obtain ⟨k1, k2⟩ := k f hf
      exact risingHue_foll O ht o1 hf (by linarith) (by linarith)
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · obtain ⟨m1, m2⟩ := mv e1
      have q1 := mul_nonneg b0 (sub_nonneg.2 h2)
      have q2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)
      exact .inr (.inr ⟨⟨by rw [m1]; exact mix b0 b1 o1 o2, by rw [e2]; exact o2⟩, by rw [e2, m2]; linarith, down (by rw [m2]; linarith)⟩)
    · have hS := SevenMixed.out_not_snd (col := w.1.col) (D.lead' t) o1 D.b0' l'
      obtain ⟨a1, a2⟩ := D.bad_mono hl ⟨calm hl, hS⟩
      exact .inr (.inr ⟨⟨by rw [e1]; exact o1, (lt_min (by norm_num) o1).trans_le a1⟩, by rw [e1]; exact a2, down (by rw [e1])⟩)

/-- **Once outside, `l'` stays outside** as long as it does not look at a homecoming. -/
theorem risingHue_out (O : Opn r α c e b b' l l' T) (st : s ≤ t) (ht : t ≤ T) (calm : ∀ v, s ≤ v → v < t → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H)
    (o : 0 < offs b' (plc r α c s l').1) (o' : 0 < offs b' (tgt r α c s l').1) : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1 := by
  have D := O.duo
  induction t, st using Nat.le_induction with
  | base => exact ⟨o, o'⟩
  | succ t st ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun v v1 v2 => calm v v1 (by omega)
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, by rw [e2]; exact i2⟩
      rw [e1]
      show 0 < offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']
      rcases b0.eq_or_lt with k | k
      · rw [← k]; linarith
      · nlinarith [mul_pos k i2, mul_nonneg (sub_nonneg.2 b1) i1.le]
    · have hS := SevenMixed.out_not_snd (col := w.1.col) (D.lead' t) i1 D.b0' l'
      exact ⟨by rw [e1]; exact i1, (lt_min (by norm_num) i1).trans_le (D.bad_mono hl ⟨calm t st (by omega) hl, hS⟩).1⟩

/-- **No homecoming with an old target of `l` strictly inside or straight above, without a boundary event.**  At `t` the target of `l'` is outside on its height and some follower is more than `3/4` below it, place and target; `l'` does not look at a homecoming between `t` and `σ`.  At `σ` all followers
rest on `H` and `l` is on its base column with such a target.  Then the places at `σ` are not a homecoming on `H`. -/
theorem risingHue_none (O : Opn r α c e b b' l l' T) (tσ : t ≤ σ) (hσ : σ ≤ T) (home' : (plc r α c t l').1 = b') (out : 0 < offs b' (tgt r α c t l').1)
    (level : (tgt r α c t l').2 = (plc r α c t l').2) (deep : ∃ g, Fo r α c g ∧ (plc r α c t g).2 + 3 / 4 < (plc r α c t l').2 ∧ (tgt r α c t g).2 + 3 / 4 < (plc r α c t l').2)
    (calm : ∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) (F : AllAt r α c H σ) (hl : offs b (plc r α c σ l).1 = 0)
    (old : offs b (tgt r α c σ l).1 < 0 ∨ (offs b (tgt r α c σ l).1 = 0 ∧ (plc r α c σ l).2 < (tgt r α c σ l).2))
    (no : ¬ ∃ v, t ≤ v ∧ v < σ ∧ ∃ g a X, RisingHueBrim r α c b b' l l' g a X v) : ¬ HomeX (plc r α c σ) H := by
  have D := O.duo
  obtain ⟨y, yσ, -, hS, col⟩ := risingHue_good O σ hσ hl old
  have in' := (SevenLastHomeOld.in_of_snd D hS).2
  have key : ∀ v, t ≤ v → v ≤ σ → RisingHueWay r α c b' l' (plc r α c t l').2 v := by
    intro v tv
    induction v, tv using Nat.le_induction with
    | base => exact fun _ => .inl ⟨⟨by rw [home', offs_base D.b0'], out⟩, ⟨rfl, level⟩, deep⟩
    | succ v tv ih =>
      intro hv
      have S := ih (by omega)
      refine S.next O (by omega) (calm v tv (by omega)) ?_ fun k => no ⟨v, tv, by omega, k⟩
      rcases le_or_gt y v with k | k
      · exact .inl (col v k (by omega))
      · refine .inr (not_lt.1 fun o => ?_)
        have o' : 0 < offs b' (tgt r α c v l').1 := by
          rcases S with ⟨⟨-, q⟩, -⟩ | ⟨-, q⟩ | ⟨⟨-, q⟩, -⟩ <;> linarith
        exact absurd (risingHue_out O k.le (by omega) (fun u u1 u2 => calm u (by omega) (by omega)) o o').1 (not_lt.2 in')
  exact (key σ tσ le_rfl).no_home D F

/-! ## 4. A homecoming with all followers at rest -/

/-- The epochs of `risingHue_called`. -/
def risingHueCallEpochs (J N : ℕ) : ℕ := SevenLastHomeOutBack.dropEpochs J N + (N + 2 + 1)

/-- **`l'` is called home with all followers at rest: a false start, or a boundary event before.**  `t` is the first last step of a run with a rest as its origin, with `OutLeft`; `l'` does not look at a homecoming between `t` and `σ`. -/
theorem risingHue_called (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (home' : (plc r α c t l').1 = b') (L : OutLeft r α c b b' l l' X t) (tσ : t ≤ σ) (calm : ∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H)
    (C : SevenLastHomeOutBack.Called r α c b b' l l' H σ) (F : AllAt r α c H σ) (hE : r.EpochsBetween (risingHueCallEpochs J N) σ T) :
    SomeFalse r α c b b' l l' H σ T ∨ ∃ v, t ≤ v ∧ v < σ ∧ ∃ g a X, RisingHueBrim r α c b b' l l' g a X v := by
  have D := O.duo
  have hσ := epochs_le hE
  unfold risingHueCallEpochs at hE
  by_contra no
  push Not at no
  obtain ⟨no1, no2⟩ := no
  have no2 : ¬ ∃ v, t ≤ v ∧ v < σ ∧ ∃ g a X, RisingHueBrim r α c b b' l l' g a X v := fun ⟨v, v1, v2, g, a, X, k⟩ => no2 v v1 v2 g a X k
  have hEd : r.EpochsBetween (SevenLastHomeOutBack.dropEpochs J N) σ T := epochs_fewer hE (by omega)
  obtain ⟨hl, ne⟩ : plc r α c σ l = (b, H) ∧ tgt r α c σ l ≠ (b, H) := by
    rcases C.why with ⟨⟨f, hf, k⟩, -⟩ | ⟨-, k1, k2, -⟩
    · exact absurd (F f hf).2 k
    · exact ⟨k1, k2⟩
  have z0 : offs b (plc r α c σ l).1 = 0 := by rw [hl]; exact offs_base D.b0
  have h0 : (plc r α c σ l).2 = H := by rw [hl]
  have p : Beneath b H (plc r α c σ l) := ⟨z0.ge, by rw [z0, h0]; norm_num⟩
  have sink := (SevenLastHomeOutLess.loose_at O hB hN K st first (epochs_earlier tσ (epochs_fewer hE (by omega)))).sink
  have deep : ∃ g, Fo r α c g ∧ (plc r α c t g).2 + 3 / 4 < (plc r α c t l').2 ∧ (tgt r α c t g).2 + 3 / 4 < (plc r α c t l').2 := by
    obtain ⟨g, hg, k⟩ := L.deep
    exact ⟨g, D.inner 0 hg, k, by linarith [sink g hg]⟩
  have none := fun old => risingHue_none O tσ hσ home' L.out L.level deep calm F z0 old no2 C.home
  rcases lt_trichotomy (offs b (tgt r α c σ l).1) 0 with o | o | o
  · exact none (.inl o)
  · have low : (tgt r α c σ l).2 < H := by
      refine lt_of_le_of_ne (not_lt.1 fun k => none (.inr ⟨o, by rw [h0]; exact k⟩)) fun k => ne (Prod.ext ?_ k)
      exact offs_inj D.b0 (o.trans (offs_base D.b0).symm)
    have line := C.home.2.1 b' l' (D.lead' σ)
    refine no1 (SevenLastHomeOutCalled.meet O n8 hB hN hJ F p (.of_line line) (.inr (.inr ⟨⟨z0, o⟩, h0.le, low⟩)) (.inl ?_) (fun k => ?_) hEd)
    · rw [(D.look C.look).1]; exact ⟨line, line, le_rfl⟩
    · exact absurd k.2.1.1 C.out.ne'
  · have k := (risingHue_level O.symm σ hσ).1 o
    refine SevenLastHomeOutCalled.past_ends O.symm n8 hB.symm hN hJ F p ⟨o, .inl ?_⟩ (epochs_fewer hEd (by unfold SevenLastHomeOutBack.dropEpochs; omega))
    have := lt_min (by norm_num : (0 : ℝ) < 2 / 5) o
    linarith

/-! ## 5. The smaller residual -/

/-- **`CutsOccurLeaves` only after a boundary event**: a false start; or a boundary event between `t` and `σ`, and `CutsOccurLeaves`. -/
def RisingHueLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t σ T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H σ T ∨ ((∃ v, t ≤ v ∧ v < σ ∧ ∃ g a X, RisingHueBrim r α c b b' l l' g a X v) ∧ CutsOccurLeaves r α c b b' l l' H σ T)

/-- `RisingHueLeaves` is contained in `CutsOccurLeaves`. -/
theorem RisingHueLeaves.older (h : RisingHueLeaves r α c b b' l l' H t σ T) : CutsOccurLeaves r α c b b' l l' H σ T := h.elim .inl fun h => h.2

/-- **Without a boundary event only a false start is left.** -/
theorem RisingHueLeaves.falsely (h : RisingHueLeaves r α c b b' l l' H t σ T) (no : ¬ ∃ v, t ≤ v ∧ v < σ ∧ ∃ g a X, RisingHueBrim r α c b b' l l' g a X v) : SomeFalse r α c b b' l l' H σ T :=
  h.resolve_right fun h => no h.1

/-- **`CutsOccurBack` with `RisingHueLeaves` in place of `CutsOccurLeaves`.** -/
structure RisingHueBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ RisingHueLeaves r α c b b' l l' H t σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `RisingHueBack` is contained in `CutsOccurBack`. -/
theorem RisingHueBack.older (h : RisingHueBack r α c b b' l l' X t T) : CutsOccurBack r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.older⟩⟩, k'⟩) id⟩

/-- The epochs of `risingHueBack_of`. -/
def risingHueLeaveEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsHueSinkLeaveEpochs n κ ρ B J N S + risingHueCallEpochs J N

/-- `OutLast` up to `T₁` at the first last step, and `risingHueLeaveEpochs` more: `RisingHueBack`. -/
theorem risingHueBack_of (h : SevenLastHomeOutArrived.OutLast r α c b b' l l' X t T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (home' : (plc r α c t l').1 = b')
    (hE : r.EpochsBetween (risingHueLeaveEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : RisingHueBack r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  unfold risingHueLeaveEpochs at hE
  have hE₁ := epochs_fewer hE (Nat.le_add_right _ _)
  have hE₂ := epochs_fewer hE (Nat.le_add_left _ _)
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | h5
  · refine .inl ⟨⟨H, h5.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, ?_⟩⟩, h6⟩
    exact (risingHue_called O n8 hB hN hJ K st first home' h.old.old.old (by omega) h6.1 a1 a2 (epochs_earlier h3 hE₂)).imp id
      fun k => ⟨k, cutsOccurLeaves_of a3 O n8 hB hN hJ hE₁⟩
  · obtain ⟨k1, _, _, _, _, _, _, _, k2⟩ := SevenLastHomeOutHalfway.falsely_or_lift O n8 hB hN hJ h5 (epochs_earlier h3 (epochs_fewer hE₁ (by unfold cutsHueSinkLeaveEpochs; omega)))
    obtain ⟨H, h5, h6, τ, h7, h8, h9⟩ := h5
    exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2.apart, k1⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `RisingHueBack`, or `InLess` as it is. -/
def RisingHueHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (RisingHueBack r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`RisingHueHome` is contained in `CutsOccurHome`**, the residual of task 8101. -/
theorem RisingHueHome.older (h : RisingHueHome r α c b b' l l' t T) : CutsOccurHome r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp RisingHueBack.older id⟩

/-- The epochs of `risingHue_over_or_home`. -/
def risingHueHomeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutArrived.lastEpochs n κ ρ B J N S + risingHueLeaveEpochs n κ ρ B J N S

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `RisingHueHome` for one of the leaders. -/
theorem risingHue_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (risingHueHomeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ RisingHueHome r α c b b' l l' t T ∨ RisingHueHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold risingHueHomeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutArrived.over_or_homeLast D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => risingHueBack_of h O n8 hB hN hJ K st first home' hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => risingHueBack_of h O.symm n8 hB.symm hN hJ (let ⟨s₀, k1, k2, k3⟩ := K; ⟨s₀, k1, k2.symm, k3⟩) st first home hE₂) id⟩)

end time
end SevenLastHomeOutRisingHue
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
