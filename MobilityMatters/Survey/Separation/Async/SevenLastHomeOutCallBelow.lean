module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCallOpen

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `CallOpenLeft`, pending followers beside a follower that stays at `H` or higher

Hub task 8098, after 8079 (`SevenLastHomeOutCallOpen.lean`), 8060 (`SevenLastHomeOutCallLeft.lean`) and 7932 (`SevenLastHomeOutStuckLast.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory
in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: a part of item (2) of the task is closed, two kinds of states with pending followers and the target of `l'` outside; no item is closed in full, and items (1), (3) and (4) are not touched.

The words of 8079 are used.  `StuckOld` (7904): a leader looks and reads a service on `H` while some robot has an *old target* (a target that is not its place); both leaders are exactly at their ends `(b, H)`, `(b', H)`, and every follower is on `H` or on its own row under `H`.  A robot is *pending* if it has an old target.
The leaders are `Apart` if they share a colour that no follower has.  A place is *outside* if it is beyond the base of its leader; the *home line* on `Z` goes from `(b, Z)` to `2/5` outside at `Z + 1/10`.  A follower is *high* (`CallBelowHigh`) if its place and its target are at `H` or higher, and *in the band* (`CallBelowBand`) if both are from `H` to `H + 1/4`.

## Results

1. **`CallBelowShut.ends`: if `l'` is exactly at its end and the state is `CallBelowShut`, the start is over within `J + N + 6` epochs.**  `CallBelowShut` is a condition on the state at one time: the target of `l'` is outside, and
   * (a) a follower of the half of `l'` is high, and a follower of the half of `l` has the colour of `l`; or
   * (b) two followers of the half of `l'` are in the band.

   **Every other follower may have any old target**, also one far above `H + 1/4`; the leaders may be `Apart` or not; nothing is asked of the place or the target of `l`; `StuckOld` is not needed.
2. **`callBelowLeft_of`: a smaller residual.**  `CallBelowLeft` is `CallOpenLeft` of 8079 (a field, so it is contained in it) without the states of result 1, for `l'` and for `l`; what is taken out is settled by `CallBelowShut.ends`.  **`over_or_homeCallBelow`** is the reduction of case B to it.
3. **`CallBelowLeft.outside`: the residual with the target of `l'` outside, spelt out.**  It is `CallReady`, the target of `l'` is at the height `H`, and
   * some follower is pending;
   * of any two followers of the half of `l'` on `H`, one aims below `H` or above `H + 1/4`;
   * if a follower of the half of `l` has the colour of `l`, every follower of the half of `l'` on `H` aims below `H`.

## Why

* **After `l'` has left** it is outside and never above `H` (`CallBelowOut`): its old target is level (`end_level` of 7932), and a bad look never raises it.  Nobody has a good view, and followers that look stay.  A follower `g` that is high stays high, so a homecoming would be to some `Z ≥ H`; but the home line on `Z` is above `H` outside the base, and `l'` is not on it.
  So there is no homecoming, `g` rests after one epoch, and `blind_over` of `SevenLastHomeAlone.lean` ends the start.  This does not use where `l` is or what the other followers do.
* **Until `l'` leaves**, it is exactly at `(b', H)`, and a follower `g` of its half gets no signal.  So `g` moves only if it reads a final phase of some level `X`, with some colour `a` for its own (`callBelow_look`).  Let `R` be the row of `a` under `X`.
  * It goes `1/4` below `R` only if `H` is `X` or a row under `X`, and `l'` is not on `R`.  Then `R ≥ H` gives `R ≥ H + 1` (`callBelow_lattice`).
  * `R < H` needs `g` above its row.  Then `g` calls `l`; so `a` is the colour of `l`, and `g` is the follower of colour `a` that is closest to `b`.
* **(a)** A follower of the half of `l` with the colour of `l` is closer to `b` than `g` (`callBelow_closer`).  So `R ≥ H`, and `g` stays high.
* **(b)** With `g` and `u` in the band `a` is the colour of `u`.  If `R` were below both or above both, both would be the closest one of this colour to the same base, but no two followers are at one distance.  So `R` is in the band; and if `g` goes to `1/4` beside `R`, then `R = H`, and it goes up.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`); *Eight* is `n8 : 8 ≤ n`; *Now* is `ht : t ≤ T`; *Low* is `hB : Low r α c B l l'` with `hN : B + 6 * colours + 9 + 2 * (δ / α) ≤ N * (δ / α)` and
`hJ : B + 8 * colours + 10 ≤ J * (δ / α)`.  *Stuck* is `h : StuckOld` at `t`; *End* is `en` (`l'` is exactly at `(b', H)`).  *Own* of a robot is that it is a follower of the half of `l'` (`hg`, `og`; `hu`, `ou`; `hi`, `ho` or `oi`).  `hE` gives epochs from the time named to `T`; "contradiction" means that the start is over by `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `callBelow_look` | `h : Team`, `ho` (`n` even), `hi` (`i` is a follower), `hT : Turn` (its look), `home` (all leaders on their base columns), `hp : Leads` (`l'` leads `b'`), End, `oi` | PROVED: it stays, or what it has read and where it goes |
| `callBelow_lattice` | `h` (`H` is `X` or a row under `X`), `ge` (the row of `a` is at `H` or higher) | PROVED: it is `H`, or at `H + 1` or higher |
| `callBelow_foll` | Open, Now, End, Own of `i`, `hl` (`i` looks) | PROVED: the same along a run |
| `callBelow_closer` | Duo, Own of `i`, `hk`, `ok` (`k` is a follower of the half of `l`) | PROVED: `k` is closer to `b` than `i` |
| `callBelow_side` | Duo, Own of `i`, `hp : Leads`, `h : Towards` | PROVED: from below its row it calls `l'`, from above `l` |
| `callBelow_high_next` | `S : CallBelowHigh` of `g` at `t`, Open, Now, End, Own of `g`, `hk`, `ok`, `kl` (`k` is a follower of the half of `l` with the colour of `l`) | PROVED: high at `t + 1` |
| `callBelow_band_look` | `S`, `S'` (`g` and `u` in the band at `t`), Open, Now, End, Own of `g` and `u`, `ne` (`g ≠ u`), `hl` (`g` looks) | PROVED: its new target is in the band |
| `callBelow_band_next` | the same without `hl` | PROVED: `g` in the band at `t + 1` |
| `CallBelowOut.no_home` | `S : CallBelowOut`, Duo, `hg` (`g` is a follower) | PROVED: no homecoming |
| `CallBelowOut.still` | `S : CallBelowOut` at `t`, Open, Now, `hi` (`i` is a follower), `hl` (it looks) | PROVED: it stays |
| `CallBelowOut.next` | `S : CallBelowOut` at `t`, Open, Now, `hg` | PROVED: the same at `t + 1` |
| **`CallBelowOut.ends`** | `S : CallBelowOut` at `s`, Open, Low, `hg`, `hE` (`1 + (J + (N + 2 + 1) + 1)`) | PROVED: contradiction |
| `callBelow_leaves` | Open, Low, `hg`, End at `s`, `z` (the target of `l'` is outside), `K0`, `next`, `high` (a condition `K` that holds at `s`, lasts while `l'` is at its end, and makes `g` high), `hE` (`1 + (1 + (J + (N + 2 + 1) + 1))`) | PROVED: contradiction; `K` is supplied in `CallBelowShut.ends` |
| **`CallBelowShut.ends`** | `S : CallBelowShut` at `s`, Open, Low, End at `s`, `hE` (the same) | PROVED: contradiction |
| `CallBelowLeft.symm` | `h : CallBelowLeft` | PROVED: the same with the two leaders exchanged |
| **`callBelowLeft_of`** | Open, Eight, Low, Stuck, `hE` (`callBelowEpochs`) | PROVED: `CallBelowLeft` at `t` |
| **`CallBelowLeft.outside`** | `h : CallBelowLeft`, Open, Eight, Now, `z` (the target of `l'` is outside) | PROVED: result 3 |
| **`over_or_homeCallBelow`** | Duo, Eight, `hF : IsFrame` at the start, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step in `[s, t)`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (a target is off its base column), `hE₁` (`fullEpochs` from `t` to `T₁`), `hE₂` (`callBelowEpochs` from `T₁` to `T`) | PROVED: over by `T`, or `HomeCallBelow` up to `T₁` for one of the two leaders |
| `CallBelowHigh`, `CallBelowBand`, `CallBelowOut`, `CallBelowShut`, `callBelowEpochs`, `CallBelowLeft`, `HomeCallBelow` | | DEFINED |

The table is complete.  No search and no simulation was run for this file; everything above is a proof.  `callBelow_look` follows the proof of `SevenLastFalls.look_read`, and `callBelow_foll` that of `SevenLastHomeOutCalled.look_half`: these do not say where the leaders are when a follower goes `1/4` beside a row, which is needed here.

**Not covered here.**

* **Item (1), no follower pending, the target of `l'` straight below its end, leaders not `Apart`, all followers of the half of `l'` on their rows**: open, as in 8079.
* **Item (2), `CallReady` with a pending follower, the target of `l'` outside**: open if no follower of the half of `l'` is high (each is on its row, or is on `H` and aims below `H`); and open if one is, but no follower of the half of `l` has the colour of `l` and no two of the half of `l'` are in the band.
  In the second case `g` can read a level for which it is above its row, and then it goes below `H`.
* **Item (2), `CallReady` with a pending follower, the target of `l'` straight below its end**: open in each of the cases of 8079: the leaders are `Apart`; a follower aims above `H + 1/4`; a follower of the half of `l'` is on its row; a follower of the half of `l'` is pending.  `CallBelowShut` says nothing about these states.
* **Item (3), a `StuckOld` with a pending follower and both leaders at rest**: it is wholly in `CallBelowLeft`; it is neither excluded nor given by a run, and what follows it is open.
* **Item (4)**: none of the open cases is shown to be reached, and none is excluded; no admitted run that is never over is given.  It is also not shown that an admitted run reaches a state that is taken out here; so containment is proved, and strictness for states of admitted runs is not.
* **Whether `CallReady` occurs at or after a first last step of case B** is open, as in 8079; so it is not shown that `HomeCallBelow` is strictly smaller than `HomeCallOpen`.
* **`Dip`**: a leader looks below `H` and reads a final phase beside its half that holds `H` with one colour.  **Leaders that are `Apart` in a `Level` state** outside `StuckOld`.
* **`HalfServed`** and its parts `HalfAway` and `HalfStuck`, and **`Rejoin`**: other tasks, not touched.
* **`Meets`** outside the cases of 7904 (too few followers at rest on `H`; the other leader `l` inside, above `H`, going down or outside), as listed in 7932; **`Back`** with no follower at rest on `H`; **`Ended`**; **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
* So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutCallBelow

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenLastFalls (Views rk_close)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled (between ends_of apart)
open SevenLastHomeOutSwing (own_not rest_from const_from look_first)
open SevenLastHomeOutSoon (StuckOld fullEpochs)
open SevenLastHomeOutStuckLast (CallReady stuck_symm end_level)
open SevenLastHomeOutAjar (climbMoves)
open SevenLastHomeOutCallOpen

/-! ## 1. One look of a follower beside a leader at its end -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ b' H : ℝ} {i l' : Fin n} {z : ℝ × ℝ}

/-- **One look of a follower `i` of the half of `l'`, while the leaders are on their base columns and `l'` is at `(b', H)`.**  It stays, or it goes towards the row of the colour `a` that it takes for its own, moved by `s`.
If `s` is not `0`, then `H` is the level `X` that it reads or a row under it; and if `s = -1/4`, then `H` is not the row of `a`.  This is `SevenLastFalls.look_read` with what the reply says about the heights of the leaders. -/
theorem callBelow_look (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) (hp : Leads x b' l') (en : x l' = (b', H))
    (oi : Own b' (x i).1) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧
      (s = 0 ∨ ((H = X ∨ ∃ k : ℕ, H = row X k) ∧ ((s = -(1 / 4) ∧ H ≠ row X (rk (palette col) a)) ∨ s = 1 / 4))) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b' l' hp).1
    rw [home b' l' hp, SevenOver.offs_self] at this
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
    obtain ⟨b₁, hb₁, q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨p, -, rfl⟩ := (hQ q).1 hq
    have h1 := home b₁ p ⟨hb₁, wide_of_near hn⟩
    have hs1 : lower (x i).2 x p = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb₁ (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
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
  have li : l' ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
  have low : (lower (x i).2 x l').2 = H - (x i).2 := by
    show (x l').2 - (x i).2 = _
    rw [en]
  have shift : ∀ k : ℕ, row (X + (x i).2) k = row X k + (x i).2 := fun k => by unfold row; ring
  -- the leaders are on the lattice of the rows
  have lat : Three.Settled n (palette col) W X a → H = X + (x i).2 ∨ ∃ k : ℕ, H = row (X + (x i).2) k := fun hS => by
    rcases ((hS.1 b' hp.1 _ (mem li) (h.lead_near hp)).2) with k | ⟨k, -, -, k3⟩
    · have k : (lower (x i).2 x l').2 = X := k
      rw [low] at k; exact .inl (by linarith)
    · have k3 : (lower (x i).2 x l').2 = row X k := k3
      rw [low] at k3; exact .inr ⟨k, by rw [shift]; linarith⟩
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
  rcases hS with ⟨-, ⟨hSt, ⟨⟨β', ⟨hβ, -, q, hq, q1, q2, q3⟩, hO⟩, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
  · refine .inr ⟨a, _, V, β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), .inr ⟨lat hSt, .inl ⟨rfl, fun hH => q3 ?_⟩⟩⟩
    obtain rfl : β' = b' := own_unique hβ hp.1 (h.onCol hi) hO oi
    rw [hWd] at hq
    rcases Finset.mem_insert.1 hq with rfl | hq'
    · have q1 : (x i).1 = β' := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β' hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq'
      have q1 : (x p).1 = β' := q1
      have hp' : Leads x β' p := ⟨hβ, by rw [q1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩
      obtain rfl : p = l' := h.lead_one hp' hp
      show (lower (x i).2 x p).2 = _
      rw [low, hH, shift]; ring
  · exact .inr ⟨a, _, V, β, 1 / 4, b0, b1, aim _ (by rw [ht]), .inr ⟨lat hSt, .inr rfl⟩⟩
  · exact .inl (stay ht)
  · exact .inr ⟨a, _, V, β, 0, b0, b1, aim _ (by rw [ht, add_zero]), .inl rfl⟩

/-- **On the lattice of the rows**: a row at `H` or higher that is not `H`, if `H` is the level or a row, is at `H + 1` or higher. -/
theorem callBelow_lattice {X : ℝ} {a : ℕ} (h : H = X ∨ ∃ k : ℕ, H = row X k) (ge : H ≤ row X a) : H = row X a ∨ H + 1 ≤ row X a := by
  unfold row at *
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  rcases h with rfl | ⟨k, rfl⟩
  · linarith
  · rcases Nat.lt_or_ge a k with q | q
    · have : (a : ℝ) + 1 ≤ k := by exact_mod_cast q
      exact .inr (by linarith)
    · have : (k : ℝ) ≤ a := by exact_mod_cast q
      exact .inl (by linarith)

end look

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g i k u p : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B : ℝ}

/-- **The same along a run**: nothing is asked of the other leader or of the other robots. -/
theorem callBelow_foll (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (en : plc r α c t l' = (b', H)) (hi : Fo r α c i) (ho : Own b' (plc r α c 0 i).1) (hl : r.Looks t i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ ∃ a X, Views w.1.col (plc r α c t) i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧
      (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + β * (row X (rk (palette w.1.col) a) + s - (plc r α c t i).2) ∧
      (s = 0 ∨ ((H = X ∨ ∃ k : ℕ, H = row X k) ∧ ((s = -(1 / 4) ∧ H ≠ row X (rk (palette w.1.col) a)) ∨ s = 1 / 4))) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  have hb' : (plc r α c t l').1 = b' := by rw [en]
  have tm := SevenLastMono.team_in D z (by rw [hb', offs_base D.b0'])
  have oi : Own b' (plc r α c t i).1 := by rw [D.column t hi]; exact ho
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, hH⟩
    obtain ⟨β, p, hp, hne⟩ := hH.2.2
    have h1 := (hH.2.1 β p hp).1.1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (offs_inj D.b0 ((le_antisymm z h1).trans (offs_base D.b0).symm))
    · exact hne hb'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | h | ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, -⟩
  · exact .inl h
  · exact callBelow_look tm D.even hi'.foll hT h (D.lead' t) en oi
  · exfalso
    obtain rfl : β = b' := own_unique hp.1 (D.lead' t).1 (tm.onCol hi'.foll) hoβ oi
    rcases D.third hp with ⟨h, -⟩ | ⟨-, rfl⟩
    · exact D.ne h.symm
    · exact SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) hoβ hi'.foll k1 k2 ((congrArg Prod.fst hs).symm.trans hb')

/-- A follower of the half of `l` is closer to the base of `l` than one of the half of `l'`. -/
theorem callBelow_closer (D : Duo r α c e b b' l l') (hi : Fo r α c i) (oi : Own b' (plc r α c 0 i).1) (hk : Fo r α c k) (ok : Own b (plc r α c 0 k).1) :
    |(plc r α c 0 k).1 - b| < |(plc r α c 0 i).1 - b| := by
  obtain ⟨i1, i2⟩ := between D hi
  obtain ⟨k1, k2⟩ := between D hk
  have k0 : (plc r α c 0 k).1 ≠ 0 := fun h => own_not D hk ok (by unfold Own; rw [h, zero_mul])
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have n5 : (5 : ℝ) ≤ w.1.n := by exact_mod_cast D.n5
  have pos : 0 < half w.1.n := by rw [hh]; linarith
  unfold Own at oi ok
  rcases ends_of D with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at oi <;> rw [h1] at ok ⊢
  · have a1 : (plc r α c 0 i).1 ≤ 0 := by by_contra h; nlinarith [mul_pos (not_le.1 h) pos]
    have a2 : 0 < (plc r α c 0 k).1 := lt_of_le_of_ne (nonneg_of_mul_nonneg_left ok pos) k0.symm
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have a1 : 0 ≤ (plc r α c 0 i).1 := nonneg_of_mul_nonneg_left oi pos
    have a2 : (plc r α c 0 k).1 < 0 := lt_of_le_of_ne (by by_contra h; nlinarith [mul_pos (not_le.1 h) pos]) k0
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- Which leader a follower `i` of the half of `l'` calls: `l'` from below its row, `l` from above. -/
theorem callBelow_side (D : Duo r α c e b b' l l') (hi : Fo r α c i) (oi : Own b' (plc r α c 0 i).1) (hp : Leads (plc r α c t) β p) {v : ℝ} (h : Towards (plc r α c t) β i v) :
    (v < 0 ∧ β = b' ∧ p = l') ∨ (0 < v ∧ β = b ∧ p = l) := by
  unfold Towards at h
  rw [D.column t hi] at h
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr ⟨(h.resolve_left fun k => own_not D hi k.2 oi).1, rfl, rfl⟩
  · exact .inl ⟨(h.resolve_right fun k => k.2 oi).1, rfl, rfl⟩

/-! ## 2. Followers that stay at `H` or higher until `l'` leaves -/

/-- Place and target of `g` are at `H` or higher. -/
def CallBelowHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop := H ≤ (plc r α c t g).2 ∧ H ≤ (tgt r α c t g).2

/-- Place and target of `g` are in the band from `H` to `H + 1/4`. -/
def CallBelowBand (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop :=
  CallBelowHigh r α c H g t ∧ (plc r α c t g).2 ≤ H + 1 / 4 ∧ (tgt r α c t g).2 ≤ H + 1 / 4

/-- **One event, `l'` at its end: `g` stays at `H` or higher**, if some follower `k` of the half of `l` has the colour of `l`. -/
theorem callBelow_high_next (S : CallBelowHigh r α c H g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (en : plc r α c t l' = (b', H)) (hg : Fo r α c g) (og : Own b' (plc r α c 0 g).1)
    (hk : Fo r α c k) (ok : Own b (plc r α c 0 k).1) (kl : w.1.col k = w.1.col l) : CallBelowHigh r α c H g (t + 1) := by
  have D := O.duo
  obtain ⟨p1, p2⟩ := S
  rcases D.one t g with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · refine ⟨?_, by rw [e2]; exact p2⟩
    rw [e1]; exact callOpen_ge p1 p2 c0 c1
  refine ⟨by rw [e1]; exact p1, ?_⟩
  rcases callBelow_foll O ht en hg og hl with h | ⟨a, X, V, γ, s, c0, c1, hz, hs⟩
  · rw [h]; exact p1
  have R : H ≤ row X (rk (palette w.1.col) a) := by
    by_contra lt
    have lt := not_le.1 lt
    obtain ⟨β, p, hp, pa, hT, cl⟩ := V.own.2 (ne_of_gt (by linarith))
    rcases callBelow_side D hg og hp hT with ⟨v, -⟩ | ⟨-, rfl, rfl⟩
    · linarith
    · have kg : k ≠ g := by rintro rfl; exact own_not D hk ok og
      have h1 := cl k kg (D.inner t hk).foll (kl.trans pa)
      rw [D.column t hg, D.column t hk] at h1
      exact absurd (callBelow_closer D hg og hk ok) (not_lt.2 h1)
  rw [hz]
  refine callOpen_ge p1 ?_ c0 c1
  rcases hs with rfl | ⟨lat, ⟨rfl, ne⟩ | rfl⟩
  · linarith
  · have := (callBelow_lattice lat R).resolve_left ne
    linarith
  · linarith

/-- **One look of `g` beside a second follower `u` of the half of `l'`, both in the band**: the new target of `g` is in the band. -/
theorem callBelow_band_look (S : CallBelowBand r α c H g t) (S' : CallBelowBand r α c H u t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (en : plc r α c t l' = (b', H)) (hg : Fo r α c g)
    (og : Own b' (plc r α c 0 g).1) (hu : Fo r α c u) (ou : Own b' (plc r α c 0 u).1) (ne : g ≠ u) (hl : r.Looks t g) : H ≤ (tgt r α c (t + 1) g).2 ∧ (tgt r α c (t + 1) g).2 ≤ H + 1 / 4 := by
  have D := O.duo
  obtain ⟨⟨p1, -⟩, p2, -⟩ := S
  obtain ⟨⟨q1, -⟩, q2, -⟩ := S'
  rcases callBelow_foll O ht en hg og hl with h | ⟨a, X, V, γ, s, c0, c1, hz, hs⟩
  · rw [h]; exact ⟨p1, p2⟩
  obtain ⟨g1, g2⟩ := V.own
  obtain ⟨u1, u2⟩ := V.others u ne.symm (D.inner t hu).foll
  unfold gap rowOf at u1 u2
  -- the guess is the colour of `u`
  obtain rfl : a = w.1.col u := rk_close V.mem (mem_palette w.1.col u) (by
    obtain ⟨a1, a2⟩ := abs_le.1 g1
    obtain ⟨a3, a4⟩ := abs_le.1 u1
    unfold row at a1 a2 a3 a4
    rw [abs_lt]; constructor <;> linarith)
  -- `g` and `u` are not both off the row on the same side
  have two : ∀ {β β' p p'}, Leads (plc r α c t) β p → β = β' → |(plc r α c t g).1 - β| ≤ |(plc r α c t u).1 - β| → |(plc r α c t u).1 - β'| ≤ |(plc r α c t g).1 - β'| → p = p' → False :=
    fun {β β' p p'} hp eq h1 h2 _ => by
      subst eq
      rw [D.column t hg, D.column t hu] at h1 h2
      exact apart D hg hu ne ((D.third hp).imp And.left And.left) (le_antisymm h1 h2)
  have R : H ≤ row X (rk (palette w.1.col) (w.1.col u)) := by
    by_contra lt
    have lt := not_le.1 lt
    obtain ⟨β, p, hp, -, hT, cl⟩ := g2 (ne_of_gt (by linarith))
    obtain ⟨β', p', hp', -, hT', -, cl'⟩ := u2 (ne_of_gt (by linarith))
    rcases callBelow_side D hg og hp hT with ⟨v, -⟩ | ⟨-, k1, k2⟩
    · linarith
    rcases callBelow_side D hu ou hp' hT' with ⟨v, -⟩ | ⟨-, k3, k4⟩
    · linarith
    exact two hp (k1.trans k3.symm) (cl u ne.symm (D.inner t hu).foll rfl) (cl' rfl) (k2.trans k4.symm)
  have R' : row X (rk (palette w.1.col) (w.1.col u)) ≤ H + 1 / 4 := by
    by_contra lt
    have lt := not_le.1 lt
    obtain ⟨β, p, hp, -, hT, cl⟩ := g2 (ne_of_lt (by linarith))
    obtain ⟨β', p', hp', -, hT', -, cl'⟩ := u2 (ne_of_lt (by linarith))
    rcases callBelow_side D hg og hp hT with ⟨-, k1, k2⟩ | ⟨v, -⟩
    swap
    · linarith
    rcases callBelow_side D hu ou hp' hT' with ⟨-, k3, k4⟩ | ⟨v, -⟩
    swap
    · linarith
    exact two hp (k1.trans k3.symm) (cl u ne.symm (D.inner t hu).foll rfl) (cl' rfl) (k2.trans k4.symm)
  have key : H ≤ row X (rk (palette w.1.col) (w.1.col u)) + s ∧ row X (rk (palette w.1.col) (w.1.col u)) + s ≤ H + 1 / 4 := by
    rcases hs with rfl | ⟨lat, hs⟩
    · constructor <;> linarith
    have eq := (callBelow_lattice lat R).resolve_right fun h => by linarith
    rcases hs with ⟨-, h⟩ | rfl
    · exact absurd eq h
    · constructor <;> linarith
  rw [hz]
  refine ⟨callOpen_ge p1 key.1 c0 c1, ?_⟩
  have := callOpen_ge (neg_le_neg p2) (neg_le_neg key.2) c0 c1
  linarith

/-- **One event, `l'` at its end: `g` stays in the band**, beside `u`. -/
theorem callBelow_band_next (S : CallBelowBand r α c H g t) (S' : CallBelowBand r α c H u t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (en : plc r α c t l' = (b', H)) (hg : Fo r α c g)
    (og : Own b' (plc r α c 0 g).1) (hu : Fo r α c u) (ou : Own b' (plc r α c 0 u).1) (ne : g ≠ u) : CallBelowBand r α c H g (t + 1) := by
  rcases O.duo.one t g with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · obtain ⟨⟨p1, p2⟩, p3, p4⟩ := S
    refine ⟨⟨?_, by rw [e2]; exact p2⟩, ?_, by rw [e2]; exact p4⟩
    · rw [e1]; exact callOpen_ge p1 p2 c0 c1
    · rw [e1]
      have := callOpen_ge (neg_le_neg p3) (neg_le_neg p4) c0 c1
      show (plc r α c t g).2 + γ * ((tgt r α c t g).2 - (plc r α c t g).2) ≤ _
      linarith
  · obtain ⟨k1, k2⟩ := callBelow_band_look S S' O ht en hg og hu ou ne hl
    exact ⟨⟨by rw [e1]; exact S.1.1, k1⟩, by rw [e1]; exact S.2.1, k2⟩

/-! ## 3. After `l'` has left -/

/-- **`l'` is outside and not above `H`, place and target, and one follower `g` is at `H` or higher, place and target.**  Nothing is asked of the other robots. -/
structure CallBelowOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (l' g : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1
  low : (plc r α c t l').2 ≤ H ∧ (tgt r α c t l').2 ≤ H
  high : CallBelowHigh r α c H g t

/-- It is no homecoming: on the height of `g` the home line of `l'` is above `H`. -/
theorem CallBelowOut.no_home (S : CallBelowOut r α c b' H l' g t) (D : Duo r α c e b b' l l') (hg : Fo r α c g) : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, hf, hl, -⟩
  have h1 := hf g (D.inner t hg)
  have h2 := (hl b' l' (D.lead' t)).2
  have h3 := S.out.1
  have h4 := S.low.1
  have h5 := S.high.1
  linarith

/-- A follower that looks stays. -/
theorem CallBelowOut.still (S : CallBelowOut r α c b' H l' g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : Fo r α c i) (hl : r.Looks t i) : tgt r α c (t + 1) i = plc r α c t i :=
  SevenLastInsideOld.out_still O ht (O.duo.inner t hi) (O.duo.look hl).2.2 (O.duo.lead' t) S.out.1

/-- **One event keeps it.** -/
theorem CallBelowOut.next (S : CallBelowOut r α c b' H l' g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) : CallBelowOut r α c b' H l' g (t + 1) := by
  have D := O.duo
  obtain ⟨i1, i2⟩ := S.out
  obtain ⟨j1, j2⟩ := S.low
  obtain ⟨p1, p2⟩ := S.high
  have hi : CallBelowHigh r α c H g (t + 1) := by
    rcases D.one t g with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, by rw [e2]; exact p2⟩
      rw [e1]; exact callOpen_ge p1 p2 c0 c1
    · exact ⟨by rw [e1]; exact p1, by rw [S.still O ht hg hl]; exact p1⟩
  rcases D.one t l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · refine ⟨⟨?_, by rw [e2]; exact i2⟩, ⟨?_, by rw [e2]; exact j2⟩, hi⟩
    · rw [e1]; show 0 < offs b' (_ + γ * (_ - _))
      rw [offs_mix D.b0']; exact callOpen_gt i1 i2 c0 c1
    · rw [e1]
      have := callOpen_ge (neg_le_neg j1) (neg_le_neg j2) c0 c1
      show (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) ≤ _
      linarith
  · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨S.no_home D hg, SevenMixed.out_not_snd (D.lead' t) i1 D.b0' l'⟩
    exact ⟨⟨by rw [e1]; exact i1, (lt_min (by norm_num) i1).trans_le m1⟩, ⟨by rw [e1]; exact j1, m2.trans j1⟩, hi⟩

/-- **From such a state the start is over in time.** -/
theorem CallBelowOut.ends (S : CallBelowOut r α c b' H l' g s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hg : Fo r α c g) (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  have s1 := E.1
  have run : ∀ τ, s ≤ τ → τ ≤ T → CallBelowOut r α c b' H l' g τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) hg
  have rest := rest_from D E (v := T) fun τ a1 a2 hl => (run τ a1 a2.le).still O a2.le hg hl
  have con := const_from D (u := u) (v := T) fun τ a1 a2 => rest τ (hu.trans a1) a2
  exact SevenLastHomeAlone.blind_over (g := g) (y := (plc r α c u g).2) O hB hN hJ hg (fun τ a1 a2 => (run τ (by omega) a2).no_home D hg)
    (fun τ a1 a2 _ => SevenMixed.out_not_snd (D.lead' τ) (run τ (by omega) a2).out.1 D.b0' l') (fun τ a1 a2 => by rw [rest τ (hu.trans a1) a2, con τ a1 a2]; exact ⟨rfl, rfl⟩) hE

/-- **`l'` at its end with its target outside, and a condition `K` on one state that lasts while `l'` is at its end and keeps `g` at `H` or higher**: the start is over in time. -/
theorem callBelow_leaves {K : ℕ → Prop} (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hg : Fo r α c g) (en : plc r α c s l' = (b', H)) (z : 0 < offs b' (tgt r α c s l').1) (K0 : K s)
    (next : ∀ τ ≤ T, plc r α c τ l' = (b', H) → K τ → K (τ + 1)) (high : ∀ τ, K τ → CallBelowHigh r α c H g τ) (hE : r.EpochsBetween (1 + (1 + (J + (N + 2 + 1) + 1))) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, -⟩ := look_first D E l'
  have zH := end_level O (E.1.trans (hu.trans uT)) en z
  have run : ∀ τ, s ≤ τ → τ ≤ v → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = tgt r α c s l' ∧ K τ) ∨ CallBelowOut r α c b' H l' g τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inl ⟨en, rfl, K0⟩
    | succ τ hτ ih =>
      intro hv
      have tT : τ ≤ T := by omega
      rcases ih (by omega) with ⟨i1, i2, i3⟩ | i
      swap
      · exact .inr (i.next O tT hg)
      have K1 := next τ tT i1 i3
      rcases D.one τ l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨-, e0, -, -⟩
      · rcases c0.eq_or_lt with rfl | c0
        · exact .inl ⟨by rw [e1, SevenRowGroups.part_zero, i1], e2.trans i2, K1⟩
        · right
          have h2 : (plc r α c (τ + 1) l').2 = H := by
            rw [e1]; show (plc r α c τ l').2 + γ * ((tgt r α c τ l').2 - (plc r α c τ l').2) = H
            rw [i1, i2, zH]; ring
          refine ⟨⟨?_, by rw [e2, i2]; exact z⟩, ⟨h2.le, by rw [e2, i2, zH]⟩, high _ K1⟩
          rw [e1]; show 0 < offs b' (_ + γ * (_ - _))
          rw [offs_mix D.b0', i1, i2, offs_base D.b0', sub_zero, zero_add]
          exact mul_pos c0 z
      · exfalso
        rw [i1, i2] at e0
        rw [e0, offs_base D.b0'] at z
        exact lt_irrefl _ z
  rcases run v v1 le_rfl with ⟨h, -⟩ | h
  · rw [← v3, h, offs_base D.b0'] at z
    exact lt_irrefl _ z
  · exact h.ends O hB hN hJ hg (epochs_earlier (by omega) hE)

/-! ## 4. The states that are taken out -/

/-- **What is taken out of `CallOpenLeft`, for a leader `l'` with its target outside.**  Followers may be pending, with any old targets; the leaders may be `Apart` or not.  Either
* a follower of the half of `l'` is at `H` or higher, place and target, and a follower of the half of `l` has the colour of `l`; or
* two followers of the half of `l'` are between `H` and `H + 1/4`, place and target. -/
structure CallBelowShut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  out : 0 < offs b' (tgt r α c t l').1
  kind : (∃ g k, (Fo r α c g ∧ Own b' (plc r α c 0 g).1 ∧ CallBelowHigh r α c H g t) ∧ Fo r α c k ∧ Own b (plc r α c 0 k).1 ∧ w.1.col k = w.1.col l) ∨
    ∃ g u, g ≠ u ∧ (Fo r α c g ∧ Own b' (plc r α c 0 g).1 ∧ CallBelowBand r α c H g t) ∧ Fo r α c u ∧ Own b' (plc r α c 0 u).1 ∧ CallBelowBand r α c H u t

/-- **From these states the start is over in time**, if `l'` is exactly at its end.  `StuckOld` is not needed. -/
theorem CallBelowShut.ends (S : CallBelowShut r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (en : plc r α c s l' = (b', H)) (hE : r.EpochsBetween (1 + (1 + (J + (N + 2 + 1) + 1))) s T) : False := by
  rcases S.kind with ⟨g, k, ⟨hg, og, G⟩, hk, ok, kl⟩ | ⟨g, u, ne, ⟨hg, og, G⟩, hu, ou, U⟩
  · exact callBelow_leaves (K := CallBelowHigh r α c H g) O hB hN hJ hg en S.out G (fun τ a h K => callBelow_high_next K O a h hg og hk ok kl) (fun _ h => h) hE
  · exact callBelow_leaves (K := fun τ => CallBelowBand r α c H g τ ∧ CallBelowBand r α c H u τ) O hB hN hJ hg en S.out ⟨G, U⟩
      (fun τ a h K => ⟨callBelow_band_next K.1 K.2 O a h hg og hu ou ne, callBelow_band_next K.2 K.1 O a h hu ou hg og ne.symm⟩) (fun _ h => h.1.1) hE

/-- The epochs that suffice. -/
def callBelowEpochs (J N S m : ℕ) : ℕ := callOpenEpochs J N S m + (1 + (1 + (J + (N + 2 + 1) + 1)))

/-! ## 5. The residual -/

/-- **What is left of `CallOpenLeft`**: neither leader is `CallBelowShut`. -/
structure CallBelowLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  left : CallOpenLeft r α c b b' l l' H t
  not_right : ¬ CallBelowShut r α c b b' l l' H t
  not_left : ¬ CallBelowShut r α c b' b l' l H t

theorem CallBelowLeft.symm (h : CallBelowLeft r α c b b' l l' H t) : CallBelowLeft r α c b' b l' l H t := ⟨h.left.symm, h.not_left, h.not_right⟩

/-- **From every `StuckOld` the start is over in time, or the state itself is `CallBelowLeft`.** -/
theorem callBelowLeft_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H t)
    (hE : r.EpochsBetween (callBelowEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) t T) : CallBelowLeft r α c b b' l l' H t :=
  ⟨callOpenLeft_of O n8 hB hN hJ h (epochs_fewer hE (Nat.le_add_right _ _)), fun S => S.ends O hB hN hJ h.home.2 (epochs_fewer hE (Nat.le_add_left _ _)),
    fun S => S.ends O.symm hB.symm hN hJ h.home.1 (epochs_fewer hE (Nat.le_add_left _ _))⟩

/-- **The residual with the target of `l'` outside, spelt out**: it is `CallReady`, and the target is level;
* some follower has an old target;
* of any two followers of the half of `l'` on `H`, one aims below `H` or above `H + 1/4`;
* if a follower of the half of `l` has the colour of `l`, every follower of the half of `l'` on `H` aims below `H`. -/
theorem CallBelowLeft.outside (h : CallBelowLeft r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (z : 0 < offs b' (tgt r α c t l').1) :
    (CallReady r α c b b' l l' H t ∧ (tgt r α c t l').2 = H) ∧ (∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f) ∧
      (∀ g u, g ≠ u → (Fo r α c g ∧ Own b' (plc r α c 0 g).1 ∧ (plc r α c t g).2 = H) → (Fo r α c u ∧ Own b' (plc r α c 0 u).1 ∧ (plc r α c t u).2 = H) →
        ((tgt r α c t g).2 < H ∨ H + 1 / 4 < (tgt r α c t g).2) ∨ (tgt r α c t u).2 < H ∨ H + 1 / 4 < (tgt r α c t u).2) ∧
      ((∃ k, Fo r α c k ∧ Own b (plc r α c 0 k).1 ∧ w.1.col k = w.1.col l) → ∀ g, Fo r α c g → Own b' (plc r α c 0 g).1 → (plc r α c t g).2 = H → (tgt r α c t g).2 < H) := by
  have D := O.duo
  have hz : tgt r α c t l' ≠ (b', H) := fun k => by
    rw [k, offs_base D.b0'] at z
    exact lt_irrefl _ z
  refine ⟨⟨(h.left.ready O n8 ht hz).1, end_level O ht h.left.left.stuck.home.2 z⟩, ?_, fun g u ne ⟨hg, og, gH⟩ ⟨hu, ou, uH⟩ => ?_, fun ⟨k, hk, ok, kl⟩ g hg og gH => ?_⟩
  · by_contra no
    push Not at no
    exact h.left.not_right ⟨no, z⟩
  · by_contra no
    push Not at no
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := no
    exact h.not_right ⟨z, .inr ⟨g, u, ne, ⟨hg, og, ⟨gH.ge, a1⟩, by linarith, a2⟩, hu, ou, ⟨uH.ge, a3⟩, by linarith, a4⟩⟩
  · by_contra no
    exact h.not_right ⟨z, .inl ⟨g, k, ⟨hg, og, gH.ge, not_lt.1 no⟩, hk, ok, kl⟩⟩

/-- **The residual for case B**: `HomeCallOpen` of 8079, and every `StuckOld` up to `T₁` is `CallBelowLeft`. -/
structure HomeCallBelow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ : ℕ) : Prop where
  before : HomeCallOpen r α c b b' l l' t T₁
  left : ∀ σ ≤ T₁, ∀ H, StuckOld r α c b b' l l' H σ → CallBelowLeft r α c b b' l l' H σ

/-- **Case B, both leaders home at a first last step, a target off its base column: over in time, or `HomeCallBelow`** for one of the two leaders. -/
theorem over_or_homeCallBelow (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (callBelowEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCallBelow r α c b b' l l' t T₁ ∨ HomeCallBelow r α c b' b l' l t T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeCallOpen D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun σ hσ H k => callBelowLeft_of O n8 hB hN hJ k (epochs_earlier hσ hE₂)⟩)
  · exact .inr (.inr ⟨h, fun σ hσ H k => callBelowLeft_of O.symm n8 hB.symm hN hJ k (epochs_earlier hσ hE₂)⟩)

end time

end SevenLastHomeOutCallBelow

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
