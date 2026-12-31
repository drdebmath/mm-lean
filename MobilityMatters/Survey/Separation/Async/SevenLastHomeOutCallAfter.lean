module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutStateStuck

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: what follows `CallReady` when only `l'` has an old target

Hub task 8041, after 8021 (`SevenLastHomeOutStateStuck.lean`), 7932 (`SevenLastHomeOutStuckLast.lean`) and 7904 (`SevenLastHomeOutSoon.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on item (1) of the task, what follows `CallReady`: if no follower has an old target, and two more conditions on the state hold
(`CallAfterSole`), the start is over in time.  The other `CallReady` states stay open, and so do the items (2) and (3) of the task.

`StuckOld` (7904) is the state in which a leader looks and reads a service on `H` while some robot has an *old target*, that is a target from an earlier look that is not its place: both leaders are exactly at their ends `(b, H)`, `(b', H)`, and every follower is on `H` or on its own row
under `H`.  A robot is *pending* if it has an old target.  `CallReady` (7932): `StuckOld` with `l'` pending and a follower of the half of `l` on `H`; by 8021 a `StuckOld` with `l'` pending is always `CallReady`.  A place is `Below` if it is on the base column of `l'` under `H`, or outside and not above the home line, so at most `1/10` above `H`.

## Results

1. **`callAfter_ends`: from a `StuckOld` that is `CallAfterSole` the start is over within `goneEpochs J N` epochs.**  `CallAfterSole` is a condition on the state at one time: `l'` is pending; no follower is; a follower of the half of `l'` is on `H`; and either some follower is on its row, or, for every robot `i`,
   two followers of different colours are left besides `i` and the closest follower `q` of the half of `l` (`CallAfterHues`).
2. **`callAfterLeft_of`: a smaller residual.**  `CallAfterLeft` is `StuckOld` without the states that are `CallAfterSole` for `l'` or for `l`.  It is contained in `StuckOld` (field `stuck`); in an open run with `goneEpochs J N` epochs to come every `StuckOld` is `CallAfterLeft`, at the same time and height; and
   what is taken out is settled: there the start is over.  **`over_or_homeCallAfter`** is the reduction of case B to this residual.
3. **`callAfter_reached`: the run of `callReady_reached` followed to its end, and strictness.**  Eight robots, two colours, every `0 < δ ≤ 1/2`: an admitted run from idle robots in a frame reaches a `StuckOld` that is `CallReady` and not `CallAfterLeft`, and its start is over later.  This holds for every run
   of `caught_reached`, however the scheduler goes on (`callAfter_run_ends`).
4. **`CallAfterLeft.ready`: the residual with `l'` pending, spelt out.**  It is `CallReady`, and a follower is pending too; or all followers of the half of `l'` are on their rows (also if there is none); or all followers are on `H` and all but `q` and one more have one colour.

## Why

* **Until `l'` leaves its end** it stands where a leader that rests in the service would stand.  So the state in which its old target is replaced by its end is a service in order under `H`, and each event keeps this (`CallAfterServed.next`).  `l'` calls nobody, since a signal is never on its base column (`callAfter_rest`).
  So a follower of its half that is on `H` stays there, and a follower on its row stays there.
* **When `l'` leaves**, it goes `Below` in one step.  If then no follower is on its row, no follower but `q` has been called, as the closest one is called first; so all others rest on `H`.
* **From then on nobody has a view that fits a level** (`CallAfterDark.blind`).  In a service the level is the height of `l'`, and the follower `g` on `H` would be above it.  In a final phase all followers are near their rows under one level; `g` on `H` and another one on its row under `H`, or two colours on `H`, exclude this,
  also if the robot `i` that looks reads its own colour wrongly (`callAfter_shut`).  Then nobody moves off, `l'` stays `Below`, and `blind_over` ends the start.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`); *Low* is `hB : Low r α c B l l'` with `hN : B + 6 * colours + 9 + 2 * (δ / α) ≤ N * (δ / α)` and
`hJ : B + 8 * colours + 10 ≤ J * (δ / α)`; *g* is `hg` (`g` is a follower) and `og` (it is of the half of `l'` at the start); `hE` is `goneEpochs J N` epochs from the time named to `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `callAfter_shut` | `tm : Team`, `hl'` (`l'` leads at `b'`), `home` (it is on its base column), `low` (under `H`), `hg`, `gH` (a follower `g` on `H`), `mk` (a follower on its row; or for every `i` two followers of different colours, not `i`, on `H`) | PROVED: `Shut`, one state |
| `callAfter_serve` | `hC : InOrder`, `hg`, `gH` (the same) | PROVED: `Serve` and `Ord`, not the final phase |
| `callAfter_rest` | `tm : Team`, `hC : InOrder`, `third` (no leaders but `l`, `l'`), `home` (`l'` is at `(b', H)`), `hg`, `gH`, `hf` (`f` is a follower) | PROVED: `f` rests on `H` or on its row, or is of the half of `b` with all closer ones of this half on their rows |
| `callAfter_row` | `hC : InOrder`, `hg`, `gH`, `hk`, `kH` (a follower `k` on its row) | PROVED: `k` rests |
| `CallAfterDark.blind` | `h : CallAfterDark`, Duo, `hg` | PROVED: `Blind` at `t` |
| `CallAfterDark.next` | `h : CallAfterDark`, Open, `ht : t ≤ T`, `hg` | PROVED: the same at `t + 1` |
| `callAfter_ne` | Duo, `hf` (`f` is a follower) | PROVED: `f ≠ l'` |
| **`CallAfterServed.next`** | `h : CallAfterServed`, Duo, *g* | PROVED: at `t + 1` the same, or `CallAfterDark` |
| `CallAfterServed.ends` | `h : CallAfterServed` at `s`, Open, Low, *g*, `hE` from `s` | PROVED: contradiction |
| `CallAfterSole.served` | `S : CallAfterSole`, Open (no `t ≤ T`), `h : StuckOld` | PROVED: `CallAfterServed` at `t` for some `g` as in *g* |
| **`callAfter_ends`** | Open, Low, `h : StuckOld` at `t`, `S : CallAfterSole` at `t`, `hE` from `t` | PROVED: contradiction, so the start is over by `T` |
| `CallAfterLeft.symm` | `h : CallAfterLeft` | PROVED: the same with the two leaders exchanged |
| **`callAfterLeft_of`** | Open, Low, `h : StuckOld` at `t`, `hE` from `t` | PROVED: `CallAfterLeft` at `t` |
| `callAfterFirst_ex` | Duo, `hf`, `of` (a follower of the half of `b`) | PROVED: this half has a closest follower |
| **`CallAfterLeft.ready`** | `h : CallAfterLeft`, Open, `ht : t ≤ T`, `hz` (the target of `l'` is not its end) | PROVED: `CallReady`, and one of the three cases of result 4 |
| **`over_or_homeCallAfter`** | Duo, `n8 : 8 ≤ n`, `hF : IsFrame` at the start, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step in `[s, t)`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (a target is off its base column), `hE₁` (`fullEpochs …` epochs from `t` to `T₁`), `hE₂` (`goneEpochs J N` epochs from `T₁` to `T`) | PROVED: over by `T`, or `HomeCallAfter` up to `T₁` for one of the two leaders |
| `callAfter_first` | `h : Caught` | PROVED: `6` is the closest follower of the right half |
| `callAfter_sole` | `h : Caught` | PROVED: `CallAfterSole` at `σ` with `H = 0` |
| `callAfter_low` | `h : Caught` | PROVED: Low with `B = 1/2` (only `hB`) |
| **`callAfter_run_ends`** | `h : Caught`, `hN : 1/2 + 6 * 2 + 9 + 2 * δ ≤ N * δ`, `hJ : 1/2 + 8 * 2 + 10 ≤ J * δ`, `hE` from `σ` | PROVED: over at some `v ≤ T` |
| **`callAfter_reached`** | `hδ : 0 < δ`, `hδ' : δ ≤ 1/2` | PROVED: the run (`Caught` holds, with `RestRooted` at `0`), `StuckOld` and `CallReady` at `σ`, not `CallAfterLeft`, over at some `v > σ` |
| `CallAfterFirst`, `CallAfterHues`, `CallAfterDark`, `CallAfterServed`, `CallAfterSole`, `CallAfterLeft`, `HomeCallAfter` | | DEFINED |

The table is complete.  No search and no simulation was run for this file; everything above is a proof.

**Not covered here.**

* **`CallReady` with a pending follower**, whether or not the other conditions hold: what follows it is open.
* **`CallReady` with no pending follower, but no follower of the half of `l'` on `H`** (all of them on their rows, or none there): open.  `l` may serve its whole half before `l'` leaves, and then no follower is left on `H`.
* **`CallReady` with no pending follower, all followers on `H`, and one colour for all but `q` and one more**: open.  When `q` has left `H`, one colour may be all that is left there.
* **None of these three is shown to be reached, and none is excluded.**  No admitted run that is never over is given.
* **Item (2)**: a `StuckOld` with a pending follower and both leaders at rest is wholly in `CallAfterLeft`; it is neither excluded nor given by a run, and what follows it is open.
* **Item (3)**: whether `CallReady` occurs at or after a first last step of case B is open.  The run of result 3 starts from rest and is not tied to such a step; it has `n = 8`, two colours and `δ ≤ 1/2`.  So the residual `CallAfterLeft` of a state is shown to be strictly smaller, but not that case B itself gets smaller.
* **`Dip`**: a leader looks below `H` and reads a final phase beside its half that holds `H` with one colour.  Leaders that are `Apart` in a `Level` state.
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

namespace SevenLastHomeOutCallAfter

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn count_exists)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_inj)
open SevenLastFalls (rk_close)
open SevenLastBadInside (Shown)
open SevenLastManyEightRest (Shut Blind foll_le)
open SevenLastHomeOutLess (Fo one_hue)
open SevenLastHomeOutBack (goneEpochs look_out)
open SevenLastHomeOutCalled (Beneath At apart)
open SevenLastHomeOutMeets (Below Mark)
open SevenLastHomeOutSwing (guard_of end_not_below own_not leave)
open SevenLastHomeOutSoon (StuckOld HomeStuck fullEpochs over_or_homeStuck at_next rank_one_le)
open SevenLastHomeOutStuckLast (CallReady stuck_look stuck_symm)
open SevenLastHomeOutStateStuck (Caught begin₀ tint tint_twice tint_card stuck_rest stuck_ready)
open SevenLastHomeOld (five8)
open SevenLastManyRoot (st_ends cells_st)
open SevenLooseRun (Run)

/-! ## 1. One state -/

section static

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' H : ℝ} {l l' f g k : Fin n}

/-- **No level fits** if the leader `l'` is on its base column under `H`, a follower `g` is on `H`, and some follower is on its row under `H`, or for every `i` two followers of different colours other than `i` are on `H`. -/
theorem callAfter_shut (tm : Team x col e) (hl' : Leads x b' l') (home : (x l').1 = b') (low : (x l').2 < H) (hg : Foll n (x g).1) (gH : (x g).2 = H)
    (mk : (∃ k, Foll n (x k).1 ∧ (x k).2 = rowOf col H k) ∨
      ∀ i, ∃ p q, (p ≠ i ∧ q ≠ i) ∧ (Foll n (x p).1 ∧ Foll n (x q).1) ∧ ((x p).2 = H ∧ (x q).2 = H) ∧ col p ≠ col q) : Shut x col := by
  intro i a v Ξ ha hcf h
  rcases id h with hI | hF
  · have top : (x l').2 - v = Ξ := by
      rcases hI.2.2 b' hl'.1 _ (Shown.mem l') hl'.2 with hr | ⟨q', hq', hf, ho, ⟨s, -, -, h1, h2⟩, -⟩
      · exact congrArg Prod.snd hr
      · obtain ⟨j, rfl⟩ := Shown.ex hq'
        have off : (sigOf n (palette col) b' Ξ (((x j).1, (x j).2 - v), a j)).1 ≠ b' := SevenMixed.sig_off hl'.1 (tm.onCol hf) ho hf (rk_pos (ha j)) (rk_le _ _)
        have h1 : (x l').1 - b' = s * ((sigOf n (palette col) b' Ξ (((x j).1, (x j).2 - v), a j)).1 - b') := h1
        have h2 : (x l').2 - v - Ξ = s * ((sigOf n (palette col) b' Ξ (((x j).1, (x j).2 - v), a j)).2 - Ξ) := h2
        rw [home, sub_self] at h1
        rw [(mul_eq_zero.1 h1.symm).resolve_right (sub_ne_zero.2 off), zero_mul] at h2
        linarith
    have := foll_le hg h
    rw [gH] at this; linarith
  have near : ∀ j, Foll n (x j).1 → |(x j).2 - v - (Ξ - ((rk (palette col) (a j) : ℝ) + 1 / 2))| ≤ 1 / 4 := fun j hj => (hF.1 _ (Shown.mem j) hj).1
  have pos : ∀ j, (1 : ℝ) ≤ rk (palette col) (a j) := fun j => by exact_mod_cast rk_pos (ha j)
  rcases mk with ⟨k, hk, kH⟩ | mk
  · have hr : (1 : ℝ) ≤ rk (palette col) (col k) := by exact_mod_cast rk_pos (mem_palette col k)
    obtain ⟨g1, g2⟩ := abs_le.1 (near g hg)
    obtain ⟨k1, k2⟩ := abs_le.1 (near k hk)
    rw [gH] at g1 g2
    rw [kH] at k1 k2
    unfold rowOf row at k1 k2
    have := pos g
    by_cases ki : k = i
    · have one : (x k).2 - v - (Ξ - ((rk (palette col) (a k) : ℝ) + 1 / 2)) ≠ 0 → (x g).2 - v - (Ξ - ((rk (palette col) (a g) : ℝ) + 1 / 2)) ≠ 0 → a g = a k :=
        fun h1 h2 => ((hF.1 _ (Shown.mem k) hk).2 h1).1 _ (Shown.mem g) hg h2
      rw [kH, gH] at one
      unfold rowOf row at one
      rcases Nat.lt_or_ge (rk (palette col) (a k)) (rk (palette col) (a g) + rk (palette col) (col k) + 1) with q | q
      · have q' : (rk (palette col) (a k) : ℝ) + 1 ≤ rk (palette col) (a g) + rk (palette col) (col k) + 1 := by exact_mod_cast q
        have := one (fun h => by linarith) (fun h => by linarith)
        rw [← this] at k1 k2; linarith
      · have q' : (rk (palette col) (a g) : ℝ) + rk (palette col) (col k) + 1 ≤ rk (palette col) (a k) := by exact_mod_cast q
        have := one (fun h => by linarith) (fun h => by linarith)
        rw [← this] at k1 k2; linarith
    · rw [hcf k ki hk] at k1 k2; linarith
  · obtain ⟨p, q, ⟨pi, qi⟩, ⟨hp, hq⟩, ⟨pH, qH⟩, ne⟩ := mk i
    obtain ⟨p1, p2⟩ := abs_le.1 (near p hp)
    obtain ⟨q1, q2⟩ := abs_le.1 (near q hq)
    rw [pH, hcf p pi hp] at p1 p2
    rw [qH, hcf q qi hq] at q1 q2
    exact ne (rk_close (mem_palette col p) (mem_palette col q) (abs_lt.2 ⟨by linarith, by linarith⟩))

/-- Beside a follower on the level an orderly state is a service in order. -/
theorem callAfter_serve (hC : Service.InOrder col x y H) (hg : Foll n (x g).1) (gH : (x g).2 = H) : Serve col x y H ∧ Ord col x y H := by
  rcases hC.1 with h | hF
  · exact h
  exfalso
  have h1 := (abs_le.1 (hF.foll g hg).2.1).2
  have := rowOf_le col H g
  unfold gap at h1
  rw [gH] at h1; linarith

/-- **While `l'` is at its end, it calls nobody**: a follower rests on `H` or on its row, or it is of the half of `l` and all closer followers of this half are on their rows. -/
theorem callAfter_rest (tm : Team x col e) (hC : Service.InOrder col x y H) (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (home : x l' = (b', H))
    (hg : Foll n (x g).1) (gH : (x g).2 = H) (hf : Foll n (x f).1) :
    (y f = x f ∧ ((x f).2 = H ∨ (x f).2 = rowOf col H f)) ∨ (Own b (x f).1 ∧ Clear col x b H f) := by
  obtain ⟨S, Od⟩ := callAfter_serve hC hg gH
  rcases (S.foll f hf).2 with h | ⟨-, -, -, β, p, hp, ho, hs, -⟩
  · exact .inl h
  rcases third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr ⟨ho, (Od _ _ hp).1 f hf ho 1 one_pos le_rfl (by rw [onWay_one]; exact hs)⟩
  · exfalso
    rw [home] at hs
    exact SevenMixed.sig_off hp.1 (tm.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _) (congrArg Prod.fst hs).symm

/-- A follower on its row rests there. -/
theorem callAfter_row (hC : Service.InOrder col x y H) (hg : Foll n (x g).1) (gH : (x g).2 = H) (hk : Foll n (x k).1) (kH : (x k).2 = rowOf col H k) : y k = x k := by
  obtain ⟨S, -⟩ := callAfter_serve hC hg gH
  obtain ⟨h1, ⟨h, -⟩ | ⟨h2, h3, -⟩⟩ := S.foll k hk
  · exact h
  · exact Prod.ext h1 (le_antisymm h3 (kH.trans_le h2))

/-- `q` is the closest follower of the half of the base `b`. -/
def CallAfterFirst (x : Fin n → ℝ × ℝ) (b : ℝ) (q : Fin n) : Prop :=
  (Inner n (x q).1 ∧ Own b (x q).1) ∧ ∀ f, Inner n (x f).1 → Own b (x f).1 → f ≠ q → |(x q).1 - b| < |(x f).1 - b|

end static

/-! ## 2. The run up to the first move of `l'`, and after it -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g : Fin w.1.n}
  {s t τ T T₁ N J : ℕ} {H B : ℝ}

/-- **Two colours are left** beside the closest follower `q` of the half of `b`: for every `i` there are two followers of different colours other than `q` and `i`. -/
def CallAfterHues (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) : Prop :=
  ∃ q, CallAfterFirst (plc r α c 0) b q ∧ ∀ i, ∃ x y, (x ≠ i ∧ y ≠ i) ∧ (x ≠ q ∧ y ≠ q) ∧ (Fo r α c x ∧ Fo r α c y) ∧ w.1.col x ≠ w.1.col y

/-- **After the first move of `l'`**: its place and its target are `Below` its home line; `g` rests on `H`; a follower rests on its row, or for every `i` two followers of different colours other than `i` rest on `H`. -/
structure CallAfterDark (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop where
  low : Below b' H (plc r α c t l') ∧ Below b' H (tgt r α c t l')
  top : At r α c H t g
  mark : (∃ k, Fo r α c k ∧ At r α c (rowOf w.1.col H k) t k) ∨
    ∀ i, ∃ x y, (x ≠ i ∧ y ≠ i) ∧ (Fo r α c x ∧ Fo r α c y) ∧ (At r α c H t x ∧ At r α c H t y) ∧ w.1.col x ≠ w.1.col y

/-- **Then nobody has a view that fits a level.** -/
theorem CallAfterDark.blind (h : CallAfterDark r α c b' l' H g t) (D : Duo r α c e b b' l l') (hg : Fo r α c g) : Blind r α c t := by
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl ⟨b, l, D.lead t, z⟩
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl ⟨b', l', D.lead' t, z'⟩
  have o := le_antisymm z' h.low.1.1
  refine .inr (callAfter_shut (SevenLastMono.team_in D z z') (D.lead' t) (offs_inj D.b0' (o.trans (offs_base D.b0').symm)) (h.low.1.lt o) (D.inner t hg).foll h.top.1 ?_)
  refine h.mark.imp (fun ⟨k, hk, a⟩ => ⟨k, (D.inner t hk).foll, a.1⟩) fun h i => ?_
  obtain ⟨x, y, h1, h2, h3, h4⟩ := h i
  exact ⟨x, y, h1, ⟨(D.inner t h2.1).foll, (D.inner t h2.2).foll⟩, ⟨h3.1.1, h3.2.1⟩, h4⟩

/-- **It stays so.** -/
theorem CallAfterDark.next (h : CallAfterDark r α c b' l' H g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) : CallAfterDark r α c b' l' H g (t + 1) := by
  have D := O.duo
  have bl := h.blind D hg
  have hH := h.low.1.no_home D hg h.top.1
  have at' : ∀ {Z k}, Fo r α c k → At r α c Z t k → At r α c Z (t + 1) k := fun hk a => at_next D a fun hl => (bl.stay O ht hH (D.inner t hk)).trans (D.look hl).1
  refine ⟨?_, at' hg h.top, h.mark.imp (fun ⟨k, hk, a⟩ => ⟨k, hk, at' hk a⟩) fun h i => ?_⟩
  · obtain ⟨i1, i2⟩ := h.low
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨i1.mix D.b0' i2 b0 b1, i2⟩
    · rw [e1]
      refine ⟨i1, ?_⟩
      rcases look_out O ht hl hH (bl.not_snd D l') hg h.top.1 i1.1 i1.beneath.2 with k | ⟨k1, k2, k3⟩
      · exact .of_past k
      · rcases i1.1.eq_or_lt with z | z
        · have := i1.lt z.symm
          refine ⟨by rw [k1]; exact i1.1, .inl ?_⟩
          rw [k1, ← z, min_eq_right (by norm_num)]; linarith
        · rw [k3 z]; exact i1
  · obtain ⟨x, y, h1, h2, h3, h4⟩ := h i
    exact ⟨x, y, h1, h2, ⟨at' h2.1 h3.1, at' h2.2 h3.2⟩, h4⟩

/-- **Before the first move of `l'`**: it is at its end with its target `Below`; with this target replaced by the end the state is in order under `H`; `g` is on `H`; and a follower is on its row, or two colours are left. -/
structure CallAfterServed (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop where
  home : plc r α c t l' = (b', H)
  aim : Below b' H (tgt r α c t l')
  team : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', H)) H
  top : (plc r α c t g).2 = H
  mark : (∃ k, Fo r α c k ∧ (plc r α c t k).2 = rowOf w.1.col H k) ∨ CallAfterHues r α c b

/-- A follower is not a leader. -/
theorem callAfter_ne (D : Duo r α c e b b' l l') {f : Fin w.1.n} (hf : Fo r α c f) : f ≠ l' := by
  rintro rfl
  exact hf b' (D.lead' 0).1 (D.lead' 0).2

/-- **One event**: the service goes on, or `l'` has left its end and `CallAfterDark` holds. -/
theorem CallAfterServed.next (h : CallAfterServed r α c e b b' l' H g t) (D : Duo r α c e b b' l l') (hg : Fo r α c g) (og : Own b' (plc r α c 0 g).1) :
    CallAfterServed r α c e b b' l' H g (t + 1) ∨ CallAfterDark r α c b' l' H g (t + 1) := by
  have fol : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  have upd : ∀ {f}, Fo r α c f → Function.update (tgt r α c t) l' (b', H) f = tgt r α c t f := fun hf => Function.update_of_ne (callAfter_ne D hf) _ _
  have rest : ∀ {f}, Fo r α c f → (tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f)) ∨
      (Own b (plc r α c t f).1 ∧ Clear w.1.col (plc r α c t) b H f) := fun hf => by
    have := callAfter_rest (l := l) h.team h.order (fun β p hp => D.third hp) h.home (fol hg) h.top (fol hf)
    rwa [upd hf] at this
  have gr : tgt r α c t g = plc r α c t g := by
    rcases rest hg with k | ⟨k, -⟩
    · exact k.1
    · exact (own_not D hg (by rw [← D.column t hg]; exact k) og).elim
  have kr : ∀ {k}, Fo r α c k → (plc r α c t k).2 = rowOf w.1.col H k → tgt r α c t k = plc r α c t k := fun hk k2 => by
    rw [← upd hk]; exact callAfter_row h.order (fol hg) h.top (fol hk) k2
  have same : plc r α c (t + 1) = plc r α c t → tgt r α c (t + 1) = tgt r α c t → CallAfterServed r α c e b b' l' H g (t + 1) := fun e1 e2 => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2, by rw [e1]; exact h3, by rw [e1, e2]; exact h4, by rw [e1]; exact h5, by rw [e1]; exact h6⟩
  rcases SevenTrueBreaks.run_sees D.adm D.n5 D.two (D.stay t).framed with ⟨e1, e2⟩ | ⟨i, β, b0, b1, e1, hne, e2⟩ | ⟨i, e0, e1, hne, -⟩
  · exact .inl (same e1 e2)
  · by_cases hi : i = l'
    · subst hi
      rw [h.home] at e1
      rcases leave D.b0' h.aim b0 b1 with k | k
      · refine .inl (same (funext fun j => ?_) e2)
        by_cases hj : j = i
        · rw [hj, e1, k, h.home]
        · exact hne j hj
      right
      have at' : ∀ {f Z}, Fo r α c f → tgt r α c t f = plc r α c t f → (plc r α c t f).2 = Z → At r α c Z (t + 1) f := fun hf k1 k2 => by
        unfold At
        rw [e2, k1, hne _ (callAfter_ne D hf)]; exact ⟨k2, k2⟩
      refine ⟨⟨by rw [e1]; exact k, by rw [e2]; exact h.aim⟩, at' hg gr h.top, ?_⟩
      by_cases hr : ∃ k, Fo r α c k ∧ (plc r α c t k).2 = rowOf w.1.col H k
      · obtain ⟨k, hk, k2⟩ := hr
        exact .inl ⟨k, hk, at' hk (kr hk k2) k2⟩
      obtain ⟨q, ⟨⟨hq, oq⟩, near⟩, hue⟩ := h.mark.resolve_left hr
      have all : ∀ {f}, Fo r α c f → f ≠ q → At r α c H (t + 1) f := fun {f} hf fq => by
        rcases rest hf with ⟨k1, k2 | k2⟩ | ⟨k1, k2⟩
        · exact at' hf k1 k2
        · exact absurd ⟨f, hf, k2⟩ hr
        · refine absurd ⟨q, hq, k2 q (fol hq) (by rw [D.column t hq]; exact oq) ?_⟩ hr
          rw [D.column t hq, D.column t hf]
          exact near f hf (by rw [← D.column t hf]; exact k1) fq
      refine .inr fun i => ?_
      obtain ⟨x, y, k1, k2, k3, k4⟩ := hue i
      exact ⟨x, y, k1, k3, ⟨all k3.1 k2.1, all k3.2 k2.2⟩, k4⟩
    · left
      obtain ⟨tm, od⟩ := Service.inOrder_move h.team h.order b0 b1 (x' := plc r α c (t + 1)) (by rw [Function.update_of_ne hi]; exact e1) hne
      have stays : ∀ {f}, tgt r α c t f = plc r α c t f → plc r α c (t + 1) f = plc r α c t f := fun {f} k => by
        by_cases hf : f = i
        · subst hf; rw [e1, k]; exact mix_self _ _
        · exact hne f hf
      refine ⟨(hne l' (Ne.symm hi)).trans h.home, by rw [e2]; exact h.aim, tm, by rw [e2]; exact od, by rw [stays gr]; exact h.top, h.mark.imp (fun ⟨k, hk, k2⟩ => ⟨k, hk, ?_⟩) id⟩
      rw [stays (kr hk k2)]; exact k2
  · have hi : i ≠ l' := by
      rintro rfl
      have := h.aim
      rw [e0, h.home] at this
      exact end_not_below D.b0' this
    rcases D.one t i with ⟨-, -, -, -, k⟩ | ⟨-, -, -, hT⟩
    · refine .inl (same e1 (funext fun j => ?_))
      by_cases hj : j = i
      · rw [hj]; exact k
      · exact hne j hj
    left
    have od := SevenLastHeld.order_look h.team h.order hT (by rw [Function.update_of_ne hi]; exact e0)
    have eq : Function.update (Function.update (tgt r α c t) l' (b', H)) i (tgt r α c (t + 1) i) = Function.update (tgt r α c (t + 1)) l' (b', H) := funext fun j => by
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, Function.update_of_ne hi]
      · rw [Function.update_of_ne hj]
        by_cases hj' : j = l'
        · subst hj'; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj', Function.update_of_ne hj', hne j hj]
    rw [eq] at od
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨by rw [e1]; exact h1, by rw [hne l' (Ne.symm hi)]; exact h2, by rw [e1]; exact h3, by rw [e1]; exact od, by rw [e1]; exact h5, by rw [e1]; exact h6⟩

/-- **The start is over in time.** -/
theorem CallAfterServed.ends (h : CallAfterServed r α c e b b' l' H g s) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hg : Fo r α c g) (og : Own b' (plc r α c 0 g).1) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  unfold goneEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  have run : ∀ τ, s ≤ τ → τ ≤ T → CallAfterServed r α c e b b' l' H g τ ∨ CallAfterDark r α c b' l' H g τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inl h
    | succ τ hτ ih =>
      intro k
      rcases ih (by omega) with h1 | h1
      · exact h1.next D hg og
      · exact .inr (h1.next O (by omega) hg)
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  have dark : ∀ τ, v ≤ τ → τ ≤ T → CallAfterDark r α c b' l' H g τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro _
      refine (run v v1 (by omega)).resolve_left fun k => ?_
      have h1 := h.aim
      rw [← v3, k.home] at h1
      exact end_not_below D.b0' h1
    | succ τ hτ ih => exact fun k => (ih (by omega)).next O (by omega) hg
  exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) O hB hN hJ hg (fun τ a1 a2 => (dark τ a1 a2).low.1.no_home D hg (dark τ a1 a2).top.1)
    (fun τ a1 a2 _ => ((dark τ a1 a2).blind D hg).not_snd D l') (fun τ a1 a2 => (dark τ a1 a2).top) (epochs_earlier (by omega) hE)

/-! ## 3. The states that are taken out -/

/-- **The only old target is that of `l'`**: no follower has an old target; a follower of the half of `l'` is on `H`; and a follower is on its row under `H`, or two colours are left beside the closest follower of the half of `l`.
That `l` has no old target is not a field: in a `StuckOld` it follows (`stuck_look`). -/
structure CallAfterSole (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  old : tgt r α c t l' ≠ (b', H)
  rest : ∀ f, Fo r α c f → tgt r α c t f = plc r α c t f
  top : ∃ g, Fo r α c g ∧ Own b' (plc r α c 0 g).1 ∧ (plc r α c t g).2 = H
  mark : (∃ k, Fo r α c k ∧ (plc r α c t k).2 = rowOf w.1.col H k) ∨ CallAfterHues r α c b

/-- At a `StuckOld` the state without the old target of `l'` is a service in order under `H`. -/
theorem CallAfterSole.served (S : CallAfterSole r α c b b' l' H t) (O : Opn r α c e b b' l l' T) (h : StuckOld r α c b b' l l' H t) :
    ∃ g, (Fo r α c g ∧ Own b' (plc r α c 0 g).1) ∧ CallAfterServed r α c e b b' l' H g t := by
  have D := O.duo
  obtain ⟨g, hg, og, gH⟩ := S.top
  obtain ⟨-, zl, hS⟩ := stuck_look h D S.old
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨K, K0, G⟩ := guard_of (T := T) O h.firm
  obtain ⟨x, y, M⟩ := G.mark t K0
  refine ⟨g, ⟨hg, og⟩, h.home.2, (h.lead'.resolve_left S.old).1.1, tm, ?_, gH, S.mark⟩
  have eq : Function.update (tgt r α c t) l' (b', H) = plc r α c t := funext fun j => by
    by_cases h' : j = l'
    · subst h'; rw [Function.update_self, h.home.2]
    rw [Function.update_of_ne h']
    by_cases h1 : j = l
    · subst h1; rw [zl, h.home.1]
    refine S.rest j fun β hβ hw => ?_
    rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, k⟩ | ⟨-, k⟩
    exacts [h1 k, h' k]
  rw [eq]
  have hp := D.lead t
  obtain ⟨a, ha, -, Z, hI | hF⟩ := hS
  swap
  · exfalso
    have near : ∀ {j}, Fo r α c j → |gap w.1.col (plc r α c t) Z j| ≤ 1 / 4 := fun {j} hj => by
      have h1 := SevenSeenInside.final_near hF (D.inner t hj) fun h' => D.inner t hj b hp.1 (h' ▸ hp.2)
      rwa [show SevenSeenInside.lev w.1.col (plc r α c t) j - Z = gap w.1.col (plc r α c t) Z j by unfold SevenSeenInside.lev gap rowOf row; ring] at h1
    exact M.2.2.1 (one_hue (near M.1) (near M.2.1) M.2.2.2)
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) (by rw [h.home.2])).1
  rw [h.home.2] at top
  obtain rfl : H = Z := top
  refine ⟨.inl (SevenSeenService.serve_of tm hp hI), fun β p hp _ _ => ?_⟩
  have e2 : (plc r α c t p).2 = H := by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [h.home.1]
    · rw [h.home.2]
  rw [e2]; exact Service.row_card_le _ _

/-- **What follows `CallReady` when the only old target is that of `l'`: the start is over in time.** -/
theorem callAfter_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H t) (S : CallAfterSole r α c b b' l' H t)
    (hE : r.EpochsBetween (goneEpochs J N) t T) : False := by
  obtain ⟨g, ⟨hg, og⟩, k⟩ := S.served O h
  exact k.ends O hB hN hJ hg og hE

/-! ## 4. The residual -/

/-- **What is left of `StuckOld`**: a `StuckOld` that is `CallAfterSole` for neither leader. -/
structure CallAfterLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  stuck : StuckOld r α c b b' l l' H t
  not_right : ¬ CallAfterSole r α c b b' l' H t
  not_left : ¬ CallAfterSole r α c b' b l H t

theorem CallAfterLeft.symm (h : CallAfterLeft r α c b b' l l' H t) : CallAfterLeft r α c b' b l' l H t := ⟨stuck_symm h.stuck, h.not_left, h.not_right⟩

/-- **From every `StuckOld` the start is over in time, or the state itself is `CallAfterLeft`.** -/
theorem callAfterLeft_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H t) (hE : r.EpochsBetween (goneEpochs J N) t T) : CallAfterLeft r α c b b' l l' H t :=
  ⟨h, fun S => callAfter_ends O hB hN hJ h S hE, fun S => callAfter_ends O.symm hB.symm hN hJ (stuck_symm h) S hE⟩

/-- A half with a follower has a closest one. -/
theorem callAfterFirst_ex (D : Duo r α c e b b' l l') {f : Fin w.1.n} (hf : Fo r α c f) (of : Own b (plc r α c 0 f).1) : ∃ q, CallAfterFirst (plc r α c 0) b q := by
  obtain ⟨q, hq, hmin⟩ := (Finset.univ.filter fun j => Fo r α c j ∧ Own b (plc r α c 0 j).1).exists_min_image (fun j => |(plc r α c 0 j).1 - b|) ⟨f, by simp [hf, of]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq hmin
  exact ⟨q, hq, fun k hk ok kq => lt_of_le_of_ne (hmin k ⟨hk, ok⟩) (apart D hq.1 hk (Ne.symm kq) (.inl rfl))⟩

/-- **The residual with an old target of `l'`, spelt out**: it is `CallReady`; and a follower has an old target too; or all followers of the half of `l'` are on their rows; or all followers are on `H` and, but for the closest follower `q` of the half of `l` and one more follower `i`,
they have one colour. -/
theorem CallAfterLeft.ready (h : CallAfterLeft r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hz : tgt r α c t l' ≠ (b', H)) :
    CallReady r α c b b' l l' H t ∧ ((∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f) ∨ (∀ g, Fo r α c g → Own b' (plc r α c 0 g).1 → (plc r α c t g).2 = rowOf w.1.col H g) ∨
      ((∀ f, Fo r α c f → (plc r α c t f).2 = H) ∧ ∃ q i, CallAfterFirst (plc r α c 0) b q ∧
        ∀ x y, (x ≠ i ∧ y ≠ i) → (x ≠ q ∧ y ≠ q) → (Fo r α c x ∧ Fo r α c y) → w.1.col x = w.1.col y)) := by
  have D := O.duo
  refine ⟨stuck_ready O ht h.stuck hz, ?_⟩
  by_cases h1 : ∃ f, Fo r α c f ∧ tgt r α c t f ≠ plc r α c t f
  · exact .inl h1
  by_cases h2 : ∃ g, Fo r α c g ∧ Own b' (plc r α c 0 g).1 ∧ (plc r α c t g).2 = H
  swap
  · exact .inr (.inl fun g hg og => (h.stuck.rows g hg).resolve_left fun k => h2 ⟨g, hg, og, k⟩)
  have h3 : ¬ ((∃ k, Fo r α c k ∧ (plc r α c t k).2 = rowOf w.1.col H k) ∨ CallAfterHues r α c b) := fun k =>
    h.not_right ⟨hz, fun f hf => not_not.1 fun k' => h1 ⟨f, hf, k'⟩, h2, k⟩
  obtain ⟨f, hf, of, -⟩ := stuck_rest h.stuck D hz
  obtain ⟨q, hq⟩ := callAfterFirst_ex D hf of
  refine .inr (.inr ⟨fun f hf => (h.stuck.rows f hf).resolve_right fun k => h3 (.inl ⟨f, hf, k⟩), q, ?_⟩)
  by_contra no
  refine h3 (.inr ⟨q, hq, fun i => ?_⟩)
  by_contra k
  exact no ⟨i, hq, fun x y a1 a2 a3 => not_not.1 fun ne => k ⟨x, y, a1, a2, a3, ne⟩⟩

/-- **The residual for case B**: `HomeStuck`, and every `StuckOld` up to `T₁` is `CallAfterLeft`. -/
structure HomeCallAfter (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ : ℕ) : Prop where
  stuck : HomeStuck r α c b b' l l' t T₁
  left : ∀ σ ≤ T₁, ∀ H, StuckOld r α c b b' l l' H σ → CallAfterLeft r α c b b' l l' H σ

/-- **Case B, both leaders home at a first last step, a target off its base column: over in time, or `HomeCallAfter`** for one of the two leaders. -/
theorem over_or_homeCallAfter (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁) (hE₂ : r.EpochsBetween (goneEpochs J N) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCallAfter r α c b b' l l' t T₁ ∨ HomeCallAfter r α c b' b l' l t T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have hT := epochs_le hE₂
  rcases over_or_homeStuck D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | h | h
  · exact .inl ⟨v, hv.trans hT, h⟩
  · exact .inr (.inl ⟨h, fun σ hσ H k => callAfterLeft_of O hB hN hJ k (epochs_earlier hσ hE₂)⟩)
  · exact .inr (.inr ⟨h, fun σ hσ H k => callAfterLeft_of O.symm hB.symm hN hJ k (epochs_earlier hσ hE₂)⟩)

end time

/-! ## 5. The run of `callReady_reached` is over in time -/

section run

variable {δ : ℝ} {r : Run five8 tint_twice δ begin₀ (cells_st SevenLastHomeOutStateStuck.ends_high)} {σ T N J : ℕ}

/-- In the run the closest follower of the right half is `6`. -/
theorem callAfter_first (h : Caught r σ) : CallAfterFirst (plc r 1 0 0) (7 / 2) (6 : Fin 8) := by
  have six : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide
  refine ⟨⟨h.foll.2 (by decide), ?_⟩, fun f hf of f6 => ?_⟩
  · rw [h.idle.1]; show (0 : ℝ) ≤ 5 / 2 * (7 / 2); norm_num
  have hf := h.foll.1 hf
  rw [h.idle.1] at of ⊢
  show |(5 / 2 : ℝ) - 7 / 2| < _
  rcases six f hf with rfl | rfl | rfl | rfl | rfl | rfl
  · have of : (0 : ℝ) ≤ -(5 / 2) * (7 / 2) := of; norm_num at of
  · have of : (0 : ℝ) ≤ -(3 / 2) * (7 / 2) := of; norm_num at of
  · have of : (0 : ℝ) ≤ -(1 / 2) * (7 / 2) := of; norm_num at of
  · show _ < |(1 / 2 : ℝ) - 7 / 2|; norm_num [abs_of_neg]
  · show _ < |(3 / 2 : ℝ) - 7 / 2|; norm_num [abs_of_neg]
  · exact absurd rfl f6

/-- **The state of `callReady_reached` is one of those that are taken out.** -/
theorem callAfter_sole (h : Caught r σ) : CallAfterSole r 1 0 (7 / 2) (-(7 / 2)) 0 0 σ := by
  have hue : ∀ i : Fin 8, ∃ x y : Fin 8, (x ≠ i ∧ y ≠ i) ∧ (x ≠ 6 ∧ y ≠ 6) ∧ ((x ≠ 0 ∧ x ≠ 7) ∧ (y ≠ 0 ∧ y ≠ 7)) ∧ tint x ≠ tint y := by decide
  refine ⟨?_, fun f hf => not_not.1 fun k => (h.foll.1 hf).1 ((h.only f).1 k), ⟨(1 : Fin 8), h.foll.2 (by decide), ?_, (h.rests (by decide)).1⟩, .inr ⟨(6 : Fin 8), callAfter_first h, fun i => ?_⟩⟩
  · rw [h.targets]
    intro k
    have k : (-6 : ℝ) = 0 := congrArg Prod.snd k
    norm_num at k
  · rw [h.idle.1]; show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num
  · obtain ⟨x, y, h1, h2, h3, h4⟩ := hue i
    exact ⟨x, y, h1, h2, ⟨h.foll.2 h3.1, h.foll.2 h3.2⟩, h4⟩

/-- No leader starts more than `1/2` over a robot. -/
theorem callAfter_low (h : Caught r σ) : Low r 1 0 (1 / 2) (7 : Fin 8) (0 : Fin 8) := by
  have hi : ∀ j : Fin 8, (0 : ℝ) ≤ (begin₀ j).2 := fun j => by
    by_cases h0 : j = 0
    · subst h0; exact le_rfl
    by_cases h7 : j = 7
    · subst h7; show (0 : ℝ) ≤ 1 / 2; norm_num
    · exact (SevenLastHomeOutStateStuck.flat_foll ⟨h0, h7⟩).ge
  refine ⟨by norm_num, fun j => ?_⟩
  have := hi j
  rw [h.idle.1]
  exact ⟨by show (1 / 2 : ℝ) ≤ _; linarith, by show (0 : ℝ) ≤ _; linarith⟩

/-- **Every run of `caught_reached` is over in time**: within `goneEpochs J N` epochs after the time `σ` at which it is `CallReady`. -/
theorem callAfter_run_ends (h : Caught r σ) (hN : 1 / 2 + 6 * 2 + 9 + 2 * δ ≤ N * δ) (hJ : 1 / 2 + 8 * 2 + 10 ≤ J * δ) (hE : r.EpochsBetween (goneEpochs J N) σ T) : ∃ v ≤ T, Over r 1 0 v := by
  by_contra no
  have O : Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 T := ⟨h.duo, h.frame, fun v hv k => no ⟨v, hv, k⟩⟩
  have hc : (palette (SevenNotRich.team five8 tint tint_twice begin₀ (cells_st SevenLastHomeOutStateStuck.ends_high)).1.col).card = 2 := tint_card
  exact callAfter_ends O (callAfter_low h) (by rw [hc, div_one]; push_cast; exact hN) (by rw [hc, div_one]; push_cast; exact hJ) h.stuck (callAfter_sole h) hE

/-- **The run of `callReady_reached` followed to the end, and strictness**: eight robots, two colours, every `0 < δ ≤ 1/2`.  An admitted run from idle robots in a frame, `RestRooted` at `0`, not over up to `σ`, is at `σ` in a `StuckOld` that is `CallReady` and is not
`CallAfterLeft`; and its start is over at some later time. -/
theorem callAfter_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) : ∃ (r : Run five8 tint_twice δ begin₀ (cells_st SevenLastHomeOutStateStuck.ends_high)) (σ : ℕ), Caught r σ ∧
    (StuckOld r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ ∧ CallReady r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ) ∧ ¬ CallAfterLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ ∧ ∃ v, σ < v ∧ Over r 1 0 v := by
  obtain ⟨r, σ, h⟩ := SevenLastHomeOutStateStuck.caught_reached hδ hδ'
  have O : Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 σ := ⟨h.duo, h.frame, h.opn⟩
  refine ⟨r, σ, h, ⟨h.stuck, stuck_ready O le_rfl h.stuck (callAfter_sole h).old⟩, fun k => k.not_right (callAfter_sole h), ?_⟩
  obtain ⟨N, hN⟩ := count_exists h.duo (1 / 2 + 6 * 2 + 9)
  obtain ⟨J, hJ⟩ := count_exists h.duo (1 / 2 + 8 * 2 + 10)
  rw [div_one] at hN hJ
  obtain ⟨T, hE⟩ := epochs_exist h.adm.2.1 (goneEpochs J N) σ
  obtain ⟨v, -, k⟩ := callAfter_run_ends h hN (by linarith) hE
  exact ⟨v, not_le.1 fun hv => h.opn v hv k, k⟩

end run

end SevenLastHomeOutCallAfter

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
