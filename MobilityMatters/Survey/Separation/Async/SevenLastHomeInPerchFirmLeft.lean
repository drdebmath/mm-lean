module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerchFirm

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Perch` is over in time if `l` has the colour of `j` and is on its row, or aims under it

Hub task 8091, after 8072 (`SevenLastHomeInPerchFirm.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: three of the five cases of `PerchFirmLeft` in full, and a part of a fourth.  `Perch` is **not** removed.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside; `j` is the farthest follower of the half of `l'`, `0` to `1/4` above its row, and `l'` cannot call it down (`PerchFirm`).  *Row* means the row under `X`; a later colour means a lower row.
`Early`: no follower of the half of `l'` has the last colour, and some follower of the half of `l` has not the last colour either.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`perchFirmLeft_ends`**: `Perch` with `PerchFirm` and `Early`, `l` has the colour of `j`, and it is on the row of this colour or its target is under this row: the start is over within `calmEpochs J N` epochs, the bound of 8009.
* So these cases of `PerchFirmLeft.cases` are settled (`l` rests on its row in the first three):
  * *no follower has the colour of `l'`*: **impossible** (`perchFirmLeft_call`);
  * *`l'` has the last colour, and no other colour in the half of `l` is after that of `j`*: over in time;
  * *the colour of `j` is after that of `l'`*: over in time;
  * *`l` does not rest on its row*: over in time if it is on this row, or if its target is under it.
* **`PerchFirmHigh`**, `HomePerchFirmHigh`: what is left, a condition on the state at `t`: `l` has another colour than `j`, or it is above the row of `j` and its target is not under it.  It is part of the old residual (`PerchFirmHigh.left`, `HomePerchFirmHigh.left`), and what is taken out is over in time.
* **`over_or_homePerchFirmHigh`** puts it into the residual of case B, with `crestEpochs + calmEpochs` epochs, as many as in 8072.

## Why

* **The colour of `l'`.**  Every colour is on at least two robots ([Flocchini2025Separation], p. 184; `ColouredWorld.WellFormed`).  The second robot of the colour of `l'` is a follower, or it is `l`, and then `j` has this colour.
* **The run of 8072 without a later colour.**  It needs a follower `k` of the half of `l` with another colour than `j` and `l'`; `Early` gives one (`perchFirmLeft_other`).  That the colour of `k` is after that of `j` was needed for one thing only: a blind look of `l` does not take it down.
* **If it does** (`perchFirmLeft_dives`), no follower is more than `3/4` under `l`, so the two followers of its half that do not call `l'` have colours before that of `j`: their rows are above `l`.  This is the state `PerchFirmLeftDive`.  It is also the state at `t` if `l` is on its way under its row, by what is known of an old target (`SevenLastHomeInNearCalm.calm_lead`).
  * Within an epoch `l` is strictly under its row, on its base column.  No service fits, since a follower that is at rest is above `l`; and in a final phase for `X` a leader of the colour of `j` is on its row or above it.  So `l'` is blind (`perchFirmLeft_blind`).
  * `l` does not come back: a good look shows it on the row of the colour that it takes for its own, and it is called by this colour only (`perchFirmLeft_low`); a blind one does not raise it.
  * So `l'` is blind for `blindEpochs` epochs, and the start is over (`SevenLastHomeAlone.blind_over`).
* **If the colour of `j` is after that of `l'`**: a view in which `j` is off its row is good only if `l'` is on its own row, and `l'` is up.  So the next look of `l` is good only if `j` is on its row (`perchFirmLeft_turn`); and it is good, since a blind one would take `l` outside or down (`perchFirmLeft_sees`).  `j` stays on its row, nobody calls `l` any more, and the order of the colours does not matter (`PerchFirmRun.ends`).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hJ` (a lower bound for `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Hue* is `hue` (`l` has the colour of `j`).
*Team* is `tm`, *Even* is `ho` (`n` is even).  *Run* is `S : PerchFirmRun` at `t` (8072), *Dive* is `S : PerchFirmLeftDive` at `t`.
*Under*, for places `x`: `hl`, `hx`, `lo` (`l` is the leader of `b`, on its base column, strictly under the row of `j`); `gk`, `hk`, `hg` (`k` and `g` are two followers); `k0`, `g0` (they are on their rows); `nk`, `ng` (they call no leader); `up` (one of them has a colour before that of `j`).
*Quiet* is `hH`, `hW` (no homecoming, no complete break), *In* is `hin` (no leader is outside), *Look* is `hT : Turn` (a look with its new target), *Good* is `hS : Snd` (the view is good), *Looks* is `hl : r.Looks` at `t`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchFirmHigh`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs + calmEpochs` | PROVED: over in time, or `HomePerchFirmHigh` for one of the two leaders |
| `over_or_firmHigh` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `calmEpochs`, Home, `h : HomePerchFirmLeft` | PROVED: over in time, or `HomePerchFirmHigh` |
| `over_or_perchFirmHigh` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `E : Early`, `P : PerchFirm` | PROVED: over in time, or `PerchFirmHigh` |
| `HomePerchFirmHigh.left`, `PerchFirmHigh.left` | `h` (the state) | PROVED: `HomePerchFirmLeft`, `PerchFirmLeft` |
| `PerchFirmHigh.cases` | `h : Perch`, `S : PerchFirmHigh` | PROVED, the state at `t`: the cases that are left |
| **`perchFirmLeft_ends`** | Open, `8 ≤ n`, Bounds, Rooted, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `P : PerchFirm`, `E : Early`, Hue, `at_` (`l` is on the row of `j`, or its target is under it) | PROVED: impossible, so the start is over by `T` |
| **`perchFirmLeft_rest_ends`** | the same, with `rest` (`l` is on the row of `j` with its target) in the place of `at_` | PROVED: impossible, so the start is over by `T` |
| **`perchFirmLeft_call`** | Duo, Team, `hj` (`j` is a follower), Hue | PROVED: some follower has the colour of `l'` |
| `perchFirmLeft_other` | Duo, Team, `h : Perch`, `E : Early`, Hue | PROVED: some follower of the half of `l` has another colour than `l'` |
| **`PerchFirmLeftDive.ends`** | Open, `8 ≤ n`, Bounds, Dive, `hE` with `1 + blindEpochs + tailEpochs` | PROVED: impossible, so the start is over by `T` |
| `PerchFirmLeftDive.next` | Open, `8 ≤ n`, Bounds', Dive, `hE` with `tailEpochs` from `t + 1` | PROVED, one event: the state again |
| `PerchFirmLeftDive.out`, `PerchFirmLeftDive.idle` | Dive, Duo | PROVED: no leader is outside; `k` and `g` call nobody |
| `perchFirmLeft_dives` | Open, `8 ≤ n`, Bounds', Run, `hE` with `tailEpochs` from `t + 1`, `ne` (`l` does not stay at this event) | PROVED, one event: Dive at `t + 1` |
| `perchFirmLeft_sees` | Open, `ht`, Run, Looks for `l`, `hs` (it stays) | PROVED, one look: its view is good |
| `perchFirmLeft_rest` | Open, `ht`, Team, `hHX` (no homecoming), `out` (no leader is outside), `held` (`l` is not strictly inside), `fk`, `hk`, `ok`, `hf` (`k` and `f` are two followers, `k` in the half of `l`), `yk` (`k` rests on its row), `yf` (`f` is on its row), `nk`, `nf` (they call no leader) | PROVED, one event: `k` rests on its row |
| `perchFirmLeft_inn` | Duo, `h` (`l'` and its target are not outside) | PROVED, one event: `l'` is not outside |
| `perchFirmLeft_turn` | `C : PerchFirmAt` (8072), Team, Even, `8 ≤ n`, Good for `l` | PROVED, one view: the colour of `j` is not after that of `l'`, or `j` is on its row |
| `perchFirmLeft_low` | Team, Even, Quiet, In, `third`, `own`, `bb`, `hl'` (`b`, `b'` with `l`, `l'` are the only bases and leaders), Under, Hue, `hj` (`j` is a follower), `hc` (some follower has the colour of `l'`), Look and Good for `l` | PROVED, one look: `l` does not aim higher |
| `perchFirmLeft_blind` | Team, Even, Under, `hl'`, `ll` (`l'` is another leader), Hue, `hj` | PROVED, one view: `l'` is blind |
| `perchFirmLeft_final` | Team, Even, Under, `hp` (`p` is a leader), Good for `p` | PROVED, one view: a final phase for the level `X` |
| `perchFirmLeft_before` | `h` (the row of `k` is at most `3/4` under that of `j`), `ne` (their colours differ) | PROVED: the colour of `k` is before that of `j` |
| `PerchFirmLeftDive`, `PerchFirmHigh`, `InPerchFirmHigh`, `HomePerchFirmHigh` | | DEFINED |

No computation and no simulation was made for this file (0 CPU-minutes).
With this task the lemmas about the run in `SevenLastHomeInPerchFirm.lean` were made more general; the statements about `PerchFirmServed` and `PerchFirmLeft` there did not change.

## Not covered here

* **`PerchFirmHigh`**: not shown to end, nor to be impossible, and no run that is never over is given.  By `PerchFirmHigh.cases` its cases are, all open:
  * *`l` has not the colour of `j`*: it looks at `t`;
  * *`l` has the colour of `j`, it is at `X`, and its target is not under the row of `j`*.  Here a service for the level `X` is not excluded: `l'` may stand on the signal point of `j`;
  * *`l` has the colour of `j`, it is between this row and `X`, its target is not under the row, and `j` is exactly `1/4` above its row*.
* **Whether an admitted run reaches `PerchFirmHigh`, or a state that is taken out here**: not treated.  It is not proved that a state taken out here is not over at `t`, and strictness of the inclusion in `HomePerchFirmLeft` has no witness in Lean.
* **A foreign colour is read** (`Foreign`), and **the target of `l'` outside** (`OutRest`): kept in `HomePerchFirmHigh` as they are.
* **A leader off its base column at `t`** (with `Drift`); case C; **`n = 6`**; odd teams; case A2.1.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, p. 184 (every colour is on at least two robots), pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeInPerchFirmLeft

/-! ## 1. One state: `l` on its base column, strictly under its row -/

section state

open SevenMixed (Turn Snd)
open SevenOver (HomeX WaitX)
open SevenSeenInside (seenBy)
open SevenLastHomeInNearCalm (calm_row calm_way_zero calm_seen)
open SevenLastHomeInPerchFirm (PerchFirmAt)

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {a : Fin m} {f g i j k l l' p : Fin n} {b b' β X ρ : ℝ} {z : ℝ × ℝ}

/-- A row that is at most `3/4` lower than the one of `j`, of another colour, is higher: its colour comes before that of `j`. -/
theorem perchFirmLeft_before (h : rowOf col X j - 3 / 4 ≤ rowOf col X k) (ne : col k ≠ col j) : col k < col j := by
  by_contra no
  have lt : col j < col k := lt_of_le_of_ne (not_lt.1 no) ne.symm
  have h1 : rk (palette col) (col j) + 1 ≤ rk (palette col) (col k) := rk_lt (mem_palette col k) lt
  have h1 : (rk (palette col) (col j) : ℝ) + 1 ≤ rk (palette col) (col k) := by exact_mod_cast h1
  unfold rowOf row at h; linarith

/-- **A good view of a leader is a final phase for the level `X`**, if `l` is on its base column under the row of `j`, and two followers `k`, `g` that call nobody are on their rows, one of them with a colour before that of `j`: this one is above `l`, so there is no service. -/
theorem perchFirmLeft_final (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hx : (x l).1 = b) (lo : (x l).2 < rowOf col X j) (gk : g ≠ k) (hk : Foll n (x k).1) (hg : Foll n (x g).1)
    (k0 : gap col x X k = 0) (g0 : gap col x X g = 0) (nk : ∀ β p, Leads x β p → ¬ Caller col x β p k) (ng : ∀ β p, Leads x β p → ¬ Caller col x β p g) (up : col k < col j ∨ col g < col j)
    (hp : Leads x β p) (hS : Snd col x p) : ∃ a ∈ palette col, InFinal n (palette col) (seenBy col x p a) X := by
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (seenBy col x p a) Ξ ∨ InFinal n (palette col) (seenBy col x p a) Ξ := hI
  rcases hI with hI | hI
  · exfalso
    obtain ⟨S, -⟩ := SevenSeenService.serve_of tm hp hI
    have top : (x l).2 = Ξ := by
      obtain ⟨f, hf, of, s, -, -, -, -, -, ex, -⟩ := S.lead b l hl
      have := calm_way_zero tm hl.1 hf of (by rw [← ex]; exact hx)
      rw [ex, this, onWay_zero]
    have key : ∀ f, Foll n (x f).1 → gap col x X f = 0 → ¬ col f < col j := fun f hf f0 lt => by
      have h1 : rk (palette col) (col f) + 1 ≤ rk (palette col) (col j) := rk_lt (mem_palette col j) lt
      have h1 : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) (col j) := by exact_mod_cast h1
      have h2 : Ξ < (x f).2 := by unfold gap at f0; rw [← top]; unfold rowOf row at lo f0; linarith
      have h3 : (x f).2 ≤ Ξ := by
        rcases (S.foll f hf).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
        · exact h.le
        · have := calm_row col Ξ f; linarith
        · exact h
      linarith
    exact up.elim (key k hk k0) (key g hg g0)
  · obtain rfl := SevenHaltSix.reading_kept tm ho hp hI gk.symm hk hg k0 g0 nk ng
    exact ⟨a, ha, hI⟩

/-- **Then `l'` is blind**: `l` has the colour of `j`, and in a final phase it would be on its row or higher. -/
theorem perchFirmLeft_blind (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hx : (x l).1 = b) (lo : (x l).2 < rowOf col X j) (gk : g ≠ k) (hk : Foll n (x k).1) (hg : Foll n (x g).1)
    (k0 : gap col x X k = 0) (g0 : gap col x X g = 0) (nk : ∀ β p, Leads x β p → ¬ Caller col x β p k) (ng : ∀ β p, Leads x β p → ¬ Caller col x β p g) (up : col k < col j ∨ col g < col j)
    (hl' : Leads x b' l') (ll : l ≠ l') (hue : col l = col j) (hj : Foll n (x j).1) : ¬ Snd col x l' := fun hS => by
  obtain ⟨a, ha, hI⟩ := perchFirmLeft_final tm ho hl hx lo gk hk hg k0 g0 nk ng up hl' hS
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ l' := fun hf h => tm.not_foll hl' (h ▸ hf)
  have rj := calm_row col X j
  rcases SevenSeenOver.home_place tm (fun f hf => nl hf) hI hl hx with ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
  · rw [ite_eq_right ll, hue] at h; unfold rowOf at lo; linarith
  · linarith
  · rw [ite_eq_right ll, hue] at h; unfold rowOf at lo; linarith
  · exact h j hj (by rw [ite_eq_right (nl hj), ite_eq_right ll]; exact hue.symm)

/-- **A good look of `l` does not raise it**: it is called only by the colour that it takes for its own, and then it is on this row or above it. -/
theorem perchFirmLeft_low (tm : Team x col e) (ho : ¬ Odd n) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (own : ∀ f, Own b (x f).1 ∨ Own b' (x f).1) (bb : b ≠ b')
    (hl : Leads x b l) (hl' : Leads x b' l') (hx : (x l).1 = b) (lo : (x l).2 < rowOf col X j) (gk : g ≠ k) (hk : Foll n (x k).1) (hg : Foll n (x g).1)
    (k0 : gap col x X k = 0) (g0 : gap col x X g = 0) (nk : ∀ β p, Leads x β p → ¬ Caller col x β p k) (ng : ∀ β p, Leads x β p → ¬ Caller col x β p g) (up : col k < col j ∨ col g < col j)
    (hue : col l = col j) (hj : Foll n (x j).1) (hc : ∃ f, Foll n (x f).1 ∧ col f = col l') (hT : Turn col x l ρ z) (hS : Snd col x l) : z.2 ≤ (x l).2 := by
  obtain ⟨a, ha, hI⟩ := perchFirmLeft_final tm ho hl hx lo gk hk hg k0 g0 nk ng up hl hS
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ l := fun hf h => tm.not_foll hl (h ▸ hf)
  have rj := calm_row col X j
  obtain ⟨zt, γ, c0, c1, ez, -, h⟩ := SevenSeenOver.lead_go tm ho hl hT hH hW hin ha hI ⟨k, hk, k0⟩
  suffices h : zt.2 ≤ (x l).2 by rw [ez, SevenOver.part_snd]; nlinarith [mul_nonneg c0 (sub_nonneg.2 h)]
  have place := SevenSeenOver.home_place tm (fun f hf => nl hf) hI hl hx
  rcases h with ⟨h | ⟨β, P, hP, hb, h⟩, -⟩ | ⟨-, -, ⟨f, hf, h, z2⟩ | ⟨none, ⟨h, -⟩ | ⟨-, h'⟩⟩⟩
  · exact absurd hx h
  · exfalso
    obtain ⟨-, rfl⟩ := (third β P hP).resolve_left fun h => hb h.1
    obtain ⟨f, hf, h'⟩ := hc
    exact h f hf h'
  · have hI' := hI
    rw [calm_seen] at hI'
    have h0 : gap col x (X + 0) f = gap col x X f := by rw [add_zero]
    have g0 : gap col x X f ≠ 0 := by rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
    obtain ⟨-, -, ⟨β, P, hP, hcP, -, tw⟩, -⟩ := SevenLastHomeInTop.calls_of (fun f hf => ite_eq_right (nl hf)) hI' hf (by rw [h0]; exact g0)
    rw [h0] at tw
    rcases third β P hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    swap
    · exfalso
      rcases h with ⟨o, h⟩ | ⟨o, h⟩ <;> rcases tw with ⟨t1, t2⟩ | ⟨t1, t2⟩
      · exact bb (own_unique hl.1 hP.1 (tm.onCol hf) o t2)
      · linarith
      · linarith
      · exact (own f).elim o t2
    have ea : a = col f := by rw [ite_eq_left rfl] at hcP; exact hcP
    have rf := calm_row col X f
    rw [z2]
    rcases place with ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
    · rw [ite_eq_left rfl, ea] at h; exact h.ge
    · linarith
    · rw [ite_eq_left rfl, ea] at h; exact h
    · exact absurd (by rw [ite_eq_right (nl hf), ite_eq_left rfl, ea]) (h f hf)
  · rw [h]
  · exfalso
    rcases place with ⟨h, -⟩ | h | ⟨-, -, f, hf, -, hC, hg⟩ | ⟨h, -⟩
    · rw [ite_eq_left rfl] at h
      exact h' _ (rk_pos ha) (rk_le _ _) h
    · linarith
    · rw [ite_eq_right (nl hf)] at hC hg
      have eo : off (palette col) X (x f, col f) = gap col x X f := by unfold off gap rowOf; rfl
      rw [eo] at hg
      have tw := hC.2.2
      rw [eo] at tw
      refine none ⟨f, hf, ?_⟩
      rcases tw with ⟨t1, t2⟩ | ⟨t1, t2⟩
      · rw [abs_of_neg t1] at hg; exact .inl ⟨t2, by linarith⟩
      · rw [abs_of_pos t1] at hg; exact .inr ⟨t2, hg⟩
    · obtain ⟨f, hf, h1⟩ : ∃ f, Foll n (x f).1 ∧ col f = a := by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
        rcases tm.foll_or i with h' | ⟨β, h'⟩
        · exact ⟨i, h', rfl⟩
        · rcases third β i h' with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [⟨j, hj, hue.symm⟩, hc]
      exact h f hf (by rw [ite_eq_right (nl hf), ite_eq_left rfl]; exact h1)

/-- **A good view of `l` on its row, if the colour of `j` is after that of `l'`**: `j` is on its row.  Else `l'` would have to be on its own row (`InTurn`), and it is up. -/
theorem perchFirmLeft_turn (C : PerchFirmAt x y col b b' l l' j k X) (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hS : Snd col x l) : col j ≤ col l' ∨ gap col x X j = 0 := by
  by_contra no
  push Not at no
  obtain ⟨a, ha, hI⟩ := C.reads tm ho n8 C.lead hS
  have jl : j ≠ l := fun h => tm.not_foll C.lead (h ▸ C.fj.1)
  have ll : l' ≠ l := fun h => C.ne (tm.lead_base C.lead (h ▸ C.lead'))
  obtain ⟨-, -, turn⟩ := (hI.1 _ (SevenSeenInside.mem_seenBy jl) C.fj.1).2 no.2
  have h := ((turn b' C.lead'.1 _ (SevenSeenInside.mem_seenBy ll) C.lead'.2).2.1 no.1).2.2
  exact C.lrow' (sub_eq_zero.2 h)

end state

/-! ## 2. The dive of `l` -/

section dive

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastHomeInUnmarked (look_beside)
open SevenLastHomeInStalled (in_team)
open SevenLastHomeInPerchUnclear (unclear_home)
open SevenLastHomeInPerchNear (NearCore)
open SevenLastHomeInNearCalm (calm_quiet tailEpochs blindEpochs)
open SevenLastHomeInPerchFirm (PerchFirmRun perchFirm_caller)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {t T N J : ℕ}

/-- **One event of a follower `k` of the half of `l`** that rests on its row and calls nobody, while another such follower is on its row and `l` is on its base column or outside: it stays at rest. -/
theorem perchFirmLeft_rest (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (tm : Team (plc r α c t) w.1.col e) (hHX : ¬ ∃ H, HomeX (plc r α c t) H) (out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1)
    (held : 0 ≤ offs b (plc r α c t l).1) (fk : f ≠ k) (hk : Foll w.1.n (plc r α c t k).1) (ok : Own b (plc r α c t k).1) (hf : Foll w.1.n (plc r α c t f).1)
    (yk : (plc r α c t k).2 = rowOf w.1.col X k ∧ (tgt r α c t k).2 = rowOf w.1.col X k) (yf : (plc r α c t f).2 = rowOf w.1.col X f)
    (nk : ∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p k) (nf : ∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p f) :
    (plc r α c (t + 1) k).2 = rowOf w.1.col X k ∧ (tgt r α c (t + 1) k).2 = rowOf w.1.col X k := by
  have D := O.duo
  rcases D.one t k with ⟨γ, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · exact ⟨by rw [e1, SevenOver.part_snd, yk.1, yk.2]; ring, by rw [e2]; exact yk.2⟩
  rw [e1]
  refine ⟨yk.1, ?_⟩
  by_cases h' : (plc r α c t l').1 = b'
  · have k0 : gap w.1.col (plc r α c t) X k = 0 := sub_eq_zero.2 yk.1
    rcases SevenSeenOver.foll_go tm D.even hk hT (unclear_home D held h' out) (by rw [k0]; norm_num) ⟨f, fk, hf, sub_eq_zero.2 yf, nf⟩ with
      h | ⟨γ, d, -, -, e2, ⟨-, ⟨β, p, hw, -⟩, -⟩ | ⟨-, ⟨β, p, hw⟩, -⟩ | ⟨rfl, -⟩⟩
    · rw [h]; exact yk.1
    · exact absurd hw.2.1 (nk _ _ hw.1)
    · exact absurd hw.2.1 (nk _ _ hw.1)
    · rw [e2, k0, yk.1]; ring
  · rw [look_beside tm D.even (O.no_wait ht) hHX (D.lead t) (D.lead' t) held h' ⟨hk, ok⟩ hT]; exact yk.1

/-- A leader that is not outside, nor its target, is not outside after one event. -/
theorem perchFirmLeft_inn (D : Duo r α c e b b' l l') (h : offs b' (plc r α c t l').1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0) : offs b' (plc r α c (t + 1) l').1 ≤ 0 := by
  rcases D.one t l' with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
  · rw [e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0']
    nlinarith [mul_nonneg (sub_nonneg.2 g1) (neg_nonneg.2 h.1), mul_nonneg g0 (neg_nonneg.2 h.2)]
  · rw [e1]; exact h.1

/-- **`l` dives**: it is on its base column, with a target under its row, the one of `j`.  Two followers `k` and `g` of its half rest on their rows, and neither calls `l'`; one of them has a colour before that of `j`.  `NearCore` holds for `k`. -/
structure PerchFirmLeftDive (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j k g : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  core : NearCore r α c b b' l l' j k False X φ t
  base : (plc r α c t l).1 = b ∧ (tgt r α c t l).1 = b
  low : (tgt r α c t l).2 < rowOf w.1.col X j
  hue : w.1.col l = w.1.col j
  gk : g ≠ k
  ig : Inner w.1.n (plc r α c t g).1
  og : Own b (plc r α c t g).1
  yk : (plc r α c t k).2 = rowOf w.1.col X k ∧ (tgt r α c t k).2 = rowOf w.1.col X k
  yg : (plc r α c t g).2 = rowOf w.1.col X g ∧ (tgt r α c t g).2 = rowOf w.1.col X g
  ck : w.1.col k ≠ w.1.col j ∧ w.1.col k ≠ w.1.col l'
  cg : w.1.col g ≠ w.1.col j ∧ ¬ Caller w.1.col (plc r α c t) b' l' g
  up : w.1.col k < w.1.col j ∨ w.1.col g < w.1.col j
  call : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l'
  inn : offs b' (plc r α c t l').1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0

theorem PerchFirmLeftDive.out (S : PerchFirmLeftDive r α c b b' l l' j k g X φ t) (D : Duo r α c e b b' l l') : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
  rintro ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.base.1, offs_base D.b0] at h; exact lt_irrefl _ h
  · exact absurd h (not_lt.2 S.inn.1)

/-- `k` and `g` call nobody. -/
theorem PerchFirmLeftDive.idle (S : PerchFirmLeftDive r α c b b' l l' j k g X φ t) (D : Duo r α c e b b' l l') :
    (∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p k) ∧ ∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p g := by
  refine ⟨fun β p hp h => ?_, fun β p hp h => ?_⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.ck.1 (h.2.1.trans S.hue), S.ck.2 h.2.1]
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.cg.1 (h.2.1.trans S.hue), S.cg.2 h]

/-- **One event of the dive**, if enough epochs are left: `l` does not come back to its row. -/
theorem PerchFirmLeftDive.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (S : PerchFirmLeftDive r α c b b' l l' j k g X φ t) (hE : r.EpochsBetween (tailEpochs J N) (t + 1) T) : PerchFirmLeftDive r α c b b' l l' j k g X φ (t + 1) := by
  have D := O.duo
  have tT := epochs_le hE
  have ht : t ≤ T := by omega
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  have tm := in_team D (S.out D)
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := K.pair
  obtain ⟨nk, ng⟩ := S.idle D
  have K' : NearCore r α c b b' l l' j k False X φ (t + 1) := (K.next O n8 ht).resolve_right fun ⟨Y, F⟩ => F.ends O hH hN (epochs_fewer hE (by unfold tailEpochs; omega))
  obtain ⟨q1, q2⟩ := calm_quiet O n8 hH hN K' (epochs_fewer hE (by unfold tailEpochs; omega))
  have held : 0 ≤ offs b (plc r α c t l).1 := K.held.1
  have hin : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun β p hp h =>
    SevenHaltSix.not_outside (SevenRowGroups.ne_zero D.n5 D.even hp.1) (not_lt.1 fun h' => S.out D ⟨β, p, hp, h'⟩) h
  have lead : (plc r α c (t + 1) l).1 = b ∧ (tgt r α c (t + 1) l).1 = b ∧ (tgt r α c (t + 1) l).2 < rowOf w.1.col X j := by
    rcases D.one t l with ⟨γ, -, -, e1, e2⟩ | ⟨-, e0, e1, hT⟩
    · exact ⟨by rw [e1, SevenOver.part_fst, S.base.1, S.base.2]; ring, by rw [e2]; exact S.base.2, by rw [e2]; exact S.low⟩
    have lo : (plc r α c t l).2 < rowOf w.1.col X j := by rw [← e0]; exact S.low
    refine ⟨by rw [e1]; exact S.base.1, SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 K'.held.2), lt_of_le_of_lt ?_ lo⟩
    by_cases hS : Snd w.1.col (plc r α c t) l
    · obtain ⟨f, hf, hc⟩ := S.call
      exact perchFirmLeft_low tm D.even hHX hW hin (fun β p h => D.third h) (fun f => SevenLastCaseOne.half_own D _) D.ne (D.lead t) (D.lead' t) S.base.1 lo S.gk ik.foll S.ig.foll (sub_eq_zero.2 S.yk.1) (sub_eq_zero.2 S.yg.1)
        nk ng S.up S.hue ij.foll ⟨f, hf.foll, hc⟩ hT hS
    · rcases SevenMixed.rule_lead D.n5 (D.cells t) (D.lead t) D.b0 hT with ⟨H, hH, -⟩ | ⟨hW', -⟩ | ⟨hS', -⟩ | ⟨-, -, w₀, -, -, t', γ, c0, c1, ez, -, hG⟩
      · exact absurd ⟨H, hH⟩ hHX
      · exact absurd hW' hW
      · exact absurd hS' hS
      · rw [ez]; exact (SevenMixed.goes_mono D.b0 hG c0 c1).2
  have inn := perchFirmLeft_inn D S.inn
  have out' : ¬ ∃ β P, Leads (plc r α c (t + 1)) β P ∧ 0 < offs β (plc r α c (t + 1) P).1 := by
    rintro ⟨β, P, hP, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [lead.1, offs_base D.b0] at h; exact lt_irrefl _ h
    · exact absurd h (not_lt.2 inn)
  have tm' := in_team D out'
  obtain ⟨f, hf, hc⟩ := S.call
  exact ⟨K', ⟨lead.1, lead.2.1⟩, lead.2.2, S.hue, S.gk, D.inner _ S.ig, by rw [D.column (t + 1) S.ig]; exact S.og,
    perchFirmLeft_rest O ht tm hHX (S.out D) held S.gk ik.foll K.ok S.ig.foll S.yk S.yg.1 nk ng, perchFirmLeft_rest O ht tm hHX (S.out D) held S.gk.symm S.ig.foll S.og ik.foll S.yg S.yk.1 ng nk,
    S.ck, ⟨S.cg.1, fun h => S.cg.2 (perchFirm_caller D tm' tm h)⟩, S.up, ⟨f, D.inner _ hf, hc⟩, inn, q2⟩

/-- **The dive does not last**: within an epoch `l` is under its row, then `l'` is blind for ever, and the start is over. -/
theorem PerchFirmLeftDive.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmLeftDive r α c b b' l l' j k g X φ t) (hE : r.EpochsBetween ((1 + blindEpochs J N) + tailEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨T₀, hE, E₃⟩ := epochs_add _ hE
  have t1 := epochs_le hE
  have tT := epochs_le E₃
  have R : ∀ τ, t ≤ τ → τ ≤ T₀ → PerchFirmLeftDive r α c b b' l l' j k g X φ τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun hT => (ih (by omega)).next O n8 hH hN (epochs_earlier hT E₃)
  obtain ⟨u, ⟨u', E, hu⟩, A⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have a1 := epochs_le A
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l
  have lo : ∀ σ, v ≤ σ → σ ≤ T₀ → (plc r α c σ l).2 < rowOf w.1.col X j := by
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base => exact fun _ => by rw [v3]; exact S.low
    | succ σ hσ ih =>
      intro hT
      have h1 := ih (by omega)
      have h2 := (R σ (by omega) (by omega)).low
      rcases D.one σ l with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, SevenOver.part_snd]
        rcases g0.eq_or_lt with rfl | g0
        · linarith
        · nlinarith [mul_pos g0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_pos.2 h1).le]
      · rw [e1]; exact h1
  have ik := S.core.pair.1.2.1
  refine SevenLastHomeAlone.blind_over (g := k) (v := v) (T := T₀) ⟨O.duo, O.frame, fun v hv => O.opn v (by omega)⟩ hH hN hJ (D.inner 0 ik) (fun σ h3 h4 => (R σ (by omega) h4).core.no_home) (fun σ h3 h4 _ => ?_)
    (fun σ h3 h4 => (R σ (by omega) h4).yk) (epochs_earlier (by omega) A)
  have Q := R σ (by omega) h4
  obtain ⟨nk, ng⟩ := Q.idle D
  have tm := in_team D (Q.out D)
  exact perchFirmLeft_blind tm D.even (D.lead σ) Q.base.1 (lo σ h3 h4) Q.gk Q.core.pair.1.2.1.foll Q.ig.foll (sub_eq_zero.2 Q.yk.1) (sub_eq_zero.2 Q.yg.1) nk ng Q.up (D.lead' σ) (fun h => D.ne (tm.lead_base (D.lead σ) (h ▸ D.lead' σ)))
    Q.hue Q.core.pair.1.1.foll

/-- **From the run of 8072 to the dive**: if `l` does not stay at a look, it dives. -/
theorem perchFirmLeft_dives (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (S : PerchFirmRun r α c b b' l l' j k X φ t) (hE : r.EpochsBetween (tailEpochs J N) (t + 1) T) (ne : tgt r α c (t + 1) l ≠ plc r α c t l) : ∃ g, PerchFirmLeftDive r α c b b' l l' j k g X φ (t + 1) := by
  have D := O.duo
  have tT := epochs_le hE
  have ht : t ≤ T := by omega
  have K := S.core
  have C := S.at_
  have hHX := K.no_home
  have tm := in_team D (S.out D)
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := K.pair
  have K' : NearCore r α c b b' l l' j k False X φ (t + 1) := (K.next O n8 ht).resolve_right fun ⟨Y, F⟩ => F.ends O hH hN (epochs_fewer hE (by unfold tailEpochs; omega))
  obtain ⟨q1, q2⟩ := calm_quiet O n8 hH hN K' (epochs_fewer hE (by unfold tailEpochs; omega))
  obtain ⟨p1, dv⟩ := S.lead_stays O n8 ht K' q1
  obtain ⟨d1, d2, hm⟩ := dv.resolve_left ne
  obtain ⟨nk, g, gk, gj, fg, og, ng⟩ := C.two tm D.even n8
  have rests : ∀ {i}, Foll w.1.n (plc r α c t i).1 → i ≠ j → ¬ Caller w.1.col (plc r α c t) b' l' i → (plc r α c t i).2 = rowOf w.1.col X i ∧ (tgt r α c t i).2 = rowOf w.1.col X i := fun h1 h2 h3 => by
    obtain ⟨a1, a2⟩ := C.zero h1 h2 h3
    exact ⟨sub_eq_zero.1 a1, sub_eq_zero.1 a2⟩
  have yk := rests C.fk.1 C.kj nk
  have yg := rests fg gj ng
  have ck := C.own k C.fk.1 C.fk.2
  have cg := C.own g fg og
  have nk' := C.idle C.fk.1 C.fk.2 nk
  have ng' := C.idle fg og ng
  have ig := inner_of tm fg
  have b0 : (plc r α c t l).1 = b := by rw [C.sits]
  have inn := perchFirmLeft_inn D S.inn
  have out' : ¬ ∃ β P, Leads (plc r α c (t + 1)) β P ∧ 0 < offs β (plc r α c (t + 1) P).1 := by
    rintro ⟨β, P, hP, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [p1, b0, offs_base D.b0] at h; exact lt_irrefl _ h
    · exact absurd h (not_lt.2 inn)
  have tm' := in_team D out'
  obtain ⟨f, hf, hc⟩ := S.call
  exact ⟨g, K', ⟨by rw [p1]; exact b0, d1⟩, d2, C.hue, gk, D.inner _ ig, by rw [D.column (t + 1) ig]; exact og,
    perchFirmLeft_rest O ht tm hHX (S.out D) K.held.1 gk C.fk.1 C.fk.2 fg yk yg.1 nk' ng', perchFirmLeft_rest O ht tm hHX (S.out D) K.held.1 gk.symm fg og C.fk.1 yg yk.1 ng' nk',
    ⟨ck, C.late⟩, ⟨cg, fun h => ng (perchFirm_caller D tm' tm h)⟩, .inl (perchFirmLeft_before (by rw [← yk.1]; exact hm k ik) ck), ⟨f, D.inner _ hf, hc⟩, inn, q2⟩

/-- **A look of `l` after which it stays is a good one**: a blind one takes it outside, or lower. -/
theorem perchFirmLeft_sees (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (S : PerchFirmRun r α c b b' l l' j k X φ t) (hl : r.Looks t l) (hs : tgt r α c (t + 1) l = plc r α c t l) : Snd w.1.col (plc r α c t) l := by
  have D := O.duo
  by_contra hS
  obtain ⟨-, -, hT⟩ := D.look hl
  rw [hs] at hT
  have h0 : offs b (plc r α c t l).1 = 0 := by rw [S.at_.sits]; exact offs_base D.b0
  have hρ : 0 < δ / α := div_pos D.pos (D.stay t).1
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rcases SevenMixed.rule_lead D.n5 (D.cells t) (D.lead t) D.b0 hT with ⟨H, hH, -⟩ | ⟨hW', -⟩ | ⟨hS', -⟩ | ⟨-, -, w₀, -, hm, t', γ, c0, c1, ez, hd, hG⟩
  · exact S.core.no_home ⟨H, hH⟩
  · exact O.no_wait ht hW'
  · exact hS hS'
  · rcases SevenMixed.goes_far D.b0 hρ hG c0 c1 h0.le ez hd with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · rw [h0] at h; norm_num at h
    · linarith
    · have h1 := hm j S.core.pair.1.1
      have h2 := S.at_.strip.2.2
      unfold gap at h2
      rw [S.at_.sits] at h
      change rowOf w.1.col X j = _ at h
      linarith

end dive

/-! ## 3. The state at `t` -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastHomeInMarks (deep)
open SevenLastHomeInStalled (in_team)
open SevenLastHomeInPerchClose (snug_rest)
open SevenLastHomeInNearCalm (calm_quiet calm_lead tailEpochs blindEpochs calmEpochs)
open SevenLastHomeInPerchClear (PerchFirm)
open SevenLastHomeInPerchFirm

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j k : Fin w.1.n} {s t T N J : ℕ}

/-- **Some follower has the colour of `l'`**, if `l` has the colour of `j`: every colour is on two robots ([Flocchini2025Separation], p. 184), and if the second one is `l`, then `j` has this colour. -/
theorem perchFirmLeft_call (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hj : Foll w.1.n (plc r α c t j).1) (hue : w.1.col l = w.1.col j) :
    ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l' := by
  obtain ⟨i, ne, hi⟩ := w.2.2.2 l'
  rcases tm.foll_or i with h | ⟨β, h⟩
  · exact ⟨i, inner_of tm h, hi⟩
  · rcases D.third h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨j, inner_of tm hj, hue.symm.trans hi⟩
    · exact absurd rfl ne

/-- **Some follower of the half of `l` has another colour than `l'`**, with `Early`. -/
theorem perchFirmLeft_other (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (h : Perch r α c b b' l l' j X t) (E : Early r α c b b' t) (hue : w.1.col l = w.1.col j) :
    ∃ k ∈ halfOf (plc r α c t) b, w.1.col k ≠ w.1.col l' := by
  obtain ⟨k, hk, lt⟩ := E.half
  by_cases h' : w.1.col k = w.1.col l'
  · rw [h'] at lt
    obtain ⟨k, hk, h1, -⟩ := perchFirm_late D tm h E hue lt
    exact ⟨k, hk, h1⟩
  · exact ⟨k, hk, h'⟩

/-- **`l` rests on the row of `j`, whose colour it has: impossible in a run that is not over up to `T`**, whatever the colour of `l'` is. -/
theorem perchFirmLeft_rest_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (calmEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (P : PerchFirm r α c b b' j X t) (E : Early r α c b b' t) (hue : w.1.col l = w.1.col j)
    (rest : (plc r α c t l).2 = rowOf w.1.col X j ∧ (tgt r α c t l).2 = rowOf w.1.col X j) : False := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have call := perchFirmLeft_call D tm (mem_half.1 h.mem).1 hue
  have start : ∀ {k}, k ∈ halfOf (plc r α c t) b → w.1.col k ≠ w.1.col l' → PerchFirmRun r α c b b' l l' j k X (X - deep (plc r α c t) w.1.col b' j) t := fun hk kl =>
    perchFirm_run O n8 hH hN K st first (epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs; omega)) (epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs SevenLooseReturn.outEpochs; omega)) home home' inw h P hue rest call hk kl
  by_cases tu : w.1.col j ≤ w.1.col l'
  · obtain ⟨k, hk, kl⟩ := perchFirmLeft_other D tm h E hue
    refine (start hk kl).ends O n8 hH hN hJ (.inl tu) (q := (1 + blindEpochs J N) + tailEpochs J N) (by omega) (fun τ _ S' hq => ?_) hE
    by_contra ne
    obtain ⟨g, V⟩ := perchFirmLeft_dives (J := J) O n8 hH hN S' (epochs_fewer hq (by omega)) ne
    exact V.ends O n8 hH hN hJ hq
  -- the colour of `j` is after that of `l'`: at the next look of `l` it is on its row
  have lt := not_le.1 tu
  have last : rk (palette w.1.col) (w.1.col l') < (palette w.1.col).card := (rk_lt (mem_palette w.1.col j) lt).trans (E.half' j h.mem)
  obtain ⟨k, hk, kl, kj⟩ := perchFirm_late D tm h E hue last
  have S := start hk kl
  obtain ⟨u, ⟨u', E₁, hu⟩, A⟩ := epochs_add 1 (epochs_fewer hE (show 1 + ((blindEpochs J N + (1 + blindEpochs J N)) + tailEpochs J N) ≤ calmEpochs J N by unfold calmEpochs; omega))
  have hu : u' ≤ u := hu
  obtain ⟨v, v1, v2, hl, -⟩ := SevenLooseCut.next_look D E₁ l
  have tail : ∀ {τ}, τ ≤ v → r.EpochsBetween (tailEpochs J N) (τ + 1) T := fun hτ => epochs_earlier (by omega) (epochs_fewer A (by omega))
  have R : ∀ τ, t ≤ τ → τ ≤ v → PerchFirmRun r α c b b' l l' j k X (X - deep (plc r α c t) w.1.col b' j) τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun hT => (ih (by omega)).next O n8 hH hN hJ ((ih (by omega)).stays (J := J) O n8 hH hN kj (tail (by omega))) (tail (by omega))
  have Sv := R v v1 le_rfl
  have hs := perchFirmLeft_sees O (by have := epochs_le A; omega) Sv hl (Sv.stays (J := J) O n8 hH hN kj (tail le_rfl))
  exact Sv.ends O n8 hH hN hJ (perchFirmLeft_turn Sv.at_ (in_team D (Sv.out D)) D.even n8 hs) (q := tailEpochs J N) le_rfl (fun τ _ S' hq => S'.stays (J := J) O n8 hH hN kj hq) (epochs_earlier (by omega) A)

/-- **`l` has the colour of `j`, and it is on its row or its target is under it: impossible in a run that is not over up to `T`.** -/
theorem perchFirmLeft_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (calmEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (P : PerchFirm r α c b b' j X t) (E : Early r α c b b' t) (hue : w.1.col l = w.1.col j)
    (at_ : (plc r α c t l).2 = rowOf w.1.col X j ∨ (tgt r α c t l).2 < rowOf w.1.col X j) : False := by
  have D := O.duo
  have hE1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs SevenLooseReturn.outEpochs; omega)
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have half : ∀ g ∈ halfOf (plc r α c t) b, (plc r α c t g).2 = rowOf w.1.col X g ∧ (tgt r α c t g).2 = rowOf w.1.col X g := fun g hg => snug_rest O n8 hH hN K st first hE1 home home' h P.1.2.2 hue hg
  obtain ⟨k, hk, kl⟩ := perchFirmLeft_other D tm h E hue
  have K₀ := perchFirm_core O n8 hH hN K st first hE1 home home' inw h hue hk kl (half k hk).2.ge
  obtain ⟨q1, -⟩ := calm_quiet O n8 hH hN K₀ (epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs; omega))
  have aim : (tgt r α c t l).1 = b := SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 h.aim)
  have sink := calm_lead O.symm n8 hH.symm hN (SevenLastHomeInside.rooted_symm K) st first hE1 home aim
  have rj := (SevenLastHomeInNearCalm.calm_row w.1.col X j).trans (by linarith : X - 1 - 1 / 2 ≤ X)
  -- `l` is on its row or above it
  have above : rowOf w.1.col X j ≤ (plc r α c t l).2 := by
    rcases h.lead with h1 | h1 | ⟨-, h1, -⟩
    exacts [by rw [h1]; exact rj, h1.ge, h1]
  by_cases lo : (tgt r α c t l).2 < rowOf w.1.col X j
  swap
  · have a1 := at_.resolve_right lo
    refine perchFirmLeft_rest_ends O n8 hH hN hJ K st first hE home home' inw h P E hue ⟨a1, le_antisymm ?_ (not_lt.1 lo)⟩
    rcases sink with h1 | ⟨h1, -⟩ <;> linarith
  -- `l` is on its way under its row: the dive
  obtain ⟨-, ν, hν⟩ := sink.resolve_left fun h1 => by linarith
  obtain ⟨fk, ok⟩ := mem_half.1 hk
  obtain ⟨g, hg, gk, ng⟩ : ∃ g ∈ halfOf (plc r α c t) b, g ≠ k ∧ ¬ Caller w.1.col (plc r α c t) b' l' g := by
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    have h2 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b) (a := k)
    obtain ⟨g, m1, g', m2, ne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c t) b).erase k).card by omega)
    by_cases h' : Caller w.1.col (plc r α c t) b' l' g
    · refine ⟨g', (Finset.mem_erase.1 m2).2, (Finset.mem_erase.1 m2).1, fun h'' => ne ?_⟩
      exact SevenLastManyLeader.closest_one tm D.even (D.lead' t).1 h'.1 h''.1 (h'.2.2 g' h''.1 h''.2.1) (h''.2.2 g h'.1 h'.2.1)
    · exact ⟨g, (Finset.mem_erase.1 m1).2, (Finset.mem_erase.1 m1).1, h'⟩
  obtain ⟨fg, og⟩ := mem_half.1 hg
  have before : ∀ i ∈ halfOf (plc r α c t) b, i ≠ ν → w.1.col i < w.1.col j := fun i hi ne => by
    have h1 := hν i hi ne
    rw [(half i hi).2] at h1
    exact perchFirmLeft_before (X := X) (by linarith) (h.rows i hi).2
  have V : PerchFirmLeftDive r α c b b' l l' j k g X (X - deep (plc r α c t) w.1.col b' j) t :=
    ⟨K₀, ⟨home, aim⟩, lo, hue, gk, inner_of tm fg, og, half k hk, half g hg, ⟨(h.rows k hk).2, kl⟩, ⟨(h.rows g hg).2, ng⟩,
      (em (k = ν)).symm.imp (before k hk) fun h1 => before g hg fun h2 => gk (h2.trans h1.symm), perchFirmLeft_call D tm (mem_half.1 h.mem).1 hue, ⟨by rw [home', offs_base D.b0'], inw.le⟩⟩
  exact V.ends O n8 hH hN hJ (epochs_fewer hE (by unfold calmEpochs; omega))

/-! ## 4. What is left -/

/-- **What is left of `Perch`, a condition on the state at `t` only**: `PerchFirm`, and `l` has another colour than `j`, or it is above the row of `j` and its target is not under it. -/
def PerchFirmHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  PerchFirm r α c b b' j X t ∧ (w.1.col l ≠ w.1.col j ∨ (rowOf w.1.col X j < (plc r α c t l).2 ∧ rowOf w.1.col X j ≤ (tgt r α c t l).2))

/-- **It is part of the residual of 8072.** -/
theorem PerchFirmHigh.left (h : PerchFirmHigh r α c b b' l j X t) : PerchFirmLeft r α c b b' l l' j X t :=
  ⟨h.1, fun V => h.2.elim (fun h1 => h1 V.hue) fun h1 => by have := V.rest.1; linarith [h1.1]⟩

/-- **The cases that are left**: `l` has another colour than `j`, and looks at `t`; or it has this colour and is above the row of `j`, its target not under it: it is at `X`, or lower, and then `j` is exactly `1/4` above its row. -/
theorem PerchFirmHigh.cases (h : Perch r α c b b' l l' j X t) (S : PerchFirmHigh r α c b b' l j X t) :
    (w.1.col l ≠ w.1.col j ∧ r.Looks t l) ∨ (w.1.col l = w.1.col j ∧ rowOf w.1.col X j ≤ (tgt r α c t l).2 ∧
      ((plc r α c t l).2 = X ∨ (gap w.1.col (plc r α c t) X j = 1 / 4 ∧ rowOf w.1.col X j < (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ X))) := by
  by_cases hue : w.1.col l = w.1.col j
  swap
  · exact .inl ⟨hue, h.hue.resolve_left hue⟩
  obtain ⟨h1, h2⟩ := S.2.resolve_left fun h' => h' hue
  refine .inr ⟨hue, h2, ?_⟩
  rcases h.lead with h3 | h3 | ⟨h3, -, h4⟩
  exacts [.inl h3, absurd h3 h1.ne', .inr ⟨h3, h1, h4⟩]

/-- **`PerchFirm` at a first last step, with `Early`: over in time or `PerchFirmHigh`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchFirmHigh (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (E : Early r α c b b' t) (P : PerchFirm r α c b b' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchFirmHigh r α c b b' l j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  refine .inr ⟨P, or_iff_not_imp_left.2 fun hue => ?_⟩
  have key := perchFirmLeft_ends ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hH hN hJ K st first hE home home' inw h P E (not_not.1 hue)
  have rj := (SevenLastHomeInNearCalm.calm_row w.1.col X j).trans (by linarith : X - 1 - 1 / 2 ≤ X)
  refine ⟨lt_of_le_of_ne ?_ fun h1 => key (.inl h1.symm), not_lt.1 fun h1 => key (.inr h1)⟩
  rcases h.lead with h1 | h1 | ⟨-, h1, -⟩
  exacts [by rw [h1]; exact rj, h1.ge, h1]

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchFirmHigh`. -/
structure InPerchFirmHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchFirmHigh r α c b b' l j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`. -/
def HomePerchFirmHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchFirmHigh r α c b b' l l' X t)

/-- It is part of `HomePerchFirmLeft`. -/
theorem HomePerchFirmHigh.left (h : HomePerchFirmHigh r α c b b' l l' t) : HomePerchFirmLeft r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.left⟩⟩⟩]

/-- `HomePerchFirmLeft` at the first last step: over in time or `HomePerchFirmHigh`. -/
theorem over_or_firmHigh (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchFirmLeft r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchFirmHigh r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchFirmHigh D n8 hF hH hN hJ K st first hE home home' h.old.old.old.old.old.old.old.old.old.inw hP h4 h5.firm).imp id fun h6 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h6⟩⟩⟩

/-- **Case B with both leaders home, reduced to `PerchFirmHigh`**: `crestEpochs + calmEpochs` epochs, as many as for `HomePerchFirmLeft`. -/
theorem over_or_homePerchFirmHigh (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1) + calmEpochs J N) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchFirmHigh r α c b b' l l' t ∨ HomePerchFirmHigh r α c b' b l' l t := by
  have E2 : r.EpochsBetween (calmEpochs J N) t T := epochs_fewer hE (by omega)
  rcases over_or_homePerchFirmLeft D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_firmHigh D n8 hF hH hN hJ K st first E2 home home' h).imp id .inl
  · exact (over_or_firmHigh D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E2 home' home h).imp id .inr

end time

end SevenLastHomeInPerchFirmLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
