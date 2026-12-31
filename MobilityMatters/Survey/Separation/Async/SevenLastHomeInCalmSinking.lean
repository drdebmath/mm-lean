module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInNearCalm

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Perch` without `Clear` is over in time

Hub task 8038, after 8009 (`SevenLastHomeInNearCalm.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task in full, and nothing on item (2).  `Perch` is **not** removed.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside; `j` is the farthest follower of the half of `l'`, `0` to `1/4` above its row, and the others of this half are its *companions*.  *Row* means the row under `X`; a later rank means a lower row; `R` is the row of `j`.
8009 left `PerchSinking`: some companion is shallow, and `Clear` with `Snug`, or **`CalmSinking`**: both leaders have the colour of `j`, no other follower has it, every follower but `j` rests exactly on its row, `l` sinks on its base column from an old look, from `R` or above it to a target under `R`, and some companion of `j` has a later rank than `j`.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`sinking_ends`**: `Perch` at `t` and `Clear` fails: the start is over within `calmEpochs J N` epochs (the bound of 8009).  So `CalmSinking`, and with it `NearCalm` of 7986, is over in time.
* **`PerchClear`**, `HomePerchClear`: the residual of 8009 without `CalmSinking`.  It is part of the old one (`PerchClear.sinking`, `HomePerchClear.sinking`), and what is taken out is over in time.
* **`over_or_homePerchClear`** puts it into the residual of case B, with `crestEpochs + calmEpochs` epochs, as many as in 8009.

## Why

* **What stays** (`SinkBase`, one event: `SinkBase.next`, as in 8009).  Every follower but `j` rests on its row for ever, `l` stays on its base column, and no leader aims outside.  The rows of two followers of the half of `l` are above `R` (in `sinking_ends` those of the whole half are), for `l` sinks from a look at which it was at most `3/4` higher than this half (`calm_lead`).
* **While `l` is under `R`, `l'` is blind** (`sinking_hidden`).  In a final phase for the level `X` a leader of the colour of `j` on its base column is on `R`, at `X` or between; in a service it is at the level, and here its own half would be above it.
* **First phase** (`SinkDown`): until `l` is under `R` it does not look.  `l'` stays up, unless it looks from its base column at a moment when `l` is exactly on `R`; it may then be called down (`sinking_called`), and the third phase begins.
* **Second phase** (`SinkUnder`): `l` is under `R` and `l'` is up.  At each look `l` stays or sinks (`sinking_look`), so `l'` is blind for ever.
* **Third phase** (`SinkHome`): `l'` is on its base column between `R` and the height it had, and does not rise.  A good look can lift `l` only when `l'` is exactly on `R` and `j` is exactly `1/4` above `R`.  Then `j` holds this call as long as `l` is under `R`, and `l'` stays on `R`; at the event at which `l` reaches `R` everybody is at rest and both leaders are on their row, so the start is over (`sinking_done`).  In a run that is not over, `l` is thus under `R` for ever once it is there, and `l'` is blind.
* **The end.**  A leader that is blind for ever ends the start (`SevenLastHomeAlone.blind_over`).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).
*Team* is `tm : Team`, *Even* is `ho` (`n` even).  *Places* is `C : CalmAt`.  *Pair* is `hk`, `hk'`, `ne` (two followers of the half of `l`).  *`l` home* is `hl` (`l` is on its base column), *Half* is `half` (the row of the first follower of Pair is above `R`).  *Calm* is `hc : Cells`, `n6 : 6 ≤ n`, `hH`, `hW` (no `HomeX`, no `WaitX` at any height).
*Look* is `hT : Turn` (what the robot does) or `hl : r.Looks`, *Good* is `hS : Snd` (its view is good).  *Base* is `S : SinkBase`, and `hq` is `¬ q` (`j` is not firm).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchClear`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs + calmEpochs` | PROVED: over in time, or `HomePerchClear` for one of the two leaders |
| `over_or_clear` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `calmEpochs`, Home, `h : HomePerchSinking` | PROVED: over in time, or `HomePerchClear` |
| `over_or_perchClear` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `h' : PerchSinking` | PROVED: over in time, or `PerchClear` |
| `HomePerchClear.sinking`, `PerchClear.sinking` | `h` (the state) | PROVED: `HomePerchSinking`, `PerchSinking` |
| **`sinking_ends`** | Open, `8 ≤ n`, Bounds, Rooted, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `no` (not `Clear`) | PROVED: impossible, so the start is over by `T` |
| **`SinkDown.ends`** | Open, `8 ≤ n`, Bounds, `hq`, `S : SinkDown`, `hE` with `calmEpochs` | PROVED: impossible |
| `SinkHome.ends` | Open, `8 ≤ n`, Bounds, `hq`, `S : SinkHome`, `hE` with `1 + blindEpochs + tailEpochs` | PROVED: impossible |
| `SinkUnder.ends` | Open, `8 ≤ n`, Bounds, `hq`, `S : SinkUnder`, `hE` with `blindEpochs + tailEpochs` | PROVED: impossible |
| `sinking_blind_ends` | Open, `8 ≤ n`, Bounds, `S` (from `t` to `T` always Base, and `l` under `R`), `hE` with `blindEpochs` | PROVED: impossible |
| `SinkDown.next` | Open, `8 ≤ n`, Bounds, `hq`, `S : SinkDown`, `hE` with `tailEpochs` from `t + 1` | PROVED, one event: one of the three phases |
| **`SinkHome.next`** | Open, `8 ≤ n`, Bounds, `hq`, `S : SinkHome`, `hE` with `tailEpochs` from `t + 1` | PROVED, one event: the phase again, and `l` stays under `R` if it was |
| `SinkUnder.next` | Open, `8 ≤ n`, Bounds, `hq`, `S : SinkUnder`, `hE` with `tailEpochs` from `t + 1` | PROVED, one event: the phase again |
| `SinkBase.next` | Open, `8 ≤ n`, Bounds, `hq`, Base, `hE` with `tailEpochs` from `t + 1` | PROVED, one event: Base again |
| `SinkBase.sinks` | Open, `8 ≤ n`, `ht`, Base, `lo` (`l` is under `R`), Look for `l` | PROVED, one look: the target of `l` is under `R`, or not above it with `l'` on `R` and `j` exactly `1/4` above |
| `SinkBase.keeps` | Open, `8 ≤ n`, `ht`, Base, `up` (`l'` is not under `R`), Look for `l'`, not Good | PROVED, one look: `l'` keeps its height |
| `SinkBase.blind` | Base, Duo, `8 ≤ n`, `lo` | PROVED: `l'` has no good view |
| `SinkBase.at_`; `SinkBase.two`; `SinkBase.out` | Base, Duo, `8 ≤ n`; Base; Base, Duo | PROVED: `CalmAt`; two followers in the half of `l`, the first one above `R`; no leader is outside |
| `sinking_turn` | Places, Team, Even, `home` (each leader is on its base column), `hY` (`j` reads the level `X` only), `lo` (`l` is not above `R`), `J` (`j` is not above `R`; or `l` is under `R` and `l'` on it), Look for `j` | PROVED, one look: `J` again, for the target too |
| `sinking_done` | Places, Team, `pl`, `pl'` (both leaders are on their base columns at `R`) | PROVED, one state: in order, everybody at rest |
| `sinking_called` | Places, Team, Calm, Even, Pair, `l` home, `eq` (`l` is on `R`), Half, `hl'` (`l'` is on its base column), `up`, Look and Good for `l'` | PROVED, one look: `l'` stays on its base column, does not rise, and does not aim under `R` |
| `sinking_look` | Places, Team, Calm, Even, Pair, `l` home, `lo` (`l` is under `R`), Half, Look and Good for `l` | PROVED, one look: `l` stays; or it does not aim over `R`, `l'` is on `R` and `j` exactly `1/4` above it |
| **`sinking_hidden`** | Places, Team, Even, Pair, `l` home, `lo` (`l` is under `R`), Half | PROVED, one state: `l'` has no good view |
| `sinking_final` | Places, Team, Even, Pair, `l` home, `lo` (`l` is not above `R`), Half, `hp` (`p` is a leader), Good for `p` | PROVED, one view: a final phase for the level `X` |
| `sinking_rows_ne` | `h` (two colours) | PROVED: two rows |
| `SinkBase`, `SinkDown`, `SinkUnder`, `SinkHome`, `PerchClear`, `InPerchClear`, `HomePerchClear` | | DEFINED |

Changed by hub task 8053 (`SevenLastHomeInPerchClear.lean`): Half and the field `SinkBase.half` asked for the whole half of `l` above `R`; one follower and two followers are enough.  The statements about `Perch` are as before.
No computation and no simulation was made for this file (0 CPU-minutes).  Repeated here: `SinkBase.next`, `SinkBase.out`, `SinkBase.two` and `SinkBase.at_` follow the proofs for `CalmRun` in `SevenLastHomeInNearCalm.lean`, which ask for more than holds here; so do the steps of `j` and `l'` in `SinkDown.next`, and the first lines of `sinking_ends` follow `calm_ends`.

## Not covered here

* **`PerchClear`**: `Clear` with `Snug`, some companion of `j` shallow, item (2) of the task, exactly as 7957, 7986 and 8009 left it.  Nothing is proved here for it: not that it ends, nor that it is impossible, and no run that is never over is given.
* **Whether an admitted run reaches `PerchClear`, or a state that is taken out here**: not treated.  It is not proved that a state taken out here is not over at `t`, and strictness of the inclusion in `HomePerchSinking` has no witness in Lean.
* **A foreign colour is read** (`Foreign`), and **the target of `l'` outside** (`OutRest`): kept in `HomePerchClear` as they are.
* **A leader off its base column at `t`** (with `Drift`); case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInCalmSinking

open SevenLastHomeInNearCalm (CalmAt CalmRun CalmSinking PerchSinking HomePerchSinking calm_row calm_whole calm_seen calm_way_zero calm_look_why calm_over calm_col calm_stout calm_quiet calm_read
  calm_lead tailEpochs blindEpochs calmEpochs over_or_homePerchSinking)

/-! ## 1. One state, `l` on its base column at the row of `j` or under it -/

section state

open Service (InOrder)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd)
open SevenSeenInside (seenBy)
open SevenLastFalls (Views)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g j k k' l l' p : Fin n} {b b' β X ρ : ℝ} {z : ℝ × ℝ}

/-- Rows of two colours are different. -/
theorem sinking_rows_ne (h : col f ≠ col g) : rowOf col X f ≠ rowOf col X g := fun e' => h <| by
  unfold rowOf row at e'
  have : (rk (palette col) (col f) : ℝ) = rk (palette col) (col g) := by linarith
  exact rk_inj (mem_palette col f) (mem_palette col g) (by exact_mod_cast this)

/-- **`l` on its base column, at the row of `j` or under it, and its half above that row: a good view of either leader is a final phase of the level `X`.** -/
theorem sinking_final (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (ho : ¬ Odd n) (hk : Foll n (x k).1 ∧ Own b (x k).1) (hk' : Foll n (x k').1 ∧ Own b (x k').1) (ne : k ≠ k')
    (hl : (x l).1 = b) (lo : (x l).2 ≤ rowOf col X j) (half : rowOf col X j < rowOf col X k) (hp : Leads x β p) (hS : Snd col x p) :
    ∃ a ∈ palette col, InFinal n (palette col) (seenBy col x p a) X := by
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => tm.not_foll hp (h ▸ hf)
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (seenBy col x p a) Ξ ∨ InFinal n (palette col) (seenBy col x p a) Ξ := hI
  rcases hI with hI | hI
  · exfalso
    obtain ⟨S, -⟩ := SevenSeenService.serve_of tm hp hI
    have top : (x l).2 = Ξ := by
      obtain ⟨f, hf, of, s, -, -, -, -, -, ex, -⟩ := S.lead b l C.lead
      have := calm_way_zero tm C.lead.1 hf of (by rw [← ex]; exact hl)
      rw [ex, this, onWay_zero]
    have r := (C.rows k hk.1 fun h => C.own tm (h ▸ hk.2)).2
    have r1 := half
    rcases (S.foll k hk.1).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
    · linarith
    · have := calm_row col Ξ k; linarith
    · linarith
  · have hI' := hI
    rw [calm_seen] at hI'
    obtain rfl := C.final_level tm ho hk hk' ne (fun f hf => ite_eq_right (nl hf)) hI'
    exact ⟨a, ha, hI⟩

/-- **While `l` is under the row of `j` on its base column, `l'` has no good view**, wherever it is. -/
theorem sinking_hidden (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (ho : ¬ Odd n) (hk : Foll n (x k).1 ∧ Own b (x k).1) (hk' : Foll n (x k').1 ∧ Own b (x k').1) (ne : k ≠ k')
    (hl : (x l).1 = b) (lo : (x l).2 < rowOf col X j) (half : rowOf col X j < rowOf col X k) : ¬ Snd col x l' := fun hS => by
  have ll : l ≠ l' := fun h => C.ne (tm.lead_base C.lead (h ▸ C.lead'))
  obtain ⟨a, ha, hI⟩ := sinking_final C tm ho hk hk' ne hl lo.le half C.lead' hS
  have r := calm_row col X j
  rcases C.place tm C.lead' ha hI C.lead hl with ⟨f, -, hc, h⟩ | h | ⟨h, -⟩
  · rw [ite_eq_right ll] at hc
    have : rowOf col X f = rowOf col X j := by unfold rowOf; rw [hc, C.hue.1]
    linarith
  · linarith
  · linarith [h.1]

/-- **A good look of `l` under the row of `j`**: it stays; or it goes up, not over this row, and then `l'` is exactly on this row and `j` is exactly `1/4` above it. -/
theorem sinking_look (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (hc : Settle.Cells x e) (n6 : 6 ≤ n) (ho : ¬ Odd n) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H)
    (hk : Foll n (x k).1 ∧ Own b (x k).1) (hk' : Foll n (x k').1 ∧ Own b (x k').1) (ne : k ≠ k') (hl : (x l).1 = b) (lo : (x l).2 < rowOf col X j)
    (half : rowOf col X j < rowOf col X k) (hT : Turn col x l ρ z) (hS : Snd col x l) :
    z = x l ∨ (z.2 ≤ rowOf col X j ∧ (x l').2 = rowOf col X j ∧ (x j).2 = rowOf col X j + 1 / 4) := by
  have r := calm_row col X j
  have ll : l' ≠ l := fun h => C.ne (tm.lead_base C.lead (h ▸ C.lead'))
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ l := fun hf h => tm.not_foll C.lead (h ▸ hf)
  obtain ⟨a, ha, hI⟩ := sinking_final C tm ho hk hk' ne hl lo.le half C.lead hS
  have hex := SevenLooseInner.row_ex tm hc n6 ho C.lead hI
  have hI' := hI
  rw [calm_seen] at hI'
  obtain ⟨d, hd, hN, -⟩ := id hS
  obtain ⟨zt, γ, g0, g1, ez, -, h⟩ := SevenSeenOver.lead_go tm ho C.lead hT hH hW (fun b l hl => (hN b hl.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) hl.2).2) ha hI hex
  rcases h with ⟨h | ⟨β, P, hP, hb, h⟩, -⟩ | ⟨-, z1, ⟨f, hf, h, z2⟩ | ⟨-, ⟨h, -⟩ | ⟨h, h'⟩⟩⟩
  · exact absurd hl h
  · obtain ⟨-, rfl⟩ := (C.third β P hP).resolve_left fun h => hb h.1
    exact absurd C.hue.2.symm (h j C.fj.1)
  · right
    obtain rfl : f = j := by
      by_contra fj
      have g0 : gap col x X f = 0 := by unfold gap; rw [(C.rows f hf fj).2]; ring
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [g0] at h <;> norm_num at h
    have g2 := (h.resolve_left fun h => C.own tm h.1).2
    refine ⟨?_, C.turn (fun f hf => ite_eq_right (nl hf)) hI' ((ite_eq_right ll).trans C.hue.2) (by rw [g2]; norm_num), by unfold gap at g2; linarith⟩
    rw [ez]; unfold partWay; simp only; rw [z2]
    nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 lo.le)]
  · left; rw [ez, h]; unfold partWay; ext <;> simp
  · exfalso
    rcases C.place tm C.lead ha hI C.lead hl with ⟨f, hf, -, h1⟩ | h1 | ⟨h1, -⟩
    · exact h' _ (rk_pos (mem_palette col f)) (rk_le _ _) h1
    · linarith
    · linarith [h1.1]

/-- **A good look of `l'` on its base column, not under the row of `j`, while `l` is exactly on this row**: it stays on its base column and does not rise, and it stays at this row or above it. -/
theorem sinking_called (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (hc : Settle.Cells x e) (n6 : 6 ≤ n) (ho : ¬ Odd n) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H)
    (hk : Foll n (x k).1 ∧ Own b (x k).1) (hk' : Foll n (x k').1 ∧ Own b (x k').1) (ne : k ≠ k') (hl : (x l).1 = b) (eq : (x l).2 = rowOf col X j)
    (half : rowOf col X j < rowOf col X k) (hl' : (x l').1 = b') (up : rowOf col X j ≤ (x l').2) (hT : Turn col x l' ρ z) (hS : Snd col x l') :
    z.1 = b' ∧ rowOf col X j ≤ z.2 ∧ z.2 ≤ (x l').2 := by
  obtain ⟨a, ha, hI⟩ := sinking_final C tm ho hk hk' ne hl eq.le half C.lead' hS
  have hex := SevenLooseInner.row_ex tm hc n6 ho C.lead' hI
  obtain ⟨d, hd, hN, -⟩ := id hS
  obtain ⟨zt, γ, g0, g1, ez, -, h⟩ := SevenSeenOver.lead_go tm ho C.lead' hT hH hW (fun b l hl => (hN b hl.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) hl.2).2) ha hI hex
  have stay : zt = x l' → z.1 = b' ∧ rowOf col X j ≤ z.2 ∧ z.2 ≤ (x l').2 := fun h => by
    have : z = x l' := by rw [ez, h]; unfold partWay; ext <;> simp
    rw [this]; exact ⟨hl', up, le_rfl⟩
  rcases h with ⟨h | ⟨β, P, hP, hb, h⟩, -⟩ | ⟨-, z1, ⟨f, hf, h, z2⟩ | ⟨no, ⟨h, -⟩ | ⟨h, h'⟩⟩⟩
  · exact absurd hl' h
  · obtain ⟨-, rfl⟩ := (C.third β P hP).resolve_right fun h => hb h.1
    exact absurd C.hue.1.symm (h j C.fj.1)
  · obtain rfl : f = j := by
      by_contra fj
      have g0 : gap col x X f = 0 := by unfold gap; rw [(C.rows f hf fj).2]; ring
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [g0] at h <;> norm_num at h
    rw [ez]; unfold partWay; simp only; rw [z1, z2, hl']
    refine ⟨by ring, ?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 up)]
    · nlinarith [mul_nonneg g0 (sub_nonneg.2 up)]
  · exact stay h
  · rcases C.place tm C.lead' ha hI C.lead' hl' with ⟨f, hf, -, h1⟩ | h1 | ⟨-, -, h2⟩
    · exact absurd h1 (h' _ (rk_pos (mem_palette col f)) (rk_le _ _))
    · exact stay (Prod.ext (z1.trans hl'.symm) (h.trans h1.symm))
    · exact absurd ⟨j, C.fj.1, h2⟩ no

/-- **Both leaders exactly on their row, all followers but `j` too, and all rest: a final phase**, wherever `j` is within `1/4` of its row. -/
theorem sinking_done (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (pl : x l = (b, rowOf col X j)) (pl' : x l' = (b', rowOf col X j)) : InOrder col x x X := by
  have el : rowOf col X l = rowOf col X j := by unfold rowOf; rw [C.hue.1]
  have el' : rowOf col X l' = rowOf col X j := by unfold rowOf; rw [C.hue.2]
  have only : ∀ {f}, Foll n (x f).1 → gap col x X f ≠ 0 → f = j := fun hf h => by
    by_contra fj; exact h (by unfold gap; rw [(C.rows _ hf fj).2]; ring)
  have gj : |gap col x X j| ≤ 1 / 4 := abs_le.2 ⟨by unfold gap; linarith [C.strip.1], by unfold gap; linarith [C.strip.2]⟩
  have done : ∀ β p, Leads x β p → LeadDone col x x X β p := fun β p hp => by
    rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨j, C.fj.1, C.hue.1.symm⟩, by rw [el, pl], rfl⟩
    · exact ⟨⟨j, C.fj.1, C.hue.2.symm⟩, by rw [el', pl'], rfl⟩
  have caller : ∀ β p, Leads x β p → Caller col x β p j := fun β p hp => ⟨C.fj.1, by rcases C.third β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [C.hue.1.symm, C.hue.2.symm], fun f hf hc => by
    by_cases fj : f = j
    · rw [fj]
    · refine absurd (hc.trans ?_) (C.rows f hf fj).1
      rcases C.third β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [C.hue.1, C.hue.2]⟩
  have who : gap col x X j ≠ 0 → ∃ β p, Leads x β p ∧ Caller col x β p j ∧ Towards x β j (gap col x X j) := fun h => by
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨b', l', C.lead', caller _ _ C.lead', .inl ⟨h, C.fj.2⟩⟩
    · exact ⟨b, l, C.lead, caller _ _ C.lead, .inr ⟨h, C.own tm⟩⟩
  refine ⟨.inr ⟨fun f hf => ?_, fun f hf h => ?_, fun f hf h => ?_, fun f hf _ β p hp _ _ => done β p hp, fun β p hp => .inl (done β p hp), fun f hf h => ?_⟩, fun β p hp h => ?_⟩
  · by_cases h : gap col x X f = 0
    · rw [h]; norm_num
    · obtain rfl := only hf h; exact ⟨rfl, gj, gj⟩
  · obtain rfl := only hf h
    obtain ⟨β, p, h1, h2, h3⟩ := who h
    exact ⟨β, p, h1, h2, h3, fun _ => done β p h1⟩
  · obtain rfl := only hf h
    obtain ⟨β, p, h1, h2, h3⟩ := who h
    exact ⟨β, p, h1, h2, h3, fun h' => absurd h' (by rw [sq]; exact lt_irrefl _)⟩
  · obtain rfl := only hf (h.elim id id)
    exact ⟨fun f' hf' h' => by rw [only hf' (h'.elim id id)], fun β p hp => ⟨fun _ => done β p hp, fun _ => .inr (done β p hp)⟩⟩
  · refine absurd ?_ (h j C.fj.1)
    rcases C.third β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [C.hue.1.symm, C.hue.2.symm]

/-- **One look of `j`, both leaders on their base columns, `l` at the row of `j` or under it.**  Before the look `j` is not above its row, or `l'` is on this row and `l` under it; so it is after the look, and in the second case `j` does not sink. -/
theorem sinking_turn (C : CalmAt x col b b' l l' j X) (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hY : ∀ a Y, Views col x j a Y → Y = X) (lo : (x l).2 ≤ rowOf col X j)
    (J : (x j).2 ≤ rowOf col X j ∨ ((x l).2 < rowOf col X j ∧ (x l').2 = rowOf col X j)) (hT : Turn col x j ρ z) :
    ((x j).2 ≤ rowOf col X j ∧ z.2 ≤ rowOf col X j) ∨ ((x l).2 < rowOf col X j ∧ (x l').2 = rowOf col X j ∧ (x j).2 ≤ z.2) := by
  have r := calm_row col X j
  rcases calm_look_why tm ho C.fj.1 hT home with h | ⟨a, Y, V, γ, s, g0, g1, ez, hs⟩
  · rw [h]; exact J.imp (fun h => ⟨h, h⟩) fun h => ⟨h.1, h.2, le_rfl⟩
  obtain rfl := hY a Y V
  obtain rfl := SevenLastHomeInUnmarked.own_colour V.mem C.strip V.own.1
  have cl : ∀ β, SevenLastDown.Closest x col (col j) j β := fun β f fj hf hc => absurd hc (C.rows f hf fj).1
  have ez : z.2 = (x j).2 + γ * (rowOf col Y j + s - (x j).2) := ez
  have under : s ≤ 0 → (x j).2 ≤ rowOf col Y j → z.2 ≤ rowOf col Y j := fun s0 h => by
    rw [ez]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h), mul_nonneg g0 (neg_nonneg.2 s0)]
  rcases hs with ⟨rfl, ⟨β, p, hp, hc, op, h, -⟩, -⟩ | ⟨rfl, h⟩ | ⟨rfl, ⟨β', q, hq, hc, -⟩ | h⟩
  · have h : (x l').2 ≠ rowOf col Y j := by
      rcases C.third β p hp with ⟨rfl, -⟩ | ⟨-, rfl⟩
      exacts [absurd op (C.own tm), h]
    have h1 := J.resolve_right fun h' => h h'.2
    exact .inl ⟨h1, under (by norm_num) h1⟩
  · have h : (x l').2 = rowOf col Y j := h b' l' C.lead' C.hue.2 C.fj.2 (cl b')
    rcases lo.lt_or_eq with lt | eq
    · refine .inr ⟨lt, h, ?_⟩
      rw [ez]; nlinarith [mul_nonneg g0 (by linarith [C.strip.2] : 0 ≤ rowOf col Y j + 1 / 4 - (x j).2)]
    · have h1 := J.resolve_right fun h' => h'.1.ne eq
      refine .inl ⟨h1, not_lt.1 fun pos => ?_⟩
      have hl := home b l C.lead
      have hO := SevenLastHeld.order_look tm (sinking_done C tm (Prod.ext hl eq) (Prod.ext (home b' l' C.lead') h)) hT rfl
      have gy : gap col (Function.update x j z) Y j = z.2 - rowOf col Y j := by unfold gap; rw [Function.update_self]
      have gx : gap col x Y j ≤ 0 := by unfold gap; linarith
      rcases hO.1 with ⟨S, -⟩ | F
      · obtain ⟨f, hf, of, s, -, -, -, -, -, ex, -⟩ := S.lead b l C.lead
        have := calm_way_zero tm C.lead.1 hf of (by rw [← ex]; exact hl)
        have : (x l).2 = Y := by rw [ex, this, onWay_zero]
        linarith
      · obtain ⟨β, p, hp, -, tw, w⟩ := F.out j C.fj.1 (by rw [gy]; linarith)
        have w := (w (by rw [gy]; nlinarith)).resolve_left ho
        rcases C.third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := congrArg Prod.snd w.1
          simp only at this; linarith
        · have := congrArg Prod.snd w.1
          simp only at this; linarith
  · rcases C.third β' q hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd C.hue.1 hc.ne
    · exact absurd C.hue.2 hc.ne
  · have h : (x l).2 = rowOf col Y j := h b l C.lead C.hue.1 (cl b)
    have h1 := J.resolve_right fun h' => h'.1.ne h
    exact .inl ⟨h1, under le_rfl h1⟩

end state

/-! ## 2. One event -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLastFalls (Views)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastManyEightRest (Off restEpochs)
open SevenLastHomeInUnmarked (look_called)
open SevenLastHomeInStalled (in_team)
open SevenLastHomeInPerchUnclear (unclear_home)
open SevenLastHomeInPerchNear (NearCore)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g i j k k' : Fin w.1.n} {q : Prop} {t T N J : ℕ}

/-- **What holds in all three phases**: every follower but `j` rests exactly on its row; `l` and its target are on its base column; `l'` and its target are not outside; the rows of two followers of the half of `l` are above the row of `j`, and some follower has a later rank than `j`. -/
structure SinkBase (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (q : Prop) (X φ : ℝ) (t : ℕ) : Prop where
  core : ∀ k, Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → NearCore r α c b b' l l' j k q X φ t
  hue : w.1.col l = w.1.col j ∧ w.1.col l' = w.1.col j
  rows : ∀ g, Inner w.1.n (plc r α c t g).1 → g ≠ j → w.1.col g ≠ w.1.col j ∧ (plc r α c t g).2 = rowOf w.1.col X g ∧ (tgt r α c t g).2 = rowOf w.1.col X g
  base : (plc r α c t l).1 = b ∧ (tgt r α c t l).1 = b
  inn : offs b' (plc r α c t l').1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0
  half : ∃ k k', k ≠ k' ∧ (Inner w.1.n (plc r α c t k).1 ∧ Own b (plc r α c t k).1 ∧ rowOf w.1.col X j < rowOf w.1.col X k) ∧ (Inner w.1.n (plc r α c t k').1 ∧ Own b (plc r α c t k').1 ∧ rowOf w.1.col X j < rowOf w.1.col X k')
  mate : ∃ g, Inner w.1.n (plc r α c t g).1 ∧ g ≠ j ∧ rowOf w.1.col X g < rowOf w.1.col X j

/-- **First phase**: `l` is on its way down, not yet under the row of `j`, and `l'` is up. -/
structure SinkDown (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (q : Prop) (X φ : ℝ) (t : ℕ) : Prop extends SinkBase r α c b b' l l' j q X φ t where
  sink : (tgt r α c t l).2 < rowOf w.1.col X j ∧ rowOf w.1.col X j ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 < X
  up : (X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 1 / 3 ≤ (tgt r α c t l').2) ∧ φ ≤ (plc r α c t l').2 ∧ φ ≤ (tgt r α c t l').2
  aim : (tgt r α c t j).2 ≤ (plc r α c t j).2 ∧ (rowOf w.1.col X j < (plc r α c t j).2 → (tgt r α c t l').2 < X)

/-- **Second phase**: `l` is under the row of `j` and `l'` is up. -/
structure SinkUnder (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (q : Prop) (X φ : ℝ) (t : ℕ) : Prop extends SinkBase r α c b b' l l' j q X φ t where
  low : (plc r α c t l).2 < rowOf w.1.col X j ∧ (tgt r α c t l).2 < rowOf w.1.col X j
  up : X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 1 / 3 ≤ (tgt r α c t l').2

/-- **Third phase**: `l'` is on its base column, not under the row of `j`, and does not rise; `l` is at this row or under it, and aims under it, unless it is called up: then `l'` is on this row and `j` exactly `1/4` above it.
`j` is not above its row, nor is its target; or `l'` is on this row, `l` under it, and `j` does not sink. -/
structure SinkHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (q : Prop) (X φ : ℝ) (t : ℕ) : Prop extends SinkBase r α c b b' l l' j q X φ t where
  home : (plc r α c t l').1 = b' ∧ (tgt r α c t l').1 = b'
  down : rowOf w.1.col X j ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ (plc r α c t l').2
  low : (plc r α c t l).2 ≤ rowOf w.1.col X j ∧ ((tgt r α c t l).2 < rowOf w.1.col X j ∨
    ((plc r α c t l).2 < rowOf w.1.col X j ∧ (tgt r α c t l).2 ≤ rowOf w.1.col X j ∧ (plc r α c t l').2 = rowOf w.1.col X j ∧ (plc r α c t j).2 = rowOf w.1.col X j + 1 / 4))
  turn : ((plc r α c t j).2 ≤ rowOf w.1.col X j ∧ (tgt r α c t j).2 ≤ rowOf w.1.col X j) ∨
    ((plc r α c t l).2 < rowOf w.1.col X j ∧ (plc r α c t l').2 = rowOf w.1.col X j ∧ (plc r α c t j).2 ≤ (tgt r α c t j).2)

theorem SinkBase.out (S : SinkBase r α c b b' l l' j q X φ t) (D : Duo r α c e b b' l l') : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
  rintro ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.base.1, offs_base D.b0] at h; exact lt_irrefl _ h
  · exact absurd h (not_lt.2 S.inn.1)

/-- Two followers of the half of `l`, the first one with its row above the row of `j`. -/
theorem SinkBase.two (S : SinkBase r α c b b' l l' j q X φ t) :
    ∃ k k', k ≠ k' ∧ (Foll w.1.n (plc r α c t k).1 ∧ Own b (plc r α c t k).1) ∧ (Foll w.1.n (plc r α c t k').1 ∧ Own b (plc r α c t k').1) ∧ rowOf w.1.col X j < rowOf w.1.col X k := by
  obtain ⟨k, k', ne, ⟨i1, o1, h1⟩, ⟨i2, o2, -⟩⟩ := S.half
  exact ⟨k, k', ne, ⟨i1.foll, o1⟩, ⟨i2.foll, o2⟩, h1⟩

theorem SinkBase.at_ (S : SinkBase r α c b b' l l' j q X φ t) (D : Duo r α c e b b' l l') (_n8 : 8 ≤ w.1.n) : CalmAt (plc r α c t) w.1.col b b' l l' j X := by
  have tm := in_team D (S.out D)
  obtain ⟨k, -, -, hk, -⟩ := S.two
  have K := S.core k (inner_of tm hk.1) hk.2
  obtain ⟨⟨ij, -, -, -⟩, ⟨sj, -⟩, -⟩ := K.pair
  exact ⟨D.lead t, D.lead' t, fun β p h => D.third h, D.ne, S.hue, ⟨ij.foll, K.oj⟩, fun k hk kj => ⟨(S.rows k (inner_of tm hk) kj).1, (S.rows k (inner_of tm hk) kj).2.1⟩, sj⟩

/-- **`l` under the row of `j`: `l'` is blind.** -/
theorem SinkBase.blind (S : SinkBase r α c b b' l l' j q X φ t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (lo : (plc r α c t l).2 < rowOf w.1.col X j) : ¬ Snd w.1.col (plc r α c t) l' := by
  have tm := in_team D (S.out D)
  obtain ⟨k, k', ne, hk, hk', half⟩ := S.two
  exact sinking_hidden (S.at_ D n8) tm D.even hk hk' ne S.base.1 lo half

/-- **One event of the common part**, if enough epochs are left (as in `CalmRun.next`): all followers but `j` go on resting, and no leader aims outside. -/
theorem SinkBase.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hq : ¬ q) (S : SinkBase r α c b b' l l' j q X φ t) (hE : r.EpochsBetween (tailEpochs J N) (t + 1) T) : SinkBase r α c b b' l l' j q X φ (t + 1) := by
  have D := O.duo
  have tT : t + 1 ≤ T := epochs_le hE
  have ht : t ≤ T := by omega
  have E1 : r.EpochsBetween (1 + restEpochs J N) (t + 1) T := epochs_fewer hE (by unfold tailEpochs; omega)
  have E2 : r.EpochsBetween (1 + (N + 2)) (t + 1) T := epochs_fewer hE (by unfold tailEpochs; omega)
  have E3 : r.EpochsBetween (N + 2) (t + 1) T := epochs_fewer hE (by unfold tailEpochs; omega)
  have tm := in_team D (S.out D)
  obtain ⟨k, k', ne, hk, hk', -⟩ := S.two
  have K := S.core k (inner_of tm hk.1) hk.2
  obtain ⟨⟨ij, ik, hjk, -⟩, -, -⟩ := K.pair
  have core : ∀ k, Inner w.1.n (plc r α c (t + 1) k).1 → Own b (plc r α c (t + 1) k).1 → NearCore r α c b b' l l' j k q X φ (t + 1) := fun k hk ok => by
    have h := D.column t hk
    exact ((S.core k (D.inner _ hk) (by rw [h]; exact ok)).next O n8 ht).resolve_right fun ⟨Y, F⟩ => F.ends O hH hN E3
  have K' := core k (D.inner _ ik) (by rw [D.column (t + 1) ik]; exact hk.2)
  obtain ⟨q1, q2⟩ := calm_quiet O n8 hH hN K' E2
  have base : (plc r α c (t + 1) l).1 = b ∧ (tgt r α c (t + 1) l).1 = b := by
    refine ⟨?_, SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 K'.held.2)⟩
    rcases D.one t l with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_fst, S.base.1, S.base.2]; ring
    · rw [e1]; exact S.base.1
  have rows' : ∀ g, Inner w.1.n (plc r α c (t + 1) g).1 → g ≠ j → w.1.col g ≠ w.1.col j ∧ (plc r α c (t + 1) g).2 = rowOf w.1.col X g ∧ (tgt r α c (t + 1) g).2 = rowOf w.1.col X g := fun g hg' gj => by
    have hg : Inner w.1.n (plc r α c t g).1 := D.inner _ hg'
    obtain ⟨c1, y1, y2⟩ := S.rows g hg gj
    have pl : (plc r α c (t + 1) g).2 = rowOf w.1.col X g := by
      rcases D.one t g with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, SevenOver.part_snd, y1, y2]; ring
      · rw [e1]; exact y1
    refine ⟨c1, pl, ?_⟩
    rcases SevenLastCaseOne.half_own D (plc r α c (t + 1) g).1 with og | og
    · obtain ⟨-, T', -⟩ := (core g hg' og).tied.resolve_left fun h => hq h.1
      exact le_antisymm (T'.aim.2.trans pl.le) T'.aim.1
    · refine le_antisymm ?_ (calm_stout O n8 hH hN hJ hq K' gj hg' og (by rw [S.hue.2]; exact c1.symm) pl.le E1)
      rcases D.one t g with ⟨γ, -, -, -, e2⟩ | ⟨hl, -, -, -⟩
      · rw [e2]; exact y2.le
      · rw [← y1]
        rcases K.flat.read D n8 hg hl (K.sees O n8 ht g hg hl) with h | R
        · exact h
        · refine calm_read R (fun a Y V => K.level_ge V) y1 fun β P hP => ?_
          rcases D.third hP with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [by rw [S.hue.1]; exact c1.symm, by rw [S.hue.2]; exact c1.symm]
  have inn : offs b' (plc r α c (t + 1) l').1 ≤ 0 := by
    rcases D.one t l' with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0']
      nlinarith [mul_nonneg (sub_nonneg.2 g1) (neg_nonneg.2 S.inn.1), mul_nonneg g0 (neg_nonneg.2 S.inn.2)]
    · rw [e1]; exact S.inn.1
  obtain ⟨g, ig, gj, hg⟩ := S.mate
  obtain ⟨k₁, k₂, ne', ⟨i1, o1, up1⟩, ⟨i2, o2, up2⟩⟩ := S.half
  exact ⟨core, S.hue, rows', base, ⟨inn, q2⟩, ⟨k₁, k₂, ne', ⟨D.inner _ i1, by rw [D.column (t + 1) i1]; exact o1, up1⟩, ⟨D.inner _ i2, by rw [D.column (t + 1) i2]; exact o2, up2⟩⟩, g, D.inner _ ig, gj, hg⟩

/-- **One look of `l'` without a good view, not under the row of `j`: it keeps its height**, for a companion of `j` is more than `3/4` lower. -/
theorem SinkBase.keeps (O : Opn r α c e b b' l l' T) (_n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : SinkBase r α c b b' l l' j q X φ t) (up : rowOf w.1.col X j ≤ (plc r α c t l').2) (hl : r.Looks t l') (hS : ¬ Snd w.1.col (plc r α c t) l') :
    (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := by
  have D := O.duo
  obtain ⟨k, -, -, hk, -⟩ := S.two
  have K := S.core k (inner_of (in_team D (S.out D)) hk.1) hk.2
  obtain ⟨g, ig, gj, hg⟩ := S.mate
  obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' (D.look hl).2.2 (lt_of_le_of_lt S.inn.1 (by norm_num)) K.no_home (O.no_wait ht) hS
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have wg := hm g ig
  rw [(S.rows g ig gj).2.1] at wg
  have far : rowOf w.1.col X g < rowOf w.1.col X j - 3 / 4 := not_le.1 fun h => absurd (calm_whole h) (not_le.2 hg)
  rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
  · linarith
  · exact h
  · linarith

/-- **One look of `l` under the row of `j`**: its target stays under this row; or it is not above it, and `l'` is exactly on this row and `j` exactly `1/4` above it. -/
theorem SinkBase.sinks (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : SinkBase r α c b b' l l' j q X φ t) (lo : (plc r α c t l).2 < rowOf w.1.col X j) (hl : r.Looks t l) :
    (tgt r α c (t + 1) l).2 < rowOf w.1.col X j ∨ ((tgt r α c (t + 1) l).2 ≤ rowOf w.1.col X j ∧ (plc r α c t l').2 = rowOf w.1.col X j ∧ (plc r α c t j).2 = rowOf w.1.col X j + 1 / 4) := by
  have D := O.duo
  have tm := in_team D (S.out D)
  obtain ⟨k, k', ne, hk, hk', half⟩ := S.two
  have hHX := (S.core k (inner_of tm hk.1) hk.2).no_home
  by_cases hS : Snd w.1.col (plc r α c t) l
  · rcases sinking_look (S.at_ D n8) tm (D.cells t) (by omega) D.even hHX (O.no_wait ht) hk hk' ne S.base.1 lo half (D.look hl).2.2 hS with h | h
    · left; rw [h]; exact lo
    · exact .inr h
  · exact .inl ((D.symm.bad_mono hl ⟨hHX, hS⟩).2.trans_lt lo)

/-- **One event of the second phase.** -/
theorem SinkUnder.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hq : ¬ q) (S : SinkUnder r α c b b' l l' j q X φ t) (hE : r.EpochsBetween (tailEpochs J N) (t + 1) T) : SinkUnder r α c b b' l l' j q X φ (t + 1) := by
  have D := O.duo
  have ht : t ≤ T := (Nat.le_succ t).trans (epochs_le hE)
  have rj := calm_row w.1.col X j
  obtain ⟨u1, u2⟩ := S.up
  obtain ⟨a1, a2⟩ := S.low
  refine ⟨S.toSinkBase.next O n8 hH hN hJ hq hE, ?_, ?_⟩
  · rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · exact ⟨by rw [e1, SevenOver.part_snd]; exact SevenLastManyEight.mix_lt g0 g1 a1 a2, by rw [e2]; exact a2⟩
    · exact ⟨by rw [e1]; exact a1, (S.toSinkBase.sinks O n8 ht a1 hl).resolve_right fun h => by linarith [h.2.1]⟩
  · rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, by rw [e2]; exact u2⟩
      rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg g0 (sub_nonneg.2 u2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 u1)]
    · rw [S.toSinkBase.keeps O n8 ht (by linarith) hl (S.toSinkBase.blind D n8 a1), e1]; exact ⟨u1, u1⟩

/-- **One event of the third phase in a run that is not over**; and `l` does not come back to the row of `j`, for then both leaders would be on their row, everybody at rest. -/
theorem SinkHome.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hq : ¬ q) (S : SinkHome r α c b b' l l' j q X φ t) (hE : r.EpochsBetween (tailEpochs J N) (t + 1) T) :
    SinkHome r α c b b' l l' j q X φ (t + 1) ∧ ((plc r α c t l).2 < rowOf w.1.col X j → (plc r α c (t + 1) l).2 < rowOf w.1.col X j) := by
  have D := O.duo
  have tT := epochs_le hE
  have ht : t ≤ T := (Nat.le_succ t).trans tT
  have B' := S.toSinkBase.next O n8 hH hN hJ hq hE
  have tm := in_team D (S.out D)
  have tm' := in_team D (B'.out D)
  have C := S.at_ D n8
  obtain ⟨k, k', ne, hk, hk', half⟩ := S.two
  have K := S.core k (inner_of tm hk.1) hk.2
  have K' := B'.core k (D.inner _ (inner_of tm hk.1)) (by rw [D.column (t + 1) (inner_of tm hk.1)]; exact hk.2)
  obtain ⟨⟨ij, -, -, -⟩, ⟨-, sj⟩, -⟩ := K.pair
  obtain ⟨h1, h2⟩ := S.home
  obtain ⟨d1, d2⟩ := S.down
  obtain ⟨a1, a2⟩ := S.low
  -- `l'` once on the row of `j` stays there until it looks
  have stay' : (plc r α c t l').2 = rowOf w.1.col X j → (plc r α c (t + 1) l').2 = rowOf w.1.col X j := fun h => by
    rcases D.one t l' with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_snd, le_antisymm (d2.trans h.le) d1, h]; ring
    · rw [e1]; exact h
  -- called up, `l` meets `j` at rest `1/4` above its row
  have call : (plc r α c t l).2 < rowOf w.1.col X j → (plc r α c t j).2 = rowOf w.1.col X j + 1 / 4 → (tgt r α c t j).2 = rowOf w.1.col X j + 1 / 4 := fun _ h => by
    have := S.turn.resolve_left fun h' => by linarith [h'.1]
    exact le_antisymm sj.2 (h.ge.trans this.2.2)
  have hold : (plc r α c t j).2 = rowOf w.1.col X j + 1 / 4 → (tgt r α c t j).2 = rowOf w.1.col X j + 1 / 4 → (plc r α c (t + 1) j).2 = rowOf w.1.col X j + 1 / 4 := fun h h' => by
    rcases D.one t j with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_snd, h, h']; ring
    · rw [e1]; exact h
  -- `l`
  have back : (plc r α c t l).2 < rowOf w.1.col X j → (plc r α c (t + 1) l).2 < rowOf w.1.col X j := fun lo => by
    rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, -, e1, -⟩
    swap
    · rw [e1]; exact lo
    rcases a2 with a2 | ⟨-, a2, a3, a4⟩
    · rw [e1, SevenOver.part_snd]; exact SevenLastManyEight.mix_lt g0 g1 lo a2
    have le : (plc r α c (t + 1) l).2 ≤ rowOf w.1.col X j := by
      rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg g0 (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 lo.le)]
    refine lt_of_le_of_ne le fun eq => ?_
    -- nobody looks at this event, and the state after it is over
    have tl : (tgt r α c t l).2 = rowOf w.1.col X j := by
      refine le_antisymm a2 (not_lt.1 fun h => ?_)
      rw [e1, SevenOver.part_snd] at eq
      exact absurd eq (SevenLastManyEight.mix_lt g0 g1 lo h).ne
    have moves : ∀ i, tgt r α c (t + 1) i = tgt r α c t i := fun i => by
      rcases D.one t i with ⟨-, -, -, -, h⟩ | ⟨-, -, h, -⟩
      · exact h
      · rw [h] at eq; exact absurd eq lo.ne
    have pl : plc r α c (t + 1) l = (b, rowOf w.1.col X j) := Prod.ext B'.base.1 eq
    have p1' : (plc r α c (t + 1) l').1 = b' := by
      rcases D.one t l' with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, SevenOver.part_fst, h1, h2]; ring
      · rw [e1]; exact h1
    have pl' : plc r α c (t + 1) l' = (b', rowOf w.1.col X j) := Prod.ext p1' (stay' a3)
    have rest : tgt r α c (t + 1) = plc r α c (t + 1) := funext fun i => by
      rcases tm'.foll_or i with hf | ⟨β, hp⟩
      · have hi := inner_of tm' hf
        refine Prod.ext (calm_col D hi) ?_
        by_cases ij' : i = j
        · rw [ij', moves j, call lo a4, hold a4 (call lo a4)]
        · obtain ⟨-, h4, h5⟩ := B'.rows i hi ij'
          rw [h4, h5]
      · rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact Prod.ext (B'.base.2.trans B'.base.1.symm) (by rw [moves, tl, eq])
        · rw [moves, pl']; exact Prod.ext h2 (le_antisymm (d2.trans a3.le) d1)
    refine O.opn (t + 1) tT (calm_over (X := X) D ⟨tm', ?_⟩)
    rw [rest]; exact sinking_done (B'.at_ D n8) tm' pl pl'
  have lpart : (plc r α c (t + 1) l).2 ≤ rowOf w.1.col X j ∧ ((tgt r α c (t + 1) l).2 < rowOf w.1.col X j ∨
      ((plc r α c (t + 1) l).2 < rowOf w.1.col X j ∧ (tgt r α c (t + 1) l).2 ≤ rowOf w.1.col X j ∧ (plc r α c (t + 1) l').2 = rowOf w.1.col X j ∧ (plc r α c (t + 1) j).2 = rowOf w.1.col X j + 1 / 4)) := by
    have tl : (tgt r α c t l).2 ≤ rowOf w.1.col X j := a2.elim le_of_lt fun h => h.2.1
    rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · refine ⟨?_, ?_⟩
      · rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg g0 (sub_nonneg.2 tl), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a1)]
      · rw [e2]
        exact a2.imp id fun ⟨b1, b2, b3, b4⟩ => ⟨back b1, b2, stay' b3, hold b4 (call b1 b4)⟩
    · have lo : (plc r α c t l).2 < rowOf w.1.col X j := a2.elim (fun h => by rw [← e0]; exact h) And.left
      refine ⟨by rw [e1]; exact a1, (S.toSinkBase.sinks O n8 ht lo hl).imp id fun ⟨b1, b2, b3⟩ => ?_⟩
      exact ⟨back lo, b1, stay' b2, by rw [e1]; exact b3⟩
  -- `l'`
  have lead : ((plc r α c (t + 1) l').1 = b' ∧ (tgt r α c (t + 1) l').1 = b') ∧ rowOf w.1.col X j ≤ (tgt r α c (t + 1) l').2 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c (t + 1) l').2 := by
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e2]
      refine ⟨⟨by rw [e1, SevenOver.part_fst, h1, h2]; ring, h2⟩, d1, ?_⟩
      rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 d2)]
    rw [e1]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · have eq : (plc r α c t l).2 = rowOf w.1.col X j := le_antisymm a1 (not_lt.1 fun lo => S.toSinkBase.blind D n8 lo hS)
      obtain ⟨c1, c2, c3⟩ := sinking_called C tm (D.cells t) (by omega) D.even K.no_home (O.no_wait ht) hk hk' ne S.base.1 eq half h1 (d1.trans d2) hT hS
      exact ⟨⟨h1, c1⟩, c2, c3⟩
    · have h := S.toSinkBase.keeps O n8 ht (d1.trans d2) hl hS
      have m := (D.bad_mono hl ⟨K.no_home, hS⟩).1
      rw [h1, offs_base D.b0', min_eq_right (by norm_num)] at m
      exact ⟨⟨h1, SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm B'.inn.2 m)⟩, by rw [h]; exact d1.trans d2, h.le⟩
  refine ⟨⟨B', lead.1, lead.2, lpart, ?_⟩, back⟩
  -- `j`
  rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · rw [e2]
    refine S.turn.imp (fun ⟨c1, c2⟩ => ⟨?_, c2⟩) fun ⟨c1, c2, c3⟩ => ⟨back c1, stay' c2, ?_⟩
    · rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg g0 (sub_nonneg.2 c2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 c1)]
    · rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 c3)]
  · have hY : ∀ a Y, Views w.1.col (plc r α c t) j a Y → Y = X := fun a Y V => le_antisymm (K.flat.level D tm n8 V) (K.level_ge V)
    have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [S.base.1, h1]
    have := sinking_turn C tm D.even home hY a1 (S.turn.imp And.left fun h => ⟨h.1, h.2.1⟩) hT
    rw [e1]; exact this

/-- **One event of the first phase**: it goes on, or one of the others begins. -/
theorem SinkDown.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hq : ¬ q) (S : SinkDown r α c b b' l l' j q X φ t) (hE : r.EpochsBetween (tailEpochs J N) (t + 1) T) :
    SinkDown r α c b b' l l' j q X φ (t + 1) ∨ SinkUnder r α c b b' l l' j q X φ (t + 1) ∨ SinkHome r α c b b' l l' j q X φ (t + 1) := by
  have D := O.duo
  have ht : t ≤ T := (Nat.le_succ t).trans (epochs_le hE)
  have B' := S.toSinkBase.next O n8 hH hN hJ hq hE
  have tm := in_team D (S.out D)
  have C := S.at_ D n8
  obtain ⟨k, k', ne, hk, hk', half⟩ := S.two
  have K := S.core k (inner_of tm hk.1) hk.2
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, hjk, -⟩, ⟨sj, sj'⟩, sk⟩ := K.pair
  have kj : k ≠ j := fun h => hjk (by rw [h])
  have rj := calm_row w.1.col X j
  obtain ⟨s1, s2, s3⟩ := S.sink
  obtain ⟨⟨u1, u2⟩, v1, v2⟩ := S.up
  obtain ⟨dj, tj⟩ := S.aim
  -- `l` is on its way
  obtain ⟨γ, g0, g1, e1, e2⟩ := (D.one t l).resolve_right fun h => by
    have := h.2.1; rw [this] at s1; linarith
  have low : (tgt r α c (t + 1) l).2 < rowOf w.1.col X j := by rw [e2]; exact s1
  have top : (plc r α c (t + 1) l).2 < X := by rw [e1, SevenOver.part_snd]; exact SevenLastManyEight.mix_lt g0 g1 s3 (by linarith)
  -- `j`
  have jpart : (tgt r α c (t + 1) j).2 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 ≤ (plc r α c t j).2 := by
    rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e2, e1, SevenOver.part_snd]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 dj)]
      · nlinarith [mul_nonneg g0 (sub_nonneg.2 dj)]
    · rw [e1]
      refine ⟨?_, le_rfl⟩
      by_cases h' : (plc r α c t l').1 = b'
      · exact C.sinks tm D.even (unclear_home D K.held.1 h' (S.out D)) (by linarith) (fun a Y V => le_antisymm (K.flat.level D tm n8 V) (K.level_ge V)) hT
      · obtain ⟨f, fj, hf, lf⟩ := K.flat.mate D tm n8
        rcases look_called tm D.even hW hHX (D.lead t) (D.lead' t) K.held.1 v1 K.high h' hf fj lf ⟨ij.foll, K.oj⟩ K.depth ⟨ik.foll, K.ok⟩ kj sk hT with h | h
        · rw [h]
        · exact h.2
  -- `l'`
  have lead : (((X - 1 / 3 ≤ (plc r α c (t + 1) l').2 ∧ X - 1 / 3 ≤ (tgt r α c (t + 1) l').2) ∧ φ ≤ (plc r α c (t + 1) l').2 ∧ φ ≤ (tgt r α c (t + 1) l').2) ∧
      (rowOf w.1.col X j < (plc r α c (t + 1) j).2 → (tgt r α c (t + 1) l').2 < X)) ∨ SinkHome r α c b b' l l' j q X φ (t + 1) := by
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · have mix : ∀ {B}, B ≤ (plc r α c t l').2 → B ≤ (tgt r α c t l').2 → B ≤ (plc r α c (t + 1) l').2 := fun h1 h2 => by
        rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
      exact .inl ⟨⟨⟨mix u1 u2, by rw [e2]; exact u2⟩, mix v1 v2, by rw [e2]; exact v2⟩, fun h => by rw [e2]; exact tj (h.trans_le jpart.2)⟩
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · by_cases off' : (plc r α c t l').1 = b'
      · right
        obtain ⟨a1, a2, -⟩ := C.good_on tm D.even hk hk' ne S.base.1 u1 off' (fun h => by rw [← e0]; exact tj h) hS
        have eq := a1.resolve_left s3.ne
        have up : rowOf w.1.col X j ≤ (plc r α c t l').2 := by linarith
        obtain ⟨c1, c2, c3⟩ := sinking_called C tm (D.cells t) (by omega) D.even hHX hW hk hk' ne S.base.1 eq half off' up hT hS
        exact ⟨B', ⟨by rw [e1]; exact off', c1⟩, ⟨c2, by rw [e1]; exact c3⟩, ⟨by rw [e1]; exact eq.le, .inl low⟩, .inl ⟨by rw [e1]; exact a2, jpart.1.trans (by rw [e1]; exact a2)⟩⟩
      · left
        rcases C.back tm off' (C.good_off tm D.even hk hk' ne S.base.1 u1 off' hS) hT with h | ⟨h1, h2, -, -⟩
        · rw [e1, h]
          exact ⟨⟨⟨u1, u1⟩, v1, v1⟩, fun h => by rw [← e0]; exact tj h⟩
        · rw [e1]
          exact ⟨⟨⟨u1, u1.trans h2⟩, v1, v1.trans h2⟩, fun h => absurd h1 h.ne'⟩
    · left
      rw [e1, S.toSinkBase.keeps O n8 ht (by linarith) hl hS]
      exact ⟨⟨⟨u1, u1⟩, v1, v1⟩, fun h => by rw [← e0]; exact tj h⟩
  rcases lead with ⟨a, a'⟩ | h
  · by_cases lo : (plc r α c (t + 1) l).2 < rowOf w.1.col X j
    · exact .inr (.inl ⟨B', ⟨lo, low⟩, a.1⟩)
    · exact .inl ⟨B', ⟨low, not_lt.1 lo, top⟩, a, jpart.1, a'⟩
  · exact .inr (.inr h)

end event

/-! ## 3. The run -/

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
open SevenLastManyEightRest (restEpochs)
open SevenLastHomeInPerchThree (Shallow)
open SevenLastHomeInFallen (Firm)
open SevenLastHomeInMarks (deep)
open SevenLastHomeInStalled (perch_places)
open SevenLastHomeInPerchClose (Snug)
open SevenLastHomeInPerchNear (NearCore near_core_of_perch near_firm_ends)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j : Fin w.1.n} {q : Prop} {s t T N J : ℕ}

/-- **`l` under the row of `j` for long enough: impossible in a run that is not over**, for `l'` is blind all the time. -/
theorem sinking_blind_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : ∀ τ, t ≤ τ → τ ≤ T → SinkBase r α c b b' l l' j q X φ τ ∧ (plc r α c τ l).2 < rowOf w.1.col X j) (hE : r.EpochsBetween (blindEpochs J N) t T) : False := by
  have D := O.duo
  have tT := epochs_le hE
  have S₀ := (S t le_rfl tT).1
  obtain ⟨k, -, -, hk, -⟩ := S₀.two
  have ik := inner_of (SevenLastHomeInStalled.in_team D (S₀.out D)) hk.1
  have kj : k ≠ j := fun h => (S₀.core k ik hk.2).pair.1.2.2.1 (by rw [h])
  exact SevenLastHomeAlone.blind_over (g := k) (v := t) O hH hN hJ (D.inner 0 ik) (fun τ h1 h2 => ((S τ h1 h2).1.core k (D.inner _ ik) (by rw [D.column τ ik]; exact hk.2)).no_home)
    (fun τ h1 h2 _ => (S τ h1 h2).1.blind D n8 (S τ h1 h2).2) (fun τ h1 h2 => ((S τ h1 h2).1.rows k (D.inner _ ik) kj).2) hE

/-- The second phase does not last. -/
theorem SinkUnder.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hq : ¬ q) (S : SinkUnder r α c b b' l l' j q X φ t) (hE : r.EpochsBetween (blindEpochs J N + tailEpochs J N) t T) : False := by
  obtain ⟨T₀, E₀, E₁⟩ := epochs_add _ hE
  have h1 := epochs_le E₁
  have R : ∀ τ, t ≤ τ → τ ≤ T₀ → SinkUnder r α c b b' l l' j q X φ τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun hT => (ih (by omega)).next O n8 hH hN hJ hq (epochs_earlier hT E₁)
  exact sinking_blind_ends (T := T₀) ⟨O.duo, O.frame, fun v hv => O.opn v (by omega)⟩ n8 hH hN hJ (fun τ h2 h3 => ⟨(R τ h2 h3).toSinkBase, (R τ h2 h3).low.1⟩) E₀

/-- The third phase does not last: after one epoch `l` has arrived under the row of `j`, and there it stays. -/
theorem SinkHome.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hq : ¬ q) (S : SinkHome r α c b b' l l' j q X φ t) (hE : r.EpochsBetween (1 + blindEpochs J N + tailEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨T₀, E₀, E₁⟩ := epochs_add _ hE
  have h1 := epochs_le E₁
  have step : ∀ τ, τ + 1 ≤ T₀ → SinkHome r α c b b' l l' j q X φ τ → SinkHome r α c b b' l l' j q X φ (τ + 1) ∧ ((plc r α c τ l).2 < rowOf w.1.col X j → (plc r α c (τ + 1) l).2 < rowOf w.1.col X j) :=
    fun τ hT S => S.next O n8 hH hN hJ hq (epochs_earlier hT E₁)
  have R : ∀ τ, t ≤ τ → τ ≤ T₀ → SinkHome r α c b b' l l' j q X φ τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun hT => (step τ hT (ih (by omega))).1
  obtain ⟨u, ⟨u', E, hu⟩, E₂⟩ := epochs_add 1 E₀
  have hu : u' ≤ u := hu
  have h2 := epochs_le E₂
  obtain ⟨v, v1, v2, hl, -, -⟩ := SevenLooseCut.next_look D E l
  have low : ∀ τ, v ≤ τ → τ ≤ T₀ → (plc r α c τ l).2 < rowOf w.1.col X j := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun hT => (R v v1 hT).low.2.elim (fun h => by rw [← (D.look hl).1]; exact h) And.left
    | succ τ hτ ih => exact fun hT => (step τ hT (R τ (by omega) (by omega))).2 (ih (by omega))
  exact sinking_blind_ends (t := v) (T := T₀) ⟨O.duo, O.frame, fun v hv => O.opn v (by omega)⟩ n8 hH hN hJ (fun τ h3 h4 => ⟨(R τ (by omega) h4).toSinkBase, low τ h3 h4⟩) (epochs_earlier (by omega) E₂)

/-- **The first phase does not last**: `calmEpochs` epochs, and the start is over. -/
theorem SinkDown.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hq : ¬ q) (S : SinkDown r α c b b' l l' j q X φ t) (hE : r.EpochsBetween (calmEpochs J N) t T) : False := by
  have D := O.duo
  have hE : r.EpochsBetween (1 + (1 + blindEpochs J N + tailEpochs J N)) t T := epochs_fewer hE (by unfold calmEpochs blindEpochs; omega)
  obtain ⟨u, ⟨u', E, hu⟩, E₁⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have R : ∀ τ, t ≤ τ → τ ≤ u → SinkDown r α c b b' l l' j q X φ τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih =>
      intro hT
      rcases (ih (by omega)).next O n8 hH hN hJ hq (epochs_fewer (epochs_earlier hT E₁) (by omega)) with h | h | h
      · exact h
      · exact (h.ends O n8 hH hN hJ hq (epochs_fewer (epochs_earlier hT E₁) (by omega))).elim
      · exact (h.ends O n8 hH hN hJ hq (epochs_earlier hT E₁)).elim
  obtain ⟨v, v1, v2, hl, -, -⟩ := SevenLooseCut.next_look D E l
  have h := (R v v1 (by omega)).sink
  rw [(D.look hl).1] at h
  linarith [h.1, h.2.1]

/-- **`Perch` without `Clear`: impossible in a run that is not over up to `T`.**  By `SevenLastHomeInNearCalm.calm_ends` only `CalmSinking` is left, and from there the first phase begins. -/
theorem sinking_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (calmEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (no : ¬ SevenLastHomeInShallow.Clear r α c b j X t) : False := by
  have D := O.duo
  have hE1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs SevenLooseReturn.outEpochs; omega)
  have hE2 : r.EpochsBetween (1 + restEpochs J N) t T := epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs; omega)
  obtain ⟨M, aim, ⟨s1, s2, s3⟩, g, hg, gj, lg⟩ := SevenLastHomeInNearCalm.calm_ends O n8 hH hN hJ K st first hE home home' inw h no
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have F : ¬ Firm (plc r α c t) w.1.col j := fun F => near_firm_ends O n8 hH hN hJ K st first hE1 hE2 home home' inw h no F
  obtain ⟨sink, -, -, -⟩ := perch_places O n8 hH hN K st first hE1 h
  have ij := inner_of tm (mem_half.1 h.mem).1
  have jb : ∀ k, Own b (plc r α c t k).1 → k ≠ j := fun k ok hk => by
    rw [hk] at ok; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol ij.foll) ok (mem_half.1 h.mem).2)
  have core : ∀ k, Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → NearCore r α c b b' l l' j k (Firm (plc r α c t) w.1.col j) X (X - deep (plc r α c t) w.1.col b' j) t := fun k ik ok =>
    (near_core_of_perch O n8 hH hN K st first hE1 home home' inw h no (mem_half.2 ⟨ik.foll, ok⟩) (M.rest k ik (jb k ok)).2.2.ge).1
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  obtain ⟨k, hk⟩ : (halfOf (plc r α c t) b).Nonempty := Finset.card_pos.1 (by omega)
  have K₀ := core k (inner_of tm (mem_half.1 hk).1) (mem_half.1 hk).2
  -- the half of `l` is above the row of `j`: `l` sinks from at most `3/4` above it
  have half : ∀ k, Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → rowOf w.1.col X j < rowOf w.1.col X k := fun k ik ok => by
    obtain ⟨-, ν, hν⟩ := (calm_lead O.symm n8 hH.symm hN (SevenLastHomeInside.rooted_symm K) st first hE1 home aim).resolve_left fun h => by linarith
    have hk := mem_half.2 ⟨ik.foll, ok⟩
    obtain ⟨g, hg, gν⟩ := Finset.exists_mem_ne (show 1 < (halfOf (plc r α c t) b).card by omega) ν
    obtain ⟨fg, og⟩ := mem_half.1 hg
    have h1 := hν g hg gν
    rw [(M.rest g (inner_of tm fg) (jb g og)).2.2] at h1
    have h2 := M.one g hg k hk
    have h4 : (plc r α c t l).2 - 3 / 4 ≤ rowOf w.1.col X k := by unfold rowOf at h1 ⊢; rwa [← h2]
    exact lt_of_le_of_ne (calm_whole (by linarith)) (sinking_rows_ne (M.rest k ik (jb k ok)).1.symm)
  obtain ⟨k₁, m1, k₂, m2, ne'⟩ := Finset.one_lt_card.1 (show 1 < (halfOf (plc r α c t) b).card by omega)
  have two : ∀ k ∈ halfOf (plc r α c t) b, Inner w.1.n (plc r α c t k).1 ∧ Own b (plc r α c t k).1 ∧ rowOf w.1.col X j < rowOf w.1.col X k := fun k hk =>
    ⟨inner_of tm (mem_half.1 hk).1, (mem_half.1 hk).2, half k (inner_of tm (mem_half.1 hk).1) (mem_half.1 hk).2⟩
  obtain ⟨Up', -⟩ := K₀.lead'.resolve_right fun H' => absurd H'.2 (not_le.2 inw)
  obtain ⟨u1, u2⟩ := Up'.high
  have hφ := K₀.high
  have top := (SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE1 (by unfold SevenLooseReturn.outEpochs; omega))).2 home' inw
  have S : SinkDown r α c b b' l l' j (Firm (plc r α c t) w.1.col j) X (X - deep (plc r α c t) w.1.col b' j) t :=
    ⟨⟨core, M.hue, M.rest, ⟨home, aim⟩, ⟨by rw [home', offs_base D.b0'], inw.le⟩, ⟨k₁, k₂, ne', two k₁ m1, two k₂ m2⟩, g, inner_of tm (mem_half.1 hg).1, gj, lg⟩, ⟨s1, s2, s3⟩,
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, sink j ij, fun _ => by rw [← h.level]; exact top.1⟩
  exact S.ends O n8 hH hN hJ F hE

/-! ## 4. What is left -/

/-- **What is left of `Perch`, a condition on the state at `t` only**: some companion of `j` is shallow, and `Clear` with `Snug`. -/
def PerchClear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  Shallow r α c b' j X t ∧ SevenLastHomeInShallow.Clear r α c b j X t ∧ Snug r α c X t

/-- **It is part of the residual of 8009.** -/
theorem PerchClear.sinking (h : PerchClear r α c b b' j X t) : PerchSinking r α c b b' l l' j X t := ⟨h.1, .inl h.2⟩

/-- **`PerchSinking` at a first last step: over in time or `PerchClear`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchClear (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (h' : PerchSinking r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchClear r α c b b' j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  refine .inr ⟨h'.1, by_contra fun cl => ?_⟩
  have no : ¬ SevenLastHomeInShallow.Clear r α c b j X t := fun c => cl ⟨c, h'.2.elim And.right fun h => h.calm.snug⟩
  exact sinking_ends ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hH hN hJ K st first hE home home' inw h no

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchClear`. -/
structure InPerchClear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchClear r α c b b' j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`. -/
def HomePerchClear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchClear r α c b b' l l' X t)

/-- It is part of `HomePerchSinking`. -/
theorem HomePerchClear.sinking (h : HomePerchClear r α c b b' l l' t) : HomePerchSinking r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.sinking⟩⟩⟩]

/-- `HomePerchSinking` at the first last step: over in time or `HomePerchClear`. -/
theorem over_or_clear (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchSinking r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchClear r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchClear D n8 hF hH hN hJ K st first hE home home' h.old.old.old.old.old.old.old.old.old.inw hP h5).imp id fun h6 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h6⟩⟩⟩

/-- **Case B with both leaders home, reduced to `PerchClear`**: `crestEpochs + calmEpochs` epochs, as many as for `HomePerchSinking`. -/
theorem over_or_homePerchClear (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1) + calmEpochs J N) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchClear r α c b b' l l' t ∨ HomePerchClear r α c b' b l' l t := by
  have E2 : r.EpochsBetween (calmEpochs J N) t T := epochs_fewer hE (by omega)
  rcases over_or_homePerchSinking D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_clear D n8 hF hH hN hJ K st first E2 home home' h).imp id .inl
  · exact (over_or_clear D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E2 home' home h).imp id .inr

end time

end SevenLastHomeInCalmSinking

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
