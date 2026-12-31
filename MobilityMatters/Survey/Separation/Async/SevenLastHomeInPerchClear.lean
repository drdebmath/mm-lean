module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInCalmSinking

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Perch` with `Clear` and `Snug` is over in time if `l'` can call `j` down

Hub task 8053, after 8038 (`SevenLastHomeInCalmSinking.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: one case of `PerchClear` in full.  `Perch` is **not** removed.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside; `j` is the farthest follower of the half of `l'`, `0` to `1/4` above its row, and the others of this half are its *companions*.  *Row* means the row under `X`; a later rank means a lower row; `R` is the row of `j`.
8038 left `PerchClear`: some companion is shallow, `Clear` (two marks of different colours off the companions) and `Snug` (a target under its row is at most `1/4` under it, and belongs to the closest follower of the colour of the leader of its own half).
`j` is *firm* (`SevenLastHomeInFallen.Firm`) if the leader `l'` of its half cannot call it down: `l'` has another colour, or another follower of the colour of `j` is nearer to the base of `l'`.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`perchClear_loose_ends`**: `Perch` at `t`, `Snug`, and `j` is **not** firm: the start is over within `calmEpochs J N` epochs, the bound of 8009.  `Clear` and `Shallow` are not used.
* **`PerchFirm`**, `HomePerchFirm`: `PerchClear` with a firm `j`, a condition on the state at `t`.  It is part of the old residual (`PerchFirm.clear`, `HomePerchFirm.clear`), and what is taken out is over in time.
* `PerchFirm.hues`: in what is left `l'` has another colour than `j`, or a companion has the colour of `j`; and `l` has the colour of `j`, or it looks at `t`.
* **`over_or_homePerchFirm`** puts it into the residual of case B, with `crestEpochs + calmEpochs` epochs, as many as in 8038.

## Why

* If `j` is not firm, both leaders have its colour and no other follower has it (`hues_of_not_firm`).  So nobody but `j` could be a caller of the leader of its own half, and `Snug` puts every follower but `j` at rest on its row (`perchClear_rest`).
* This is the state of 8009 and 8038, but the half of `l` may have several colours.  There the one colour was used once: to place the half of `l` when `l` sinks from an old look.  At that look all of this half but one were at most `3/4` lower than `l` (`calm_lead`), so **two** of them are placed; the third one may have a later rank than `j`.
* Two are enough.  For this the phases of 8038 now ask for two followers of the half of `l` above `R` and not for the whole half; this is a change of `SevenLastHomeInCalmSinking.lean` made with this task (`SinkBase.half`, and the hypothesis `half` of `sinking_final`, `sinking_hidden`, `sinking_look`, `sinking_called`).  Its statements about `Perch` did not change.
* So `CalmRun.ends` (8009) or `SinkDown.ends` (8038) ends the start.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hJ` (a lower bound for `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`.  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Loose* is `F` (`j` is not firm at `t`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchFirm`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs + calmEpochs` | PROVED: over in time, or `HomePerchFirm` for one of the two leaders |
| `over_or_firm` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `calmEpochs`, Home, `h : HomePerchClear` | PROVED: over in time, or `HomePerchFirm` |
| `over_or_perchFirm` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `h' : PerchClear` | PROVED: over in time, or `PerchFirm` |
| `HomePerchFirm.clear`, `PerchFirm.clear` | `h` (the state) | PROVED: `HomePerchClear`, `PerchClear` |
| `PerchFirm.hues` | Duo, `h : Perch`, `S : PerchFirm` | PROVED, the state at `t`: the colours of `l'` and `l` |
| **`perchClear_loose_ends`** | Open, `8 ≤ n`, Bounds, Rooted, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `Z : Snug`, Loose | PROVED: impossible, so the start is over by `T` |
| `perchClear_core` | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Inside, `h : Perch`, Loose, `hk` (`k` is in the half of `l`), `hz` (its target is not under its row) | PROVED: `NearCore` at `t` |
| `perchClear_rest` | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, `h : Perch`, `S : Snug`, Loose | PROVED, the state at `t`: both leaders have the colour of `j`, every other follower has another one and rests on its row |
| `PerchFirm`, `InPerchFirm`, `HomePerchFirm` | | DEFINED |

No computation and no simulation was made for this file (0 CPU-minutes).  Repeated here: `perchClear_core` is the proof of `SevenLastHomeInPerchNear.near_core_of_perch` for a `j` that is not firm, where the hypothesis that `Clear` fails is not needed; and `perchClear_loose_ends` follows `calm_ends` and `sinking_ends` of 8009 and 8038.

## Not covered here

* **`PerchFirm`**: `Clear` with `Snug`, some companion of `j` shallow, and `j` firm.  Not shown to end, nor to be impossible, and no run that is never over is given.  By `PerchFirm.hues` and `Perch.hue` its cases are, all open:
  * *`l` has the colour of `j`, and `l'` has another one*;
  * *`l` and `l'` have the colour of `j`, and so has a companion of `j`*;
  * *`l` has not the colour of `j`*: it looks at `t`.
  By hand only: in the first two cases `l'` first looks strictly inside; if it is blind there it goes outside and the start is over; if not, the closest follower of its colour may still have an old target under its row, or `l` an old target, and what follows is not worked out.
* **Whether an admitted run reaches `PerchFirm`, or a state that is taken out here**: not treated.  It is not proved that a state taken out here is not over at `t`, and strictness of the inclusion in `HomePerchClear` has no witness in Lean.
* **A foreign colour is read** (`Foreign`), and **the target of `l'` outside** (`OutRest`): kept in `HomePerchFirm` as they are.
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

namespace SevenLastHomeInPerchClear

open SevenSpan (plc tgt)
open SevenMixed (Duo)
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
open SevenLastHomeInPerchThree (Up Shallow row_deep)
open SevenLastHomeInFallen (Firm firm_other)
open SevenLastHomeInMarks (deep aim_floor)
open SevenLastHomeInUnmarked (Strip hues_of_not_firm)
open SevenLastHomeInShallow (Sits)
open SevenLastHomeInStalled (Flat perch_places)
open SevenLastHomeInPerchClose (Snug)
open SevenLastHomeInPerchNear (NearCore)
open SevenLastHomeInNearCalm (CalmRun calm_row calm_whole calm_quiet calm_lead tailEpochs blindEpochs calmEpochs)
open SevenLastHomeInCalmSinking (SinkDown PerchClear HomePerchClear sinking_rows_ne over_or_homePerchClear)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j k : Fin w.1.n} {s t T N J : ℕ}

/-! ## 1. The state at the first last step, `j` not firm -/

/-- **`Perch` with `Snug`, `j` not firm: every follower but `j` rests exactly on its row**, and has not the colour of `j`; both leaders have it. -/
theorem perchClear_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : Perch r α c b b' l l' j X t) (S : Snug r α c X t) (F : ¬ Firm (plc r α c t) w.1.col j) :
    (w.1.col l = w.1.col j ∧ w.1.col l' = w.1.col j) ∧
      ∀ k, Inner w.1.n (plc r α c t k).1 → k ≠ j → w.1.col k ≠ w.1.col j ∧ (plc r α c t k).2 = rowOf w.1.col X k ∧ (tgt r α c t k).2 = rowOf w.1.col X k := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, low, -, -⟩ := perch_places O n8 hH hN K st first hE h
  obtain ⟨e1, e2, e3⟩ := hues_of_not_firm D tm h F
  refine ⟨⟨e2, e1⟩, fun k ik kj => ?_⟩
  have ne := e3 k ik.foll kj
  have up : rowOf w.1.col X k ≤ (tgt r α c t k).2 := by
    rcases SevenLastCaseOne.half_own D (plc r α c t k).1 with o | o
    · exact S.2 k b l ik ⟨D.lead t, o, fun hc => ne (hc.symm.trans e2)⟩
    · exact S.2 k b' l' ik ⟨D.lead' t, o, fun hc => ne (hc.symm.trans e1)⟩
  exact ⟨ne, le_antisymm (low k ik kj) (up.trans (sink k ik)), le_antisymm ((sink k ik).trans (low k ik kj)) up⟩

/-- **`Perch` with `j` not firm: the state `NearCore` holds at `t` for each follower `k` of the half of `l` that rests on its row** (`SevenLastHomeInPerchNear.near_core_of_perch` without its hypothesis that `Clear` fails, which is needed there for a firm `j` only). -/
theorem perchClear_core (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (F : ¬ Firm (plc r α c t) w.1.col j) (hk : k ∈ halfOf (plc r α c t) b) (hz : rowOf w.1.col X k ≤ (tgt r α c t k).2) :
    NearCore r α c b b' l l' j k (Firm (plc r α c t) w.1.col j) X (X - deep (plc r α c t) w.1.col b' j) t := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, low, j1, j2⟩ := perch_places O n8 hH hN K st first hE h
  obtain ⟨fj, oj⟩ := mem_half.1 h.mem
  obtain ⟨fk, ok⟩ := mem_half.1 hk
  have ij := inner_of tm fj
  have ik := inner_of tm fk
  obtain ⟨c1, c2⟩ := h.rows k hk
  have yk : (plc r α c t k).2 = rowOf w.1.col X k := by unfold gap at c1; linarith
  have sj := sink j ij
  have rows : ∀ k, Inner w.1.n (plc r α c t k).1 → k ≠ j → Sits r α c X k t := fun k hk kj => ⟨low k hk kj, (sink k hk).trans (low k hk kj)⟩
  have ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => by
    have h1 := row_deep (w := w) X k
    by_cases kj : k = j
    · rw [kj] at h1 ⊢; linarith
    · linarith [low k hk kj]
  have jb : ∀ k, Own b (plc r α c t k).1 → k ≠ j := fun k ok hk => by
    rw [hk] at ok; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol fj) ok oj)
  have C : Flat r α c b b' l l' j X t := ⟨fun k hk => ⟨ceil k hk, (sink k hk).trans (ceil k hk)⟩, fun k hk ok => .inl (rows k hk (jb k ok)), fun k hk _ kj => .inl (rows k hk kj)⟩
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have d1 : deep (plc r α c t) w.1.col b' j ≤ 1 / 3 :=
    (SevenLastHomeInside.signs_of tm D.even (D.lead' t).1).third h.mem (rk_pos (mem_palette w.1.col j)) (rk_le (palette w.1.col) (w.1.col j))
  have d0 : 0 < deep (plc r α c t) w.1.col b' j :=
    ((SevenLastHomeInside.signs_of tm D.even (D.lead' t).1).pos j h.mem _ (rk_pos (mem_palette w.1.col j)) (rk_le (palette w.1.col) (w.1.col j))).2.1
  have floor := aim_floor O n8 hH hN K st first hE home' inw h.mem h.last
  rw [h.level] at floor
  have up : Up r α c b' (X - deep (plc r α c t) w.1.col b' j + 1 / 3) l' t := ⟨⟨by rw [h.level]; linarith, by linarith⟩, o'.le, .inl inw.le⟩
  refine ⟨C, ⟨o.ge, h.aim⟩, .inl ⟨up, fun h => by linarith⟩, by linarith, le_rfl, oj, ok, ?_⟩
  obtain ⟨e1, e2, -⟩ := hues_of_not_firm D tm h F
  refine .inr ⟨F, ⟨ik, ij, c2, firm_other D tm fk ok (by rw [e2]; exact c2), fun β P hP ho => ?_, by linarith, ⟨hz, sink k ik⟩, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, .inl yk⟩, yk⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd ok ho
  · rw [e1]; exact c2.symm

/-! ## 2. The end -/

/-- **`Perch` with `Snug`, `j` not firm: impossible in a run that is not over up to `T`**, whatever colours the half of `l` has.  If `l` rests, or sinks not under the row of `j`, or no follower has a later rank than `j`, the state is `CalmRun` (8009).
Else `l` sinks from an old look; all followers of its half but one were at most `3/4` lower than `l`, so two of them have their rows above the row of `j`, and the state is `SinkDown` (8038). -/
theorem perchClear_loose_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (calmEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (Z : Snug r α c X t) (F : ¬ Firm (plc r α c t) w.1.col j) : False := by
  have D := O.duo
  have hE1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs SevenLooseReturn.outEpochs; omega)
  obtain ⟨hue, rest⟩ := perchClear_rest O n8 hH hN K st first hE1 home home' h Z F
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, -, -, -⟩ := perch_places O n8 hH hN K st first hE1 h
  have ij := inner_of tm (mem_half.1 h.mem).1
  have jb : ∀ k, Own b (plc r α c t k).1 → k ≠ j := fun k ok hk => by
    rw [hk] at ok; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol ij.foll) ok (mem_half.1 h.mem).2)
  have core : ∀ k, Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → NearCore r α c b b' l l' j k (Firm (plc r α c t) w.1.col j) X (X - deep (plc r α c t) w.1.col b' j) t := fun k ik ok =>
    perchClear_core O n8 hH hN K st first hE1 home home' inw h F (mem_half.2 ⟨ik.foll, ok⟩) (rest k ik (jb k ok)).2.2.ge
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  obtain ⟨k, hk⟩ : (halfOf (plc r α c t) b).Nonempty := Finset.card_pos.1 (by omega)
  have K₀ := core k (inner_of tm (mem_half.1 hk).1) (mem_half.1 hk).2
  obtain ⟨q1, -⟩ := calm_quiet O n8 hH hN K₀ (epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs; omega))
  have aim : (tgt r α c t l).1 = b := SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 h.aim)
  have rj := calm_row w.1.col X j
  have lj : rowOf w.1.col X j ≤ (plc r α c t l).2 := by
    rcases h.lead with h | h | ⟨-, h, -⟩
    · linarith
    · exact h.ge
    · exact h
  have old := calm_lead O.symm n8 hH.symm hN (SevenLastHomeInside.rooted_symm K) st first hE1 home aim
  have down : (tgt r α c t l).2 ≤ (plc r α c t l).2 := old.elim (fun h => h.le) And.left
  -- while `l` sinks, two followers of its half are at most `3/4` under it
  have near : (tgt r α c t l).2 = (plc r α c t l).2 ∨ ∃ k₁ k₂, k₁ ≠ k₂ ∧ (k₁ ∈ halfOf (plc r α c t) b ∧ (plc r α c t l).2 - 3 / 4 ≤ rowOf w.1.col X k₁) ∧
      (k₂ ∈ halfOf (plc r α c t) b ∧ (plc r α c t l).2 - 3 / 4 ≤ rowOf w.1.col X k₂) := by
    refine old.imp id fun ⟨_, ν, hν⟩ => ?_
    have h2 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b) (a := ν)
    obtain ⟨k₁, m1, k₂, m2, ne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c t) b).erase ν).card by omega)
    have low : ∀ g ∈ (halfOf (plc r α c t) b).erase ν, g ∈ halfOf (plc r α c t) b ∧ (plc r α c t l).2 - 3 / 4 ≤ rowOf w.1.col X g := fun g hg => by
      obtain ⟨gν, hg⟩ := Finset.mem_erase.1 hg
      obtain ⟨fg, og⟩ := mem_half.1 hg
      have h1 := hν g hg gν
      rw [(rest g (inner_of tm fg) (jb g og)).2.2] at h1
      exact ⟨hg, h1⟩
    exact ⟨k₁, k₂, ne, low k₁ m1, low k₂ m2⟩
  have below : (tgt r α c t l).2 = (plc r α c t l).2 ∨ (plc r α c t l).2 < X := near.imp id fun ⟨k₁, _, _, ⟨_, h1⟩, _⟩ => by linarith [calm_row w.1.col X k₁]
  obtain ⟨Up', -⟩ := K₀.lead'.resolve_right fun H' => absurd H'.2 (not_le.2 inw)
  obtain ⟨u1, u2⟩ := Up'.high
  have hφ := K₀.high
  have top := (SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE1 (by unfold SevenLooseReturn.outEpochs; omega))).2 home' inw
  have inn : offs b' (plc r α c t l').1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0 := ⟨by rw [home', offs_base D.b0'], inw.le⟩
  have high : (X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 1 / 3 ≤ (tgt r α c t l').2) ∧ X - deep (plc r α c t) w.1.col b' j ≤ (plc r α c t l').2 ∧ X - deep (plc r α c t) w.1.col b' j ≤ (tgt r α c t l').2 :=
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have fall : rowOf w.1.col X j < (plc r α c t j).2 → (tgt r α c t l').2 < X := fun _ => by rw [← h.level]; exact top.1
  by_cases la : rowOf w.1.col X j ≤ (tgt r α c t l).2 ∨ ∀ g, Inner w.1.n (plc r α c t g).1 → g ≠ j → rowOf w.1.col X j ≤ rowOf w.1.col X g
  · have S : CalmRun r α c b b' l l' j (Firm (plc r α c t) w.1.col j) X (X - deep (plc r α c t) w.1.col b' j) t :=
      ⟨core, hue, rest, ⟨home, aim⟩, inn, ⟨down, below.imp (fun eq => Prod.ext (aim.trans home.symm) eq) id⟩, la, .inr ⟨high, sink j ij, fall⟩⟩
    exact S.ends O n8 hH hN hJ F hE
  push Not at la
  obtain ⟨lo, g, ig, gj, hg⟩ := la
  have ne : (tgt r α c t l).2 ≠ (plc r α c t l).2 := ne_of_lt (lo.trans_le lj)
  obtain ⟨k₁, k₂, nk, ⟨m1, h1⟩, m2, h2⟩ := near.resolve_left ne
  have two : ∀ k ∈ halfOf (plc r α c t) b, (plc r α c t l).2 - 3 / 4 ≤ rowOf w.1.col X k → Inner w.1.n (plc r α c t k).1 ∧ Own b (plc r α c t k).1 ∧ rowOf w.1.col X j < rowOf w.1.col X k := fun k hk h4 => by
    obtain ⟨fk, ok⟩ := mem_half.1 hk
    have ik := inner_of tm fk
    exact ⟨ik, ok, lt_of_le_of_ne (calm_whole (by linarith)) (sinking_rows_ne (rest k ik (jb k ok)).1.symm)⟩
  have S : SinkDown r α c b b' l l' j (Firm (plc r α c t) w.1.col j) X (X - deep (plc r α c t) w.1.col b' j) t :=
    ⟨⟨core, hue, rest, ⟨home, aim⟩, inn, ⟨k₁, k₂, nk, two k₁ m1 h1, two k₂ m2 h2⟩, g, ig, gj, hg⟩, ⟨lo, lj, below.resolve_left ne⟩, high, sink j ij, fall⟩
  exact S.ends O n8 hH hN hJ F hE

/-! ## 3. What is left -/

/-- **What is left of `Perch`, a condition on the state at `t` only**: `PerchClear`, and `j` is firm (the leader `l'` of its half cannot call it down). -/
def PerchFirm (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  PerchClear r α c b b' j X t ∧ Firm (plc r α c t) w.1.col j

/-- **It is part of the residual of 8038.** -/
theorem PerchFirm.clear (h : PerchFirm r α c b b' j X t) : PerchClear r α c b b' j X t := h.1

/-- **The colours in what is left**: `l'` has not the colour of `j`, or a companion of `j` has it; and `l` has the colour of `j`, or it looks at `t`. -/
theorem PerchFirm.hues (D : Duo r α c e b b' l l') (h : Perch r α c b b' l l' j X t) (S : PerchFirm r α c b b' j X t) :
    (w.1.col l' ≠ w.1.col j ∨ ∃ f ∈ halfOf (plc r α c t) b', f ≠ j ∧ w.1.col f = w.1.col j) ∧ (w.1.col l = w.1.col j ∨ r.Looks t l) := by
  refine ⟨or_iff_not_imp_left.2 fun hc => ?_, h.hue⟩
  obtain ⟨k, ik, kc, near⟩ := S.2 b' l' (D.lead' t) (not_not.1 hc) (mem_half.1 h.mem).2
  refine ⟨k, mem_half.2 ⟨ik.foll, ?_⟩, fun kj => by rw [kj] at near; exact lt_irrefl _ near, kc⟩
  exact (SevenLastCaseOne.half_own D (plc r α c t k).1).resolve_left fun o => (h.rows k (mem_half.2 ⟨ik.foll, o⟩)).2 kc

/-- **`PerchClear` at a first last step: over in time or `PerchFirm`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchFirm (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (h' : PerchClear r α c b b' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchFirm r α c b b' j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  exact .inr ⟨h', by_contra fun F => perchClear_loose_ends ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hH hN hJ K st first hE home home' inw h h'.2.2 F⟩

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchFirm`. -/
structure InPerchFirm (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchFirm r α c b b' j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`. -/
def HomePerchFirm (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchFirm r α c b b' l l' X t)

/-- It is part of `HomePerchClear`. -/
theorem HomePerchFirm.clear (h : HomePerchFirm r α c b b' l l' t) : HomePerchClear r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.clear⟩⟩⟩]

/-- `HomePerchClear` at the first last step: over in time or `HomePerchFirm`. -/
theorem over_or_firm (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchClear r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchFirm r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchFirm D n8 hF hH hN hJ K st first hE home home' h.old.old.old.old.old.old.old.old.old.inw hP h5).imp id fun h6 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h6⟩⟩⟩

/-- **Case B with both leaders home, reduced to `PerchFirm`**: `crestEpochs + calmEpochs` epochs, as many as for `HomePerchClear`. -/
theorem over_or_homePerchFirm (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1) + calmEpochs J N) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchFirm r α c b b' l l' t ∨ HomePerchFirm r α c b' b l' l t := by
  have E2 : r.EpochsBetween (calmEpochs J N) t T := epochs_fewer hE (by omega)
  rcases over_or_homePerchClear D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_firm D n8 hF hH hN hJ K st first E2 home home' h).imp id .inl
  · exact (over_or_firm D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E2 home' home h).imp id .inr

end SevenLastHomeInPerchClear

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
