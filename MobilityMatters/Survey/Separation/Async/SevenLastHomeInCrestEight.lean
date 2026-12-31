module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInForeign
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerchThree

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: a misread colour with `Crest`

Hub task 7880, after 7868 (`SevenLastHomeInForeign.lean`) and 7867 (`SevenLastHomeInPerchThree.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: a misread colour with `Crest` at a first last step leads in time to the end of the start, unless one of the three cases of `Stray` occurs.  That these do not occur, or that they end, is open.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is off its base column, here strictly inside.  `X` is the level that the robot reads which looks at `t` (`Reads`), and `Y` the height of `l'` at `t`.
`Foreign`: a follower `i` is called at `t` for a colour `a` that is not its own, more than `1/2` from its own row under `X`.  `Crest`: `Y ≥ X - 1/4`, and exactly one follower `j` of the half of `l'` is above its row for `Y`.

## Results

1. **A lost follower ends the start** (`Lost.ends`), every even `n ≥ 8`, any number of colours.  In the state `Lost`, `l'` is up at `U - 1/3` or higher and one follower `i` is more than `7/12` under its row for `U`, with its target.  Then the start is over within `lostEpochs J N` epochs.
2. **The misread colour with `Crest`** (`over_or_stray`), every even `n ≥ 8`: over in time, or `Stray`.  `Kept` is not used.  By the place of the misreader `i`:
   * *`i` under its own row* (a later colour), in the half of `l`: over in time.  In the half of `l'`: over in time if `X ≤ Y`, and also if `Y < X` and `l'` aims higher than `X - 1/2`.
   * *`i` above its own row* (an earlier colour), in the half of `l'` and not `j`: impossible.
   * *`i` above its own row*, in the half of `l`: over in time, or `Shallow` or `Fallen` for the height `Y` (the states of `SevenLastHomeInPerchThree`).
   * *`i = j` above its own row*: over in time if a follower is more than `7/12` under its row for `Y`; else open.
3. **The residual** (`over_or_inCrestEight`, `over_or_homeCrestEight`), even `n ≥ 8`: over in time, or `InCrestEight` in place of `InEight`.  `InCrestEight` has `n = 8`, and a misread colour with `Crest` and `Stray`, or no misread colour and `Perch` with at least three colours and `PerchLeft`.

## Why

* **Two followers of one half, not `i`, are never both under their rows for `X`, nor both above** (`not_both`): both would be the closest one of the colour of one leader.  So if two of them are not above their rows for `Y`, then `X ≤ Y` (`level_le`).
* **In the state `Lost` only `i` sees a level** (`shut_but`): for each other robot the leader puts a level at `U - 1/3` or higher, and `i` puts it lower.  So all others keep their targets, and `l'` never gets a good view (`Lost.not_snd`).  `i` itself may look and move for ever, but each time to a place far under its row (`lost_look`).
* **`l'` stays on one height** from its next look on (`Lost.look_lead`), or it leaves its base outwards on one height, and `SevenLastManyEightRest.Off.ends` ends this.  A leader is never far above a follower (`Opn.rels`), so the one height gives a bound from below for all followers, also for `i`.  This is what `SevenLastAloneAfter.dark_over` needs.
* **`i` above its row in the half of `l`**: `X ≤ Y`, so `j` is above its row for `X`, and it calls `l`; `l` has the colour of `j`.  With `SevenLastHomeInTop.crest_past` and `aim_high` this is the state of `SevenLastHomeInPerchThree.State.falls`, unless it is `Shallow`.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`); *Frame* is `hF : IsFrame`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`, *Long* with `crestEpochs`.
*Team* is `tm` and `ho` (a team of even size on its columns).  *Lost* is `L : Lost …` at `t`; *In time* is `ht : t ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_stray`** (item 1 of the task, in part) | Duo, `8 ≤ n`, Frame, Bounds, Rooted, Exit, `hE'` (`1 + restEpochs J N` epochs), `hE₂` (`lostEpochs J N` epochs), Home, Inside, `hf : Foreign`, `hC : Crest` | PROVED: over in time, or `Stray` |
| **`over_or_inCrestEight`** (item 2, in part) | Duo, `8 ≤ n`, Frame, Bounds, Rooted, Long, Home, `R : Reads`, `h : InEight` | PROVED: over in time, or `InCrestEight` |
| **`over_or_homeCrestEight`** | Duo, `8 ≤ n`, Frame, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeCrestEight` for one of the two leaders |
| `HomeCrestEight.eight` | `h : HomeCrestEight` | PROVED: `HomeEight` holds |
| **`Lost.ends`** | Lost, Open, `8 ≤ n`, Bounds, `hE` (`lostEpochs J N` epochs from `t` to `T`) | PROVED: contradiction, so the start is over by `T` |
| `Lost.next` | Lost, Open, `8 ≤ n`, In time | PROVED: `Lost` after one event, or `Off` |
| `Lost.level` | Lost, Open, In time, `hh` (`l'` and its target at the height `h`) | PROVED: the same after one event |
| `Lost.look` | Lost, Open, `8 ≤ n`, In time, `hl` (`i` looks) | PROVED |
| `Lost.look_lead` | Lost, Open, In time, `hl` (`l'` looks) | PROVED: a level target |
| `Lost.stay` | Lost, Open, In time, `ik` (`k` is not `i`), `hk` (`k` is a follower) | PROVED: `k` keeps its target |
| `Lost.no_home`, `Lost.not_snd` | Lost, Duo; for `not_snd` also `ip` (the robot is not `i`) | PROVED |
| `shut_but`, `not_snd_but` | Team, `hq`, `high` (a leader at `Y - 1/3` or higher), `hi`, `low` (a follower `i` more than `7/12` under its row for `Y`), `ij` (`j` is not `i`); `shut_but` also `hc`, `cf` (the colours shown: from the palette, true for all followers but `j`) | PROVED, one view |
| `not_both` | Team, `hb`, `hb'`, `ne` (the two bases), `hg`, `hg'`, `gg`, `gi`, `gi'` (two followers of one half, not `i`), `V : Views` of `i` | PROVED, one view |
| `level_le` | as `not_both`, with `lg`, `lg'` (the two not above their rows for `Y`) | PROVED, one view |
| `lost_look` | as `level_le`, with `8 ≤ n`, `hW`, `hH` (no waiting line, no home line), `home` (all leaders on their base columns), `hi`, `hT` (a follower and its look; this in place of `V`), `hq`, `high` (a leader at `U - 1/3` or higher), `UY` (`U ≤ Y < U + 1/6`), `ceil` (all followers at `Y - 1` or lower), `low` (`i` more than `7/12` under its row for `U`) | PROVED, one look |
| `Lost`, `lostEpochs`, `Stray`, `InCrestEight`, `HomeCrestEight` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  The step of `l'` in `Lost.next` follows `SevenLastHomeInPerchThree.Up.next`, which asks for two colours among the followers.

**Not covered here.**

* **What follows `InCrestEight`**, and which of its cases occur at a first last step.  In full they are, all with `n = 8` and the fields of `InEight`:
  * *a misread colour, `Crest` and `Stray`*, in one of three cases.  (1) The misreader is `j` itself, `3/4` or more above its own row, `X ≤ Y`, and no follower is more than `7/12` under its row for `Y`.  (2) The misreader is in the half of `l`, `3/4` or more above its own row, `X ≤ Y`, no follower of this half is more than `7/12` under its
    row for `Y`, and `j` is `Shallow` for `Y`, or the run passes through `Fallen` for `Y` within one epoch; the second is a condition on a later state.  (3) The misreader is in the half of `l'`, not `j`, `3/4` or more under its own row, `Y < X`, and `l'` aims at `X - 1/2` or lower.  None of them is shown to end, nor to be impossible, and no run with one of them is given;
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`: what `SevenLastHomeInPerchThree` leaves.  Nothing new here.
* So item (2) of the task, `Perch` as the only case, is **not** reached.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeCrestEight` as it is, for every even `n ≥ 8`.
* **A leader off its base column at `t`**; case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInCrestEight

/-! ## 1. One view -/

section view

open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd)
open SevenLastFalls (Views)
open SevenLastBadInside (Shown)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (lead_le foll_ge same_level)
open SevenLastManyEight (mix_lt)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g g' i j p q : Fin n} {a : Fin m} {b β v U Y Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- **A leader at `Y - 1/3` or higher and a follower `i` more than `7/12` under its row for `Y`: no level fits the view of another robot `j`.** -/
theorem shut_but (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (high : Y - 1 / 3 ≤ (x q).2) (hi : Foll n (x i).1) (low : (x i).2 < rowOf col Y i - 7 / 12) (ij : i ≠ j)
    (hc : ∀ k, c k ∈ palette col) (cf : ∀ f, f ≠ j → Foll n (x f).1 → c f = col f) :
    ¬ (InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) := fun hS => by
  have h1 := lead_le tm ho hq hc hS
  have h2 := foll_ge hi hS
  rw [cf i ij hi] at h2
  unfold rowOf row at low
  linarith

/-- So the view of another robot is not good. -/
theorem not_snd_but (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (high : Y - 1 / 3 ≤ (x q).2) (hi : Foll n (x i).1) (low : (x i).2 < rowOf col Y i - 7 / 12) (ij : i ≠ j) : ¬ Snd col x j := by
  rintro ⟨a, ha, -, Ξ, h1⟩
  have e1 : Shown x (fun k => if k = j then a else col k) 0 = Finset.univ.image fun k => (x k, if k = j then a else col k) := by
    unfold Shown; simp only [sub_zero]
  rw [← e1] at h1
  refine shut_but tm ho hq high hi low ij (fun k => ?_) (fun f hf _ => ite_eq_right hf) h1
  show (if k = j then a else col k) ∈ _
  split_ifs
  · exact ha
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ k)

/-- **Two followers of one half are not both under their rows, nor both above them**, in the view of a third robot `i`: both would be the closest one of one colour to one leader. -/
theorem not_both (tm : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hb' : Base n β) (ne : b ≠ β) (hg : Mem x b g) (hg' : Mem x b g') (gg : g ≠ g') (gi : g ≠ i) (gi' : g' ≠ i) (V : Views col x i a Ξ) :
    ¬ (gap col x Ξ g < 0 ∧ gap col x Ξ g' < 0) ∧ ¬ (0 < gap col x Ξ g ∧ 0 < gap col x Ξ g') := by
  have key : ∀ {β₀}, (∀ {k p β₁}, k = g ∨ k = g' → Leads x β₁ p → Towards x β₁ k (gap col x Ξ k) → β₁ = β₀) → gap col x Ξ g ≠ 0 → gap col x Ξ g' ≠ 0 → False := by
    intro β₀ one h1 h2
    obtain ⟨β₁, p, hp, hc, ht, cl, -⟩ := (V.others g gi hg.1.foll).2 h1
    obtain ⟨β₂, p', hp', hc', ht', cl', -⟩ := (V.others g' gi' hg'.1.foll).2 h2
    obtain rfl := one (.inl rfl) hp ht
    obtain rfl := one (.inr rfl) hp' ht'
    obtain rfl := tm.lead_one hp hp'
    exact gg (SevenHaltSix.only_one tm ho hp.1 hg.1.foll hg'.1.foll (cl g' gi' hg'.1.foll (hc'.symm.trans hc)) (cl' g gi hg.1.foll (hc.symm.trans hc')))
  have mem : ∀ {k}, k = g ∨ k = g' → Mem x b k := by rintro k (rfl | rfl); exacts [hg, hg']
  refine ⟨fun ⟨h1, h2⟩ => key (β₀ := b) (fun {k p β₁} hk hp ht => ?_) h1.ne h2.ne, fun ⟨h1, h2⟩ => key (β₀ := β) (fun {k p β₁} hk hp ht => ?_) h1.ne' h2.ne'⟩
  · have hs : gap col x Ξ k < 0 := by rcases hk with rfl | rfl; exacts [h1, h2]
    rcases ht with ⟨-, h⟩ | ⟨h, -⟩
    · exact own_unique hp.1 hb (tm.onCol (mem hk).1.foll) h (mem hk).2
    · exact absurd h hs.not_gt
  · have hs : 0 < gap col x Ξ k := by rcases hk with rfl | rfl; exacts [h1, h2]
    rcases ht with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hs.not_gt
    · by_contra hne
      have h3 := SevenLastHomeWide.bases ho hb hb' ne
      rcases (base_even ho).1 hb with h4 | h4 <;> rcases (base_even ho).1 hp.1 with h5 | h5
      · exact h (by rw [h5, ← h4]; exact (mem hk).2)
      · exact hne (by rw [h3, h4, h5])
      · exact hne (by rw [h3, h4, h5, neg_neg])
      · exact h (by rw [h5, ← h4]; exact (mem hk).2)

/-- **The level that `i` reads is at most `Y`**, if two other followers of one half are not above their rows for `Y`. -/
theorem level_le (tm : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hb' : Base n β) (ne : b ≠ β) (hg : Mem x b g) (hg' : Mem x b g') (gg : g ≠ g') (gi : g ≠ i) (gi' : g' ≠ i) (V : Views col x i a Ξ)
    (lg : (x g).2 ≤ rowOf col Y g) (lg' : (x g').2 ≤ rowOf col Y g') : Ξ ≤ Y := by
  by_contra h
  refine (not_both tm ho hb hb' ne hg hg' gg gi gi' V).1 ⟨?_, ?_⟩
  · unfold gap; unfold rowOf row at lg ⊢; linarith
  · unfold gap; unfold rowOf row at lg' ⊢; linarith

/-- **One look of a follower `i` that is more than `7/12` under its row for `U`**, both leaders on their base columns, one of them at `U - 1/3` or higher, all followers at `Y - 1` or lower, `U ≤ Y < U + 1/6`, and two others of one half not above their rows for `Y`:
its new target is again more than `7/12` under its row for `U`. -/
theorem lost_look (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (home : ∀ b l, Leads x b l → (x l).1 = b) (hi : Foll n (x i).1) (hT : Turn col x i ρ z)
    (hq : Leads x v q) (high : U - 1 / 3 ≤ (x q).2) (UY : U ≤ Y ∧ Y < U + 1 / 6) (ceil : ∀ f, Foll n (x f).1 → (x f).2 ≤ Y - 1) (hb : Base n b) (hb' : Base n β) (ne : b ≠ β) (hg : Mem x b g) (hg' : Mem x b g') (gg : g ≠ g')
    (gi : g ≠ i) (gi' : g' ≠ i) (lg : (x g).2 ≤ rowOf col Y g) (lg' : (x g').2 ≤ rowOf col Y g') (low : (x i).2 < rowOf col U i - 7 / 12) : z.2 < rowOf col U i - 7 / 12 := by
  rcases SevenLastDown.look_why tm ho hi hT home with rfl | ⟨a, Z, V, γ, s, g0, g1, ez, hs⟩
  · exact low
  rcases SevenLastBadInside.gate tm hW hH hi hT with rfl | ⟨c, hc, cf, Ξ, hS⟩
  · exact low
  have h1 := lead_le tm ho hq hc hS
  have hY := same_level tm ho n8 home V hc cf hS fun f hf => by linarith [ceil f hf]
  have h2 := level_le tm ho hb hb' ne hg hg' gg gi gi' V lg lg'
  have s4 : s ≤ 1 / 4 := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have own := (abs_le.1 V.own.1).1
  have rr : (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) a := by
    have : rk (palette col) (col i) < rk (palette col) a := by
      by_contra hcon
      have : (rk (palette col) a : ℝ) ≤ rk (palette col) (col i) := by exact_mod_cast not_lt.1 hcon
      unfold row at own
      unfold rowOf row at low
      linarith
    exact_mod_cast this
  have h3 : row Z (rk (palette col) a) + s < rowOf col U i - 7 / 12 := by unfold rowOf row; linarith [UY.2]
  rw [ez]
  exact mix_lt g0 g1 low h3

end view

/-! ## 2. A follower that is lost far under its row -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastManyEight (mix_lt)
open SevenLastManyEightRest (Off rim_next)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up row_deep)
open SevenLastAloneAfter (Dark dark_over darkEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β H Y U h : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' i k p : Fin w.1.n} {s t u T N J : ℕ}

/-- **The state with a lost follower `i`**: `i` is more than `7/12` under its row for `U` with its target (`low`), `U ≤ Y < U + 1/6` (`lev`); two other followers `g`, `g'` of one half are not above their rows (`marks`); no follower is above `Y - 1` (`ceil`); the leader `l'` is up for `U` (`up`), and `l` does not come
back from `2/5` or farther out (`rim`). -/
structure Lost (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' β Y U : ℝ) (l l' i g g' : Fin w.1.n) (t : ℕ) : Prop where
  inn : Inner w.1.n (plc r α c t i).1
  low : (plc r α c t i).2 < rowOf w.1.col U i - 7 / 12 ∧ (tgt r α c t i).2 < rowOf w.1.col U i - 7 / 12
  half : β = b ∨ β = b'
  two : g ≠ g' ∧ g ≠ i ∧ g' ≠ i
  mem : Mem (plc r α c t) β g ∧ Mem (plc r α c t) β g'
  marks : ∀ k, k = g ∨ k = g' → (plc r α c t k).2 ≤ rowOf w.1.col Y k ∧ (tgt r α c t k).2 ≤ rowOf w.1.col Y k
  ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ Y - 1 ∧ (tgt r α c t k).2 ≤ Y - 1
  lev : U ≤ Y ∧ Y < U + 1 / 6
  up : Up r α c b' U l' t
  rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1

theorem Lost.no_home (L : Lost r α c b b' β Y U l l' i g g' t) (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, h', -⟩
  have h1 := h i L.inn
  obtain ⟨⟨h2, -⟩, h3⟩ := h' b' l' (D.lead' t)
  have := row_deep (w := w) U i
  linarith [L.low.1, L.up.high.1, L.up.inn]

/-- No robot but `i` has a good view. -/
theorem Lost.not_snd (L : Lost r α c b b' β Y U l l' i g g' t) (D : Duo r α c e b b' l l') (ip : i ≠ p) : ¬ Snd w.1.col (plc r α c t) p := by
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, q, hq, h⟩ := out
    exact SevenMixed.out_not_snd hq h (SevenRowGroups.ne_zero D.n5 D.even hq.1) p
  · exact not_snd_but (team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩) D.even (D.lead' t) L.up.high.1 L.inn.foll L.low.1 ip

/-- Every other follower keeps its target. -/
theorem Lost.stay (L : Lost r α c b b' β Y U l l' i g g' t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (ik : i ≠ k) (hk : Inner w.1.n (plc r α c t k).1) : tgt r α c (t + 1) k = tgt r α c t k := by
  have D := O.duo
  rcases D.one t k with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  rw [e0]
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact SevenLastInsideOld.out_still O ht hk hT hp h
  have tm := team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩
  refine (SevenLastBadInside.gate tm (O.no_wait ht) (L.no_home D) hk.foll hT).resolve_right ?_
  rintro ⟨c, hc, cf, Ξ, hS⟩
  exact shut_but tm D.even (D.lead' t) L.up.high.1 L.inn.foll L.low.1 ik hc cf hS

/-- The new target of `i` is far under its row too. -/
theorem Lost.look (L : Lost r α c b b' β Y U l l' i g g' t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hl : r.Looks t i) : (tgt r α c (t + 1) i).2 < rowOf w.1.col U i - 7 / 12 := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    rw [SevenLastInsideOld.out_still O ht L.inn hT hp h]; exact L.low.1
  have tm := team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩
  by_cases hz : tgt r α c (t + 1) i = plc r α c t i
  · rw [hz]; exact L.low.1
  by_cases home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  · obtain ⟨β', hb, hb', ne⟩ : ∃ β', Base w.1.n β ∧ Base w.1.n β' ∧ β ≠ β' := by
      rcases L.half with h | h
      · exact ⟨b', by rw [h]; exact (D.lead t).1, (D.lead' t).1, by rw [h]; exact D.ne⟩
      · exact ⟨b, by rw [h]; exact (D.lead' t).1, (D.lead t).1, by rw [h]; exact D.ne.symm⟩
    exact lost_look tm D.even n8 (O.no_wait ht) (L.no_home D) home L.inn.foll hT (D.lead' t) L.up.high.1 L.lev (fun f hf => (L.ceil f (SevenLooseHalt.inner_of tm hf)).1) hb hb' ne L.mem.1 L.mem.2
      L.two.1 L.two.2.1 L.two.2.2 (L.marks g (.inl rfl)).1 (L.marks g' (.inr rfl)).1 L.low.1
  · push Not at home
    obtain ⟨-, -, -, -, -, -, h⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) (L.no_home D) L.inn.foll hT hz home
    exact h.trans_lt L.low.1

/-- **A look of `l'` in this state is level**, and not inwards. -/
theorem Lost.look_lead (L : Lost r α c b b' β Y U l l' i g g' t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') : (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have il : i ≠ l' := fun h => L.inn b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  obtain ⟨W, ⟨-, hm⟩, h1⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' (D.look hl).2.2 (by linarith [L.up.inn]) (L.no_home D) (O.no_wait ht) (L.not_snd D il)
  have h2 := hm i L.inn
  have h3 := row_deep (w := w) U i
  have h4 := L.low.1
  have h5 := L.up.high.1
  rcases h1 with h1 | ⟨h1, -⟩ | ⟨-, -, h1⟩
  · linarith
  · exact h1
  · linarith

/-- **One event**: the state goes on, or `l'` has left its base outwards on one height. -/
theorem Lost.next (L : Lost r α c b b' β Y U l l' i g g' t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) :
    Lost r α c b b' β Y U l l' i g g' (t + 1) ∨ ∃ X, Off r α c b b' X l l' i (t + 1) := by
  have D := O.duo
  have il : i ≠ l := fun h => L.inn b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  have rim := rim_next D.symm (L.no_home D) (L.not_snd D il) L.rim
  have le : ∀ {k y}, (plc r α c t k).2 ≤ y → (tgt r α c t k).2 ≤ y → (plc r α c (t + 1) k).2 ≤ y := fun {k y} h1 h2 => by
    rcases D.one t k with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
    · rw [e1]; exact h1
  have low : (plc r α c (t + 1) i).2 < rowOf w.1.col U i - 7 / 12 ∧ (tgt r α c (t + 1) i).2 < rowOf w.1.col U i - 7 / 12 := by
    rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · exact ⟨by rw [e1, SevenOver.part_snd]; exact mix_lt g0 g1 L.low.1 L.low.2, by rw [e2]; exact L.low.2⟩
    · exact ⟨by rw [e1]; exact L.low.1, L.look O n8 ht hl⟩
  have deep := row_deep (w := w) U i
  have ceil : ∀ k, Inner w.1.n (plc r α c (t + 1) k).1 → (plc r α c (t + 1) k).2 ≤ Y - 1 ∧ (tgt r α c (t + 1) k).2 ≤ Y - 1 := fun k hk => by
    by_cases ik : i = k
    · subst ik; exact ⟨by linarith [low.1, L.lev.1], by linarith [low.2, L.lev.1]⟩
    · have hk := D.inner t hk
      exact ⟨le (L.ceil k hk).1 (L.ceil k hk).2, by rw [L.stay O ht ik hk]; exact (L.ceil k hk).2⟩
  have mem : ∀ {k}, Mem (plc r α c t) β k → Mem (plc r α c (t + 1)) β k := fun hk => ⟨D.inner _ hk.1, by rw [D.column (t + 1) hk.1]; exact hk.2⟩
  have marks : ∀ k, k = g ∨ k = g' → (plc r α c (t + 1) k).2 ≤ rowOf w.1.col Y k ∧ (tgt r α c (t + 1) k).2 ≤ rowOf w.1.col Y k := fun k hk => by
    have h1 : i ≠ k ∧ Inner w.1.n (plc r α c t k).1 := by
      rcases hk with rfl | rfl
      · exact ⟨L.two.2.1.symm, L.mem.1.1⟩
      · exact ⟨L.two.2.2.symm, L.mem.2.1⟩
    exact ⟨le (L.marks k hk).1 (L.marks k hk).2, by rw [L.stay O ht h1.1 h1.2]; exact (L.marks k hk).2⟩
  have go : Up r α c b' U l' (t + 1) → Lost r α c b b' β Y U l l' i g g' (t + 1) := fun h =>
    ⟨D.inner _ L.inn, low, L.half, L.two, ⟨mem L.mem.1, mem L.mem.2⟩, marks, ceil, L.lev, h, rim⟩
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := L.up
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have x1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1, SevenOver.part_fst, offs_mix D.b0']
    have x2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1, SevenOver.part_snd]
    have h1 : U - 1 / 3 ≤ (plc r α c (t + 1) l').2 := by
      rw [x2]; nlinarith [mul_nonneg g0 (sub_nonneg.2 u2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 u1)]
    rcases le_or_gt (offs b' (tgt r α c t l').1) 0 with h | h
    · refine .inl (go ⟨⟨h1, by rw [e2]; exact u2⟩, ?_, .inl (by rw [e2]; exact h)⟩)
      rw [x1]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (neg_nonneg.2 u3), mul_nonneg g0 (neg_nonneg.2 h)]
    · have h2 := u4.resolve_left (not_le.2 h)
      have h3 : (tgt r α c (t + 1) l').2 = (plc r α c (t + 1) l').2 := by rw [e2, x2, h2]; ring
      rcases le_or_gt (offs b' (plc r α c (t + 1) l').1) 0 with h4 | h4
      · exact .inl (go ⟨⟨h1, by rw [e2]; exact u2⟩, h4, .inr h3⟩)
      · exact .inr ⟨_, ⟨h4, by rw [e2]; exact h⟩, rim, D.inner _ L.inn, ⟨by linarith [low.1], by linarith [low.2]⟩, .inl ⟨rfl, h3⟩⟩
  · have h1 := L.look_lead O ht hl
    exact .inl (go ⟨⟨by rw [e1]; exact u1, by rw [h1]; exact u1⟩, by rw [e1]; exact u3, .inr (by rw [h1, e1])⟩)

/-- Once the height of `l'` and of its target is `h`, it stays `h`. -/
theorem Lost.level (L : Lost r α c b b' β Y U l l' i g g' t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hh : (plc r α c t l').2 = h ∧ (tgt r α c t l').2 = h) :
    (plc r α c (t + 1) l').2 = h ∧ (tgt r α c (t + 1) l').2 = h := by
  rcases O.duo.one t l' with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · exact ⟨by rw [e1, SevenOver.part_snd, hh.1, hh.2]; ring, by rw [e2]; exact hh.2⟩
  · exact ⟨by rw [e1]; exact hh.1, by rw [L.look_lead O ht hl]; exact hh.1⟩

/-- The number of epochs that end the state. -/
def lostEpochs (J N : ℕ) : ℕ := 1 + (darkEpochs J N + (N + 2))

/-- **The state with a lost follower does not stay open.**  `i` may look and change its target for ever; `l'` stays on one height, and this gives the bound from below that `dark_over` needs. -/
theorem Lost.ends (L : Lost r α c b b' β Y U l l' i g g' t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have t1 := epochs_le E₁
  have t2 := epochs_le E₂
  -- up to `T₁` the state goes on
  have main : ∀ τ, t ≤ τ → τ ≤ T₁ → Lost r α c b b' β Y U l l' i g g' τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => L
    | succ τ hτ ih =>
      intro h
      rcases (ih (by omega)).next O n8 (by omega) with h1 | ⟨X, F⟩
      · exact h1
      · exact (F.ends O hH hN (epochs_earlier h E₂)).elim
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨q, q1, q2, -, q4, q5⟩ := SevenLooseCut.next_look D E g
  have flat : ∀ τ, v ≤ τ → τ ≤ T₁ → (plc r α c τ l').2 = (plc r α c v l').2 ∧ (tgt r α c τ l').2 = (plc r α c v l').2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [v4, v5]⟩
    | succ τ hτ ih => exact fun h => (main τ (by omega) (by omega)).level O (by omega) (ih (by omega))
  have rest : ∀ τ, q ≤ τ → τ ≤ T₁ → plc r α c τ g = plc r α c q g ∧ tgt r α c τ g = plc r α c q g := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [q4, q5]⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      have L' := main τ (by omega) (by omega)
      refine ⟨?_, by rw [L'.stay O (by omega) L'.two.2.1.symm L'.mem.1.1, i2]⟩
      rcases D.one τ g with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, i1, i2]; exact mix_self _ _
      · rw [e1]; exact i1
  obtain ⟨-, hrel⟩ := O.rels hH
  have il : i ≠ l' := fun h => L.inn b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  obtain ⟨f1, f2⟩ := flat u (by omega) (by omega)
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := g) (y := (plc r α c q g).2) (F := (plc r α c v l').2 - (H + 4 * (palette w.1.col).card + 5)) (s := u) (T := T₁) D O.frame hH hN hJ (D.inner 0 L.mem.1.1)
    ⟨fun τ h1 h2 => (main τ (by omega) h2).no_home D, fun τ h1 h2 => (main τ (by omega) h2).not_snd D il,
      fun τ h1 h2 k hk => by
        have h3 := ((hrel τ (by omega)).2 k hk).1.1
        rw [(flat τ (by omega) h2).1] at h3
        linarith,
      fun τ h1 h2 => ⟨congrArg Prod.snd (rest τ (by omega) h2).1, congrArg Prod.snd (rest τ (by omega) h2).2⟩⟩
    ⟨by rw [f1]; linarith, by rw [f2]; linarith⟩ E₁
  exact O.opn u₀ (by omega) h2

end event

/-! ## 3. The foreign reader at the first last step -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half far)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Crest)
open SevenLastHomeWide (Mem)
open SevenLastHomeInForeign (InEight HomeEight over_or_homeEight)
open SevenLastHomeInRest (Past)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInPerch (early_of_perch three_colours)
open SevenLastHomeInPerchThree (Up Held State Shallow Fallen PerchLeft Aims nearer row_deep aim_high over_or_perchLeft)
open SevenLastManyEightRest (restEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {s t T N J : ℕ} {H X : ℝ}

/-- **What is left of the foreign reader.**  With `Y` the height of `l'`, `j` the one follower of the half of `l'` above its row for `Y`, and `i` a follower that is called for a colour `a`, not its own, in a view of the level `X`:
* `i = j`, it is `3/4` or more above its own row, `X ≤ Y`, and no follower is more than `7/12` under its row for `Y`; or
* `i` is in the half of `l`, `3/4` or more above its own row, `X ≤ Y`, no follower of this half is more than `7/12` under its row for `Y`, and the state of `j` at the level `Y` is `Shallow`, or passes through `Fallen` within one epoch; or
* `i` is in the half of `l'`, not `j`, `3/4` or more under its own row, `Y < X`, and `l'` aims at `X - 1/2` or lower. -/
def Stray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f ≤ 0) ∧
    ((i = j ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ X ≤ (plc r α c t l').2 ∧ ∀ k, Inner w.1.n (plc r α c t k).1 → rowOf w.1.col (plc r α c t l').2 k - 7 / 12 ≤ (plc r α c t k).2) ∨
      (i ∈ halfOf (plc r α c t) b ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ X ≤ (plc r α c t l').2 ∧ (∀ k ∈ halfOf (plc r α c t) b, rowOf w.1.col (plc r α c t l').2 k - 7 / 12 ≤ (plc r α c t k).2) ∧ (Shallow r α c b' j (plc r α c t l').2 t ∨
        ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)) ∨
      (i ∈ halfOf (plc r α c t) b' ∧ i ≠ j ∧ gap w.1.col (plc r α c t) X i ≤ -(3 / 4) ∧ (plc r α c t l').2 < X ∧ (tgt r α c t l').2 ≤ X - 1 / 2))

/-- **A foreign reader with `Crest` leads in time to the end of the start, or it is `Stray`.** -/
theorem over_or_stray (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T)
    (hE₂ : r.EpochsBetween (lostEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (hf : Foreign r α c X t) (hC : Crest r α c b' l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ Stray r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ?_
  have hb := D.lead t
  have hb' := D.lead' t
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D o.le o'.le
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  have gp : ∀ Z k, gap w.1.col (plc r α c t) Z k = (plc r α c t k).2 - (Z - ((rk (palette w.1.col) (w.1.col k) : ℝ) + 1 / 2)) := fun _ _ => rfl
  have ro : ∀ Z k, rowOf w.1.col Z k = Z - ((rk (palette w.1.col) (w.1.col k) : ℝ) + 1 / 2) := fun _ _ => rfl
  have mem : ∀ {β k}, k ∈ halfOf (plc r α c t) β → Mem (plc r α c t) β k := fun hk => ⟨inner_of tm (mem_half.1 hk).1, (mem_half.1 hk).2⟩
  obtain ⟨i, a, hi, V, ai, far₀⟩ := hf
  obtain ⟨top, j, hj, up, oth⟩ := hC
  have aim := aim_high O n8 hH hN K st first hE home' inw
  -- places of all followers under the level that is read
  have near : ∀ k, k ≠ i → Inner w.1.n (plc r α c t k).1 → |gap w.1.col (plc r α c t) X k| ≤ 1 / 4 := fun k ki hk => (V.others k ki hk.foll).1
  have own := abs_le.1 V.own.1
  have own : -(1 / 4) ≤ (plc r α c t i).2 - (X - ((rk (palette w.1.col) a : ℝ) + 1 / 2)) ∧ (plc r α c t i).2 - (X - ((rk (palette w.1.col) a : ℝ) + 1 / 2)) ≤ 1 / 4 := own
  have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 5 / 4 := fun k hk => by
    by_cases ki : k = i
    · rw [ki]; linarith [own.2]
    · have h1 := (abs_le.1 (near k ki hk)).2
      have h2 := row_deep (w := w) X k
      rw [gp] at h1; rw [ro] at h2; linarith
  have three := SevenLateSignals.half_three tm D.even n8 hb.1
  have three' := SevenLateSignals.half_three tm D.even n8 hb'.1
  -- two companions of `j`
  obtain ⟨f, hf, g, hg, fg⟩ : ∃ f ∈ (halfOf (plc r α c t) b').erase j, ∃ g ∈ (halfOf (plc r α c t) b').erase j, f ≠ g := by
    have h2 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b') (a := j)
    exact Finset.one_lt_card.1 (by omega)
  obtain ⟨fj, hf⟩ := Finset.mem_erase.1 hf
  obtain ⟨gj, hg⟩ := Finset.mem_erase.1 hg
  have low : ∀ k ∈ halfOf (plc r α c t) b', k ≠ j → (plc r α c t k).2 ≤ rowOf w.1.col (plc r α c t l').2 k := fun k hk kj => by
    have := oth k hk kj
    rw [gp] at this; rw [ro]; linarith
  -- no follower of the half of `l` is one of the half of `l'`
  have apart : ∀ {k k'}, k ∈ halfOf (plc r α c t) b → k' ∈ halfOf (plc r α c t) b' → k ≠ k' := fun h1 h2 h => by
    subst h
    exact D.ne (own_unique hb.1 hb'.1 (tm.onCol (mem_half.1 h1).1) (mem_half.1 h1).2 (mem_half.1 h2).2)
  -- a reader in the half of `l` reads a level that is not above `l'`
  have below : i ∈ halfOf (plc r α c t) b → X ≤ (plc r α c t l').2 := fun h =>
    level_le tm D.even hb'.1 hb.1 D.ne.symm (mem hf) (mem hg) fg (apart h hf).symm (apart h hg).symm V (low f hf fj) (low g hg gj)
  -- a follower `k` far under its row: the run is over
  have lost : ∀ {β Y U : ℝ} {k p q}, Inner w.1.n (plc r α c t k).1 → (β = b ∨ β = b') → p ∈ halfOf (plc r α c t) β → q ∈ halfOf (plc r α c t) β → p ≠ q → p ≠ k → q ≠ k → (plc r α c t p).2 ≤ rowOf w.1.col Y p →
      (plc r α c t q).2 ≤ rowOf w.1.col Y q → X ≤ Y → U ≤ Y → Y < U + 1 / 6 → U - 1 / 3 ≤ (plc r α c t l').2 → U - 1 / 3 ≤ (tgt r α c t l').2 → (plc r α c t k).2 < rowOf w.1.col U k - 7 / 12 → False := by
    intro β Y U k p q hk hβ hp hq pq pi qi lp lq XY h1 h2 h3 h4 h5
    refine Lost.ends (β := β) (Y := Y) (U := U) (l := l) (l' := l') (i := k) (g := p) (g' := q) ⟨hk, ⟨h5, (sink k hk).trans_lt h5⟩, hβ, ⟨pq, pi, qi⟩, ⟨mem hp, mem hq⟩, ?_, fun k hk => ?_, ⟨h1, h2⟩,
      ⟨⟨h3, h4⟩, o'.le, .inl inw.le⟩, fun h => by linarith⟩ O n8 hH hN hJ hE₂
    · rintro k (rfl | rfl)
      · exact ⟨lp, (sink _ (mem hp).1).trans lp⟩
      · exact ⟨lq, (sink _ (mem hq).1).trans lq⟩
    · have h6 := ceil k hk
      have h7 := sink k hk
      exact ⟨by linarith, by linarith⟩
  -- so no follower of the half of `l` is far under its row for the height of `l'`
  have firm : X ≤ (plc r α c t l').2 → ∀ k ∈ halfOf (plc r α c t) b, rowOf w.1.col (plc r α c t l').2 k - 7 / 12 ≤ (plc r α c t k).2 := fun XY k hk => by
    by_contra h
    exact lost (mem hk).1 (.inr rfl) hf hg fg (apart hk hf).symm (apart hk hg).symm (low f hf fj) (low g hg gj) XY le_rfl (by linarith) (by linarith) aim (not_le.1 h)
  have half : i ∈ halfOf (plc r α c t) b ∨ i ∈ halfOf (plc r α c t) b' :=
    (SevenLastCaseOne.half_own D (plc r α c t i).1).imp (fun h => mem_half.2 ⟨hi.1.foll, h⟩) fun h => mem_half.2 ⟨hi.1.foll, h⟩
  have jj := up
  rw [gp] at jj
  -- two followers of the half of `l` are not above their rows for the level that is read
  have pair : i ∈ halfOf (plc r α c t) b' → ∃ p ∈ halfOf (plc r α c t) b, ∃ q ∈ halfOf (plc r α c t) b, p ≠ q ∧ gap w.1.col (plc r α c t) X p ≤ 0 ∧ gap w.1.col (plc r α c t) X q ≤ 0 := fun hi' => by
    obtain ⟨p, hp, q, hq, k, hk, pq, pk, qk⟩ := Finset.two_lt_card.1 (by omega : 2 < (halfOf (plc r α c t) b).card)
    have nb : ∀ {u v}, u ∈ halfOf (plc r α c t) b → v ∈ halfOf (plc r α c t) b → u ≠ v → gap w.1.col (plc r α c t) X u ≤ 0 ∨ gap w.1.col (plc r α c t) X v ≤ 0 := fun {u v} hu hv uv => by
      by_contra h
      push Not at h
      exact (not_both tm D.even hb.1 hb'.1 D.ne (mem hu) (mem hv) uv (apart hu hi') (apart hv hi') V).2 h
    rcases nb hp hq pq with h | h
    · rcases nb hq hk qk with h' | h'
      · exact ⟨p, hp, q, hq, pq, h, h'⟩
      · exact ⟨p, hp, k, hk, pk, h, h'⟩
    · rcases nb hp hk pk with h' | h'
      · exact ⟨p, hp, q, hq, pq, h', h⟩
      · exact ⟨q, hq, k, hk, qk, h, h'⟩
  refine ⟨i, a, j, hi, V, ai, hj, up, oth, ?_⟩
  have rne : rk (palette w.1.col) a ≠ rk (palette w.1.col) (w.1.col i) := fun h => ai (rk_inj V.mem (mem_palette _ _) h)
  rcases lt_or_gt_of_ne rne with lt | gt
  · -- the colour is an earlier one: `i` is above its row
    have rr : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast lt
    have hh : 3 / 4 ≤ gap w.1.col (plc r α c t) X i := by rw [gp]; linarith [own.1]
    by_cases ij : i = j
    · have hi' : i ∈ halfOf (plc r α c t) b' := by rw [ij]; exact hj
      have XY : X ≤ (plc r α c t l').2 :=
        level_le tm D.even hb'.1 hb.1 D.ne.symm (mem hf) (mem hg) fg (fun h => fj (h.trans ij)) (fun h => gj (h.trans ij)) V (low f hf fj) (low g hg gj)
      refine .inl ⟨ij, hh, XY, fun k hk => ?_⟩
      rcases SevenLastCaseOne.half_own D (plc r α c t k).1 with h | h
      · exact firm XY k (mem_half.2 ⟨hk.foll, h⟩)
      · obtain ⟨p, hp, q, hq, pq, gapp, gapq⟩ := pair hi'
        rw [gp] at gapp gapq
        have hk' : k ∈ halfOf (plc r α c t) b' := mem_half.2 ⟨hk.foll, h⟩
        by_contra h
        exact lost hk (.inl rfl) hp hq pq (apart hp hk') (apart hq hk') (by rw [ro]; linarith) (by rw [ro]; linarith) XY le_rfl (by linarith) (by linarith) aim (not_le.1 h)
    rcases half with hi' | hi'
    swap
    · have h1 := oth i hi' ij
      have h2 := (abs_le.1 (near j (Ne.symm ij) (mem hj).1)).2
      rw [gp] at h1 h2 hh
      linarith
    have XY := below hi'
    refine .inr (.inl ⟨hi', hh, XY, firm XY, ?_⟩)
    by_cases deep : Shallow r α c b' j (plc r α c t l').2 t
    · exact .inl deep
    -- `j` calls `l`
    have jX : 0 < gap w.1.col (plc r α c t) X j := by rw [gp]; linarith
    obtain ⟨β, p, hp, hc, ht, cl, -⟩ := (V.others j (Ne.symm ij) (mem_half.1 hj).1).2 jX.ne'
    have hβ : β = b := by
      rcases ht with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h jX.not_gt
      · by_contra hne
        have h3 := SevenLastHomeWide.bases D.even hb.1 hb'.1 D.ne
        have h4 : β = b' := by
          rcases (base_even D.even).1 hb.1 with h4 | h4 <;> rcases (base_even D.even).1 hp.1 with h5 | h5
          · exact absurd (h5.trans h4.symm) hne
          · rw [h3, h4, h5]
          · rw [h3, h4, h5, neg_neg]
          · exact absurd (h5.trans h4.symm) hne
        exact h (by rw [h4]; exact (mem_half.1 hj).2)
    subst hβ
    obtain rfl := tm.lead_one hp hb
    obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
    obtain ⟨last, -⟩ := SevenLastHomeInTop.crest_past P O n8 hH hN hE home' inw (fun k hk => near k (apart hi' hk).symm (mem hk).1) top hj up oth
    have near' : ∀ k ∈ halfOf (plc r α c t) b', k ≠ j → |(plc r α c t j).1 - β| < |(plc r α c t k).1 - β| := fun k hk kj =>
      nearer D.even hb.1 hb'.1 D.ne (tm.onCol (mem_half.1 hk).1) (tm.onCol (mem_half.1 hj).1) (last k hk kj)
    have aims : ∀ k ∈ halfOf (plc r α c t) b', k ≠ j → Aims r α c (plc r α c t l').2 k t := fun k hk kj => ⟨low k hk kj, not_le.1 fun h' => deep ⟨k, hk, kj, h'⟩⟩
    obtain ⟨k, hk, ki⟩ := Finset.exists_mem_ne (by omega : 1 < (halfOf (plc r α c t) β).card) i
    have kj : w.1.col k ≠ w.1.col j := fun h =>
      SevenLastHomeInside.closer tm D.even hb'.1 hb.1 D.ne.symm (mem hj) (mem hk) (cl k ki (mem_half.1 hk).1 h)
    have up' : Up r α c b' (plc r α c t l').2 l' t := ⟨⟨by linarith, aim⟩, o'.le, .inl inw.le⟩
    have up₁ : Up r α c β (plc r α c t l').2 p t ∨ Held r α c β p t := by
      rcases lt_or_ge (offs β (tgt r α c t p).1) 0 with h | h
      · have h1 := P.level D (by omega) home home' h inw
        have h2 := aim_high O.symm n8 hH.symm hN (SevenLastHomeInside.rooted_symm K) st first hE home h
        exact .inl ⟨⟨by linarith, by linarith⟩, o.le, .inl h.le⟩
      · exact .inr ⟨o.ge, h⟩
    have S : State r α c β b' p l' j f g (plc r α c t l').2 t :=
      ⟨⟨(mem hj).1, ⟨(mem hf).1, (mem hf).2, near' f hf fj⟩, ⟨(mem hg).1, (mem hg).2, near' g hg gj⟩, fg, hc, k, (mem hk).1, kj⟩,
        fun k hk => ⟨by linarith [ceil k hk], by linarith [ceil k hk, sink k hk]⟩, aims f hf fj, aims g hg gj, fun h => by linarith, fun h => by linarith, up₁, .inl up'⟩
    obtain ⟨u, ⟨u', E, hu⟩, hE'⟩ := epochs_add 1 hE'
    obtain ⟨v, v1, v2, F⟩ := S.falls O n8 hH hN hJ (.inr up') E (epochs_earlier hu hE')
    exact .inr ⟨f, g, hf, hg, fj, gj, u', v, E, v1, v2, F⟩
  · -- the colour is a later one: `i` is under its row
    have rr : (rk (palette w.1.col) (w.1.col i) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast gt
    have hh : gap w.1.col (plc r α c t) X i ≤ -(3 / 4) := by rw [gp]; linarith [own.2]
    have hh' := hh
    rw [gp] at hh'
    rcases half with hi' | hi'
    · have XY := below hi'
      exact (lost hi.1 (Y := (plc r α c t l').2) (U := (plc r α c t l').2) (.inr rfl) hf hg fg (apart hi' hf).symm (apart hi' hg).symm (low f hf fj) (low g hg gj) XY le_rfl (by linarith) (by linarith) aim
        (by rw [ro]; linarith)).elim
    obtain ⟨p, hp, q, hq, pq, gapp, gapq⟩ := pair hi'
    rw [gp] at gapp gapq
    by_cases XY : X ≤ (plc r α c t l').2
    · exact (lost hi.1 (Y := (plc r α c t l').2) (U := (plc r α c t l').2) (.inl rfl) hp hq pq (apart hp hi') (apart hq hi') (by rw [ro]; linarith) (by rw [ro]; linarith) XY le_rfl (by linarith) (by linarith) aim
        (by rw [ro]; linarith)).elim
    have XY := not_le.1 XY
    have ij : i ≠ j := fun h => by rw [← h] at jj; linarith
    refine .inr (.inr ⟨hi', ij, hh, XY, ?_⟩)
    by_contra hlow
    have hlow := not_le.1 hlow
    have m1 := min_le_left X ((tgt r α c t l').2 + 1 / 3)
    have m2 := min_le_right X ((tgt r α c t l').2 + 1 / 3)
    have m3 : X - 1 / 6 < min X ((tgt r α c t l').2 + 1 / 3) := lt_min (by linarith) (by linarith)
    exact lost hi.1 (Y := X) (U := min X ((tgt r α c t l').2 + 1 / 3)) (.inl rfl) hp hq pq (apart hp hi') (apart hq hi') (by rw [ro]; linarith) (by rw [ro]; linarith) le_rfl m1 (by linarith) (by linarith) (by linarith)
      (by rw [ro]; linarith)

/-! ## 4. The joined statements -/

/-- **What is left with both leaders on their base columns and the target of `l'` strictly inside**, eight robots: a foreign reader that is `Stray`, or `Perch` with at least three colours and one of the three states of `PerchLeft`. -/
structure InCrestEight (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InEight r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ Stray r α c b b' l l' X t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- **`InEight` leads in time to the end of the start, or it is `InCrestEight`.** -/
theorem over_or_inCrestEight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InEight r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InCrestEight r α c b b' l l' X t := by
  have inw := h.old.old.old.old.old.old.old.old.old.old.inw
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (1 + restEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs restEpochs; omega)
  have E3 : r.EpochsBetween (lostEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs lostEpochs; omega)
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases h.why with ⟨hf, -, hC⟩ | ⟨own, j, hP⟩
  · exact (over_or_stray D n8 hF hH hN hJ K st first E1 E2 E3 home home' inw hf hC).imp id fun h1 => ⟨h, .inl ⟨hf, hC, h1⟩⟩
  · exact (over_or_perchLeft D n8 hF hH hN hJ K st first E1 E2 home home' inw hP).imp id fun h1 =>
      ⟨h, .inr ⟨own, three_colours hP (early_of_perch O n8 hH hN K st first E1 home home' R own inw hP), j, hP, h1⟩⟩

/-- `HomeEight` with its second part cut down to `InCrestEight`; `OutRest` is untouched. -/
def HomeCrestEight (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InCrestEight r α c b b' l l' X t)

/-- It is a part of `HomeEight`. -/
theorem HomeCrestEight.eight (h : HomeCrestEight r α c b b' l l' t) : HomeEight r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.old⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeCrestEight` for one order of the two leaders.** -/
theorem over_or_homeCrestEight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeCrestEight r α c b b' l l' t ∨ HomeCrestEight r α c b' b l' l t := by
  rcases over_or_homeEight D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inCrestEight D n8 hF hH hN hJ K st first hE home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inCrestEight D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInCrestEight

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
