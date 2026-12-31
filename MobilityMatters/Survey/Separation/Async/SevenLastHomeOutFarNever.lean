module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFarStart

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: a smaller residual of `FarStart`

Hub task 8049, after 8033 (`SevenLastHomeOutFarStart.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (2) of the task is cut to a smaller condition on one state.  Items (1) and (3) are open.

An *old target* is one from a look before the present state.  A run is *open* up to `T` if the start is not over at any time up to `T`; "over in time" means that a run is not open for the given number of epochs.  In a **false start** (`FalseStart`) all followers are on `H`, both leaders are at their ends `(b, H)`,
`(b', H)`, and `l'` looks and has a good view, but `l` still has an old target straight below.  `FarStart` (7990) is a false start with an old target of a follower off `H`; `FarStartOld` (8033) is `NextStalledFar` (8013) written out; **`FarStartLeft`** (8033) is what 8033 leaves of it: the followers have two
colours, and there are no three pins `A`, `B`, `B'` in the half of `l`.

## Results

1. **Two resting followers and a smaller colour end a false start** (`farNever_pinned_ends`).  Let two followers `P`, `P'` of the half of `l` have their targets on `H`, and let some follower `R` have a smaller colour than `P` and than `P'` (`FarNeverPinned`).  Then the start is over in time.  `R` may be in either
   half and may have **any** old target, and nothing is asked of the other followers.  The pins of 8033 need three followers of the half of `l` near `H` with two colours; here all of this half may have one colour.
2. **What is left** (`farNever_left_of_left`, `farNever_left_of`): `FarStartLeft`, and so `FarStartOld`, is over in time, or it is **`FarNeverLeft`** at this very time, a condition on one state: `FarStartLeft` (a field, so the containment holds) without such `P`, `P'`, `R`.
3. **In words** (`FarNeverLeft.kinds`), for the followers of the half of `l` with their targets on `H`: there is at most one; or there are exactly two, of different colours, and one of these is the least colour of a follower; or all of them have one colour, the least colour of a follower.
4. **If the whole half of `l` rests on `H`** (`farNever_half_ends`), a false start is over in time as soon as one follower of this half has not the least colour of a follower.
5. **No follower has a target more than `1/2` above its place** (`farNever_rise`), at any time of an open run.  So at a false start no old target is more than `1/2` above `H`; this is why nothing is asked of `R`.

## Why

* **`R` is too low for its row.**  The rows of a smaller colour are higher, by at least `1` for each rank.  If `P` is on its row in a final phase, the row of `R` is at least `H + 1`, and `R` must be within `1/4` of it.  But `R` is at most `1/2` above `H`.
* **`P` or `P'` is on its row** (`FarNeverTrio.apart`).  In a final phase only the closest follower of a colour calls a leader.  `P` and `P'` are at one height, so near their rows only with one colour, and on one side of the row.  They are in one half, so both would call the same leader; they are in different columns.
* **So nobody has a final view that moves `P` or `P'`, and no leader has a final view.**  No signal reaches `P` or `P'`, since `l` is never inside.  `R` can obey signals of `l'`, which lead down, and it can read a final phase; the row it takes is then not above `H`, so it stays at most `1/2` above `H` (`FarNeverHold.look_low`).
* **So every good view is a service on `H`**, with `l` still at the height `H`.  Once `l` has moved there is no good view and no homecoming, and `blind_over` of `SevenLastHomeAlone.lean` ends the start, as in 8033.

## Status

PROVED: proved here in full, from the accepted files.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `M` over a robot), `hN`, `hJ`
(lower bounds for `N`, `J`).  *Trio* is `X : FarNeverTrio` (`P`, `P'`, `R`, their halves and colours).  *Hold* is `S : FarNeverHold` at `t`; *Now* is `ht : t ≤ T`.  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`farNever_pinned_ends`** | `F : FalseStart` at `s`, `h : FarNeverPinned` at `s`, Open, Low, `hE` | PROVED: contradiction; `servedEpochs` |
| **`farNever_left_of_left`**, item (2) in part | `h : FarStartLeft` at `s`, Open, Low, `hE` | PROVED: `FarNeverLeft` at `s`; `servedEpochs` |
| **`farNever_left_of`** | `h : FarStartOld` at `s`, Open, Eight, Low, `hE` | PROVED: `FarNeverLeft` at `s`; `farStartEpochs` |
| **`FarNeverLeft.kinds`** | `h : FarNeverLeft` | PROVED: the three kinds in 3 |
| **`farNever_half_ends`** | `h : FarStartOld` at `s`, `hf` (`f` is a follower of the half of `l`), `hR`, `hc` (a follower `R` has a smaller colour than `f`), `rest` (the targets of all followers of the half of `l` are on `H`), Open, Eight, Low, `hE` | PROVED: contradiction; `farStartEpochs` |
| `farNever_rise` | Open, `hf` (`f` is a follower), `t ≤ T` | PROVED: the target is at most `1/2` above the place |
| `FarNeverHold.ends` | Hold, Trio, Open, Low, `hE` | PROVED: contradiction; `servedEpochs` |
| `FarNeverHold.next` | Hold, Trio, Open, Now | PROVED: Hold at `t + 1`; if `l` is below `H`, it stays below |
| `FarNeverHold.look_rest`; `FarNeverHold.look_low` | Hold, Trio, Open, Now, `hl` (`P` looks; `R` looks) | PROVED: `P` stays; the new target of `R` is at most `1/2` above `H` |
| `FarNeverHold.good` | Hold, Trio, Duo, `hp` (`p` is a leader), `hl` (it looks), `hS` (with a good view) | PROVED: `l` is at the height `H`; the new target of `p` is not above `H` |
| `FarNeverHold.no_final`; `FarNeverHold.no_home` | Hold, Trio, Duo; for the first `hp` (`p` is a leader), `hF` (it has a final view) | PROVED: contradiction (one state); no homecoming |
| `FarNeverHold.too_low` | Hold, Trio, `h` (`P` is on its row under `Z`), `hR` (`R` is within `1/4` of its row) | PROVED: contradiction (one state) |
| `FarNeverTrio.apart` | Trio, Duo, `hq`, `hq'` (leaders at `β`, `β'`), `d`, `d'` (`P` calls `β` and `P'` calls `β'`, from one side of the row), `h`, `h'` (each is the closest) | PROVED: contradiction (one state) |
| `farNever_rows` | `h` (the colour of `i` is smaller than that of `j`) | PROVED: the row of `i` is at least `1` higher |
| `FarNeverTrio.swap`; `FarNeverHold.swap` | Trio; Hold | PROVED: the same with `P` and `P'` exchanged |
| `FarNeverTrio`, `FarNeverHold`, `FarNeverPinned`, `FarNeverLeft`, `FarNeverRests` | | DEFINED |

No theorem is only stated.  All of this is proof; no simulation, no search and no other computation was run for this file.  `farNever_rise` is the upper half of `cutsWay_span` of `SevenLastHomeOutCutsWay.lean`, proved again because that file cannot be imported here within the limit of 245 files.  The proofs of `good`, `no_home`,
`next` and `ends` follow those of `FarStartHold` of 8033 with another state.

**Not covered here**, neither proved nor refuted:

* **Item (1)**: no admitted run with a `FarStart` is given, with or without a first last step of case B before it, and it is not proved that there is none.  By hand no run was found; the sketch is in the notes of task 8049 and is not a proof.
* **Item (2), what is left**: `FarNeverLeft`, the three kinds in 3.  Neither a run nor a proof that it is over in time.
* **Item (3)**: `Stalled` with the target of `l` strictly inside: nothing is done here.
* **Strictness**: it is not shown that a run reaches one of the states taken out.  They are over in time if they occur.
* **`FarStartOld` and the names `FarStart`, `NextStalledFar`**: the equivalence is still not a theorem of the library (see 8033).  `FarNeverLeft` is not joined with `NextStalledHome` or `HomeNext`; in these residuals no `FarStart` is named.
* What 8013 leaves beside `NextStalledFar` is taken over: `Spoilt` and `Lifts`, `Stain` and `Lift`, `MeetsLeft`, `Back` with a `Misread`, and `InLess` (the target of `l'` strictly inside).
* **A leader off its base column at the first last step**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
* The numbers of epochs are not sharp.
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

namespace SevenLastHomeOutFarNever

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views)
open SevenLastHomeOutLess (Fo Hues FalseStart one_hue)
open SevenLastHomeOutFalse (gap_final servedEpochs)
open SevenLastHomeOutFarStart (FarStartTrio FarStartPinned FarStartOld FarStartLeft farStartEpochs farStart_left_of)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f p q q' P P' R : Fin w.1.n}
  {s t T N J : ℕ} {H M Z β β' g : ℝ}

/-! ## 1. No follower has a target more than `1/2` above its place -/

/-- **In an open run the target of a follower is at most `1/2` above its place**, at every time.  (The upper half of `cutsWay_span` of `SevenLastHomeOutCutsWay.lean`, which cannot be imported here within the limit on the imports.) -/
theorem farNever_rise (O : Opn r α c e b b' l l' T) (hf : Fo r α c f) : ∀ t ≤ T, (tgt r α c t f).2 ≤ (plc r α c t f).2 + 1 / 2 := by
  have D := O.duo
  intro t
  induction t with
  | zero => intro _; rw [O.idle]; linarith
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [e1]; rfl
      rw [e2, k]
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · rw [e1]
      obtain ⟨-, -, hT⟩ := D.look hl
      have hi := D.inner t hf
      have stay : tgt r α c (t + 1) f = plc r α c t f → (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2 + 1 / 2 := fun h => by rw [h]; linarith
      by_cases hH : ∃ H, HomeX (plc r α c t) H
      · obtain ⟨H, hH⟩ := hH
        obtain ⟨Q, σ, β, z, -, hQ, hs, -, -, hz, -⟩ := hT
        have hA := SevenSpan.pts_iff hQ
        rcases hs with ⟨-, H', -, ⟨-, hz'⟩ | ⟨hu, -⟩⟩ | ⟨no, -⟩
        · exact stay (by rw [hz, hz']; exact SevenSpan.way_self _ β)
        · exact absurd hi hu
        · exact absurd ⟨H - (plc r α c t f).2, (SevenOver.homeAt_iff hA).2 (by rwa [sub_add_cancel])⟩ no
      rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
      · exact stay (SevenLastInsideOld.out_still O (by omega) hi hT (D.lead t) z)
      rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
      · exact stay (SevenLastInsideOld.out_still O (by omega) hi hT (D.lead' t) z')
      exact SevenHeldSignals.rise_half (SevenLastMono.team_in D z z') (O.no_wait (by omega)) hH hi.foll hT

/-! ## 2. Two resting followers and a smaller colour -/

/-- **Two followers `P`, `P'` of the half of `l`, and a follower `R` of any half whose colour is smaller than that of `P` and that of `P'`.** -/
structure FarNeverTrio (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (P P' R : Fin w.1.n) : Prop where
  foll : Fo r α c P ∧ Fo r α c P' ∧ Fo r α c R
  own : Own b (plc r α c 0 P).1 ∧ Own b (plc r α c 0 P').1
  ne : P ≠ P'
  less : w.1.col R < w.1.col P ∧ w.1.col R < w.1.col P'

theorem FarNeverTrio.swap (X : FarNeverTrio r α c b P P' R) : FarNeverTrio r α c b P' P R :=
  ⟨⟨X.foll.2.1, X.foll.1, X.foll.2.2⟩, ⟨X.own.2, X.own.1⟩, X.ne.symm, ⟨X.less.2, X.less.1⟩⟩

/-- **The state from the false start on**: `P` and `P'` rest on `H`; `R` is at most `1/2` above `H`, place and target; `l` is not inside and not above `H`, its target is not inside and below `H`; `l'` and its target are not above `H`.  Nothing is asked of the other followers. -/
structure FarNeverHold (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' P P' R : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  rest : (plc r α c t P).2 = H ∧ (tgt r α c t P).2 = H
  rest' : (plc r α c t P').2 = H ∧ (tgt r α c t P').2 = H
  low : (plc r α c t R).2 ≤ H + 1 / 2 ∧ (tgt r α c t R).2 ≤ H + 1 / 2
  place : 0 ≤ offs b (plc r α c t l).1 ∧ (plc r α c t l).2 ≤ H
  aim : 0 ≤ offs b (tgt r α c t l).1 ∧ (tgt r α c t l).2 < H
  other : (plc r α c t l').2 ≤ H ∧ (tgt r α c t l').2 ≤ H

theorem FarNeverHold.swap (S : FarNeverHold r α c b b' l l' P P' R H t) : FarNeverHold r α c b b' l l' P' P R H t := ⟨S.rest', S.rest, S.low, S.place, S.aim, S.other⟩

/-- The row of a smaller colour is at least `1` higher. -/
theorem farNever_rows {n m : ℕ} {col : Fin n → Fin m} {i j : Fin n} (h : col i < col j) (Z : ℝ) : rowOf col Z j + 1 ≤ rowOf col Z i := by
  have : (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) (col j) := by exact_mod_cast rk_lt (mem_palette col j) h
  unfold rowOf row; linarith

/-- **`P` and `P'` do not both call**: they are in one half, so on one side of their row they would call one leader, and only the closest follower of a colour calls. -/
theorem FarNeverTrio.apart (X : FarNeverTrio r α c b P P' R) (D : Duo r α c e b b' l l') (hq : Leads (plc r α c t) β q) (hq' : Leads (plc r α c t) β' q')
    (d : (g < 0 ∧ Own β (plc r α c t P).1) ∨ (0 < g ∧ ¬ Own β (plc r α c t P).1)) (d' : (g < 0 ∧ Own β' (plc r α c t P').1) ∨ (0 < g ∧ ¬ Own β' (plc r α c t P').1))
    (h : |(plc r α c t P).1 - β| ≤ |(plc r α c t P').1 - β|) (h' : |(plc r α c t P').1 - β'| ≤ |(plc r α c t P).1 - β'|) : False := by
  obtain ⟨fb, fb', -⟩ := X.foll
  have ot : Own b (plc r α c t P).1 := by rw [D.column t fb]; exact X.own.1
  have ot' : Own b (plc r α c t P').1 := by rw [D.column t fb']; exact X.own.2
  have on : ∀ {j}, Fo r α c j → OnCol w.1.n (plc r α c t j).1 := fun {j} hj => ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells t) (D.inner t hj)⟩
  have same : β = β' := by
    rcases d with ⟨n1, o1⟩ | ⟨n1, o1⟩ <;> rcases d' with ⟨n2, o2⟩ | ⟨n2, o2⟩
    · exact (own_unique hq.1 (D.lead t).1 (on fb) o1 ot).trans (own_unique hq'.1 (D.lead t).1 (on fb') o2 ot').symm
    · linarith
    · linarith
    · rcases D.third hq with ⟨k, -⟩ | ⟨k, -⟩
      · exact absurd ot (k ▸ o1)
      rcases D.third hq' with ⟨k', -⟩ | ⟨k', -⟩
      · exact absurd ot' (k' ▸ o2)
      · exact k.trans k'.symm
  subst same
  have k := le_antisymm h h'
  rw [Settle.inner_at D.n5 (D.cells t) (D.inner t fb), Settle.inner_at D.n5 (D.cells t) (D.inner t fb')] at k
  exact X.ne (SevenRowGroups.dist_inj (e := e) D.n5 D.even hq.1 k)

/-- `R` is too low for its row, if `P` is on its row. -/
theorem FarNeverHold.too_low (S : FarNeverHold r α c b b' l l' P P' R H t) (X : FarNeverTrio r α c b P P' R) (h : gap w.1.col (plc r α c t) Z P = 0) (hR : |gap w.1.col (plc r α c t) Z R| ≤ 1 / 4) : False := by
  have h1 := farNever_rows X.less.1 Z
  have h2 := (abs_le.1 hR).1
  have h3 := S.low.1
  have h4 := S.rest.1
  unfold gap at h h2
  linarith

/-- **No leader has a final view.** -/
theorem FarNeverHold.no_final {a : Fin w.1.m} (S : FarNeverHold r α c b b' l l' P P' R H t) (X : FarNeverTrio r α c b P P' R) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : False := by
  obtain ⟨fb, fb', fr⟩ := X.foll
  have np : ∀ {j}, Fo r α c j → j ≠ p := fun {j} hj h' => D.inner t hj β hp.1 (h' ▸ hp.2)
  have hc : w.1.col P = w.1.col P' := one_hue (gap_final D hp hF fb) (gap_final D hp hF fb') (by rw [S.rest.1, S.rest'.1, sub_self, abs_zero]; norm_num)
  have el : ∀ j, SevenSeenInside.lev w.1.col (plc r α c t) j - Z = gap w.1.col (plc r α c t) Z j := fun j => by unfold SevenSeenInside.lev gap rowOf row; ring
  have eg : gap w.1.col (plc r α c t) Z P' = gap w.1.col (plc r α c t) Z P := by unfold gap rowOf; rw [S.rest.1, S.rest'.1, hc]
  by_cases h0 : gap w.1.col (plc r α c t) Z P = 0
  · exact S.too_low X h0 (gap_final D hp hF fr)
  obtain ⟨β₁, q₁, k1, -, m1, d1⟩ := SevenSeenInside.final_off hF (D.inner t fb) (np fb) fun h => h0 (by rw [← el, h, sub_self])
  obtain ⟨β₂, q₂, k2, -, m2, d2⟩ := SevenSeenInside.final_off hF (D.inner t fb') (np fb') fun h => h0 (by rw [← eg, ← el, h, sub_self])
  have e1 := el P
  have e2 := (el P').trans eg
  exact X.apart (g := gap w.1.col (plc r α c t) Z P) D k1 k2 (d1.imp (fun h => ⟨by linarith [h.1], h.2⟩) fun h => ⟨by linarith [h.1], h.2⟩)
    (d2.imp (fun h => ⟨by linarith [h.1], h.2⟩) fun h => ⟨by linarith [h.1], h.2⟩) (m1 P' (np fb') (D.inner t fb') hc.symm) (m2 P (np fb) (D.inner t fb) hc)

/-- **A good view of a leader is a service on `H`**: `l` is still at the height `H`, and the new target is not above `H`. -/
theorem FarNeverHold.good (S : FarNeverHold r α c b b' l l' P P' R H t) (X : FarNeverTrio r α c b P P' R) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hl : r.Looks t p)
    (hS : Snd w.1.col (plc r α c t) p) : (plc r α c t l).2 = H ∧ (tgt r α c (t + 1) p).2 ≤ H := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z S.place.1).trans (offs_base D.b0).symm)
  have gH := S.rest.1
  obtain ⟨q, hq, -, Ξ, hI | hF⟩ := hS
  swap
  · exact (S.no_final X D hp hF).elim
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead t) home).1
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col P) := by exact_mod_cast rk_pos (mem_palette w.1.col P)
  have hrow : rowOf w.1.col Ξ P ≤ Ξ := by unfold rowOf row; linarith
  have le : H ≤ Ξ := by rcases (Sv.foll P (D.inner t X.foll.1).foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
  have := S.place.2
  have eΞ : Ξ = H := le_antisymm (by linarith) le
  refine ⟨top.trans eΞ, ?_⟩
  rw [← eΞ]
  exact (SevenLastMono.service_target tm D.even hp (D.look hl).2.2 hI fun ⟨a, _, Y, hY⟩ => S.no_final X D hp hY).2

/-- There is no homecoming. -/
theorem FarNeverHold.no_home (S : FarNeverHold r α c b b' l l' P P' R H t) (X : FarNeverTrio r α c b P P' R) (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  obtain rfl : H = H' := S.rest.1.symm.trans (hH.1 P (D.inner t X.foll.1))
  obtain ⟨⟨h1, -⟩, h2⟩ := hH.2.1 b l (D.lead t)
  obtain ⟨⟨h3, -⟩, h4⟩ := hH.2.1 b' l' (D.lead' t)
  have h5 := S.place.2
  have h6 := S.other.1
  obtain ⟨β, p, hp, hne⟩ := hH.2.2
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (offs_inj D.b0 ((le_antisymm (by linarith) h1).trans (offs_base D.b0).symm))
  · exact hne (offs_inj D.b0' ((le_antisymm (by linarith) h3).trans (offs_base D.b0').symm))

/-! ## 3. The looks of the three followers -/

/-- **`P` stays at rest.**  It sees `P'` and `R`.  In a final phase `P'` would be on its row, or `P` and `P'` would both call; and `R` is too low for its row. -/
theorem FarNeverHold.look_rest (S : FarNeverHold r α c b b' l l' P P' R H t) (X : FarNeverTrio r α c b P P' R) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t P) :
    tgt r α c (t + 1) P = plc r α c t P := by
  have D := O.duo
  obtain ⟨fb, fb', fr⟩ := X.foll
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi := D.inner t fb
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact SevenLastInsideOld.out_still O ht hi hT (D.lead t) z
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact SevenLastInsideOld.out_still O ht hi hT (D.lead' t) z'
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (S.no_home X D) hi.foll hT with h | h | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, -, -, -, -⟩
  · exact h
  · refine (SevenLastFalls.look_read tm D.even hi.foll hT h).resolve_right fun ⟨a, Z, V, _⟩ => ?_
    obtain ⟨g1, v1⟩ := V.others P' X.ne.symm (D.inner t fb').foll
    have g2 := (V.others R (fun h => X.less.1.ne (by rw [h])) (D.inner t fr).foll).1
    by_cases h0 : gap w.1.col (plc r α c t) Z P' = 0
    · exact S.swap.too_low X.swap h0 g2
    obtain ⟨o1, o2⟩ := V.own
    have ha : a = w.1.col P' := by
      obtain ⟨a1, a2⟩ := abs_le.1 o1
      obtain ⟨a3, a4⟩ := abs_le.1 g1
      unfold gap rowOf row at a3 a4
      unfold row at a1 a2
      rw [S.rest'.1] at a3 a4
      rw [S.rest.1] at a1 a2
      exact SevenLastFalls.rk_close V.mem (mem_palette w.1.col P') (abs_lt.2 ⟨by linarith, by linarith⟩)
    have eg : (plc r α c t P).2 - row Z (rk (palette w.1.col) a) = gap w.1.col (plc r α c t) Z P' := by unfold gap rowOf; rw [S.rest.1, S.rest'.1, ha]
    rw [eg] at o2
    obtain ⟨β₁, q₁, k1, -, d1, m1⟩ := o2 h0
    obtain ⟨β₂, q₂, k2, -, d2, -, m2⟩ := v1 h0
    exact X.apart D k1 k2 d1 d2 (m1 P' X.ne.symm (D.inner t fb').foll ha.symm) (m2 ha)
  · exfalso
    have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi.foll) own hi.foll k1 k2).1
    rw [← hs] at sg
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd S.place.1 (not_le.2 sg)
    · rw [D.column t fb] at own
      exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e P, (e P).2, Settle.inner_at D.n5 (D.cells 0) fb⟩ X.own.1 own)

/-- **`R` stays at most `1/2` above `H`**: a signal leads down, and in a final phase `P` and `P'` are on their row, so the row that `R` takes is not above `H`. -/
theorem FarNeverHold.look_low (S : FarNeverHold r α c b b' l l' P P' R H t) (X : FarNeverTrio r α c b P P' R) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t R) :
    (tgt r α c (t + 1) R).2 ≤ H + 1 / 2 := by
  have D := O.duo
  obtain ⟨fb, fb', fr⟩ := X.foll
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi := D.inner t fr
  have lo := S.low.1
  have stay : tgt r α c (t + 1) R = plc r α c t R → (tgt r α c (t + 1) R).2 ≤ H + 1 / 2 := fun h => by rw [h]; exact lo
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact stay (SevenLastInsideOld.out_still O ht hi hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact stay (SevenLastInsideOld.out_still O ht hi hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (S.no_home X D) hi.foll hT with h | h | ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩
  · exact stay h
  · rcases SevenLastFalls.look_read tm D.even hi.foll hT h with h | ⟨a, Z, V, γ, v, g0, g1, ez, hs, -⟩
    · exact stay h
    have n1 : P ≠ R := fun h => X.less.1.ne (by rw [h])
    have n2 : P' ≠ R := fun h => X.less.2.ne (by rw [h])
    obtain ⟨o1, v1⟩ := V.others P n1 (D.inner t fb).foll
    obtain ⟨o2, v2⟩ := V.others P' n2 (D.inner t fb').foll
    have hc : w.1.col P = w.1.col P' := one_hue o1 o2 (by rw [S.rest.1, S.rest'.1, sub_self, abs_zero]; norm_num)
    have eg : gap w.1.col (plc r α c t) Z P' = gap w.1.col (plc r α c t) Z P := by unfold gap rowOf; rw [S.rest.1, S.rest'.1, hc]
    have h0 : gap w.1.col (plc r α c t) Z P = 0 := by
      by_contra h0
      obtain ⟨β₁, q₁, k1, -, d1, m1, -⟩ := v1 h0
      obtain ⟨β₂, q₂, k2, -, d2, m2, -⟩ := v2 (by rw [eg]; exact h0)
      rw [eg] at d2
      exact X.apart D k1 k2 d1 d2 (m1 P' n2 (D.inner t fb').foll hc.symm) (m2 P n1 (D.inner t fb).foll hc)
    unfold gap rowOf at h0
    rw [S.rest.1] at h0
    have ra : row Z (rk (palette w.1.col) a) ≤ H := by
      have k1 := (abs_le.1 V.own.1).1
      have k2 : rk (palette w.1.col) (w.1.col P) ≤ rk (palette w.1.col) a := by
        by_contra k
        have k : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col P) := by exact_mod_cast not_le.1 k
        unfold row at h0 k1
        linarith
      have k2 : (rk (palette w.1.col) (w.1.col P) : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast k2
      unfold row at h0 ⊢
      linarith
    have := (abs_le.1 hs).2
    rw [ez]
    nlinarith [mul_nonneg g0 (by linarith : 0 ≤ H + 1 / 2 - (row Z (rk (palette w.1.col) a) + v)), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 lo)]
  · exact h.trans lo

/-! ## 4. One event, and the end -/

/-- **One event keeps the state**; and once `l` is below `H`, it stays below. -/
theorem FarNeverHold.next (S : FarNeverHold r α c b b' l l' P P' R H t) (X : FarNeverTrio r α c b P P' R) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) :
    FarNeverHold r α c b b' l l' P P' R H (t + 1) ∧ ((plc r α c t l).2 < H → (plc r α c (t + 1) l).2 < H) := by
  have D := O.duo
  have hH := S.no_home X D
  have still : ∀ {j}, (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H → (r.Looks t j → tgt r α c (t + 1) j = plc r α c t j) → (plc r α c (t + 1) j).2 = H ∧ (tgt r α c (t + 1) j).2 = H := fun {j} h k => by
    rcases D.one t j with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e1' : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
      rw [e2, e1', h.1, h.2]; exact ⟨by ring, rfl⟩
    · rw [e1, k hl]; exact ⟨h.1, h.1⟩
  have under : ∀ {j} {y : ℝ}, (plc r α c t j).2 ≤ y ∧ (tgt r α c t j).2 ≤ y → (r.Looks t j → (tgt r α c (t + 1) j).2 ≤ y) → (plc r α c (t + 1) j).2 ≤ y ∧ (tgt r α c (t + 1) j).2 ≤ y := fun {j y} h k => by
    rcases D.one t j with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k2 : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
      rw [e2, k2]
      exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h.2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h.1)], h.2⟩
    · rw [e1]; exact ⟨h.1, k hl⟩
  have lead : (0 ≤ offs b (plc r α c (t + 1) l).1 ∧ (plc r α c (t + 1) l).2 ≤ H) ∧ (0 ≤ offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 < H) ∧
      ((plc r α c t l).2 < H → (plc r α c (t + 1) l).2 < H) := by
    obtain ⟨p1, p2⟩ := S.place
    obtain ⟨a1, a2⟩ := S.aim
    rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · have k1 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + γ * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
      have k2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + γ * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
      refine ⟨⟨?_, ?_⟩, by rw [e2]; exact ⟨a1, a2⟩, fun h => ?_⟩
      · rw [k1]; nlinarith [mul_nonneg b0 a1, mul_nonneg (sub_nonneg.2 b1) p1]
      · rw [k2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 a2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p2)]
      · rw [k2]; exact SevenLastBadInside.mix_lt b0 b1 h a2
    · rw [e0] at a2
      have ng : ¬ Snd w.1.col (plc r α c t) l := fun hS => a2.ne (S.good X D (D.lead t) hl hS).1
      obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, ng⟩
      rw [e1]
      exact ⟨⟨p1, p2⟩, ⟨(le_min (by norm_num) p1).trans m1, m2.trans_lt a2⟩, id⟩
  have other := under S.other fun hl => by
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · exact (S.good X D (D.lead' t) hl hS).2
    · exact (D.bad_mono hl ⟨hH, hS⟩).2.trans S.other.1
  exact ⟨⟨still S.rest (S.look_rest X O ht), still S.rest' (S.swap.look_rest X.swap O ht), under S.low (S.look_low X O ht), lead.1, lead.2.1, other⟩, lead.2.2⟩

/-- **From this state the start is over in time**, whatever the other followers do. -/
theorem FarNeverHold.ends (S : FarNeverHold r α c b b' l l' P P' R H t) (X : FarNeverTrio r α c b P P' R) (O : Opn r α c e b b' l l' T) (hB : Low r α c M l l')
    (hN : M + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : M + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (servedEpochs J N) t T) : False := by
  have D := O.duo
  unfold servedEpochs at hE
  obtain ⟨t₁, ⟨t₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : t₁' ≤ t₁ := h1
  have h2 := epochs_le hE
  have run : ∀ τ, t ≤ τ → τ ≤ T → FarNeverHold r α c b b' l l' P P' R H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => ((ih (by omega)).next X O (by omega)).1
  obtain ⟨u, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E₁ l
  have low : ∀ τ, u ≤ τ → τ ≤ T → (plc r α c τ l).2 < H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact S.aim.2
    | succ τ hτ ih => exact fun h => ((run τ (by omega) (by omega)).next X O (by omega)).2 (ih (by omega))
  exact SevenLastHomeAlone.blind_over (g := P) (y := H) (v := u) O hB hN hJ X.foll.1 (fun τ a1 a2 => (run τ (by omega) a2).no_home X D)
    (fun τ a1 a2 hl hS => (low τ a1 a2).ne ((run τ (by omega) a2).good X D (D.lead' τ) hl hS).1)
    (fun τ a1 a2 => (run τ (by omega) a2).rest) (epochs_earlier (by omega) hE)

/-! ## 5. False starts -/

/-- **A condition on one state**: two followers of the half of `l` have their targets on `H`, and some follower, of either half and with any target, has a smaller colour than both. -/
def FarNeverPinned (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (t : ℕ) : Prop :=
  ∃ P P' R, FarNeverTrio r α c b P P' R ∧ (tgt r α c t P).2 = H ∧ (tgt r α c t P').2 = H

/-- **Such a false start is over in time**, whatever the old targets of all other followers are. -/
theorem farNever_pinned_ends (F : FalseStart r α c b b' l l' H s) (h : FarNeverPinned r α c b H s) (O : Opn r α c e b b' l l' T) (hB : Low r α c M l l')
    (hN : M + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : M + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (servedEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨P, P', R, X, tP, tP'⟩ := h
  obtain ⟨⟨hl, -⟩, pH, p, p', a1, a2⟩ := F
  have pl : ∀ {j}, Fo r α c j → (plc r α c s j).2 = H := fun hj => pH _ (D.inner s hj)
  have up := farNever_rise O X.foll.2.2 s (epochs_le hE)
  rw [pl X.foll.2.2] at up
  refine FarNeverHold.ends (P := P) (P' := P') (R := R) (H := H) ⟨⟨pl X.foll.1, tP⟩, ⟨pl X.foll.2.1, tP'⟩, ⟨by rw [pl X.foll.2.2]; linarith, up⟩, ?_, ?_, ?_⟩ X O hB hN hJ hE
  · rw [p]; exact ⟨(offs_base D.b0).ge, le_rfl⟩
  · exact ⟨by rw [a1, offs_base D.b0], a2⟩
  · rw [(D.look hl).1, p']; exact ⟨le_rfl, le_rfl⟩

/-- **What is left**, a condition on one state: `FarStartLeft`, and no two followers of the half of `l` with their targets on `H` have both a colour greater than that of some follower. -/
structure FarNeverLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  left : FarStartLeft r α c b b' l l' H t
  least : ¬ FarNeverPinned r α c b H t

/-- **`FarStartLeft` is over in time, or it is `FarNeverLeft` at this very time.** -/
theorem farNever_left_of_left (h : FarStartLeft r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (hB : Low r α c M l l')
    (hN : M + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : M + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (servedEpochs J N) s T) :
    FarNeverLeft r α c b b' l l' H s := ⟨h, fun k => farNever_pinned_ends h.old.far.1 k O hB hN hJ hE⟩

/-- **`FarStartOld` is over in time, or it is `FarNeverLeft` at this very time**, with the epochs of `farStart_left_of`. -/
theorem farNever_left_of (h : FarStartOld r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c M l l')
    (hN : M + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : M + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (farStartEpochs w.1.n J N (SevenStartEnds.size δ w.1)) s T) : FarNeverLeft r α c b b' l l' H s :=
  farNever_left_of_left (farStart_left_of h O n8 hB hN hJ hE) O hB hN hJ (epochs_fewer hE (Nat.le_add_left _ _))

/-- **`j` rests in the half of `l`**: a follower of this half with its target on `H`.  At a false start its place is on `H` too. -/
def FarNeverRests (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (t : ℕ) (j : Fin w.1.n) : Prop := Fo r α c j ∧ Own b (plc r α c 0 j).1 ∧ (tgt r α c t j).2 = H

/-- **`FarNeverLeft` in words.**  At most one follower of the half of `l` has its target on `H`; or exactly two have, of different colours, and one of these is the least colour of a follower; or all that have it are of one colour, the least colour of a follower. -/
theorem FarNeverLeft.kinds (h : FarNeverLeft r α c b b' l l' H t) :
    (∀ i j, FarNeverRests r α c b H t i → FarNeverRests r α c b H t j → i = j) ∨
    (∃ i j, FarNeverRests r α c b H t i ∧ FarNeverRests r α c b H t j ∧ w.1.col i < w.1.col j ∧ (∀ k, FarNeverRests r α c b H t k → k = i ∨ k = j) ∧ ∀ k, Fo r α c k → w.1.col i ≤ w.1.col k) ∨
    ∀ i, FarNeverRests r α c b H t i → ∀ k, Fo r α c k → w.1.col i ≤ w.1.col k := by
  have key : ∀ {i j}, FarNeverRests r α c b H t i → FarNeverRests r α c b H t j → i ≠ j → w.1.col i ≤ w.1.col j → ∀ k, Fo r α c k → w.1.col i ≤ w.1.col k := fun {i j} hi hj ne le k hk => by
    by_contra lt
    have lt := not_le.1 lt
    exact h.least ⟨i, j, k, ⟨⟨hi.1, hj.1, hk⟩, ⟨hi.2.1, hj.2.1⟩, ne, lt, lt.trans_le le⟩, hi.2.2, hj.2.2⟩
  by_cases one : ∀ i j, FarNeverRests r α c b H t i → FarNeverRests r α c b H t j → i = j
  · exact .inl one
  refine .inr ?_
  push Not at one
  obtain ⟨i, j, hi, hj, ne, le⟩ : ∃ i j, FarNeverRests r α c b H t i ∧ FarNeverRests r α c b H t j ∧ i ≠ j ∧ w.1.col i ≤ w.1.col j := by
    obtain ⟨i, j, hi, hj, ne⟩ := one
    rcases le_total (w.1.col i) (w.1.col j) with k | k
    · exact ⟨i, j, hi, hj, ne, k⟩
    · exact ⟨j, i, hj, hi, ne.symm, k⟩
  have li := key hi hj ne le
  by_cases all : ∀ k, FarNeverRests r α c b H t k → w.1.col k = w.1.col i
  · exact .inr fun k hk k' hk' => by rw [all k hk]; exact li k' hk'
  push Not at all
  obtain ⟨q, hq, nq⟩ := all
  have iq : w.1.col i < w.1.col q := lt_of_le_of_ne (li q hq.1) (Ne.symm nq)
  refine .inl ⟨i, q, hi, hq, iq, fun k hk => ?_, li⟩
  by_contra no
  push Not at no
  by_cases hk' : w.1.col k = w.1.col i
  · exact h.left.loose ⟨q, i, k, ⟨⟨hq.1, hi.1, hk.1⟩, ⟨hq.2.1, hi.2.1, hk.2.1⟩, no.1.symm, nq, fun h' => nq (h'.trans hk')⟩, by rw [hq.2.2, sub_self, abs_zero]; norm_num, hi.2.2, hk.2.2⟩
  · exact h.least ⟨q, k, i, ⟨⟨hq.1, hk.1, hi.1⟩, ⟨hq.2.1, hk.2.1⟩, no.2.symm, iq, lt_of_le_of_ne (li k hk.1) (Ne.symm hk')⟩, hq.2.2, hk.2.2⟩

/-- **If the whole half of `l` rests on `H` and one of its followers has not the least colour of a follower, a false start is over in time**, whatever the old targets in the other half are.  With all of this half of one colour this is new against `farStart_half_ends`. -/
theorem farNever_half_ends (h : FarStartOld r α c b b' l l' H s) (hf : Fo r α c f ∧ Own b (plc r α c 0 f).1) (hR : Fo r α c R) (hc : w.1.col R < w.1.col f)
    (rest : ∀ j, Fo r α c j → Own b (plc r α c 0 j).1 → (tgt r α c s j).2 = H) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c M l l')
    (hN : M + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : M + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (farStartEpochs w.1.n J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  have L := farNever_left_of h O n8 hB hN hJ hE
  rcases L.left.kinds D n8 with k | ⟨j, j1, j2, j3⟩
  swap
  · exact j3 (rest j j1 j2)
  obtain ⟨-, -, p, p', -, -⟩ := h.far.1
  have tm := SevenLastMono.team_in D (t := s) (by rw [p, offs_base D.b0]) (by rw [p', offs_base D.b0'])
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead s).1
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (by have := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s) b) (a := f); omega : 0 < ((halfOf (plc r α c s) b).erase f).card)
  obtain ⟨gf, hg⟩ := Finset.mem_erase.1 hg
  obtain ⟨k3, k4⟩ := mem_half.1 hg
  have k5 := SevenLooseHalt.inner_of tm k3
  have fg : Fo r α c g := D.inner 0 k5
  have og : Own b (plc r α c 0 g).1 := by rw [D.column 0 k5]; exact k4
  exact L.least ⟨f, g, R, ⟨⟨hf.1, fg, hR⟩, ⟨hf.2, og⟩, gf.symm, hc, k f g hf.1 fg hf.2 og ▸ hc⟩, rest f hf.1 hf.2, rest g fg og⟩

end SevenLastHomeOutFarNever

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
