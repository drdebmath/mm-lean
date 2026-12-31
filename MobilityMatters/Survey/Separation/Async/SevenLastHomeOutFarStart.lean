module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutJarred

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `FarStart` and what is left of `NextStalledFar`

Hub task 8033, after 8012 (`SevenLastHomeOutDroppedCase.lean`), 8013 (`SevenLastHomeOutNextStalled.lean`) and 7979 (`SevenLastHomeOutJarred.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in
the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (2) of the task is cut to a smaller condition on one state.  Items (1) and (3) are open.

An *old target* is one from a look before the present state.  A run is *open* up to `T` if the start is not over at any time up to `T`; "over in time" means that a run is not open for the given number of epochs.  In a **false start** (`FalseStart`) all followers are on `H`, both leaders
are at their ends `(b, H)`, `(b', H)`, and `l'` looks and has a good view, but `l` still has an old target straight below.  A follower is **`Near`** `H` if place and target are within `1/4` of `H`, and on `H` unless no other follower has its colour (and there are two colours); it is
**`Sent`** in a half if it is one of this half and was called down.  **`FarStart`** (7990): a false start with a follower that is not `Near`.  **`NextStalledFar`** (8013): `FarStart`, and if the followers have two colours, then for each half some follower that is not `Near` is not `Sent` in it.

**`FarStartOld`** is `NextStalledFar` with both definitions written out, field by field.  The two files that hold the names cannot be imported beside `SevenLastHomeOutJarred.lean` within the limit of 245 files, so **the equivalence of the two is not a theorem of this file**; it was compiled once in a scratch file with both
imports, where each side is the other one with its fields taken in order.

## Results

1. **Pins end a false start** (`farStart_pinned_ends`).  *Pins* (`FarStartPinned`) are three followers `A`, `B`, `B'` of the half of `l`: the targets of `B` and `B'` are on `H`, that of `A` is within `1/4` of `H`, and the colour of `A` is neither that of `B` nor that of `B'`.  Then the start is
   over in time.  **Nothing is asked of the other followers**: their old targets may be above or below `H`, in both halves.  No `Lift` and no `Stain` is left over, as in 8013.
2. **What is left** (`farStart_left_of`): `FarStartOld` is over in time, or it is **`FarStartLeft`** at this very time, a condition on one state: `FarStartOld` (a field, so the containment holds), the followers have two colours, and there are no pins.  Followers of one colour are closed by
   `jarred_hue_ends` of 7979, which is joined here.
3. **In words** (`FarStartLeft.kinds`): all followers of the half of `l` have one colour, or one of them has an old target off `H`.  So a false start at which the half of `l` has two colours and rests on `H` is over in time, whatever the old targets in the half of `l'` are (`farStart_half_ends`).

## Why

* **No signal reaches a pin.**  A follower obeys a signal of the leader of its own half only, and this leader is then strictly inside.  `l` is not inside: it has its old target straight below, and later only bad views, which lead nowhere inside.
* **No final view.**  In a final phase each follower is within `1/4` of its row, and the rows of two colours are at least `1` apart.  `A` and `B` have different colours and are within `1/4` of each other.  So no leader has a final view.  `B` sees `A` and `B'`, and `B'` sees `A` and `B`: neither of them reads a
  final phase, and both stay at rest.
* **`A` stays near** (`FarStartHold.row_pins`, `.look_near`).  If `A` reads a final phase, `B` and `B'` have one colour and one height.  If they were off their row, both would call the same leader, but only the closest follower of a colour calls.  So `H` is their row; `A` takes their colour for its own, and its new target is
  within `1/4` of `H`.
* **So every good view is a service on `H`**, with `l` still at the height `H` (`FarStartHold.good`).  Once `l` has moved there is no good view and no homecoming, and `blind_over` of `SevenLastHomeAlone.lean` ends the start.  This is the proof of `SevenLastHomeOutFalse.Served.ends`, with the conditions on all
  other followers taken out.

## Status

PROVED: proved here in full, from the accepted files.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `M` over a robot), `hN`, `hJ`
(lower bounds for `N`, `J`).  *Trio* is `P : FarStartTrio` (the three followers and their colours).  *Hold* is `S : FarStartHold` at `t`; *Now* is `ht : t ≤ T`.  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`farStart_left_of`**, item (2) in part | `h : FarStartOld` at `s`, Open, Eight, Low, `hE` | PROVED: `FarStartLeft` at `s`; `farStartEpochs` |
| **`farStart_pinned_ends`** | `F : FalseStart` at `s`, `h : FarStartPinned` at `s`, Open, Low, `hE` | PROVED: contradiction; `servedEpochs` |
| **`FarStartLeft.kinds`** | `h : FarStartLeft`, Duo, Eight | PROVED: the two kinds in 3 |
| **`farStart_half_ends`** | `h : FarStartOld` at `s`, `hf`, `hi`, `hc` (two followers of the half of `l` with different colours), `rest` (the targets of all followers of this half are on `H`), Open, Eight, Low, `hE` | PROVED: contradiction; `farStartEpochs` |
| `FarStartHold.ends` | Hold, Trio, Open, Low, `hE` | PROVED: contradiction; `servedEpochs` |
| `FarStartHold.next` | Hold, Trio, Open, Now | PROVED: Hold at `t + 1`; if `l` is below `H`, it stays below |
| `FarStartHold.look_near`; `FarStartHold.look_rest` | Hold, Trio, Open, Now; for the first `hl` (`A` looks) | PROVED: the new target of `A` is within `1/4` of `H`; `B` and `B'` stay at rest when they look |
| `FarStartHold.row_pins` | Hold, Trio, Duo, `V` (`A` reads a final phase under `Z`) | PROVED: the row of `B` under `Z` is `H` |
| `FarStartHold.look` | Hold, Trio, Open, Now, `hi`, `oi` (`i` is a follower of the half of `l`), `hl` (it looks) | PROVED: it stays, or it reads a final phase |
| `FarStartHold.good` | Hold, Trio, Duo, `hp` (`p` is a leader), `hl` (it looks), `hS` (with a good view) | PROVED: `l` is at the height `H`; the new target of `p` is not above `H` |
| `FarStartHold.no_final`; `FarStartHold.no_home` | Hold, Trio, Duo; for the first `hp` (`p` is a leader), `hF` (it has a final view) | PROVED: contradiction (one state); no homecoming |
| `farStart_trio_of` | `h3` (a set of at least three robots), `hf`, `hf'`, `hc` (two of them have different colours) | PROVED: a trio of the set |
| `FarStartTrio`, `FarStartHold`, `FarStartPinned`, `FarStartOld`, `FarStartLeft`, `farStartEpochs` | | DEFINED |

No theorem is only stated.  All of this is proof; no simulation, no search and no other computation was run for this file.

**Not covered here**, neither proved nor refuted:

* **Item (1)**: no admitted run with a `FarStart` is given, with or without a first last step of case B before it, and it is not proved that there is none.  By hand no run was found; that is no evidence of weight.
* **Item (2), what is left**: `FarStartLeft`.  In the half of `l` all followers have one colour, or one of them has an old target off `H` (and there are no pins).  Neither a run nor a proof that it is over in time.
* **Item (3)**: `Stalled` with the target of `l` strictly inside: nothing is done here.
* **Strictness**: it is not shown that a run reaches one of the states taken out.  They are over in time if they occur.
* **`FarStartOld` and the names `FarStart`, `NextStalledFar`**: the equivalence is not a theorem of the library, as said above.  `FarStartLeft` is not joined with `NextStalledHome` or `HomeNext`; in these residuals no `FarStart` is named.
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

namespace SevenLastHomeOutFarStart

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeFew (hull)
open SevenLastHomeOutLess (Fo Hues Two FalseStart one_hue)
open SevenLastHomeOutFalse (Sent gap_final servedEpochs)
open SevenLastHomeOutJarred (jarredHueEpochs jarred_hue_ends)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f i p A B B' : Fin w.1.n}
  {s t T N J : ℕ} {H M Z β : ℝ}

/-! ## 1. Three pins -/

/-- **Three followers of the half of `l`**, `A`, `B` and `B'`; the colour of `A` is not that of `B` and not that of `B'`. -/
structure FarStartTrio (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (A B B' : Fin w.1.n) : Prop where
  foll : Fo r α c A ∧ Fo r α c B ∧ Fo r α c B'
  own : Own b (plc r α c 0 A).1 ∧ Own b (plc r α c 0 B).1 ∧ Own b (plc r α c 0 B').1
  ne : B ≠ B'
  hue : w.1.col A ≠ w.1.col B ∧ w.1.col A ≠ w.1.col B'

/-- **The state from the false start on**: `B` and `B'` rest on `H`, and `A` is within `1/4` of `H`, place and target; `l` is not inside and not above `H`, its target is not inside and below `H`; `l'` and its target are not above `H`.
Nothing is asked of the other followers. -/
structure FarStartHold (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' A B B' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  near : |(plc r α c t A).2 - H| ≤ 1 / 4 ∧ |(tgt r α c t A).2 - H| ≤ 1 / 4
  rest : (plc r α c t B).2 = H ∧ (tgt r α c t B).2 = H
  rest' : (plc r α c t B').2 = H ∧ (tgt r α c t B').2 = H
  place : 0 ≤ offs b (plc r α c t l).1 ∧ (plc r α c t l).2 ≤ H
  aim : 0 ≤ offs b (tgt r α c t l).1 ∧ (tgt r α c t l).2 < H
  other : (plc r α c t l').2 ≤ H ∧ (tgt r α c t l').2 ≤ H

/-- **No leader has a final view**: `A` and `B` would be near their rows, which are at least `1` apart. -/
theorem FarStartHold.no_final {a : Fin w.1.m} (S : FarStartHold r α c b b' l l' A B B' H t) (P : FarStartTrio r α c b A B B') (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : False :=
  P.hue.1 (one_hue (gap_final D hp hF P.foll.1) (gap_final D hp hF P.foll.2.1) (by rw [S.rest.1]; exact S.near.1))

/-- **A good view of a leader is a service on `H`**: `l` is still at the height `H`, and the new target is not above `H`. -/
theorem FarStartHold.good (S : FarStartHold r α c b b' l l' A B B' H t) (P : FarStartTrio r α c b A B B') (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hl : r.Looks t p)
    (hS : Snd w.1.col (plc r α c t) p) : (plc r α c t l).2 = H ∧ (tgt r α c (t + 1) p).2 ≤ H := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z S.place.1).trans (offs_base D.b0).symm)
  have gH := S.rest.1
  obtain ⟨q, hq, -, Ξ, hI | hF⟩ := hS
  swap
  · exact (S.no_final P D hp hF).elim
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead t) home).1
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col B) := by exact_mod_cast rk_pos (mem_palette w.1.col B)
  have hrow : rowOf w.1.col Ξ B ≤ Ξ := by unfold rowOf row; linarith
  have le : H ≤ Ξ := by rcases (Sv.foll B (D.inner t P.foll.2.1).foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
  have := S.place.2
  have eΞ : Ξ = H := le_antisymm (by linarith) le
  refine ⟨top.trans eΞ, ?_⟩
  rw [← eΞ]
  exact (SevenLastMono.service_target tm D.even hp (D.look hl).2.2 hI fun ⟨a, _, X, hX⟩ => S.no_final P D hp hX).2

/-- There is no homecoming. -/
theorem FarStartHold.no_home (S : FarStartHold r α c b b' l l' A B B' H t) (P : FarStartTrio r α c b A B B') (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  obtain rfl : H = H' := S.rest.1.symm.trans (hH.1 B (D.inner t P.foll.2.1))
  obtain ⟨⟨h1, -⟩, h2⟩ := hH.2.1 b l (D.lead t)
  obtain ⟨⟨h3, -⟩, h4⟩ := hH.2.1 b' l' (D.lead' t)
  have h5 := S.place.2
  have h6 := S.other.1
  obtain ⟨β, p, hp, hne⟩ := hH.2.2
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (offs_inj D.b0 ((le_antisymm (by linarith) h1).trans (offs_base D.b0).symm))
  · exact hne (offs_inj D.b0' ((le_antisymm (by linarith) h3).trans (offs_base D.b0').symm))

/-! ## 2. The looks of the pins -/

/-- **A follower of the half of `l` looks while `l` is not inside**: it stays, or it reads a final phase. -/
theorem FarStartHold.look (S : FarStartHold r α c b b' l l' A B B' H t) (P : FarStartTrio r α c b A B B') (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : Fo r α c i) (oi : Own b (plc r α c 0 i).1) (hl : r.Looks t i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ ∃ a Z, Views w.1.col (plc r α c t) i a Z ∧ ∃ γ s : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧
      (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + γ * (row Z (rk (palette w.1.col) a) + s - (plc r α c t i).2) ∧ |s| ≤ 1 / 4 := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (S.no_home P D) hi'.foll hT with h | h | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, -, -, -, -⟩
  · exact .inl h
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT h with h | ⟨a, Z, V, γ, s, g0, g1, ez, hs, -⟩
    · exact .inl h
    · exact .inr ⟨a, Z, V, γ, s, g0, g1, ez, hs⟩
  · exfalso
    have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at sg
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd S.place.1 (not_le.2 sg)
    · rw [D.column t hi] at own
      exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e i, (e i).2, Settle.inner_at D.n5 (D.cells 0) hi⟩ oi own)

/-- `B` and `B'` stay at rest: each of them sees `A` and the other one. -/
theorem FarStartHold.look_rest (S : FarStartHold r α c b b' l l' A B B' H t) (P : FarStartTrio r α c b A B B') (O : Opn r α c e b b' l l' T) (ht : t ≤ T) :
    (r.Looks t B → tgt r α c (t + 1) B = plc r α c t B) ∧ (r.Looks t B' → tgt r α c (t + 1) B' = plc r α c t B') := by
  have D := O.duo
  obtain ⟨fa, fb, fb'⟩ := P.foll
  constructor <;> intro hl
  · refine (S.look P O ht fb P.own.2.1 hl).resolve_right fun ⟨a, Z, V, _⟩ => ?_
    exact P.hue.2 (one_hue (V.others A (fun h => P.hue.1 (by rw [h])) (D.inner t fa).foll).1 (V.others B' P.ne.symm (D.inner t fb').foll).1 (by rw [S.rest'.1]; exact S.near.1))
  · refine (S.look P O ht fb' P.own.2.2 hl).resolve_right fun ⟨a, Z, V, _⟩ => ?_
    exact P.hue.1 (one_hue (V.others A (fun h => P.hue.2 (by rw [h])) (D.inner t fa).foll).1 (V.others B P.ne (D.inner t fb).foll).1 (by rw [S.rest.1]; exact S.near.1))

/-- **If `A` reads a final phase, `B` and `B'` have one colour, and its row is `H`**: off their row both would call one leader, and only the closest follower of a colour calls. -/
theorem FarStartHold.row_pins {a : Fin w.1.m} (S : FarStartHold r α c b b' l l' A B B' H t) (P : FarStartTrio r α c b A B B') (D : Duo r α c e b b' l l') (V : Views w.1.col (plc r α c t) A a Z) :
    rowOf w.1.col Z B = H := by
  obtain ⟨-, fb, fb'⟩ := P.foll
  obtain ⟨-, ob, ob'⟩ := P.own
  have nA : B ≠ A := fun h => P.hue.1 (by rw [h])
  have nA' : B' ≠ A := fun h => P.hue.2 (by rw [h])
  obtain ⟨g1, v1⟩ := V.others B nA (D.inner t fb).foll
  obtain ⟨g2, v2⟩ := V.others B' nA' (D.inner t fb').foll
  have hc : w.1.col B = w.1.col B' := one_hue g1 g2 (by rw [S.rest.1, S.rest'.1, sub_self, abs_zero]; norm_num)
  have eg : gap w.1.col (plc r α c t) Z B' = gap w.1.col (plc r α c t) Z B := by unfold gap rowOf; rw [S.rest.1, S.rest'.1, hc]
  by_cases h0 : gap w.1.col (plc r α c t) Z B = 0
  · have := S.rest.1
    unfold gap at h0
    linarith
  exfalso
  obtain ⟨β, p, hp, -, d, m, -⟩ := v1 h0
  obtain ⟨β', p', hp', -, d', m', -⟩ := v2 (by rw [eg]; exact h0)
  rw [eg] at d'
  have ot : Own b (plc r α c t B).1 := by rw [D.column t fb]; exact ob
  have ot' : Own b (plc r α c t B').1 := by rw [D.column t fb']; exact ob'
  have on : ∀ {j}, Fo r α c j → OnCol w.1.n (plc r α c t j).1 := fun {j} hj => ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells t) (D.inner t hj)⟩
  have same : β = β' := by
    rcases d with ⟨n1, o1⟩ | ⟨n1, o1⟩ <;> rcases d' with ⟨n2, o2⟩ | ⟨n2, o2⟩
    · exact (own_unique hp.1 (D.lead t).1 (on fb) o1 ot).trans (own_unique hp'.1 (D.lead t).1 (on fb') o2 ot').symm
    · linarith
    · linarith
    · rcases D.third hp with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd ot (h ▸ o1)
      rcases D.third hp' with ⟨h', -⟩ | ⟨h', -⟩
      · exact absurd ot' (h' ▸ o2)
      · exact h.trans h'.symm
  subst same
  have q := le_antisymm (m B' nA' (D.inner t fb').foll hc.symm) (m' B nA (D.inner t fb).foll hc)
  rw [Settle.inner_at D.n5 (D.cells t) (D.inner t fb), Settle.inner_at D.n5 (D.cells t) (D.inner t fb')] at q
  exact P.ne (SevenRowGroups.dist_inj (e := e) D.n5 D.even hp.1 q)

/-- **`A` stays within `1/4` of `H`.** -/
theorem FarStartHold.look_near (S : FarStartHold r α c b b' l l' A B B' H t) (P : FarStartTrio r α c b A B B') (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t A) : |(tgt r α c (t + 1) A).2 - H| ≤ 1 / 4 := by
  have D := O.duo
  rcases S.look P O ht P.foll.1 P.own.1 hl with h | ⟨a, Z, V, γ, s, g0, g1, ez, hs⟩
  · rw [h]; exact S.near.1
  have hr : row Z (rk (palette w.1.col) (w.1.col B)) = H := S.row_pins P D V
  obtain ⟨n1, n2⟩ := abs_le.1 S.near.1
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have ha : a = w.1.col B := by
    have hr' := hr
    unfold row at hr' o1 o2
    exact rk_close V.mem (mem_palette w.1.col B) (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  rw [show (tgt r α c (t + 1) A).2 - H = ((plc r α c t A).2 - H) + γ * (s - ((plc r α c t A).2 - H)) by rw [ez, ha, hr]; ring]
  exact abs_le.2 (hull n1 n2 s1 s2 g0 g1)

/-! ## 3. One event, and the end -/

/-- **One event keeps the state**; and once `l` is below `H`, it stays below. -/
theorem FarStartHold.next (S : FarStartHold r α c b b' l l' A B B' H t) (P : FarStartTrio r α c b A B B') (O : Opn r α c e b b' l l' T) (ht : t ≤ T) :
    FarStartHold r α c b b' l l' A B B' H (t + 1) ∧ ((plc r α c t l).2 < H → (plc r α c (t + 1) l).2 < H) := by
  have D := O.duo
  have hH := S.no_home P D
  have still : ∀ {j}, (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H → (r.Looks t j → tgt r α c (t + 1) j = plc r α c t j) → (plc r α c (t + 1) j).2 = H ∧ (tgt r α c (t + 1) j).2 = H := fun {j} h k => by
    rcases D.one t j with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e1' : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
      rw [e2, e1', h.1, h.2]; exact ⟨by ring, rfl⟩
    · rw [e1, k hl]; exact ⟨h.1, h.1⟩
  have near : |(plc r α c (t + 1) A).2 - H| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) A).2 - H| ≤ 1 / 4 := by
    obtain ⟨h1, h2⟩ := S.near
    rcases D.one t A with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e1' : (plc r α c (t + 1) A).2 - H = ((plc r α c t A).2 - H) + γ * (((tgt r α c t A).2 - H) - ((plc r α c t A).2 - H)) := by
        rw [e1]; show (plc r α c t A).2 + γ * ((tgt r α c t A).2 - (plc r α c t A).2) - H = _; ring
      obtain ⟨a1, a2⟩ := abs_le.1 h1
      obtain ⟨a3, a4⟩ := abs_le.1 h2
      rw [e2, e1']
      exact ⟨abs_le.2 (hull a1 a2 a3 a4 b0 b1), h2⟩
    · rw [e1]; exact ⟨h1, S.look_near P O ht hl⟩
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
      have ng : ¬ Snd w.1.col (plc r α c t) l := fun hS => a2.ne (S.good P D (D.lead t) hl hS).1
      obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, ng⟩
      rw [e1]
      exact ⟨⟨p1, p2⟩, ⟨(le_min (by norm_num) p1).trans m1, m2.trans_lt a2⟩, id⟩
  have other : (plc r α c (t + 1) l').2 ≤ H ∧ (tgt r α c (t + 1) l').2 ≤ H := by
    obtain ⟨p1, p2⟩ := S.other
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · have k2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
      rw [e2, k2]
      exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 p2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p1)], p2⟩
    · rw [e1]
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · exact ⟨p1, (S.good P D (D.lead' t) hl hS).2⟩
      · exact ⟨p1, (D.bad_mono hl ⟨hH, hS⟩).2.trans p1⟩
  obtain ⟨k, k'⟩ := S.look_rest P O ht
  exact ⟨⟨near, still S.rest k, still S.rest' k', lead.1, lead.2.1, other⟩, lead.2.2⟩

/-- **From this state the start is over in time**, whatever the other followers do. -/
theorem FarStartHold.ends (S : FarStartHold r α c b b' l l' A B B' H t) (P : FarStartTrio r α c b A B B') (O : Opn r α c e b b' l l' T) (hB : Low r α c M l l')
    (hN : M + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : M + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (servedEpochs J N) t T) : False := by
  have D := O.duo
  unfold servedEpochs at hE
  obtain ⟨t₁, ⟨t₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : t₁' ≤ t₁ := h1
  have h2 := epochs_le hE
  have run : ∀ τ, t ≤ τ → τ ≤ T → FarStartHold r α c b b' l l' A B B' H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => ((ih (by omega)).next P O (by omega)).1
  obtain ⟨u, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E₁ l
  have low : ∀ τ, u ≤ τ → τ ≤ T → (plc r α c τ l).2 < H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact S.aim.2
    | succ τ hτ ih => exact fun h => ((run τ (by omega) (by omega)).next P O (by omega)).2 (ih (by omega))
  exact SevenLastHomeAlone.blind_over (g := B) (y := H) (v := u) O hB hN hJ P.foll.2.1 (fun τ a1 a2 => (run τ (by omega) a2).no_home P D)
    (fun τ a1 a2 hl hS => (low τ a1 a2).ne ((run τ (by omega) a2).good P D (D.lead' τ) hl hS).1)
    (fun τ a1 a2 => (run τ (by omega) a2).rest) (epochs_earlier (by omega) hE)

/-! ## 4. False starts -/

/-- **The pins at a false start**, a condition on one state: in the half of `l` two followers have their targets on `H`, and a third one, with a colour that neither of them has, has its target within `1/4` of `H`. -/
def FarStartPinned (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (t : ℕ) : Prop :=
  ∃ A B B', FarStartTrio r α c b A B B' ∧ |(tgt r α c t A).2 - H| ≤ 1 / 4 ∧ (tgt r α c t B).2 = H ∧ (tgt r α c t B').2 = H

/-- **A false start with pins is over in time**, any old targets of the other followers. -/
theorem farStart_pinned_ends (F : FalseStart r α c b b' l l' H s) (h : FarStartPinned r α c b H s) (O : Opn r α c e b b' l l' T) (hB : Low r α c M l l')
    (hN : M + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : M + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (servedEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨A, B, B', P, tA, tB, tB'⟩ := h
  obtain ⟨⟨hl, -⟩, pH, p, p', a1, a2⟩ := F
  have pl : ∀ {j}, Fo r α c j → (plc r α c s j).2 = H := fun hj => pH _ (D.inner s hj)
  refine FarStartHold.ends (A := A) (B := B) (B' := B') (H := H) ⟨⟨by rw [pl P.foll.1, sub_self, abs_zero]; norm_num, tA⟩, ⟨pl P.foll.2.1, tB⟩, ⟨pl P.foll.2.2, tB'⟩, ?_, ?_, ?_⟩ P O hB hN hJ hE
  · rw [p]; exact ⟨(offs_base D.b0).ge, le_rfl⟩
  · exact ⟨by rw [a1, offs_base D.b0], a2⟩
  · rw [(D.look hl).1, p']; exact ⟨le_rfl, le_rfl⟩

/-- **`FarStart` and `NextStalledFar` written out** (`SevenLastHomeOutStaleStart.lean`, `SevenLastHomeOutNextStalled.lean`; they cannot be imported beside `SevenLastHomeOutJarred.lean` within the limit on the imports): a false start with an old target off `H` as in `FarStart`; and if the followers have two colours, then for each
half some follower that is not `Near` is not `Sent` in it. -/
structure FarStartOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  far : FalseStart r α c b b' l l' H t ∧ ∃ f, Fo r α c f ∧ (tgt r α c t f).2 ≠ H ∧ (1 / 4 < |(tgt r α c t f).2 - H| ∨ Two r α c f ∨ ¬ Hues r α c)
  there : Hues r α c → ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f ∧ ¬ Sent r α c b' H t f
  here : Hues r α c → ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f ∧ ¬ Sent r α c b H t f

/-- **What is left**, a condition on one state: `FarStartOld`, the followers have two colours, and there are no pins in the half of `l`. -/
structure FarStartLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  old : FarStartOld r α c b b' l l' H t
  hues : Hues r α c
  loose : ¬ FarStartPinned r α c b H t

/-- The epochs of `farStart_left_of`. -/
def farStartEpochs (n J N S : ℕ) : ℕ := jarredHueEpochs n J N S + servedEpochs J N

/-- **`FarStartOld` is over in time, or it is `FarStartLeft` at this very time.** -/
theorem farStart_left_of (h : FarStartOld r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c M l l')
    (hN : M + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : M + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (farStartEpochs w.1.n J N (SevenStartEnds.size δ w.1)) s T) : FarStartLeft r α c b b' l l' H s := by
  unfold farStartEpochs at hE
  refine ⟨h, ?_, fun k => farStart_pinned_ends h.far.1 k O hB hN hJ (epochs_fewer hE (Nat.le_add_left _ _))⟩
  by_contra hu
  exact jarred_hue_ends O n8 hB hN hJ hu (epochs_fewer hE (Nat.le_add_right _ _))

/-- Three robots of a set of three or more, not all of one colour, can be ordered so that the first one has a colour of its own. -/
theorem farStart_trio_of {n m : ℕ} {col : Fin n → Fin m} {E : Finset (Fin n)} (h3 : 3 ≤ E.card) {f f' : Fin n} (hf : f ∈ E) (hf' : f' ∈ E) (hc : col f ≠ col f') :
    ∃ A ∈ E, ∃ B ∈ E, ∃ B' ∈ E, B ≠ B' ∧ col A ≠ col B ∧ col A ≠ col B' := by
  have h1 := Finset.pred_card_le_card_erase (s := E) (a := f)
  have h2 := Finset.pred_card_le_card_erase (s := E.erase f) (a := f')
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (by omega : 0 < ((E.erase f).erase f').card)
  obtain ⟨k1, hk⟩ := Finset.mem_erase.1 hk
  obtain ⟨k2, k3⟩ := Finset.mem_erase.1 hk
  by_cases h : col k = col f
  · exact ⟨f', hf', f, hf, k, k3, k2.symm, hc.symm, fun h' => hc (h.symm.trans h'.symm)⟩
  · exact ⟨f, hf, f', hf', k, k3, k1.symm, hc, fun h' => h h'.symm⟩

/-- **`FarStartLeft` in words**: all followers of the half of `l` have one colour, or one of them has an old target off `H`. -/
theorem FarStartLeft.kinds (h : FarStartLeft r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) :
    (∀ f f', Fo r α c f → Fo r α c f' → Own b (plc r α c 0 f).1 → Own b (plc r α c 0 f').1 → w.1.col f = w.1.col f') ∨ ∃ f, Fo r α c f ∧ Own b (plc r α c 0 f).1 ∧ (tgt r α c t f).2 ≠ H := by
  by_contra no
  push Not at no
  obtain ⟨⟨f, f', hf, hf', of, of', hc⟩, rest⟩ := no
  obtain ⟨-, -, p, p', -, -⟩ := h.old.far.1
  have tm := SevenLastMono.team_in D (t := t) (by rw [p, offs_base D.b0]) (by rw [p', offs_base D.b0'])
  have mem : ∀ {j}, Fo r α c j → Own b (plc r α c 0 j).1 → j ∈ halfOf (plc r α c t) b := fun {j} hj oj => mem_half.2 ⟨(D.inner t hj).foll, by rw [D.column t hj]; exact oj⟩
  have get : ∀ {j}, j ∈ halfOf (plc r α c t) b → Fo r α c j ∧ Own b (plc r α c 0 j).1 := fun {j} hj => by
    obtain ⟨k3, k4⟩ := mem_half.1 hj
    have k5 := SevenLooseHalt.inner_of tm k3
    exact ⟨D.inner 0 k5, by rw [D.column 0 k5]; exact k4⟩
  obtain ⟨A, hA, B, hB, B', hB', ne, c1, c2⟩ := farStart_trio_of (SevenLateSignals.half_three tm D.even n8 (D.lead t).1) (mem hf of) (mem hf' of') hc
  obtain ⟨a1, a2⟩ := get hA
  obtain ⟨b1, b2⟩ := get hB
  obtain ⟨d1, d2⟩ := get hB'
  exact h.loose ⟨A, B, B', ⟨⟨a1, b1, d1⟩, ⟨a2, b2, d2⟩, ne, c1, c2⟩, by rw [rest A a1 a2, sub_self, abs_zero]; norm_num, rest B b1 b2, rest B' d1 d2⟩

/-- **If the half of `l` has two colours and rests on `H`, a false start is over in time**, whatever the old targets in the other half are. -/
theorem farStart_half_ends (h : FarStartOld r α c b b' l l' H s) (hf : Fo r α c f ∧ Own b (plc r α c 0 f).1) (hi : Fo r α c i ∧ Own b (plc r α c 0 i).1) (hc : w.1.col f ≠ w.1.col i)
    (rest : ∀ j, Fo r α c j → Own b (plc r α c 0 j).1 → (tgt r α c s j).2 = H) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c M l l')
    (hN : M + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : M + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (farStartEpochs w.1.n J N (SevenStartEnds.size δ w.1)) s T) : False := by
  rcases (farStart_left_of h O n8 hB hN hJ hE).kinds O.duo n8 with k | ⟨j, j1, j2, j3⟩
  · exact hc (k f i hf.1 hi.1 hf.2 hi.2)
  · exact j3 (rest j j1 j2)

end SevenLastHomeOutFarStart

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
