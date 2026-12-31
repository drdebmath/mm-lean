module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutLift

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: what follows `Regained`

Hub task 7891, after 7877 (`SevenLastHomeOutLift.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: `Regained` is over in time, or it is `Stale`, a smaller condition on the same state.  `Stale` is not shown to end, nor shown to
be impossible.

**`Regained`**: after a `Lift` the leader `l` rests exactly at `(b, H)`, looks, and sees a service on `H`; its followers rest on `H`.  An *old target* is one from a look before the present state.  A leader is *outside* if it is off its base column on the side
away from the followers, *inside* if it is off on the other side.

## Results

1. **The view of `l` is not final** (`not_final`), item (1): this is not only added to `Regained`, it follows from it, if `l'` is not outside.  And `l'` is not outside, or the start is over in time (`aloft_or_stale`).
2. **Without an old target that does not fit the service, the start is over at once** (`regained_stale`), a part of item (2): places and targets are then a clean state.
3. **An old target of `l'` outside ends the start** (`Held.ends`) if `l'` is exactly at `(b', H)`, whatever `l` and its followers do in the meantime, if the targets of the followers fit the service.
4. **`Stale`**, what is left: `Regained`, the view of `l` is not final, `l'` is not outside, the places are those of a service on `H`, and one of
   * (F) a follower of the half of `l'` has an old target that does not fit the service;
   * (I) `l'` has an old target, and its place or this target is inside;
   * (C) `l'` is exactly at `(b', H)` with an old target straight below, or straight above by at most `κ + 1/2` (`κ` colours); its followers rest, each on `H` or on its own row under `H`.
5. **The residual** (`over_or_outStale`, and `over_or_homeStale` for case B with both leaders home): `OutRegained` with `Stale` in place of `Regained`, on the same times.  It implies the old residual (`OutStale.outRegained`, `HomeStale.homeRegained`).

Item (3) of the task, the residual without the `Lift` branch, is not reached, since item (2) does not close.

## Why

* **Not final.**  A final view at `Regained` is one for `Z`, with `l'` on its base column.  A follower with another colour than those on `H` exists and is in the half of `l'`.  It is not above its row under `Z`, and no leader has its colour, so it is on this row.  In the service on
  `H` it is on `H` or on its row under `H`, for both leaders are on their base columns and give no signal.  These are three different heights.
* **`l'` outside.**  From the `Lift` on a leader `l'` that is outside has its target outside, since it was on its base column at the `Lift` and has no good view outside.  So if it is outside at the first `Regained`, it stays there: nobody is called, `l'` is blind, and there is no
  homecoming, as the followers of `l` rest on `H` and another follower stays at least `1` below (`Gone`).  `SevenLastHomeAlone.blind_over` ends the start.
* **An old target outside** (`Held`).  As long as `l'` has not left `(b', H)`, the run goes on as from a clean state in which `l'` rests there: the looks see places only, so each event keeps the order (`look_order`, `Service.inOrder_stop`).  In one epoch `l` may finish its whole
  service meanwhile.  When `l'` leaves, a follower of its half rests on its own row, and one of any two followers of the other half rests on `H` or on its own row, which is another height, as the colours differ (`Held.rests`).  So the state is `Gone`.

By hand, not proved, why (C) is harder: `l'` passes `H` or goes below it on its base column, where it can get good views again when all followers have come to their rows; and `l`, sent away inside by a bad look, can stop at a point that a follower reads as a wrong signal.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is
`n8 : 8 ≤ n`.  *Colours* is `hu : Hues` (two followers have different colours).  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is
`K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders on their base columns at `t`), *Read* is `R : Reads` at `t`.  *Apart* is `A : Apart` (the leaders share a colour that no
follower has).  *Team* is `h : Team`.  *Order* is `hC : InOrder` for places `x` and targets `y`.  *Beside* is `hj`, `oj` (the follower `j` is in the half of `l'`), `hg`, `hh`, `gh`, `cg`, `ch` (`g ≠ h` are in the half of `l`, with other colours than
`j`).  *In* is `z'` (`l'` is not outside).  `hE` is the number of epochs, given in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeStale`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeStale` for one of the two leaders; `allStaleEpochs` |
| **`over_or_outStale`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutStale`; `allStaleEpochs` |
| `OutStale.outRegained`; `HomeStale.homeRegained` | `h`, the smaller residual | PROVED: the residual of 7877 |
| `stale_of_called` | Open (no `ht`), Eight, Low, `h : OutCalled` up to `T₁`, `hE` from `T₁` | PROVED: `OutStale`; `dropStaleEpochs` |
| `falsely_or_stale` | Open (no `ht`), Eight, Low, `h : Falsely` at `σ`, `hE` from `σ` | PROVED: the half of `l` is not `Mixed`, and a `FalseStart`, `Halfway`, `Lift`, `Stale` in this order; `dropStaleEpochs` |
| **`halfway_or_stale`** | `S : Halfway` at `s`, Open (no `ht`), Eight, Colours, Low, `hE` | PROVED: a `Lift` and then a `Stale`; `staleEpochs` |
| **`aloft_or_stale`** | `S : Aloft` at `s`, Open (no `ht`), Eight, `K : Stand`, `out` (if `l'` is outside, so is its target), Low, `hE` | PROVED: a `Stale`; `riseEpochs` |
| **`regained_stale`** (items 1, 2) | `R : Regained` at `s`, In, Open (no `ht`), Low, `hE` | PROVED: `Stale` at `s`; `heldEpochs` |
| **`not_final`** (item 1) | `R : Regained` at `t`, Duo, In | PROVED: `l` sees no final phase, one state |
| **`Held.ends`** | `S : Held` at `s`, Open (no `ht`), Apart, `P0` (the old target `P` of `l'` is outside), Beside, Low, `hE` | PROVED: contradiction; `heldEpochs` |
| `Held.next` | `S : Held`, Duo, Apart, `P0`, Beside | PROVED: `Held`, or `Gone` for some follower `i`, one event |
| `Held.rests` | `S : Held`, Duo, Apart | PROVED, one state |
| `Gone.ends` | `G : Gone` at `s`, Open (no `ht`), `hi`, `hj` (`i`, `j` are followers), Low, `hE` | PROVED: contradiction; `J + N + 4` |
| `Gone.next` | `G : Gone`, Open, `hi`, `hj` | PROVED, one event |
| `Gone.no_home`; `Gone.blind` | `G : Gone`, Duo; for `no_home` also `hi`, `hj` | PROVED: no homecoming; no good view; one state |
| `fits` | `S : Serve`, `Od : Ord` (the places fit a service), `hl` (the leaders rest), `hf` (each follower rests, or goes down to its row under the signal of its leader) | PROVED: places and targets fit it, one state |
| `look_order` | Team, Order, `hT : Turn` (a look of `i` with new target `z`), `hy` (`i` is at its target) | PROVED: order, one look |
| `rest_or_called` | Order, `ne` (no follower has the colour of a leader), `hf` (a follower) | PROVED, one state |
| `no_signal_home` | Team, `ho` (`n` even), `hb : Base`, `hl` (the leader is at `(b, Ξ)`), `hf`, `own` (a follower of its half) | PROVED: no signal for it, one state |
| `signal_one` | Team, `hb : Base`, `hf`, `of`, `hg`, `og` (`f`, `g` are followers of the half), `h1`, `h2` (one place is the signal for both) | PROVED: `f = g`, one state |
| `Gone`, `Held`, `Fits`, `Stale`, `OutStale`, `HomeStale`, `heldEpochs`, `riseEpochs`, `staleEpochs`, `dropStaleEpochs`, `allStaleEpochs` | | DEFINED |

All of this is proof, except the remark marked "by hand"; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  The proofs of `halfway_or_stale`, `falsely_or_stale`, `stale_of_called` and the
two `over_or_` theorems follow those of 7877, whose conclusions do not carry the `Aloft` state at the `Lift`; that accepted file is not changed.

**Not covered here.**

* **`Stale`**, its three cases (F), (I), (C): what follows them, and whether they occur.  Neither a state nor a run with one is given, nor a proof that there is none.  So item (2) is open there, and item (3) with it.
* Whether `Lift` or `Halfway` occurs in a run is not settled.
* **`Called`**, with an old target of a follower or of `l`: taken over from `SevenLastHomeOutBack.lean` as it is; it is its own task.
* That `OutStale` is strictly smaller than `OutRegained` is not proved, only that it implies it.  Whether it occurs at a first last step is not known.
* **The target of `l'` strictly inside at the first last step**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeStale` is stated for one only.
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

namespace SevenLastHomeOutRegained

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenService (SeesFinal)
open SevenNoSink (looks_same)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues Two FalseStart)
open SevenLastHomeOutBack (OutCalled)
open SevenLastHomeOutFalse (Halfway Mixed)
open SevenLastHomeOutHalfway
open SevenLastHomeOutLift

/-! ## 1. States in order -/

section static

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' ρ Ξ : ℝ} {f g i l l' : Fin n} {z : ℝ × ℝ}

/-- **The places fit a service, the leaders rest, and the target of each follower fits**: then places and targets fit the service. -/
theorem fits (S : Serve col x x Ξ) (Od : Ord col x x Ξ) (hl : ∀ b l, Leads x b l → y l = x l)
    (hf : ∀ f, Foll n (x f).1 → y f = x f ∨ ((y f).1 = (x f).1 ∧ rowOf col Ξ f ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ ∃ b l, Leads x b l ∧ Own b (x f).1 ∧ x l = signalFor col x b Ξ f)) :
    Serve col x y Ξ ∧ Ord col x y Ξ := by
  refine ⟨⟨S.two, fun f h => ?_, fun b l h => ?_⟩, fun b l h => by rw [hl b l h]; exact Od b l h⟩
  · have low := rowOf_le col Ξ f
    have top : (x f).2 ≤ Ξ := by
      rcases (S.foll f h).2 with ⟨-, k | k⟩ | ⟨-, -, k, -⟩ <;> linarith
    rcases hf f h with k | ⟨k, h1, h2, b, l, hp, ho, hs⟩
    · refine ⟨by rw [k], ?_⟩
      rcases (S.foll f h).2 with ⟨-, h1⟩ | ⟨h1, -, -, b, l, hp, ho, hs, -⟩
      · exact .inl ⟨k, h1⟩
      · exact .inr ⟨by rw [k]; exact h1, by rw [k], top, b, l, hp, ho, hs, hl b l hp⟩
    · exact ⟨k, .inr ⟨h1, h2, top, b, l, hp, ho, hs, hl b l hp⟩⟩
  · obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := S.lead b l h
    exact ⟨f, hf, ho, s, s, s0, s1, s0, s1, ex, by rw [hl b l h]; exact ex, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

/-- **One look keeps the order**, for places in order with any targets (`SevenSeenService.lead_look` is the case of a leader with targets at the places). -/
theorem look_order (h : Team x col e) (hC : Service.InOrder col x y Ξ) (hT : Turn col x i ρ z) (hy : y i = x i) : Service.InOrder col x (Function.update y i z) Ξ := by
  obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hTl := Service.team_shift h (x i).2
  have hv0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hs := (look_six hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs
  have hlook := Service.inOrder_look (y' := lower (x i).2 (Function.update y i z)) (β := β) hTl (Service.inOrder_shift _ hC) hQ hv0 hs (by unfold lower; rw [hy]) b0 b1 (by
      unfold lower partWay
      rw [Function.update_self, hz]
      unfold partWay
      refine Prod.ext rfl ?_
      simp only; ring) (fun j hj => by unfold lower; rw [Function.update_of_ne hj])
  have := Service.inOrder_shift (-(x i).2) hlook
  rwa [lower_lower, lower_lower, sub_neg_eq_add, sub_add_cancel] at this

/-- **In a state in order, if no follower has the colour of a leader, a follower rests** on the height of the service or on its row, or it is under a signal of its leader. -/
theorem rest_or_called (hC : Service.InOrder col x y Ξ) (ne : ∀ b l, Leads x b l → ∀ f, Foll n (x f).1 → col f ≠ col l) (hf : Foll n (x f).1) :
    (y f = x f ∧ ((x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f)) ∨ ∃ b l, Leads x b l ∧ Own b (x f).1 ∧ x l = signalFor col x b Ξ f := by
  rcases hC.1 with ⟨S, -⟩ | F
  · rcases (S.foll f hf).2 with h | ⟨-, -, -, b, l, h1, h2, h3, -⟩
    exacts [.inl h, .inr ⟨b, l, h1, h2, h3⟩]
  · left
    have x0 : gap col x Ξ f = 0 := by
      by_contra hn
      obtain ⟨b, l, hl, hc, -⟩ := F.back f hf hn
      exact ne b l hl f hf hc.2.1
    have y0 : gap col y Ξ f = 0 := by
      by_contra hn
      obtain ⟨b, l, hl, hc, -⟩ := F.out f hf hn
      exact ne b l hl f hf hc.2.1
    unfold gap at x0 y0
    exact ⟨Prod.ext (F.foll f hf).1 (by linarith), .inr (by linarith)⟩

/-- A leader at `(b, Ξ)` gives no signal. -/
theorem no_signal_home (h : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hl : x l = (b, Ξ)) (hf : Foll n (x f).1) (own : Own b (x f).1) : x l ≠ signalFor col x b Ξ f := fun hs => by
  have k := (SevenRowGroups.sig_point (Ξ := Ξ) h.n5 ho hb (h.onCol hf) own hf (rk_pos (mem_palette col f)) (rk_le _ _)).1
  have h1 : (signalFor col x b Ξ f).1 = b := by rw [← hs, hl]
  unfold signalFor at h1
  rw [h1, offs_base (SevenRowGroups.ne_zero h.n5 ho hb)] at k
  exact lt_irrefl _ k

/-- One place is the signal for one follower only. -/
theorem signal_one (h : Team x col e) (hb : Base n b) (hf : Foll n (x f).1) (of : Own b (x f).1) (hg : Foll n (x g).1) (og : Own b (x g).1) (h1 : x l = signalFor col x b Ξ f)
    (h2 : x l = signalFor col x b Ξ g) : f = g :=
  (h.signal_inj hb hf of hg og zero_le_one le_rfl (by rw [← h2, h1]; unfold onWay; ext <;> simp)).2

end static

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g h i j p : Fin w.1.n}
  {s t σ τ u v T T₁ N J : ℕ} {H B X Z β y : ℝ} {P : ℝ × ℝ}

/-! ## 2. `l'` outside for good -/

/-- **`l'` is outside, place and target; `j` rests at the height `y`, and `i` stays strictly above it or strictly below it.** -/
structure Gone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' y : ℝ) (l' i j : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1
  rest : (plc r α c t j).2 = y ∧ (tgt r α c t j).2 = y
  off : ((plc r α c t i).2 < y ∧ (tgt r α c t i).2 < y) ∨ (y < (plc r α c t i).2 ∧ y < (tgt r α c t i).2)

theorem Gone.no_home (G : Gone r α c b' y l' i j t) (D : Duo r α c e b b' l l') (hi : Fo r α c i) (hj : Fo r α c j) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  have h1 := hH.1 i (D.inner t hi)
  have h2 := hH.1 j (D.inner t hj)
  have h3 := G.rest.1
  rcases G.off with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

theorem Gone.blind (G : Gone r α c b' y l' i j t) (D : Duo r α c e b b' l l') : ¬ Snd w.1.col (plc r α c t) p := fun hS =>
  absurd G.out.1 (not_lt.2 (in_of_snd D hS).2)

/-- **`Gone` lasts.** -/
theorem Gone.next (G : Gone r α c b' y l' i j t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : Fo r α c i) (hj : Fo r α c j) : Gone r α c b' y l' i j (t + 1) := by
  have D := O.duo
  have mv : ∀ {j β}, plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) β → (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := fun h => by rw [h]; rfl
  have still : ∀ {f}, Fo r α c f → r.Looks t f → tgt r α c (t + 1) f = plc r α c t f := fun hf hl =>
    SevenLastInsideOld.out_still O ht (D.inner t hf) (D.look hl).2.2 (D.lead' t) G.out.1
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := G.out
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]
      refine ⟨?_, h2⟩
      show 0 < offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']; exact SevenGoodForever.lt_mix b0 b1 h1 h2
    · rw [e1]
      exact ⟨h1, (lt_min (by norm_num) h1).trans_le (D.bad_mono hl ⟨G.no_home D hi hj, G.blind D⟩).1⟩
  · obtain ⟨h1, h2⟩ := G.rest
    rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mv e1, h1, h2]; exact ⟨by ring, rfl⟩
    · rw [e1, still hj hl]; exact ⟨h1, h1⟩
  · rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mv e1]
      exact G.off.imp (fun h => ⟨SevenLastBadInside.mix_lt b0 b1 h.1 h.2, h.2⟩) fun h => ⟨SevenGoodForever.lt_mix b0 b1 h.1 h.2, h.2⟩
    · rw [e1, still hi hl]
      exact G.off.imp (fun h => ⟨h.1, h.1⟩) fun h => ⟨h.1, h.1⟩

/-- **From `Gone` the start is over in time.** -/
theorem Gone.ends (G : Gone r α c b' y l' i j s) (O : Opn r α c e b b' l l' T) (hi : Fo r α c i) (hj : Fo r α c j) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have run : ∀ t, s ≤ t → t ≤ T → Gone r α c b' y l' i j t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => G
    | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) hi hj
  exact SevenLastHomeAlone.blind_over (g := j) (y := y) (v := s) O hB hN hJ hj (fun τ a1 a2 => (run τ a1 a2).no_home O.duo hi hj) (fun τ a1 a2 _ => (run τ a1 a2).blind O.duo)
    (fun τ a1 a2 => (run τ a1 a2).rest) hE

/-! ## 3. `l'` at `(b', H)` with an old target outside -/

/-- **All but `l'` is in order**: `l'` is still at `(b', H)` with the old target `P`, and with the target `(b', H)` in its place the state would be in order for `H`; `j` is on its own row under `H`. -/
structure Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l' j : Fin w.1.n) (P : ℝ × ℝ) (t : ℕ) : Prop where
  place : plc r α c t l' = (b', H)
  aim : tgt r α c t l' = P
  team : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', H)) H
  level : (plc r α c t j).2 = rowOf w.1.col H j

/-- **While `l'` stays at `(b', H)`** its followers rest, and of two followers of the other half one rests, each on `H` or on its own row under `H`. -/
theorem Held.rests (S : Held r α c b' H e l' j P t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') :
    (∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → tgt r α c t f = plc r α c t f) ∧
      ∀ f f', InHalf r α c b f → InHalf r α c b f' → f ≠ f' → ∃ i, (i = f ∨ i = f') ∧ tgt r α c t i = plc r α c t i ∧ ((plc r α c t i).2 = H ∨ (plc r α c t i).2 = rowOf w.1.col H i) := by
  have tm := S.team
  have ne : ∀ β p, Leads (plc r α c t) β p → ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col p := fun β p hp f hf => by
    rw [lead_col D A hp]; exact A.2 f (D.inner 0 (inner_of tm hf))
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c t f).1 := fun hf => (D.inner t hf).foll
  have nl : ∀ {f}, Fo r α c f → f ≠ l' := fun hf => ne_of tm (fo hf) (D.lead' t)
  have own : ∀ {f β}, Fo r α c f → Own β (plc r α c 0 f).1 → Own β (plc r α c t f).1 := fun hf ho => by rw [← D.column t hf] at ho; exact ho
  have key : ∀ {f}, Fo r α c f → (tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f)) ∨
      (Own b (plc r α c t f).1 ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b H f) := fun {f} hf => by
    rcases rest_or_called S.order ne (fo hf) with h | ⟨β, p, hp, ho, hs⟩
    · rw [Function.update_of_ne (nl hf)] at h; exact .inl h
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨ho, hs⟩
      · exact absurd hs (no_signal_home tm D.even hp.1 S.place (fo hf) ho)
  refine ⟨fun f hf ho => ?_, fun f f' hf hf' ff => ?_⟩
  · rcases key hf with h | ⟨h, -⟩
    · exact h.1
    · exact absurd (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (fo hf)) h (own hf ho)) D.ne
  · rcases key hf.1 with h | ⟨h1, h2⟩
    · exact ⟨f, .inl rfl, h⟩
    rcases key hf'.1 with h | ⟨h3, h4⟩
    · exact ⟨f', .inr rfl, h⟩
    exact absurd (signal_one tm (D.lead t).1 (fo hf.1) h1 (fo hf'.1) h3 h2 h4) ff

/-- **One event**: `l'` stays at `(b', H)` and the rest stays in order, or `l'` goes outside beside two followers that rest at different heights. -/
theorem Held.next (S : Held r α c b' H e l' j P t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P0 : 0 < offs b' P.1) (hj : Fo r α c j) (oj : Own b' (plc r α c 0 j).1)
    (hg : InHalf r α c b g) (hh : InHalf r α c b h) (gh : g ≠ h) (cg : w.1.col g ≠ w.1.col j) (ch : w.1.col h ≠ w.1.col j) :
    Held r α c b' H e l' j P (t + 1) ∨ ∃ i, Fo r α c i ∧ Gone r α c b' (rowOf w.1.col H j) l' i j (t + 1) := by
  have tm := S.team
  have jl : j ≠ l' := ne_of tm (D.inner t hj).foll (D.lead' t)
  have tj := (S.rests D A).1 j hj oj
  by_cases hk : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hk
    obtain ⟨e0, e1, hT⟩ := D.look hi
    have il : i ≠ l' := by
      rintro rfl
      rw [S.aim, S.place] at e0
      rw [e0, offs_base D.b0'] at P0
      exact lt_irrefl _ P0
    have keep : ∀ k, k ≠ i → tgt r α c (t + 1) k = tgt r α c t k := fun k hk => by
      rcases D.one t k with ⟨β, -, -, -, h2⟩ | h'
      · exact h2
      · exact absurd (looks_same h'.1 hi) hk
    refine .inl ⟨by rw [e1]; exact S.place, by rw [keep l' il.symm]; exact S.aim, by rw [e1]; exact tm, ?_, by rw [e1]; exact S.level⟩
    have := look_order tm S.order hT (by rw [Function.update_of_ne il]; exact e0)
    rw [e1]
    convert this using 1
    funext k
    by_cases k1 : k = l'
    · subst k1; rw [Function.update_self, Function.update_of_ne il.symm, Function.update_self]
    · rw [Function.update_of_ne k1]
      by_cases k2 : k = i
      · subst k2; rw [Function.update_self]
      · rw [Function.update_of_ne k2, Function.update_of_ne k1, keep k k2]
  · push Not at hk
    have mv : ∀ k, ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c (t + 1) k = partWay (plc r α c t k) (tgt r α c t k) s ∧ tgt r α c (t + 1) k = tgt r α c t k := fun k =>
      (D.one t k).resolve_right fun h => hk k h.1
    choose a a0 a1 ep et using mv
    have rest : ∀ {k}, tgt r α c t k = plc r α c t k → plc r α c (t + 1) k = plc r α c t k ∧ tgt r α c (t + 1) k = plc r α c t k := fun {k} hk => by
      rw [ep k, et k, hk]; exact ⟨mix_self _ _, rfl⟩
    by_cases h0 : a l' = 0
    · left
      obtain ⟨st, so⟩ := Service.inOrder_stop tm S.order (s := a) fun k => ⟨a0 k, a1 k⟩
      have pl : plc r α c (t + 1) l' = (b', H) := by
        rw [ep l', h0, S.place]
        exact Prod.ext (by show b' + 0 * (_ - b') = b'; ring) (by show H + 0 * (_ - H) = H; ring)
      have eX : (fun k => partWay (plc r α c t k) (Function.update (tgt r α c t) l' (b', H) k) (a k)) = plc r α c (t + 1) := by
        funext k
        by_cases k1 : k = l'
        · subst k1; rw [Function.update_self, S.place, mix_self, pl]
        · rw [Function.update_of_ne k1, ← ep k]
      rw [eX] at st so
      exact ⟨pl, by rw [et l']; exact S.aim, st, by rw [show tgt r α c (t + 1) = tgt r α c t from funext et]; exact so, by rw [(rest tj).1]; exact S.level⟩
    · right
      obtain ⟨i, hi, ri, hy⟩ := (S.rests D A).2 g h hg hh gh
      have fi : Fo r α c i := by rcases hi with rfl | rfl; exacts [hg.1, hh.1]
      have ci : w.1.col i ≠ w.1.col j := by rcases hi with rfl | rfl; exacts [cg, ch]
      obtain ⟨r1, r2⟩ := rest ri
      obtain ⟨q1, q2⟩ := rest tj
      refine ⟨i, fi, ⟨?_, by rw [et l', S.aim]; exact P0⟩, by rw [q1, q2]; exact ⟨S.level, S.level⟩, ?_⟩
      · rw [ep l', S.aim, S.place]
        show 0 < offs b' (b' + a l' * (P.1 - b'))
        rw [offs_mix D.b0', offs_base D.b0', zero_add, sub_zero]
        exact mul_pos (lt_of_le_of_ne (a0 l') (Ne.symm h0)) P0
      · rw [r1, r2]
        have lj := rowOf_le w.1.col H j
        rcases hy with hy | hy
        · right; rw [hy]; constructor <;> linarith
        · rw [hy]
          unfold rowOf row
          rcases rank_ne ci with k | k
          · right; constructor <;> linarith
          · left; constructor <;> linarith

/-- The epochs of `Held.ends`. -/
def heldEpochs (J N : ℕ) : ℕ := 1 + (J + (N + 2 + 1) + 1)

/-- **An old target of `l'` outside ends the start**, if all but this target is in order. -/
theorem Held.ends (S : Held r α c b' H e l' j P s) (O : Opn r α c e b b' l l' T) (A : Apart r α c l l') (P0 : 0 < offs b' P.1) (hj : Fo r α c j) (oj : Own b' (plc r α c 0 j).1)
    (hg : InHalf r α c b g) (hh : InHalf r α c b h) (gh : g ≠ h) (cg : w.1.col g ≠ w.1.col j) (ch : w.1.col h ≠ w.1.col j) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (heldEpochs J N) s T) : False := by
  have D := O.duo
  unfold heldEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look D E l'
  have all : ∀ t, s ≤ t → Held r α c b' H e l' j P t ∨ ∃ τ i, s ≤ τ ∧ τ ≤ t ∧ Fo r α c i ∧ Gone r α c b' (rowOf w.1.col H j) l' i j τ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact .inl S
    | succ t ht ih =>
      rcases ih with h1 | ⟨τ, i, h1, h2, h3⟩
      · rcases h1.next D A P0 hj oj hg hh gh cg ch with h | ⟨i, h2, h3⟩
        · exact .inl h
        · exact .inr ⟨t + 1, i, by omega, le_rfl, h2, h3⟩
      · exact .inr ⟨τ, i, h1, by omega, h3⟩
  rcases all x x1 with h | ⟨τ, i, h1, h2, hi, G⟩
  · have := h.place
    rw [x3, S.aim] at this
    rw [this, offs_base D.b0'] at P0
    exact lt_irrefl _ P0
  · exact G.ends O hi hj hB hN hJ (epochs_earlier (by omega) hE)

/-! ## 4. The state `Regained` -/

/-- **The target of the follower `f` of the half of `l'` fits the service on `H`**: `f` rests, or it goes down to its row, not further, while `l'` is at the signal point for it. -/
def Fits (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (l' : Fin w.1.n) (t : ℕ) (f : Fin w.1.n) : Prop :=
  tgt r α c t f = plc r α c t f ∨
    (rowOf w.1.col H f ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2 ∧ plc r α c t l' = signalFor w.1.col (plc r α c t) b' H f)

/-- **The residual, a condition on one state**: `Regained`; no final phase is seen by `l`; `l'` is not outside, and the places are those of a service on `H`.  And an old target does not fit this service:
(F) that of a follower of the half of `l'`; or (I) that of `l'`, which is inside with its place or its target; or (C) that of `l'`, which is exactly at `(b', H)`, straight below or straight above `H`, while each follower of its half rests on `H` or on its
own row under `H`. -/
structure Stale (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  again : Regained r α c b b' l l' H t
  notFinal : ¬ SeesFinal r α c t l
  lead : offs b' (plc r α c t l').1 ≤ 0
  serve : Serve w.1.col (plc r α c t) (plc r α c t) H ∧ Ord w.1.col (plc r α c t) (plc r α c t) H
  why : (∃ f, Fo r α c f ∧ Own b' (plc r α c 0 f).1 ∧ ¬ Fits r α c b' H l' t f) ∨
    (tgt r α c t l' ≠ plc r α c t l' ∧ (offs b' (plc r α c t l').1 < 0 ∨ offs b' (tgt r α c t l').1 < 0)) ∨
    ((plc r α c t l' = (b', H) ∧ (tgt r α c t l').1 = b' ∧ ((tgt r α c t l').2 < H ∨ (H < (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ H + (palette w.1.col).card + 1 / 2))) ∧
      ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f))

/-- **At `Regained` the view of `l` is not final**, if `l'` is not outside: under a final view each follower is on its row under `Z`, and the follower with another colour than those on `H` is on its row under `H`. -/
theorem not_final (R : Regained r α c b b' l l' H t) (D : Duo r α c e b b' l l') (z' : offs b' (plc r α c t l').1 ≤ 0) : ¬ SeesFinal r α c t l := by
  rintro ⟨a, ha, X, hF⟩
  obtain ⟨⟨g, Z, K, S⟩, -, ⟨p1, -⟩, a', -, hI⟩ := R
  have z : offs b (plc r α c t l).1 ≤ 0 := by rw [p1, offs_base D.b0]
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨rfl, -, -, R'⟩ := S.final D K tm z z' (D.lead t) hF
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm (D.lead t) hI
  have pl' : plc r α c t l' = (b', H) := Prod.ext R'.1 (SevenLastHomeOutRest.serve_top tm (D.lead t) hI (D.lead' t) R'.1).1
  obtain ⟨m, hm, hc⟩ := K.low
  have hf := (D.inner t hm).foll
  have m0 : gap w.1.col (plc r α c t) X m = 0 := by
    by_contra hne
    obtain ⟨β, q, hq, hc', -, ho⟩ := SevenSeenInside.final_off hF (D.inner t hm) (ne_of tm hf (D.lead t)) fun h => hne (by rw [← SevenSeenOver.lev_gap, h, sub_self])
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have k := SevenSeenOver.lev_gap (col := w.1.col) (x := plc r α c t) (i := m) (Ξ := X)
      have k1 := (S.down m hm).1
      unfold gap at k
      rcases ho with ⟨-, ho⟩ | ⟨ho, -⟩
      · exact hc (K.half m ⟨hm, by rw [← D.column t hm]; exact ho⟩)
      · linarith
    · rw [ite_eq_right (fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (by rw [← h]; exact (D.lead' t).2)))] at hc'
      exact K.apart.2 m hm (hc'.symm.trans K.apart.1.symm)
  have m1 := K.below hm hc
  have lev := K.level.1
  have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  unfold gap at m0
  rcases (Sv.foll m hf).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, q, h1, h2, h3, -⟩
  · linarith
  · unfold rowOf row at h m0; linarith
  · rcases D.third h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact no_signal_home tm D.even h1.1 p1 hf h2 h3
    · exact no_signal_home tm D.even h1.1 pl' hf h2 h3

/-- **`Regained` with `l'` not outside is over in time, or it is `Stale`, at the same time.** -/
theorem regained_stale (R : Regained r α c b b' l l' H s) (z' : offs b' (plc r α c s l').1 ≤ 0) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (heldEpochs J N) s T) :
    Stale r α c b b' l l' H s := by
  have D := O.duo
  have nf := not_final R D z'
  obtain ⟨⟨g, Z, K, S⟩, -, ⟨p1, p2⟩, a, -, hI⟩ := id R
  have z : offs b (plc r α c s l).1 ≤ 0 := by rw [p1, offs_base D.b0]
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨Sv, Od⟩ := SevenSeenService.serve_of tm (D.lead s) hI
  refine ⟨R, nf, z', ⟨Sv, Od⟩, ?_⟩
  by_contra no
  obtain ⟨n1, no⟩ := not_or.1 no
  obtain ⟨n2, n3⟩ := not_or.1 no
  push Not at n1
  have fo : ∀ {f}, Fo r α c f → Foll w.1.n (plc r α c s f).1 := fun hf => (D.inner s hf).foll
  have back : ∀ {f}, Foll w.1.n (plc r α c s f).1 → Fo r α c f := fun hf => D.inner 0 (inner_of tm hf)
  have cells := fun j => ((D.stay s).2 j).2
  have line : ∀ {f}, Fo r α c f → (tgt r α c s f).1 = (plc r α c s f).1 := fun hf => by
    rw [Settle.inner_at D.n5 cells (Settle.same_inner D.n5 (D.cells s) cells (D.inner s hf)), Settle.inner_at D.n5 (D.cells s) (D.inner s hf)]
  have side : ∀ {f}, Fo r α c f → InHalf r α c b f ∨ Own b' (plc r α c 0 f).1 := fun {f} hf => by
    by_cases ho : Own b (plc r α c 0 f).1
    · exact .inl ⟨hf, ho⟩
    · exact .inr (by_contra fun h => D.ne (not_own_one (D.lead s).1 (D.lead' s).1 ho h))
  -- with any target of `l'` that is its place everything fits
  have key : ∀ y : Fin w.1.n → ℝ × ℝ, (∀ f, Fo r α c f → y f = tgt r α c s f) → y l = plc r α c s l → y l' = plc r α c s l' → Serve w.1.col (plc r α c s) y H ∧ Ord w.1.col (plc r α c s) y H := by
    intro y h1 h2 h3
    refine fits Sv Od (fun β p hp => ?_) fun f hf => ?_
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h2, h3]
    · have hf := back hf
      rw [h1 f hf]
      rcases side hf with h | h
      · obtain ⟨k1, k2⟩ := S.rest f h
        exact .inl (Prod.ext (line hf) (k2.trans k1.symm))
      · rcases n1 f hf h with k | ⟨k1, k2, k3⟩
        · exact .inl k
        · exact .inr ⟨line hf, k1, k2, b', l', D.lead' s, by rw [D.column s hf]; exact h, k3⟩
  by_cases he : tgt r α c s l' = plc r α c s l'
  · obtain ⟨S', O'⟩ := key _ (fun _ _ => rfl) (p2.trans p1.symm) he
    exact O.opn s (epochs_le hE) (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay s).framed, fun _ _ hp => tm.lead_near hp, H, .inl ⟨S', O'⟩, SevenSeenService.serve_notLow tm S'⟩))
  obtain ⟨i1, i2⟩ := not_or.1 fun h => n2 ⟨he, h⟩
  have i1 := not_lt.1 i1
  have i2 := not_lt.1 i2
  have hx : (plc r α c s l').1 = b' := offs_inj D.b0' ((le_antisymm z' i1).trans (offs_base D.b0').symm)
  have pl' : plc r α c s l' = (b', H) := Prod.ext hx (SevenLastHomeOutRest.serve_top tm (D.lead s) hI (D.lead' s) hx).1
  have own' : ∀ {f}, Fo r α c f → Own b' (plc r α c 0 f).1 → Own b' (plc r α c s f).1 := fun hf ho => by rw [D.column s hf]; exact ho
  have none : ∀ {f}, Fo r α c f → Own b' (plc r α c 0 f).1 → plc r α c s l' ≠ signalFor w.1.col (plc r α c s) b' H f := fun hf ho => no_signal_home tm D.even (D.lead' s).1 pl' (fo hf) (own' hf ho)
  have rest : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → tgt r α c s f = plc r α c s f ∧ ((plc r α c s f).2 = H ∨ (plc r α c s f).2 = rowOf w.1.col H f) := fun f hf ho => by
    refine ⟨(n1 f hf ho).resolve_right fun k => none hf ho k.2.2, ?_⟩
    rcases (Sv.foll f (fo hf)).2 with ⟨-, h⟩ | ⟨-, -, -, β, q, h1, h2, h3, -⟩
    · exact h
    · rcases D.third h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd h3 (no_signal_home tm D.even h1.1 p1 (fo hf) h2)
      · exact absurd h3 (none hf ho)
  rcases i2.lt_or_eq with i2 | i2
  swap
  · have ht : (tgt r α c s l').1 = b' := offs_inj D.b0' (i2.symm.trans (offs_base D.b0').symm)
    refine n3 ⟨⟨pl', ht, ?_⟩, rest⟩
    rcases lt_trichotomy (tgt r α c s l').2 H with h | h | h
    · exact .inl h
    · exact absurd (by rw [pl']; exact Prod.ext ht h) he
    · refine .inr ⟨h, ?_⟩
      have h1 := S.high'.2
      have h2 := K.level.1
      have h3 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
      linarith
  -- the target is outside
  obtain ⟨m, hm, hc⟩ := K.low
  have om : Own b' (plc r α c 0 m).1 := (side hm).resolve_left fun h => hc (K.half m h)
  have rm : (plc r α c s m).2 = rowOf w.1.col H m := (rest m hm om).2.resolve_left fun h => by linarith [(S.down m hm).1, K.below hm hc]
  have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead s).1 (D.lead' s).1 (D.lead s).2 (by rw [h]; exact (D.lead' s).2))
  obtain ⟨S', O'⟩ := key (Function.update (tgt r α c s) l' (b', H)) (fun f hf => Function.update_of_ne (ne_of tm (fo hf) (D.lead' s)) _ _)
    (by rw [Function.update_of_ne ll]; exact p2.trans p1.symm) (by rw [Function.update_self]; exact pl'.symm)
  obtain ⟨h, -, ⟨mh, ch⟩, -, d, -⟩ := id K.mid
  have gh : g ≠ h := fun h' => by rw [h'] at d; exact lt_irrefl _ d
  exact Held.ends (j := m) ⟨pl', rfl, tm, ⟨.inl ⟨S', O'⟩, SevenSeenService.serve_notLow tm S'⟩, rm⟩ O K.apart i2 hm om K.mg mh gh (Ne.symm hc) (by rw [ch]; exact Ne.symm hc) hB hN hJ hE

/-! ## 5. From a `Lift` to `Stale` -/

/-- The epochs of `aloft_or_stale`. -/
def riseEpochs (J N S : ℕ) : ℕ := aloftEpochs J N S + heldEpochs J N

/-- **From `Aloft` the start is over in time, or some state is `Stale`**, if `l'` is not on its way inside from a place outside. -/
theorem aloft_or_stale (S : Aloft r α c b b' l l' H Z s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (K : Stand r α c b l l' g H Z) (out : 0 < offs b' (plc r α c s l').1 → 0 < offs b' (tgt r α c s l').1)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (riseEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ Stale r α c b b' l l' H v := by
  have D := O.duo
  unfold riseEpochs at hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have T₁T := epochs_le E₂
  obtain ⟨v, v1, v2, R⟩ := S.ends (O.mono T₁T) n8 K hB hN hJ E₁
  have ex : ∃ v, s ≤ v ∧ Regained r α c b b' l l' H v := ⟨v, v1, R⟩
  have vT : Nat.find ex ≤ T₁ := (Nat.find_min' ex ⟨v1, R⟩).trans v2
  obtain ⟨u1, R⟩ := Nat.find_spec ex
  have mn : ∀ τ, s ≤ τ → τ < Nat.find ex → ¬ Regained r α c b b' l l' H τ := fun τ h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
  generalize Nat.find ex = u at vT u1 R mn
  have E₂ := epochs_earlier vT E₂
  -- up to `u`, `l'` does not come back from outside
  have all : ∀ t, s ≤ t → t ≤ u → 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => out
    | succ t ht ih =>
      intro h h0
      have h1 := ih (by omega)
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e2]
        by_contra h2
        have h3 : offs b' (plc r α c t l').1 ≤ 0 := not_lt.1 fun h => h2 (h1 h)
        rw [e1] at h0
        have h0 : 0 < offs b' ((plc r α c t l').1 + β * ((tgt r α c t l').1 - (plc r α c t l').1)) := h0
        rw [offs_mix D.b0'] at h0
        nlinarith [mul_nonneg b0 (sub_nonneg.2 (not_lt.1 h2)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h3)]
      · rw [e1] at h0
        have St := S.run (O.mono (show t ≤ T by omega)) K (fun τ a1 a2 => mn τ a1 (by omega)) t ht le_rfl
        exact (lt_min (by norm_num) h0).trans_le (D.bad_mono hl ⟨St.no_home D K, fun hS => absurd h0 (not_lt.2 (in_of_snd D hS).2)⟩).1
  rcases le_or_gt (offs b' (plc r α c u l').1) 0 with z | z
  · exact ⟨u, u1, vT.trans T₁T, regained_stale R z O hB hN hJ E₂⟩
  · exfalso
    obtain ⟨g, Z, K, S⟩ := R.state
    obtain ⟨m, hm, hc⟩ := K.low
    have G : Gone r α c b' H l' m g u := ⟨⟨z, all u u1 le_rfl z⟩, S.rest g K.mg, .inl ⟨by linarith [(S.down m hm).1, K.below hm hc], by linarith [(S.down m hm).2.1, K.below hm hc]⟩⟩
    unfold heldEpochs at E₂
    exact G.ends O hm K.mg.1 hB hN hJ (epochs_fewer E₂ (by omega))

/-- The epochs of `halfway_or_stale`. -/
def staleEpochs (J N S : ℕ) : ℕ := keptEpochs J N S + riseEpochs J N S

/-- **`Halfway` is over in time, or there is a `Lift` after it and a `Stale` after that**, on the same height. -/
theorem halfway_or_stale (S : Halfway r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (staleEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ u v, (s ≤ u ∧ u ≤ v ∧ v ≤ T) ∧ Lift r α c b b' l l' H u ∧ Stale r α c b b' l l' H v := by
  have D := O.duo
  unfold staleEpochs at hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have T₁T := epochs_le E₂
  obtain ⟨u₀, h1, h2, h3⟩ := halfway_or_lift S (O.mono T₁T) n8 hu hB hN hJ E₁
  have ex : ∃ u, s ≤ u ∧ Lift r α c b b' l l' H u := ⟨u₀, h1, h3⟩
  have uT : Nat.find ex ≤ T₁ := (Nat.find_min' ex ⟨h1, h3⟩).trans h2
  obtain ⟨u1, L⟩ := Nat.find_spec ex
  have mn : ∀ τ, s ≤ τ → τ < Nat.find ex → ¬ Lift r α c b b' l l' H τ := fun τ h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
  generalize Nat.find ex = u at uT u1 L mn
  have tm := SevenLastMono.team_in D (t := s) (by rw [S.home, offs_base D.b0]) (by rw [S.home', offs_base D.b0'])
  obtain ⟨g, g', K⟩ := crew_of D n8 tm (S.one D n8)
  obtain ⟨h, mh, gh, hc⟩ : ∃ h, InHalf r α c b h ∧ g ≠ h ∧ w.1.col h = w.1.col g := by
    rcases K.kind with ⟨-, h, -, ⟨m, hc⟩, -, d, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨h, m, fun h' => by rw [h'] at d; exact lt_irrefl _ d, hc⟩
    · exact ⟨g', K.mg', h1, h2⟩
  have all : ∀ t, s ≤ t → t ≤ u → Kept r α c b b' l l' g g' H t ∧ Past r α c b H g l t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨kept_of S.serv D hu S.home S.home' K, past_of S.serv D⟩
    | succ t ht ih =>
      intro h'
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨(h1.next O (by omega) K (mn t ht (by omega))).1, h2.next h1 O (by omega) K L.apart mh gh hc⟩
  obtain ⟨S₁, P⟩ := all u u1 le_rfl
  obtain ⟨g₁, Z, K₁, Q⟩ := aloft_of L S₁ P D n8 hu K
  obtain ⟨v, v1, v2, R⟩ := aloft_or_stale Q O n8 K₁ (fun h => absurd h (by rw [L.home', offs_base D.b0']; exact lt_irrefl _)) hB hN hJ (epochs_earlier uT E₂)
  exact ⟨u, v, ⟨u1, v1, v2⟩, L, R⟩

/-! ## 6. The residual of case B -/

/-- The epochs of `falsely_or_stale`. -/
def dropStaleEpochs (J N S : ℕ) : ℕ := SevenLastHomeOutFalse.falseEpochs J N + staleEpochs J N S

/-- **`Falsely` up to `T₁`: over in time, or a false start at `τ`, `Halfway` at `x`, `Lift` at `u` and `Stale` at `v`**, in this order and on one height; and the half of `l` is not mixed. -/
theorem falsely_or_stale (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : SevenLastHomeOutBack.Falsely r α c b b' l l' σ T₁) (hE : r.EpochsBetween (dropStaleEpochs J N (SevenStartEnds.size δ w.1)) σ T) :
    ¬ Mixed r α c b ∧ ∃ H τ x u v, (σ ≤ τ ∧ τ ≤ x ∧ x ≤ u ∧ u ≤ v ∧ v ≤ T) ∧ FalseStart r α c b b' l l' H τ ∧ Halfway r α c b b' l l' H x ∧ Lift r α c b b' l l' H u ∧
      Stale r α c b b' l l' H v := by
  obtain ⟨H, h1, hu, -⟩ := h
  unfold dropStaleEpochs at hE
  refine ⟨fun hM => SevenLastHomeOutFalse.mixed_ends O n8 hM hB hN hJ h1 (epochs_fewer hE (by omega)), ?_⟩
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ hE
  obtain ⟨τ, x, ⟨a1, a2, a3⟩, F, S⟩ := SevenLastHomeOutFalse.drop_or_halfway (O.mono (epochs_le E₂)) n8 hu hB hN hJ h1 E₁
  obtain ⟨u, v, ⟨b1, b2, b3⟩, L, R⟩ := halfway_or_stale S O n8 hu hB hN hJ (epochs_earlier a3 E₂)
  exact ⟨H, τ, x, u, v, ⟨a1, a2, b1, b2, b3⟩, F, S, L, R⟩

/-- **What is left of `OutRegained`**: the same with `Stale` in place of `Regained`. -/
structure OutStale (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  called : OutCalled r α c b b' l l' X t T
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, SevenLastHomeOutBack.Called r α c b b' l l' H σ) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      ¬ Mixed r α c b ∧ ∃ H τ x v, (u < τ ∧ τ ≤ x ∧ x ≤ v ∧ v ≤ σ) ∧ FalseStart r α c b b' l l' H τ ∧ Halfway r α c b b' l l' H x ∧ Lift r α c b b' l l' H v ∧ Stale r α c b b' l l' H σ)

/-- **`OutStale` implies `OutRegained`**, at the same times. -/
theorem OutStale.outRegained (h : OutStale r α c b b' l l' X t T) : OutRegained r α c b b' l l' X t T := by
  obtain ⟨h0, u, σ, hh, hu, h4 | ⟨hM, H, τ, x, v, hv, F, S, L, R⟩⟩ := h
  · exact ⟨h0, u, σ, hh, hu, .inl h4⟩
  · exact ⟨h0, u, σ, hh, hu, .inr ⟨hM, H, τ, x, v, hv, F, S, L, R.again⟩⟩

/-- `OutCalled` up to `T₁`, and some more epochs: over in time or `OutStale`. -/
theorem stale_of_called (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : OutCalled r α c b b' l l' X t T₁) (hE : r.EpochsBetween (dropStaleEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : OutStale r α c b b' l l' X t T := by
  have TT := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, hu, h4 | h4⟩ := h.back
  · exact ⟨⟨h.old, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inl h4⟩, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inl h4⟩
  · obtain ⟨hM, H, τ, x, v, y, ⟨v1, v2, v3, v4, v5⟩, F, S, L, R⟩ := falsely_or_stale O n8 hB hN hJ h4 (epochs_earlier h3 hE)
    obtain ⟨H₀, a1, a2, τ₀, a3, a4, a5⟩ := h4
    exact ⟨⟨h.old, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inr ⟨H₀, a1, a2, τ₀, a3, a4.trans TT, a5⟩⟩, u, y, ⟨h1, by omega, v5⟩, hu, .inr ⟨hM, H, τ, x, v, ⟨by omega, v2, v3, v4⟩, F, S, L, R⟩⟩

/-- The epochs of `over_or_outStale`. -/
def allStaleEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutBack.lateEpochs n κ ρ B J N S + dropStaleEpochs J N S

/-- **`OutLeft` at the first last step is over in time or `OutStale`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outStale (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (allStaleEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutStale r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  unfold allStaleEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_outCalled D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (stale_of_called ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hB hN hJ h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutStale`, or `InLess` as it is. -/
def HomeStale (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutStale r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- `HomeStale` implies `HomeRegained`, the residual of `SevenLastHomeOutLift.lean`. -/
theorem HomeStale.homeRegained (h : HomeStale r α c b b' l l' t T) : HomeRegained r α c b b' l l' t T :=
  let ⟨X, R, h⟩ := h
  ⟨X, R, h.imp_left OutStale.outRegained⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeStale` for one of the leaders. -/
theorem over_or_homeStale (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (allStaleEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeStale r α c b b' l l' t T ∨ HomeStale r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold allStaleEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_homeCalled D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, .inl (stale_of_called O n8 hB hN hJ h hE₂)⟩)
  · exact .inr (.inl ⟨X, R, .inr h⟩)
  · exact .inr (.inr ⟨X, R, .inl (stale_of_called O.symm n8 hB.symm hN hJ h hE₂)⟩)
  · exact .inr (.inr ⟨X, R, .inr h⟩)

end time
end SevenLastHomeOutRegained
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
