module

public import MobilityMatters.Survey.Separation.Async.SevenOddPair

/-!
# Seventh revision, seven robots, two colours: the first low target after an `Entry`

`SevenOddPair.pair_signal` ends a run after a signal for a follower `f`, or `f` is served, under four hypotheses that nobody has derived from an `Entry`: `Outer`, `Whole`, `Others` and `Team`.  This file says which of them hold.

**The right moment is the first low target after the `Entry`, not the first signal after the state `Held`** (`CrewFirst`: up to `t` all targets of followers are at most `1/10` lower than the row of the entry, and at `t` `f` gets a lower one).

**Results.**

* `crew_first_facts`: at the first low target **`Others` (but for the targets) and `Outer` hold**, for every `f` with a partner of its colour.  All other followers are on the level of the signal, and `f` is next to the middle column.
* `crew_team`: `Team` is a condition on the colours only.  It holds for every follower if every colour of a follower occurs at three followers.
* `crew_first`: `pair_signal` at the first low target, with `Team` and a condition weaker than `Whole`: another follower rests, or `f` gets the target of the signal nearly in full, or the other targets are less than `263/5000` below the level.
* `crew_rest`: if another follower rests, neither `Team` nor `Whole` is needed, and five epochs are enough.
* `crew_others_fails`: **`Others` does not hold at a later signal.**  In an admitted run after an `Entry`, at the first signal for robot `4`, which comes after the state `Held`, robot `2` is on its row with a target about one unit lower.  The start is not over.
* `crew_whole_fails`: **`Whole` does not follow from an `Entry`**, not even at the first low target, and neither does the weaker condition of `crew_first`.  The start is not over.
* `crew_team_fails`: **`Team` does not follow from an `Entry`**, and with a follower `Alone` a target above the level can occur at a signal, so `Others` fails too.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper; rule W is ours.
The statements, the states, the runs and the numbers here are ours and are not in the paper.

## Why

*At the first low target.*  By `SevenOddCalm.first_low` and `SevenOddWait.first_signal` `f` obeys a signal under a level `v`, and all others are good for `v`.  The leader is at most `1/10` above the row of the entry and at most `1/3` under `v`, so the row of a follower
for `v` is more than `1/10` under the row of the entry.  Nobody is that low yet, so all others are on `v`.  Then only the nearest follower can be called (`SevenOddCalm.near_called`): `f` is in a column `±1`, and `Outer`, which speaks of the columns `±3`, says nothing.
A follower with a partner does not rise (`SevenOddCalm.falls`), so with `Team` all other targets are between `v` and `1/10` under the row of the entry.

*The two runs.*  They have a common start, that of `SevenOddEntry` (steps 1 to 3 there; colours `hue`, numbers `C`, `D`, `Z`, `W` from there).  The leader rests on the signal point of robot `2` for the wrong rank `2` under `0`; the others are on `0` with targets
`Z` and `W`, and robot `2` *Looks*.

* `crew_whole_fails`: robot `2` is stopped at `-1`.
* `crew_others_fails`: robot `2` gets the full target `-5/2`.  The level falls to `Z`, the leader has a sound view while robot `2` passes its row under `Z`, goes home and calls robot `4` for its right rank under `Z`.  Robot `4` *Looks* while robot `2` is still under way.

In the second run the first low target is that of robot `2`, at an earlier time `u`, in full.  By hand: `crew_first` applies at `u`, so the later signal for robot `4` needs no theorem of its own.

## Status

`Run`: `0 < δ`, admitted run, `n = 7`, two colours or more, `palette` of size `2`, an `Entry` at `s`, `l` leads the middle column at `s`.  `Team` (`SevenOddUnder.UnderTeam`): `n = 7`, `palette` of size `2`, `f ≠ l`, every colour of a follower has two followers besides `f`, whichever other one is left out.
`First` (`CrewFirst`): `s ≤ t`, `f ≠ l`, all targets of followers from `s` to `t` are at most `1/10` under the row of the entry, and the target of `f` at `t + 1` is lower.  `Open`: the start is not `Over` from `s` to `t`.  `Partner`: `f` is not `Alone`.
`Whole`: the new target of `f` is at most `1/10` above the row of the signal.  `Close`: for some `B` all other followers have targets not under `B` and places less than `263/5000` above `B`.  `Others` and `Outer` are as in `SevenOddBand`.

| statement | status | hypotheses |
|---|---|---|
| `crew_team` | PROVED | `n = 7`, `palette` of size `2`, every follower has two other followers of its colour, `f ≠ l` |
| `crew_alone` | PROVED | `Team`, a follower |
| `crew_first_ex` | PROVED | `n = 7`, an `Entry` at `s`, `l` leads, a follower with a target more than `1/10` under the row of the entry at some `T ≥ s` |
| `CrewFirst.places` | PROVED | `Run` (without the size of `palette`), `First`, a follower |
| `crew_first_facts` (`Others` but for the targets, and `Outer`) | PROVED | `Run`, `Partner`, `First`, `Open` |
| `crew_rest` | PROVED | `Run`, `Partner`, `First`, `Open`, another follower rests at `t`, five epochs from `t`; **alternative in the conclusion**: `RisingServed` under a level not above the row of the entry |
| `crew_whole` | PROVED | `Run`, `Team`, `First`, `Open`, `Whole`, `522 * epochs` from `t + 1`; the same alternative |
| `crew_aim` | PROVED | `Run`, `Team`, `First`, `Open`, `Close`; the conclusion is the state `BandAim` at `t + 1` |
| `crew_close` | PROVED | `Run`, `Team`, `First`, `Open`, `Close`, `522 * epochs` from `t + 1`; the same alternative |
| `crew_first` | PROVED | `Run`, `Team`, `First`, `Open`, and one of: another follower rests, `Whole`, `Close`; `522 * epochs` from `t + 1`; the same alternative |
| `crew_open` | PROVED | `Fix`, two pending followers of ranks `k + 1` and `k`, the first less than `1/2` lower than the second or higher, the target of the leader nearer than `2/5` |
| `crew_falls`, `crew_goes`, `crew_down`, `crew_level`, `crew_out`, `crew_called` and the other lemmas on the runs | PROVED | the colours `hue`; the bounds in the statements |
| `crew_others_fails`: "`Others` holds at the first signal for robot `4`, after `Held`" is **REFUTED** | PROVED | `n = 7`, the colours `hue`, spacing `1`, `0 < δ ≤ 1/100` |
| `crew_whole_fails`: "`Whole` holds at the first low target after an `Entry`" is **REFUTED**, and so is "a follower rests, or `Whole`, or `Close`" | PROVED | the same |
| `crew_team_fails`: "`Team` holds after an `Entry`" is **REFUTED** | PROVED | `n = 7`, the colours `tint`, spacing `1`, `0 < δ ≤ 1/100` |
| the end of the run after a first low target with none of the three conditions of `crew_first` | OPEN | |
| the end of the run without `Team` if no other follower rests; `f` `Alone` | OPEN, not attempted | |
| the way on after `RisingServed`; `SevenOddLeft.LooseTwo` for `n = 7` | OPEN, not attempted | |

**What this does not say.**  `crew_first` does not say that a first low target occurs, nor how long a run without one can be.  `crew_others_fails` does not say that nobody has been called before `Held`; it shows that robot `2` got a low target before `t`.
`crew_whole_fails` refutes a hypothesis, not a bound on the epochs: we do not know how its run goes on.  The two runs are proved step by step.  **No search was run for this file.**

## Open

1. `f` is stopped between its place and the row of the signal while all others are pending and one target is `263/5000` or more under the level.  By hand, the state to fear: a follower of the rank `1` is called for the rank `2` and stopped exactly on its row for a lower level
   of the band; then it is served there although it has paid for a fall, and `SevenOddBand.BandOff` does not allow this.
2. `Outer` at later signals, `N = 5` and `v - B` from `159/2500` to `1/10`.  At the first low target it is not needed.
3. After `RisingServed`: the conclusion of `pair_signal` does not say what the other followers do, and by `crew_others_fails` one of them can be under way below its row.  So the next signal needs the state of `SevenOddBand` at that time, not only `RisingServed`.
4. A bound on the epochs without a low target, and `LooseTwo` for `n = 7`.

Import closure: 154 files of `MobilityMatters`, this one included.
-/

@[expose] public section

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

namespace SevenOddCrew

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv)
open SevenSpanMid (rr row_eq rr_one Gd Mv)
open SevenMixed (Turn Snd)
open SevenOddHeld (Fix Dn event look_turn)
open SevenOddCalm (Alone Inv)
open SevenOddRising
open SevenOddUnder
open SevenOddBand

/-! ## The team -/

section team

variable {n m : ℕ} {col : Fin n → Fin m} {l f : Fin n}

/-- **`Team` from the colours**: seven robots, two colours, and every colour of a follower occurs at three followers.  Then `Team` holds for every follower. -/
theorem crew_team (h7 : n = 7) (hκ : (palette col).card = 2)
    (h : ∀ j, j ≠ l → ∃ p q, p ≠ l ∧ q ≠ l ∧ p ≠ j ∧ q ≠ j ∧ p ≠ q ∧ col p = col j ∧ col q = col j) (hf : f ≠ l) : UnderTeam col l f := by
  refine ⟨h7, hκ, hf, fun i j hj => ?_⟩
  obtain ⟨p, q, p1, q1, p2, q2, pq, p3, q3⟩ := h j hj
  by_cases a : j = f ∨ j = i
  · by_cases b : p = f ∨ p = i
    · refine ⟨q, q1, fun e => ?_, fun e => ?_, q3⟩
      · rcases a with a | a <;> rcases b with b | b
        · exact p2 (b.trans a.symm)
        · exact q2 (e.trans a.symm)
        · exact pq (b.trans e.symm)
        · exact p2 (b.trans a.symm)
      · rcases a with a | a <;> rcases b with b | b
        · exact p2 (b.trans a.symm)
        · exact pq (b.trans e.symm)
        · exact q2 (e.trans a.symm)
        · exact p2 (b.trans a.symm)
    · exact ⟨p, p1, fun e => b (.inl e), fun e => b (.inr e), p3⟩
  · exact ⟨j, hj, fun e => a (.inl e), fun e => a (.inr e), rfl⟩

/-- With `Team` no follower is alone with its colour. -/
theorem crew_alone (Q : UnderTeam col l f) {g : Fin n} (hg : g ≠ l) : ¬ Alone col l g := fun h => by
  obtain ⟨p, p1, -, p2, p3⟩ := Q.many g g hg
  exact h p p1 p2 p3

end team

section runs

open SevenOddEnter (Entry Soon)
open SevenOddPrice (entry_fix)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c B v : ℝ} {l f g i j a : Fin w.1.n} {k s t u T : ℕ}

/-! ## The first low target -/

/-- **The first low target.**  Up to the time `t` every target of a follower is at most `1/10` lower than the row of the entry, and at `t` the follower `f` gets a lower one. -/
structure CrewFirst (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l f : Fin w.1.n) (s t : ℕ) : Prop where
  st : s ≤ t
  fl : f ≠ l
  hi : ∀ u, s ≤ u → u ≤ t → ∀ j, j ≠ l → (plc r α c s j).2 - 1 / 10 ≤ (tgt r α c u j).2
  lo : (tgt r α c (t + 1) f).2 < (plc r α c s f).2 - 1 / 10

/-- **If a follower ever has a low target after an `Entry`, there is a first one.** -/
theorem crew_first_ex (h7 : w.1.n = 7) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (sT : s ≤ T) (hj : j ≠ l)
    (h : (tgt r α c T j).2 < (plc r α c s j).2 - 1 / 10) : ∃ f t, t < T ∧ CrewFirst r α c l f s t := by
  have hx : ∃ t, s ≤ t ∧ ∃ j, j ≠ l ∧ (tgt r α c t j).2 < (plc r α c s j).2 - 1 / 10 := ⟨T, sT, j, hj, h⟩
  obtain ⟨h1, f, h3, h4⟩ := Nat.find_spec hx
  have h5 : Nat.find hx ≤ T := Nat.find_min' hx ⟨sT, j, hj, h⟩
  have h6 : ∀ u, u < Nat.find hx → ¬ (s ≤ u ∧ ∃ j, j ≠ l ∧ (tgt r α c u j).2 < (plc r α c s j).2 - 1 / 10) := fun u hu => Nat.find_min hx hu
  generalize Nat.find hx = m at h1 h4 h5 h6
  have hne : m ≠ s := by
    rintro rfl
    have := ((SevenOddEnter.entry_shape (by rw [h7]; decide) (by omega) hE.framed hE.row hl).2.1 f h3).1
    have e : tgt r α c m f = plc r α c m f := by unfold tgt plc shape; rw [this]
    rw [e] at h4; linarith
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  refine ⟨f, t, by omega, by omega, h3, fun u u1 u2 j hj => ?_, h4⟩
  by_contra hno
  exact h6 u (by omega) ⟨u1, j, hj, not_le.1 hno⟩

/-- Up to then the places of the followers are high too. -/
theorem CrewFirst.places (K : CrewFirst r α c l f s t) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hj : j ≠ l) : ∀ u, s ≤ u → u ≤ t → (plc r α c s j).2 - 1 / 10 ≤ (plc r α c u j).2 := by
  obtain ⟨e, C⟩ := entry_fix hr (by rw [h7]; decide) (by omega) h2 hE hl
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => intro _; linarith
  | succ u hu ih =>
    intro h
    rcases event hδ hr (by omega) h2 (C u hu).1 with ⟨-, hm⟩ | ⟨-, -, h3, -⟩
    · exact hm.ge (ih (by omega)) (K.hi u hu (by omega) j hj)
    · rw [h3]; exact ih (by omega)

/-- **At the first low target `Others` and `Outer` hold.**  After an `Entry`, while the start is not over, let `f` with a partner of its colour get the first low target.  Then `f` obeys a signal for a rank `k` under a level `v` in the band of rule W, **all
other followers are on `v`**, and `f` is next to the middle column. -/
theorem crew_first_facts (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (ha : ¬ Alone w.1.col l f) (K : CrewFirst r α c l f s t) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u) :
    r.Looks t f ∧ ∃ v k, 1 ≤ k ∧ k ≤ 2 ∧ plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k ∧ (∀ j, j ≠ l → j ≠ f → (plc r α c t j).2 = v) ∧
      (plc r α c t f).2 ≤ v ∧ (plc r α c s f).2 - 1 / 10 ≤ v ∧ v ≤ (plc r α c s f).2 ∧ |(plc r α c t f).1| = 1 ∧ v - k - 1 / 2 ≤ (tgt r α c (t + 1) f).2 := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  have hf := K.fl
  have st := K.st
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  have F := (C t st).2
  have pl := fun j hj => K.places (j := j) hδ hr h7 h2 hE hl hj
  have hB : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10 := fun u u1 u2 => by linarith [pl f hf u u1 u2]
  have es : ∀ j, (plc r α c s j).2 = (plc r α c s f).2 := fun j => by
    show (r.posAt s j 1 - 0) / α = (r.posAt s f 1 - 0) / α
    rw [(SevenOddEnter.entry_shape ho hn hE.framed hE.row hl).1 j f]
  have hL : r.Looks t f := by
    refine SevenMixed.looks_of_change hr fun h => ?_
    have e1 : tgt r α c (t + 1) f = tgt r α c t f := by unfold tgt shape; rw [h]
    have := K.lo
    rw [e1] at this
    linarith [K.hi t st le_rfl f hf]
  have I := SevenOddCalm.inv_run hδ hr h7 h2 hκ hE hl hf st fun u u1 u2 => hB u u1 u2.le
  obtain ⟨L₀, k₀, a1, a2, a3, -, -, -, -⟩ := SevenOddWait.first_signal hδ hr h7 h2 hκ hE hl hf ha st hB hO hL K.lo
  rcases SevenOddCalm.first_low hδ hr h7 h2 hκ hE hl hf ha st hB hL K.lo with ⟨b1, -, -⟩ | ⟨v, k, k1, k2, hs, hG, h3, h4⟩
  · have := (F.facts hf a1 (by rw [hκ]; exact a2) a3).2.2.2.2
    linarith
  obtain ⟨-, c2, c3, c4, -⟩ := F.facts hf k1 (by rw [hκ]; exact k2) hs
  have hlev : ∀ j, j ≠ l → j ≠ f → (plc r α c t j).2 = v := fun j j1 j2 => by
    rcases hG j j1 j2 with h | h
    · exact h
    · exfalso
      rw [row_eq] at h
      have := pl j j1 t st le_rfl
      rw [es j] at this
      linarith [I.lead.1, rr_one w.1.col j]
  obtain ⟨p, p1, p2, -⟩ : ∃ p, p ≠ l ∧ p ≠ f ∧ w.1.col p = w.1.col f := by
    by_contra h
    exact ha fun j j1 j2 j3 => h ⟨j, j1, j2, j3⟩
  have vR : v ≤ (plc r α c s f).2 := by rw [← hlev p p1 p2]; exact (I.top p p1).1
  have Rv : (plc r α c s f).2 - 1 / 10 ≤ v := by rw [← hlev p p1 p2, ← es p]; exact pl p p1 t st le_rfl
  refine ⟨hL, v, k, k1, k2, hs, hlev, h4, Rv, vR, ?_, by unfold row at h3; linarith⟩
  have hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h => by
    have := SevenOddWait.wait_high hδ hr h7 h2 hκ hE hl hf st hB hO h
    linarith
  obtain ⟨hy, S, σ, β, s', -, hQ, hs', b0, b1, hz, -⟩ := look_turn hδ hr hn h2 (C t st).1 hL
  rcases SevenOddCalm.gate_look F hf hW ⟨S, σ, β, s', hQ, hs', b0, b1, hz⟩ with h | ⟨S, hS, hd⟩
  · have := K.lo
    rw [h] at this
    linarith [pl f hf t st le_rfl]
  · exact SevenOddCalm.near_called F h7 hf c4 k1 (by rw [hκ]; exact k2) hs hlev hS hd

/-! ## The run after the first low target -/

/-- **One other follower rests**: `Team` and `Whole` are not needed.  Within five epochs the start is over or all robots rest, or `f` is served under the same level. -/
theorem crew_rest (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (ha : ¬ Alone w.1.col l f) (K : CrewFirst r α c l f s t) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u)
    (al : a ≠ l) (af : a ≠ f) (hra : tgt r α c t a = plc r α c t a) (hT : r.EpochsBetween 5 t T) :
    (∃ Y, Soon r α c Y t T) ∨ ∃ Λ t', Λ ≤ (plc r α c s f).2 ∧ t ≤ t' ∧ t' ≤ T ∧ RisingServedAt r α c Λ l f t' := by
  obtain ⟨hL, v, k, k1, k2, hs, hlev, hx, -, vR, -, -⟩ := crew_first_facts hδ hr h7 h2 hκ hE hl ha K hO
  have hB : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10 := fun u u1 u2 => by linarith [K.places hδ hr h7 h2 hE hl K.fl u u1 u2]
  obtain ⟨p, p1, p2, p3⟩ : ∃ p, p ≠ l ∧ p ≠ f ∧ w.1.col p = w.1.col f := by
    by_contra h
    exact ha fun j j1 j2 j3 => h ⟨j, j1, j2, j3⟩
  rcases rising_signal hδ hr h7 h2 hκ hE hl K.fl ha K.st hB hO hL k1 k2 hs (fun j j1 j2 => .inl (hlev j j1 j2)) hx al af hra (hlev a al af)
    (.inr (.inr ⟨p, p1, fun h => h f K.fl p2.symm p3.symm, hlev p p1 p2⟩)) hT with h | ⟨-, t', h1, h3, h4, -⟩
  · exact .inl ⟨_, h⟩
  · exact .inr ⟨v, t', vR, h1, h3, h4⟩

/-- **`f` gets the target of the signal, or nearly so** (`Whole`): `Others` and `Outer` of `SevenOddPair.pair_signal` are not needed. -/
theorem crew_whole (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l)
    (Q : UnderTeam w.1.col l f) (K : CrewFirst r α c l f s t) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u)
    (hw : ∀ v k, 1 ≤ k → k ≤ 2 → plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k → (tgt r α c (t + 1) f).2 ≤ v - k - 2 / 5)
    (hT : r.EpochsBetween (522 * epochs δ w.1) (t + 1) T) :
    (∃ Y, Soon r α c Y (t + 1) T) ∨ ∃ Λ t', Λ ≤ (plc r α c s f).2 ∧ t + 1 ≤ t' ∧ t' ≤ T ∧ RisingServedAt r α c Λ l f t' := by
  obtain ⟨hL, v, k, k1, k2, hs, hlev, hx, Rv, vR, x1, -⟩ := crew_first_facts hδ hr Q.h7 h2 Q.hκ hE hl (crew_alone Q Q.fl) K hO
  have ho : Odd w.1.n := by rw [Q.h7]; decide
  have hn : 5 ≤ w.1.n := by have := Q.h7; omega
  have es : ∀ j, (plc r α c s j).2 = (plc r α c s f).2 := fun j => by
    show (r.posAt s j 1 - 0) / α = (r.posAt s f 1 - 0) / α
    rw [(SevenOddEnter.entry_shape ho hn hE.framed hE.row hl).1 j f]
  have pl := fun j hj => K.places (j := j) hδ hr Q.h7 h2 hE hl hj
  obtain ⟨g, g1, g2, -⟩ := Q.other l l l
  have hot : ∀ j, j ≠ l → j ≠ f → ((plc r α c t j).2 = v ∧ (plc r α c s f).2 - 1 / 10 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ v) ∨ Dn w.1.col (plc r α c t) (tgt r α c t) v j := fun j j1 j2 => by
    refine .inl ⟨hlev j j1 j2, by rw [← es j]; exact K.hi t K.st le_rfl j j1, ?_⟩
    rw [← hlev j j1 j2]
    exact (SevenOddCalm.falls hδ hr Q.h7 h2 Q.hκ hE hl j1 (crew_alone Q j1) K.st fun u u1 u2 => by linarith [pl j j1 u u1 u2.le]).2
  have hd : (∃ j, j ≠ l ∧ j ≠ f ∧ Dn w.1.col (plc r α c t) (tgt r α c t) v j) → (plc r α c t l).2 ≤ (tgt r α c t l).2 := fun ⟨j, j1, j2, h⟩ => by
    have h3 := h.2
    rw [row_eq, hlev j j1 j2] at h3
    linarith [rr_one w.1.col j]
  rcases SevenOddPair.pair_signal hδ hr h2 hE hl Q K.st (fun u u1 u2 => by linarith [pl f Q.fl u u1 u2]) hO hL k1 k2 hs hx Rv hot (.inr ⟨g, g1, g2, hlev g g1 g2⟩) hd (by linarith)
    (fun h => by rw [x1] at h; norm_num at h) (hw v k k1 k2 hs) hT with h | ⟨Λ, t', h1, h3⟩
  · exact .inl h
  · exact .inr ⟨Λ, t', h1.trans vR, h3⟩

/-- **The state after the first low target if the others have targets near their level**, with any target of `f`. -/
theorem crew_aim (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l)
    (Q : UnderTeam w.1.col l f) (K : CrewFirst r α c l f s t) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u)
    (hc : ∀ j, j ≠ l → j ≠ f → B ≤ (tgt r α c t j).2 ∧ (plc r α c t j).2 < B + 263 / 5000) :
    ∃ v k, v ≤ (plc r α c s f).2 ∧ BandAimAt r α c k B v l f f f (t + 1) := by
  have ho : Odd w.1.n := by rw [Q.h7]; decide
  have hn : 5 ≤ w.1.n := by have := Q.h7; omega
  have h7 := Q.h7
  have hκ := Q.hκ
  have hf := Q.fl
  have ha := crew_alone Q hf
  have st := K.st
  obtain ⟨hL, v, k, k1, k2, hs, hlev, hx, Rv, vR, x1, hz2⟩ := crew_first_facts hδ hr h7 h2 hκ hE hl ha K hO
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  have F := (C t st).2
  have pl := fun j hj => K.places (j := j) hδ hr h7 h2 hE hl hj
  have hN : ∀ j, j ≠ l → ∀ u, s ≤ u → u ≤ t → (plc r α c s j).2 ≤ (plc r α c u j).2 + 1 / 10 := fun j hj u u1 u2 => by linarith [pl j hj u u1 u2]
  have P := SevenOddWait.pre_run hδ hr h7 h2 hκ hE hl hf st (fun u u1 u2 => hN f hf u u1 u2.le) fun u u1 u2 =>
    SevenOddWait.wait_high hδ hr h7 h2 hκ hE hl hf u1 (fun u' a1 a2 => hN f hf u' a1 (by omega)) fun u' a1 a2 => hO u' a1 (by omega)
  have hK : ((palette w.1.col).card : ℝ) = 2 := by rw [hκ]; norm_num
  obtain ⟨c1, c2, c3, c4, c5⟩ := F.facts hf k1 (by rw [hκ]; exact k2) hs
  have kr : (k : ℝ) ≤ 2 := by exact_mod_cast k2
  have k1r : (1 : ℝ) ≤ k := by exact_mod_cast k1
  obtain ⟨g, g1, g2, -⟩ := Q.other l l l
  have gv := hlev g g1 g2
  have hBv : B ≤ v ∧ v < B + 263 / 5000 := by
    obtain ⟨b1, b2⟩ := hc g g1 g2
    have := (SevenOddCalm.falls hδ hr h7 h2 hκ hE hl g1 (crew_alone Q g1) st fun u u1 u2 => hN g g1 u u1 u2.le).2
    rw [gv] at b2 this
    exact ⟨b1.trans this, b2⟩
  -- the leader rests or goes outwards and not up
  obtain ⟨hO1, hO2⟩ : Out (plc r α c t l) (tgt r α c t l) (fun _ : Fin w.1.n => False) (plc r α c t) ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2 := by
    rcases (SevenOddPended.road_run hδ hr h7 h2 hκ hE hl hf ha g1 (crew_alone Q g1) st (fun u u1 u2 => hN f hf u u1 u2.le) fun u u1 u2 => hN g g1 u u1 u2.le).signal F hf k1
      (by rw [hκ]; exact k2) (by rw [gv]; exact hs) (by rw [gv]; linarith [hN f hf t st le_rfl]) with h | h
    · rw [h]; exact ⟨Out.self c4, le_rfl⟩
    · exact h
  -- the *Look* of `f`
  have rf := (look_turn hδ hr hn h2 (C t st).1 hL).1
  have hlow : (tgt r α c (t + 1) f).2 < (plc r α c t f).2 := by linarith [K.lo, hN f hf t st le_rfl]
  obtain ⟨hp, h4⟩ : plc r α c (t + 1) = plc r α c t ∧ ∀ j, j ≠ f → tgt r α c (t + 1) j = tgt r α c t j := by
    rcases event hδ hr hn h2 (C t st).1 with ⟨h1, -⟩ | ⟨i, -, h3, h4, -⟩
    · rw [h1, rf] at hlow; exact absurd hlow (lt_irrefl _)
    · by_cases hi : f = i
      · subst hi; exact ⟨h3, h4⟩
      · rw [h4 f hi, rf] at hlow; exact absurd hlow (lt_irrefl _)
  have hyl := h4 l hf.symm
  have eo : ∀ j, j ≠ l → j ≠ f → B ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 = v := fun j j1 j2 => by
    rw [hp, h4 j j2]
    exact ⟨(hc j j1 j2).1, (SevenOddCalm.falls hδ hr h7 h2 hκ hE hl j1 (crew_alone Q j1) st fun u u1 u2 => hN j j1 u u1 u2.le).2, hlev j j1 j2⟩
  have hlo : ∀ j, j ≠ l → v - 5 / 2 ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 ≤ v := fun j j1 => by
    by_cases h : j = f
    · rw [h, hp]; exact ⟨by linarith, hlow.le, hx⟩
    · obtain ⟨a1, a2, a3⟩ := eo j j1 h
      exact ⟨by linarith [hBv.2], a2, a3.le⟩
  have ba : RisingBase w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l v := by
    have hdeep := P.deep.2
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => .inl (hlo j hj).2.1, ?_, ?_, by rw [hp, hyl]; exact hO1.side.le, fun h => ?_, fun _ => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := hlo j hj
      rw [hK]; constructor <;> linarith
    · obtain ⟨a1, a2, a3⟩ := hlo j hj
      constructor <;> linarith
    · rw [hp, hK]; constructor <;> linarith
    · rw [hyl, hK]; constructor <;> linarith
    · rw [hp] at h; linarith
    · rw [hp, hyl]
      rcases P.stage with ⟨p1, -⟩ | ⟨⟨-, p1⟩, -, p3⟩ | ⟨p1, j, hj, p2, -⟩ | ⟨-, -, p1⟩ | ⟨p1, -⟩
      · linarith
      · rcases p1.lt_or_eq with h | h
        · exact .inl h
        · linarith [p3 h]
      · exact .inr (.inl ⟨p1, j, hj, p2⟩)
      · linarith
      · linarith
  obtain ⟨N, N1, N2, N3, N4, N5, N6⟩ := SevenOddCalm.sig_seven F h7 hκ hf k1 k2 hs
  refine ⟨v, k, vR, v, k, N, band_base ba fun j hj => (hlo j hj).2.1, hf, ⟨hBv.1, le_rfl, by linarith [hBv.2], fun j j1 j2 _ _ => ?_, fun j hj => ?_⟩, ?_, by linarith, ?_,
    .inl ⟨rfl, .inl ?_⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩
  · obtain ⟨a1, a2, a3⟩ := eo j j1 j2
    exact .inl ⟨a1, a1.trans a2, .inl ⟨a2, a3.le⟩⟩
  · rcases hj with h | h | h <;> rw [h] <;> exact hlo f hf
  · refine ⟨hf, k1, k2, N1, N2, ?_, ?_, .inr ?_, ?_⟩ <;> rw [hp]
    · exact N3
    · exact N6
    · exact ⟨N4.ge, N5.le⟩
    · rw [hyl]; exact hO1
  · rintro ⟨j, j1, j2, -, -, h⟩ -
    exfalso
    have h3 := h.2
    rw [row_eq, (eo j j1 j2).2.2] at h3
    linarith [rr_one w.1.col j]
  · rw [hp]; unfold bandCost; rw [x1, ite_eq_right (by norm_num)]; linarith [hBv.2]

/-- **All other targets are less than `263/5000` below the level**: `Whole` is not needed. -/
theorem crew_close (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l)
    (Q : UnderTeam w.1.col l f) (K : CrewFirst r α c l f s t) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u)
    (hc : ∀ j, j ≠ l → j ≠ f → B ≤ (tgt r α c t j).2 ∧ (plc r α c t j).2 < B + 263 / 5000) (hT : r.EpochsBetween (522 * epochs δ w.1) (t + 1) T) :
    (∃ Y, Soon r α c Y (t + 1) T) ∨ ∃ Λ t', Λ ≤ (plc r α c s f).2 ∧ t + 1 ≤ t' ∧ t' ≤ T ∧ RisingServedAt r α c Λ l f t' := by
  have ho : Odd w.1.n := by rw [Q.h7]; decide
  have hn : 5 ≤ w.1.n := by have := Q.h7; omega
  obtain ⟨v, k, vR, A⟩ := crew_aim hδ hr h2 hE hl Q K hO hc
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  have st' : s ≤ t + 1 := by have := K.st; omega
  have ht := under_time hδ hE.framed.1 hn hE.size
  rcases SevenOddPair.pair_signal_ends hδ hr h2 (C (t + 1) st').1.framed (C (t + 1) st').2.hl Q A (a := 261 * epochs δ w.1) (by omega) (by omega) (epochs_fewer hT (by omega)) with
    h | ⟨Λ, t', h1, h3⟩
  · exact .inl h
  · exact .inr ⟨Λ, t', h1.trans vR, h3⟩

/-- **After the first low target**, `Team`: if another follower rests, or `f` gets the target of the signal nearly in full, or the targets of the others are near their level, then within `522 * epochs` the start is over or all robots rest, or `f` is served
under a level not above the row of the entry.  `Others` and `Outer` are derived from the `Entry`. -/
theorem crew_first (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l)
    (Q : UnderTeam w.1.col l f) (K : CrewFirst r α c l f s t) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u)
    (hw : (∃ a, a ≠ l ∧ a ≠ f ∧ tgt r α c t a = plc r α c t a) ∨
      (∀ v k, 1 ≤ k → k ≤ 2 → plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k → (tgt r α c (t + 1) f).2 ≤ v - k - 2 / 5) ∨
      ∃ B, ∀ j, j ≠ l → j ≠ f → B ≤ (tgt r α c t j).2 ∧ (plc r α c t j).2 < B + 263 / 5000)
    (hT : r.EpochsBetween (522 * epochs δ w.1) (t + 1) T) :
    (∃ Y, Soon r α c Y t T) ∨ ∃ Λ t', Λ ≤ (plc r α c s f).2 ∧ t ≤ t' ∧ t' ≤ T ∧ RisingServedAt r α c Λ l f t' := by
  have wide : ((∃ Y, Soon r α c Y (t + 1) T) ∨ ∃ Λ t', Λ ≤ (plc r α c s f).2 ∧ t + 1 ≤ t' ∧ t' ≤ T ∧ RisingServedAt r α c Λ l f t') →
      (∃ Y, Soon r α c Y t T) ∨ ∃ Λ t', Λ ≤ (plc r α c s f).2 ∧ t ≤ t' ∧ t' ≤ T ∧ RisingServedAt r α c Λ l f t' := by
    rintro (⟨Y, u, h1, h3⟩ | ⟨Λ, t', h1, h3, h4⟩)
    · exact .inl ⟨Y, u, by omega, h3⟩
    · exact .inr ⟨Λ, t', h1, by omega, h4⟩
  rcases hw with ⟨a, a1, a2, a3⟩ | hw | ⟨B, hc⟩
  · have ht := under_time hδ hE.framed.1 (by have := Q.h7; omega) hE.size
    exact crew_rest hδ hr Q.h7 h2 Q.hκ hE hl (crew_alone Q Q.fl) K hO a1 a2 a3 (epochs_earlier (Nat.le_succ t) (epochs_fewer hT (by omega)))
  · exact wide (crew_whole hδ hr h2 hE hl Q K hO hw hT)
  · exact wide (crew_close hδ hr h2 hE hl Q K hO hc hT)

end runs

/-! ## The runs that refute `Others`, `Whole` and `Team` -/

section none

open Settle (Cells)
open SevenOddEnter (Entry)
open SevenRowRest (Dropped)
open SevenColumnFirst (sight_ex obeys_any)
open SevenLossRun (Act toward_down goes_down goes_wide move_full)
open SevenIdleLoss (look_act)
open SevenOddLoose (Go plane World Run Norm Ext vis Fr look_ext chain_ext dest_grid fair_run third_unsound)
open SevenOddEntry (odd7 seven hue twice two_hues card_hue rk_hue seat st hts st_l st_f st_cells st_leads st_team upd_st upd_lead C D Z W numbers sig_two sig_four seat_two seat_four hts_g near_two
  row_low row_far rk_low all level level_f level_hts passing first first_inj first_no_frame olds olds_all Runs Opened opened_ex goes_first serves part_home far)

/-- **Two pending followers of different ranks, about equally high, and the leader stays inside**: the start is not over. -/
theorem crew_open {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {l a b : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {t : ℕ}
    (F : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hy : |(tgt r α c t l).1| < 2 / 5) (al : a ≠ l) (bl : b ≠ l) (hab : rr w.1.col a = rr w.1.col b + 1)
    (ha : tgt r α c t a ≠ plc r α c t a) (hb : tgt r α c t b ≠ plc r α c t b) (hx : (plc r α c t b).2 - 1 / 2 < (plc r α c t a).2) : ¬ Over r α c t := by
  have ne : a ≠ b := fun h => by rw [h] at hab; omega
  rintro (hc | hs | hm)
  · obtain ⟨⟨-, -, Ξ, hS | hF⟩, -⟩ := hc
    · have hS : Serve w.1.col (plc r α c t) (tgt r α c t) Ξ := hS
      have key : ∀ {j}, j ≠ l → tgt r α c t j ≠ plc r α c t j → plc r α c t l = signalFor w.1.col (plc r α c t) 0 Ξ j := fun {j} hj h => by
        rcases (hS.foll j (F.fol hj)).2 with ⟨h1, -⟩ | ⟨-, -, -, b, l', hl, -, h1, -⟩
        · exact absurd h1 h
        · obtain ⟨rfl, rfl⟩ := F.ld hl; exact h1
      exact ne (F.dec al bl (rk_pos (mem_palette w.1.col a)) (rk_le _ _) (rk_pos (mem_palette w.1.col b)) (rk_le _ _) (key al ha) (key bl hb)).1
    · have hF : Finish w.1.col (plc r α c t) (tgt r α c t) Ξ := hF
      have g0 := abs_le.1 (hF.foll a (F.fol al)).2.1
      have g2 := abs_le.1 (hF.foll b (F.fol bl)).2.1
      unfold gap at g0 g2
      rw [row_eq] at g0 g2
      have g0 : (plc r α c t a).2 - (Ξ - rr w.1.col a - 1 / 2) ≤ 1 / 4 := g0.2
      have g2 : -(1 / 4) ≤ (plc r α c t b).2 - (Ξ - rr w.1.col b - 1 / 2) := g2.1
      rw [hab] at g0
      push_cast at g0
      linarith
  · have hs : Settled (plc r α c t) (tgt r α c t) := hs
    have h1 := (hs 0 l F.hl).1.2
    rw [SevenRow.offs_mid] at h1
    linarith
  · have hm : Homing (plc r α c t) (tgt r α c t) := hm
    obtain ⟨V, hH, h2, -⟩ := hm
    obtain ⟨h1, -, -⟩ := (SevenSpan.home_iff (SevenSpan.image_iff (plc r α c t))).1 hH
    exact ha (Prod.ext (F.yx al) (by linarith [h1 a (F.inn al), h2 a (F.inn al)]))

/-! ### Chains of events through states of one kind -/

section chain

variable {q : ℝ} {O : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop} {L M z d : ℝ × ℝ} {h h' k : Fin 7 → ℝ} {b : ℝ}

/-- **The states of the runs**: the leader is near the middle column; robot `2` has the target `b`; the others have the targets of rule W and places between `Z` and the row of the entry. -/
def CrewBox (b : ℝ) (p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) : Prop :=
  ∃ L M h, p = (st L h, st M (hts b Z W)) ∧ |L.1| < 2 / 5 ∧ |M.1| < 2 / 5 ∧ ∀ j, j ≠ 2 → j ≠ 3 → Z ≤ h j ∧ h j ≤ 0

/-- Followers go down on their columns, not further than their targets. -/
theorem crew_falls (h1 : ∀ j, j ≠ 3 → k j ≤ h' j) (h2 : ∀ j, j ≠ 3 → h' j ≤ h j) (hO : ∀ g : Fin 7 → ℝ, (∀ j, j ≠ 3 → h' j ≤ g j ∧ g j ≤ h j) → O (st L g, st M k)) :
    Relation.ReflTransGen (Go hue q O) (st L h, st M k) (st L h', st M k) := by
  have key : ∀ S : Finset (Fin 7), Relation.ReflTransGen (Go hue q O) (st L h, st M k) (st L (fun j => if j ∈ S then h' j else h j), st M k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]; exact .refl
    | insert i S hi ih =>
      by_cases h3 : i = 3
      · have : st L (fun j => if j ∈ insert i S then h' j else h j) = st L (fun j => if j ∈ S then h' j else h j) := funext fun j => by
          by_cases hj : j = 3
          · rw [hj]; rfl
          · rw [st_f hj, st_f hj]
            simp only [Finset.mem_insert, show j ≠ i from fun e' => hj (e'.trans h3), false_or]
        rw [this]; exact ih
      refine ih.tail ⟨?_, hO _ fun j hj => ?_⟩
      · obtain ⟨β, b0, b1, hβ⟩ : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ h i + β * (k i - h i) = h' i := by
          rcases ((h1 i h3).trans (h2 i h3)).eq_or_lt with e' | hlt
          · exact ⟨0, le_rfl, zero_le_one, by linarith [h1 i h3, h2 i h3]⟩
          · have hD : 0 < h i - k i := sub_pos.2 hlt
            refine ⟨(h i - h' i) / (h i - k i), div_nonneg (by linarith [h2 i h3]) hD.le, (div_le_one hD).2 (by linarith [h1 i h3]), ?_⟩
            have := div_mul_cancel₀ (h i - h' i) hD.ne'
            linear_combination -this
        have := Act.move (col := hue) (q := q) (st L (fun j => if j ∈ S then h' j else h j)) (st M k) i β b0 b1
        rw [st_f h3, st_f h3, show partWay (seat i, (if i ∈ S then h' i else h i)) (seat i, k i) β = (seat i, h' i) from by
          rw [ite_eq_right hi, ← hβ]; unfold partWay; exact Prod.ext (by simp) rfl] at this
        rwa [upd_st h3 (h' := fun j => if j ∈ insert i S then h' j else h j) (by simp) fun j hj _ => by simp [hj]] at this
      · split_ifs
        · exact ⟨le_rfl, h2 j hj⟩
        · exact ⟨h2 j hj, le_rfl⟩
  have := key Finset.univ
  simpa only [Finset.mem_univ, ite_true] using this

/-- The leader looks and goes to its target. -/
theorem crew_goes (hs : ∀ Q, Sight (lower (st L h 3).2 (st L h)) hue 3 Q → GridStep 1 7 (palette hue) Q (st L h 3).1 d)
    (hT : SevenOver.Toward q L z d) (h1 : O (st L h, st z k)) (h2 : O (st z h, st z k)) : Relation.ReflTransGen (Go hue q O) (st L h, st L k) (st z h, st z k) := by
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) hue 3 (st L h 3).2
  refine (Relation.ReflTransGen.single ⟨look_act (z := z) rfl hQ (hs Q hQ) upd_lead.symm hT, h1⟩).tail ⟨?_, h2⟩
  have := move_full (col := hue) (q := q) (st L h) (st z k) 3 (t := z) rfl
  rwa [upd_lead] at this

theorem crew_abs {t : ℝ} (h : 0 < t) : |-t| = t := by rw [abs_neg, abs_of_pos h]

theorem crew_box (hL : |L.1| < 2 / 5) (hM : |M.1| < 2 / 5) (hh : ∀ j, j ≠ 2 → j ≠ 3 → Z ≤ h j ∧ h j ≤ 0) : CrewBox b (st L h, st M (hts b Z W)) := ⟨L, M, h, rfl, hL, hM, hh⟩

/-- **The leader goes down** to the signal point of robot `2` for the rank `2` under `0`. -/
theorem crew_down (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) : Relation.ReflTransGen (Go hue q (CrewBox 0)) (st (-C 2, 0) (hts 0 0 0), st (-C 2, 0) (hts 0 Z W))
    (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts 0 Z W)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  have a2 : |((-C 2, 0) : ℝ × ℝ).1| = C 2 := crew_abs (by linarith)
  have c2 : |((-C 2, 0 - D 2) : ℝ × ℝ).1| = C 2 := crew_abs (by linarith)
  have zero : ∀ j, j ≠ 3 → hts 0 0 0 j = 0 := fun j hj => all (P := fun _ t => t = 0) rfl rfl (fun _ _ _ _ => rfl) j hj
  have hh : ∀ j, j ≠ 2 → j ≠ 3 → Z ≤ hts 0 0 0 j ∧ hts 0 0 0 j ≤ 0 := fun j _ hj => by rw [zero j hj]; exact ⟨by linarith, le_rfl⟩
  refine crew_goes (d := (-C 2, 0 - 2 * ((palette hue).card : ℝ) - 2)) (fun Q hQ => ?_) ?_ (crew_box (by rw [a2]; linarith) (by rw [c2]; linarith) hh) (crew_box (by rw [c2]; linarith) (by rw [c2]; linarith) hh)
  · exact goes_down (σ := 1) (f := 0) (g := 1) odd7 seven (st_cells (by rw [a2]; linarith)) (st_leads (by rw [a2]; linarith)) (by rw [st_l, a2]; linarith)
      (by rw [st_l]; show -C 2 ≠ 0; linarith) (by decide) (by decide) (by decide) (fun j hj => by rw [st_f hj, st_l]; exact zero j hj) hQ
  · have := toward_down (q := q) (p := (-C 2, (0 : ℝ))) (D := 0 - 2 * ((palette hue).card : ℝ) - 2) (w := 0 - D 2) (by rw [card_hue]; norm_num)
      (by rw [card_hue]; push_cast; linarith) (by linarith) q0 (by linarith)
    rwa [show ((-C 2, (0 : ℝ)).1, (-C 2, (0 : ℝ)).2 + (0 - D 2)) = (-C 2, 0 - D 2) from Prod.ext rfl (by simp)] at this

/-- **The level falls to `Z`**: robot `2` passes its row under `Z`, the leader goes sideways to the signal point of robot `2` for its right rank, the others come to `Z`. -/
theorem crew_level (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) : Relation.ReflTransGen (Go hue q (CrewBox (0 - 5 / 2))) (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W))
    (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) Z Z), st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  have hZ : Z = D 1 - D 2 := rfl
  have hW : W = Z - 1 / 100 := rfl
  have c2 : |((-C 2, 0 - D 2) : ℝ × ℝ).1| = C 2 := crew_abs (by linarith)
  have c1 : |((-C 1, 0 - D 2) : ℝ × ℝ).1| = C 1 := crew_abs (by linarith)
  have hh : ∀ {a g : ℝ}, Z ≤ g ∧ g ≤ 0 → ∀ j, j ≠ 2 → j ≠ 3 → Z ≤ hts a g g j ∧ hts a g g j ≤ 0 := fun {a g} hg j h2 h3 =>
    all (a := a) (c := g) (g := g) (P := fun j t => j ≠ 2 → Z ≤ t ∧ t ≤ 0) (fun h => absurd rfl h) (fun _ => hg) (fun _ _ _ _ _ => hg) j h3 h2
  have E3 : Relation.ReflTransGen (Go hue q (CrewBox (0 - 5 / 2))) (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W))
      (st (-C 2, 0 - D 2) (hts (Z - 3 / 2) 0 0), st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W)) :=
    crew_falls (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | (show W ≤ (0 : ℝ); linarith) | (show Z ≤ (0 : ℝ); linarith) | (show (0 : ℝ) - 5 / 2 ≤ Z - 3 / 2; linarith))
      (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl (0 : ℝ) | (show Z - 3 / 2 ≤ (0 : ℝ); linarith))
      fun g hg => crew_box (by rw [c2]; linarith) (by rw [c2]; linarith) fun j h2 h3 =>
        ⟨(hh (a := Z - 3 / 2) (g := 0) ⟨by linarith, le_rfl⟩ j h2 h3).1.trans (hg j h3).1, (hg j h3).2.trans (hh (a := 0) (g := 0) ⟨by linarith, le_rfl⟩ j h2 h3).2⟩
  have E4 : Relation.ReflTransGen (Go hue q (CrewBox (0 - 5 / 2))) (st (-C 2, 0 - D 2) (hts (Z - 3 / 2) 0 0), st (-C 2, 0 - D 2) (hts (0 - 5 / 2) Z W))
      (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) 0 0), st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W)) := by
    have hc := st_cells (L := (-C 2, 0 - D 2)) (h := hts (Z - 3 / 2) 0 0) (by rw [c2]; linarith)
    have hl := st_leads (L := (-C 2, 0 - D 2)) (h := hts (Z - 3 / 2) 0 0) (by rw [c2]; linarith)
    have l0 : (st (-C 2, 0 - D 2) (hts (Z - 3 / 2) 0 0) 3).1 ≠ 0 := by rw [st_l]; show -C 2 ≠ 0; linarith
    have e2 : st (-C 2, 0 - D 2) (hts (Z - 3 / 2) 0 0) 2 = (seat 2, Z - 3 / 2) := st_f (by decide)
    have e0 : st (-C 2, 0 - D 2) (hts (Z - 3 / 2) 0 0) 0 = (seat 0, 0) := st_f (by decide)
    have e1 : st (-C 2, 0 - D 2) (hts (Z - 3 / 2) 0 0) 1 = (seat 1, 0) := st_f (by decide)
    have hsg : Real.sign (-C 2) = -1 := Real.sign_of_neg (by linarith)
    refine crew_goes (d := (Real.sign (st (-C 2, 0 - D 2) (hts (Z - 3 / 2) 0 0) 3).1 / 2, 0))
      (fun Q hQ => goes_wide odd7 seven hc hl (by rw [st_l, c2]; linarith) l0 (f := 2) (by decide) (by rw [e2, st_l]; simp only; linarith) ?_
        (fun S hV => third_unsound (H := 0) (f := 0) (g := 1) (a := 2) odd7 seven hc hl l0 (by decide) (by decide) (by decide) (by decide) (by rw [e0]) (by rw [e1]) (by rw [st_l]; simp only; linarith)
          (by rw [e2]; simp only; linarith) (by rw [e2, row_low (.inl rfl)]; simp only; intro h; linarith)
          (by
            unfold signalFor
            rw [e2, st_l, rk_low (.inl rfl)]
            simp only
            rw [sig_two]; intro h
            have := congrArg Prod.fst h
            simp only at this; linarith) hV) hQ) ?_ (crew_box (by rw [c2]; linarith) (by rw [c1]; linarith) (hh ⟨by linarith, le_rfl⟩))
      (crew_box (by rw [c1]; linarith) (by rw [c1]; linarith) (hh ⟨by linarith, le_rfl⟩))
    · rintro ⟨V, h1, -⟩
      have a1 := h1 0 ((SevenCalledEnds.inner_ne odd7 seven hc hl).2 (by decide))
      have a2 := h1 2 ((SevenCalledEnds.inner_ne odd7 seven hc hl).2 (by decide))
      rw [e0] at a1; rw [e2] at a2
      simp only at a1 a2
      linarith
    · have den : 0 < 1 / 2 - C 2 := by linarith
      refine ⟨(C 1 - C 2) / (1 / 2 - C 2), div_nonneg (by linarith) den.le, (div_le_one den).2 (by linarith), ?_, .inr ?_⟩
      · have := div_mul_cancel₀ (C 1 - C 2) den.ne'
        rw [st_l]
        show _ = partWay (-C 2, 0 - D 2) (Real.sign (-C 2) / 2, _) _
        rw [hsg]; unfold partWay
        refine Prod.ext ?_ (by simp)
        simp only
        linear_combination this
      · unfold Six.Service.sqDist; simp only
        have : (-C 1 - -C 2) ^ 2 + (0 - D 2 - (0 - D 2)) ^ 2 = (C 1 - C 2) ^ 2 := by ring
        rw [this]; exact pow_le_pow_left₀ q0 (by linarith) 2
  have E5 : Relation.ReflTransGen (Go hue q (CrewBox (0 - 5 / 2))) (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) 0 0), st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W))
      (st (-C 1, 0 - D 2) (hts (Z - 3 / 2) Z Z), st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W)) :=
    crew_falls (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl Z | (show W ≤ Z; linarith) | (show (0 : ℝ) - 5 / 2 ≤ Z - 3 / 2; linarith))
      (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | exact le_refl (Z - 3 / 2) | (show Z ≤ (0 : ℝ); linarith))
      fun g hg => crew_box (by rw [c1]; linarith) (by rw [c1]; linarith) fun j h2 h3 =>
        ⟨(hh (a := Z - 3 / 2) (g := Z) ⟨le_rfl, by linarith⟩ j h2 h3).1.trans (hg j h3).1, (hg j h3).2.trans (hh (a := Z - 3 / 2) (g := 0) ⟨by linarith, le_rfl⟩ j h2 h3).2⟩
  exact E3.trans (E4.trans E5)

theorem crew_at_level : ∀ j, j ≠ 2 → j ≠ 3 → Z ≤ hts (Z - 3 / 2) Z Z j ∧ hts (Z - 3 / 2) Z Z j ≤ 0 := fun j h2 h3 => by
  have n8 : Z ≤ -(3 / 50) := numbers.2.2.2.2.2.2.2.1
  exact all (P := fun j t => j ≠ 2 → Z ≤ t ∧ t ≤ 0) (fun h => absurd rfl h) (fun _ => ⟨le_rfl, by linarith⟩) (fun _ _ _ _ _ => ⟨le_rfl, by linarith⟩) j h3 h2

/-- **From home to the signal point of robot `4`** for its right rank under `Z`. -/
theorem crew_out : Relation.ReflTransGen (Go hue q (CrewBox (0 - 5 / 2))) (st (0, Z) (hts (Z - 3 / 2) Z Z), st (0, Z) (hts (0 - 5 / 2) Z W))
    (st (C 1, Z - D 1) (hts (Z - 3 / 2) Z Z), st (C 1, Z - D 1) (hts (0 - 5 / 2) Z W)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  have z0 : |((0, Z) : ℝ × ℝ).1| < 1 / 3 := by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have a1 : |((C 1, Z - D 1) : ℝ × ℝ).1| = C 1 := abs_of_pos (by linarith)
  have good : ∀ j, j ≠ 3 → hts (Z - 3 / 2) Z Z j = Z ∨ hts (Z - 3 / 2) Z Z j = rowOf hue Z j :=
    all (P := fun j t => t = Z ∨ t = rowOf hue Z j) (.inr (row_low (.inl rfl) Z).symm) (.inl rfl) fun _ _ _ _ => .inl rfl
  have n0 : ∀ j, Z ≠ rowOf hue Z j := fun j h => by have := row_far Z j; linarith
  have esig : signalFor hue (st (0, Z) (hts (Z - 3 / 2) Z Z)) 0 Z 4 = (C 1, Z - D 1) := by
    unfold signalFor; rw [st_f (by decide), rk_low (.inr (.inl rfl))]; exact sig_four Z 1
  obtain ⟨hS, hO⟩ := serves (L := (0, Z)) (Ξ := Z) (f := 4) (by decide) z0 le_rfl zero_le_one (by unfold onWay; exact Prod.ext (by simp) (by simp)) good fun h => absurd h (lt_irrefl _)
  have hc := st_cells (L := (0, Z)) (h := hts (Z - 3 / 2) Z Z) (by linarith)
  refine crew_goes (d := (C 1, Z - D 1 - Z)) (fun Q hQ => ?_) (SevenOddEntry.arrives rfl (by show Z - D 1 = Z - D 1 - Z + Z; ring)) (crew_box (by linarith) (by rw [a1]; linarith) crew_at_level)
    (crew_box (by rw [a1]; linarith) (by rw [a1]; linarith) crew_at_level)
  obtain ⟨t, ht, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (SevenHeightFinal.facts_of seven hc hQ)
  have := goes_first (p := 4) odd7 (st_team z0) hc (st_leads (by linarith)) rfl hS hO (by decide) (by rw [st_f (by decide)]; exact n0 4) (fun j hj hj4 hr => by
    rw [st_f hj] at hr ⊢
    rw [st_f (by decide)]
    have h2 : j ≠ 2 := fun h => hr (by rw [h]; exact (row_low (.inl rfl) Z).symm)
    have := far j h2 hj hj4
    refine .inl ?_
    show |seat 4| < |seat j|
    rw [seat_four, abs_one]; linarith) hQ ht
  rw [esig] at this
  rw [this] at ht; exact ht

end chain

/-! ### What is common to the two runs -/

section common

variable {δ : ℝ}

/-- A state of the runs with robots `0` and `5` pending is not over. -/
theorem crew_st_open {r : Runs δ} {e : Fin 7 ≃ Fin 7} {u : ℕ} {L M : ℝ × ℝ} {h k : Fin 7 → ℝ} (F : Fix hue (plc r 1 0 u) (tgt r 1 0 u) e (3 : Fin 7)) (hv : vis (r.state u) = (st L h, st M k))
    (hM : |M.1| < 2 / 5) (h0 : k 0 ≠ h 0) (h5 : k 5 ≠ h 5) (hx : h 5 - 1 / 2 < h 0) : ¬ Over r 1 0 u := by
  have ex : plc r 1 0 u = st L h := congrArg Prod.fst hv
  have ey : tgt r 1 0 u = st M k := congrArg Prod.snd hv
  have pd : ∀ j : Fin 7, j ≠ 3 → k j ≠ h j → tgt r 1 0 u j ≠ plc r 1 0 u j := fun j hj hk h => by
    rw [ex, ey, st_f hj, st_f hj] at h; exact hk (congrArg Prod.snd h)
  refine crew_open (l := (3 : Fin 7)) (a := (0 : Fin 7)) (b := (5 : Fin 7)) F (by rw [ey]; exact hM) (by decide) (by decide) ?_ (pd 0 (by decide) h0) (pd 5 (by decide) h5) ?_
  · show rk (palette hue) (hue 0) = rk (palette hue) (hue 5) + 1
    rw [rk_hue, rk_hue]; rfl
  · rw [ex, st_f (by decide), st_f (by decide)]; exact hx

theorem crew_box_open {r : Runs δ} {e : Fin 7 ≃ Fin 7} {u : ℕ} {b : ℝ} (F : Fix hue (plc r 1 0 u) (tgt r 1 0 u) e (3 : Fin 7)) (hv : CrewBox b (vis (r.state u))) : ¬ Over r 1 0 u := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  have hW : W = Z - 1 / 100 := rfl
  obtain ⟨L, M, h, e', -, hM, hh⟩ := hv
  have h0 := hh 0 (by decide) (by decide)
  have h5 := hh 5 (by decide) (by decide)
  exact crew_st_open F e' hM (by show W ≠ h 0; linarith) (by show W ≠ h 5; linarith) (by linarith)

/-- The places and the targets of all robots but `2` and `3`. -/
theorem crew_box_high {r : Runs δ} {u : ℕ} {b : ℝ} (hv : CrewBox b (vis (r.state u))) :
    (tgt r 1 0 u (2 : Fin 7)).2 = b ∧ ∀ j : Fin 7, j ≠ 2 → j ≠ 3 → -(1 / 10) ≤ (plc r 1 0 u j).2 ∧ -(1 / 10) ≤ (tgt r 1 0 u j).2 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  have hW : W = Z - 1 / 100 := rfl
  obtain ⟨L, M, h, e', -, -, hh⟩ := hv
  have ex : plc r 1 0 u = st L h := congrArg Prod.fst e'
  have ey : tgt r 1 0 u = st M (hts b Z W) := congrArg Prod.snd e'
  refine ⟨by rw [ey, st_f (by decide)]; rfl, fun j h2 h3 => ?_⟩
  rw [ex, ey, st_f h3, st_f h3]
  exact ⟨by linarith [(hh j h2 h3).1], all (a := b) (P := fun j t => j ≠ 2 → -(1 / 10) ≤ t) (fun h => absurd rfl h) (fun _ => by linarith) (fun _ _ _ _ _ => n7) j h3 h2⟩

/-- **Up to `N₄`**: the leader and all followers are on the row `0`, and the start is not over. -/
theorem crew_early {r : Runs δ} {N₂ N₃ N₄ s : ℕ} (O : Opened r N₂ N₃ N₄) (h0 : 0 < δ) (hr : EAdmitted (axesAt δ) (World seven twice first_inj).1 r) (hE : Entry r 1 0 s)
    (Fx : ∃ e : Fin 7 ≃ Fin 7, ∀ u ≥ s, Fix hue (plc r 1 0 u) (tgt r 1 0 u) e (3 : Fin 7)) {u : ℕ} (u1 : s ≤ u) (u2 : u ≤ N₄) :
    ¬ Over r 1 0 u ∧ ∀ j : Fin 7, (plc r 1 0 u j).2 = 0 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  obtain ⟨e, Fx⟩ := Fx
  have p25 : |(-(2 / 5) : ℝ)| = 2 / 5 := passing
  have a2 : |((-C 2, 0) : ℝ × ℝ).1| = C 2 := crew_abs (by linarith)
  have hlev : ∀ d (j : Fin 7), (level d j).2 = 0 := fun d j => by
    by_cases hj : j = 3
    · subst hj; rfl
    · rw [level_f _ hj]
  have fromLevel : (vis (r.state u)).1 = level (-(2 / 5)) → (vis (r.state u)).2 3 = (-C 2, 0) → ¬ Over r 1 0 u ∧ ∀ j : Fin 7, (plc r 1 0 u j).2 = 0 := fun ex ey => by
    have ex : plc r 1 0 u = level (-(2 / 5)) := ex
    have ey : tgt r 1 0 u (3 : Fin 7) = (-C 2, 0) := ey
    have hx : ∀ j : Fin 7, (plc r 1 0 u j).2 = 0 := fun j => by rw [ex]; exact hlev _ j
    exact ⟨rising_flat_open (l := (3 : Fin 7)) (Fx u u1) (fun j _ => hx j) (by rw [ey, a2]; linarith) (.inl ⟨by rw [ex]; show 1 / 3 ≤ |(-(2 / 5) : ℝ)|; rw [p25]; norm_num, hx 3⟩), hx⟩
  rcases le_total u N₂ with h | h
  · rcases O.one u h with h' | h'
    · exact absurd (p2_frame δ h0 _ r hr seven two_hues 1 0 _ hE.framed u u1).isFrame fun hF => by
        have e' : r.posAt u = plane first := (SevenOddLoose.plane_shape odd7 (r.posAt u)).symm.trans (congrArg plane h')
        rw [e'] at hF; exact first_no_frame hF
    · exact fromLevel (by rw [h']) (by rw [h']; rfl)
  rcases le_total u N₃ with h' | h'
  · exact fromLevel (O.two u h h').1 (O.two u h h').2
  rcases O.three u h' u2 with h3 | h3
  · exact fromLevel (by rw [h3]) (by rw [h3, olds_all]; rfl)
  · have ex : plc r 1 0 u = level (-C 2) := congrArg Prod.fst h3
    refine ⟨?_, fun j => by rw [ex]; exact hlev _ j⟩
    rw [level_hts, olds_all] at h3
    exact crew_st_open (Fx u u1) h3 (by rw [a2]; linarith) (by show W ≠ 0; intro h; have : W = Z - 1 / 100 := rfl; linarith)
      (by show W ≠ 0; intro h; have : W = Z - 1 / 100 := rfl; linarith) (by show (0 : ℝ) - 1 / 2 < 0; norm_num)

theorem crew_partner (j : Fin 7) : j ≠ 3 → ¬ Alone hue 3 j := fun hj h => by
  have key : ∀ j : Fin 7, j ≠ 3 → ∃ p : Fin 7, p ≠ 3 ∧ p ≠ j ∧ hue p = hue j := by decide
  obtain ⟨p, p1, p2, p3⟩ := key j hj
  exact h p p1 p2 p3

/-- With the colours `hue` every follower has two others of its colour, so `Team` holds for all. -/
theorem crew_hue {f : Fin 7} (hf : f ≠ 3) : UnderTeam hue 3 f :=
  crew_team rfl card_hue (by decide) hf

/-- **Up to the *Look* of robot `2`** all targets are high: before `N₄` the leader is on the row `0`, so by `crew_first_facts` nobody has been called. -/
theorem crew_none {r : Runs δ} {N₂ N₃ N₄ s t : ℕ} (O : Opened r N₂ N₃ N₄) (h0 : 0 < δ) (hr : EAdmitted (axesAt δ) (World seven twice first_inj).1 r) (hE : Entry r 1 0 s)
    (hl : Leads (plc r 1 0 s) 0 (3 : Fin 7)) (hs : s ≤ N₄) (hb : ∀ u, N₄ ≤ u → u ≤ t → CrewBox 0 (vis (r.state u))) :
    (∀ u, s ≤ u → u ≤ t → ¬ Over r 1 0 u) ∧ ∀ u, s ≤ u → u ≤ t → ∀ j : Fin 7, j ≠ 3 → -(1 / 10) ≤ (tgt r 1 0 u j).2 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  obtain ⟨e, Fx⟩ := SevenOddPrice.entry_fix (w := World seven twice first_inj) hr odd7 seven two_hues hE hl
  have E := fun u (u1 : s ≤ u) (u2 : u ≤ N₄) => crew_early O h0 hr hE ⟨e, fun u hu => (Fx u hu).2⟩ u1 u2
  have opened : ∀ u, s ≤ u → u ≤ t → ¬ Over r 1 0 u := fun u u1 u2 => by
    rcases le_total u N₄ with h | h
    · exact (E u u1 h).1
    · exact crew_box_open (Fx u u1).2 (hb u h u2)
  have es : ∀ j : Fin 7, (plc r 1 0 s j).2 = 0 := (E s le_rfl hs).2
  refine ⟨opened, fun u u1 u2 j hj => ?_⟩
  by_contra hno
  obtain ⟨f, t', t1, K⟩ := crew_first_ex (w := World seven twice first_inj) (l := (3 : Fin 7)) (j := j) rfl hE hl u1 hj (by rw [es j]; linarith [not_le.1 hno])
  have st := K.st
  rcases Nat.lt_or_ge t' N₄ with h | h
  · obtain ⟨-, v, k, k1, k2, hs', -, -, -, vR, -, -⟩ := crew_first_facts h0 hr rfl two_hues card_hue hE hl (crew_partner f K.fl) K fun u' a1 a2 => opened u' a1 (by omega)
    have c2 := ((Fx t' st).2.facts K.fl k1 (by show k ≤ (palette hue).card; rw [card_hue]; exact k2) hs').2.1
    have e3 := (E t' st h.le).2 3
    rw [es f] at vR
    linarith
  · have h3 := K.lo
    rw [es f] at h3
    obtain ⟨h4, h5⟩ := crew_box_high (hb (t' + 1) (by omega) (by omega))
    by_cases f2 : f = (2 : Fin 7)
    · subst f2; rw [h4] at h3; linarith
    · linarith [(h5 f f2 K.fl).2]

/-- **The common part of the two runs**: robot `2` *Looks* at a signal for the wrong rank `2` under `0`, and its new target is `-5/2 β`. -/
theorem crew_called (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) {β : ℝ} (b1 : β ≤ 1) (b0 : 1 / 5 ≤ β) :
    ∃ (r : Runs δ) (N₂ N₃ N₄ t N₆ : ℕ), SevenOddLoose.Good r ∧ Opened r N₂ N₃ N₄ ∧ N₄ ≤ t ∧ t < N₆ ∧ r.Looks t (2 : Fin 7) ∧
      (∀ u, N₄ ≤ u → u ≤ t → CrewBox 0 (vis (r.state u))) ∧ vis (r.state t) = (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts 0 Z W)) ∧
      (∀ u, t < u → u ≤ N₆ → vis (r.state u) = (st (-C 2, 0 - D 2) (hts 0 0 0), st (-C 2, 0 - D 2) (hts (β * (0 - 5 / 2)) Z W))) ∧
      Norm hue (r.state N₆) (st (-C 2, 0 - D 2) (hts 0 0 0)) (st (-C 2, 0 - D 2) (hts (β * (0 - 5 / 2)) Z W)) ∧ Fr (r.state N₂) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  have r2 : row 0 2 = 0 - 5 / 2 := by unfold row; push_cast; ring
  have a2 : |((-C 2, 0) : ℝ × ℝ).1| = C 2 := crew_abs (by linarith)
  have c2 : |((-C 2, 0 - D 2) : ℝ × ℝ).1| = C 2 := crew_abs (by linarith)
  have zero : ∀ j, j ≠ 3 → hts 0 0 0 j = 0 := fun j hj => all (P := fun _ t => t = 0) rfl rfl (fun _ _ _ _ => rfl) j hj
  have hh : ∀ j, j ≠ 2 → j ≠ 3 → Z ≤ hts 0 0 0 j ∧ hts 0 0 0 j ≤ 0 := fun j _ hj => by rw [zero j hj]; exact ⟨by linarith, le_rfl⟩
  obtain ⟨r₁, N₂, N₃, N₄, g₁, O₁, m₁, F₁⟩ := opened_ex h0 h1
  have iN := O₁.le₁.trans O₁.le₂
  rw [level_hts, olds_all] at m₁
  obtain ⟨r₂, N₅, g₂, E₂, m₂, d2⟩ := chain_ext odd7 two_hues h0 (crew_down h0.le h1) (crew_box (by rw [a2]; linarith) (by rw [a2]; linarith) hh) g₁ iN F₁ m₁
  have hc := st_cells (h := hts 0 0 0) (by rw [c2]; linarith : |((-C 2, 0 - D 2) : ℝ × ℝ).1| ≤ 1 / 2)
  have hl := st_leads (h := hts 0 0 0) (by rw [c2]; linarith : |((-C 2, 0 - D 2) : ℝ × ℝ).1| ≤ 1 / 2)
  have e2 : st (-C 2, 0 - D 2) (hts 0 0 0) 2 = (seat 2, 0) := st_f (by decide)
  obtain ⟨Q, hQ⟩ := sight_ex (st (-C 2, 0 - D 2) (hts 0 0 0)) hue 2 (st (-C 2, 0 - D 2) (hts 0 0 0) 2).2
  have hg := obeys_any (σ := 1) (Ξ := 0) (k := 2) odd7 seven hc hl (f := 2) (by decide) ⟨by norm_num, by rw [card_hue]⟩
    (by rw [st_l, e2]; exact (sig_two 0 2).symm) (by rw [e2, r2]; exact ⟨by norm_num, le_rfl⟩)
    (fun j hj hj2 => by
      rw [st_f hj, e2]
      exact .inr ⟨zero j hj, by show ¬ |seat j| < |seat 2|; rw [seat_two, abs_neg, abs_one]; exact near_two j hj⟩)
    ⟨4, by decide, by decide, by rw [rk_low (.inr (.inl rfl))]; norm_num⟩ hQ
  have go := (dest_grid odd7 seven two_hues twice hc hQ hg).trans (congrArg (pt _) (sub_add_cancel (row 0 2) (st (-C 2, 0 - D 2) (hts 0 0 0) 2).2))
  have u2 : Function.update (st (-C 2, 0 - D 2) (hts 0 Z W)) 2 (seat 2, β * (0 - 5 / 2)) = st (-C 2, 0 - D 2) (hts (β * (0 - 5 / 2)) Z W) := by
    refine upd_st (by decide) rfl fun j h2 h3 => ?_
    by_cases h4 : j = 4
    · subst h4; rfl
    · rw [hts_g j h2 h3 h4, hts_g j h2 h3 h4]
  obtain ⟨r₃, N₆, g₃, E₃, m₃, t, t1, t2, tL, tv, -, tb, ta⟩ := look_ext (O := fun _ => True) odd7 g₂ m₂ (i := 2) (show st (-C 2, 0 - D 2) (hts 0 Z W) 2 = st (-C 2, 0 - D 2) (hts 0 0 0) 2 from rfl)
    (d := (seat 2, row 0 2)) (z := (seat 2, β * (0 - 5 / 2))) go (β := β) (by linarith) b1
    (by show _ = partWay (st (-C 2, 0 - D 2) (hts 0 0 0) 2) _ _; rw [e2, r2]; unfold partWay; exact Prod.ext (by simp) (by simp)) (.inr (by
      show δ ^ 2 ≤ Six.Service.sqDist (st (-C 2, 0 - D 2) (hts 0 0 0) 2) _
      rw [e2]; unfold Six.Service.sqDist; simp only
      have : (seat 2 - seat 2) ^ 2 + (β * (0 - 5 / 2) - 0) ^ 2 = (β * (5 / 2)) ^ 2 := by ring
      rw [this]; exact pow_le_pow_left₀ h0.le (by linarith) 2)) u2 trivial trivial
  have j2 := E₂.le
  have old : ∀ k ≤ N₄, r₃.state k = r₁.state k := fun k hk => (E₃.old k (hk.trans j2)).trans (E₂.old k hk)
  refine ⟨r₃, N₂, N₃, N₄, t, N₆, g₃, O₁.congr old, j2.trans t1, t2, tL, fun u u1 u2 => ?_, tv, ta, m₃, by rw [old _ iN]; exact F₁⟩
  rcases le_total u N₅ with h | h
  · rw [E₃.old u h]; exact E₂.ok u u1 h
  · rw [tb u h u2]; exact d2

end common

/-! ### The two runs -/

section two

variable {δ : ℝ}

/-- **`Whole` does not follow from an `Entry`, nor do the two conditions that replace it in `crew_first`.**  Robot `2` gets the first low target after the `Entry`, at a signal for the wrong rank `2` under `0`, and is stopped at `-1`.  `Team`, `Others` and
`Outer` of `SevenOddPair.pair_signal` hold, with `B = -1/10`; no other follower rests, and their targets are too low for `crew_close`.  The start is not over. -/
theorem crew_whole_fails (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven twice first_inj).1 r ∧ ∃ s t, Entry r 1 0 s ∧ Leads (plc r 1 0 s) 0 (3 : Fin 7) ∧ (∀ j : Fin 7, (plc r 1 0 s j).2 = 0) ∧
      CrewFirst r 1 0 (3 : Fin 7) (2 : Fin 7) s t ∧ UnderTeam hue 3 2 ∧ (∀ u, s ≤ u → u ≤ t + 1 → ¬ Over r 1 0 u) ∧ r.Looks t (2 : Fin 7) ∧
      plc r 1 0 t (3 : Fin 7) = sig 7 (palette hue).card 0 0 (plc r 1 0 t (2 : Fin 7)).1 2 ∧ tgt r 1 0 t (3 : Fin 7) = plc r 1 0 t (3 : Fin 7) ∧
      (∀ j : Fin 7, j ≠ 3 → (plc r 1 0 t j).2 = 0 ∧ -(1 / 10) ≤ (tgt r 1 0 t j).2 ∧ (tgt r 1 0 t j).2 ≤ 0) ∧
      (tgt r 1 0 (t + 1) (2 : Fin 7)).2 = -1 ∧ (∀ j : Fin 7, j ≠ 3 → j ≠ 2 → tgt r 1 0 t j ≠ plc r 1 0 t j) ∧ (tgt r 1 0 t (0 : Fin 7)).2 < -(263 / 5000) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  have hW : W = Z - 1 / 100 := rfl
  have c2 : |((-C 2, 0 - D 2) : ℝ × ℝ).1| = C 2 := crew_abs (by linarith)
  have zero : ∀ j, j ≠ 3 → hts 0 0 0 j = 0 := fun j hj => all (P := fun _ t => t = 0) rfl rfl (fun _ _ _ _ => rfl) j hj
  obtain ⟨r₃, N₂, N₃, N₄, t, N₆, g₃, O₃, t0, t2, tL, tb, tv, ta, -, -⟩ := crew_called h0 h1 (β := 2 / 5) (by norm_num) (by norm_num)
  obtain ⟨r, hr, sr, ev⟩ := fair_run g₃ N₆
  have O := O₃.congr fun k hk => sr k (by omega)
  obtain ⟨s, sN, hE, -, hl, -⟩ := O.entry h0 hr
  have i4 : s ≤ N₄ := sN.trans (O.le₁.trans O.le₂)
  obtain ⟨e, Fx⟩ := SevenOddPrice.entry_fix (w := World seven twice first_inj) hr odd7 seven two_hues hE hl
  obtain ⟨op, high⟩ := crew_none (t := t) O h0 hr hE hl i4 fun u u1 u2 => by rw [sr u (by omega)]; exact tb u u1 u2
  have es := (crew_early O h0 hr hE ⟨e, fun u hu => (Fx u hu).2⟩ le_rfl i4).2
  have Vt : vis (r.state t) = _ := (congrArg vis (sr t t2.le)).trans tv
  have Vn : vis (r.state (t + 1)) = _ := (congrArg vis (sr (t + 1) t2)).trans (ta (t + 1) (Nat.lt_succ_self t) t2)
  have ex : plc r 1 0 t = st (-C 2, 0 - D 2) (hts 0 0 0) := congrArg Prod.fst Vt
  have ey : tgt r 1 0 t = st (-C 2, 0 - D 2) (hts 0 Z W) := congrArg Prod.snd Vt
  have ez : tgt r 1 0 (t + 1) = st (-C 2, 0 - D 2) (hts (2 / 5 * (0 - 5 / 2)) Z W) := congrArg Prod.snd Vn
  have low : (tgt r 1 0 (t + 1) (2 : Fin 7)).2 = -1 := by
    rw [ez, st_f (by decide)]; show (2 / 5 * (0 - 5 / 2) : ℝ) = -1; norm_num
  have st : s ≤ t := i4.trans t0
  refine ⟨r, hr, s, t, hE, hl, es, ⟨st, by decide, fun u u1 u2 j hj => by rw [es j]; linarith [high u u1 u2 j hj], by rw [low, es]; norm_num⟩, crew_hue (by decide), fun u u1 u2 => ?_,
    ⟨(ev t t2).trans tL.1, by rw [sr t t2.le]; exact tL.2⟩, ?_, by rw [ex, ey]; rfl, fun j hj => ⟨by rw [ex, st_f hj]; exact zero j hj, high t st le_rfl j hj, ?_⟩, low, fun j j3 j2 h => ?_, ?_⟩
  · rcases Nat.lt_or_ge t u with h | h
    · obtain rfl : u = t + 1 := by omega
      exact crew_st_open (Fx _ u1).2 Vn (by rw [c2]; linarith) (by show W ≠ 0; linarith) (by show W ≠ 0; linarith) (by show (0 : ℝ) - 1 / 2 < 0; norm_num)
    · exact op u u1 h
  · rw [ex]; exact (sig_two 0 2).symm
  · rw [ey, st_f hj]
    exact all (P := fun _ t => t ≤ 0) le_rfl (by linarith) (fun _ _ _ _ => by linarith) j hj
  · rw [ex, ey, st_f j3, st_f j3, zero j j3] at h
    have h := congrArg Prod.snd h
    exact all (a := 0) (P := fun j t => j ≠ 2 → t ≠ 0) (fun h => absurd rfl h) (fun _ => by linarith) (fun _ _ _ _ _ => by linarith) j j3 j2 h
  · rw [ey, st_f (by decide)]; show W < _; linarith

/-- **`Others` does not hold at the first signal after the state `Held`.**  At `t` robot `4` *Looks* at its first signal, for its right rank under `Z`, and gets the full target; `Team` and `Whole` hold.  Robot `2` is on its row under `Z` with a target
about one unit lower.  Robot `2` got the first low target of the run, the row of the rank `2` under `0`, at the earlier time `u`. -/
theorem crew_others_fails (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven twice first_inj).1 r ∧ ∃ s t₁ u t, s ≤ t₁ ∧ t₁ ≤ t ∧ u < t ∧ Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧ SevenOddEnter.Held r 1 0 0 s t₁ (3 : Fin 7) ∧
      CrewFirst r 1 0 (3 : Fin 7) (2 : Fin 7) s u ∧ (tgt r 1 0 (u + 1) (2 : Fin 7)).2 = row 0 2 ∧
      (∀ u, s ≤ u → u ≤ t → ¬ Over r 1 0 u ∧ ∀ j : Fin 7, j ≠ 2 → j ≠ 3 → -(1 / 10) ≤ (plc r 1 0 u j).2 ∧ -(1 / 10) ≤ (tgt r 1 0 u j).2) ∧ ¬ Over r 1 0 (t + 1) ∧
      UnderTeam hue 3 4 ∧ r.Looks t (4 : Fin 7) ∧ plc r 1 0 t (3 : Fin 7) = sig 7 (palette hue).card 0 Z (plc r 1 0 t (4 : Fin 7)).1 1 ∧ tgt r 1 0 t (3 : Fin 7) = plc r 1 0 t (3 : Fin 7) ∧
      (∀ j : Fin 7, j ≠ 2 → j ≠ 3 → (plc r 1 0 t j).2 = Z ∧ Z - 1 / 100 ≤ (tgt r 1 0 t j).2 ∧ (tgt r 1 0 t j).2 ≤ Z) ∧ (tgt r 1 0 (t + 1) (4 : Fin 7)).2 = Z - 1 - 1 / 2 ∧
      (plc r 1 0 t (2 : Fin 7)).2 = rowOf hue Z 2 ∧ (tgt r 1 0 t (2 : Fin 7)).2 = row 0 2 ∧
      ¬ ∃ B, ((plc r 1 0 t (2 : Fin 7)).2 = Z ∧ B ≤ (tgt r 1 0 t (2 : Fin 7)).2 ∧ (tgt r 1 0 t (2 : Fin 7)).2 ≤ Z) ∨ Dn hue (plc r 1 0 t) (tgt r 1 0 t) Z 2 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := numbers
  have hZ : Z = D 1 - D 2 := rfl
  have hW : W = Z - 1 / 100 := rfl
  have r1 : row Z 1 = Z - 3 / 2 := by unfold row; push_cast; ring
  have r2 : row 0 2 = 0 - 5 / 2 := by unfold row; push_cast; ring
  have c2 : |((-C 2, 0 - D 2) : ℝ × ℝ).1| = C 2 := crew_abs (by linarith)
  have c1 : |((-C 1, 0 - D 2) : ℝ × ℝ).1| = C 1 := crew_abs (by linarith)
  have a1 : |((C 1, Z - D 1) : ℝ × ℝ).1| = C 1 := abs_of_pos (by linarith)
  have z0 : |((0, Z) : ℝ × ℝ).1| < 2 / 5 := by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have zero : ∀ j, j ≠ 3 → hts 0 0 0 j = 0 := fun j hj => all (P := fun _ t => t = 0) rfl rfl (fun _ _ _ _ => rfl) j hj
  obtain ⟨r₃, N₂, N₃, N₄, u, N₆, g₃, O₃, u0, u3, uL, ub, uv, ua, m₃, F₃⟩ := crew_called h0 h1 (β := 1) le_rfl (by norm_num)
  rw [one_mul] at m₃ ua
  have iN := O₃.le₁.trans O₃.le₂
  have i₆ : N₂ ≤ N₆ := by omega
  -- the level falls to `Z`
  obtain ⟨r₄, N₇, g₄, E₄, m₄, d4⟩ := chain_ext odd7 two_hues h0 (crew_level h0.le h1)
    (crew_box (by rw [c2]; linarith) (by rw [c2]; linarith) fun j _ hj => by rw [zero j hj]; exact ⟨by linarith, le_rfl⟩) g₃ i₆ F₃ m₃
  have F₄ : Fr (r₄.state N₂) := by rw [E₄.old _ i₆]; exact F₃
  -- the sound view of the leader
  set xc := st (-C 1, 0 - D 2) (hts (Z - 3 / 2) Z Z) with hxc
  set yc := st (-C 1, 0 - D 2) (hts (0 - 5 / 2) Z W) with hyc
  obtain ⟨step, snd⟩ := part_home
  have hcc : Cells xc (Equiv.refl _) := st_cells (by rw [c1]; linarith)
  obtain ⟨Q, hQ⟩ := sight_ex xc hue 3 (xc 3).2
  have go2 := dest_grid odd7 seven two_hues twice hcc hQ (step Q hQ)
  have e02 : Z - (0 - D 2) + (xc 3).2 = Z := by show Z - (0 - D 2) + (0 - D 2) = Z; ring
  simp only at go2
  rw [e02] at go2
  have dh : CrewBox (0 - 5 / 2) (xc, st (0, Z) (hts (0 - 5 / 2) Z W)) := crew_box (by rw [c1]; linarith) z0 crew_at_level
  obtain ⟨r₅, N₈, g₅, E₅, m₅, k, k1, k2, kL, kv, -, -, -⟩ := look_ext (O := CrewBox (0 - 5 / 2)) (i := 3) (z := (0, Z)) (d := (0, Z)) (β := 1) odd7 g₄ m₄ rfl go2 zero_le_one le_rfl
    (by unfold partWay; exact Prod.ext (by simp) (by simp)) (.inl rfl) upd_lead d4 dh
  have j4 := E₄.le
  have F₅ : Fr (r₅.state N₂) := by rw [E₅.old _ (i₆.trans j4)]; exact F₄
  -- the leader goes home and to the signal point of robot 4
  have c5 : Relation.ReflTransGen (Go hue δ (CrewBox (0 - 5 / 2))) (xc, st (0, Z) (hts (0 - 5 / 2) Z W)) _ :=
    (Relation.ReflTransGen.single ⟨by
      have := move_full (col := hue) (q := δ) xc (st (0, Z) (hts (0 - 5 / 2) Z W)) 3 (t := (0, Z)) rfl
      rwa [upd_lead] at this, crew_box z0 z0 crew_at_level⟩).trans crew_out
  obtain ⟨r₆, N₉, g₆, E₆, m₆, d6⟩ := chain_ext odd7 two_hues h0 c5 dh g₅ ((i₆.trans j4).trans E₅.le) F₅ m₅
  -- the *Look* of robot 4
  have hc := st_cells (h := hts (Z - 3 / 2) Z Z) (by rw [a1]; linarith : |((C 1, Z - D 1) : ℝ × ℝ).1| ≤ 1 / 2)
  have hl' := st_leads (h := hts (Z - 3 / 2) Z Z) (by rw [a1]; linarith : |((C 1, Z - D 1) : ℝ × ℝ).1| ≤ 1 / 2)
  have e4 : st (C 1, Z - D 1) (hts (Z - 3 / 2) Z Z) 4 = (seat 4, Z) := st_f (by decide)
  have good : ∀ j, j ≠ 3 → hts (Z - 3 / 2) Z Z j = rowOf hue Z j ∨ hts (Z - 3 / 2) Z Z j = Z :=
    all (P := fun j t => t = rowOf hue Z j ∨ t = Z) (.inl (row_low (.inl rfl) Z).symm) (.inr rfl) fun _ _ _ _ => .inr rfl
  obtain ⟨Q', hQ'⟩ := sight_ex (st (C 1, Z - D 1) (hts (Z - 3 / 2) Z Z)) hue 4 (st (C 1, Z - D 1) (hts (Z - 3 / 2) Z Z) 4).2
  have hg := obeys_any (σ := 1) (Ξ := Z) (k := 1) odd7 seven hc hl' (f := 4) (by decide) ⟨le_rfl, by rw [card_hue]; norm_num⟩
    (by rw [st_l, e4]; exact (sig_four Z 1).symm) (by rw [e4, r1]; exact ⟨by simp only; linarith, le_rfl⟩)
    (fun j hj hj4 => by
      rw [st_f hj, e4]
      exact (good j hj).imp id fun h => ⟨h, by show ¬ |seat j| < |seat 4|; rw [seat_four, abs_one]; exact near_two j hj⟩)
    ⟨0, by decide, by decide, by rw [rk_hue]; decide⟩ hQ'
  have go4 := (dest_grid odd7 seven two_hues twice hc hQ' hg).trans (congrArg (pt _) (sub_add_cancel (row Z 1) (st (C 1, Z - D 1) (hts (Z - 3 / 2) Z Z) 4).2))
  have u4 : Function.update (st (C 1, Z - D 1) (hts (0 - 5 / 2) Z W)) 4 (seat 4, row Z 1) = st (C 1, Z - D 1) (hts (0 - 5 / 2) (row Z 1) W) := by
    refine upd_st (by decide) rfl fun j h4 h3 => ?_
    by_cases h2 : j = 2
    · subst h2; rfl
    · rw [hts_g j h2 h3 h4, hts_g j h2 h3 h4]
  obtain ⟨r₇, N, g₇, E₇, -, t, t1, t2, tL, tv, tn, tb, -⟩ := look_ext (O := fun _ => True) odd7 g₆ m₆ (i := 4)
    (show st (C 1, Z - D 1) (hts (0 - 5 / 2) Z W) 4 = st (C 1, Z - D 1) (hts (Z - 3 / 2) Z Z) 4 from rfl) (d := (seat 4, row Z 1)) (z := (seat 4, row Z 1)) go4 (β := 1) zero_le_one le_rfl
    (by unfold partWay; exact Prod.ext (by simp) (by simp)) (.inl rfl) u4 trivial trivial
  obtain ⟨r, hr, sr, ev⟩ := fair_run g₇ N
  have j5 := E₅.le
  have j6 := E₆.le
  have j7 := E₇.le
  have s6 : ∀ v ≤ N₉, r.state v = r₆.state v := fun v h => (sr v (h.trans j7)).trans (E₇.old v h)
  have s5 : ∀ v ≤ N₈, r.state v = r₅.state v := fun v h => (s6 v (h.trans j6)).trans (E₆.old v h)
  have s4 : ∀ v ≤ N₇, r.state v = r₄.state v := fun v h => (s5 v (h.trans j5)).trans (E₅.old v h)
  have s3 : ∀ v ≤ N₆, r.state v = r₃.state v := fun v h => (s4 v (h.trans j4)).trans (E₄.old v h)
  have O := O₃.congr fun v hv => s3 v (by omega)
  obtain ⟨s, sN, hE, hρ, hl, hw, hD, -⟩ := O.entry h0 hr
  have i4 : s ≤ N₄ := sN.trans iN
  obtain ⟨e, Fx⟩ := SevenOddPrice.entry_fix (w := World seven twice first_inj) hr odd7 seven two_hues hE hl
  obtain ⟨op, high⟩ := crew_none (t := u) O h0 hr hE hl i4 fun v v1 v2 => by rw [s3 v (by omega)]; exact ub v v1 v2
  have es := (crew_early O h0 hr hE ⟨e, fun u hu => (Fx u hu).2⟩ le_rfl i4).2
  -- all states after the *Look* of robot 2
  have box : ∀ v, u < v → v ≤ t → CrewBox (0 - 5 / 2) (vis (r.state v)) := fun v v1 v2 => by
    rcases le_total v N₆ with h | h
    · rw [s3 v h, ua v v1 h]
      exact crew_box (by rw [c2]; linarith) (by rw [c2]; linarith) fun j _ hj => by rw [zero j hj]; exact ⟨by linarith, le_rfl⟩
    rcases le_total v N₇ with h' | h'
    · rw [s4 v h']; exact E₄.ok v h h'
    rcases le_total v N₈ with h'' | h''
    · rw [s5 v h'']; exact E₅.ok v h' h''
    rcases le_total v N₉ with h3 | h3
    · rw [s6 v h3]; exact E₆.ok v h'' h3
    · rw [sr v (by omega), tb v h3 v2]; exact d6
  have hut : u < t := by omega
  have su : s ≤ u := i4.trans u0
  have opened : ∀ v, s ≤ v → v ≤ t → ¬ Over r 1 0 v ∧ ∀ j : Fin 7, j ≠ 2 → j ≠ 3 → -(1 / 10) ≤ (plc r 1 0 v j).2 ∧ -(1 / 10) ≤ (tgt r 1 0 v j).2 := fun v v1 v2 => by
    rcases Nat.lt_or_ge u v with h | h
    · exact ⟨crew_box_open (Fx v v1).2 (box v h v2), (crew_box_high (box v h v2)).2⟩
    · refine ⟨op v v1 h, fun j j2 j3 => ⟨?_, high v v1 h j j3⟩⟩
      rcases le_total v N₄ with h' | h'
      · rw [(crew_early O h0 hr hE ⟨e, fun u hu => (Fx u hu).2⟩ v1 h').2 j]; norm_num
      · exact ((crew_box_high (b := 0) (by rw [s3 v (by omega)]; exact ub v h' h)).2 j j2 j3).1
  -- the state `Held`
  have looks : r.Looks k (3 : Fin 7) := ⟨(ev k (by omega)).trans ((E₇.evs k (by omega)).trans ((E₆.evs k k2).trans kL.1)), by rw [s5 k k2.le]; exact kL.2⟩
  have Vk : vis (r.state k) = (xc, yc) := by rw [s5 k k2.le]; exact kv
  have gd : SevenRowRest.Good r 1 0 k (3 : Fin 7) := ⟨.inl looks, .inr (by
    show SevenMixed.Snd hue (vis (r.state k)).1 3
    rw [Vk]; exact snd)⟩
  have hx : ∃ v, N₄ ≤ v ∧ SevenRowRest.Good r 1 0 v (3 : Fin 7) := ⟨k, by omega, gd⟩
  obtain ⟨p1, p2⟩ := Nat.find_spec hx
  have p3 : Nat.find hx ≤ k := Nat.find_min' hx ⟨by omega, gd⟩
  have p4 : ∀ v, N₄ ≤ v → v < Nat.find hx → ¬ SevenRowRest.Good r 1 0 v (3 : Fin 7) := fun v h h' hG => Nat.find_min hx h' ⟨h, hG⟩
  generalize Nat.find hx = t₁ at p1 p2 p3 p4
  have pend : ∃ f : Fin 7, f ≠ 3 ∧ aimsAt r 1 0 t₁ f ≠ placesAt r 1 0 t₁ f := by
    have key : ∃ b, CrewBox b (vis (r.state t₁)) := by
      rcases Nat.lt_or_ge u t₁ with h | h
      · exact ⟨_, box t₁ h (by omega)⟩
      · exact ⟨0, by rw [s3 t₁ (by omega)]; exact ub t₁ p1 h⟩
    obtain ⟨b, L, M, h, e', -, -, hh⟩ := key
    refine ⟨0, by decide, fun h' => ?_⟩
    have h' : (vis (r.state t₁)).2 0 = (vis (r.state t₁)).1 0 := h'
    rw [e'] at h'
    simp only at h'
    rw [st_f (by decide), st_f (by decide)] at h'
    have h3 : W = h 0 := congrArg Prod.snd h'
    linarith [(hh 0 (by decide) (by decide)).1]
  have Vt : vis (r.state t) = _ := (congrArg vis (sr t t2.le)).trans tv
  have Vn : vis (r.state (t + 1)) = _ := (congrArg vis (sr (t + 1) t2)).trans tn
  have ex : plc r 1 0 t = st (C 1, Z - D 1) (hts (Z - 3 / 2) Z Z) := congrArg Prod.fst Vt
  have ey : tgt r 1 0 t = st (C 1, Z - D 1) (hts (0 - 5 / 2) Z W) := congrArg Prod.snd Vt
  have ez : tgt r 1 0 (t + 1) = st (C 1, Z - D 1) (hts (0 - 5 / 2) (row Z 1) W) := congrArg Prod.snd Vn
  have x2 : (plc r 1 0 t (2 : Fin 7)).2 = Z - 3 / 2 := by rw [ex, st_f (by decide)]; rfl
  have y2 : (tgt r 1 0 t (2 : Fin 7)).2 = 0 - 5 / 2 := by rw [ey, st_f (by decide)]; rfl
  have low : (tgt r 1 0 (u + 1) (2 : Fin 7)).2 = row 0 2 := by
    rw [r2]; exact (crew_box_high (box (u + 1) (Nat.lt_succ_self u) hut)).1
  refine ⟨r, hr, s, t₁, u, t, i4.trans p1, by omega, hut, hE, hρ, ⟨hl, hw, ⟨N₄, i4, p1, hD, .inr ⟨?_, p2, p4⟩⟩, pend⟩,
    ⟨su, by decide, fun v v1 v2 j hj => by rw [es j]; linarith [high v v1 v2 j hj], by rw [low, es, r2]; norm_num⟩, low, opened, ?_, crew_hue (by decide),
    ⟨(ev t t2).trans tL.1, by rw [sr t t2.le]; exact tL.2⟩, ?_, by rw [ex, ey]; rfl, fun j j2 j3 => ?_, ?_, by rw [x2, row_low (.inl rfl)], by rw [y2, r2], ?_⟩
  · show ((vis (r.state N₄)).1 3).1 ≠ 0
    rw [O.stop]; show -C 2 ≠ 0; linarith
  · exact crew_st_open (Fx (t + 1) (by omega)).2 Vn (by rw [a1]; linarith) (by show W ≠ Z; linarith) (by show W ≠ Z; linarith) (by show Z - 1 / 2 < Z; linarith)
  · rw [ex]; exact (sig_four Z 1).symm
  · rw [ex, ey, st_f j3, st_f j3]
    refine ⟨all (a := Z - 3 / 2) (P := fun j t => j ≠ 2 → t = Z) (fun h => absurd rfl h) (fun _ => rfl) (fun _ _ _ _ _ => rfl) j j3 j2,
      all (a := 0 - 5 / 2) (P := fun j t => j ≠ 2 → Z - 1 / 100 ≤ t ∧ t ≤ Z) (fun h => absurd rfl h) (fun _ => ⟨by linarith, le_rfl⟩) (fun _ _ _ _ _ => ⟨by linarith, by linarith⟩) j j3 j2⟩
  · rw [ez, st_f (by decide)]; show row Z 1 = _; rw [r1]; ring
  · rintro ⟨B, ⟨h, -⟩ | ⟨h, -⟩⟩
    · rw [x2] at h; linarith
    · have h := congrArg Prod.snd h
      rw [x2, y2] at h; linarith

/-- **`Team` does not follow from an `Entry`, and without it `Others` can fail as well.**  The run of `SevenOddPended.raised_signal`: robot `2` is the only follower of its colour, so `Team` holds for no follower; robot `4` *Looks* at a signal for the wrong
rank while robot `2` is on the level with a target above it.  Here `crew_rest` applies if the target of robot `4` is the first low one, for all robots but `2` rest. -/
theorem crew_team_fails (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Run seven SevenOddPended.tint_twice first_inj δ, EAdmitted (axesAt δ) (World seven SevenOddPended.tint_twice first_inj).1 r ∧ ∃ s t, s ≤ t ∧ Entry r 1 0 s ∧ Leads (plc r 1 0 s) 0 (3 : Fin 7) ∧
      (∀ f : Fin 7, ¬ UnderTeam SevenOddPended.tint 3 f) ∧
      (∀ u, s ≤ u → u ≤ t → ¬ Over r 1 0 u ∧ (plc r 1 0 s (4 : Fin 7)).2 ≤ (plc r 1 0 u (4 : Fin 7)).2 + 1 / 10) ∧ r.Looks t (4 : Fin 7) ∧ ¬ Alone SevenOddPended.tint 3 4 ∧
      plc r 1 0 t (3 : Fin 7) = sig 7 (palette SevenOddPended.tint).card 0 (-(2 / 25)) (plc r 1 0 t (4 : Fin 7)).1 2 ∧ (∀ j : Fin 7, j ≠ 3 → (plc r 1 0 t j).2 = -(2 / 25)) ∧
      (∀ j : Fin 7, j ≠ 2 → tgt r 1 0 t j = plc r 1 0 t j) ∧ -(2 / 25) < (tgt r 1 0 t (2 : Fin 7)).2 := by
  obtain ⟨r, hr, s, t, st, hE, -, hl, hO, hL, a4, a2, -, -, hs, x4, hx, hy, y2⟩ := SevenOddPended.raised_signal (p := -(2 / 25)) (v := -(2 / 25)) h0 h1 (by norm_num) le_rfl (by norm_num)
  refine ⟨r, hr, s, t, st, hE, hl, fun f Q => crew_alone Q (by decide) a2, hO, hL, a4, hs, fun j j3 => ?_, hy, by rw [y2]; norm_num⟩
  by_cases j4 : j = 4
  · rw [j4]; exact x4
  · exact hx j j3 j4

end two

end none

end SevenOddCrew
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
