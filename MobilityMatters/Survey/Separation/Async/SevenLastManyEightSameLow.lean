module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightSameApart

/-!
# Even teams, eight robots, C1 with three or more colours: the state `SameApartLow` does not occur

Hub task 8067, after 8046 (`SevenLastManyEightSameApart.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); never the
printed algorithm.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Item (1): `SameApartLow` is impossible at the first last step after a rest of an open run, for every even `n ≥ 8`.  So from the first case of `HomeState`, the
one in which `g` reads its own colour, the start is over in time or the state goes to `HomeRayLeft`, and the residual is only the second case.  Items (2) (`NextState` in the second case without `NextLevel`) and (3) (`LeaderLeft`) stay OPEN.**

`t` is the first last step after a rest `s₀`; `g` is called at `t` and reads the colour `a` and the level `X`; in the first case `a` is the colour of `g`.  `κ` is the number of colours, `a` is the last one, and `Y = X - (κ + 1/2)` is its row.
`SameApartLow` says: the nearest follower `h` of the other half has the colour `a`, rests, and is under `Y` by at most `1/4`; the targets in the half of `g` are `Y`; and a follower `q` of the other half, of another colour, has a target under `Y`.

## The argument (`sameLow_never`)

Let `ν` be the nearest follower of the half of `g`.  It is not `g`, and it is on its row for `X` at `t`.  Let `k` be another follower of this half, not `g`.  Then `q` and `k` are pending.

1. **The last call of `q`**, at `x₁` for a level `L₁`.  A call for `L₁` gives a target of at least `L₁ - (κ + 1/2)`, also if the scheduler cuts the move short.  The target is under `Y`, so `L₁ < X`.  At `x₁` the follower `h` is on its row for `L₁`, and it only falls, so `L₁ ≥ X - 1/4`.
2. **The last call of `k`**, at `x₂` for a level `L₂`.  At `x₂` the follower `ν` is on its row for `L₂`, and it only falls to its row for `X`, so `L₂ ≥ X`; the target of `k` is `Y`, so `L₂ ≤ X`.  So `L₂ = X`, and `ν` is at its last place from `x₂` on.
3. **`x₂ < x₁`.**  The gate of `k` sees the other half too (`call_sees` of `SevenLastHueLast.lean`): at `x₂` the follower `h` is not under its row for `X`.  At `x₁` it is.
4. **The gate of `q`** sees the half of `g` for the level `L₁`.  `ν` is on its row for `X`, so it is not at `L₁` and not on its row for `L₁`.  Then the leader is exactly at the signal point of `ν` for `L₁`.
5. **The leader is not there** (`sameLow_gone`): after a call of a follower beside `ν` it is in the disc under `X`, or at a signal point for a true rank under `X`, or at the point of the first call beside `ν` (`spots` of `SevenLastHueLast.lean`).

## Status

*Duo* is `D : Duo` (even team, two leaders `l`, `l'` on the bases `b`, `b'`).  *Open* is `O : Opn` (Duo, `hF : IsFrame`, not over up to `T`).  *Low* is `hH : Low` with the bound `H`.  *Rest* is `still` (all targets are the places at `s₀`), `st : s₀ ≤ t`, `JK` (`Indoors` and
`LooseOrder` from `s₀` to `t`) and `first` (no last step from `s₀` to before `t`).  *Sizes* is `hN`, `hJ` (`N`, `J` large for `H`, `κ`, `δ / α`).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`sameLow_never`** | Open, `n8 : 8 ≤ n`, Low, `hN`, `hE` (`N + 3` epochs from `t` to `T`), Rest, `S : HomeState`, `ag : a = col g`, `home` (the leader `p'` is on `b'` at `t`), `last` (`a` is the last colour) | PROVED here: not `SameApartLow` at `t` |
| **`over_or_sameLow`** | Duo, `n8 : n = 8`, `hF`, Low, Sizes (with `H + 1`), `K : RestRooted` at `s`, `W : HomeLed`, `c3 : 3 ≤ κ`, `sameLowEpochs` epochs from `s` | PROVED here, over time: over, or `LeaderLeft`, or `SameLowLeft`, or `HomeRayLeft`; the last three are OPEN |
| **`sameLow_of_apart`** | Duo, `n8 : 8 ≤ n`, `hF`, Low, Sizes, `K : RestRooted` at `s`, `h : SameApartLeft` from `s`, `leftEpochs + (N + 3)` epochs from `s` | PROVED here, over time: over, or `SameLowLeft` |
| **`SameLowLeft.old`** | the new residual | PROVED here: containment in `SameApartLeft` |
| **`sameLow_gone`** | `F : Flow`, `three` (a third follower beside the nearest), `nn` (no target of the leader outside), `hq`, `qν` (`q` is a follower of the half, not `ν`), `h0`, `xu`, `ut` (`s₀ ≤ x < u ≤ t`), `hc` (a call of `q` at `x`), `low` (`L` is under the level for which `ν` is on its row at `u`) | PROVED here, numbers |
| `sameLow_last` | Duo, `S : Side`, `st`, `hf` (`f` is in the half), `hi` (`f` is a follower), `old` (its target is under its place at `t`) | PROVED here: `f` was called at some `x` in `s₀ ≤ x < t` for this target |
| `SameLowState`, `SameLowLeft`, `sameLowEpochs` | | DEFINED |
| `NextState` in the second case without `NextLevel` (item 2), which is `SameLowLeft` | | OPEN |
| `LeaderLeft` (item 3) | | OPEN |

What `SameLowLeft` takes out of `SameApartLeft` is the whole first case: it is impossible in an open run, so the start is over in time.  No search and no simulation was made for this file; everything is a proof.
The first step of `sameLow_gone` (the first call beside `ν`) is as in `sameApart_floor` of task 8046, and the use of `over_or_left_root` as in `sameApart_over_or_floor` there; no run is repeated.

## Not covered here

* **`SameLowLeft`**: `NextState` in the second case (`a` is not the colour of `g`) without `NextLevel` (item 2).  Nothing new is proved about it: neither that the start is over from it in time, nor that a run reaches it.
* **`LeaderLeft`** (item 3).
* **`HomeRayLeft`**: the states of the first case with `NextLevel` go there or are over in time.  So it is not proved that the whole first case is over; `CallRayLeft` and the later forms are of other tasks.
* `SameApartLow` at other times than the first last step after a rest, in a run that is over, or if `a` is not the last colour.
* Two colours only (`κ ≤ 2`) at C1; `Bunch`; the floor for the exception of `Floors` (task 7909).
* Whether `SameLast` without `NextLevel` is reached with `v < 0`, or with a follower `h` that is not at rest (task 8046); by `over_or_sameLow` such a run is over in time or goes to `HomeRayLeft`.
* `over_or_sameLow` is for `n = 8` only; `n ≥ 10` needs the state `HomeState` there.
* Two or more wearers outside `HomeLed`; colours that are not `Graded`; starts that are not `RestRooted`.
* An admitted run that is never over: none is given and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals of the leaders on p. 188), of which this is a revision.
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

namespace SevenLastManyEightSameLow

/-! ## 1. One half in numbers: the leader does not come back to the signal point of the nearest follower -/

section numbers

open SevenLastHomeInside (Cal Flow)
open SevenLastManyStates (same_point)
open SevenLastHueLast (spots)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x u : ℕ} {L z' : ℝ}

/-- **After a call of a follower `q` beside the nearest one `ν`, the leader is never at the signal point of `ν` for a level `L` lower than the one for which `ν` is on its row.**  By `spots` it is in the disc under this higher level,
or at a true signal point for it, or at the point of the first call beside `ν`. -/
theorem sameLow_gone (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P' w) (hq : q ∈ H) (qν : q ≠ ν)
    (h0 : s₀ ≤ x) (xu : x < u) (ut : u ≤ t) (hc : Cal H ρ κ M C S q (y x) (P x) (v x) (z (x + 1) q)) (low : L < y u ν + ρ ν) : ¬ (P u = A ν ∧ v u = L - d ν) := by
  rintro ⟨eP, ev⟩
  -- the first call of a follower beside `ν`
  have hex : ∃ x, s₀ ≤ x ∧ x < u ∧ ∃ f ∈ H, f ≠ ν ∧ Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f) := ⟨x, h0, xu, q, hq, qν, hc⟩
  obtain ⟨x0, x1, f₀, hf₀, f0ν, hc₀⟩ := Nat.find_spec hex
  have before : ∀ w, s₀ ≤ w → w < Nat.find hex → ∀ g ∈ H, g ≠ ν → ¬ Cal H ρ κ M C S g (y w) (P w) (v w) (z (w + 1) g) := fun w h1 h2 g hg gν hc =>
    Nat.find_min hex h2 ⟨h1, by omega, g, hg, gν, hc⟩
  generalize Nat.find hex = x₀ at x0 x1 hc₀ before
  obtain ⟨L₀, k₀, k1, k2, e1, e2, oth, near, -, -⟩ := id hc₀
  have rest : ∀ g ∈ H, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ x₀ → y w g = y s₀ g := fun g hg gν w h1 h2 =>
    (F.still hg le_rfl h1 (F.root.2 g hg) (by omega) fun w' h3 h4 => (F.foll w' h3 (by omega) g hg).resolve_right (before w' h3 (by omega) g hg gν)).1
  have own := F.sg.own ν F.mem
  obtain ⟨A0, d0, -, -⟩ := F.sg.nums F.mem
  have nm := F.fan.norm ν F.mem
  rcases (spots F three nn hf₀ f0ν x0 (by omega) hc₀ rest k1 k2 e1 e2 oth (near ν F.mem (F.min f₀ hf₀ f0ν)) u x1.le ut).1 with ⟨h, h1, h2, -, h3⟩ | ⟨g, hg, h1, h2⟩ | ⟨h1, -⟩
  · rw [ev] at h2
    rw [eP] at h3
    nlinarith
  · rw [eP, own.1, (F.sg.own g hg).1] at h1
    obtain ⟨rfl, -⟩ := same_point F.fan F.sg F.mem hg (F.sg.rk1 ν F.mem) (F.sg.rkM ν F.mem) (F.sg.rk1 g hg) (F.sg.rkM g hg) h1
    linarith
  · rw [eP, own.1, e1] at h1
    exact f0ν (same_point F.fan F.sg F.mem hf₀ (F.sg.rk1 ν F.mem) (F.sg.rkM ν F.mem) k1 k2 h1).1.symm

end numbers

open SevenSeenService (halfOf mem_half below far same_half)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastManyStates (Side side_of)
open SevenLastManyHuesSmall (rung_of_call)
open SevenLastHueLast (call_sees)
open SevenLastManyLeader (LeaderLeft)
open SevenLastOutsideOld (RestRooted)
open SevenLastPending (leftEpochs)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenOver (offs_self)
open SevenLoosePending (team_le)
open SevenLastManyEightTwoWear (HomeLed HomeState apart in_half)
open SevenLastManyEightHomeNext (HomeNextWith NextLevel HomeRayLeft)
open SevenLastManyEightHomeState (half_floor)
open SevenLastManyEightSameMeets
open SevenLastManyEightSameApart

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f p p' ν : Fin w.1.n} {a : Fin w.1.m} {s₀ s t T T' N J : ℕ} {H X : ℝ}

/-! ## 2. The last call of a pending follower -/

/-- **A follower whose target is lower than its place was called after the rest `s₀`**, and its last call gave it this target. -/
theorem sameLow_last (D : Duo r α c e b b' l l') (S : Side r α c β p ν s₀ t) (st : s₀ ≤ t) (hf : f ∈ halfOf (plc r α c s₀) β) (hi : ∀ u, Inner w.1.n (plc r α c u f).1) (old : (tgt r α c t f).2 < (plc r α c t f).2) :
    ∃ x, s₀ ≤ x ∧ x < t ∧ SevenLooseCut.Called r α c x f ∧ (tgt r α c (x + 1) f).2 = (tgt r α c t f).2 := by
  have F := S.flow
  have all : ∀ u, s₀ ≤ u → u ≤ t → (tgt r α c u f).2 = (plc r α c s₀ f).2 ∨ ∃ x, s₀ ≤ x ∧ x < u ∧ SevenLooseCut.Called r α c x f ∧ (tgt r α c (x + 1) f).2 = (tgt r α c u f).2 := by
    intro u h
    induction u, h using Nat.le_induction with
    | base => exact fun _ => .inl (F.root.2 f hf)
    | succ u h ih =>
      intro h1
      by_cases h2 : (tgt r α c (u + 1) f).2 = (tgt r α c u f).2
      · rw [h2]
        exact (ih (by omega)).imp_right fun ⟨x, i1, i2, i3⟩ => ⟨x, i1, by omega, i3⟩
      · refine .inr ⟨u, h, Nat.lt_succ_self u, ?_, rfl⟩
        rcases D.one u f with ⟨-, -, -, -, h3⟩ | ⟨hl, -⟩
        · exact absurd (by rw [h3]) h2
        · exact ⟨hi u, hl, fun h => h2 (by rw [h, (D.look hl).1])⟩
  refine (all t st le_rfl).resolve_left fun h => ?_
  have h1 : (plc r α c t f).2 ≤ (plc r α c s₀ f).2 := F.anti hf le_rfl st le_rfl
  linarith

/-! ## 3. `SameApartLow` does not occur -/

/-- **`SameApartLow` is impossible** at the first last step `t` after a rest `s₀`, in an open run, if `a` is the last colour.  The follower `q` with a target under the row `Y` of `a` was called last at a level `L₁ < X`.  A follower `k` of
the half of `g` was called last at the level `X`, and before that, since the nearest follower `h` of the other half was still on or over its row for `X`.  At the call of `q` the nearest follower `ν` of the half of `g` is at its last place, between
the level `L₁` and its row for it.  So the gate of `q` is open only if the leader is at the signal point of `ν` for `L₁`, and there it is not, by `sameLow_gone`. -/
theorem sameLow_never (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) t T)
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (S : HomeState r α c b b' p p' g a X t) (ag : a = w.1.col g) (home : (plc r α c t p').1 = b') (last : ∀ i, w.1.col i ≠ a → rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) a) : ¬ SameApartLow r α c p' g a X t := by
  intro K
  unfold SameApartLow at K
  rw [home] at K
  obtain ⟨h, hh, hmin, ⟨ch, -⟩, ⟨y1, y2⟩, all, q, hq, cq, ql⟩ := K
  have D := O.duo
  have tT := epochs_le hE
  obtain ⟨ν', S₂⟩ := side_of O n8 hH hN hE st still JK first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN hE st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  have sink := (JK t st le_rfl).2.loose.sink
  have tm₀ := team_le D ((JK s₀ le_rfl st).1.all D)
  have tm := team_le D ((JK t st le_rfl).1.all D)
  obtain ⟨n1, m1, -⟩ := half_floor D S₁ tm₀ tm st sink X
  obtain ⟨n2, m2, -⟩ := half_floor D S₂ tm₀ tm st sink X
  have hs : ∀ {γ i}, i ∈ halfOf (plc r α c t) γ → i ∈ halfOf (plc r α c s₀) γ := fun {γ i} => by rw [same_half tm₀ tm, mem_half]; exact id
  have inn : ∀ {γ i}, i ∈ halfOf (plc r α c t) γ → ∀ u, Inner w.1.n (plc r α c u i).1 := fun {γ i} hi u => D.inner u (SevenLooseHalt.inner_of tm (mem_half.1 hi).1)
  obtain rfl : ν' = h := by
    by_contra hne
    exact lt_asymm (m2 h hh (Ne.symm hne)) (hmin ν' n2 hne)
  obtain ⟨-, -, ⟨k₀, hk₀, near₀⟩, -⟩ := S.cases.resolve_right fun h => h.1 ag
  have νg : ν ≠ g := fun h => by
    subst h
    by_cases h1 : k₀ = ν
    · rw [h1] at near₀; exact lt_irrefl _ near₀
    · exact lt_asymm near₀ (m1 k₀ hk₀ h1)
  -- another follower of the half of `g`
  obtain ⟨k, hk, kν, kg⟩ : ∃ k ∈ halfOf (plc r α c t) b, k ≠ ν ∧ k ≠ g := by
    obtain ⟨i, j, ⟨hi, hj⟩, ij, iν, jν⟩ := sameApart_others D tm n8 (D.lead t).1 ν
    by_cases ig : i = g
    · exact ⟨j, hj, jν, fun h => ij (ig.trans h.symm)⟩
    · exact ⟨i, hi, iν, ig⟩
  -- `a` is the last colour
  have hκ : (rk (palette w.1.col) a : ℝ) = (palette w.1.col).card := by
    obtain ⟨z, hz⟩ := sameMeets_top w g
    by_cases za : w.1.col z = a
    · rw [za] at hz; exact_mod_cast hz
    · have h1 := last z za
      have h2 : rk (palette w.1.col) a ≤ (palette w.1.col).card := rk_le _ _
      omega
  have eY : row X (rk (palette w.1.col) a) = X - ((palette w.1.col).card + 1 / 2) := by unfold row; rw [hκ]
  have bh : below w.1.col ν' = (palette w.1.col).card + 1 / 2 := by unfold below; rw [ch, hκ]
  have rows : ∀ i, w.1.col i ≠ a → row X (rk (palette w.1.col) a) < rowOf w.1.col X i := fun i hi => by
    have : (rk (palette w.1.col) (w.1.col i) : ℝ) < rk (palette w.1.col) a := by exact_mod_cast last i hi
    unfold rowOf row; linarith
  have rows' : ∀ i, rowOf w.1.col X i = X - below w.1.col i := fun i => rfl
  have qh : q ≠ ν' := fun h => cq (by rw [h]; exact ch)
  have yν : (plc r α c t ν).2 = X - below w.1.col ν := (S.rows ν n1 νg).trans (rows' ν)
  have rν : 3 / 2 ≤ below w.1.col ν := (S₁.flow.sg.nums S₁.flow.mem).2.2.2
  -- `q` and `k` are pending
  have oq : (tgt r α c t q).2 < (plc r α c t q).2 := by
    rcases S.rows' q hq with h1 | ⟨-, h1, h2⟩
    · rw [h1]; linarith [rows q cq]
    · have hν' : w.1.col ν' = w.1.col p' := by
        rcases S.rows' ν' n2 with h3 | h3
        · have : rowOf w.1.col X ν' = row X (rk (palette w.1.col) a) := by unfold rowOf; rw [ch]
          linarith
        · exact h3.2.1
      exact absurd (h1.trans (hν'.symm.trans ch)) cq
  have tk : (tgt r α c t k).2 = row X (rk (palette w.1.col) a) :=
    (all k kg (SevenLooseHalt.inner_of tm (mem_half.1 hk).1)).2 fun h => apart D tm hk h rfl
  have ok : (tgt r α c t k).2 < (plc r α c t k).2 := by
    obtain ⟨-, -, -, f, hf, -, -, pend⟩ := S.cases.resolve_right fun h => h.1 ag
    exact S.olds k kg (mem_half.1 hk).1 (pend k kg (apart D tm hk hf) (mem_half.1 hk).1)
  obtain ⟨x₁, i0, i1, call₁, e₁⟩ := sameLow_last D S₂ st (hs hq) (inn hq) oq
  obtain ⟨x₂, j0, j1, call₂, e₂⟩ := sameLow_last D S₁ st (hs hk) (inn hk) ok
  obtain ⟨L₁, k₁, -, k1, -, -, n₁, land₁, -, -, see₁⟩ := call_sees O n8 tT S₁ S₂ i0 i1 (fun v h1 h2 => (JK v h1 h2).1) (hs hq) call₁
  obtain ⟨L₂, k₂, -, k2, -, -, n₂, land₂, -, -, see₂⟩ := call_sees O.symm n8 tT S₂ S₁ j0 j1 (fun v h1 h2 => (JK v h1 h2).1.symm) (hs hk) call₂
  have n₁ := n₁ qh
  have n₂ := n₂ kν
  have k1 : (k₁ : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k1
  have k2 : (k₂ : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
  -- the levels
  have lt₁ : L₁ < X := by rw [e₁] at land₁; linarith
  have ge₁ : X - 1 / 4 ≤ L₁ := by
    have : (plc r α c t ν').2 ≤ (plc r α c x₁ ν').2 := S₂.flow.anti S₂.flow.mem i0 i1.le le_rfl
    linarith
  have le₂ : L₂ ≤ X := by rw [e₂, tk] at land₂; linarith
  have fall₂ : (plc r α c t ν).2 ≤ (plc r α c x₂ ν).2 := S₁.flow.anti S₁.flow.mem j0 j1.le le_rfl
  have eq₂ : L₂ = X := by linarith
  -- the call of `k` is earlier
  have high : X - below w.1.col ν' ≤ (plc r α c x₂ ν').2 := by
    have h1 := see₂ ν' S₂.flow.mem
    rw [eq₂] at h1
    rcases h1 with h1 | h1 | h1
    · have h1 : (plc r α c x₂ ν').2 = X := h1
      have := (S₂.flow.sg.nums S₂.flow.mem).2.2.2
      linarith
    · exact h1.ge
    · exact h1.1
  have lt : x₂ < x₁ := by
    by_contra hle
    have : (plc r α c x₂ ν').2 ≤ (plc r α c x₁ ν').2 := S₂.flow.anti S₂.flow.mem i0 (not_lt.1 hle) j1.le
    linarith
  -- at the call of `q` the nearest follower of the half of `g` is at its last place
  have at₁ : (plc r α c x₁ ν).2 = X - below w.1.col ν := by
    have h1 : (plc r α c t ν).2 ≤ (plc r α c x₁ ν).2 := S₁.flow.anti S₁.flow.mem i0 i1.le le_rfl
    have h2 : (plc r α c x₁ ν).2 ≤ (plc r α c x₂ ν).2 := S₁.flow.anti S₁.flow.mem j0 lt.le i1.le
    linarith
  rcases see₁ ν S₁.flow.mem with h1 | h1 | ⟨-, -, h1, h2, -⟩
  · have h1 : (plc r α c x₁ ν).2 = L₁ := h1
    linarith
  · have h1 : (plc r α c x₁ ν).2 = L₁ - below w.1.col ν := h1
    linarith
  · exact sameLow_gone S₁.flow S₁.three S₁.nn (hs hk) kν j0 lt i1.le (rung_of_call D S₁ (hs hk) j0 j1 call₂) (L := L₁) (by show L₁ < (plc r α c x₁ ν).2 + below w.1.col ν; linarith) ⟨h1, h2⟩

/-! ## 4. The new residual: only the second case is left -/

/-- **The condition of the new residual**: `g` reads a colour `a` that is not its own, `LastState` of task 8008 holds, and `NextLevel` does not. -/
def SameLowState (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p p' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  LastState r α c p p' g a X t ∧ ¬ NextLevel r α c p p' g a X t ∧ a ≠ w.1.col g

/-- **What is left of `SameApartLeft`**: the second case. -/
def SameLowLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop := HomeNextWith r α c b b' l l' (SameLowState r α c) s T

/-- **Containment**: the new residual implies the one of task 8046. -/
theorem SameLowLeft.old (h : SameLowLeft r α c b b' l l' s T) : SameApartLeft r α c b b' l l' s T :=
  sameApart_mono (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, fun ag => absurd ag h.2.2⟩) le_rfl h

/-- **From a rest, every even `n ≥ 8`**: `SameApartLeft` is over in time, or it is the second case.  The first last step of the residual is the one of `SevenLastManyTrue.over_or_left_root`, which gives the way there from the rest. -/
theorem sameLow_of_apart (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (h : SameApartLeft r α c b b' l l' s T')
    (hE : r.EpochsBetween (leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + (N + 2 + 1)) s T) : (∃ u ≤ T, Over r α c u) ∨ SameLowLeft r α c b b' l l' s T' := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D n8 hF hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  -- the number of epochs is large, and Lean must not compute it
  generalize leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨s₁, s1, -, -, t₁, t0, tT, hL, first, -, way⟩ := (left T₁ (epochs_earlier h1 hE₁)).resolve_left fun ⟨u, hu, h⟩ => hO ⟨u, hu.trans (epochs_le hE₂), h⟩
  obtain ⟨t, st, tT', hL', first', home, g, a, X, call, V, c1, cases⟩ := h
  -- both speak of one time
  obtain rfl : t₁ = t := by
    rcases lt_trichotomy t₁ t with h5 | h5 | h5
    · rcases Nat.lt_or_ge t₁ s with h6 | h6
      · exact absurd hL (h4 t₁ t0 h6)
      · exact absurd hL (first' t₁ h6 h5)
    · exact h5
    · exact absurd hL' (first t (s1.trans (h1.trans st)) h5)
  have JK : ∀ v, s₁ ≤ v → v ≤ t₁ → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v := by
    rcases way with h5 | ⟨β, p, h5, h6⟩ | ⟨-, h5, -⟩
    · exact absurd ⟨g, call, fun β p hp => (home β p hp).1⟩ h5
    · exact absurd (home β p h5).2 h6
    · exact h5
  have JK' : ∀ v, s₀ ≤ v → v ≤ t₁ → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v := fun v h5 h6 => JK v (s1.trans h5) h6
  have first₀ : ∀ v, s₀ ≤ v → v < t₁ → ¬ LastStep r α c v := fun v h5 h6 => first v (s1.trans h5) h6
  have hE₃ := epochs_earlier tT hE₂
  refine .inr ⟨t₁, st, tT', hL', first', home, g, a, X, call, V, c1, ?_⟩
  rcases cases with ⟨S, F, q1, q2, q3⟩ | ⟨S, F, q1, q2, q3⟩
  · exact .inl ⟨S, F, q1, q2, fun ag => sameLow_never O n8 hH hN hE₃ t0 still JK' first₀ S ag (home b' l' (D.lead' t₁)).1 (q1.2 ag).1 (q3 ag)⟩
  · exact .inr ⟨S, F, q1, q2, fun ag => sameLow_never O.symm n8 hH.symm hN hE₃ t0 still (fun v h5 h6 => ⟨(JK' v h5 h6).1.symm, (JK' v h5 h6).2.symm⟩) first₀ S ag (home b l (D.lead t₁)).1 (q1.2 ag).1 (q3 ag)⟩

/-- The epochs of `over_or_sameLow`. -/
def sameLowEpochs (n κ : ℕ) (ρ H : ℝ) (J N : ℕ) (S : ℕ) : ℕ := leftEpochs n κ ρ H J N S + (N + 2 + 1) + sameApartEpochs n κ ρ H J N S

/-- **From a rest, eight robots, the class `HomeLed`, three colours or more**: the start is over in time, or `LeaderLeft`, or the second case `SameLowLeft`, or `HomeRayLeft`.  Nothing of the first case is left beside `HomeRayLeft`. -/
theorem over_or_sameLow (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (c3 : 3 ≤ (palette w.1.col).card) (hE : r.EpochsBetween (sameLowEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ SameLowLeft r α c b b' l l' s T ∨ HomeRayLeft r α c b b' e l l' s T := by
  obtain ⟨T₁, h1, h2⟩ := epochs_add _ hE
  rcases over_or_sameApart D n8 hF hH hN hJ K W c3 (epochs_earlier (epochs_le h1) h2) with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · rcases sameLow_of_apart D n8.ge hF hH (by linarith) (by linarith) K h h1 with ⟨u, h3, h4⟩ | h3
    · exact .inl ⟨u, h3.trans (epochs_le h2), h4⟩
    · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr h))

end SevenLastManyEightSameLow

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
