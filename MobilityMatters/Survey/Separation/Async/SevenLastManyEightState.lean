module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEight

/-!
# Even teams, C1 with three or more colours: a class of colours for which `EightLeft` does not occur

Hub task 7855, after 7848 (`SevenLastManyEightCast.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: for the colours of `FewLed` case C1 does not occur at the first last step after a rest, so
from a rest the start is over in time or `LeaderLeft`, every even `n ≥ 8`.  For all other colours `EightLeft` stays OPEN.**

## The class of colours: `FewLed`

At most one follower wears the colour of a leader (of either one), and no follower has a colour of higher rank than a leader.

* **Example** (`few_of_last`): both leaders wear the last colour, and at most one follower wears it.  Task 7848 left these colours open at `EightLeft`; `Cast` asks for two such followers.
* The leaders may wear different colours, if both ranks are at least those of all followers.
* Outside `FewLed` (`not_few`): two followers wear colours of leaders, or some follower has a higher rank than some leader.

## The proof

`g` is the follower that is called at the first last step `t`; it reads the colour `a` and the level `X`.  The *gap* of a follower is its height over its row under `X`.  A follower with an old target is *pending*.

* **`a` is the colour of a leader** (`reads_leader`), since the look of `g` gives it a new height.  Beside `g` only the one follower with the colour of a leader can have a gap other than `0`.
* **One half** (`half_facts`).  Beside the nearest follower at most one, `q₀`, is called wrongly from the rest on (`SevenLastManyStates.wrong_one`).  If `q ≠ q₀` is pending, then the gap of a nearer `k` is at most that of the target of
  `q`, hence less than that of `q`: call `k`, `q` a right pair.  If `q₀` and a nearer `q` are pending, then every other follower of the half has at least the gap of `q`: it was called rightly each time, at a level not under that of `q`.
* **A right pair** contains the one follower with the colour of a leader, and `q` is not in `offRows`.  By C1 no follower beside `g` rests then.
* **If `a` is the colour of `g`**, `g` rests outside `offRows`, and by C1 all others are pending.  Three pending followers of the other half contain a right pair, but none of them wears the colour of a leader.
* **If not**, the rank of `a` is higher than that of `g`, so the gap of `g` is at most `-3/4`.  Then the two others of its half are not both pending: with `q₀` the gap of `g` would be at least `-1/4`, and a right pair makes all pending,
  also the other half, which has none.  So one of them rests; by C1 all of the other half are pending, there is a right pair, and nobody rests.

The proof uses at least three followers in each half, not exactly three; for `n ≥ 10` the result is contained in `SevenLastManyHuesSmall.over_or_left_small`.

## Simulation, evidence and no proof

The scripted runs of task 7805 (exact arithmetic, rules of the revision, `n = 8`, all colourings; about 26 CPU-seconds, one family of runs) reach C1 in 308 states with three colours and in 5944 with four.

| Colours at C1 | three colours | four colours |
|---|---|---|
| `FewLed` | 0 | 0 |
| at most one follower with the colour of a leader | 0 | 0 |
| leaders of one colour, two such followers, no follower of higher rank than a leader | 128 | 864 |
| leaders of different colours, two or more such followers, some follower of higher rank than a leader | 180 | 5080 |

**No state with a target for each follower is defined here** (item 1 of the task).  Instead a class is shown not to occur, which the task admits.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction.
*Low* is `hH : Low` (`H` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : H + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : H + 8κ + 10 ≤ Jδ/α`, `κ` the number of colours.  *Rest* is `st : s₀ ≤ t` and `still`
(all robots rest at `s₀`).  *Way* is `JK` (`Indoors` and `LooseOrder` from `s₀` to `t`) and `first` (no last step from `s₀` to before `t`).  *FewLed* is the class above.  *Home* is `home` (the leaders are on their base columns at `t`),
*call* is `call` (`g` is called at `t`), *view* is `V : Views` (`g` reads `a` and `X`).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_or_left_few`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, FewLed, `huesEpochs` epochs | PROVED here, over time: over, or `LeaderLeft`, which is OPEN |
| **`no_c1_of_few`** | Open, `8 ≤ n`, Low, `hN`, Rest, Way, Home, call, view, FewLed, `N + 3` epochs from `t` | PROVED here: not `C1` |
| **`over_or_left_worn`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs` epochs | PROVED here, over time, with `SevenLastManyEight.over_or_left_many`; `LeaderLeft`, and `EightLeft` with three or more colours outside `FewLed`, are OPEN |
| `start_left_few` | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `W` (no leader outside at time `0`), FewLed, `huesEpochs` epochs from `0` | PROVED here, over time: over, or `LeaderLeft`, which is OPEN |
| `count_few` | Duo, `tm : Team`, `8 ≤ n`, Home, `sink` (no target above its place), call, view, FewLed, `hg` (`g` in the half of `b`), `low`, `third`, `low'` (what `half_pending` says) | PROVED here, one state |
| `half_pending` | Duo, `S : Side` (one half of the run in numbers), `tm₀`, `tm : Team` at `s₀` and `t`, Rest, `sink` | PROVED here, over time |
| `half_facts` | `F : Flow`, `three` (a third follower beside the nearest), `nn` (no target of the leader outside), `st` | PROVED here, numbers |
| `reads_leader` | Duo, `tm : Team`, Home, call, view, `jg`, `hj`, `nj` (another follower without the colour of a leader) | PROVED here, one look |
| `few_of_last` | `hl` (both leaders wear `a`), `last` (no follower has a higher rank), `one` (at most one follower wears `a`) | PROVED here, colours only |
| `not_few` | `h : ¬ FewLed` | PROVED here, colours only |
| `Wears`, `FewLed` | | DEFINED |
| From `EightLeft` with three or more colours outside `FewLed` the start is over in time | | OPEN |

Every row marked PROVED is a proof; the only computation is the table of simulated states.  No run is given in Lean that satisfies all hypotheses of `over_or_left_few` with three colours.

## Not covered here

* **`EightLeft` with three or more colours outside `FewLed`**: two or more followers with colours of leaders, or a follower of higher rank than a leader.  All simulated C1 states are of this kind.
* This includes **at most one follower with the colour of a leader, but some follower of higher rank than a leader**.  By hand: the count does not close there, since `g` may have been called rightly at a higher level and then read a lower
  rank.  No such state was met, and none is excluded.
* **A state with its own target for each follower** that `EightLeft` reaches (item 1), that `EightLeft` leads to it in time (item 2) and that the start is over from it (item 3): not treated.
* `OldCall` and `OldMove` (other tasks); `LeaderLeft`, about which nothing new is proved.
* Starts that are not `RestRooted`; for `start_left_few`, a leader outside at time `0`.
* An admitted run with three colours that is never over: none was found and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastManyEightState

/-! ## 1. One half of a run, in numbers -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)
open SevenLastManyStates (wrong_one)
open SevenLastManyHuesSmall (no_nearer)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ}

/-- **What the calls of one half say of the heights at `t`.**  There is one follower `q₀` such that: if `q ≠ q₀` is pending, no nearer follower is higher over its row than the target of `q`; and if `q₀` and a nearer `q` are
pending, then no other follower of the half is lower over its row than `q`. -/
theorem half_facts (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P' w) (st : s₀ ≤ t) :
    ∃ q₀, (∀ q ∈ H, q ≠ q₀ → z t q < y t q → ∀ k ∈ H, κ k < κ q → y t k + ρ k ≤ z t q + ρ q) ∧
      ∀ q ∈ H, q₀ ∈ H → z t q₀ < y t q₀ → κ q < κ q₀ → z t q < y t q → ∀ g ∈ H, g ≠ q₀ → y t q + ρ q ≤ y t g + ρ g := by
  obtain ⟨q₀, W⟩ := wrong_one F three nn
  have far : ∀ {i j}, i ∈ H → κ i < κ j → j ≠ ν := fun {i j} hi h e => by
    subst e
    by_cases e : i = j
    · rw [e] at h; exact lt_irrefl _ h
    · exact lt_asymm h (F.min i hi e)
  refine ⟨q₀, fun q hq hq0 old k hk hkq => ?_, fun q hq hq₀ old₀ hqq old g hg hg0 => ?_⟩
  · have qν := far hk hkq
    obtain ⟨x, h0, h1, hc, h4⟩ := F.last hq st le_rfl old
    have e := h4 (x + 1) (by omega) (by omega)
    have hW := W q hq qν hq0 x h0 h1 (by rw [e]; exact hc)
    rw [e] at hW
    obtain ⟨Y, i, -, -, -, -, -, near, -⟩ := hc
    have a1 := near ν F.mem (F.min q hq qν)
    have a2 := near k hk hkq
    have a3 := F.anti hk h0 h1.le le_rfl
    linarith
  have q₀ν := far hq hqq
  have qq : q ≠ q₀ := fun h => by rw [h] at hqq; exact lt_irrefl _ hqq
  obtain ⟨x, h0, h1, hc, -⟩ := F.last hq₀ st le_rfl old₀
  obtain ⟨Y, i, -, -, -, -, oth, near, -⟩ := id hc
  have b1 := near q hq hqq
  have b2 := F.anti hq h0 h1.le le_rfl
  rcases lt_trichotomy (κ g) (κ q) with h | h | h
  · exfalso
    have qν := far hg h
    obtain ⟨x', h0', h1', hc', h4⟩ := F.last hq st le_rfl old
    have e := h4 (x' + 1) (by omega) (by omega)
    have hW := W q hq qν qq x' h0' h1' (by rw [e]; exact hc')
    rw [e] at hW
    have xx : x' < x := not_le.1 fun h5 => no_nearer F hq₀ hq hqq h0 hc h5 h1'.le hc'
    obtain ⟨Y', i', -, -, -, -, -, near', -⟩ := hc'
    have c1 := near' ν F.mem (F.min q hq qν)
    have c2 := near' g hg h
    have c3 := near g hg (h.trans hqq)
    have c4 := F.anti hg h0' xx.le h1.le
    linarith
  · rw [F.fan.key g hg q hq h]
  have gν := far hq h
  have rg := (F.sg.nums hg).2.2.2
  have key : ∀ w, s₀ ≤ w → w ≤ t → y t q + ρ q - ρ g ≤ z w g := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base =>
      intro _
      rw [F.root.2 g hg]
      have c1 := F.anti hg le_rfl h0 h1.le
      rcases oth g hg hg0 with h5 | h5 <;> linarith
    | succ w hw ih =>
      intro h5
      rcases F.foll w hw h5 g hg with h6 | h6
      · rw [h6]; exact ih (by omega)
      have hW := W g hg gν hg0 w hw h5 h6
      obtain ⟨Y', i', -, -, -, -, -, near', -⟩ := h6
      have c1 := near' ν F.mem (F.min g hg gν)
      have c2 := near' q hq h
      have c3 := F.anti hq hw (by omega : w ≤ t) le_rfl
      linarith
  linarith [key t st le_rfl, F.sink t st le_rfl g hg]

end numbers

/-! ## 2. The state at the first last step -/

section runs

open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastFalls (Views look_read)
open SevenRowGroups (offs_base)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastManyStates (Side side_of statesEpochs)
open SevenLastTwoOld (offRows mem_off RemainsMany)
open SevenLastManyPlaces (C1)
open SevenLastManyLeader (LeaderLeft)
open SevenLastManyHues (huesEpochs)
open SevenLastManyHuesSmall (EightLeft only_bases)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo Turn)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g p ν : Fin w.1.n} {a : Fin w.1.m} {s₀ s t T N J : ℕ} {H X : ℝ}

/-- `f` wears the colour of a leader. -/
def Wears (w : SepWorld) (l l' f : Fin w.1.n) : Prop := w.1.col f = w.1.col l ∨ w.1.col f = w.1.col l'

/-- **The class of colours**: at most one follower wears the colour of a leader, and no follower has a colour of higher rank than a leader. -/
structure FewLed (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) : Prop where
  one : ∀ f f', Inner w.1.n (plc r α c 0 f).1 → Inner w.1.n (plc r α c 0 f').1 → Wears w l l' f → Wears w l l' f' → f = f'
  top : ∀ f, Inner w.1.n (plc r α c 0 f).1 → rk (palette w.1.col) (w.1.col f) ≤ rk (palette w.1.col) (w.1.col l) ∧ rk (palette w.1.col) (w.1.col f) ≤ rk (palette w.1.col) (w.1.col l')

/-- **Example**: both leaders wear the last colour `a`, and at most one follower wears it. -/
theorem few_of_last (hl : w.1.col l = a ∧ w.1.col l' = a) (last : ∀ f, Inner w.1.n (plc r α c 0 f).1 → rk (palette w.1.col) (w.1.col f) ≤ rk (palette w.1.col) a)
    (one : ∀ f f', Inner w.1.n (plc r α c 0 f).1 → Inner w.1.n (plc r α c 0 f').1 → w.1.col f = a → w.1.col f' = a → f = f') : FewLed r α c l l' := by
  refine ⟨fun f f' hf hf' h h' => one f f' hf hf' ?_ ?_, fun f hf => ?_⟩
  · exact h.elim (fun h => h.trans hl.1) fun h => h.trans hl.2
  · exact h'.elim (fun h => h.trans hl.1) fun h => h.trans hl.2
  · rw [hl.1, hl.2]; exact ⟨last f hf, last f hf⟩

/-- `half_facts` for the half of `β`, at `t`, over the rows of any level `X`. -/
theorem half_pending (D : Duo r α c e b b' l l') (S : Side r α c β p ν s₀ t) (tm₀ : Team (plc r α c s₀) w.1.col e) (tm : Team (plc r α c t) w.1.col e) (st : s₀ ≤ t)
    (sink : SevenLoosePending.AllSink r α c t) (X : ℝ) :
    ∃ q₀, (∀ q ∈ halfOf (plc r α c t) β, q ≠ q₀ → tgt r α c t q ≠ plc r α c t q → ∀ k ∈ halfOf (plc r α c t) β, far (plc r α c t) β k < far (plc r α c t) β q →
        gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q) ∧
      ∀ q ∈ halfOf (plc r α c t) β, q₀ ∈ halfOf (plc r α c t) β → tgt r α c t q₀ ≠ plc r α c t q₀ → far (plc r α c t) β q < far (plc r α c t) β q₀ → tgt r α c t q ≠ plc r α c t q →
        ∀ g ∈ halfOf (plc r α c t) β, g ≠ q₀ → gap w.1.col (plc r α c t) X q ≤ gap w.1.col (plc r α c t) X g := by
  have F := S.flow
  have hh : ∀ {q}, q ∈ halfOf (plc r α c t) β ↔ q ∈ halfOf (plc r α c s₀) β := fun {q} => by rw [same_half tm₀ tm, mem_half]
  have fr : ∀ {q}, q ∈ halfOf (plc r α c t) β → far (plc r α c t) β q = far (plc r α c s₀) β q := fun {q} hq => by
    unfold far
    rw [D.column t fun γ hγ hw => tm₀.not_foll ⟨hγ, hw⟩ (mem_half.1 (hh.1 hq)).1]
  have row : ∀ j, rowOf w.1.col X j = X - below w.1.col j := fun j => rfl
  have lo : ∀ {q}, q ∈ halfOf (plc r α c t) β → tgt r α c t q ≠ plc r α c t q → (tgt r α c t q).2 < (plc r α c t q).2 := fun {q} hq old => by
    have hi := SevenLooseHalt.inner_of tm (mem_half.1 hq).1
    exact lt_of_le_of_ne (sink _ hi) (SevenLastManyTrue.height_ne D hi old)
  obtain ⟨q₀, h1, h2⟩ := half_facts F S.three S.nn st
  refine ⟨q₀, fun q hq hq0 old k hk hkq => ?_, fun q hq hq₀ old₀ hqq old g hg hg0 => ?_⟩
  · rw [fr hk, fr hq] at hkq
    have := h1 q (hh.1 hq) hq0 (lo hq old) k (hh.1 hk) hkq
    unfold gap; rw [row, row]; linarith
  · rw [fr hq₀, fr hq] at hqq
    have := h2 q (hh.1 hq) (hh.1 hq₀) (lo hq₀ old₀) hqq (lo hq old) g (hh.1 hg) hg0
    unfold gap; rw [row, row]; linarith

/-- **The colour that the called follower reads is the colour of a leader**, if some other follower wears no colour of a leader. -/
theorem reads_leader (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) {j : Fin w.1.n} (jg : j ≠ g) (hj : Foll w.1.n (plc r α c t j).1) (nj : ¬ Wears w l l' j) :
    a = w.1.col l ∨ a = w.1.col l' := by
  obtain ⟨hi, hlk, hz⟩ := call
  obtain ⟨e0, e1, hT⟩ := D.look hlk
  have hne : (tgt r α c (t + 1) g).2 ≠ (plc r α c t g).2 := by
    have := SevenLastManyTrue.height_ne D (t := t + 1) (D.inner (t + 1) hi) (by rw [e1]; exact hz)
    rwa [e1] at this
  have zero : ∀ {a' X'}, Views w.1.col (plc r α c t) g a' X' → gap w.1.col (plc r α c t) X' j = 0 := fun {a' X'} V' => by
    by_contra h
    obtain ⟨β, p, hp, h3, -⟩ := (V'.others j jg hj).2 h
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact nj (.inl h3.symm)
    · exact nj (.inr h3.symm)
  rcases look_read tm D.even hi.foll hT home with h | ⟨a', X', V', γ, σ, -, -, h1, -, h2⟩
  · exact absurd h hz
  have led : ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a' := by
    by_cases hσ : σ = 0
    · have : (plc r α c t g).2 - row X' (rk (palette w.1.col) a') ≠ 0 := fun h => hne (by
        rw [h1, hσ, show row X' (rk (palette w.1.col) a') + 0 - (plc r α c t g).2 = 0 by linarith]; ring)
      obtain ⟨β, p, hp, h3, -⟩ := V'.own.2 this
      exact ⟨β, p, hp, h3⟩
    · obtain ⟨β, p, hp, h3, -⟩ := h2 hσ
      exact ⟨β, p, hp, h3⟩
  have eX : X = X' := by
    have a1 := zero V
    have a2 := zero V'
    have a1 : (plc r α c t j).2 - (X - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2)) = 0 := a1
    have a2 : (plc r α c t j).2 - (X' - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2)) = 0 := a2
    linarith
  subst eX
  have ea : a = a' := by
    have a1 : |(plc r α c t g).2 - (X - ((rk (palette w.1.col) a : ℝ) + 1 / 2))| ≤ 1 / 4 := V.own.1
    have a2 : |(plc r α c t g).2 - (X - ((rk (palette w.1.col) a' : ℝ) + 1 / 2))| ≤ 1 / 4 := V'.own.1
    rw [abs_le] at a1 a2
    refine rk_eq_of_mem V.mem V'.mem (le_antisymm (Nat.lt_succ_iff.1 ?_) (Nat.lt_succ_iff.1 ?_))
    · have : (rk (palette w.1.col) a : ℝ) < rk (palette w.1.col) a' + 1 := by linarith [a1.1, a1.2, a2.1, a2.2]
      exact_mod_cast this
    · have : (rk (palette w.1.col) a' : ℝ) < rk (palette w.1.col) a + 1 := by linarith [a1.1, a1.2, a2.1, a2.2]
      exact_mod_cast this
  obtain ⟨β, p, hp, h3⟩ := led
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .inl (ea.trans h3.symm)
  · exact .inr (ea.trans h3.symm)

/-- **One state: C1 does not hold for the colours of `FewLed`.**  `g` is in the half of `b`; `low`, `third`, `low'` are what `half_pending` says of the two halves. -/
theorem count_few (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (sink : SevenLoosePending.AllSink r α c t) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) (K : FewLed r α c l l') (hg : g ∈ halfOf (plc r α c t) b)
    {q₀ q₀' : Fin w.1.n}
    (low : ∀ q ∈ halfOf (plc r α c t) b, q ≠ q₀ → tgt r α c t q ≠ plc r α c t q → ∀ k ∈ halfOf (plc r α c t) b, far (plc r α c t) b k < far (plc r α c t) b q →
      gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q)
    (third : ∀ q ∈ halfOf (plc r α c t) b, q₀ ∈ halfOf (plc r α c t) b → tgt r α c t q₀ ≠ plc r α c t q₀ → far (plc r α c t) b q < far (plc r α c t) b q₀ → tgt r α c t q ≠ plc r α c t q →
      ∀ g ∈ halfOf (plc r α c t) b, g ≠ q₀ → gap w.1.col (plc r α c t) X q ≤ gap w.1.col (plc r α c t) X g)
    (low' : ∀ q ∈ halfOf (plc r α c t) b', q ≠ q₀' → tgt r α c t q ≠ plc r α c t q → ∀ k ∈ halfOf (plc r α c t) b', far (plc r α c t) b' k < far (plc r α c t) b' q →
      gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q) : ¬ C1 r α c X t := by
  intro c1
  have ho := D.even
  have hb := (D.lead t).1
  have hb' := (D.lead' t).1
  have fo : ∀ {β q}, q ∈ halfOf (plc r α c t) β → Foll w.1.n (plc r α c t q).1 := fun h => (mem_half.1 h).1
  have inn : ∀ {q}, Foll w.1.n (plc r α c t q).1 → Inner w.1.n (plc r α c t q).1 := fun h => SevenLooseHalt.inner_of tm h
  have one : ∀ {j k}, Foll w.1.n (plc r α c t j).1 → Foll w.1.n (plc r α c t k).1 → Wears w l l' j → Wears w l l' k → j = k := fun hj hk =>
    K.one _ _ (D.inner 0 (inn hj)) (D.inner 0 (inn hk))
  have fit : ∀ {q}, q ≠ g → Foll w.1.n (plc r α c t q).1 → |gap w.1.col (plc r α c t) X q| ≤ 1 / 4 := fun h1 h2 => (V.others _ h1 h2).1
  have zero : ∀ {j}, j ≠ g → Foll w.1.n (plc r α c t j).1 → ¬ Wears w l l' j → gap w.1.col (plc r α c t) X j = 0 := fun {j} jg hj nj => by
    by_contra h
    obtain ⟨β, p, hp, h3, -⟩ := (V.others j jg hj).2 h
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact nj (.inl h3.symm)
    · exact nj (.inr h3.symm)
  have gapd : ∀ q, gap w.1.col (plc r α c t) X q = (plc r α c t q).2 - rowOf w.1.col X q := fun q => rfl
  -- who rests beside `g` is outside `offRows`
  have restM : ∀ {q}, q ≠ g → Foll w.1.n (plc r α c t q).1 → tgt r α c t q = plc r α c t q → q ∉ offRows r α c X t := fun {q} h1 h2 h3 h => by
    have h4 := (mem_off.1 h).2
    rw [h3] at h4
    exact absurd (fit h1 h2) (not_le.2 h4)
  -- C1 for a resting follower that wears no colour of a leader
  have alone : ∀ {k j}, k ≠ g → Foll w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → ¬ Wears w l l' k → j ∉ offRows r α c X t → Foll w.1.n (plc r α c t j).1 → j ≠ k → False :=
    fun {k j} kg hk rk nk hj fj jk => c1 ⟨k, j, restM kg hk rk, inn hk, rk, fun ⟨β, p, hp, h3, _⟩ => by
      rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact nk (.inl h3.symm)
      · exact nk (.inr h3.symm), hj, inn fj, jk⟩
  -- a right pair
  have right : ∀ {k q}, k ≠ g → q ≠ g → Foll w.1.n (plc r α c t k).1 → Foll w.1.n (plc r α c t q).1 → tgt r α c t q ≠ plc r α c t q →
      gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q → q ∉ offRows r α c X t ∧ (Wears w l l' k ∨ Wears w l l' q) := fun {k q} kg qg hk hq old h => by
    have lo : (tgt r α c t q).2 < (plc r α c t q).2 := lt_of_le_of_ne (sink _ (inn hq)) (SevenLastManyTrue.height_ne D (inn hq) old)
    have f1 := abs_le.1 (fit kg hk)
    have f2 := abs_le.1 (fit qg hq)
    have f3 := gapd q
    refine ⟨fun h5 => absurd (mem_off.1 h5).2 (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩)), ?_⟩
    by_contra h5
    push Not at h5
    linarith [zero kg hk h5.1, zero qg hq h5.2]
  have all : ∀ {k q}, k ≠ g → q ≠ g → Foll w.1.n (plc r α c t k).1 → Foll w.1.n (plc r α c t q).1 → tgt r α c t k ≠ plc r α c t k → tgt r α c t q ≠ plc r α c t q →
      gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q → ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 → tgt r α c t j ≠ plc r α c t j := fun {k q} kg qg hk hq ok oq h j jg hj rj => by
    obtain ⟨h1, h2⟩ := right kg qg hk hq oq h
    refine alone jg hj rj (fun nj => ?_) h1 hq fun h => oq (h ▸ rj)
    rcases h2 with h2 | h2
    · exact ok (one hj hk nj h2 ▸ rj)
    · exact oq (one hj hq nj h2 ▸ rj)
  -- two others in the half of `g`, and three followers of the other half
  have dist : ∀ {β i j}, Base w.1.n β → i ∈ halfOf (plc r α c t) β → j ∈ halfOf (plc r α c t) β → i ≠ j → far (plc r α c t) β i ≠ far (plc r α c t) β j := fun hβ hi hj ne h =>
    ne (tm.foll_inj (fo hi) (fo hj) (dist_one ho hβ (tm.onCol (fo hi)) (tm.onCol (fo hj)) h))
  obtain ⟨q, q', ⟨hq, hq'⟩, ⟨qg, qg'⟩, hqq⟩ : ∃ q q', (q ∈ halfOf (plc r α c t) b ∧ q' ∈ halfOf (plc r α c t) b) ∧ (q ≠ g ∧ q' ≠ g) ∧ far (plc r α c t) b q < far (plc r α c t) b q' := by
    have h3 := SevenLateSignals.half_three tm ho n8 hb
    have h4 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b) (a := g)
    obtain ⟨i, hi, j, hj, ij⟩ := Finset.one_lt_card.1 (by omega : 1 < ((halfOf (plc r α c t) b).erase g).card)
    obtain ⟨i1, i2⟩ := Finset.mem_erase.1 hi
    obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
    rcases lt_or_gt_of_ne (dist hb i2 j2 ij) with h | h
    · exact ⟨i, j, ⟨i2, j2⟩, ⟨i1, j1⟩, h⟩
    · exact ⟨j, i, ⟨j2, i2⟩, ⟨j1, i1⟩, h⟩
  have other : ∀ {i}, i ∈ halfOf (plc r α c t) b' → i ≠ g := fun {i} hi h => D.ne (own_unique hb hb' (tm.onCol (fo hg)) (mem_half.1 hg).2 (h ▸ (mem_half.1 hi).2))
  obtain ⟨f₁, f₂, f₃, ⟨h₁, h₂, h₃⟩, ne, l₂, l₃⟩ : ∃ f₁ f₂ f₃, (f₁ ∈ halfOf (plc r α c t) b' ∧ f₂ ∈ halfOf (plc r α c t) b' ∧ f₃ ∈ halfOf (plc r α c t) b') ∧ f₂ ≠ f₃ ∧
      far (plc r α c t) b' f₁ < far (plc r α c t) b' f₂ ∧ far (plc r α c t) b' f₁ < far (plc r α c t) b' f₃ := by
    have h3 := SevenLateSignals.half_three tm ho n8 hb'
    obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (halfOf (plc r α c t) b') (far (plc r α c t) b') (Finset.card_pos.1 (by omega))
    have h4 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b') (a := i)
    obtain ⟨j, hj, k, hk, jk⟩ := Finset.one_lt_card.1 (by omega : 1 < ((halfOf (plc r α c t) b').erase i).card)
    obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
    obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hk
    exact ⟨i, j, k, ⟨hi, j2, k2⟩, jk, lt_of_le_of_ne (hm j j2) (dist hb' hi j2 j1.symm), lt_of_le_of_ne (hm k k2) (dist hb' hi k2 k1.symm)⟩
  -- three pending followers of the other half contain a right pair
  have pair : ∀ (_ : tgt r α c t f₂ ≠ plc r α c t f₂) (_ : tgt r α c t f₃ ≠ plc r α c t f₃), ∃ f, f ∈ halfOf (plc r α c t) b' ∧ (f = f₂ ∨ f = f₃) ∧ tgt r α c t f ≠ plc r α c t f ∧
      gap w.1.col (plc r α c t) X f₁ ≤ (tgt r α c t f).2 - rowOf w.1.col X f := fun o2 o3 => by
    by_cases h : f₂ = q₀'
    · exact ⟨f₃, h₃, .inr rfl, o3, low' f₃ h₃ (fun h' => ne (h.trans h'.symm)) o3 f₁ h₁ l₃⟩
    · exact ⟨f₂, h₂, .inl rfl, o2, low' f₂ h₂ h o2 f₁ h₁ l₂⟩
  have bare : tgt r α c t f₂ ≠ plc r α c t f₂ → tgt r α c t f₃ ≠ plc r α c t f₃ → (∀ f ∈ halfOf (plc r α c t) b', ¬ Wears w l l' f) → False := fun o2 o3 nw => by
    obtain ⟨f, hf, -, o, h⟩ := pair o2 o3
    exact (right (other h₁) (other hf) (fo h₁) (fo hf) o h).2.elim (nw f₁ h₁) (nw f hf)
  -- the colour that `g` reads
  have ha : a = w.1.col l ∨ a = w.1.col l' := by
    by_cases h : Wears w l l' f₂
    · exact reads_leader D tm home call V (other h₃) (fo h₃) fun h' => ne (one (fo h₂) (fo h₃) h h')
    · exact reads_leader D tm home call V (other h₂) (fo h₂) h
  obtain ⟨hi, hlk, -⟩ := call
  have rg : tgt r α c t g = plc r α c t g := (D.look hlk).1
  have own : |(plc r α c t g).2 - (X - ((rk (palette w.1.col) a : ℝ) + 1 / 2))| ≤ 1 / 4 := V.own.1
  by_cases hag : a = w.1.col g
  · -- `g` reads its true colour: it is the only one with the colour of a leader
    have wg : Wears w l l' g := by unfold Wears; rw [← hag]; exact ha
    have gM : g ∉ offRows r α c X t := fun h => by
      have h4 := (mem_off.1 h).2
      rw [rg] at h4
      rw [hag] at own
      exact absurd own (not_le.2 h4)
    have old : ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 → tgt r α c t j ≠ plc r α c t j := fun j jg hj rj =>
      alone jg hj rj (fun h => jg (one hj hi.foll h wg)) gM hi.foll jg.symm
    exact bare (old _ (other h₂) (fo h₂)) (old _ (other h₃) (fo h₃)) fun f hf h => other hf (one (fo hf) hi.foll h wg)
  -- both others of the half of `g` cannot be pending
  have own2 : tgt r α c t q ≠ plc r α c t q → tgt r α c t q' ≠ plc r α c t q' → False := fun o o' => by
    by_cases h : q' = q₀
    · subst h
      have h1 := third q hq hq' o' hqq o g hg qg'.symm
      have h2 := (abs_le.1 (fit qg (fo hq))).1
      have h3 : gap w.1.col (plc r α c t) X g = (plc r α c t g).2 - (X - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2)) := rfl
      have h4 := (abs_le.1 own).2
      have h5 : rk (palette w.1.col) (w.1.col g) ≤ rk (palette w.1.col) a := by
        rcases ha with h | h <;> rw [h]
        · exact (K.top g (D.inner 0 hi)).1
        · exact (K.top g (D.inner 0 hi)).2
      have h6 : (rk (palette w.1.col) a : ℝ) < rk (palette w.1.col) (w.1.col g) + 1 := by linarith
      have h6 : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col g) + 1 := by exact_mod_cast h6
      exact hag (rk_eq_of_mem V.mem (Finset.mem_image_of_mem _ (Finset.mem_univ g)) (by omega))
    · have h1 := low q' hq' h o' q hq hqq
      have old := all qg qg' (fo hq) (fo hq') o o' h1
      refine bare (old _ (other h₂) (fo h₂)) (old _ (other h₃) (fo h₃)) fun f hf nf => ?_
      have no : ∀ {i}, i ∈ halfOf (plc r α c t) b → i ≠ f := fun {i} h2 h3 => D.ne (own_unique hb hb' (tm.onCol (fo hf)) (h3 ▸ (mem_half.1 h2).2) (mem_half.1 hf).2)
      rcases (right qg qg' (fo hq) (fo hq') o' h1).2 with h2 | h2
      · exact no hq (one (fo hq) (fo hf) h2 nf)
      · exact no hq' (one (fo hq') (fo hf) h2 nf)
  -- two followers beside `g` do not both rest
  have rest2 : ∀ {j k}, j ≠ g → k ≠ g → Foll w.1.n (plc r α c t j).1 → Foll w.1.n (plc r α c t k).1 → j ≠ k → tgt r α c t j = plc r α c t j → tgt r α c t k ≠ plc r α c t k := fun {j k} jg kg hj hk jk rj rk => by
    by_cases h : Wears w l l' j
    · exact alone kg hk rk (fun h' => jk (one hj hk h h')) (restM jg hj rj) hj jk
    · exact alone jg hj rj h (restM kg hk rk) hk jk.symm
  have rest3 : ∀ {j}, j ∈ halfOf (plc r α c t) b → j ≠ g → tgt r α c t j = plc r α c t j → False := fun {j} hj jg rj => by
    have o : ∀ {f}, f ∈ halfOf (plc r α c t) b' → tgt r α c t f ≠ plc r α c t f := fun {f} hf =>
      rest2 jg (other hf) (fo hj) (fo hf) (fun h => D.ne (own_unique hb hb' (tm.onCol (fo hf)) (h ▸ (mem_half.1 hj).2) (mem_half.1 hf).2)) rj
    obtain ⟨f, hf, -, of, h⟩ := pair (o h₂) (o h₃)
    exact all (other h₁) (other hf) (fo h₁) (fo hf) (o h₁) of h j jg (fo hj) rj
  exact own2 (fun h => rest3 hq qg h) fun h => rest3 hq' qg' h

/-- **C1 does not occur for the colours of `FewLed`** at the first last step `t` after a rest at `s₀`, every even `n ≥ 8`. -/
theorem no_c1_of_few (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) (K : FewLed r α c l l')
    (hE : r.EpochsBetween (N + 2 + 1) t T) : ¬ C1 r α c X t := by
  have D := O.duo
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE st still JK first
  obtain ⟨ν, S⟩ := side_of O.symm n8 hH.symm hN hE st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  have sink := (JK t st le_rfl).2.loose.sink
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).1.all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).1.all D)
  obtain ⟨q₀, h1, h2⟩ := half_pending D S tm₀ tm st sink X
  obtain ⟨q₀', h1', h2'⟩ := half_pending D S' tm₀ tm st sink X
  have hg := call.1.foll
  by_cases h : Own b (plc r α c t g).1
  · exact count_few D tm n8 home sink call V K (mem_half.2 ⟨hg, h⟩) h1 h2 h1'
  · have h' : Own b' (plc r α c t g).1 := by_contra fun h' => D.ne (not_own_one (D.lead t).1 (D.lead' t).1 h h')
    exact count_few D.symm tm n8 home sink call V ⟨fun f f' a1 a2 a3 a4 => K.one f f' a1 a2 a3.symm a4.symm, fun f hf => (K.top f hf).symm⟩ (mem_half.2 ⟨hg, h'⟩) h1' h2' h1

/-- **From a rest, every even `n ≥ 8`, the colours of `FewLed`: the start is over in time, or `LeaderLeft`.** -/
theorem over_or_left_few (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : FewLed r α c l l')
    (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D n8 hF hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  unfold huesEpochs at hE
  -- the number of epochs is large, and Lean must not compute it
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨s₁, s1, -, -, t, t0, tT, hL, first, -, h⟩ := (left T₁ (epochs_earlier h1 hE₁)).resolve_left fun ⟨u, hu, h⟩ => hO ⟨u, hu.trans T1, h⟩
  have st : s ≤ t := not_lt.1 fun h5 => h4 t t0 h5 hL
  have first' : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v := fun v h5 h6 => first v (s1.trans (h1.trans h5)) h6
  rcases h with h | h | ⟨home, JK, g, a, X, i, j, call, -, -, -, -, -, V, Q, -, -, ⟨c1, three, -⟩ | ⟨rfl, c2⟩⟩
  · exact .inr ⟨t, st, tT.trans T1, hL, first', .inl h⟩
  · exact .inr ⟨t, st, tT.trans T1, hL, first', .inr (.inl h)⟩
  · exact absurd c1 (no_c1_of_few O n8 hH hN t0 still (fun v h5 h6 => JK v (s1.trans h5) h6) (fun v h5 h6 => first v (s1.trans h5) h6) (fun β p hp => (home β p hp).1) call V W (epochs_earlier tT hE₂))
  · exact .inr ⟨t, st, tT.trans T1, hL, first', .inr (.inr ⟨home, g, X, call, V, c2⟩)⟩

/-- **From the start of a run** in a frame with no leader outside, every even `n ≥ 8`, the colours of `FewLed`: the start is over in time, or `LeaderLeft`. -/
theorem start_left_few (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (K : FewLed r α c l l') (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) : (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c 0 T := by
  have left := over_or_left_few D n8 hF hH hN hJ (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) K (T := T)
  generalize huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

/-- Outside `FewLed`: two followers wear colours of leaders, or some follower has a colour of higher rank than some leader. -/
theorem not_few (h : ¬ FewLed r α c l l') :
    (∃ f f', (Inner w.1.n (plc r α c 0 f).1 ∧ Inner w.1.n (plc r α c 0 f').1) ∧ (Wears w l l' f ∧ Wears w l l' f') ∧ f ≠ f') ∨
      ∃ f p, Inner w.1.n (plc r α c 0 f).1 ∧ (p = l ∨ p = l') ∧ rk (palette w.1.col) (w.1.col p) < rk (palette w.1.col) (w.1.col f) := by
  by_contra h1
  push Not at h1
  exact h ⟨fun f f' a1 a2 a3 a4 => h1.1 f f' ⟨a1, a2⟩ ⟨a3, a4⟩, fun f hf => ⟨h1.2 f l hf (.inl rfl), h1.2 f l' hf (.inr rfl)⟩⟩

/-- **From a rest, every even `n ≥ 8`, any number of colours**: over in time, or `LeaderLeft`, or `EightLeft` with three or more colours **and** colours outside `FewLed`. -/
theorem over_or_left_worn (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ (3 ≤ (palette w.1.col).card ∧ ¬ FewLed r α c l l' ∧ EightLeft r α c l l' s T) := by
  by_cases W : FewLed r α c l l'
  · exact (over_or_left_few D n8 hF hH hN hJ K W (epochs_fewer hE (SevenLastManyEight.hues_le ..))).imp_right .inl
  · exact (SevenLastManyEight.over_or_left_many D n8 hF hH hN hJ K hE).imp_right (.imp_right fun h => ⟨h.1, W, h.2⟩)

end runs

end SevenLastManyEightState

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
