module

public import MobilityMatters.Survey.Separation.Async.SevenLastSixAway

@[expose] public section

/-!
# Even teams, `n ≥ 6`: a last step with moves pending where only a leader acts

Hub task 7700, after 7699 (`SevenLastSixAway.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory
in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

`SevenLastSixAway.over_or_left6` leaves four cases A to D at the first last step with moves pending.  Case A is: no follower is called with all leaders on their base columns, so the step is that of a
leader.  **Here a part of case A is closed: all leaders on their base columns with their targets, and all followers at rest.**  Two parts of case A stay **open** (A1 and A2 below), and so does all of
case B.  No case goes away completely.

## Results

1. **All followers at rest, both leaders on their base columns with their targets, which may be old: a last step of a leader ends the start in time** (`over_of_aloneStep`), every even `n ≥ 6` and every
   colouring.
2. **The same with one follower `f` pending: over in time, or `Rests`** (`over_or_rests`).  `Rests` is a named rest, not a proof of anything.
3. **The reduction with less of case A** (`over_or_left_alone`): the version of `over_or_left6` in which A is replaced by A1 and A2.
4. **No follower has the colour of a leader** (`over_of_absent`): all followers rest exactly on their rows, the leaders are on their base columns or outside and not below the lowest row; the start is over
   in time.  No last step is assumed.
5. **A leader on its base column that gets a new target on it has a final view** (`final_of_step`): after a view of a service only, it stays or it goes out along a signal ray.

## Why

* **Result 1.**  By result 5 the leader has a final view under some level `X`, so every follower is within `1/4` of its row.  Three cases.
  (i) Every follower off its row calls a leader of its own colour (`Fit`) and both leaders' colours are present: `SevenHaltSix.over_of_fit`.
  (ii) `Fit`, and the colour of a leader is absent among the followers: every colour has two robots, so both leaders have this colour, no follower is called and all are on their rows: result 4.
  (iii) Some follower `g` is not `Fit`: the leader took a foreign colour for its own.  This is the argument of the frozen false colour of `SevenHaltSix`, now with an old target of the other leader on
  its base column: the followers hold their places, and the other leader cannot have a good look for ever without reading the true colour, which `g` contradicts.
* **Result 4.**  No follower ever moves (`foll_stay`).  A leader with a bad view goes away for good, which an open run does not allow (`Calm.blind_end`); so each leader comes to good looks, with targets from
  the lowest row to `X`.  After `J + 2` epochs both places are in this band (`not_low`, `not_high`); then every look is good (`sound_at`), and one epoch later no leader goes down (`up_at`), which is
  a clean state (`over_up`).

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Frame* is `hF : IsFrame`.  *Low* is `hH`: in the frame each leader is at most `H` above each
follower.  *Sizes* are `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + cκ + d ≤ J(δ/α)`, with `κ` the number of colours and `(c, d)` as given.  *Epochs* is `hE`: that many epochs follow, up to
`T`; the conclusion is `Over` at some time `u ≤ T`, which may be before `t`.  *Home* is `hb`: each leader is on its base column and so is its target.  *Step* is `hp`, `hl`, `hS`, `hz`, `hzb`: the
leader `p` looks at `t` with a good view and gets a new target on its base column.  All theorems over time also need `6 ≤ n` (`hn`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_aloneStep`** (a part of item (2) of the task) | `D`, `hn`, Frame, Low, Sizes `(8, 8)`, `S : Loose`, Home, `rest` (all followers rest), Step, Epochs (`aloneEpochs`) | PROVED here, over time |
| **`over_or_left_alone`** | `D`, `hn`, Frame, Low, Sizes `(8, 10)`, `K : LooseOrder` at `s`, Epochs (`leftEpochs6 + aloneEpochs`): over, or A1, A2, B, C or D | PROVED here, over time; the five cases are OPEN |
| `over_or_rests` | `D`, `hn`, Frame, Low, Sizes `(8, 10)`, Home, `hf` (`f` is a follower), `rest` (all followers but `f` rest), `sink` (the target of `f` is not above its place), Step, Epochs (`aloneEpochs`): over, or `Rests` | PROVED here, over time |
| **`over_of_absent`** | `D`, `hn`, Frame, Low, Sizes `(7, 8)`, `ab : Absent`, `S : Quiet` (all followers rest on their rows, `Loose`, both leaders `Rim`), `h0` (no leader below the lowest row), Epochs (`absentEpochs`) | PROVED here, over time |
| `final_of_step` | `Team`, `6 ≤ n`, `n` not odd, `hl` (a leader), `h0` (its base is not `0`), `hT` (its look), `hS` (good view), `hx` (it is on its base column), `hz`, `hzb` (new target, on this column) | PROVED here, one view |
| `alone_core` | as `over_of_aloneStep`, with `hX` (a final view of `l`) for Step, Epochs (`haltEpochs + absentEpochs`) | PROVED here, over time |
| `home_of` | `D`, `h1`, `h2` (both leaders on their base columns) | PROVED here, one state |
| `foll_stay`, `quiet_rim` | `O : Opn` (an open run up to `T`), `hn`, `t ≤ T`, `S : Quiet`; `foll_stay` also `ab : Absent`, `hf`, `hl` (a follower looks) | PROVED here, one step |
| `calm_of` | the fields of `Calm`, with `S : Quiet` at the first time only | PROVED here, over time |
| `Calm.*` | `C : Calm` and time bounds; `high`, `not_low`, `not_high`, `ends` also `hJ : B + 3κ + 3 ≤ J(δ/α)`; `good`, `blind`, `blind_end` also looks with a good or a bad view; `sound_at`, `up_at` also `band` (both leaders from the lowest row to `X`); `over_up` also `up` (and no leader goes down); `above` and `ends` also `h0`, `above` also `lo` (targets not below the lowest row) | PROVED here, over time |
| `Quiet`, `Absent`, `Calm`, `Rests`, `absentEpochs`, `aloneEpochs` | | DEFINED |

**Not covered here.**  At the first last step `t`, `Loose` holds, some robot has an old target, and one of these is true.

* **A1.** A leader is strictly inside its base column, with its target on it; all followers are exactly on their rows under one `X`, and at most one of them has an old target.  This is item (1) of the task
  for case A, and nothing is proved on it here beyond this form: what is missing is a statement on the last look of this leader, which bounds the height of its target.
* **A2.** Home, the step of a leader `p`, exactly one follower `f` pending, and `Rests`: `p` has a final view under `X`, and (a) the colour of a leader is absent among the followers; or (b) some follower
  is not `Fit`, so `p` took a foreign colour for its own; or (c) the target of `f` is at least `3/4` below its row and all followers but `f` have one colour.
* **B.** Some leader has an old target off its base column, inside or outside: item (3) of the task, not touched.
* **C** and **D** as in `SevenLastSixAway.lean` (tasks 7701 and 7698).

Also not covered: that a run comes to `LooseOrder` from every entry to the start; what follows such a last step in the five cases, so a bound for the whole start; `n = 4`; odd teams; the correctness of
the whole program and the headline row for Theorem 2.  No admitted run that is never over is given, and none is excluded in the cases A1, A2, B, C, D.

No simulation and no search was run for this file; all statements are proofs.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastAlone

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenReturns (offs_mix)
open SevenSeenInside (seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn Rel)
open SevenLoosePending (team_le)
open SevenLooseInner (LastStep row_ex)
open SevenLooseHalt (inner_of ne_of inside_of)
open SevenLooseReturn (Loose LastRise)
open SevenOver (HomeX WaitX)
open SevenHaltSix

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β H X B : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g p : Fin w.1.n}
  {s t τ T T₁ T₂ N J : ℕ} {a : Fin w.1.m}

/-! ## No follower has the colour of a leader -/

/-- All followers rest exactly on their rows under `X`, `Loose` holds, and both leaders are on their base columns or outside. -/
structure Quiet (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  rest : ∀ f, Inner w.1.n (plc r α c t f).1 → tgt r α c t f = plc r α c t f ∧ gap w.1.col (plc r α c t) X f = 0
  loose : Loose r α c b b' l l' t
  rim : Rim r α c b l t
  rim' : Rim r α c b' l' t

theorem Quiet.symm (S : Quiet r α c b b' l l' X t) : Quiet r α c b' b l' l X t := ⟨S.rest, S.loose.symm, S.rim', S.rim⟩

/-- No follower has the colour of a leader. -/
def Absent (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) : Prop :=
  ∀ f, Inner w.1.n (plc r α c 0 f).1 → ∀ p, p = l ∨ p = l' → w.1.col f ≠ w.1.col p

theorem Absent.symm (h : Absent r α c l l') : Absent r α c l' l := fun f hf p hp => h f hf p hp.symm

theorem home_of (D : Duo r α c e b b' l l') (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Team (plc r α c t) w.1.col e ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
  have hz : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 = 0 := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact h2
  exact ⟨team_le D fun β p hp => (hz β p hp).le, fun β p hp => base_of_offs (ne_zero D.n5 D.even hp.1) (hz β p hp)⟩

/-- **No follower is called**: with a leader outside nobody is, and with both on their base columns nobody has a leader to call. -/
theorem foll_stay (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (ab : Absent r α c l l') (ht : t ≤ T) (S : Quiet r α c b b' l l' X t)
    (hf : Inner w.1.n (plc r α c t f).1) (hl : r.Looks t f) : tgt r α c (t + 1) f = plc r α c t f := by
  have D := O.duo
  have hT := (D.look hl).2.2
  have out : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → tgt r α c (t + 1) f = plc r α c t f := by
    intro β p hp h3
    have hb := ne_zero D.n5 D.even hp.1
    rcases SevenMixed.rule_foll D.n5 (D.cells t) hf hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
    · exact h
    · exact absurd ⟨h, h'⟩ (O.no_wait ht)
    · exact h
    · refine absurd ?_ (h.1 β p hp).1
      unfold Outside
      rw [ite_eq_right hb, ← SevenReturns.offs_end hb]; exact h3
  rcases S.rim.1.eq_or_lt with z1 | z1
  swap
  · exact out (D.lead t) z1
  rcases S.rim'.1.eq_or_lt with z2 | z2
  swap
  · exact out (D.lead' t) z2
  obtain ⟨tm, home⟩ := home_of D z1.symm z2.symm
  have none : ∀ k, Foll w.1.n (plc r α c t k).1 → ∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p k := fun k hk β p hp hq =>
    ab k (D.inner 0 (inner_of tm hk)) p ((D.third hp).imp And.right And.right) hq.2.1
  have zero : ∀ k, Foll w.1.n (plc r α c t k).1 → gap w.1.col (plc r α c t) X k = 0 := fun k hk => (S.rest k (inner_of tm hk)).2
  obtain ⟨k, k1, k2, k3⟩ := free_ex tm hn D.even f
  have k4 := (fit_look tm D.even hf.foll hT home (by rw [zero f hf.foll]; exact .zero) ⟨k, k1, k2, zero k k2, k3⟩).free (none f hf.foll)
  have k5 : (plc r α c t f).2 - rowOf w.1.col X f = 0 := zero f hf.foll
  have hc' : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
  refine Prod.ext ?_ (by linarith)
  rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hf), Settle.inner_at D.n5 (D.cells t) hf]

theorem quiet_rim (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (ht : t ≤ T) (S : Quiet r α c b b' l l' X t) : Rim r α c b' l' (t + 1) := by
  have D := O.duo
  obtain ⟨R1, R2, R3⟩ := S.rim'
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, hT⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    unfold Rim
    rw [e2, e3]
    refine ⟨by nlinarith, R2, fun h3 => ?_⟩
    by_contra h4
    have h5 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 h4) R2
    have h6 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => h4 (R3 h)) R1
    rw [h5, h6] at h3
    simp at h3
  · unfold Rim
    rw [e2]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 l' hS) S.rim.1
      have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' l' hS) R1
      obtain ⟨tm, home⟩ := home_of D z1 z2
      obtain ⟨a, ha, X', hI⟩ := final_of_good (Ξ := X) tm home (fun f hf => by rw [(S.rest f (inner_of tm hf)).2]; norm_num) (D.lead' t) hS
      have h3 := (final_look tm D.even (D.lead' t) home hT (O.no_wait ht) ha hI (row_ex tm (D.cells t) hn D.even (D.lead' t) hI)).1
      rw [h3, z2, offs_base D.b0']
      exact ⟨le_rfl, le_rfl, id⟩
    · have h3 := (D.bad_mono hl ⟨S.loose.no_home D, hS⟩).1
      exact ⟨R1, (le_min (by norm_num) R1).trans h3, fun h => (lt_min (by norm_num) h).trans_le h3⟩

/-- **What holds in an open run** from a `Quiet` state on, if no follower has the colour of a leader. -/
structure Calm (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (X B : ℝ)
    (N t T₁ T₂ T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  six : 6 ≤ w.1.n
  absent : Absent r α c l l'
  nonneg : 0 ≤ B
  rel : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t
  size : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)
  mid : r.EpochsBetween (N + 2 + 1) T₁ T₂
  late : r.EpochsBetween (N + 2 + 1) T₂ T
  state : ∀ τ, t ≤ τ → τ ≤ T₂ → Quiet r α c b b' l l' X τ

theorem calm_of (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (ab : Absent r α c l l') (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (h1 : r.EpochsBetween (N + 2 + 1) T₁ T₂) (h2 : r.EpochsBetween (N + 2 + 1) T₂ T)
    (S : Quiet r α c b b' l l' X t) : Calm r α c e b b' l l' X B N t T₁ T₂ T := by
  refine ⟨O, hn, ab, hB0, hR, hN, h1, h2, fun τ hτ => ?_⟩
  have D := O.duo
  have hT := epochs_le h2
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => S
  | succ τ hτ ih =>
    intro h
    have K := ih (by omega)
    have no : ¬ LastRise r α c τ := fun ⟨g, hg, hl, h3, _⟩ => by
      rw [foll_stay O hn ab (by omega) K hg hl] at h3; exact lt_irrefl _ h3
    refine ⟨fun f hf => ?_, SevenLooseReturn.loose_step O hB0 hR hN (epochs_earlier h h2) K.loose no, quiet_rim O.symm hn (by omega) K.symm, quiet_rim O hn (by omega) K⟩
    have hf' := D.inner τ hf
    obtain ⟨k1, k2⟩ := K.rest f hf'
    have keep : plc r α c (τ + 1) f = plc r α c τ f := by
      rcases D.one τ f with ⟨β, -, -, e1, -⟩ | ⟨-, -, e2, -⟩
      · rw [e1, k1]; exact mix_self _ _
      · rw [e2]
    refine ⟨?_, by unfold gap at k2 ⊢; rw [keep]; exact k2⟩
    rw [keep]
    rcases D.one τ f with ⟨-, -, -, -, e2⟩ | ⟨hl, -, -, -⟩
    · rw [e2, k1]
    · exact foll_stay O hn ab (by omega) K hf' hl

namespace Calm

variable (C : Calm r α c e b b' l l' X B N t T₁ T₂ T)
include C

theorem symm : Calm r α c e b' b l' l X B N t T₁ T₂ T :=
  ⟨C.opn.symm, C.six, C.absent.symm, C.nonneg, fun t ht => (C.rel t ht).symm, C.size, C.mid, C.late, fun τ h1 h2 => (C.state τ h1 h2).symm⟩

/-- The leader is on its base column, with its target. -/
theorem zero (h1 : t ≤ τ) (h2 : τ ≤ T₁) : offs b' (plc r α c τ l').1 = 0 ∧ offs b' (tgt r α c τ l').1 = 0 := by
  have g1 := epochs_le C.mid
  have g2 := epochs_le C.late
  have S := C.state τ h1 (by omega)
  have z : offs b' (tgt r α c τ l').1 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) S.rim'.2.1
    refine SevenLooseReturn.target_out_end C.opn C.nonneg C.rel C.size C.late S.loose (fun v m1 m2 ⟨g, hg, hl, h3, _⟩ => ?_) h (epochs_earlier h2 C.mid)
    rw [foll_stay C.opn C.six C.absent (by omega) (C.state v (by omega) m2.le) hg hl] at h3; exact lt_irrefl _ h3
  exact ⟨le_antisymm (not_lt.1 fun h => (S.rim'.2.2 h).ne' z) S.rim'.1, z⟩

theorem home (h1 : t ≤ τ) (h2 : τ ≤ T₁) : Team (plc r α c τ) w.1.col e ∧ ∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β :=
  home_of C.opn.duo (C.symm.zero h1 h2).1 (C.zero h1 h2).1

/-- **A good look of a leader**: both leaders are between the lowest row and `X`, and the looking one does not go down, nor above `X`. -/
theorem good (h1 : t ≤ τ) (h2 : τ ≤ T₁) (hl : r.Looks τ l') (hS : Snd w.1.col (plc r α c τ) l') :
    (∀ β p, Leads (plc r α c τ) β p → row X (palette w.1.col).card ≤ (plc r α c τ p).2 ∧ (plc r α c τ p).2 ≤ X) ∧
      (plc r α c τ l').2 ≤ (tgt r α c (τ + 1) l').2 ∧ (tgt r α c (τ + 1) l').2 ≤ X := by
  have D := C.opn.duo
  have g1 := epochs_le C.mid
  have g2 := epochs_le C.late
  have S := C.state τ h1 (by omega)
  obtain ⟨tm, home⟩ := C.home h1 h2
  have g0 : ∀ f, Foll w.1.n (plc r α c τ f).1 → gap w.1.col (plc r α c τ) X f = 0 := fun f hf => (S.rest f (inner_of tm hf)).2
  obtain ⟨a, ha, X', hI⟩ := final_of_good (Ξ := X) tm home (fun f hf => by rw [g0 f hf]; norm_num) (D.lead' τ) hS
  have hX : X' = X := reads_eq tm (D.cells τ) C.six D.even (reads_of_final tm (D.lead' τ) hI) ⟨fun f hf h => absurd (g0 f hf) h, fun f _ hf _ h _ => absurd (g0 f hf) h⟩
  subst hX
  have hr : ∀ c : Fin w.1.m, row X' (palette w.1.col).card ≤ row X' (rk (palette w.1.col) c) ∧ row X' (rk (palette w.1.col) c) ≤ X' := fun c => by
    have h1 : (rk (palette w.1.col) c : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    have h2 : (0 : ℝ) ≤ rk (palette w.1.col) c := Nat.cast_nonneg _
    unfold row; constructor <;> linarith
  have band : ∀ β p, Leads (plc r α c τ) β p → row X' (palette w.1.col).card ≤ (plc r α c τ p).2 ∧ (plc r α c τ p).2 ≤ X' := fun β p hp => by
    rcases SevenSeenOver.home_place tm (fun f hf => ne_of tm hf (D.lead' τ)) hI hp (home β p hp) with ⟨h1, -⟩ | h1 | ⟨h1, h2, -⟩ | ⟨-, h1, h2⟩
    · rw [h1]; exact hr _
    · rw [h1]; exact ⟨Service.row_card_le _ _, le_rfl⟩
    · exact ⟨(hr _).1.trans h1, h2⟩
    · exact ⟨h1, h2⟩
  refine ⟨band, ?_⟩
  have hin : ∀ β p, Leads (plc r α c τ) β p → ¬ Outside β (plc r α c τ p).1 := fun β p hp =>
    not_outside (ne_zero D.n5 D.even hp.1) (by rw [home β p hp, offs_base (ne_zero D.n5 D.even hp.1)])
  obtain ⟨zt, q, b0, b1, hz, -, hcase⟩ := SevenSeenOver.lead_go tm D.even (D.lead' τ) (D.look hl).2.2 (S.loose.no_home D) (C.opn.no_wait (by omega)) hin ha hI
    (row_ex tm (D.cells τ) C.six D.even (D.lead' τ) hI)
  have k := (band b' l' (D.lead' τ)).2
  have hz2 : (tgt r α c (τ + 1) l').2 = (plc r α c τ l').2 + q * (zt.2 - (plc r α c τ l').2) := by rw [hz]; rfl
  have aim : zt.2 = X' ∨ zt.2 = (plc r α c τ l').2 := by
    rcases hcase with ⟨-, h⟩ | ⟨-, -, ⟨f, hf, hF, -⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
    · exact .inl (by rw [h])
    · have := g0 f hf
      rcases hF with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [this] at h2 <;> norm_num at h2
    · exact .inr (by rw [h])
    · exact .inl h
  rw [hz2]
  rcases aim with h | h <;> rw [h]
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- **A look of a leader without a good view brings it down** by at least one least move, and not below `X - 3 κ - 3`. -/
theorem blind (h1 : t ≤ τ) (h2 : τ + 1 ≤ T₁) (hl : r.Looks τ l') (hS : ¬ Snd w.1.col (plc r α c τ) l') :
    (tgt r α c (τ + 1) l').2 ≤ (plc r α c τ l').2 - δ / α ∧ X - 3 * (palette w.1.col).card - 3 < (tgt r α c (τ + 1) l').2 := by
  have O := C.opn
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have g1 := epochs_le C.mid
  have g2 := epochs_le C.late
  have hno := (C.state τ h1 (by omega)).loose.no_home D
  have z := (C.zero h1 (by omega)).1
  have fix : ∀ {v}, t ≤ v → v ≤ T₂ → ∀ g, Inner w.1.n (plc r α c v g).1 → (plc r α c v g).2 = rowOf w.1.col X g ∧ (tgt r α c v g).2 = rowOf w.1.col X g :=
    fun m1 m2 g hg => by
      obtain ⟨k1, k2⟩ := (C.state _ m1 m2).rest g hg
      exact ⟨sub_eq_zero.1 k2, by rw [k1]; exact sub_eq_zero.1 k2⟩
  have hE : r.EpochsBetween (N + 2 + 1) (τ + 1) T := epochs_earlier (by omega) C.late
  rcases O.break_leg (by omega) ⟨hl, hS, hno, O.no_wait (by omega)⟩ (by rw [z]; norm_num) with hf | ⟨-, h3, W, hW, h4⟩ | ⟨-, h3, W, hW, h4⟩ | ⟨-, h3, -⟩
  · exact (O.finished_end C.nonneg C.rel hl hno hS hf C.size hE).elim
  · exfalso
    obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
    obtain ⟨u, E, E'⟩ := epochs_earlier h2 C.mid
    have g3 := epochs_le E'
    obtain ⟨v, v1, v2, -, v3, v4, -⟩ := SevenLooseBreak.leg D hl E
    refine O.lost_end C.nonneg C.rel hg (s := v) (.inr (SevenLooseBreak.deep_iff.2 ?_)) C.size (epochs_earlier (by omega : v ≤ T₂) (epochs_fewer C.late (by omega : N + 2 ≤ N + 2 + 1)))
    rw [v3, v4, h4]
    have k0 := hW.2 g (D.inner τ hg)
    have k1 := (fix h1 (by omega) g (D.inner τ hg)).1
    obtain ⟨k2, k3⟩ := fix (by omega : t ≤ v) (by omega) g (D.inner v hg)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · refine ⟨h3, ?_⟩
    obtain ⟨⟨g, hg, hgW⟩, -⟩ := hW
    have k1 := (fix h1 (by omega) g hg).1
    have k2 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    have k3 : rowOf w.1.col X g = X - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := rfl
    linarith
  · have z' := (C.zero (by omega : t ≤ τ + 1) h2).2
    have := D.step_pos
    linarith

/-- **A leader that has no good view for `J + 1` epochs** does not exist. -/
theorem blind_end (h0 : t ≤ s) (hB : ∀ τ, s ≤ τ → τ ≤ T₁ → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l') :
    ∀ (J v : ℕ), s ≤ v → (tgt r α c v l').2 ≤ X - 3 * (palette w.1.col).card - 3 + J * (δ / α) → r.EpochsBetween (J + 1) v T₁ → False := by
  have D := C.opn.duo
  intro J
  induction J with
  | zero =>
    rintro v h1 h2 ⟨u, E, hE⟩
    have := epochs_le hE
    obtain ⟨m, m1, m2, m3, m4, -⟩ := SevenLooseCut.next_look D E l'
    obtain ⟨k1, k2⟩ := C.blind (by omega) (by omega) m3 (hB m (by omega) (by omega) m3)
    have := D.step_pos
    rw [m4] at k1
    push_cast at h2
    linarith
  | succ J ih =>
    rintro v h1 h2 ⟨u, E, hE⟩
    have := epochs_le hE
    obtain ⟨m, m1, m2, m3, m4, -⟩ := SevenLooseCut.next_look D E l'
    obtain ⟨k1, k2⟩ := C.blind (by omega) (by omega) m3 (hB m (by omega) (by omega) m3)
    rw [m4] at k1
    push_cast at h2
    exact ih (m + 1) (by omega) (by linarith) (epochs_earlier (by omega : m + 1 ≤ u) hE)

/-- The height that a leader has at most, in least moves. -/
theorem high (hJ : B + 3 * (palette w.1.col).card + 3 ≤ J * (δ / α)) (h1 : t ≤ τ) (h2 : τ ≤ T₁) :
    (tgt r α c τ l').2 ≤ X - 3 * (palette w.1.col).card - 3 + J * (δ / α) := by
  have D := C.opn.duo
  have g1 := epochs_le C.mid
  have g2 := epochs_le C.late
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells τ)
  have k1 := ((C.rel τ (by omega)).2 g hg).2.1
  have k2 : (plc r α c τ g).2 = rowOf w.1.col X g := sub_eq_zero.1 ((C.state τ h1 (by omega)).rest g hg).2
  have k3 : rowOf w.1.col X g = X - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := rfl
  have k4 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
  linarith

/-- **No leader has a target below the lowest row**: it would never have a good view again. -/
theorem not_low (hJ : B + 3 * (palette w.1.col).card + 3 ≤ J * (δ / α)) (h1 : t ≤ s) (hE : r.EpochsBetween (J + 2) s T₁) :
    row X (palette w.1.col).card ≤ (tgt r α c s l').2 := by
  by_contra hlow
  have D := C.opn.duo
  rw [not_le] at hlow
  obtain ⟨u, E, hE⟩ := hE
  have hu := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
  have low : ∀ τ, v ≤ τ → τ ≤ T₁ → (plc r α c τ l').2 < row X (palette w.1.col).card ∧ (tgt r α c τ l').2 < row X (palette w.1.col).card := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨by rw [v3]; exact hlow, by rw [v4]; exact hlow⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · rw [e2]
        refine ⟨?_, i2⟩
        have e3 : (plc r α c (τ + 1) l').2 = (plc r α c τ l').2 + β * ((tgt r α c τ l').2 - (plc r α c τ l').2) := by rw [e1]; rfl
        rw [e3]; exact SevenLooseHalves.mix_lt b0 b1 i1 i2
      · rw [e2]
        refine ⟨i1, ?_⟩
        have hS : ¬ Snd w.1.col (plc r α c τ) l' := fun hS => absurd ((C.good (by omega) (by omega) hl hS).1 b' l' (D.lead' τ)).1 (not_le.2 i1)
        linarith [(C.blind (by omega) h hl hS).1, D.step_pos]
  exact C.blind_end (by omega : t ≤ v) (fun τ m1 m2 hl hS => absurd ((C.good (by omega) m2 hl hS).1 b' l' (D.lead' τ)).1 (not_le.2 (low τ m1 m2).1)) J v le_rfl
    (C.high hJ (by omega) (by omega)) (epochs_earlier (by omega : v ≤ u) hE)

/-- **After `J + 2` epochs a leader is not above `X`**, and it stays so. -/
theorem not_high (hJ : B + 3 * (palette w.1.col).card + 3 ≤ J * (δ / α)) (h1 : t ≤ s) (h2 : s ≤ T₁) (hE : r.EpochsBetween (J + 2) t s) :
    (plc r α c s l').2 ≤ X ∧ (tgt r α c s l').2 ≤ X := by
  have D := C.opn.duo
  obtain ⟨u, E₁, E₂⟩ := epochs_add (J + 1) (show r.EpochsBetween (J + 1 + 1) t s from hE)
  have hu := epochs_le E₂
  have tu := epochs_le E₁
  obtain ⟨v, m1, m2, m3⟩ : ∃ v, t ≤ v ∧ v ≤ u ∧ (tgt r α c v l').2 ≤ X := by
    by_contra hno
    push Not at hno
    have key : ∀ (J v : ℕ), t ≤ v → (tgt r α c v l').2 ≤ X - 3 * (palette w.1.col).card - 3 + J * (δ / α) → r.EpochsBetween (J + 1) v u → False := by
      intro J
      induction J with
      | zero =>
        rintro v h1 h2 ⟨u', E, hE⟩
        have := epochs_le hE
        have := hno v h1 (by have := epochs_le (a := 1) ⟨u', E, le_rfl⟩; omega)
        have : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
        push_cast at h2
        linarith
      | succ J ih =>
        rintro v h1 h2 ⟨u', E, hE⟩
        have := epochs_le hE
        obtain ⟨m, m1, m2, m3, m4, m5⟩ := SevenLooseCut.next_look D E l'
        have k := hno m (by omega) (by omega)
        obtain ⟨k1, -⟩ := C.blind (by omega) (by omega) m3 fun hS => by
          have := ((C.good (by omega) (by omega) m3 hS).1 b' l' (D.lead' m)).2
          rw [← (D.look m3).1] at this
          linarith
        rw [m4] at k1
        push_cast at h2
        exact ih (m + 1) (by omega) (by linarith) (epochs_earlier (by omega : m + 1 ≤ u') hE)
    exact key J t le_rfl (C.high hJ le_rfl (by omega)) E₁
  obtain ⟨u', E, hu'⟩ := epochs_earlier m2 E₂
  have hu'' : u' ≤ s := epochs_le (a := 0) hu'
  obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E l'
  have key : ∀ τ, q ≤ τ → τ ≤ T₁ → (plc r α c τ l').2 ≤ X ∧ (tgt r α c τ l').2 ≤ X := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨by rw [q3]; exact m3, by rw [q4]; exact m3⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · rw [e2]
        refine ⟨?_, i2⟩
        have e3 : (plc r α c (τ + 1) l').2 = (plc r α c τ l').2 + β * ((tgt r α c τ l').2 - (plc r α c τ l').2) := by rw [e1]; rfl
        rw [e3]; exact Settle.mix_le b0 b1 i1 i2
      · rw [e2]
        refine ⟨i1, ?_⟩
        by_cases hS : Snd w.1.col (plc r α c τ) l'
        · exact (C.good (by omega) (by omega) hl hS).2.2
        · linarith [(C.blind (by omega) h hl hS).1, D.step_pos]
  exact key s (by omega) h2

/-- With both leaders between the lowest row and `X`, the leader `l'` has a good view. -/
theorem sound_at (h1 : t ≤ τ) (h2 : τ ≤ T₁) (band : ∀ β p, Leads (plc r α c τ) β p → row X (palette w.1.col).card ≤ (plc r α c τ p).2 ∧ (plc r α c τ p).2 ≤ X) :
    Snd w.1.col (plc r α c τ) l' := by
  have D := C.opn.duo
  have g1 := epochs_le C.mid
  have S := C.state τ h1 (by omega)
  obtain ⟨tm, home⟩ := C.home h1 h2
  have form : ∀ q ∈ Finset.univ.image (fun j => (plc r α c τ j, if j = l' then w.1.col l' else w.1.col j)), ∃ j, q = (plc r α c τ j, w.1.col j) := fun q hq => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨j, ?_⟩
    by_cases hj : j = l'
    · simp [hj]
    · simp [hj]
  have rows : ∀ q ∈ Finset.univ.image (fun j => (plc r α c τ j, if j = l' then w.1.col l' else w.1.col j)), Foll w.1.n q.1.1 → off (palette w.1.col) X q = 0 :=
    fun q hq hf => by
      obtain ⟨j, rfl⟩ := form q hq
      exact (S.rest j (inner_of tm hf)).2
  refine ⟨w.1.col l', mem_palette _ _, fun β hβ q hq hw => ?_, X, .inr ⟨fun q hq hf => ⟨by rw [rows q hq hf, abs_zero]; norm_num, fun hn => absurd (rows q hq hf) hn⟩,
    fun β hβ q hq hw => ?_⟩⟩
  · obtain ⟨j, rfl⟩ := form q hq
    exact ⟨tm.lead_near ⟨hβ, hw⟩, not_outside (ne_zero D.n5 D.even hβ) (by
      show offs β (plc r α c τ j).1 ≤ 0
      rw [home β j ⟨hβ, hw⟩, offs_base (ne_zero D.n5 D.even hβ)])⟩
  · obtain ⟨j, rfl⟩ := form q hq
    have hj : Leads (plc r α c τ) β j := ⟨hβ, hw⟩
    refine .inr (.inr (.inr ⟨fun q hq hf => sub_eq_zero.1 (rows q hq hf), .inr ⟨fun q hq hf => ?_, home β j hj, (band β j hj).1, (band β j hj).2⟩⟩))
    obtain ⟨k, rfl⟩ := form q hq
    exact C.absent k (D.inner 0 (inner_of tm hf)) j ((D.third hj).imp And.right And.right)

/-- **The start is over** when no leader goes down any more. -/
theorem over_up (h1 : t ≤ τ) (h2 : τ ≤ T₁) (up : ∀ β p, Leads (plc r α c τ) β p → row X (palette w.1.col).card ≤ (plc r α c τ p).2 ∧
    (plc r α c τ p).2 ≤ (tgt r α c τ p).2 ∧ (tgt r α c τ p).2 ≤ X) : Over r α c τ := by
  have D := C.opn.duo
  have g1 := epochs_le C.mid
  have S := C.state τ h1 (by omega)
  obtain ⟨tm, home⟩ := C.home h1 h2
  have R : ∀ f, Foll w.1.n (plc r α c τ f).1 → tgt r α c τ f = plc r α c τ f ∧ gap w.1.col (plc r α c τ) X f = 0 := fun f hf => S.rest f (inner_of tm hf)
  have R' : ∀ f, Foll w.1.n (plc r α c τ f).1 → gap w.1.col (tgt r α c τ) X f = 0 := fun f hf => by
    obtain ⟨k1, k2⟩ := R f hf
    unfold gap at k2 ⊢; rw [k1]; exact k2
  have tcol : ∀ β p, Leads (plc r α c τ) β p → (tgt r α c τ p).1 = β := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact base_of_offs D.b0 (C.symm.zero h1 h2).2
    · exact base_of_offs D.b0' (C.zero h1 h2).2
  refine .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay τ).framed, fun β q hq => tm.lead_near hq, X, .inr ?_, fun β p hp _ _ => (up β p hp).1⟩)
  exact {
    foll := fun f hf => ⟨congrArg Prod.fst (R f hf).1, by rw [(R f hf).2]; norm_num, by rw [R' f hf]; norm_num⟩
    back := fun f hf h => absurd (R f hf).2 h
    out := fun f hf h => absurd (R' f hf) h
    own := fun f hf h => by rw [(R f hf).2, R' f hf] at h; simp at h
    lead := fun β p hp => .inr (.inr (.inr ⟨fun f hf => ⟨sub_eq_zero.1 (R f hf).2, (R f hf).1⟩, .inr ⟨fun f hf =>
      C.absent f (D.inner 0 (inner_of tm hf)) p ((D.third hp).imp And.right And.right), home β p hp, tcol β p hp, (up β p hp).2.1, (up β p hp).2.2⟩⟩))
    order := fun f hf h => by rw [(R f hf).2, R' f hf] at h; simp at h }

/-- After a look a leader does not go down any more. -/
theorem up_at {s₁ s₂ : ℕ} (h1 : t ≤ s₁) (h2 : s₂ ≤ T₁) (E : r.Epoch s₁ s₂)
    (band : ∀ τ, s₁ ≤ τ → τ ≤ s₂ → ∀ β p, Leads (plc r α c τ) β p → row X (palette w.1.col).card ≤ (plc r α c τ p).2 ∧ (plc r α c τ p).2 ≤ X) :
    (plc r α c s₂ l').2 ≤ (tgt r α c s₂ l').2 ∧ (tgt r α c s₂ l').2 ≤ X := by
  have D := C.opn.duo
  obtain ⟨v, v1, v2, hl, -, -⟩ := SevenLooseCut.next_look D E l'
  have look : ∀ τ, s₁ ≤ τ → τ < s₂ → r.Looks τ l' → (plc r α c (τ + 1) l').2 ≤ (tgt r α c (τ + 1) l').2 ∧ (tgt r α c (τ + 1) l').2 ≤ X := fun τ m1 m2 hl => by
    have k := (C.good (by omega) (by omega) hl (C.sound_at (by omega) (by omega) (band τ m1 m2.le))).2
    rw [(D.look hl).2.1]; exact k
  have key : ∀ τ, v + 1 ≤ τ → τ ≤ s₂ → (plc r α c τ l').2 ≤ (tgt r α c τ l').2 ∧ (tgt r α c τ l').2 ≤ X := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => look v v1 v2 hl
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, -, -⟩
      · rw [e2]
        have e3 : (plc r α c (τ + 1) l').2 = (plc r α c τ l').2 + β * ((tgt r α c τ l').2 - (plc r α c τ l').2) := by rw [e1]; rfl
        exact ⟨by rw [e3]; exact Settle.mix_le b0 b1 i1 le_rfl, i2⟩
      · exact look τ (by omega) (by omega) hl
  exact key s₂ v2 le_rfl

/-- The place of a leader does not come below the lowest row, if its targets do not. -/
theorem above {s₁ : ℕ} (h0 : row X (palette w.1.col).card ≤ (plc r α c t l').2) (lo : ∀ τ, t ≤ τ → τ ≤ s₁ → row X (palette w.1.col).card ≤ (tgt r α c τ l').2) :
    ∀ τ, t ≤ τ → τ ≤ s₁ → row X (palette w.1.col).card ≤ (plc r α c τ l').2 := by
  have D := C.opn.duo
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => h0
  | succ τ hτ ih =>
    intro h
    have i1 := ih (by omega)
    have i2 := lo τ hτ (by omega)
    rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
    · have e3 : (plc r α c (τ + 1) l').2 = (plc r α c τ l').2 + β * ((tgt r α c τ l').2 - (plc r α c τ l').2) := by rw [e1]; rfl
      rw [e3]; nlinarith
    · rw [e2]; exact i1

/-- **The end**: `J + 2` epochs until no leader is above `X`, one more until no leader goes down, and `J + 2` in reserve. -/
theorem ends (hJ : B + 3 * (palette w.1.col).card + 3 ≤ J * (δ / α)) (h0 : row X (palette w.1.col).card ≤ (plc r α c t l).2 ∧ row X (palette w.1.col).card ≤ (plc r α c t l').2)
    (hE : r.EpochsBetween (J + 2 + (1 + (J + 2))) t T₁) : False := by
  have D := C.opn.duo
  have g1 := epochs_le C.mid
  have g2 := epochs_le C.late
  obtain ⟨u₁, E₁, E⟩ := epochs_add _ hE
  obtain ⟨u₂, E₂, E₃⟩ := epochs_add _ E
  obtain ⟨u, E₂, hu⟩ := E₂
  have m1 := epochs_le E₁
  have m2 := epochs_le (a := 1) ⟨u, E₂, le_rfl⟩
  have m3 : u ≤ u₂ := hu
  have m4 := epochs_le E₃
  have lo := fun τ (h1 : t ≤ τ) (h2 : τ ≤ u) => C.not_low hJ h1 (epochs_earlier (by omega : τ ≤ u₂) E₃)
  have lo' := fun τ (h1 : t ≤ τ) (h2 : τ ≤ u) => C.symm.not_low hJ h1 (epochs_earlier (by omega : τ ≤ u₂) E₃)
  have band : ∀ τ, u₁ ≤ τ → τ ≤ u → ∀ β p, Leads (plc r α c τ) β p → row X (palette w.1.col).card ≤ (plc r α c τ p).2 ∧ (plc r α c τ p).2 ≤ X := fun τ h1 h2 β p hp => by
    have E' : r.EpochsBetween (J + 2) t τ := by
      exact epochs_later E₁ h1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨C.symm.above h0.1 lo' τ (by omega) h2, (C.symm.not_high hJ (by omega) (by omega) E').1⟩
    · exact ⟨C.above h0.2 lo τ (by omega) h2, (C.not_high hJ (by omega) (by omega) E').1⟩
  have band' := fun τ h1 h2 => band τ h1 h2
  refine C.opn.opn u (by omega) (C.over_up (by omega) (by omega) fun β p hp => ⟨(band u m2 le_rfl β p hp).1, ?_⟩)
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact C.symm.up_at m1 (by omega) E₂ band
  · exact C.up_at m1 (by omega) E₂ band

end Calm

/-- The number of epochs of `over_of_absent`. -/
def absentEpochs (J N : ℕ) : ℕ := J + 2 + (1 + (J + 2)) + ((N + 2 + 1) + (N + 2 + 1))

/-- **All followers rest on their rows and none has the colour of a leader: the start is over in time**, whatever the leaders have as old targets on their base columns or outside, if their places
are not below the lowest row. -/
theorem over_of_absent (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 7 * (palette w.1.col).card + 8 ≤ J * (δ / α)) (ab : Absent r α c l l')
    (S : Quiet r α c b b' l l' X t) (h0 : row X (palette w.1.col).card ≤ (plc r α c t l).2 ∧ row X (palette w.1.col).card ≤ (plc r α c t l').2)
    (hE : r.EpochsBetween (absentEpochs J N) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  obtain ⟨T₁, E₁, E⟩ := epochs_add _ hE
  obtain ⟨T₂, E₂, E₃⟩ := epochs_add _ E
  exact (calm_of O hn ab hB0 hR (by linarith) E₂ E₃ S).ends (J := J) (by linarith) h0 E₁

/-! ## What a leader sees that gets a new target on its base column -/

/-- **A leader on its base column that gets a new target on it has a final view**: in a view of a service only it stays, or it goes out on a signal ray. -/
theorem final_of_step {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {ε : ℝ} {z : ℝ × ℝ} (h : Team x col e) (hn : 6 ≤ n)
    (hodd : ¬ Odd n) (hl : Leads x b l) (h0 : b ≠ 0) (hT : Turn col x l ε z) (hS : Snd col x l) (hx : (x l).1 = b) (hz : z ≠ x l) (hzb : z.1 = b) :
    ∃ a ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x l a) X := by
  by_contra hF
  have hF' : ∀ a ∈ palette col, ∀ X, ¬ InFinal n (palette col) (seenBy col x l a) X := fun a ha X hI => hF ⟨a, ha, X, hI⟩
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (seenBy col x l a) Ξ := hI.resolve_right fun h => hF' a ha Ξ h
  obtain ⟨S, O⟩ := SevenSeenService.serve_of h hl hI
  have todo : ∃ f, Service.OffRow col x Ξ f := by
    by_contra hno
    have rows : ∀ g, Foll n (x g).1 → (x g).2 = rowOf col Ξ g := fun g hg => by
      by_contra h1; exact hno ⟨g, hg, h1⟩
    have right : ∀ q ∈ seenBy col x l a, Foll n q.1.1 → Right (palette col) Ξ q := fun q hq hf => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      have hj : j ≠ l := fun e' => h.not_foll hl (e' ▸ hf)
      simp only [hj, ite_false]
      exact rows j hf
    refine hF' a ha Ξ ⟨fun q hq hf => ?_, fun β hβ p hp hw => .inr (.inr (.inr ⟨right, .inl (hI.2.2 β hβ p hp hw)⟩))⟩
    have : off (palette col) Ξ q = 0 := sub_eq_zero.2 (right q hq hf)
    exact ⟨by rw [this]; norm_num, fun h => absurd this h⟩
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz', hd⟩ := id hT
  have hTl := Service.team_shift h (x l).2
  have hv0 : (lower (x l).2 x l).2 = 0 := sub_self _
  have hC : Service.InOrder col x x Ξ := ⟨.inl ⟨S, O⟩, SevenSeenService.serve_notLow h S⟩
  have hs6 := (look_six hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs
  have hs3 := (Service.look_same hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs6
  have hu : Service.UnitDest col x l (t.1, t.2 + (x l).2) := ⟨Q, σ, t, hσ, hQ, hs3, rfl⟩
  rcases Service.serve_dest_lead h S todo hl hu with ⟨e1, -⟩ | ⟨f, hf, ho, s, s0, s1, ex, hgo⟩
  · exact hz (by rw [hz', e1]; exact mix_self _ _)
  have hm : f ∈ SevenSeenService.halfOf x b := SevenSeenService.mem_half.2 ⟨hf, ho⟩
  have F := SevenLooseCut.fan_of h hodd hn hl.1 h0
  have hs00 : s = 0 := by
    have h1 := (SevenLooseCut.on_in (col := col) h0 (SevenSeenService.on_iff.2 ex)).1
    rw [hx, SevenOver.offs_self, neg_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (F.pos f hm).1.ne'
  subst hs00
  rcases hgo with ⟨e1, -, -⟩ | ⟨-, e2, -⟩
  swap
  · exact lt_irrefl _ e2
  have e4 := mix_onWay b Ξ (signalFor col x b Ξ f) 0 1 β
  rw [onWay_one, ← ex, zero_add, sub_zero, mul_one] at e4
  have e5 : z = onWay b Ξ (signalFor col x b Ξ f) β := by rw [hz', e1]; exact e4
  have h1 := (SevenLooseCut.on_in (col := col) h0 (SevenSeenService.on_iff.2 e5)).1
  rw [hzb, SevenOver.offs_self, neg_zero] at h1
  have hβ : β = 0 := (mul_eq_zero.1 h1.symm).resolve_right (F.pos f hm).1.ne'
  exact hz (by rw [e5, hβ, ← ex])

/-! ## A last step of a leader while all followers rest -/

/-- `over_of_aloneStep` for the leader `l`, from its final view under `X`. -/
theorem alone_core (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α)) (S : Loose r α c b b' l l' t)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (rest : ∀ f, Inner w.1.n (plc r α c t f).1 → tgt r α c t f = plc r α c t f)
    (hX : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) X)
    (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1) + absentEpochs J N) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have hO' := hO
  push Not at hO'
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hH0 := hH.1
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hE₁ := epochs_fewer hE (Nat.le_add_right _ _)
  have hE₂ := epochs_fewer hE (Nat.le_add_left _ _)
  have hb₀ := fun β p hp => (hb β p hp).1
  have tm := team_le D fun β p hp => (by rw [hb₀ β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have hl := D.lead t
  have near : ∀ f, Foll w.1.n (plc r α c t f).1 → |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 := fun f hf => by
    rw [← lev_gap]; exact final_near hX (inner_of tm hf) (ne_of tm hf hl)
  have high : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).2 ≤ X + (H + 4 * (palette w.1.col).card + 5) := fun β p hp => by
    obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells t)
    have k1 := (abs_le.1 (near g hg.foll)).2
    have k2 : gap w.1.col (plc r α c t) X g = (plc r α c t g).2 - (X - (rk (palette w.1.col) (w.1.col g) + 1 / 2)) := rfl
    have k3 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
    have k4 := hR t (epochs_le hE)
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [(k4.1 g hg).2.1]
    · linarith [(k4.2 g hg).2.1]
  have rim : Rim r α c b l t := rim_base D.b0 (hb _ _ hl).1 (hb _ _ hl).2
  have rim' : Rim r α c b' l' t := rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2
  by_cases hfit : ∀ f, Foll w.1.n (plc r α c t f).1 → Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) X f)
  · by_cases hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p
    · exact hO (over_of_fit D hn hF hH hN (by linarith) hP (fun β p hp => ⟨(hb β p hp).1, (hb β p hp).2, high β p hp⟩)
        (fun f hf => ⟨hfit f hf.foll, by rw [rest f hf]; exact hfit f hf.foll⟩) hE₁)
    · have ab := absent_both D tm hP
      have g0 : ∀ f, Foll w.1.n (plc r α c t f).1 → gap w.1.col (plc r α c t) X f = 0 := fun f hf => by
        by_contra h1
        obtain ⟨β, p, hp, hc, -⟩ := (hfit f hf).2 h1
        exact ab β p hp f hf hc.2.1
      have low : ∀ β p, Leads (plc r α c t) β p → row X (palette w.1.col).card ≤ (plc r α c t p).2 := fun β p hp => by
        have hr : ∀ c : Fin w.1.m, row X (palette w.1.col).card ≤ row X (rk (palette w.1.col) c) := fun c => by
          have h1 : (rk (palette w.1.col) c : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
          unfold row; linarith
        rcases SevenSeenOver.home_place tm (fun f hf => ne_of tm hf hl) hX hp (hb₀ β p hp) with ⟨h1, -⟩ | h1 | ⟨h1, -, -⟩ | ⟨-, h1, -⟩
        · rw [h1]; exact hr _
        · rw [h1]; exact Service.row_card_le _ _
        · exact (hr _).trans h1
        · exact h1
      refine hO (over_of_absent D hn hF hH hN (by linarith) (fun f hf p hp => ?_) ⟨fun f hf => ⟨rest f hf, g0 f hf.foll⟩, S, rim, rim'⟩ ⟨low b l hl, low b' l' (D.lead' t)⟩ hE₂)
      rcases hp with rfl | rfl
      · exact ab b _ hl f (D.inner t hf).foll
      · exact ab b' _ (D.lead' t) f (D.inner t hf).foll
  · push Not at hfit
    obtain ⟨g, hg, hgF⟩ := hfit
    have g0 : gap w.1.col (plc r α c t) X g ≠ 0 := fun h1 => hgF (by rw [h1]; exact .zero)
    obtain ⟨β, q, hq, hc, h3, h4⟩ := final_off hX (inner_of tm hg) (ne_of tm hg hl) (lev_ne g0)
    have ht := towards_lev h4
    have own : w.1.col g = w.1.col q → False := fun hcq =>
      hgF ⟨near g hg, fun _ => ⟨β, q, hq, ⟨hg, hcq, fun k hk hkc => h3 k (ne_of tm hk hl) (inner_of tm hk) (hkc.trans hcq.symm)⟩, ht⟩⟩
    by_cases hql : q = l
    swap
    · rw [ite_eq_right hql] at hc
      exact own hc.symm
    subst hql
    obtain rfl := tm.lead_base hq hl
    have V := held_frozen tm (D.cells t) hn D.even (reads_of_final tm hl hX) near hl hg g0 ht own
    have hz : ∀ f, Inner w.1.n (plc r α c t f).1 → Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = gap w.1.col (plc r α c t) X f :=
      fun f hf => ⟨hf.foll, rfl⟩
    have C := hold_of O hn hH hN V (fun f hf => ⟨hz f hf, by rw [rest f hf]; exact hz f hf⟩) rim rim'
    refine C.blind_end (fun τ _ A hS => ?_) J t le_rfl (by linarith [high _ _ (D.lead' t)]) (epochs_fewer hE₁ (by unfold haltEpochs; omega))
    -- the other leader sees the true colour of the leader that `g` calls
    obtain ⟨a', -, X', hI⟩ := final_of_good A.team A.home (fun f hf => V.near (A.fits f hf)) (D.lead' τ) hS
    obtain rfl := V.read A (D.lead' τ) hI
    have hgτ := (tm.same_foll A.team).2 hg
    have e1 := (A.fits g hgτ).2
    obtain ⟨β₁, q₁, hq₁, hc₁, -, h5⟩ := final_off hI (inner_of A.team hgτ) (ne_of A.team hgτ (D.lead' τ)) (lev_ne (by rw [e1]; exact g0))
    have h6 := towards_lev h5
    rw [e1] at h6
    obtain rfl := A.team.towards_one hq₁.1 hl.1 hgτ h6 (towards_same tm A.team hg ht) (mul_self_pos.2 g0)
    obtain rfl := A.team.lead_one hq₁ (D.lead τ)
    rw [ite_eq_right fun e2 => D.ne (A.team.lead_base (D.lead τ) (by rw [e2]; exact D.lead' τ))] at hc₁
    exact own hc₁.symm

/-- The number of epochs of `over_of_aloneStep`. -/
def aloneEpochs (J N S : ℕ) : ℕ := haltEpochs J N S + absentEpochs J N + (J + N + 6)

/-- **A last step of a leader while all followers rest and all leaders are on their base columns, with their targets, which may be old: the start is over in time.**  Every even `n ≥ 6`, all colourings. -/
theorem over_of_aloneStep (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α)) (S : Loose r α c b b' l l' t)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (rest : ∀ f, Inner w.1.n (plc r α c t f).1 → tgt r α c t f = plc r α c t f) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hS : Snd w.1.col (plc r α c t) p)
    (hz : tgt r α c (t + 1) p ≠ plc r α c t p) (hzb : (tgt r α c (t + 1) p).1 = β) (hE : r.EpochsBetween (aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    ∃ u ≤ T, Over r α c u := by
  have tm := team_le D (inside_of D hS)
  obtain ⟨a, -, X, hX⟩ := final_of_step tm hn D.even hp (ne_zero D.n5 D.even hp.1) (D.look hl).2.2 hS (hb β p hp).1 hz hzb
  have hE' := epochs_fewer hE (Nat.le_add_right _ _)
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact alone_core D hn hF hH hN hJ S hb rest hX hE'
  · exact alone_core D.symm hn hF hH.symm hN hJ S.symm hb rest hX hE'

/-! ## One follower with an old target -/

/-- **What is left of a last step of a leader `p` with one follower `f` pending**, all leaders on their base columns with their targets: `p` has a final view under `X`, and no follower has the
colour of a leader; or some follower is off its row without calling a leader of its own colour; or the target of `f` is at least `3/4` below its row and all other followers have one colour. -/
def Rests (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' p f : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧
    (¬ SevenLastPending.Present r α c l l' ∨
      (∃ g, Inner w.1.n (plc r α c t g).1 ∧ ¬ Fit w.1.col (plc r α c t) g (gap w.1.col (plc r α c t) X g)) ∨
      ((tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4) ∧ ¬ SevenLastFalls.TwoBeside r α c f))

/-- **A last step of a leader with one follower `f` pending: over in time, or `Rests`.** -/
theorem over_or_rests (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (sink : (tgt r α c t f).2 ≤ (plc r α c t f).2)
    (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hS : Snd w.1.col (plc r α c t) p) (hz : tgt r α c (t + 1) p ≠ plc r α c t p)
    (hzb : (tgt r α c (t + 1) p).1 = β) (hE : r.EpochsBetween (aloneEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ X, Rests r α c l l' p f X t := by
  have tm := team_le D (inside_of D hS)
  obtain ⟨a, ha, X, hX⟩ := final_of_step tm hn D.even hp (ne_zero D.n5 D.even hp.1) (D.look hl).2.2 hS (hb β p hp).1 hz hzb
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have hx' := fun h => hx ⟨X, ⟨a, ha, hX⟩, h⟩
  obtain ⟨x1, x2, x3⟩ : _ ∧ _ ∧ _ := ⟨fun h => hx' (.inl h), fun h => hx' (.inr (.inl h)), fun h => hx' (.inr (.inr h))⟩
  have hP := not_not.1 x1
  have hO' := hO
  push Not at hO'
  replace x2 : ∀ g, Inner w.1.n (plc r α c t g).1 → Fit w.1.col (plc r α c t) g (gap w.1.col (plc r α c t) X g) := fun g hg => by_contra fun h => x2 ⟨g, hg, h⟩
  replace x3 : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4) → SevenLastFalls.TwoBeside r α c f := fun h => by_contra fun h' => x3 ⟨h, h'⟩
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hH0 := hH.1
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO'⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have tT := epochs_le hE
  have ge : ∀ g, gap w.1.col (plc r α c t) X g = (plc r α c t g).2 - (X - (rk (palette w.1.col) (w.1.col g) + 1 / 2)) := fun g => rfl
  have re : ∀ g, rowOf w.1.col X g = X - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := fun g => rfl
  have k1 := abs_le.1 (x2 f hf).1
  have k3 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := Nat.cast_nonneg _
  have k5 := SevenLastPending.depth O (D.inner 0 hf) t tT
  rw [ge] at k1
  by_cases bad : Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)
  · refine hO (over_of_fit (J := J) D hn hF hH hN (Ξ := X) (R := H + 4 * (palette w.1.col).card + 5) (by linarith) hP (fun β p hp => ⟨(hb β p hp).1, (hb β p hp).2, ?_⟩)
      (fun k hk => ⟨x2 k hk, ?_⟩) (epochs_fewer hE (by unfold aloneEpochs; omega)))
    · have := hR t tT
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [(this.1 f hf).2.1]
      · linarith [(this.2 f hf).2.1]
    · by_cases h : k = f
      · rw [h]; exact bad
      · rw [rest k h hk]; exact x2 k hk
  · exact hO (SevenLastPlain.over_of_anyOld (D₀ := (palette w.1.col).card + 1) (Ξ := X) D hn hF hH hN (by linarith) (by linarith) hb hf
      (fun k hk hk' => ⟨x2 k hk', by rw [rest k hk hk']; exact x2 k hk'⟩) (by rw [ge]; exact ⟨by linarith, by linarith⟩) (by rw [re]; exact ⟨by linarith, by linarith⟩)
      x3 bad (epochs_fewer hE (Nat.le_add_left _ _)))

/-! ## The reduction with less of case A -/

/-- **`SevenLastSixAway.over_or_left6` with less of case A**, every even `n ≥ 6`.  From `LooseOrder`, in time the start is over, or there is a first last step `t` with moves pending, and one of
these is true.
* (A1) A leader `q` is strictly inside, with its target on its base column; all followers are exactly on their rows under one `X`, and at most one of them has an old target.
* (A2) The step is that of a leader `p`, all leaders are on their base columns with their targets, exactly one follower `f` has an old target, and `Rests` holds.
* (B), (C), (D) as before. -/
theorem over_or_left_alone (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLooseInner.LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastSixAway.leftEpochs6 w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → SevenLooseInner.LooseOrder r α c b b' l l' t) ∧ tgt r α c t ≠ plc r α c t ∧
      ((∃ β q X, Leads (plc r α c t) β q ∧ offs β (plc r α c t q).1 < 0 ∧ (tgt r α c t q).1 = β ∧
          (∀ i, Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0) ∧
          ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c t j ≠ plc r α c t j → i = j) ∨
        (∃ β p f X, Leads (plc r α c t) β p ∧ r.Looks t p ∧ (∀ β q, Leads (plc r α c t) β q → (plc r α c t q).1 = β ∧ (tgt r α c t q).1 = β) ∧
          Inner w.1.n (plc r α c t f).1 ∧ tgt r α c t f ≠ plc r α c t f ∧ (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) ∧
          Rests r α c l l' p f X t) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧ SevenLastFalls.Views w.1.col (plc r α c t) g a X ∧
          SevenLastSixAway.Remains r α c l l' f g a X t) := by
  obtain ⟨T', E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  rcases SevenLastSixAway.over_or_left6 D hn hF hH hN hJ K E₁ with ⟨u, hu, h⟩ | ⟨t, t1, t2, hL, first, S, LO, h0, hA | hB | hC | hD⟩
  · exact .inl ⟨u, hu.trans hT, h⟩
  · have E := epochs_earlier t2 E₂
    by_contra hno
    obtain ⟨hO, hx⟩ := not_or.1 hno
    have hx' := fun h => hx ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, h⟩
    obtain ⟨x1, x2, x3, x4⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨fun h => hx' (.inl h), fun h => hx' (.inr (.inl h)), fun h => hx' (.inr (.inr (.inl h))), fun h => hx' (.inr (.inr (.inr (.inl h))))⟩
    have col : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).1 = β := fun β p hp => by_contra fun h => x3 ⟨β, p, hp, h⟩
    have one : ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c t j ≠ plc r α c t j → i = j :=
      fun i j hi hj h1 h2 => by_contra fun h => x4 ⟨i, j, h, hi, hj, h1, h2⟩
    rcases id hL with ⟨g, hc, hg⟩ | ⟨β, p, hp, h1, hl, hS, hz, hzb⟩
    · exact hA ⟨g, hc, hg⟩
    have hin := inside_of D hS
    have tm := team_le D hin
    by_cases hb₀ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
    swap
    · push Not at hb₀
      obtain ⟨β', q, hq, hoff⟩ := hb₀
      obtain ⟨a, ha, X, hX⟩ := final_of_step tm hn D.even hp (ne_zero D.n5 D.even hp.1) (D.look hl).2.2 hS h1 hz hzb
      have rows := SevenLastSixAway.rows_of_away tm hp hq hoff hX
      exact x1 ⟨β', q, X, hq, lt_of_le_of_ne (hin β' q hq) fun h => hoff (base_of_offs (ne_zero D.n5 D.even hq.1) h), col β' q hq, fun i hi => rows i hi.foll, one⟩
    have hb := fun β p hp => And.intro (hb₀ β p hp) (col β p hp)
    by_cases hr : ∀ f, Inner w.1.n (plc r α c t f).1 → tgt r α c t f = plc r α c t f
    · exact hO (over_of_aloneStep D hn hF hH hN (by linarith) S hb hr hp hl hS hz hzb E)
    push Not at hr
    obtain ⟨f, hf, hft⟩ := hr
    have rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i := fun i hi hi' => by_contra fun h => hi (one i f hi' hf h hft)
    rcases over_or_rests D hn hF hH hN hJ hb hf rest (S.sink f hf) hp hl hS hz hzb E with h | ⟨X, h⟩
    · exact hO h
    · exact x2 ⟨β, p, f, X, hp, hl, hb, hf, hft, rest, h⟩
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inr (.inr (.inl hB))⟩
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inr (.inr (.inr (.inl hC)))⟩
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inr (.inr (.inr (.inr hD)))⟩

end SevenLastAlone

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
