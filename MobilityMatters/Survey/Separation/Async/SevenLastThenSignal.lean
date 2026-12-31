module

public import MobilityMatters.Survey.Separation.Async.SevenLateSignals

@[expose] public section

/-!
# Seventh revision for `separation/async`: final phases seen from the base column do not spoil signals, two colours, even `n ≥ 8`

Hub task 7235, which continues 7230 (`Async/SevenLateSignals.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of
Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on
pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the
printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

`SevenLateSignals.right_or_last` says: four epochs after the start of a stretch a signal is right, or one of two events came
before it in the same half: (a) its leader saw a final phase from its base column, (b) a follower of the half obeyed a last signal.
**Here (a) is removed for two colours**, and for more colours unless two followers of the half have low ranks.  (b) stays.
**`SevenSeen.InsideEnds`, `LateRight` and `LateServiceFirst` stay OPEN.**

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: late signals are right | `SevenLateSignals.LateRight` | **OPEN**, not used here |
| pp. 187-188: a signal is read under the `Ξ` of the last view of its leader, also after final phases seen from the base column | `SevenLastThenSignal.Half.reading` | PROVED (CONDITIONAL: `Half`, three followers or more, that last view at least three epochs after the start, and `hR`: any two rows together are more than `R + 1/3` below `Ξ`) |
| ours: `Unlifted` gives the events `Half` | `SevenLastThenSignal.Unlifted.half` | PROVED (CONDITIONAL: `Unlifted`, so even `n ≥ 8`) |
| ours: every signal of a leader is right after 4 epochs | `SevenLastThenSignal.Unlifted.right` | PROVED (CONDITIONAL: `Unlifted`, and `hK`: any two followers of the half have rank sum at least the number of colours) |
| ours: after 4 epochs a signal is right, or (b), or (a) with two followers of low rank | `SevenLastThenSignal.right_or_low` | PROVED (CONDITIONAL: `n ≥ 8`, `n` even, two colours or more, `Seen`, `Inside`) |
| ours: after 4 epochs a signal is right, or (b) | `SevenLastThenSignal.right_or_lastSignal` | PROVED (CONDITIONAL: the same, and at most two colours) |
| ours: the text of `LateRight` with `C = 4` and two more hypotheses; this is not `LateRight` | `SevenLastThenSignal.lateRight_two` | PROVED (CONDITIONAL: the same, at most two colours, and no last signal is obeyed in the stretch) |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenStartEnds.Seen`, for all leaders: each *Look* of a leader is in a sound view or a homecoming (or the break is complete).
* `SevenSeen.Inside`, for all leaders: neither place nor target is outside the base.
* `Unlifted` (only used inside this file): every view of the leader `l` is a service or a final phase, and no follower of `l` obeys
  a last signal.  Nothing is asked of the views of the other leader or of last signals in the other half.  Also both leaders stay
  within `1/3` of their base columns and not outside, and there is no waiting state and no homecoming.
* `Half`: the events of one half in numbers.  `Unlifted.half` proves it from `Unlifted`.

The rank is that among the colours present, `1, …, κ`; the row of rank `k` is `k + 1/2` below `Ξ`.  As in
`Async/SevenLateSignals.lean`, only signals given while a leader is off its base column are meant (`hoff`), and `RightSignal` says that
the leader *can* read the `Ξ` in its last view.

## Why

Let a signal to `f` be read under `Y`, not under the `X` of the leader's last view at `a₀`, and let it be the first such one in its
leg.  Heights only fall, whatever the leader sees (`Half.fall`), and after a final phase seen from the base column the leader is on
that column until it looks again (`Half.home`).  So the leg of any signal begins with a service, or with a final phase seen from off the
column, and one leg is as in task 7230 (`Half.leg`).

1. Each other follower `c` of the half waits on `X` at `a₀` and is on its row under `Y` now.  Its last signal came before `a₀`, under
   some `Y_c`, and `c` has not gone below the target of that signal (`Half.above`).  With three followers there are two of these, `c`
   and `c'`.
2. If `c'` was on its row under `Y_c` at that signal, then `X ≤ Y_c - ρ c'`.  But `c` was sent to `Y - ρ c` or lower, and
   `Y ≤ X + 1/3`.  So the rank that `c` read is at least `rank c + rank c' + 1`.  With two colours there is no such rank.
3. If `c'` waited on `Y_c`, the signal to `c` was right, so `c` is closer to the base than `c'`.
4. Case 3 for `c` and for `c'` is a contradiction.

Nothing is asked of the way the leader goes down between two services, and the other half is not used after the gate.

## What is left (a flat list)

1. **Last signals of the same half.**  Steps 1 to 3 need that heights only fall.  A last signal lifts a follower by up to `1/2`, and
   for two colours step 2 has only `1/6` to spare (`3` against `5/2 + 1/3`).  By hand, not proved: for the later one of the two signals
   the argument still works, since the other follower only falls after its own last signal.  What is left is that `c'` is lifted from
   its row between the signal to `c` and its own signal.  The argument of `SevenOddLate.Part.right_of_rest` does not ask that
   heights fall, but it needs one other follower that keeps its height within the leg, and here all others move.
2. **Three colours or more, with two followers of one half whose rank sum is less than the number of colours**, after a final phase
   seen from the base column.  One half alone does not exclude it by these inequalities.  The other half has to be used; not done.
3. From `LateRight` to `LateServiceFirst`: a separate task.
4. `n = 6` and odd `n`: not treated here.

No run was found that shows a wrong signal in case 1 or 2.

## Search: evidence, not a proof

Run before the proof: the program of task 7230 (exact arithmetic, integer vectors over a cyclotomic basis, no tolerance) with starts
around a called leader, a directed stop of all robots at one reading, and restarts from states in which a service followed a final
phase or a last signal.  About 8 CPU-minutes, `(n, colours) = (8, 2), (8, 3), (8, 4), (10, 2), (10, 3)`.  No wrong rank and no other
reading than that of the leader's last view among 1055 signals after a final phase seen from the base column and about 1570 after a
last signal of the half.  Controls: the homecoming of task 7160 is found, and wrong ranks are found in the first epoch from planted
targets.  **Weak evidence**: 1051 of the 1055 are from `(10, 2)`, from few restart states, and all but one in the first epoch; `(8, 4)` gave one and
`(10, 3)` none.  The starts are planted; a run need not reach them.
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

namespace SevenLastThenSignal

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same)
open SevenSeenInside (seenBy)
open SevenSeenService
open SevenLateSignals (last_look leg_on stands gate_both half_three obeyed_of LeadReads final_view RightSignal Plain)

/-! ## One half as numbers, with final phases seen from the base column -/

section half

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {R : ℝ} {s T : ℕ}

/-- **The events of one half** from time `s` to `T`, as in `SevenSeenService.Sys`, with one more kind: the leader `q` looks on its
base column and its new target is on the base column too, at any height (`p t = 0`, `p' (t + 1) = 0`).  Also `R` bounds how far
below its reading a signal sends a follower, and a signal is given only from off the base column. -/
structure Half (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (R : ℝ) (s T : ℕ) : Prop where
  geo : Geo H a d ρ κ
  out : q ∉ H
  step : ∀ t, s ≤ t → t < T →
    (r.Looks t q ∧ p (t + 1) = p t ∧ v (t + 1) = v t ∧ (∀ g ∈ H, h (t + 1) g = h t g ∧ z (t + 1) g = z t g) ∧
      ((∃ Ξ, View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1))) ∨ (p t = 0 ∧ p' (t + 1) = 0))) ∨
    (¬ r.Looks t q ∧ ∃ f ∈ H, r.Looks t f ∧ p (t + 1) = p t ∧ v (t + 1) = v t ∧ p' (t + 1) = p' t ∧ v' (t + 1) = v' t ∧
      (∀ g ∈ H, h (t + 1) g = h t g ∧ (g ≠ f → ¬ r.Looks t g ∧ z (t + 1) g = z t g)) ∧
      (z (t + 1) f = h t f ∨
        (p t ≠ 0 ∧ ∃ Ξ, Obeyed H a d ρ (h t) f Ξ (p t) (v t) (z (t + 1) f) ∧ Ξ - R ≤ z (t + 1) f))) ∨
    (¬ r.Looks t q ∧ (∀ g ∈ H, ¬ r.Looks t g) ∧
      (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p (t + 1) = p t + β * (p' t - p t) ∧ v (t + 1) = v t + β * (v' t - v t) ∧
        p' (t + 1) = p' t ∧ v' (t + 1) = v' t) ∧
      ∀ g ∈ H, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ h (t + 1) g = h t g + β * (z t g - h t g) ∧ z (t + 1) g = z t g)

/-- The last time before `k` at which `P` holds, if there is one from `u₀` on. -/
theorem last_such {P : ℕ → Prop} {u₀ k : ℕ} (hex : ∃ u, u₀ ≤ u ∧ u < k ∧ P u) :
    ∃ u, u₀ ≤ u ∧ u < k ∧ P u ∧ ∀ j, u < j → j < k → ¬ P j := by
  obtain ⟨u, u1, u2, u3⟩ := hex
  induction k, (show u + 1 ≤ k from u2) using Nat.le_induction with
  | base => exact ⟨u, u1, u2, u3, fun j j1 j2 => by omega⟩
  | succ k k1 ih =>
    by_cases hk : P k
    · exact ⟨k, by omega, by omega, hk, fun j j1 j2 => by omega⟩
    · obtain ⟨v, v1, v2, v3, v4⟩ := ih (by omega)
      refine ⟨v, v1, by omega, v3, fun j j1 j2 => ?_⟩
      rcases (Nat.lt_succ_iff.1 j2).eq_or_lt with rfl | j2
      · exact hk
      · exact v4 j j1 j2

namespace Half

variable (S : Half r H q a d ρ κ h z p v p' v' R s T)

include S

/-- Between two final phases seen from the base column the events are those of `Sys`. -/
theorem sys {u T' : ℕ} (h1 : s ≤ u) (h2 : T' ≤ T) (hv : ∀ j, u ≤ j → j < T' → r.Looks j q →
    ∃ Ξ, View H a d ρ κ (h j) Ξ (p j) (v j) (p' (j + 1)) (v' (j + 1))) : Sys r H q a d ρ κ h z p v p' v' u T' := by
  refine ⟨S.geo, S.out, fun t t1 t2 => ?_⟩
  rcases S.step t (h1.trans t1) (by omega) with ⟨k1, k2, k3, k4, -⟩ | ⟨k1, f, hf, k2, k3, k4, k5, k6, k7, k8⟩ | k
  · exact .inl ⟨k1, k2, k3, k4, hv t t1 t2 k1⟩
  · exact .inr (.inl ⟨k1, f, hf, k2, k3, k4, k5, k6, k7, k8.imp id fun ⟨_, Ξ, O, _⟩ => ⟨Ξ, O⟩⟩)
  · exact .inr (.inr k)

/-- After one epoch every target of a follower is at or below its place. -/
theorem down {u : ℕ} (hE : r.Epoch s u) (hu : u ≤ T) : ∀ t, u ≤ t → t ≤ T → ∀ g ∈ H, z t g ≤ h t g := by
  intro t h1 h2 g hg
  refine SevenSeenOver.settle (P := fun t => z t g ≤ h t g) hE g hu (fun t t1 t2 hP => ?_) t h1 h2
  rcases S.step t t1 t2 with ⟨hq, -, -, hh, -⟩ | ⟨-, f, hf, hl, -, -, -, -, hh, hz⟩ | ⟨-, hn, -, hh⟩
  · rcases hP with hP | hP
    · rw [(hh g hg).1, (hh g hg).2]; exact hP
    · exact absurd (looks_same hP hq ▸ hg) S.out
  · by_cases hgf : g = f
    · subst hgf
      show z (t + 1) g ≤ h (t + 1) g
      rw [(hh g hg).1]
      rcases hz with hz | ⟨-, Ξ, ⟨A, D, W, -, -, -, -, -, -, -, -, hz⟩, -⟩
      · exact hz.le
      · exact hz
    · obtain ⟨e1, e2⟩ := hh g hg
      obtain ⟨e2, e3⟩ := e2 hgf
      show z (t + 1) g ≤ h (t + 1) g
      rw [e1, e3]; exact hP.resolve_right e2
  · obtain ⟨β, b0, b1, e1, e2⟩ := hh g hg
    have := hP.resolve_right (hn g hg)
    show z (t + 1) g ≤ h (t + 1) g
    rw [e1, e2]; nlinarith

/-- **Heights only fall**, whatever the leader sees. -/
theorem fall {c : Fin w.1.n} (hc : c ∈ H) {u t : ℕ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T)
    (hd : ∀ k, u ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g) : h t c ≤ h u c := by
  induction t, ut using Nat.le_induction with
  | base => exact le_rfl
  | succ t ut ih =>
    refine le_trans ?_ (ih (by omega))
    rcases S.step t (by omega) (by omega) with ⟨-, -, -, hh, -⟩ | ⟨-, f, -, -, -, -, -, -, hh, -⟩ | ⟨-, -, -, hh⟩
    · exact (hh c hc).1.le
    · exact (hh c hc).1.le
    · obtain ⟨β, b0, b1, e1, -⟩ := hh c hc
      have := hd t ut (by omega) c hc
      rw [e1]; nlinarith

/-- **A follower whose *Looks* change nothing for an epoch does not change its height any more.** -/
theorem same_height {c : Fin w.1.n} (hc : c ∈ H) {u u' t : ℕ} (hu : s ≤ u) (E : r.Epoch u u') (h1 : u' ≤ t) (ht : t ≤ T)
    (hn : ∀ k, u ≤ k → k < t → r.Looks k c → z (k + 1) c = h k c) : ∀ k, u' ≤ k → k ≤ t → h k c = h u' c := by
  have uu := E.1
  have rest : ∀ k, u' ≤ k → k ≤ t → z k c = h k c := by
    refine SevenSeenOver.settle E c h1 fun k a1 a2 hP => ?_
    rcases S.step k (by omega) (by omega) with ⟨hq, -, -, hh, -⟩ | ⟨-, f, hf, hl, -, -, -, -, hh, -⟩ | ⟨-, hn', -, hh⟩
    · rw [(hh c hc).1, (hh c hc).2]
      exact hP.resolve_right fun hx => S.out (looks_same hx hq ▸ hc)
    · rw [(hh c hc).1]
      by_cases hcf : c = f
      · subst hcf; exact hn k a1 a2 hl
      · rw [((hh c hc).2 hcf).2]; exact hP.resolve_right ((hh c hc).2 hcf).1
    · obtain ⟨β, -, -, e1, e2⟩ := hh c hc
      rw [e1, e2, hP.resolve_right (hn' c hc)]; ring
  refine Sys.run rfl fun k a1 a2 hP => ?_
  rcases S.step k (by omega) (by omega) with ⟨-, -, -, hh, -⟩ | ⟨-, f, -, -, -, -, -, -, hh, -⟩ | ⟨-, -, -, hh⟩
  · rw [(hh c hc).1]; exact hP
  · rw [(hh c hc).1]; exact hP
  · obtain ⟨β, -, -, e1, -⟩ := hh c hc
    rw [e1, rest k a1 (by omega), hP]; ring

/-- **After its last signal a follower stays at or above the target of that signal**; `k` is the time of the signal. -/
theorem above {c : Fin w.1.n} (hc : c ∈ H) {k t : ℕ} (hk : s ≤ k) (kt : k < t) (ht : t ≤ T) (hl : r.Looks k c)
    (hz : z (k + 1) c ≤ h k c) (hn : ∀ j, k < j → j < t → r.Looks j c → z (j + 1) c = h j c) : z (k + 1) c ≤ h t c := by
  refine (Sys.run (P := fun j => z (k + 1) c ≤ z j c ∧ z (k + 1) c ≤ h j c) (u := k + 1) (T := t) ⟨le_rfl, ?_⟩
    (fun j j1 j2 hP => ?_) t kt le_rfl).2
  · rcases S.step k hk (by omega) with ⟨-, -, -, hh, -⟩ | ⟨-, f, -, -, -, -, -, -, hh, -⟩ | ⟨-, hn', -, -⟩
    · rw [(hh c hc).1]; exact hz
    · rw [(hh c hc).1]; exact hz
    · exact absurd hl (hn' c hc)
  · obtain ⟨i1, i2⟩ := hP
    show z (k + 1) c ≤ z (j + 1) c ∧ z (k + 1) c ≤ h (j + 1) c
    rcases S.step j (by omega) (by omega) with ⟨-, -, -, hh, -⟩ | ⟨-, f, -, hf, -, -, -, -, hh, -⟩ | ⟨-, -, -, hh⟩
    · rw [(hh c hc).1, (hh c hc).2]; exact ⟨i1, i2⟩
    · rw [(hh c hc).1]
      by_cases hcf : c = f
      · subst hcf; rw [hn j (by omega) j2 hf]; exact ⟨i2, i2⟩
      · rw [((hh c hc).2 hcf).2]; exact ⟨i1, i2⟩
    · obtain ⟨β, b0, b1, e1, e2⟩ := hh c hc
      rw [e1, e2]
      exact ⟨i1, by nlinarith [mul_nonneg b0 (sub_nonneg.2 i1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i2)]⟩

/-- After a *Look* on the base column with the target on it, the leader is on the base column until its next *Look*. -/
theorem home {u k : ℕ} (hu : s ≤ u) (uk : u < k) (hk : k ≤ T) (hq : r.Looks u q) (h0 : p u = 0) (h0' : p' (u + 1) = 0)
    (hn : ∀ j, u < j → j < k → ¬ r.Looks j q) : p k = 0 := by
  refine (Sys.run (P := fun j => p j = 0 ∧ p' j = 0) (u := u + 1) (T := k) ⟨?_, h0'⟩ (fun j j1 j2 hP => ?_) k uk le_rfl).1
  · rcases S.step u hu (by omega) with ⟨-, d1, -⟩ | ⟨hq', -⟩ | ⟨hq', -⟩
    · rw [d1, h0]
    · exact absurd hq hq'
    · exact absurd hq hq'
  · obtain ⟨i1, i2⟩ := hP
    show p (j + 1) = 0 ∧ p' (j + 1) = 0
    rcases S.step j (by omega) (by omega) with ⟨hq', -⟩ | ⟨-, f, -, -, d1, -, d3, -⟩ | ⟨-, -, ⟨β, -, -, d1, -, d3, -⟩, -⟩
    · exact absurd hq' (hn j (by omega) j2)
    · exact ⟨by rw [d1, i1], by rw [d3, i2]⟩
    · exact ⟨by rw [d1, i1, i2]; ring, by rw [d3, i2]⟩

/-- **A leader that is off its base column at the time `k` is on a leg that began with a service** (or with a final phase seen
from off the base column): its last *Look* before `k` was no final phase seen from the base column. -/
theorem leg {u₀ k : ℕ} (h0 : s ≤ u₀) (hk : k < T) (hd : ∀ j, u₀ ≤ j → j ≤ T → ∀ g ∈ H, z j g ≤ h j g)
    (hex : ∃ u, u₀ ≤ u ∧ u < k ∧ r.Looks u q) (hp : p k ≠ 0) :
    ∃ u X, u₀ ≤ u ∧ u < k ∧ View H a d ρ κ (h u) X (p u) (v u) (p' (u + 1)) (v' (u + 1)) ∧
      OnLeg H a d ρ (fun g => ∀ g' ∈ H, κ g' < κ g → h u g' = X - ρ g') (h k) (p k) (v k) (p' k) (v' k) X := by
  obtain ⟨u, u1, u2, u3, u4⟩ := last_look hex
  have V : ∃ Ξ, View H a d ρ κ (h u) Ξ (p u) (v u) (p' (u + 1)) (v' (u + 1)) := by
    rcases S.step u (by omega) (by omega) with ⟨-, -, -, -, V | ⟨k1, k2⟩⟩ | ⟨hq', -⟩ | ⟨hq', -⟩
    · exact V
    · exact absurd (S.home (by omega) u2 hk.le u3 k1 k2 u4) hp
    · exact absurd u3 hq'
    · exact absurd u3 hq'
  have S' := S.sys (u := u) (T' := k) (by omega) hk.le fun j j1 j2 hj => by
    rcases j1.eq_or_lt with rfl | j1
    · exact V
    · exact absurd hj (u4 j j1 j2)
  obtain ⟨X, V⟩ := V
  obtain ⟨L₀, -⟩ := S'.view_leg (Q := fun g => ∀ g' ∈ H, κ g' < κ g → h u g' = X - ρ g') le_rfl u2 u3 V fun g _ hx => hx
  exact ⟨u, X, u1, u2, V, (leg_on S' (by omega) u2 le_rfl (fun j j1 j2 => hd j (by omega) (by omega))
    (fun j j1 j2 => u4 j (by omega) j2) L₀).1⟩

/-- **After three epochs every signal is read under the leader's own `Ξ`**, also if the leader saw final phases from its base
column before, for three or more followers, if any two rows together are more than `R + 1/3` below `Ξ` (`hR`).  Here `a₀` is the
leader's last *Look*, `X` its reading there, and the signal is obeyed at the time `t`. -/
theorem reading (h3 : 3 ≤ H.card) (hR : ∀ c ∈ H, ∀ c' ∈ H, c ≠ c' → R + 1 / 3 < ρ c + ρ c') {s₁ s₂ s₃ : ℕ} (E₁ : r.Epoch s s₁)
    (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) {a₀ : ℕ} (h₀ : s₃ ≤ a₀) (hq : r.Looks a₀ q) {X : ℝ}
    (V : View H a d ρ κ (h a₀) X (p a₀) (v a₀) (p' (a₀ + 1)) (v' (a₀ + 1))) :
    ∀ t, a₀ < t → t < T → (∀ k, a₀ < k → k < t → ¬ r.Looks k q) → ∀ f ∈ H, ∀ Ξ' x, r.Looks t f →
      Obeyed H a d ρ (h t) f Ξ' (p t) (v t) x → Ξ' = X := by
  have G := S.geo
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro at' tT hn f hf Ξ' x hlf O
  by_contra hne
  have hd := S.down E₁ (by omega)
  have S' : Sys r H q a d ρ κ h z p v p' v' a₀ (t + 1) := S.sys (by omega) (by omega) fun j j1 j2 hj => by
    rcases j1.eq_or_lt with rfl | j1
    · exact ⟨X, V⟩
    · rcases (Nat.lt_succ_iff.1 j2).eq_or_lt with rfl | j2
      · exact absurd (looks_same hlf hj ▸ hf) S.out
      · exact absurd hj (hn j j1 j2)
  obtain ⟨L₀, hh⟩ := S'.view_leg (Q := fun _ => True) le_rfl (by omega) hq V fun _ _ _ => trivial
  have hn' : ∀ k, a₀ + 1 ≤ k → k < t → ¬ r.Looks k q := fun k k1 k2 => hn k (by omega) k2
  have hd' : ∀ k, a₀ + 1 ≤ k → k ≤ t + 1 → ∀ g ∈ H, z k g ≤ h k g := fun k k1 k2 => hd k (by omega) (by omega)
  obtain ⟨L, low⟩ := leg_on S' (by omega) at' (by omega) hd' hn' L₀
  have W := (L.wrong G O).2 hne
  have up : Ξ' ≤ X + 1 / 3 := by
    obtain ⟨A, D, W', hD, hN, hp1, hv1, -⟩ := id O
    obtain ⟨-, g, hg, σ, σ', s0, s1, -, -, o1, -⟩ := id L
    exact (G.circle hg s0 s1 o1 hD hN hp1 hv1).2.1
  -- the leader is not at a signal point under `X`, place and target
  have no : ∀ c ∈ H, ∀ k, a₀ + 1 ≤ k → k ≤ t → On (a c) (d c) X 1 (p k) (v k) → On (a c) (d c) X 1 (p' k) (v' k) → False := by
    intro c hc k k1 k2 o1 o2
    obtain ⟨A, D, W', hD, hN, hp, hv, -⟩ := O
    exact hne (G.at_point hc (stands S' (by omega) k2 (by omega) (fun j j1 j2 => hn' j (by omega) j2) o1 o2).1 hD hN hp hv)
  -- every other follower waits at the leader's last *Look*
  have waits : ∀ c ∈ H, c ≠ f → h a₀ c = X := by
    intro c hc hcf
    obtain ⟨w1, w2⟩ := W c hc hcf
    have lt := (L.wrong G O).1
    have lc := low c hc
    rw [hh c hc] at lc
    rcases V.1 c hc with h1 | h1 | ⟨h1, -, h2⟩
    · exact h1
    · exact absurd (le_antisymm (by linarith) lt) hne
    · exfalso
      obtain ⟨-, g, hg, σ, σ', s0, s1, s0', s1', o1, o2, -, c2, -⟩ := id V
      obtain ⟨es, rfl⟩ := G.ray hc hg one_pos s0 h2 o1
      subst es
      have : σ' = 1 := by
        by_contra hx
        exact h1.ne' (c2 (lt_of_le_of_ne s1' hx))
      subst this
      rcases S'.step a₀ le_rfl (by omega) with ⟨-, d1, d2, -, -⟩ | ⟨hq'', -⟩ | ⟨hq'', -⟩
      · exact no c hc _ le_rfl at' (by rw [d1, d2]; exact h2) o2
      · exact absurd hq hq''
      · exact absurd hq hq''
  -- its last signal came before that *Look*, and it did not go below the target of this signal
  have early : ∀ c ∈ H, c ≠ f → ∃ k Y, s₂ ≤ k ∧ k < a₀ ∧ p k ≠ 0 ∧ Obeyed H a d ρ (h k) c Y (p k) (v k) (z (k + 1) c) ∧
      Y - R ≤ z (k + 1) c ∧ z (k + 1) c ≤ h t c := by
    intro c hc hcf
    have hex : ∃ k, s₂ ≤ k ∧ k < t ∧ (r.Looks k c ∧ z (k + 1) c ≠ h k c) := by
      by_contra hno
      push Not at hno
      have eq := S.same_height hc (by omega) E₃ (show s₃ ≤ t by omega) tT.le hno
      have h5 := eq a₀ h₀ at'.le
      have h6 := eq t (by omega) le_rfl
      have := (W c hc hcf).1
      linarith [waits c hc hcf]
    obtain ⟨k, k1, k2, ⟨kl, kz⟩, k4⟩ := last_such hex
    obtain ⟨hp, Y, O', hY⟩ : p k ≠ 0 ∧ ∃ Y, Obeyed H a d ρ (h k) c Y (p k) (v k) (z (k + 1) c) ∧ Y - R ≤ z (k + 1) c := by
      rcases S.step k (by omega) (by omega) with ⟨hq', -⟩ | ⟨-, f', hf', hl', -, -, -, -, -, hz⟩ | ⟨-, hn'', -⟩
      · exact absurd (looks_same kl hq' ▸ hc) S.out
      · obtain rfl := looks_same kl hl'
        exact hz.resolve_left kz
      · exact absurd kl (hn'' c hc)
    have kb : k < a₀ := by
      by_contra hk
      rcases (not_lt.1 hk).eq_or_lt with rfl | h4
      · exact S.out (looks_same kl hq ▸ hc)
      obtain rfl := ih k k2 h4 (by omega) (fun j j1 j2 => hn j j1 (by omega)) c hc Y _ kl O'
      obtain ⟨Lk, -⟩ := leg_on S' (by omega) h4 (by omega) hd' (fun j j1 j2 => hn' j j1 (by omega)) L₀
      rcases (Lk.right G O').2.2.2.2 with h5 | ⟨h5, h6⟩
      · exact kz h5
      · exact no c hc k h4 k2.le h5 h6
    refine ⟨k, Y, k1, kb, hp, O', hY, S.above hc (by omega) k2 tT.le kl ?_ fun j j1 j2 hl => ?_⟩
    · obtain ⟨A, D, W', -, -, -, -, -, -, -, -, h9⟩ := O'
      exact h9
    · by_contra hx
      exact k4 j j1 j2 ⟨hl, hx⟩
  obtain ⟨c, hc, c', hc', hcc⟩ := Finset.one_lt_card.1 (show 1 < (H.erase f).card by
    have := Finset.pred_card_le_card_erase (s := H) (a := f); omega)
  rw [Finset.mem_erase] at hc hc'
  -- of two such followers each is closer to the base than the other
  have less : ∀ {c c'}, c ∈ H → c ≠ f → c' ∈ H → c' ≠ f → c' ≠ c → κ c < κ c' := by
    intro c c' hc hcf hc' hcf' hne'
    obtain ⟨k, Y, k1, k2, hp, O', r1, r2⟩ := early c hc hcf
    have m : X ≤ h k c' := by
      rw [← waits c' hc' hcf']
      exact S.fall hc' (by omega) k2.le (by omega) fun j j1 j2 => hd j (by omega) j2
    have good : h k c' = Y ∨ h k c' = Y - ρ c' := by
      obtain ⟨A, D, W', -, -, -, -, ho, -⟩ := O'
      exact ho c' hc' hne'
    have hρ := G.row c' hc'
    rcases good with g1 | g1
    · -- `c'` waits as well: the signal for `c` is right
      obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E₂ q
      obtain ⟨u, X₀, u1, u2, -, L'⟩ := S.leg (u₀ := s₁) (by omega) (show k < T by omega) hd ⟨u₀, v1, by omega, v3⟩ hp
      obtain rfl : Y = X₀ := by
        by_contra hY
        have := ((L'.wrong G O').2 hY c' hc' hne').2
        linarith
      have hQ : ∀ g' ∈ H, κ g' < κ c → h u g' = Y - ρ g' := (L'.right G O').1
      by_contra hlt
      have hlt : κ c' < κ c := lt_of_le_of_ne (not_lt.1 hlt) fun e => hne' (G.key c' hc' c hc e)
      have h1 := hQ c' hc' hlt
      have := S.fall hc' (show s ≤ u by omega) u2.le (by omega) fun j j1 j2 => hd j (by omega) j2
      linarith
    · -- `c'` is on its row already: `c` was sent too far down
      exfalso
      have h1 := (W c hc hcf).2
      have h2 := hR c hc c' hc' (Ne.symm hne')
      linarith
  exact lt_asymm (less hc.2 hc.1 hc'.2 hc'.1 (Ne.symm hcc)) (less hc'.2 hc'.1 hc.2 hc.1 hcc)

end Half

end half

/-! ## Signals in a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **A stretch without last signals in the half of `l`**: each view of `l` is a service or a final phase, seen from anywhere, and
none of its own followers obeys a last signal.  Nothing is asked of the other half.  The other fields are those of
`SevenLateSignals.Plain`: `n ≥ 8`, the two leaders (`Duo`), both within `1/3` of their base columns and not outside (`near`), no
waiting state and no homecoming (`quiet`). -/
structure Unlifted (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  n8 : 8 ≤ w.1.n
  near : ∀ t, s ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p →
    (|(plc r α c t p).1 - β| < 1 / 3 ∧ |(tgt r α c t p).1 - β| < 1 / 3) ∧ ¬ Outside β (plc r α c t p).1
  quiet : ∀ t, s ≤ t → t ≤ T → (¬ ∃ H, SevenOver.WaitX (plc r α c t) H) ∧ ¬ ∃ H, SevenOver.HomeX (plc r α c t) H
  view : ∀ t, s ≤ t → t < T → r.Looks t l →
    (∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ) ∨ SeesFinal r α c t l
  sign : ∀ t, s ≤ t → t < T → ∀ g, Own b (plc r α c t g).1 → ¬ LastSignal r α c t g

namespace Unlifted

variable (B : Unlifted r α c e b b' l l' s T)

include B

theorem team {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := by
  refine ⟨B.duo.n5, fun j => ?_, B.duo.two, w.2.2.2⟩
  rcases B.duo.cells t j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, (B.near t h1 h2 _ j ⟨hb, hw⟩).1.1⟩
  · exact .inr h

/-- One *Look* of the leader, in the numbers of its half; or it looks on its base column and its target is on it too. -/
theorem look {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hq : r.Looks t l) : (∃ Ξ, LeadReads w.1.col (plc r α c t) l Ξ ∧
    View (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col)
      (far (plc r α c s) b) (fun g => (plc r α c t g).2) Ξ ((plc r α c t l).1 - b) (plc r α c t l).2
      ((tgt r α c (t + 1) l).1 - b) (tgt r α c (t + 1) l).2) ∨
    ((plc r α c t l).1 - b = 0 ∧ (tgt r α c (t + 1) l).1 - b = 0) := by
  have D := B.duo
  have h₀ := B.team le_rfl (h1.trans h2.le)
  have h := B.team h1 h2.le
  obtain ⟨-, -, hT⟩ := D.look hq
  obtain ⟨q1, q2⟩ := B.quiet t h1 h2.le
  by_cases hF : SeesFinal r α c t l
  · obtain ⟨a, ha, Ξ, hI⟩ := id hF
    by_cases hx : (plc r α c t l).1 = b
    · right
      have hex : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Ξ f = 0 := by
        obtain ⟨N, hN, hNK⟩ := SevenSeenInside.many D
        have h8 := B.n8
        obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
        obtain ⟨i1, k1⟩ := (hNK g).1 hg
        obtain ⟨i2, k2⟩ := (hNK g').1 hg'
        rcases SevenSeenInside.one_off D (D.lead t) hI i1 i2 k1 k2 hne with h | h
        · exact ⟨g, (D.inner t i1).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
        · exact ⟨g', (D.inner t i2).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
      obtain ⟨zt, β, b0, b1, hz, -, hc⟩ := SevenSeenOver.lead_go h D.even (D.lead t) hT q2 q1
        (fun β p hp => (B.near t h1 h2.le β p hp).2) ha hI hex
      have base : zt.1 = b := by
        rcases hc with ⟨-, h⟩ | ⟨-, h, -⟩
        · rw [h]
        · exact h
      refine ⟨by rw [hx, sub_self], ?_⟩
      rw [hz]; unfold partWay; simp only; rw [base, hx]; ring
    · exact .inl ⟨Ξ, .inr ⟨a, ha, hI⟩, final_view h₀ h D.even (D.lead t) hT q2 q1
        (fun β p hp => (B.near t h1 h2.le β p hp).2) ha hI hx⟩
  · obtain ⟨a, Ξ, hI⟩ := (B.view t h1 h2 hq).resolve_right hF
    obtain ⟨S, O⟩ := lead_look h (D.lead t) hT hI hF
    have V := view_of h₀ h (D.lead t) S O fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    exact .inl ⟨Ξ, .inl ⟨a, hI⟩, V⟩

/-- **The events of the half of `l`** are those of `Half`; a signal sends a follower at most to the row of the last colour. -/
theorem half (hsT : s ≤ T) : Half r (halfOf (plc r α c s) b) l (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b)
    (below w.1.col) (far (plc r α c s) b) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2)
    (fun t => (plc r α c t l).1 - b) (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - b) (fun t => (tgt r α c t l).2)
    ((palette w.1.col).card + 1 / 2) s T := by
  have D := B.duo
  have h₀ := B.team le_rfl hsT
  have hn := B.n8
  refine ⟨geo_of h₀ D.even (by omega) (D.lead s).1, fun hm => h₀.not_foll (D.lead s) (mem_half.1 hm).1, fun t h1 h2 => ?_⟩
  have h := B.team h1 h2.le
  have keep : ∀ i, ¬ r.Looks t i → tgt r α c (t + 1) i = tgt r α c t i := fun i hi => by
    rcases D.one t i with ⟨β, -, -, -, h2⟩ | h'
    · exact h2
    · exact absurd h'.1 hi
  by_cases hq : r.Looks t l
  · obtain ⟨-, x2, -⟩ := D.look hq
    refine .inl ⟨hq, by simp only [x2], by simp only [x2], fun g hg => ⟨by simp only [x2], ?_⟩,
      (B.look h1 h2 hq).imp (fun ⟨Ξ, _, V⟩ => ⟨Ξ, V⟩) id⟩
    show (tgt r α c (t + 1) g).2 = (tgt r α c t g).2
    rw [keep g fun hx => h₀.not_foll (D.lead s) (looks_same hx hq ▸ (mem_half.1 hg).1)]
  by_cases hf : ∃ f ∈ halfOf (plc r α c s) b, r.Looks t f
  · obtain ⟨f, hf, hlf⟩ := hf
    obtain ⟨-, x2, hT⟩ := D.look hlf
    obtain ⟨hff, hfo⟩ := (same_half h₀ h).1 hf
    refine .inr (.inl ⟨hq, f, hf, hlf, by simp only [x2], by simp only [x2], by simp only [keep l hq], by simp only [keep l hq],
      fun g hg => ⟨by simp only [x2], fun hgf => ?_⟩, ?_⟩)
    · have hx : ¬ r.Looks t g := fun hx => hgf (looks_same hx hlf)
      exact ⟨hx, by simp only [keep g hx]⟩
    by_cases hm : tgt r α c (t + 1) f = plc r α c t f
    · exact .inl (by simp only [hm])
    obtain ⟨q1, q2⟩ := B.quiet t h1 h2.le
    have hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β := by
      by_contra hno
      push Not at hno
      exact B.sign t h1 h2 f hfo ⟨hff, ⟨hlf, hm⟩, hno⟩
    obtain ⟨b₁, l₁, Ξ, k, Rd, r1, r2⟩ := gate_both h (by omega) D.even q1 q2 hff hT hm hoff
    obtain rfl := own_unique (D.lead t).1 Rd.lead.1 (h.onCol hff) hfo Rd.own
    obtain rfl := h.lead_one (D.lead t) Rd.lead
    refine .inr ⟨fun h0 => ?_, Ξ, obeyed_of h₀ h hff Rd r1 r2, ?_⟩
    · obtain ⟨σ, a, d, hσ, ha, -, -, -, hs⟩ := sig_form Rd.lead.1 (h.onCol hff) Rd.own hff Rd.k1 Rd.k2
      have h9 : (plc r α c t l).1 = b + σ * a := congrArg Prod.fst (Rd.point.trans (hs Ξ))
      have h0 : (plc r α c t l).1 - b = 0 := h0
      rcases hσ with rfl | rfl <;> linarith
    · have hk : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast Rd.k2
      refine le_trans ?_ r1
      unfold row; linarith
  · push Not at hf
    refine .inr (.inr ⟨hq, hf, ?_, fun g hg => ?_⟩)
    · rcases D.one t l with ⟨β, b0, b1, x1, x2⟩ | h'
      · refine ⟨β, b0, b1, ?_, ?_, by simp only [x2], by simp only [x2]⟩
        · simp only [x1]; unfold partWay; simp only; ring
        · simp only [x1]; unfold partWay; simp only
      · exact absurd h'.1 hq
    · rcases D.one t g with ⟨β, b0, b1, x1, x2⟩ | h'
      · refine ⟨β, b0, b1, ?_, by simp only [x2]⟩
        simp only [x1]; unfold partWay; simp only
      · exact absurd h'.1 (hf g hg)

/-- **Every signal of `l` is right after four epochs**, if no follower of `l` obeys a last signal, and any two followers of `l`
have ranks whose sum is at least the number of colours (`hK`; always so for two colours). -/
theorem right {m t : ℕ} {f : Fin w.1.n} (hE : r.EpochsBetween 4 s m) (h1 : m ≤ t) (h2 : t < T)
    (hK : ∀ g g', g ≠ g' → Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → Foll w.1.n (plc r α c t g').1 →
      Own b (plc r α c t g').1 → (palette w.1.col).card ≤ rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col g'))
    (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : SevenNoSink.Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) : RightSignal r α c b l t f := by
  have D := B.duo
  have hn := B.n8
  obtain ⟨s₁, E₁, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₂, E₂, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₃, E₃, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₄, E₄, hE, l4⟩ := Sys.split_epoch hE
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  have h₀ := B.team le_rfl (show s ≤ T by omega)
  have h := B.team (show s ≤ t by omega) h2.le
  have S := B.half (show s ≤ T by omega)
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E₄ l
  obtain ⟨u, u1, u2, u3, u4⟩ := last_look (k := t) ⟨u₀, v1, by omega, v3⟩
  obtain ⟨-, x2, hT⟩ := D.look hM.1
  obtain ⟨q1, q2⟩ := B.quiet t (by omega) h2.le
  obtain ⟨b₁, l₁, Ξ, k, Rd, r1, r2⟩ := gate_both h (by omega) D.even q1 q2 hf hT hM.2 hoff
  obtain rfl := own_unique (D.lead t).1 Rd.lead.1 (h.onCol hf) ho Rd.own
  obtain rfl := h.lead_one (D.lead t) Rd.lead
  have O := obeyed_of h₀ h hf Rd r1 r2
  have hm := (same_half (b := b) h₀ h).2 ⟨hf, ho⟩
  -- the leader is off its base column, so its last view was no final phase seen from there
  have off : (plc r α c t l).1 - b ≠ 0 := fun h0 => by
    obtain ⟨σ, a, d, hσ, ha, -, -, -, hs⟩ := sig_form Rd.lead.1 (h.onCol hf) Rd.own hf Rd.k1 Rd.k2
    have h9 : (plc r α c t l).1 = b + σ * a := congrArg Prod.fst (Rd.point.trans (hs Ξ))
    rcases hσ with rfl | rfl <;> linarith
  obtain ⟨X, hX, V⟩ := (B.look (show s ≤ u by omega) (show u < T by omega) u3).resolve_right fun h0 =>
    off (S.home (by omega) u2 h2.le u3 h0.1 h0.2 u4)
  have hR : ∀ g ∈ halfOf (plc r α c s) b, ∀ g' ∈ halfOf (plc r α c s) b, g ≠ g' →
      ((palette w.1.col).card + 1 / 2 : ℝ) + 1 / 3 < below w.1.col g + below w.1.col g' := by
    intro g hg g' hg' hne
    obtain ⟨g1, g2⟩ := (same_half h₀ h).1 hg
    obtain ⟨g3, g4⟩ := (same_half h₀ h).1 hg'
    have : ((palette w.1.col).card : ℝ) ≤ rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col g') := by
      exact_mod_cast hK g g' hne g1 g2 g3 g4
    unfold below; linarith
  obtain rfl := S.reading (half_three h₀ D.even hn (D.lead s).1) hR E₁ E₂ E₃ u1 u3 V t u2 h2 u4 f hm Ξ _ hM.1 O
  have S' := S.sys (u := u) (T' := t) (by omega) h2.le fun j j1 j2 hj => by
    rcases j1.eq_or_lt with rfl | j1
    · exact ⟨Ξ, V⟩
    · exact absurd hj (u4 j j1 j2)
  obtain ⟨L₀, -⟩ := S'.view_leg (Q := fun _ => True) le_rfl u2 u3 V fun _ _ _ => trivial
  obtain ⟨L, -⟩ := leg_on S' (by omega) u2 le_rfl (fun k k1 k2 => S.down E₁ (by omega) k (by omega) (by omega))
    (fun k k1 k2 => u4 k (by omega) k2) L₀
  obtain ⟨-, r3, -, -, r5⟩ := L.right S.geo O
  -- the target is not the place, and both are in one column
  have hcol : (tgt r α c (t + 1) f).1 = (plc r α c t f).1 := by
    have hi : Inner w.1.n (plc r α c t f).1 := fun β hb hw => h.not_foll ⟨hb, hw⟩ hf
    have hc : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hi), Settle.inner_at D.n5 (D.cells t) hi]
  obtain ⟨o1, o2⟩ := r5.resolve_left fun hx => hM.2 (Prod.ext hcol hx)
  have p1 := on_iff.1 o1
  have p2 := on_iff.1 o2
  rw [onWay_one, ← h₀.same_signal h (mem_half.1 hm).1] at p1 p2
  have hk : k = rk (palette w.1.col) (w.1.col f) := (h.way_decode (Ξ := Ξ) (D.lead t).1 hf ho hf ho zero_le_one le_rfl Rd.k1 Rd.k2 (by
    rw [onWay_one, ← p1]; exact Rd.point)).2.2
  subst hk
  refine ⟨Ξ, u, u2, u3, u4, hX, Rd, r1, fun t' t1 hn' => ?_⟩
  have stand : plc r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f ∧ tgt r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f := by
    induction t', t1 using Nat.le_induction with
    | base => exact ⟨p1, p2⟩
    | succ t' t1 ih =>
      obtain ⟨i1, i2⟩ := ih fun k k1 k2 => hn' k k1 (by omega)
      obtain ⟨β, -, -, x3, x4⟩ := (D.one t' l).resolve_right fun hx => hn' t' t1 (by omega) hx.1
      exact ⟨by rw [x3, i1, i2, SevenSeenInside.way_rest], by rw [x4, i2]⟩
  exact stand.1

end Unlifted

/-- **After four epochs a signal is right, or a last signal was obeyed in the same half before it, or the leader saw a final phase
from its base column and two of its followers have colours of low rank**, even `n ≥ 8`, under the hypotheses `Seen` and `Inside`
of `InsideEnds`.  Low means: the sum of the two ranks is less than the number of colours. -/
theorem right_or_low (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    {m t : ℕ} (hE : r.EpochsBetween 4 s m) (h1 : m ≤ t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
      (∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) ∨
      ((∃ u, s ≤ u ∧ u < t ∧ r.Looks u l ∧ SeesFinal r α c u l ∧ (plc r α c u l).1 = b) ∧
        ∃ g g', g ≠ g' ∧ Foll w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 ∧ Foll w.1.n (plc r α c t g').1 ∧
          Own b (plc r α c t g').1 ∧
          rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col g') < (palette w.1.col).card)) := by
  have sm := epochs_le hE
  obtain ⟨e, b, b', l, l', D, hN, hQ, hV⟩ := stretch hδ hr (by omega) ho h2 hF hS hI
  -- the leader of the half of `f`
  have main : ∀ {b b' l l'}, Duo r α c e b b' l l' → Own b (plc r α c t f).1 → ∃ b l, Leads (plc r α c t) b l ∧
      Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
        (∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) ∨
        ((∃ u, s ≤ u ∧ u < t ∧ r.Looks u l ∧ SeesFinal r α c u l ∧ (plc r α c u l).1 = b) ∧
          ∃ g g', g ≠ g' ∧ Foll w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 ∧ Foll w.1.n (plc r α c t g').1 ∧
            Own b (plc r α c t g').1 ∧
            rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col g') < (palette w.1.col).card)) := by
    intro b b' l l' D hfo
    refine ⟨b, l, D.lead t, hfo, ?_⟩
    by_cases c2 : ∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g
    · exact .inr (.inl c2)
    have sign : ∀ u, s ≤ u → u < t + 1 → ∀ g, Own b (plc r α c u g).1 → ¬ LastSignal r α c u g := fun u a1 a2 g hg hL => by
      rcases (Nat.lt_succ_iff.1 a2).eq_or_lt with rfl | a2
      · obtain ⟨β, p, hp, hne⟩ := hoff
        exact hne (hL.2.2 β p hp)
      · exact c2 ⟨u, g, a1, a2, hg, hL⟩
    have B : Unlifted r α c e b b' l l' s (t + 1) := ⟨D, hn, fun u a1 a2 => hN u a1 (by omega),
      fun u a1 a2 => hQ u a1 (by omega), fun u a1 a2 hl => hV u a1 (by omega) b l (D.lead u) hl, sign⟩
    by_cases hK : ∃ g g', g ≠ g' ∧ Foll w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 ∧ Foll w.1.n (plc r α c t g').1 ∧
        Own b (plc r α c t g').1 ∧
        rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col g') < (palette w.1.col).card
    swap
    · left
      push Not at hK
      exact B.right hE h1 (Nat.lt_succ_self t) hK hf hfo hM hoff
    by_cases c1 : ∃ u, s ≤ u ∧ u < t ∧ r.Looks u l ∧ SeesFinal r α c u l ∧ (plc r α c u l).1 = b
    · exact .inr (.inr ⟨c1, hK⟩)
    left
    refine Plain.right ⟨B.duo, B.n8, B.near, B.quiet, B.view, fun u a1 a2 hl hF hx => ?_, B.sign⟩ hE h1 (Nat.lt_succ_self t)
      hf hfo hM hoff
    rcases (Nat.lt_succ_iff.1 a2).eq_or_lt with rfl | a2
    · exact hf b (D.lead u).1 (by
        have := (hN u a1 h3.le b l (D.lead u)).1.1
        rw [looks_same hM.1 hl]; exact this)
    · exact c1 ⟨u, a1, a2, hl, hF, hx⟩
  by_cases hfo : Own b (plc r α c t f).1
  · exact main D hfo
  · refine main D.symm ?_
    by_contra hfo'
    exact D.ne (not_own_one (D.lead t).1 (D.lead' t).1 hfo hfo')

/-- **Two colours: after four epochs a signal is right, or a last signal was obeyed in the same half before it**, even `n ≥ 8`,
under `Seen` and `Inside`.  Final phases that the leader sees from its base column do no harm. -/
theorem right_or_lastSignal (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hK : (palette w.1.col).card ≤ 2)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    {m t : ℕ} (hE : r.EpochsBetween 4 s m) (h1 : m ≤ t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
      ∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) := by
  obtain ⟨b, l, hl, hfo, h | h | ⟨-, g, g', -, -, -, -, -, h⟩⟩ := right_or_low hδ hr hn ho h2 hF hS hI hE h1 h3 hf hM hoff
  · exact ⟨b, l, hl, hfo, .inl h⟩
  · exact ⟨b, l, hl, hfo, .inr h⟩
  · have a1 := rk_pos (mem_palette w.1.col g)
    have a2 := rk_pos (mem_palette w.1.col g')
    omega

/-- **`LateRight` for two colours without last signals**, with `C = 4`: the text of `SevenLateSignals.LateRight` with two more
hypotheses, two colours (`hK`) and no last signal obeyed in the stretch (`hL`). -/
theorem lateRight_two (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hK : (palette w.1.col).card ≤ 2)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {m : ℕ} (hE : r.EpochsBetween 4 s m)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hL : ∀ t, s ≤ t → t < T → ∀ g, ¬ LastSignal r α c t g) :
    ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → SevenNoSink.Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f := by
  intro t f h1 h3 hf hM hoff
  obtain ⟨b, l, hl, hfo, h | ⟨u, g, u1, u2, -, h⟩⟩ :=
    right_or_lastSignal hδ hr hn ho h2 hK hF hyp.1 hyp.2 hE h1 h3 hf hM hoff
  · exact ⟨b, l, hl, hfo, h⟩
  · exact absurd h (hL u u1 (u2.trans h3) g)

end runs

end SevenLastThenSignal

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
