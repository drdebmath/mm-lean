module

public import MobilityMatters.Survey.Separation.Async.SevenLateStill

@[expose] public section

/-!
# Seventh revision for `separation/async`: signals and last signals do not alternate, if late signals are held.  Even `n ≥ 8`

Hub task 7327, which continues 7319 (`Async/SevenLateStill.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of
Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on pp. 187-188, LAST
SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task 7113), never the printed
one: nothing here says that the paper is right or wrong.  The paper has no statement of this form; all statements below are ours.  No survey
row is booked.

A *signal* is here a *Look* that moves a follower while some leader is off its base column; if all leaders are on their base columns it is a *last signal*.

**Result: `LateHeld` gives `LateStill`, and so it gives `LateGap`** (`lateStill_of_held`, `lateGap_of_held`).  `LateHeld` is OPEN, so `LateStill` and
`LateGap` are not proved without a hypothesis.

| source | Lean (`SevenLateGap.`) | status |
|---|---|---|
| ours: the state of the followers at a signal and at the next last signal | `Chain.same_level`, `Chain.near_all`, `Chain.on_row` | PROVED (CONDITIONAL: `Chain`: `Field`, `AllHeld`, two epochs, a signal, then a last signal, no move between) |
| ours: the reader of this last signal does not read a foreign rank | `odd_far`, `Chain.no_foreign` | PROVED (CONDITIONAL: `Field`, `AllHeld`; `Chain` for the second) |
| ours: no leader leaves its column after the last signal | `Chain.no_old`, `Chain.no_low`, `Chain.stays` | PROVED (CONDITIONAL: `Chain`) |
| ours, item (2): a signal, a last signal, and no signal after that | `no_return` | PROVED (CONDITIONAL: `Field`, `AllHeld`, two epochs) |
| ours: after `68` epochs no signal follows a last signal | `still_from` | PROVED (CONDITIONAL: `Field`, `AllHeld`) |
| ours: `LateStill` | `lateStill_of_held` | PROVED (CONDITIONAL: `LateHeld`, open) |
| ours, item (3): `LateGap` | `lateGap_of_held` | PROVED (CONDITIONAL: `LateHeld`, open) |
| ours: late last signals read own ranks | `lateOwn_of_held` | PROVED (CONDITIONAL: `LateHeld`, open) |
| ours: `LateHeld` and `LateStill` say the same | `lateHeld_iff_still` | PROVED (CONDITIONAL: `LateRight`, open); an equivalence of open statements |
| ours: every stretch gets to a time that is `Over` | `over_of_held` | PROVED (CONDITIONAL: `LateHeld`, open) |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no
homecoming, every view of a leader a service or a final phase.  `AllHeld` (`SevenHeldService.lean`): every signal is right and is held until it is
obeyed.  `LateHeld` (`SevenHeldSignals.lean`): from `C` epochs on all signals are right and held.  `LateRight` (`SevenLateSignals.lean`): from `C`
epochs on all signals are right.  The last two are open.

## The proof

Take a signal, the first last signal `u` after it, and the last signal of the first sort `v` before `u`.  So nobody obeys anything between `v` and `u`.
Let `f` obey at `v` the leader `l` under the level `Y`; `l'` is the other leader.  The *level* of a follower is its height plus the distance of its row.

1. **Levels** (`Chain`).  At `v` every follower but `f` is on `Y`, on its row, or above its row while `l'` is at its signal point; the last is so for one
   follower at most.  Two mute followers that glide to one level at `u` were less than `1` apart at `v` (`pair_apart`), so they were on one level and did not
   move (`SevenForeignChain.pair_level`).  Hence `u` is read under `Y`, all followers are within `1/4` of their rows at `u`, and at `v` all but `f` and the
   sliding one were exactly on their rows.
2. **The sliding follower does not read a foreign rank** (`odd_far`).  A foreign rank `k ≥ 1` would put its level between `Y + 3/4` and `Y + ρ - 5/4`.  But
   `l'` gets home from the signal point only after a *Look* in which this follower is on the level or on the row of the service, and farther out on a ray the
   level that is read is not higher (`farther`).  From there it glides at most `1/2`, which does not reach this interval.
3. **The first departure after `u`.**  The leader stood on its column at `(β, X)` since its last *Look* `x₀`, and saw a follower of its half on `X`.
   * `x₀` before `v` (`Chain.no_old`): then it is `l'`.  By induction over the time every signal of `l` until `v` is under `X` with this follower on `X`,
     because the follower falls by at most `1` between two signals (`low_after`).  This contradicts that it is on its row at `v`.
   * `x₀` between `v` and `u` (`Chain.no_low`): a service at a level under `Y - 1/2` is seen from two leaders on their columns, with all followers of one
     colour; this is no service.  A service at a higher level has nobody of this half on the level.
   * `x₀` after `u` (`Chain.no_leave`): all followers are on `X`, and again all of them have one colour.

So both leaders stay on their columns after `u` (`Chain.stays`), and every later move is a last signal.  If signals returned after a late last signal,
`SevenLateStill.never_again` would give a signal in the `66` epochs before it, and step 3 excludes the return.

## Item (1), the two kinds of `SevenLateStill.first_signal`

Under `AllHeld` neither kind occurs later than `68` epochs after the start of the stretch (`still_from`).  **Not proved: that they never occur earlier**,
that is between `2` and `68` epochs.  The search saw signals after a last signal only from planted states with this last signal in the first epoch.

## What is left (a flat list)

1. `LateHeld`, which follows from `LateRight` and `LateRank` (`SevenLateClear.lateHeld_of_rank`), or from `LateRight` and `LateStill`.
2. `LateRight`.
3. `LateRank` without `LateHeld`.  Here `LateStill` needs `LateHeld`, so `lateHeld_iff_still` does not prove either one.
4. Whether the two kinds of `first_signal` occur in the first `68` epochs of a stretch.

## Search: evidence, not a proof

Posted before the proof: exact field arithmetic, the literal rules, about 9 CPU-minutes; the counters look for signal, last signal, signal.

* **Idle starts**, places planted and nothing pending: `(n, colours) = (8, 2)`, `(8, 3)`, `(10, 2)`; about `243000`, `66000` and `98000` last signals after a
  signal, and no signal after a last signal.
* **Planted old targets**, `(8, 2)`: signals after a last signal occur, with the last signal in epoch `0` only; no signal, last signal, signal.  No start is
  claimed to be reached from a frame.
* Control: the program finds the homecoming of task 7160 for `n = 6` (`230` times) and `n = 8` (`331` times).  An absence is no proof.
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

namespace SevenLateGap

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (Moves looks_same)
open SevenSeenInside (seenBy)
open SevenSeenService
open SevenLateSignals (half_three last_look LeadReads)
open SevenHeldSignals (Field Gives HeldUntil sigA_ne)
open SevenHeldService (AllHeld OnSignal way_on signal_of rest_or foll_at abs_at half_or below_ge one_point point_off look_view
  column_clear)
open SevenStillSignals (lv cap low_end halves)
open SevenForeignRanks (la Mute)
open SevenForeignChain (Under OnlyLast Pend Btw Band under one_level after_look glide_lv far_side two_more pair_level ra)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' Ξ Y : ℝ} {l l' i j g f : Fin w.1.n} {s m₀ m₁ v u t T k : ℕ}

/-! ## Followers that glide -/

/-- One event keeps place and target of `g` between two levels, if a new target is between them. -/
theorem box_step (D : Duo r α c e b b' l l') {A B : ℝ} (h : (A ≤ lv r α c k g ∧ lv r α c k g ≤ B) ∧ A ≤ la r α c k g ∧ la r α c k g ≤ B)
    (hM : Moves r α c k g → A ≤ la r α c (k + 1) g ∧ la r α c (k + 1) g ≤ B) :
    (A ≤ lv r α c (k + 1) g ∧ lv r α c (k + 1) g ≤ B) ∧ A ≤ la r α c (k + 1) g ∧ la r α c (k + 1) g ≤ B := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h
  unfold lv la at *
  rcases D.one k g with ⟨β, b0, b1, x1, x2⟩ | ⟨hl, x1, x2, -⟩
  · rw [x2, x1]
    refine ⟨?_, a3, a4⟩
    unfold partWay
    simp only
    constructor <;> nlinarith
  · rw [x2]
    refine ⟨⟨a1, a2⟩, ?_⟩
    by_cases h : tgt r α c (k + 1) g = plc r α c k g
    · rw [h]; exact ⟨a1, a2⟩
    · exact hM ⟨hl, h⟩

/-- Without a new target `g` stays between two levels. -/
theorem box (D : Duo r α c e b b' l l') {A B : ℝ} (h : u ≤ t) (hn : ∀ k, u ≤ k → k < t → ¬ Moves r α c k g)
    (h0 : (A ≤ lv r α c u g ∧ lv r α c u g ≤ B) ∧ A ≤ la r α c u g ∧ la r α c u g ≤ B) :
    (A ≤ lv r α c t g ∧ lv r α c t g ≤ B) ∧ A ≤ la r α c t g ∧ la r α c t g ≤ B := by
  induction t, h using Nat.le_induction with
  | base => exact h0
  | succ t h ih => exact box_step D (ih fun k k1 k2 => hn k k1 (by omega)) fun hM => absurd hM (hn t h (by omega))

/-- **Farther out on the same ray the level that is read is not higher.**  The point at the fraction `τ` of the ray `(a, d)` under `X` is at
distance `1/3` below `(0, Y)`; a point at a fraction `ω ≥ τ` that is on a ray under `X₃` has `X₃ ≤ Y`. -/
theorem farther {A D a d a₃ d₃ ω₃ ω τ X X₃ Y p v : ℝ} (hD : 0 < D) (hd : 0 < d) (n2 : A ^ 2 + D ^ 2 = 1 / 9) (n3 : a₃ ^ 2 + d₃ ^ 2 = 1 / 9)
    (τ0 : 0 ≤ τ) (w1 : τ ≤ ω) (r0 : 0 ≤ ω₃) (r1 : ω₃ ≤ 1) (e1 : A = τ * a) (e2 : Y - X + τ * d = D) (w5 : On a d X ω p v)
    (o3 : On a₃ d₃ X₃ ω₃ p v) : X₃ ≤ Y := by
  by_contra hcon
  have hcon := not_le.1 hcon
  have f1 : ω₃ * d₃ = X₃ - X + ω * d := by linarith [o3.2, w5.2]
  have f2 : ω₃ * a₃ = ω * a := by linarith [o3.1, w5.1]
  have f0 : τ * d ≤ ω * d := mul_le_mul_of_nonneg_right w1 hd.le
  have f3 : D < ω₃ * d₃ := by rw [f1]; linarith
  have f4 : (ω₃ * d₃) ^ 2 + (ω₃ * a₃) ^ 2 ≤ 1 / 9 := by
    have h : (ω₃ * d₃) ^ 2 + (ω₃ * a₃) ^ 2 = ω₃ ^ 2 * (1 / 9) := by rw [← n3]; ring
    have h' : ω₃ ^ 2 ≤ 1 := pow_le_one₀ r0 r1
    rw [h]; linarith
  have f5 : A ^ 2 ≤ (ω₃ * a₃) ^ 2 := by
    rw [f2, e1, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ τ0 w1 2) (sq_nonneg _)
  have f6 : D ^ 2 < (ω₃ * d₃) ^ 2 := pow_lt_pow_left₀ f3 hD.le two_ne_zero
  linarith

section field

variable (F : Field r α c e b b' l l' s T)

include F

/-- **A follower that is on its way from a last signal** has at most `1/2` to go. -/
theorem pend_half (h2 : u ≤ T) (P : Pend r α c s u g) : |la r α c u g - lv r α c u g| ≤ 1 / 2 := by
  rcases P with P | ⟨x, x1, x2, L, x4⟩
  · unfold la lv; rw [P, sub_self, abs_zero]; norm_num
  · obtain ⟨X, k, U⟩ := under F x1 (by omega) L
    obtain ⟨p1, p2⟩ := after_look F.duo L.2.1.1 x2 x4
    have a1 := abs_le.1 U.band.1
    have a2 := abs_le.1 U.band.2
    rw [p1, abs_le]
    rcases p2 with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- Two places of one glide are at most `1/2` apart. -/
theorem pend_near (P : Pend r α c s u g) (h2 : u ≤ k) (h3 : k ≤ t) (h4 : t ≤ T)
    (hn : ∀ k, u ≤ k → k < t → ¬ Moves r α c k g) : |lv r α c t g - lv r α c k g| ≤ 1 / 2 := by
  have h := abs_le.1 (pend_half F (by omega) P)
  have g1 := glide_lv F.duo h2 fun j j1 j2 => hn j j1 (by omega)
  have g2 := glide_lv F.duo (h2.trans h3) hn
  -- the glide is monotone: the later place is between the earlier one and the target
  rw [abs_le]
  rcases g1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases g2 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> constructor <;> linarith [h.1, h.2]

/-- **The later reader of two mute followers was near the other one**: if they are on one level at the end, they were less than `1` apart. -/
theorem pair_apart {q q' : Fin w.1.n} (hqq : q ≠ q') (h1 : s ≤ u) (h2 : u ≤ t) (h3 : t ≤ T) (M : Mute w.1.col (plc r α c u) q)
    (M' : Mute w.1.col (plc r α c u) q') (P : Pend r α c s u q) (P' : Pend r α c s u q')
    (N : ∀ k, u ≤ k → k < t → ¬ Moves r α c k q) (N' : ∀ k, u ≤ k → k < t → ¬ Moves r α c k q')
    (e2 : lv r α c t q = lv r α c t q') : |lv r α c u q - lv r α c u q'| < 1 := by
  have D := F.duo
  have key : ∀ {q q' : Fin w.1.n} {x x' : ℕ}, q ≠ q' → Mute w.1.col (plc r α c u) q → s ≤ x → x < x' → x' < u →
      LastSignal r α c x q → LastSignal r α c x' q' → (∀ j, x < j → j < u → ¬ r.Looks j q) → (∀ j, x' < j → j < u → ¬ r.Looks j q') →
      (∀ k, u ≤ k → k < t → ¬ Moves r α c k q) → (∀ k, u ≤ k → k < t → ¬ Moves r α c k q') → lv r α c t q = lv r α c t q' →
      |lv r α c u q - lv r α c u q'| < 1 := by
    intro q q' x x' hqq M x1 x2 x3 L L' hn hn' N N' e2
    have hu := F.team h1 (h2.trans h3)
    have hx' := F.team (show s ≤ x' by omega) (by omega)
    obtain ⟨X', k', U'⟩ := under F (show s ≤ x' by omega) (by omega) L'
    have e3 := U'.mute q hqq (M.at hu hx')
    have Px : Pend r α c s x' q := .inr ⟨x, x1, x2, L, fun j j1 j2 => hn j j1 (by omega)⟩
    have no : ∀ k, x' ≤ k → k < t → ¬ Moves r α c k q := fun k k1 k2 hM => by
      rcases Nat.lt_or_ge k u with h | h
      · exact hn k (by omega) h hM.1
      · exact N k h k2 hM
    have a1 := abs_le.1 (pend_near F Px le_rfl x3.le (h2.trans h3) fun k k1 k2 => no k k1 (by omega))
    have a2 := abs_le.1 (pend_near F Px le_rfl (by omega) h3 no)
    obtain ⟨p5, p6⟩ := after_look D L'.2.1.1 x3 hn'
    have p8 := glide_lv D h2 N'
    rw [p5, ← e2] at p8
    have c1 := abs_le.1 U'.band.1
    have c2 := abs_le.1 U'.band.2
    by_cases hk : k' = rk (palette w.1.col) (w.1.col q')
    · obtain ⟨d1, d2⟩ := U'.is_own hk
      have d1 := abs_le.1 d1
      have d2 := abs_le.1 d2
      rw [abs_lt]
      rcases p6 with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, a1.1, a1.2]
    · exfalso
      have h := U'.band
      unfold ra at h
      rcases far_side (Ξ := X') hk with f | f <;> have f1 := f _ h.1 <;> have f2 := f _ h.2 <;>
        rcases p6 with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rcases p8 with ⟨q3, q4⟩ | ⟨q3, q4⟩ <;> linarith [a2.1, a2.2]
  rcases id P with R | ⟨x, x1, x2, x3, x4⟩
  · have e1 : lv r α c t q = lv r α c u q := by unfold lv; rw [(SevenHeldService.still D h2 R N).1]
    have := abs_le.1 (pend_near F P' le_rfl h2 h3 N')
    rw [abs_lt]; constructor <;> linarith [this.1, this.2]
  rcases id P' with R' | ⟨y, y1, y2, y3, y4⟩
  · have e1 : lv r α c t q' = lv r α c u q' := by unfold lv; rw [(SevenHeldService.still D h2 R' N').1]
    have := abs_le.1 (pend_near F P le_rfl h2 h3 N)
    rw [abs_lt]; constructor <;> linarith [this.1, this.2]
  rcases lt_trichotomy x y with h | h | h
  · exact key hqq M x1 h y2 x3 y3 x4 y4 N N' e2
  · subst h; exact absurd (looks_same x3.2.1.1 y3.2.1.1) hqq
  · rw [abs_sub_comm]; exact key hqq.symm M' y1 h x2 y3 x3 y4 x4 N' N e2.symm

/-! ## A follower between the level and its row -/

/-- **The odd follower.**  At the time `v` the leader `l` is at the signal point for `g` under `Y`, `g` is above its row, and `g` gets no signal
until `t`, when `l` is on its column.  Then the level of `g` is not between `Y + 3/4` and `Y + ρ - 5/4`: this is where a foreign rank would
put it. -/
theorem odd_far (H : AllHeld r α c s T) (E₀ : r.Epoch s m₀) (E₁ : r.Epoch m₀ m₁) (h1 : m₁ ≤ v) (h2 : v < t) (h3 : t ≤ T) (hg : Foll w.1.n (plc r α c v g).1)
    (ho : Own b (plc r α c v g).1) (hp : plc r α c v l = signalFor w.1.col (plc r α c v) b Y g) (hY : Y < lv r α c v g)
    (P : Pend r α c s v g) (hn : ∀ k, v ≤ k → k < t → ¬ Moves r α c k g) (hb : (plc r α c t l).1 = b)
    (lo : Y + 3 / 4 ≤ lv r α c t g) (hi : lv r α c t g ≤ Y + below w.1.col g - 5 / 4) : False := by
  have D := F.duo
  have s0 := E₀.1
  have s1 := E₁.1
  have n6 : 6 ≤ w.1.n := by have := F.n8; omega
  have hv := F.team (show s ≤ v by omega) (by omega)
  have hgH : g ∈ halfOf (plc r α c v) b := mem_half.2 ⟨hg, ho⟩
  have G := geo_of (b := b) hv D.even n6 (D.lead v).1
  have hag := sigA_ne (col := w.1.col) hv (D.lead v).1 hg ho
  have off : (plc r α c v l).1 ≠ b := by rw [hp]; exact point_off hv (D.lead v).1 hg ho
  have oP : On (sigA w.1.col (plc r α c v) b g) (sigD w.1.col (plc r α c v) b g) Y 1 ((plc r α c v l).1 - b) (plc r α c v l).2 := by
    rw [on_iff, onWay_one]; exact hp
  -- the geometry of `v` at all times
  have ea : ∀ {k q}, s ≤ k → k ≤ T → q ∈ halfOf (plc r α c v) b → sigA w.1.col (plc r α c k) b q = sigA w.1.col (plc r α c v) b q ∧
      sigD w.1.col (plc r α c k) b q = sigD w.1.col (plc r α c v) b q := fun {k q} k1 k2 hq => by
    have hk := F.team k1 k2
    constructor
    · unfold sigA; rw [hv.same_signal hk (mem_half.1 hq).1]
    · unfold sigD; rw [hv.same_signal hk (mem_half.1 hq).1]
  have H2 : ∀ {k}, s ≤ k → k ≤ T → halfOf (plc r α c k) b = halfOf (plc r α c v) b := fun k1 k2 => halves (F.team k1 k2) hv
  -- a low place and target at some time end below `Y + 3/4`
  have low : ∀ k, m₀ ≤ k → k < t → lv r α c k g ≤ Y → (∀ x, k ≤ x → x < t → ¬ LastSignal r α c x g) → False := by
    intro k k1 k2 k3 hL
    have hk : Foll w.1.n (plc r α c k g).1 := foll_at F (show s ≤ v by omega) (by omega) (by omega) (by omega) hg
    have hup := F.up E₀ k1 (by omega) hk
    have := (cap F H (show s ≤ k by omega) k2.le h3 hk hL (U := Y - below w.1.col g + 1 / 2) (by unfold lv at k3; linarith)
      (by unfold lv at k3; linarith)).1
    unfold lv at lo; linarith
  -- a high place at some time stays high
  have high : ∀ k, s ≤ k → k < t → Pend r α c s k g → (∀ x, k ≤ x → x < t → ¬ Moves r α c x g) →
      Y + below w.1.col g - 2 / 3 ≤ lv r α c k g → False := by
    intro k k1 k2 Pk hk h
    have := abs_le.1 (pend_near F Pk le_rfl k2.le h3 hk)
    linarith [this.1]
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E₁ l
  obtain ⟨x, u1, u2, u3, u4⟩ := last_look (k := v) ⟨u₀, v1, by omega, v3⟩
  obtain ⟨y1, β, b0, b1, y2⟩ := way_on D (i := l) (show x + 1 ≤ v from u2) fun k c1 c2 => u4 k (by omega) c2
  rw [(D.look u3).2.1] at y2
  have hx := F.team (show s ≤ x by omega) (by omega)
  rcases look_view F (show s ≤ x by omega) (by omega) u3 with ⟨X, -, V1, q, hq, σ, σ', t0, t1, t0', t1', o1, o2, -, c2, -⟩ | ⟨c1, c2⟩
  swap
  · refine off ?_
    rw [y2]; unfold partWay; simp only
    rw [sub_eq_zero.1 c1, sub_eq_zero.1 c2]; ring
  rw [H2 (by omega) (by omega)] at V1 hq
  rw [(ea (by omega) (by omega) hq).1, (ea (by omega) (by omega) hq).2] at o1 o2
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = σ + β * (σ' - σ) := ⟨_, rfl⟩
  have oV : On (sigA w.1.col (plc r α c v) b q) (sigD w.1.col (plc r α c v) b q) X τ ((plc r α c v l).1 - b) (plc r α c v l).2 := by
    rw [y2, hτ]; exact SevenLateClear.mix_on o1 o2
  have τ0 : 0 ≤ τ := by rw [hτ]; nlinarith
  have τ1 : τ ≤ 1 := by rw [hτ]; nlinarith
  have haq : sigA w.1.col (plc r α c v) b q ≠ 0 := sigA_ne hv (D.lead v).1 (mem_half.1 hq).1 (mem_half.1 hq).2
  have τp : 0 < τ := lt_of_le_of_ne τ0 fun h => off (by have := oV.1; rw [← h, zero_mul] at this; linarith)
  obtain ⟨z1, z2, z3⟩ := G.circle hq τ0 τ1 oV (G.pos g hgH) (G.norm g hgH) (by rw [oP.1, one_mul]) (by rw [oP.2, one_mul])
  rcases lt_or_ge σ' σ with hin | hout
  · -- the leader is on its way home
    have offs : ∀ k, x ≤ k → k ≤ v → (plc r α c k l).1 ≠ b := by
      intro k k1 k2 hk
      have hτσ : τ ≤ σ := by rw [hτ]; nlinarith
      rcases k1.eq_or_lt with rfl | k1
      · have := o1.1
        rw [hk, sub_self] at this
        rcases mul_eq_zero.1 this.symm with h | h
        · linarith
        · exact haq h
      · obtain ⟨n1, β', b0', b1', n2⟩ := way_on D (i := l) (show x + 1 ≤ k from k1) fun j c1 c2 => u4 j (by omega) (by omega)
        obtain ⟨-, β₂, b0₂, b1₂, n3⟩ := way_on D (i := l) k2 fun j c1 c2 => u4 j (by omega) c2
        rw [(D.look u3).2.1] at n2
        have o3 : On (sigA w.1.col (plc r α c v) b q) (sigD w.1.col (plc r α c v) b q) X (σ + β' * (σ' - σ)) ((plc r α c k l).1 - b)
            (plc r α c k l).2 := by rw [n2]; exact SevenLateClear.mix_on o1 o2
        have o4 := SevenLateClear.mix_on (β := β₂) o3 (by rw [← n1] at o2; exact o2)
        rw [← n3] at o4
        have e1 := o3.1
        rw [hk, sub_self] at e1
        have e1 := (mul_eq_zero.1 e1.symm).resolve_right haq
        have e2 : σ' = 0 := by nlinarith
        rw [e1, e2] at o4
        exact off (by have := o4.1; simp at this; linarith)
    have noL : ∀ k, x ≤ k → k < t → ¬ LastSignal r α c k g := fun k k1 k2 L => by
      rcases Nat.lt_or_ge k v with h | h
      · exact offs k k1 h.le (L.2.2 b l (D.lead k))
      · exact hn k h k2 L.2.1
    -- a signal for `g` after `x`, or before it and still held, is under `Y`
    have sig : ∀ a X', s ≤ a → a < v → Gives r α c b l a g X' → HeldUntil r α c b l g X' a T → (∀ k, a < k → k < t → ¬ LastSignal r α c k g) →
        plc r α c v l = signalFor w.1.col (plc r α c a) b X' g → False := by
      intro a X' a1 a2 Gv K hL h
      rw [(F.team a1 (by omega)).same_signal hv Gv.foll |>.symm] at h
      obtain ⟨-, rfl⟩ := one_point hv D.even n6 (D.lead v).1 hg ho hg ho hp h
      have := low_end F H Gv K a1 (show a < t by omega) h3 hb hL
      linarith
    have noM : ∀ k, x ≤ k → k < t → ¬ Moves r α c k g := fun k k1 k2 hM => by
      rcases Nat.lt_or_ge k v with h | h
      · have hk := foll_at F (show s ≤ v by omega) (by omega) (show s ≤ k by omega) (by omega) hg
        obtain ⟨X', Gv, K⟩ := signal_of F H (show s ≤ k by omega) (by omega) hk
          (by rw [abs_at F (show s ≤ v by omega) (by omega) (show s ≤ k by omega) (by omega) hg]; exact ho) hM (noL k k1 k2)
        have hkx : k ≠ x := fun e' => hx.not_foll (D.lead x) (looks_same (e' ▸ hM.1) u3 ▸ (e' ▸ hk))
        exact sig k X' (by omega) h Gv K (fun j j1 j2 => noL j (by omega) j2) (Gv.stay v h.le fun j j1 j2 => u4 j (by omega) j2)
      · exact hn k h k2 hM
    have hgx := foll_at F (show s ≤ v by omega) (by omega) (show s ≤ x by omega) (by omega) hg
    have hox : Own b (plc r α c x g).1 := by
      rw [abs_at F (show s ≤ v by omega) (by omega) (show s ≤ x by omega) (by omega) hg]; exact ho
    have hV1 := V1 g hgH
    rw [(ea (by omega) (by omega) hgH).1, (ea (by omega) (by omega) hgH).2] at hV1
    simp only at hV1
    rcases hV1 with h | h | ⟨h, -, h5⟩
    · have hX : lv r α c x g = X + below w.1.col g := by unfold lv; rw [h]
      have Px : Pend r α c s x g := by
        rcases rest_or F E₀ u1 g with R | ⟨a, a1, a2, hM, hno, hj, hne⟩ | R
        · exact .inl R
        · exfalso
          have hga := foll_at F (show s ≤ v by omega) (by omega) a1 (by omega) hg
          obtain ⟨X', Gv, K⟩ := signal_of F H a1 (by omega) hga
            (by rw [abs_at F (show s ≤ v by omega) (by omega) a1 (by omega) hg]; exact ho) hM hno
          have hL : ∀ k, a < k → k < t → ¬ LastSignal r α c k g := fun k k1 k2 L => by
            rcases Nat.lt_or_ge k x with h | h
            · exact hj k k1 h L.2.1.1
            · exact noL k h k2 L
          rcases K v (by omega) (by omega) with h4 | ⟨y, w1, w2, w3, w4⟩
          · exact sig a X' a1 (by omega) Gv K hL h4
          · have yx : y ≤ x := by by_contra h; exact u4 y (by omega) w2 w3
            have ya : y ≠ a := fun e' => (F.team a1 (by omega)).not_foll (D.lead a) (looks_same (e' ▸ w3) Gv.look ▸ Gv.foll)
            have q0 := (SevenHeldService.at_point_of F Gv K a1 a2 (by omega) hj hne).2
            have hg1 := foll_at F a1 (by omega) (show s ≤ a + 1 by omega) (by omega) Gv.foll
            have q1 := SevenStillSignals.falls F H (show s ≤ a + 1 by omega) (show a + 1 ≤ y by omega) (by omega) hg1
              (fun i a1 a2 => hL i (by omega) (by omega)) (by rw [(D.look Gv.look).2.1]; exact Gv.le)
            have q2 := (cap F H (show s ≤ y by omega) yx (by omega) (foll_at F a1 (by omega) (by omega) (by omega) Gv.foll)
              (fun i a1 a2 => hL i (by omega) (by omega)) le_rfl q1).1
            rw [w4] at q2
            linarith
        · exact .inr R
      exact high x (by omega) (by omega) Px noM (by linarith)
    · exact low x u1 (by omega) (by unfold lv; rw [h]; linarith) noL
    · obtain ⟨rfl, rfl⟩ := G.ray hgH hq one_pos t0 h5 o1
      simp only at c2
      exact h.ne' (c2 hin)
  · -- the leader is on its way out, or it stands
    have hS : ∀ y : ℝ × ℝ, y = signalFor w.1.col (plc r α c v) b Y g →
        On (sigA w.1.col (plc r α c v) b q) (sigD w.1.col (plc r α c v) b q) X τ (y.1 - b) y.2 := fun y hy => by
      rw [hy, ← hp]; exact oV
    have τσ' : τ ≤ σ' := by rw [hτ]; nlinarith
    have key : ∀ k, v ≤ k → k ≤ t → (∃ ω ω', (τ ≤ ω ∧ ω ≤ 1) ∧ (τ ≤ ω' ∧ ω' ≤ 1) ∧
          On (sigA w.1.col (plc r α c v) b q) (sigD w.1.col (plc r α c v) b q) X ω ((plc r α c k l).1 - b) (plc r α c k l).2 ∧
          On (sigA w.1.col (plc r α c v) b q) (sigD w.1.col (plc r α c v) b q) X ω' ((tgt r α c k l).1 - b) (tgt r α c k l).2) ∨
        ∃ j, v ≤ j ∧ j < k ∧ r.Looks j l ∧ (∃ ω, (τ ≤ ω ∧ ω ≤ 1) ∧
          On (sigA w.1.col (plc r α c v) b q) (sigD w.1.col (plc r α c v) b q) X ω ((plc r α c j l).1 - b) (plc r α c j l).2) ∧
          ¬ (plc r α c j l = signalFor w.1.col (plc r α c v) b Y g ∧ tgt r α c (j + 1) l = signalFor w.1.col (plc r α c v) b Y g) := by
      intro k k1
      induction k, k1 using Nat.le_induction with
      | base => exact fun _ => .inl ⟨τ, σ', ⟨le_rfl, τ1⟩, ⟨τσ', t1'⟩, oV, by rw [y1]; exact o2⟩
      | succ k k1 ih =>
        intro k2
        rcases ih (by omega) with ⟨ω, ω', ⟨w1, w2⟩, ⟨w3, w4⟩, w5, w6⟩ | ⟨j, j1, j2, j3⟩
        swap
        · exact .inr ⟨j, j1, by omega, j3⟩
        rcases D.one k l with ⟨β', c0, c1, x1, x2⟩ | ⟨hl, x1, x2, -⟩
        · refine .inl ⟨ω + β' * (ω' - ω), ω', ⟨by nlinarith, by nlinarith⟩, ⟨w3, w4⟩, ?_, by rw [x2]; exact w6⟩
          rw [x1]; exact SevenLateClear.mix_on w5 w6
        · by_cases hgood : plc r α c k l = signalFor w.1.col (plc r α c v) b Y g ∧ tgt r α c (k + 1) l = signalFor w.1.col (plc r α c v) b Y g
          · exact .inl ⟨τ, τ, ⟨le_rfl, τ1⟩, ⟨le_rfl, τ1⟩, hS _ (by rw [x2]; exact hgood.1), hS _ hgood.2⟩
          · exact .inr ⟨k, k1, by omega, hl, ⟨ω, ⟨w1, w2⟩, w5⟩, hgood⟩
    have away : ∀ {k ω}, τ ≤ ω → On (sigA w.1.col (plc r α c v) b q) (sigD w.1.col (plc r α c v) b q) X ω ((plc r α c k l).1 - b)
        (plc r α c k l).2 → (plc r α c k l).1 ≠ b := fun {k ω} w1 w5 hk => by
      have := w5.1
      rw [hk, sub_self] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · linarith
      · exact haq h
    rcases key t h2.le le_rfl with ⟨ω, ω', ⟨w1, w2⟩, -, w5, -⟩ | ⟨j, j1, j2, j3, ⟨ω, ⟨w1, w2⟩, w5⟩, hbad⟩
    · exact away w1 w5 hb
    rcases look_view F (show s ≤ j by omega) (by omega) j3 with ⟨X₃, -, V3, q₃, hq₃, ω₃, ω₃', r0, r1, r0', r1', o3, o4, -, c3, -⟩ | ⟨c1', -⟩
    swap
    · exact away w1 w5 (sub_eq_zero.1 c1')
    rw [H2 (by omega) (by omega)] at V3 hq₃
    have hV3 := V3 g hgH
    rw [(ea (by omega) (by omega) hq₃).1, (ea (by omega) (by omega) hq₃).2] at o3 o4
    rw [(ea (by omega) (by omega) hgH).1, (ea (by omega) (by omega) hgH).2] at hV3
    have n2 := G.norm g hgH
    have n3 := G.norm q₃ hq₃
    have d1 := G.pos g hgH
    have d2 := G.pos q hq
    have e1 : sigA w.1.col (plc r α c v) b g = τ * sigA w.1.col (plc r α c v) b q := by linarith [oP.1, oV.1]
    have e2 : Y - X + τ * sigD w.1.col (plc r α c v) b q = sigD w.1.col (plc r α c v) b g := by linarith [oP.2, oV.2]
    have bd := G.band hq (τ0.trans w1) w2 w5
    have bd3 := G.band hq₃ r0 r1 o3
    have hX3 : X₃ ≤ Y := farther d1 d2 n2 n3 τ0 w1 r0 r1 e1 e2 w5 o3
    simp only at hV3 c3
    rcases hV3 with h | h | ⟨h, -, h5⟩
    · have hX : lv r α c j g = X₃ + below w.1.col g := by unfold lv; rw [h]
      have := abs_le.1 (pend_near F P j1 j2.le h3 hn)
      linarith [this.1, bd.1, bd.2, bd3.1, bd3.2]
    · exact low j (by omega) j2 (by unfold lv; rw [h]; linarith) fun k k1 k2 L => hn k (by omega) k2 L.2.1
    · obtain ⟨rfl, rfl⟩ := G.ray hgH hq₃ one_pos r0 h5 o3
      have r2 : ω₃' = 1 := by
        rcases r1'.eq_or_lt with h' | h'
        · exact h'
        · exact absurd (c3 h') h.ne'
      rw [r2] at o4
      have g1 : (ω - τ) * sigA w.1.col (plc r α c v) b q = 0 := by linarith [o3.1, w5.1]
      have g2 : ω = τ := by linarith [(mul_eq_zero.1 g1).resolve_right haq]
      have g3 : X₃ = Y := by rw [g2] at w5; linarith [o3.2, w5.2]
      rw [g3] at o3 o4
      refine hbad ⟨?_, ?_⟩
      · rw [on_iff, onWay_one] at o3; exact o3
      · rw [on_iff, onWay_one] at o4; exact o4

end field

/-! ## From the last signal before a last signal to that last signal -/

section lands

variable (F : Field r α c e b b' l l' s T)

include F

/-- **A follower with a held signal lands exactly on its row**, unless the leader is still at the signal point. -/
theorem lands (H : AllHeld r α c s T) {a : ℕ} {X : ℝ} (h1 : s ≤ a) (h2 : a < k) (h3 : k ≤ T) (Gv : Gives r α c b l a g X)
    (K : HeldUntil r α c b l g X a T) (hn : ∀ x, a < x → x < k → ¬ Moves r α c x g) :
    X ≤ lv r α c k g ∧ (plc r α c k l = signalFor w.1.col (plc r α c a) b X g ∨ (lv r α c k g = X ∧ la r α c k g = X)) := by
  have D := F.duo
  have e1 := (D.look Gv.look).2.1
  have low := Gv.low
  have le := Gv.le
  rw [row_at] at low
  have B := box D (A := X) (B := lv r α c a g) (show a + 1 ≤ k from h2) (fun x x1 x2 => hn x (by omega) x2)
    (by unfold lv la; rw [e1]; exact ⟨⟨by linarith, le_rfl⟩, by linarith, by linarith⟩)
  refine ⟨B.1.1, ?_⟩
  rcases K k h2.le h3 with h | ⟨y, y1, y2, y3, y4⟩
  · exact .inl h
  · right
    have ya : y ≠ a := fun e' => (F.team h1 (by omega)).not_foll (D.lead a) (looks_same (e' ▸ y3) Gv.look ▸ Gv.foll)
    have hg1 := foll_at F h1 (by omega) (show s ≤ a + 1 by omega) (by omega) Gv.foll
    have q1 := SevenStillSignals.falls F H (show s ≤ a + 1 by omega) (show a + 1 ≤ y by omega) (by omega) hg1
      (fun i a1 a2 L => hn i (by omega) (by omega) L.2.1) (by rw [e1]; exact le)
    rw [y4, row_at] at q1
    have B1 := box D (A := X) (B := lv r α c a g) (show a + 1 ≤ y by omega) (fun x x1 x2 => hn x (by omega) (by omega))
      (by unfold lv la; rw [e1]; exact ⟨⟨by linarith, le_rfl⟩, by linarith, by linarith⟩)
    have B2 := box D (A := X) (B := X) y2.le (fun x x1 x2 => hn x (by omega) x2)
      ⟨⟨B1.1.1, by unfold lv; rw [y4, row_at]; linarith⟩, B1.2.1, by unfold la; linarith⟩
    exact ⟨le_antisymm B2.1.2 B2.1.1, le_antisymm B2.2.2 B2.2.1⟩

end lands

/-- **A signal and the next last signal.**  At the time `v` the follower `f` obeys a signal of the leader `l` under `Y`; no follower obeys anything
after `v` and before `u`; at the time `u` the follower `j` obeys a last signal. -/
structure Chain (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n)
    (s m₀ m₁ v u T : ℕ) (f j : Fin w.1.n) (Y : ℝ) : Prop where
  field : Field r α c e b b' l l' s T
  held : AllHeld r α c s T
  e₀ : r.Epoch s m₀
  e₁ : r.Epoch m₀ m₁
  h1 : m₁ ≤ v
  h2 : v < u
  h3 : u ≤ T
  gives : Gives r α c b l v f Y
  until_row : HeldUntil r α c b l f Y v T
  last : LastSignal r α c u j
  quiet : ∀ k g, v < k → k < u → Foll w.1.n (plc r α c k g).1 → ¬ Moves r α c k g

namespace Chain

variable (P : Chain r α c e b b' l l' s m₀ m₁ v u T f j Y)

include P

theorem le₀ : s ≤ m₀ ∧ m₀ ≤ m₁ := ⟨P.e₀.1, P.e₁.1⟩

theorem fo {k k' : ℕ} (h1 : s ≤ k) (h2 : k ≤ T) (h1' : s ≤ k') (h2' : k' ≤ T) (hg : Foll w.1.n (plc r α c k g).1) :
    Foll w.1.n (plc r α c k' g).1 := foll_at P.field h1 h2 h1' h2' hg

/-- Between the two events nobody but `f` gets a target. -/
theorem still (hg : Foll w.1.n (plc r α c v g).1) (hgf : g ≠ f) : ∀ k, v ≤ k → k < u → ¬ Moves r α c k g := fun k k1 k2 hM => by
  have := P.le₀; have := P.h1; have := P.h3
  rcases k1.eq_or_lt with rfl | k1
  · exact hgf (looks_same hM.1 P.gives.look)
  · exact P.quiet k g k1 k2 (P.fo (by omega) (by omega) (by omega) (by omega) hg) hM

theorem on_col : (plc r α c u l).1 = b ∧ (plc r α c u l').1 = b' :=
  ⟨P.last.2.2 b l (P.field.duo.lead u), P.last.2.2 b' l' (P.field.duo.lead' u)⟩

/-- After the signal `f` is on its row under `Y` or `l` is still at the signal point. -/
theorem f_lands (h1 : v < k) (h2 : k ≤ u) : Y ≤ lv r α c k f ∧
    (plc r α c k l = signalFor w.1.col (plc r α c v) b Y f ∨ (lv r α c k f = Y ∧ la r α c k f = Y)) := by
  have := P.le₀; have := P.h1; have := P.h3
  exact lands P.field P.held (by omega) h1 (by omega) P.gives P.until_row fun x x1 x2 =>
    P.quiet x f x1 (by omega) (P.fo (by omega) (by omega) (by omega) (by omega) P.gives.foll)

theorem f_col (h1 : v < k) (h2 : k ≤ u) (h : (plc r α c k l).1 = b) : lv r α c k f = Y ∧ la r α c k f = Y := by
  have := P.le₀; have := P.h1; have := P.h3
  refine (P.f_lands h1 h2).2.resolve_left fun h' => ?_
  exact point_off (P.field.team (by omega) (by omega)) (P.field.duo.lead v).1 P.gives.foll P.gives.reads.own (by rw [← h']; exact h)

/-- `g` is above its row under `X`, and `l'` is at the signal point. -/
def Slide (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (X : ℝ) (v : ℕ) (g : Fin w.1.n) : Prop :=
  Own b' (plc r α c v g).1 ∧ plc r α c v l' = signalFor w.1.col (plc r α c v) b' X g ∧ X < lv r α c v g

/-- **The other followers at the signal**: on `Y`, on their rows, or sliding in the half of `l'`. -/
theorem kinds (hg : Foll w.1.n (plc r α c v g).1) (hgf : g ≠ f) :
    lv r α c v g = Y ∨ lv r α c v g = Y + below w.1.col g ∨ Slide r α c b' l' Y v g := by
  rcases P.gives.reads.other g hg hgf with (h | h) | ⟨h1, -, β, p, h3, h4, h5, h6⟩
  · right; left; unfold lv; rw [h]
  · left; unfold lv; rw [h, row_at]; ring
  · right; right
    rcases P.field.duo.third h3 with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl h5
    · exact ⟨h4, h6, by unfold lv; rw [row_at] at h1; linarith⟩

theorem slide_one {X X' : ℝ} {g g' : Fin w.1.n} (hg : Foll w.1.n (plc r α c v g).1) (hg' : Foll w.1.n (plc r α c v g').1)
    (h : Slide r α c b' l' X v g) (h' : Slide r α c b' l' X' v g') : g = g' := by
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3; have := P.field.n8
  exact (one_point (P.field.team (by omega) (by omega)) P.field.duo.even (by omega) (P.field.duo.lead' v).1 hg h.1 hg' h'.1 h.2.1 h'.2.1).1

/-- **Another follower with a pending signal** is in the half of `l'`; its signal is read at most `1/3` above `Y`, and it lands. -/
theorem sent (hg : Foll w.1.n (plc r α c v g).1) (hgf : g ≠ f) (S : OnSignal r α c s v g) : ∃ X, Y ≤ X ∧ X ≤ Y + 1 / 3 ∧
    Slide r α c b' l' X v g ∧ ∀ k, v < k → k ≤ u → X ≤ lv r α c k g ∧
      (plc r α c k l' = signalFor w.1.col (plc r α c v) b' X g ∨ (lv r α c k g = X ∧ la r α c k g = X)) := by
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3; have n8 := P.field.n8
  have D := P.field.duo
  have hv := P.field.team (show s ≤ v by omega) (by omega)
  have ho : Own b' (plc r α c v g).1 := by
    refine (half_or P.field (t := v) _).resolve_left fun ho => hgf ?_
    obtain ⟨X, h1, -⟩ := OnSignal.point P.field P.held (by omega) hg ho S
    exact (one_point hv D.even (by omega) (D.lead v).1 hg ho P.gives.foll P.gives.reads.own h1 P.gives.reads.point).1
  obtain ⟨a, a1, a2, hM, hno, hn, hne⟩ := S
  have hga := P.fo (show s ≤ v by omega) (by omega) a1 (by omega) hg
  obtain ⟨X, Gv, K⟩ := signal_of P.field.symm P.held a1 (by omega) hga
    (by rw [abs_at P.field (show s ≤ v by omega) (by omega) a1 (by omega) hg]; exact ho) hM hno
  obtain ⟨p1, p2⟩ := SevenHeldService.at_point_of P.field.symm Gv K a1 a2 (by omega) hn hne
  have G := geo_of (b := b') hv D.even (by omega) (D.lead' v).1
  have hgH : g ∈ halfOf (plc r α c v) b' := mem_half.2 ⟨hg, ho⟩
  have oP : On (sigA w.1.col (plc r α c v) b' g) (sigD w.1.col (plc r α c v) b' g) X 1 ((plc r α c v l').1 - b') (plc r α c v l').2 := by
    rw [on_iff, onWay_one]; exact p1
  have off : (plc r α c v l').1 ≠ b' := by rw [p1]; exact point_off hv (D.lead' v).1 hg ho
  obtain ⟨q, q1, q2, σ, t0, t1, q3⟩ := (P.gives.reads.leads b' l' (D.lead' v) D.ne.symm).resolve_right fun h => off h.1
  obtain ⟨z1, z2, -⟩ := G.circle (mem_half.2 ⟨q1, q2⟩) t0 t1 (on_iff.2 q3) (G.pos g hgH) (G.norm g hgH) (by rw [oP.1, one_mul])
    (by rw [oP.2, one_mul])
  refine ⟨X, z1, z2, ⟨ho, p1, by unfold lv; rw [row_at] at p2; linarith⟩, fun k k1 k2 => ?_⟩
  have := lands P.field.symm P.held a1 (show a < k by omega) (by omega) Gv K fun x x1 x2 hM' => by
    rcases Nat.lt_or_ge x v with h | h
    · exact hn x x1 h hM'.1
    · exact P.still hg hgf x h (by omega) hM'
  rwa [(P.field.team a1 (by omega)).same_signal hv hga |>.symm] at this

/-- The other followers rest at the signal, are on their way from a last signal, or have a pending signal. -/
theorem pend_or (g : Fin w.1.n) : Pend r α c s v g ∨ OnSignal r α c s v g := by
  have := P.le₀; have := P.h1
  rcases rest_or P.field P.e₀ (show m₀ ≤ v by omega) g with h | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr h)

/-- **The last signal is read under `Y`.** -/
theorem same_level (U : Under r α c u j Ξ k) : Ξ = Y := by
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3; have n8 := P.field.n8
  have D := P.field.duo
  have hv := P.field.team (show s ≤ v by omega) (by omega)
  have hu := P.field.team (show s ≤ u by omega) (by omega)
  have hfu := (P.f_col P.h2 le_rfl P.on_col.1).1
  obtain ⟨x, hx⟩ : ∃ x, ∀ g X, Foll w.1.n (plc r α c v g).1 → g ≠ x → ¬ Slide r α c b' l' X v g := by
    by_cases h : ∃ x X, Foll w.1.n (plc r α c v x).1 ∧ Slide r α c b' l' X v x
    · obtain ⟨x, X, h1, h2⟩ := h
      exact ⟨x, fun g X' g1 g2 g3 => g2 (P.slide_one g1 h1 g3 h2)⟩
    · exact ⟨f, fun g X g1 _ g3 => h ⟨g, X, g1, g3⟩⟩
  obtain ⟨q, q', hqq, ⟨M, qj, qx⟩, M', qj', qx'⟩ := two_more hu D.even n8 j x
  have e1 := U.mute q qj M
  have e1' := U.mute q' qj' M'
  by_cases hqf : q = f
  · rw [← e1, hqf, hfu]
  by_cases hqf' : q' = f
  · rw [← e1', hqf', hfu]
  have Mv := M.at hu hv
  have Mv' := M'.at hu hv
  have get : ∀ {q}, Foll w.1.n (plc r α c v q).1 → q ≠ x → q ≠ f → Pend r α c s v q ∧ (lv r α c v q = Y ∨ lv r α c v q = Y + below w.1.col q) := by
    intro q h1 h2 h3
    constructor
    · refine (P.pend_or q).resolve_right fun h => ?_
      obtain ⟨X, -, -, S, -⟩ := P.sent h1 h3 h
      exact hx q X h1 h2 S
    · rcases P.kinds h1 h3 with h | h | h
      · exact .inl h
      · exact .inr h
      · exact absurd h (hx q Y h1 h2)
  obtain ⟨A, B⟩ := get Mv.1 qx hqf
  obtain ⟨A', B'⟩ := get Mv'.1 qx' hqf'
  have N := P.still Mv.1 hqf
  have N' := P.still Mv'.1 hqf'
  have e2 := e1.trans e1'.symm
  have ap := abs_lt.1 (pair_apart P.field hqq (by omega) P.h2.le P.h3 Mv Mv' A A' N N' e2)
  have r1 := below_ge w.1.col q
  have r2 := below_ge w.1.col q'
  have same : lv r α c v q = lv r α c v q' := by
    rcases B with B | B <;> rcases B' with B' | B' <;> rw [B, B'] at ap ⊢
    · linarith [ap.1]
    · linarith [ap.2]
    · have : rk (palette w.1.col) (w.1.col q) = rk (palette w.1.col) (w.1.col q') := by
        unfold below at ap
        exact SevenForeignRanks.whole (by linarith [ap.2]) (by linarith [ap.1])
      unfold below; rw [this]
  have e3 := pair_level P.field hqq P.h2.le P.h3 Mv Mv' A A' N N' same e2
  rw [e1] at e3
  rcases B with B | B
  · rw [← e3, B]
  · exfalso
    rw [B] at e3
    have hfj : f = j := by
      by_contra hne
      have := abs_le.1 (U.near (P.fo (by omega) (by omega) (by omega) (by omega) P.gives.foll) hne)
      rw [hfu] at this; linarith [this.1]
    have h := abs_le.1 U.band.1
    rw [← hfj, hfu, ← e3] at h
    unfold ra below at h
    have h1 : ((rk (palette w.1.col) (w.1.col q) + rk (palette w.1.col) (w.1.col f) : ℕ) : ℝ) < (k : ℝ) := by push_cast; linarith [h.1]
    have h2 : (k : ℝ) < ((rk (palette w.1.col) (w.1.col q) + rk (palette w.1.col) (w.1.col f) + 1 : ℕ) : ℝ) := by push_cast; linarith [h.2]
    have h1 := Nat.cast_lt.1 h1
    have h2 := Nat.cast_lt.1 h2
    omega

/-- **A foreign rank is not read before a new target**: as long as `g` got no target after the signal, a level of `g` at a time when both
leaders are on their columns is not where a foreign rank under `Y` puts it. -/
theorem no_foreign (hg : Foll w.1.n (plc r α c v g).1) (h1 : u ≤ t) (h2 : t ≤ T) (hb : (plc r α c t l').1 = b')
    (hn : ∀ k, u ≤ k → k < t → ¬ Moves r α c k g) (lo : 3 / 4 ≤ |lv r α c t g - Y|)
    (hi : lv r α c t g ≤ Y + below w.1.col g - 5 / 4) : False := by
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3
  have D := P.field.duo
  have r1 := below_ge w.1.col g
  have N : ∀ k, v < k → k < t → ¬ Moves r α c k g := fun k k1 k2 => by
    rcases Nat.lt_or_ge k u with h | h
    · exact P.quiet k g k1 h (P.fo (by omega) (by omega) (by omega) (by omega) hg)
    · exact hn k h k2
  -- who has landed at `u` stays there
  have land : ∀ X, lv r α c u g = X ∧ la r α c u g = X → |X - Y| ≤ 1 / 3 → False := fun X h hX => by
    have B := box D (A := X) (B := X) h1 hn (by rw [h.1, h.2]; exact ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩)
    rw [le_antisymm B.1.2 B.1.1] at lo; linarith
  by_cases hgf : g = f
  · exact land Y (by rw [hgf]; exact P.f_col P.h2 le_rfl P.on_col.1) (by rw [sub_self, abs_zero]; norm_num)
  have hv := P.field.team (show s ≤ v by omega) (by omega)
  rcases P.pend_or g with A | A
  swap
  · obtain ⟨X, x1, x2, S, h⟩ := P.sent hg hgf A
    refine land X ((h u P.h2 le_rfl).2.resolve_left fun h' => point_off hv (D.lead' v).1 hg S.1 (by rw [← h']; exact P.on_col.2)) ?_
    rw [abs_le]; constructor <;> linarith
  have N' : ∀ k, v ≤ k → k < t → ¬ Moves r α c k g := fun k k1 k2 => by
    rcases k1.eq_or_lt with rfl | k1
    · exact P.still hg hgf v le_rfl P.h2
    · exact N k k1 k2
  have pn := abs_le.1 (pend_near P.field A le_rfl (show v ≤ t by omega) h2 N')
  rcases P.kinds hg hgf with h | h | S
  · rw [h] at pn
    have : |lv r α c t g - Y| ≤ 1 / 2 := abs_le.2 pn
    linarith
  · rw [h] at pn; linarith [pn.1]
  · have := S.2.2
    rcases le_abs.1 lo with lo | lo
    · exact odd_far P.field.symm P.held P.e₀ P.e₁ P.h1 (show v < t by omega) h2 hg S.1 S.2.1 S.2.2 A N' hb (by linarith) hi
    · linarith [pn.1]

/-- A reader under `Y` without a target since the signal is near its row, and so is its target. -/
theorem reader_near (h1 : u ≤ t) (h2 : t ≤ T) (L : LastSignal r α c t i) (U : Under r α c t i Y k)
    (hn : ∀ k, u ≤ k → k < t → ¬ Moves r α c k i) : |lv r α c t i - Y| ≤ 1 / 4 ∧ |la r α c (t + 1) i - Y| ≤ 1 / 4 := by
  have := P.le₀; have := P.h1; have := P.h2
  by_cases hk : k = rk (palette w.1.col) (w.1.col i)
  · exact U.is_own hk
  exfalso
  refine P.no_foreign (P.fo (show s ≤ t by omega) h2 (by omega) (by omega) L.1) h1 h2 (L.2.2 b' l' (P.field.duo.lead' t)) hn
    (U.foreign hk).far ?_
  have h := abs_le.1 U.band.1
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast U.reads.k1
  unfold ra at h; unfold below
  linarith [h.2]

/-- **At the last signal every follower is near its row under `Y`.** -/
theorem near_all (hg : Foll w.1.n (plc r α c u g).1) : |lv r α c u g - Y| ≤ 1 / 4 := by
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3
  obtain ⟨X, k, U⟩ := under P.field (show s ≤ u by omega) P.h3 P.last
  obtain rfl := P.same_level U
  by_cases hgj : g = j
  · rw [hgj]; exact (P.reader_near le_rfl P.h3 P.last U fun k k1 k2 => by omega).1
  · exact U.near hg hgj

/-- **At the signal every other follower without a slide is exactly on its row under `Y`.** -/
theorem on_row (hg : Foll w.1.n (plc r α c v g).1) (hgf : g ≠ f) (hS : ∀ X, ¬ Slide r α c b' l' X v g) :
    lv r α c v g = Y ∧ Pend r α c s v g := by
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3
  have A := (P.pend_or g).resolve_right fun h => by
    obtain ⟨X, -, -, S, -⟩ := P.sent hg hgf h
    exact hS X S
  refine ⟨?_, A⟩
  rcases P.kinds hg hgf with h | h | h
  · exact h
  · exfalso
    have pn := abs_le.1 (pend_near P.field A le_rfl P.h2.le P.h3 (P.still hg hgf))
    have na := abs_le.1 (P.near_all (P.fo (by omega) (by omega) (by omega) (by omega) hg))
    have r1 := below_ge w.1.col g
    rw [h] at pn; linarith [pn.1, na.2]
  · exact absurd h (hS Y)

end Chain

/-! ## A leader and its last *Look* -/

/-- The points `y` and `y'` are on one ray from `(b, Z)` to a signal point under `Z`. -/
def Leg (col : Fin w.1.n → Fin w.1.m) (x : Fin w.1.n → ℝ × ℝ) (b Z : ℝ) (y y' : ℝ × ℝ) : Prop :=
  ∃ q ∈ halfOf x b, ∃ ω ω' : ℝ, (0 ≤ ω ∧ ω ≤ 1) ∧ (0 ≤ ω' ∧ ω' ≤ 1) ∧ On (sigA col x b q) (sigD col x b q) Z ω (y.1 - b) y.2 ∧
    On (sigA col x b q) (sigD col x b q) Z ω' (y'.1 - b) y'.2

section legs

variable (F : Field r α c e b b' l l' s T)

include F

/-- The rays do not depend on the time. -/
theorem leg_at {k k' : ℕ} {Z : ℝ} {y y' : ℝ × ℝ} (h1 : s ≤ k) (h2 : k ≤ T) (h1' : s ≤ k') (h2' : k' ≤ T)
    (h : Leg w.1.col (plc r α c k) b Z y y') : Leg w.1.col (plc r α c k') b Z y y' := by
  obtain ⟨q, hq, h⟩ := h
  have a := F.team h1 h2
  have a' := F.team h1' h2'
  have e1 : sigA w.1.col (plc r α c k') b q = sigA w.1.col (plc r α c k) b q := by
    unfold sigA; rw [a.same_signal a' (mem_half.1 hq).1]
  have e2 : sigD w.1.col (plc r α c k') b q = sigD w.1.col (plc r α c k) b q := by
    unfold sigD; rw [a.same_signal a' (mem_half.1 hq).1]
  exact ⟨q, by rw [halves a' a]; exact hq, by rw [e1, e2]; exact h⟩

/-- Place and target of a leg are at most `1/3` below its level. -/
theorem leg_band {k : ℕ} {Z : ℝ} {y y' : ℝ × ℝ} (h1 : s ≤ k) (h2 : k ≤ T) (h : Leg w.1.col (plc r α c k) b Z y y') :
    (y.2 ≤ Z ∧ Z - 1 / 3 ≤ y.2) ∧ y'.2 ≤ Z ∧ Z - 1 / 3 ≤ y'.2 := by
  obtain ⟨q, hq, ω, ω', w1, w2, w3, w4⟩ := h
  have G := geo_of (b := b) (F.team h1 h2) F.duo.even (by have := F.n8; omega) (F.duo.lead k).1
  exact ⟨G.band hq w1.1 w1.2 w3, G.band hq w2.1 w2.2 w4⟩

/-- A leg that is on the column at the place starts at `(b, Z)`; one that gets there from outside ends there. -/
theorem leg_col {k : ℕ} {Z : ℝ} {y y' : ℝ × ℝ} (h1 : s ≤ k) (h2 : k ≤ T) (h : Leg w.1.col (plc r α c k) b Z y y') (hy : y.1 = b) :
    y.2 = Z := by
  obtain ⟨q, hq, ω, ω', w1, w2, w3, w4⟩ := h
  have ha := sigA_ne (col := w.1.col) (F.team h1 h2) (F.duo.lead k).1 (mem_half.1 hq).1 (mem_half.1 hq).2
  have h := w3.1
  rw [hy, sub_self] at h
  have h := (mul_eq_zero.1 h.symm).resolve_right ha
  have := w3.2
  rw [h] at this; linarith

/-- One glide on a leg. -/
theorem leg_glide {k : ℕ} {Z β : ℝ} {y y' : ℝ × ℝ} (h1 : s ≤ k) (h2 : k ≤ T) (h : Leg w.1.col (plc r α c k) b Z y y') (b0 : 0 ≤ β)
    (b1 : β ≤ 1) : Leg w.1.col (plc r α c k) b Z (partWay y y' β) y' ∧ (y.1 ≠ b → (partWay y y' β).1 = b → y'.1 = b) := by
  obtain ⟨q, hq, ω, ω', w1, w2, w3, w4⟩ := h
  have ha := sigA_ne (col := w.1.col) (F.team h1 h2) (F.duo.lead k).1 (mem_half.1 hq).1 (mem_half.1 hq).2
  have w5 := SevenLateClear.mix_on (β := β) w3 w4
  refine ⟨⟨q, hq, ω + β * (ω' - ω), ω', ⟨by nlinarith [w1.1, w2.1], by nlinarith [w1.2, w2.2]⟩, w2, w5, w4⟩, fun hy hz => ?_⟩
  have h := w5.1
  rw [hz, sub_self] at h
  have h := (mul_eq_zero.1 h.symm).resolve_right ha
  have ω0 : 0 < ω := lt_of_le_of_ne w1.1 fun h => hy (by have := w3.1; rw [← h, zero_mul] at this; linarith)
  have ω0' : ω' = 0 := by nlinarith [w2.1, mul_nonneg b0 w2.1, mul_nonneg (sub_nonneg.2 b1) w1.1]
  have := w4.1
  rw [ω0', zero_mul] at this; linarith

/-- **What a leader sees**: it stays on its column; or it sees a service; or it is off its column and all followers are exactly on their rows. -/
theorem sees (h1 : s ≤ k) (h2 : k < T) (hq : r.Looks k l) : ((plc r α c k l).1 = b ∧ (tgt r α c (k + 1) l).1 = b) ∨
    ∃ Z, Leg w.1.col (plc r α c k) b Z (plc r α c k l) (tgt r α c (k + 1) l) ∧ (Serve w.1.col (plc r α c k) (plc r α c k) Z ∨
      ((plc r α c k l).1 ≠ b ∧ ∀ g, Foll w.1.n (plc r α c k g).1 → lv r α c k g = Z)) := by
  have D := F.duo
  have hv := F.team h1 h2.le
  rcases look_view F h1 h2 hq with ⟨Z, hR, V1, q, hq, σ, σ', s0, s1, s0', s1', o1, o2, c1, -⟩ | ⟨c1, c2⟩
  swap
  · exact .inl ⟨sub_eq_zero.1 c1, sub_eq_zero.1 c2⟩
  have hL : Leg w.1.col (plc r α c k) b Z (plc r α c k l) (tgt r α c (k + 1) l) := ⟨q, hq, σ, σ', ⟨s0, s1⟩, ⟨s0', s1'⟩, o1, o2⟩
  rcases hR with ⟨a, hI⟩ | ⟨a, -, hI⟩
  · exact .inr ⟨Z, hL, .inl (serve_of hv (D.lead k) hI).1⟩
  by_cases hb : (plc r α c k l).1 = b
  · left
    refine ⟨hb, ?_⟩
    have ha := sigA_ne (col := w.1.col) hv (D.lead k).1 (mem_half.1 hq).1 (mem_half.1 hq).2
    have h := o1.1
    rw [hb, sub_self] at h
    have h := (mul_eq_zero.1 h.symm).resolve_right ha
    rcases s0'.eq_or_lt with h' | h'
    · have := o2.1; rw [← h', zero_mul] at this; linarith
    exfalso
    have hr := c1 (by rw [h]; exact h')
    have := SevenSeenInside.final_near hI (SevenHeldService.inner_of F h1 h2.le (mem_half.1 hq).1) fun e' =>
      hv.not_foll (D.lead k) (e' ▸ (mem_half.1 hq).1)
    have r1 := below_ge w.1.col q
    have this := abs_le.1 this
    unfold SevenSeenInside.lev at this
    unfold below at r1
    rcases V1 q hq with h3 | h3 | ⟨-, -, h3⟩
    · simp only at h3
      rw [h3] at this; linarith [this.2]
    · exact hr h3
    · have := h3.1; rw [hb, sub_self, one_mul] at this; exact ha this.symm
  · obtain ⟨g0, -⟩ := SevenSeenOver.off_ray hI (fun f hf e' => hv.not_foll (D.lead k) (e' ▸ hf)) (D.lead k) hb
    refine .inr ⟨Z, hL, .inr ⟨hb, fun g hg => ?_⟩⟩
    have := g0 g hg
    unfold gap at this; rw [row_at] at this
    unfold lv; linarith

/-- **A leader on its column with a target off it** did not move since its last *Look*, in which it saw a service. -/
theorem aims {m₀ m₁ k₁ : ℕ} (E : r.Epoch m₀ m₁) (h0 : s ≤ m₀) (h1 : m₁ ≤ k₁) (h2 : k₁ < T) (a3 : (plc r α c k₁ l).1 = b)
    (d1 : (tgt r α c k₁ l).1 ≠ b) : ∃ v Y, m₀ ≤ v ∧ v < k₁ ∧ r.Looks v l ∧
      (∀ k, v ≤ k → k ≤ k₁ → plc r α c k l = (b, Y)) ∧
      Serve w.1.col (plc r α c v) (plc r α c v) Y ∧
      ∃ g, Foll w.1.n (plc r α c v g).1 ∧ Own b (plc r α c v g).1 ∧ (plc r α c v g).2 = Y := by
  have D := F.duo
  have e1 := E.1
  obtain ⟨v₀, v1, v2, v3⟩ := Sys.look_in E l
  obtain ⟨v, u1, u2, u3, u4⟩ := last_look (k := k₁) ⟨v₀, v1, by omega, v3⟩
  obtain ⟨y1, β₁, b0, b1, y2⟩ := way_on D (i := l) (show v + 1 ≤ k₁ from u2) fun k c1 c2 => u4 k (by omega) c2
  have hv := F.team (show s ≤ v by omega) (by omega)
  obtain ⟨Y, hR, V1, g₁, hg₁, σ, σ', s0, s1, s0', s1', o1, o2, c1, -⟩ :=
    (look_view F (show s ≤ v by omega) (by omega) u3).resolve_right fun h => d1 (by rw [y1]; exact sub_eq_zero.1 h.2)
  obtain ⟨g1, g2⟩ := mem_half.1 hg₁
  have ha := sigA_ne (col := w.1.col) hv (D.lead v).1 g1 g2
  obtain ⟨A, hA⟩ : ∃ A, A = sigA w.1.col (plc r α c v) b g₁ := ⟨_, rfl⟩
  rw [← hA] at o1 o2 ha
  have p2 : (tgt r α c (v + 1) l).1 = b + σ' * A := by linarith [o2.1]
  have hσ' : 0 < σ' := lt_of_le_of_ne s0' fun h => d1 (by rw [y1, p2, ← h]; ring)
  rw [(D.look u3).2.1] at y2
  have p3 : (plc r α c k₁ l).1 = (plc r α c v l).1 + β₁ * ((tgt r α c (v + 1) l).1 - (plc r α c v l).1) := by rw [y2]; rfl
  have p1 : (plc r α c v l).1 = b + σ * A := by linarith [o1.1]
  have p4 : (σ + β₁ * (σ' - σ)) * A = 0 := by rw [a3, p2, p1] at p3; linarith
  have p5 := (mul_eq_zero.1 p4).resolve_right ha
  have p6 : β₁ * σ' = 0 := by nlinarith [mul_nonneg b0 s0', mul_nonneg (sub_nonneg.2 b1) s0]
  have p7 : β₁ = 0 := (mul_eq_zero.1 p6).resolve_right hσ'.ne'
  have p8 : σ = 0 := by rw [p7] at p5; linarith
  have colv : (plc r α c v l).1 = b := by rw [p1, p8]; ring
  have top : plc r α c v l = (b, Y) := Prod.ext colv (by have := o1.2; rw [p8] at this; simp only; linarith)
  have stay : ∀ k, v ≤ k → k ≤ k₁ → plc r α c k l = (b, Y) := by
    intro k c1 c2
    rcases c1.eq_or_lt with rfl | c1
    · exact top
    obtain ⟨z1, β₂, t0, t1, z2⟩ := way_on D (i := l) (show v + 1 ≤ k from c1) fun j j1 j2 => u4 j (by omega) (by omega)
    obtain ⟨-, β₃, t0', t1', z3⟩ := way_on D (i := l) c2 fun j j1 j2 => u4 j (by omega) j2
    rw [(D.look u3).2.1] at z2
    have z4 : (plc r α c k l).1 = b + β₂ * (σ' * A) := by rw [z2]; unfold partWay; simp only; rw [p2, colv]; ring
    have z5 : (plc r α c k₁ l).1 = b + β₂ * (σ' * A) + β₃ * (σ' * A - β₂ * (σ' * A)) := by
      rw [z3]; unfold partWay; simp only; rw [z1, p2, z4]; ring
    rw [a3] at z5
    have z6 : (β₂ + β₃ * (1 - β₂)) * (σ' * A) = 0 := by linarith
    have z7 := (mul_eq_zero.1 z6).resolve_right (mul_ne_zero hσ'.ne' ha)
    have z8 : β₂ = 0 := by nlinarith [mul_nonneg t0' (sub_nonneg.2 t1)]
    rw [z2, z8, top]
    unfold partWay
    exact Prod.ext (by simp) (by simp)
  have hY : (plc r α c v g₁).2 = Y := by
    rcases V1 g₁ hg₁ with h | h | ⟨-, -, h⟩
    · exact h
    · exact absurd h (c1 (by rw [p8]; exact hσ'))
    · have := h.1
      rw [colv, sub_self, one_mul, ← hA] at this
      exact absurd this.symm ha
  refine ⟨v, Y, u1, u2, u3, stay, ?_, g₁, g1, g2, hY⟩
  rcases hR with ⟨a, hI⟩ | ⟨a, -, hI⟩
  · exact (serve_of hv (D.lead v) hI).1
  · exfalso
    have := SevenSeenInside.final_near hI (SevenHeldService.inner_of F (by omega) (by omega) g1) fun e' => hv.not_foll (D.lead v) (e' ▸ g1)
    unfold SevenSeenInside.lev at this
    rw [hY] at this
    have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g₁) := by exact_mod_cast rk_pos (mem_palette w.1.col g₁)
    linarith [(abs_le.1 this).2]

end legs

section old

variable (F : Field r α c e b b' l l' s T)

include F

/-- A follower belongs to one half only. -/
theorem one_half (h1 : s ≤ k) (h2 : k ≤ T) (hg : Foll w.1.n (plc r α c k g).1) (h : Own b (plc r α c k g).1)
    (h' : Own b' (plc r α c k g).1) : False := by
  have D := F.duo
  have hi := Settle.inner_at D.n5 (D.cells k) (SevenHeldService.inner_of F h1 h2 hg)
  have hv0 : (plc r α c k g).1 ≠ 0 := fun h0 => D.even (by
    rw [hi] at h0
    unfold half at h0
    exact ⟨(e g : ℕ), by
      have : ((2 * (e g : ℕ) + 1 : ℕ) : ℝ) = (w.1.n : ℝ) := by push_cast; linarith
      exact_mod_cast this.symm⟩)
  have a1 := (base_even D.even).1 (D.lead k).1
  have a2 := (base_even D.even).1 (D.lead' k).1
  have e' : b' = -b := by
    rcases a1 with h1 | h1 <;> rcases a2 with h2 | h2 <;> first | exact absurd (h1.trans h2.symm) D.ne | linarith
  unfold Own at h h'
  rw [e'] at h'
  exact mul_ne_zero hv0 D.b0 (by nlinarith)

/-- A service is seen under the height of a leader on its column. -/
theorem serve_level (h1 : s ≤ k) (h2 : k ≤ T) {X Z : ℝ} (S : Serve w.1.col (plc r α c k) (plc r α c k) Z)
    (hl : plc r α c k l = (b, X)) : Z = X := by
  obtain ⟨q, q1, q2, σ, -, s0, s1, -, -, h, -⟩ := S.lead b l (F.duo.lead k)
  have := leg_col F h1 h2 (y := plc r α c k l) (y' := plc r α c k l) (Z := Z)
    ⟨q, mem_half.2 ⟨q1, q2⟩, σ, σ, ⟨s0, s1⟩, ⟨s0, s1⟩, on_iff.2 h, on_iff.2 h⟩ (by rw [hl])
  rw [← this, hl]

/-- A leader that gives a signal is off its column. -/
theorem gives_off (h1 : s ≤ k) (h2 : k ≤ T) (Gv : Gives r α c b l k f Y) : (plc r α c k l).1 ≠ b := by
  have h : plc r α c k l = signalFor w.1.col (plc r α c k) b Y f := Gv.reads.point
  rw [h]; exact point_off (F.team h1 h2) (F.duo.lead k).1 Gv.foll Gv.reads.own

/-- The signal point is at most `1/3` below the level. -/
theorem point_band (h1 : s ≤ k) (h2 : k ≤ T) (hg : Foll w.1.n (plc r α c k g).1) (ho : Own b (plc r α c k g).1) (Z : ℝ) :
    (signalFor w.1.col (plc r α c k) b Z g).2 ≤ Z ∧ Z - 1 / 3 ≤ (signalFor w.1.col (plc r α c k) b Z g).2 := by
  have G := geo_of (b := b) (F.team h1 h2) F.duo.even (by have := F.n8; omega) (F.duo.lead k).1
  rw [signal_at]
  have hm := mem_half.2 ⟨hg, ho⟩
  have := G.le hm
  have := G.pos g hm
  simp only
  constructor <;> linarith

/-- **With last signals only, a follower falls by at most `1`**: at most `1/2` until it reads, and then its place stays in one interval of
length `1/2`. -/
theorem low_after (H : AllHeld r α c s T) (E₀ : r.Epoch s m₀) {a : ℕ} (h1 : m₀ ≤ a) (h2 : a ≤ k) (h3 : k ≤ T)
    (hg : Foll w.1.n (plc r α c a g).1) (P : Pend r α c s a g)
    (hO : ∀ x f, a ≤ x → x < k → Foll w.1.n (plc r α c x f).1 → Moves r α c x f → LastSignal r α c x f ∨ (x = a ∧ f ≠ g)) :
    lv r α c a g - 1 ≤ lv r α c k g := by
  have s0 := E₀.1
  have D := F.duo
  by_cases hex : ∃ x, a ≤ x ∧ x < k ∧ Moves r α c x g
  swap
  · push Not at hex
    have := abs_le.1 (pend_near F P le_rfl h2 h3 hex)
    linarith [this.1]
  obtain ⟨x, ⟨x1, x2, x3⟩, xm⟩ : ∃ x, (a ≤ x ∧ x < k ∧ Moves r α c x g) ∧ ∀ y, y < x → ¬ (a ≤ y ∧ y < k ∧ Moves r α c y g) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun y hy => Nat.find_min hex hy⟩
  have fo : ∀ {y}, a ≤ y → y ≤ k → Foll w.1.n (plc r α c y g).1 := fun y1 y2 => foll_at F (by omega) (by omega) (by omega) (by omega) hg
  have p0 := abs_le.1 (pend_near F P le_rfl x1 (by omega) fun y y1 y2 hM => xm y y2 ⟨y1, by omega, hM⟩)
  have L := (hO x g x1 x2 (fo x1 x2.le) x3).resolve_right fun h => h.2 rfl
  obtain ⟨Z, k₁, U⟩ := under F (show s ≤ x by omega) (by omega) L
  have c1 := abs_le.1 U.band.1
  have c2 := abs_le.1 U.band.2
  obtain ⟨B, hB⟩ : ∃ B, B = Z + (ra w g - k₁) := ⟨_, rfl⟩
  rw [← hB] at c1 c2
  have key : ∀ y, x + 1 ≤ y → y ≤ k → (B - 1 / 4 ≤ lv r α c y g ∧ lv r α c y g ≤ B + 1 / 4) ∧ B - 1 / 4 ≤ la r α c y g ∧
      la r α c y g ≤ B + 1 / 4 := by
    intro y y1
    induction y, y1 using Nat.le_induction with
    | base =>
      intro _
      have : lv r α c (x + 1) g = lv r α c x g := by unfold lv; rw [(D.look x3.1).2.1]
      rw [this]
      exact ⟨⟨by linarith [c1.1], by linarith [c1.2]⟩, by linarith [c2.1], by linarith [c2.2]⟩
    | succ y y1 ih =>
      intro y2
      have ih := ih (by omega)
      refine box_step D ih fun hM => ?_
      have L' := (hO y g (by omega) (by omega) (fo (by omega) (by omega)) hM).resolve_right fun h => h.2 rfl
      obtain ⟨Z', k₂, U'⟩ := under F (show s ≤ y by omega) (by omega) L'
      have O : OnlyLast r α c x y := fun z q z1 z2 hq hM' => (hO z q (by omega) (by omega) hq hM').resolve_right fun h => by
        obtain rfl : z = x := by omega
        exact h.2 (looks_same hM'.1 x3.1)
      obtain rfl := one_level F H E₀ (show m₀ ≤ x by omega) (show x ≤ y by omega) (by omega) O L L' U U'
      have d1 := abs_le.1 U'.band.1
      have d2 := abs_le.1 U'.band.2
      have : k₁ = k₂ := SevenForeignRanks.whole (by linarith [d1.1, d1.2, ih.1.1, ih.1.2]) (by linarith [d1.1, d1.2, ih.1.1, ih.1.2])
      rw [← this, ← hB] at d2
      exact ⟨by linarith [d2.1], by linarith [d2.2]⟩
  have := (key k (by omega) le_rfl).1.1
  linarith [c1.2, p0.1]

end old

/-- **The other leader has no old *Look***: at the signal `l'` is not on its column since a *Look* at a service in which a follower of its half
was on the level. -/
theorem Chain.no_old (P : Chain r α c e b b' l l' s m₀ m₁ v u T f j Y) {x₀ : ℕ} {X : ℝ} (x1 : m₀ ≤ x₀) (x2 : x₀ ≤ v) (hx : r.Looks x₀ l')
    (st : ∀ k, x₀ ≤ k → k ≤ v → plc r α c k l' = (b', X)) (S : Serve w.1.col (plc r α c x₀) (plc r α c x₀) X)
    (hg : Foll w.1.n (plc r α c x₀ g).1) (ho : Own b' (plc r α c x₀ g).1) (hX : (plc r α c x₀ g).2 = X) : False := by
  have le0 := P.le₀; have h1 := P.h1; have h2 := P.h2; have h3 := P.h3
  have F := P.field
  have H := P.held
  have D := F.duo
  have r1 := below_ge w.1.col g
  have col : ∀ k, x₀ ≤ k → k ≤ v → (plc r α c k l').1 = b' := fun k k1 k2 => by rw [st k k1 k2]
  have fo : ∀ {k}, x₀ ≤ k → k ≤ v → Foll w.1.n (plc r α c k g).1 := fun k1 k2 => foll_at F (by omega) (by omega) (by omega) (by omega) hg
  have hoo : ∀ {k}, x₀ ≤ k → k ≤ v → Own b' (plc r α c k g).1 := fun k1 k2 => by
    rw [abs_at F (show s ≤ x₀ by omega) (by omega) (by omega) (by omega) hg]; exact ho
  have noSig : ∀ k, x₀ ≤ k → k ≤ v → Moves r α c k g → LastSignal r α c k g := fun k k1 k2 hM => by
    by_contra hno
    obtain ⟨Z, Gv, -⟩ := signal_of F.symm H (show s ≤ k by omega) (by omega) (fo k1 k2) (hoo k1 k2) hM hno
    exact gives_off F.symm (by omega) (by omega) Gv (col k k1 k2)
  have pend : ∀ k, x₀ ≤ k → k ≤ v → Pend r α c s k g := fun k k1 k2 => by
    rcases rest_or F P.e₀ (show m₀ ≤ k by omega) g with h | h | h
    · exact .inl h
    · exact absurd h (column_clear F.symm H (by omega) (by omega) (col k k1 k2) (fo k1 k2) (hoo k1 k2))
    · exact .inr h
  have g0 : lv r α c x₀ g = X + below w.1.col g := by unfold lv; rw [hX]
  -- the state of the leader `l`
  obtain ⟨Inv, hInv⟩ : ∃ Inv : ℕ → Prop, Inv = fun k => ((plc r α c k l).1 = b ∧ (tgt r α c k l).1 = b) ∨
      ∃ Z, Leg w.1.col (plc r α c x₀) b Z (plc r α c k l) (tgt r α c k l) ∧ (Z = X ∨ (Z ≤ X + 1 / 3 ∧ (plc r α c k l).1 ≠ b ∧
        ∀ x q, x₀ ≤ x → x < k → ¬ LastSignal r α c x q)) := ⟨_, rfl⟩
  obtain ⟨Good, hGood⟩ : ∃ Good : ℕ → Prop, Good = fun k => Inv k ∧ ∀ f' Y', Gives r α c b l k f' Y' → lv r α c k g = X + below w.1.col g ∧
      Y' = X := ⟨_, rfl⟩
  have lower : ∀ k, x₀ ≤ k → k ≤ v → (∀ k', x₀ ≤ k' → k' < k → Good k') → X + below w.1.col g - 1 ≤ lv r α c k g := by
    intro k k1 k2 ih
    by_cases hex : ∃ x, x₀ ≤ x ∧ x < k ∧ ∃ q, Foll w.1.n (plc r α c x q).1 ∧ Moves r α c x q ∧ ¬ LastSignal r α c x q
    · obtain ⟨a, a1, a2, ⟨q, q1, q2, q3⟩, a4⟩ := SevenLastThenSignal.last_such hex
      have hqg : q ≠ g := fun e' => q3 (by rw [e'] at q2 ⊢; exact noSig a a1 (by omega) q2)
      have hq : Own b (plc r α c a q).1 := by
        refine (half_or F (t := a) _).resolve_right fun hq => ?_
        obtain ⟨Z, Gv, -⟩ := signal_of F.symm H (show s ≤ a by omega) (by omega) q1 hq q2 q3
        exact gives_off F.symm (by omega) (by omega) Gv (col a a1 (by omega))
      obtain ⟨Z, Gv, -⟩ := signal_of F H (show s ≤ a by omega) (by omega) q1 hq q2 q3
      have hG := ih a a1 a2
      rw [hGood] at hG
      rw [← (hG.2 q Z Gv).1]
      refine low_after F H P.e₀ (by omega) a2.le (by omega) (fo a1 (by omega)) (pend a a1 (by omega)) fun x f' b1 b2 b3 b4 => ?_
      rcases b1.eq_or_lt with rfl | b1
      · exact .inr ⟨rfl, by rw [looks_same b4.1 q2.1]; exact hqg⟩
      · left; by_contra hno; exact a4 x b1 b2 ⟨f', b3, b4, hno⟩
    · rw [← g0]
      refine low_after F H P.e₀ x1 k1 (by omega) hg (pend x₀ le_rfl x2) fun x f' b1 b2 b3 b4 => ?_
      left; by_contra hno; exact hex ⟨x, b1, b2, f', b3, b4, hno⟩
  -- a level under which `l` is on a leg does not reach `g`
  have far_up : ∀ k, x₀ ≤ k → k ≤ v → (∀ k', x₀ ≤ k' → k' < k → Good k') → Inv k → (plc r α c k l).1 ≠ b → ∀ Z',
      Z' - 1 / 3 ≤ (plc r α c k l).2 → lv r α c k g ≠ Z' := by
    intro k k1 k2 ih hI hoff Z' hZ' hl
    rw [hInv] at hI
    have lo := lower k k1 k2 ih
    rcases hI with hI | ⟨Z, hL, hZ⟩
    · exact hoff hI.1
    have bd := (leg_band F (by omega) (by omega) hL).1.1
    rcases hZ with rfl | ⟨z1, -, z3⟩
    · linarith
    · have := abs_le.1 (pend_near F (pend x₀ le_rfl x2) le_rfl k1 (by omega) fun x a1 a2 hM => z3 x g a1 a2 (noSig x a1 (by omega) hM))
      linarith [this.1]
  have sigs : ∀ k, x₀ ≤ k → k ≤ v → (∀ k', x₀ ≤ k' → k' < k → Good k') → Inv k → ∀ f' Y', Gives r α c b l k f' Y' →
      lv r α c k g = X + below w.1.col g ∧ Y' = X := by
    intro k k1 k2 ih hI f' Y' Gv
    have hk := F.team (show s ≤ k by omega) (by omega)
    have hoff : (plc r α c k l).1 ≠ b := gives_off F (by omega) (by omega) Gv
    have hgf : g ≠ f' := fun e' => one_half F (show s ≤ k by omega) (by omega) Gv.foll Gv.reads.own (e' ▸ hoo k1 k2)
    have hne : lv r α c k g ≠ Y' := far_up k k1 k2 ih hI hoff Y' (by
      rw [Gv.reads.point]; exact (point_band F (by omega) (by omega) Gv.foll Gv.reads.own Y').2)
    have hr : (plc r α c k g).2 ≠ rowOf w.1.col Y' g := fun h => hne (by unfold lv; rw [h, row_at]; ring)
    have hY : Y' = X := by
      obtain ⟨q, q1, q2, σ, t0, t1, q3⟩ := (Gv.reads.leads b' l' (D.lead' k) D.ne.symm).resolve_right fun h => hr (h.2 g (fo k1 k2) hgf)
      have := leg_col F.symm (show s ≤ k by omega) (by omega) (y := plc r α c k l') (y' := plc r α c k l') (Z := Y')
        ⟨q, mem_half.2 ⟨q1, q2⟩, σ, σ, ⟨t0, t1⟩, ⟨t0, t1⟩, on_iff.2 q3, on_iff.2 q3⟩ (col k k1 k2)
      rw [← this, st k k1 k2]
    refine ⟨?_, hY⟩
    rcases Gv.reads.other g (fo k1 k2) hgf with (h | h) | ⟨-, -, β, p, p1, p2, p3, p4⟩
    · unfold lv; rw [h, hY]
    · exact absurd h hr
    · rcases D.third p1 with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl p3
      · exact absurd (col k k1 k2) (by rw [p4]; exact point_off hk (D.lead' k).1 (fo k1 k2) (hoo k1 k2))
  have key : ∀ k, x₀ ≤ k → k ≤ v → Good k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro k1 k2
      have ih : ∀ k', x₀ ≤ k' → k' < k → Good k' := fun k' a1 a2 => ih k' a2 a1 (by omega)
      have hI : Inv k := by
        rcases k1.eq_or_lt with rfl | k1
        · -- the leg of `l` at the *Look* of `l'`
          rw [hInv]
          obtain ⟨y, y1, y2, y3, y4, hy⟩ := SevenStillSignals.prior F P.e₀ le_rfl x1 (show x₀ < T by omega)
          rcases hy with hy | ⟨Z, q, hq, σ, σ', β, s0, s1, s0', s1', b0, b1, o1, o2, -⟩
          · exact .inl hy
          have hL : Leg w.1.col (plc r α c x₀) b Z (plc r α c x₀ l) (tgt r α c x₀ l) :=
            ⟨q, hq, _, σ', ⟨by nlinarith, by nlinarith⟩, ⟨s0', s1'⟩, o2, o1⟩
          obtain ⟨q', q1, q2, ω, -, w0, w1, -, -, w2, -⟩ := S.lead b l (D.lead x₀)
          have hL' : Leg w.1.col (plc r α c x₀) b X (plc r α c x₀ l) (plc r α c x₀ l) :=
            ⟨q', mem_half.2 ⟨q1, q2⟩, ω, ω, ⟨w0, w1⟩, ⟨w0, w1⟩, on_iff.2 w2, on_iff.2 w2⟩
          refine .inr ⟨Z, hL, ?_⟩
          by_cases hc : (plc r α c x₀ l).1 = b
          · left
            rw [← leg_col F (by omega) (by omega) hL hc, leg_col F (by omega) (by omega) hL' hc]
          · right
            have a1 := (leg_band F (by omega) (by omega) hL).1.2
            have a2 := (leg_band F (by omega) (by omega) hL').1.1
            exact ⟨by linarith, hc, fun x q a1 a2 => by omega⟩
        · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hG := ih k (by omega) (by omega)
          rw [hGood] at hG
          have hI := hG.1
          rcases D.one k l with ⟨β, b0, b1, a1, a2⟩ | ⟨hl, a1, a2, -⟩
          · rw [hInv] at hI ⊢
            simp only at hI ⊢
            rw [a1, a2]
            rcases hI with ⟨c1, c2⟩ | ⟨Z, hL, hZ⟩
            · left
              refine ⟨?_, c2⟩
              unfold partWay; simp only; rw [c1, c2]; ring
            · obtain ⟨g1, g2⟩ := leg_glide F (by omega) (by omega) hL b0 b1
              rcases hZ with hZ | ⟨z1, z2, z3⟩
              · exact .inr ⟨Z, g1, .inl hZ⟩
              · by_cases hc : (partWay (plc r α c k l) (tgt r α c k l) β).1 = b
                · exact .inl ⟨hc, g2 z2 hc⟩
                · refine .inr ⟨Z, g1, .inr ⟨z1, hc, fun x q x1 x2 L => ?_⟩⟩
                  rcases (Nat.lt_succ_iff.1 x2).eq_or_lt with rfl | x2
                  · exact z2 (L.2.2 b l (D.lead x))
                  · exact z3 x q x1 x2 L
          · rcases sees F (show s ≤ k by omega) (by omega) hl with sk | ⟨Z, hL, hS | ⟨c1, c2⟩⟩
            · rw [hInv]; simp only; rw [a2]; exact .inl sk
            · rw [hInv]; simp only; rw [a2]
              exact .inr ⟨Z, leg_at F (by omega) (by omega) (by omega) (by omega) hL,
                .inl (serve_level F.symm (by omega) (by omega) hS (st k (by omega) (by omega)))⟩
            · exact absurd (c2 g (fo (by omega) (by omega))) (far_up k (by omega) (by omega) (fun k' a1 a2 => ih k' a1 (by omega)) hI c1 Z
                (leg_band F (by omega) (by omega) hL).1.2)
      rw [hGood]
      exact ⟨hI, sigs k k1 k2 ih hI⟩
  have hv := key v x2 le_rfl
  rw [hGood] at hv
  obtain ⟨e1, e2⟩ := hv.2 f Y P.gives
  have hgf : g ≠ f := fun e' => one_half F (show s ≤ v by omega) (by omega) P.gives.foll P.gives.reads.own (e' ▸ hoo x2 le_rfl)
  have := (P.on_row (fo x2 le_rfl) hgf fun Z hS => point_off (F.team (by omega) (by omega)) (D.lead' v).1 (fo x2 le_rfl) (hoo x2 le_rfl)
    (by rw [← hS.2.1]; exact col v x2 le_rfl)).1
  linarith

/-! ## The first departure after the last signal -/

/-- The leader `p` of the base `β` has place and target on its column, or on a ray under a level that is at least `Y - 1/2`. -/
def High (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Y : ℝ) (v k : ℕ) (p : Fin w.1.n) : Prop :=
  ((plc r α c k p).1 = β ∧ (tgt r α c k p).1 = β) ∨
    ∃ Z, Y - 1 / 2 ≤ Z ∧ Leg w.1.col (plc r α c v) β Z (plc r α c k p) (tgt r α c k p)

theorem high_step (F : Field r α c e b b' l l' s T) (h0 : s ≤ v) (h1 : v ≤ k) (h2 : k < T)
    (low : r.Looks k l → ∀ Z, Serve w.1.col (plc r α c k) (plc r α c k) Z → Y - 1 / 2 ≤ Z) (hg : Foll w.1.n (plc r α c k g).1)
    (hY : Y - 1 / 2 ≤ lv r α c k g) (h : High r α c b Y v k l) : High r α c b Y v (k + 1) l := by
  rcases F.duo.one k l with ⟨β, b0, b1, a1, a2⟩ | ⟨hl, a1, a2, -⟩
  · unfold High
    rw [a1, a2]
    rcases h with ⟨c1, c2⟩ | ⟨Z, z1, hL⟩
    · left
      refine ⟨?_, c2⟩
      unfold partWay; simp only; rw [c1, c2]; ring
    · exact .inr ⟨Z, z1, (leg_glide F h0 (by omega) hL b0 b1).1⟩
  · unfold High
    rw [a2]
    rcases sees F (show s ≤ k by omega) h2 hl with sk | ⟨Z, hL, hS | ⟨-, c2⟩⟩
    · exact .inl sk
    · exact .inr ⟨Z, low hl Z hS, leg_at F (by omega) (by omega) h0 (by omega) hL⟩
    · exact .inr ⟨Z, by rw [← c2 g hg]; exact hY, leg_at F (by omega) (by omega) h0 (by omega) hL⟩

/-- Heights of the followers in a service, as levels. -/
theorem serve_foll {Z : ℝ} (S : Serve w.1.col (plc r α c k) (plc r α c k) Z) (hg : Foll w.1.n (plc r α c k g).1) :
    lv r α c k g = Z + below w.1.col g ∨ lv r α c k g = Z ∨
      ∃ β p, Leads (plc r α c k) β p ∧ Own β (plc r α c k g).1 ∧ plc r α c k p = signalFor w.1.col (plc r α c k) β Z g := by
  rcases (S.foll g hg).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, p, h1, h2, h3, -⟩
  · left; unfold lv; rw [h]
  · right; left; unfold lv; rw [h, row_at]; ring
  · exact .inr (.inr ⟨β, p, h1, h2, h3⟩)

/-- Followers of one row distance have one colour. -/
theorem same_col (h : |below w.1.col f - below w.1.col g| < 1) : w.1.col f = w.1.col g := by
  have h := abs_lt.1 h
  unfold below at h
  exact rk_inj (mem_palette _ f) (mem_palette _ g)
    (SevenForeignRanks.whole (by linarith [h.2]) (by linarith [h.1]))

namespace Chain

variable (P : Chain r α c e b b' l l' s m₀ m₁ v u T f j Y)

include P

/-- **Who got no target since the signal** is between `Y - 1/2` and `Y + 3/4`, once its leader is on its column. -/
theorem unmoved (h1 : v < k) (h2 : k ≤ T) (hg : Foll w.1.n (plc r α c k g).1) (hn : ∀ x, v < x → x < k → ¬ Moves r α c x g)
    (hc : ∀ β p, Leads (plc r α c k) β p → Own β (plc r α c k g).1 → (plc r α c k p).1 = β) :
    Y - 1 / 2 ≤ lv r α c k g ∧ lv r α c k g ≤ Y + 3 / 4 := by
  have le0 := P.le₀; have p1 := P.h1; have p2 := P.h2; have p3 := P.h3
  have D := P.field.duo
  have hv := P.field.team (show s ≤ v by omega) (by omega)
  have hgv := P.fo (show s ≤ k by omega) h2 (show s ≤ v by omega) (by omega) hg
  have ab := abs_at P.field (show s ≤ k by omega) h2 (show s ≤ v by omega) (by omega) hg
  -- who is at its level at `min k u` stays there
  have land : ∀ X, Y ≤ X → X ≤ Y + 1 / 3 → (∀ x, v < x → x ≤ u → (x = k ∨ x = u) → lv r α c x g = X ∧ la r α c x g = X) →
      Y - 1 / 2 ≤ lv r α c k g ∧ lv r α c k g ≤ Y + 3 / 4 := fun X x1 x2 hX => by
    have : lv r α c k g = X := by
      rcases le_total k u with h | h
      · exact (hX k h1 h (.inl rfl)).1
      · have h' := hX u P.h2 le_rfl (.inr rfl)
        have B := box D (A := X) (B := X) h (fun x y1 y2 => hn x (by omega) y2) (by rw [h'.1, h'.2]; exact ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩)
        exact le_antisymm B.1.2 B.1.1
    rw [this]; constructor <;> linarith
  by_cases hgf : g = f
  · refine land Y le_rfl (by linarith) fun x x1 x2 hx => ?_
    rw [hgf]
    refine P.f_col x1 x2 ?_
    rcases hx with rfl | rfl
    · exact hc b l (D.lead x) (by rw [← ab, hgf]; exact P.gives.reads.own)
    · exact P.on_col.1
  rcases P.pend_or g with A | A
  · have N : ∀ x, v ≤ x → x < k → ¬ Moves r α c x g := fun x x1 x2 => by
      rcases x1.eq_or_lt with rfl | x1
      · exact P.still hgv hgf v le_rfl P.h2
      · exact hn x x1 x2
    have a1 := abs_le.1 (pend_near P.field A le_rfl h1.le h2 N)
    have a2 : |lv r α c k g - lv r α c u g| ≤ 1 / 2 := by
      rcases le_total k u with h | h
      · rw [abs_sub_comm]; exact pend_near P.field A h1.le h P.h3 (P.still hgv hgf)
      · exact pend_near P.field A P.h2.le h h2 N
    have a2 := abs_le.1 a2
    have a3 := abs_le.1 (P.near_all (P.fo (show s ≤ k by omega) h2 (by omega) (by omega) hg))
    have a4 : Y ≤ lv r α c v g := by
      have := below_ge w.1.col g
      rcases P.kinds hgv hgf with h | h | h
      · exact h.ge
      · linarith
      · exact h.2.2.le
    constructor <;> linarith [a1.1, a2.2, a3.2]
  · obtain ⟨X, x1, x2, S, h⟩ := P.sent hgv hgf A
    refine land X x1 x2 fun x y1 y2 hx => (h x y1 y2).2.resolve_left fun h' => ?_
    refine point_off (Ξ := X) hv (D.lead' v).1 hgv S.1 ?_
    rw [← h']
    rcases hx with rfl | rfl
    · exact hc b' l' (D.lead' x) (by rw [← ab]; exact S.1)
    · exact P.on_col.2

/-- Some follower of the half of `l` is within `1/2` of its row, and two of them at least. -/
theorem two_near : ∃ g g', g ≠ g' ∧ ∀ q, q = g ∨ q = g' → ∀ k, v ≤ k → k ≤ u → Foll w.1.n (plc r α c k q).1 ∧ Own b (plc r α c k q).1 ∧
    |lv r α c k q - Y| ≤ 1 / 2 := by
  have le0 := P.le₀; have p1 := P.h1; have p2 := P.h2; have p3 := P.h3
  have F := P.field
  have hv := F.team (show s ≤ v by omega) (by omega)
  have h3 := half_three (b := b) hv F.duo.even F.n8 (F.duo.lead v).1
  have h2 : 1 < ((halfOf (plc r α c v) b).erase f).card := by
    have := Finset.pred_card_le_card_erase (s := halfOf (plc r α c v) b) (a := f); omega
  obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 h2
  refine ⟨g, g', hne, fun q hq k k1 k2 => ?_⟩
  have hqm : q ∈ (halfOf (plc r α c v) b).erase f := by rcases hq with rfl | rfl <;> assumption
  obtain ⟨hqf, hqm⟩ := Finset.mem_erase.1 hqm
  obtain ⟨q1, q2⟩ := mem_half.1 hqm
  obtain ⟨a1, a2⟩ := P.on_row q1 hqf fun X S => one_half F (show s ≤ v by omega) (by omega) q1 q2 S.1
  refine ⟨P.fo (show s ≤ v by omega) (by omega) (by omega) (by omega) q1, ?_, ?_⟩
  · rw [abs_at F (show s ≤ v by omega) (by omega) (show s ≤ k by omega) (by omega) q1]; exact q2
  · rw [← a1]
    exact pend_near F a2 le_rfl k1 (by omega) fun x x1 x2 => P.still q1 hqf x x1 (by omega)

/-- **No service is seen at a low level** between the signal and the last signal. -/
theorem no_low (h1 : v < k) (h2 : k ≤ u) {Z : ℝ} (S : Serve w.1.col (plc r α c k) (plc r α c k) Z) (hh : High r α c b Y v k l)
    (hh' : High r α c b' Y v k l') : Y - 1 / 2 ≤ Z := by
  by_contra hZ
  have hZ := not_le.1 hZ
  have le0 := P.le₀; have p1 := P.h1; have p3 := P.h3; have n8 := P.field.n8
  have F := P.field
  have D := F.duo
  have hk := F.team (show s ≤ k by omega) (by omega)
  have hZ1 : Z ≤ Y - 1 := by
    obtain ⟨g, g', hne, hq⟩ := P.two_near
    have get : ∀ q, q = g ∨ q = g' → Z ≤ Y - 1 ∨ plc r α c k l = signalFor w.1.col (plc r α c k) b Z q := fun q h => by
      obtain ⟨q1, q2, q3⟩ := hq q h k h1.le h2
      have q3 := abs_le.1 q3
      have r1 := below_ge w.1.col q
      rcases serve_foll S q1 with h | h | ⟨β, p, h4, h5, h6⟩
      · left; linarith [q3.2]
      · linarith [q3.1]
      · right
        rcases D.third h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h6
        · exact (one_half F (show s ≤ k by omega) (by omega) q1 q2 h5).elim
    rcases get g (.inl rfl) with h | h
    · exact h
    rcases get g' (.inr rfl) with h' | h'
    · exact h'
    obtain ⟨a1, a2, -⟩ := hq g (.inl rfl) k h1.le h2
    obtain ⟨c1, c2, -⟩ := hq g' (.inr rfl) k h1.le h2
    exact absurd (one_point hk D.even (by omega) (D.lead k).1 a1 a2 c1 c2 h h').1 hne
  -- both leaders are on their columns
  have cols : ∀ β p, Leads (plc r α c k) β p → (plc r α c k p).1 = β := by
    have one : ∀ {e : Fin w.1.n ≃ Fin w.1.n} {b b' : ℝ} {l l' : Fin w.1.n}, Field r α c e b b' l l' s T → High r α c b Y v k l →
        (plc r α c k l).1 = b := by
      intro e b b' l l' F hh
      rcases hh with h | ⟨Z', z1, hL⟩
      · exact h.1
      exfalso
      have a1 := (leg_band F (show s ≤ v by omega) (by omega) hL).1.2
      obtain ⟨q, q1, q2, σ, -, s0, s1, -, -, h, -⟩ := S.lead b l (F.duo.lead k)
      have a2 := (leg_band F (show s ≤ k by omega) (by omega) (y := plc r α c k l) (y' := plc r α c k l) (Z := Z)
        ⟨q, mem_half.2 ⟨q1, q2⟩, σ, σ, ⟨s0, s1⟩, ⟨s0, s1⟩, on_iff.2 h, on_iff.2 h⟩).1.1
      linarith
    intro β p hp
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact one F hh
    · exact one F.symm hh'
  have all : ∀ q, Foll w.1.n (plc r α c k q).1 → lv r α c k q = Z + below w.1.col q ∧ lv r α c k q ≤ Y + 3 / 4 ∧ Y - 1 / 2 ≤ lv r α c k q := by
    intro q hq
    have B := P.unmoved h1 (by omega) hq (fun x x1 x2 => P.quiet x q x1 (by omega) (P.fo (show s ≤ k by omega) (by omega) (by omega) (by omega) hq))
      fun β p hp _ => cols β p hp
    refine ⟨?_, B.2, B.1⟩
    rcases serve_foll S hq with h | h | ⟨β, p, h4, h5, h6⟩
    · exact h
    · linarith [B.1]
    · exact absurd (cols β p h4) (by rw [h6]; exact point_off hk h4.1 hq h5)
  have hf := all f (P.fo (show s ≤ v by omega) (by omega) (by omega) (by omega) P.gives.foll)
  have hfY := (P.f_col h1 h2 (cols b l (D.lead k))).1
  obtain ⟨q, q', q1, q2, q3⟩ := S.two
  have same : ∀ q, Foll w.1.n (plc r α c k q).1 → w.1.col q = w.1.col f := fun q hq => by
    have h := all q hq
    refine same_col ?_
    rw [abs_lt]; constructor <;> linarith [hf.1, h.1, h.2.1, h.2.2]
  exact q3 ((same q q1).trans (same q' q2).symm)

/-- Between the signal and the last signal both leaders are on their columns or on rays under levels that are not low. -/
theorem highs : ∀ k, v ≤ k → k ≤ u → High r α c b Y v k l ∧ High r α c b' Y v k l' := by
  have le0 := P.le₀; have p1 := P.h1; have p2 := P.h2; have p3 := P.h3
  have F := P.field
  have D := F.duo
  have hv := F.team (show s ≤ v by omega) (by omega)
  -- a leader that is off its column at the signal
  have start : ∀ {e : Fin w.1.n ≃ Fin w.1.n} {b b' : ℝ} {l l' : Fin w.1.n}, Field r α c e b b' l l' s T → Y - 1 / 3 ≤ (plc r α c v l).2 →
      High r α c b Y v v l := by
    intro e b b' l l' F hY
    obtain ⟨y, y1, y2, y3, y4, hy⟩ := SevenStillSignals.prior F P.e₁ le0.1 P.h1 (show v < T by omega)
    rcases hy with hy | ⟨Z, q, hq, σ, σ', β, s0, s1, s0', s1', b0, b1, o1, o2, -⟩
    · exact .inl hy
    have hL : Leg w.1.col (plc r α c v) b Z (plc r α c v l) (tgt r α c v l) :=
      ⟨q, hq, _, σ', ⟨by nlinarith, by nlinarith⟩, ⟨s0', s1'⟩, o2, o1⟩
    exact .inr ⟨Z, by linarith [(leg_band F (show s ≤ v by omega) (by omega) hL).1.1], hL⟩
  intro k k1
  induction k, k1 using Nat.le_induction with
  | base =>
    intro _
    refine ⟨start F ?_, ?_⟩
    · have h : plc r α c v l = signalFor w.1.col (plc r α c v) b Y f := P.gives.reads.point
      rw [h]; exact (point_band F (show s ≤ v by omega) (by omega) P.gives.foll P.gives.reads.own Y).2
    · by_cases hc : (plc r α c v l').1 = b'
      · left
        refine ⟨hc, ?_⟩
        by_contra d1
        obtain ⟨x₀, X, x1, x2, x3, st, S, g, g1, g2, g3⟩ := aims F.symm P.e₁ le0.1 P.h1 (show v < T by omega) hc d1
        exact P.no_old x1 x2.le x3 st S g1 g2 g3
      · refine start F.symm ?_
        obtain ⟨q, q1, q2, σ, t0, t1, q3⟩ := (P.gives.reads.leads b' l' (D.lead' v) D.ne.symm).resolve_right fun h => hc h.1
        exact (leg_band F.symm (show s ≤ v by omega) (by omega) (y := plc r α c v l') (y' := plc r α c v l') (Z := Y)
          ⟨q, mem_half.2 ⟨q1, q2⟩, σ, σ, ⟨t0, t1⟩, ⟨t0, t1⟩, on_iff.2 q3, on_iff.2 q3⟩).1.2
  | succ k k1 ih =>
    intro k2
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨g, g', -, hq⟩ := P.two_near
    obtain ⟨a1, -, a3⟩ := hq g (.inl rfl) k k1 (by omega)
    have a3 := (abs_le.1 a3).1
    have low : ∀ q, (∃ β, Leads (plc r α c k) β q) → r.Looks k q → ∀ Z, Serve w.1.col (plc r α c k) (plc r α c k) Z → Y - 1 / 2 ≤ Z := by
      intro q ⟨β, hq⟩ hl Z S
      rcases k1.eq_or_lt with rfl | k1
      · exact absurd P.gives.foll (hv.not_foll (looks_same hl P.gives.look ▸ hq))
      · exact P.no_low k1 (by omega) S i1 i2
    exact ⟨high_step F (by omega) k1 (by omega) (low l ⟨b, D.lead k⟩) a1 (by linarith) i1,
      high_step F.symm (by omega) k1 (by omega) (low l' ⟨b', D.lead' k⟩) a1 (by linarith) i2⟩

/-- **After the last signal**, as long as both leaders stay on their columns: a follower that got a target since then is near its row under
`Y`, place and target. -/
theorem after (h1 : u ≤ t) (h2 : t ≤ T) (hc : ∀ k, u ≤ k → k < t → ∀ β p, Leads (plc r α c k) β p → (plc r α c k p).1 = β)
    (hg : Foll w.1.n (plc r α c u g).1) : (∀ x, u ≤ x → x < t → ¬ Moves r α c x g) ∨
      ((Y - 1 / 4 ≤ lv r α c t g ∧ lv r α c t g ≤ Y + 1 / 4) ∧ Y - 1 / 4 ≤ la r α c t g ∧ la r α c t g ≤ Y + 1 / 4) := by
  have le0 := P.le₀; have p1 := P.h1; have p2 := P.h2; have p3 := P.h3
  have F := P.field
  have D := F.duo
  obtain ⟨X, k₀, U⟩ := under F (show s ≤ u by omega) P.h3 P.last
  obtain rfl := P.same_level U
  induction t, h1 using Nat.le_induction with
  | base => exact .inl fun x x1 x2 => by omega
  | succ t h1 ih =>
    have ih := ih (by omega) fun k k1 k2 => hc k k1 (by omega)
    have hgt := P.fo (show s ≤ u by omega) (by omega) (show s ≤ t by omega) (by omega) hg
    by_cases hM : Moves r α c t g
    · right
      have L : LastSignal r α c t g := ⟨hgt, hM, hc t h1 (Nat.lt_succ_self t)⟩
      obtain ⟨X', k', U'⟩ := under F (show s ≤ t by omega) (by omega) L
      have O : OnlyLast r α c u t := fun x q x1 x2 hq hM' => ⟨hq, hM', hc x x1 (by omega)⟩
      obtain rfl := one_level F P.held P.e₀ (show m₀ ≤ u by omega) h1 (by omega) O P.last L U U'
      have e1 : lv r α c (t + 1) g = lv r α c t g := by unfold lv; rw [(D.look hM.1).2.1]
      have : |lv r α c t g - X| ≤ 1 / 4 ∧ |la r α c (t + 1) g - X| ≤ 1 / 4 := by
        rcases ih with ih | ih
        · exact P.reader_near h1 (by omega) L U' ih
        · by_cases hk : k' = rk (palette w.1.col) (w.1.col g)
          · exact U'.is_own hk
          · have := (U'.foreign hk).far
            have h4 : |lv r α c t g - X| ≤ 1 / 4 := abs_le.2 ⟨by linarith [ih.1.1], by linarith [ih.1.2]⟩
            linarith
      have c1 := abs_le.1 this.1
      have c2 := abs_le.1 this.2
      rw [e1]
      exact ⟨⟨by linarith [c1.1], by linarith [c1.2]⟩, by linarith [c2.1], by linarith [c2.2]⟩
    · rcases ih with ih | ih
      · left
        intro x x1 x2
        rcases (Nat.lt_succ_iff.1 x2).eq_or_lt with rfl | x2
        · exact hM
        · exact ih x x1 x2
      · exact .inr (box_step D ih fun h => absurd h hM)

/-- **No leader leaves its column after the last signal.** -/
theorem no_leave {k₁ x₀ : ℕ} {β Z : ℝ} {p : Fin w.1.n} (h1 : u ≤ k₁) (h2 : k₁ < T)
    (hc : ∀ k, u ≤ k → k ≤ k₁ → ∀ β p, Leads (plc r α c k) β p → (plc r α c k p).1 = β) (hp : Leads (plc r α c x₀) β p)
    (x1 : v < x₀) (x2 : x₀ < k₁) (hx : r.Looks x₀ p) (hcol : (plc r α c x₀ p).1 = β)
    (S : Serve w.1.col (plc r α c x₀) (plc r α c x₀) Z) (hg : Foll w.1.n (plc r α c x₀ g).1) (ho : Own β (plc r α c x₀ g).1)
    (hZ : (plc r α c x₀ g).2 = Z) : False := by
  have le0 := P.le₀; have p1 := P.h1; have p2 := P.h2; have p3 := P.h3
  have F := P.field
  have D := F.duo
  have hk := F.team (show s ≤ x₀ by omega) (by omega)
  have r1 := below_ge w.1.col g
  have g0 : lv r α c x₀ g = Z + below w.1.col g := by unfold lv; rw [hZ]
  rcases Nat.lt_or_ge x₀ u with h | h
  · -- a Look between the signal and the last signal
    have hh := P.highs x₀ x1.le h.le
    have a1 := P.no_low x1 h.le S hh.1 hh.2
    have a2 := (P.unmoved x1 (by omega) hg (fun x y1 y2 => P.quiet x g y1 (by omega) (P.fo (show s ≤ x₀ by omega) (by omega) (by omega) (by omega) hg))
      fun β' q hq ho' => by
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcol
        · exact (one_half F (show s ≤ x₀ by omega) (by omega) hg ho ho').elim
        · exact (one_half F (show s ≤ x₀ by omega) (by omega) hg ho' ho).elim
        · exact hcol).2
    linarith
  -- a Look after the last signal
  have cols := hc x₀ h x2.le
  have all : ∀ q, Foll w.1.n (plc r α c x₀ q).1 → (Y - 1 / 2 ≤ lv r α c x₀ q ∧ lv r α c x₀ q ≤ Y + 3 / 4) ∧
      ((∀ x, u ≤ x → x < x₀ → ¬ Moves r α c x q) ∨ (Y - 1 / 4 ≤ lv r α c x₀ q ∧ lv r α c x₀ q ≤ Y + 1 / 4)) := by
    intro q hq
    have hqu := P.fo (show s ≤ x₀ by omega) (by omega) (show s ≤ u by omega) (by omega) hq
    rcases P.after h (by omega) (fun k k1 k2 => hc k k1 (by omega)) hqu with A | A
    · refine ⟨P.unmoved x1 (by omega) hq (fun x y1 y2 => ?_) fun β p hp _ => cols β p hp, .inl A⟩
      rcases Nat.lt_or_ge x u with h' | h'
      · exact P.quiet x q y1 h' (P.fo (show s ≤ x₀ by omega) (by omega) (by omega) (by omega) hq)
      · exact A x h' y2
    · exact ⟨⟨by linarith [A.1.1], by linarith [A.1.2]⟩, .inr A.1⟩
  have hZ1 : Z ≤ Y - 3 / 4 := by linarith [(all g hg).1.2]
  have on : ∀ q, Foll w.1.n (plc r α c x₀ q).1 → lv r α c x₀ q = Z + below w.1.col q := fun q hq => by
    rcases serve_foll S hq with h | h | ⟨β, p, h4, h5, h6⟩
    · exact h
    · linarith [(all q hq).1.1]
    · exact absurd (cols β p h4) (by rw [h6]; exact point_off hk h4.1 hq h5)
  have xu : x₀ ≠ u := fun e' => by
    rw [e'] at hx hp
    exact (F.team (show s ≤ u by omega) (by omega)).not_foll hp (looks_same hx P.last.2.1.1 ▸ P.last.1)
  have hj := P.fo (show s ≤ u by omega) (by omega) (show s ≤ x₀ by omega) (by omega) P.last.1
  have nj := (all j hj).2.resolve_left fun h' => h' u le_rfl (by omega) P.last.2.1
  have oj := on j hj
  have same : ∀ q, Foll w.1.n (plc r α c x₀ q).1 → w.1.col q = w.1.col j := fun q hq => by
    have aq := all q hq
    have oq := on q hq
    by_contra hne
    have hd : 1 ≤ |below w.1.col q - below w.1.col j| := not_lt.1 fun h => hne (same_col h)
    have rj := below_ge w.1.col j
    rcases le_abs.1 hd with hd | hd
    · -- then `q` is exactly where a foreign rank would put it
      rcases aq.2 with N | N
      · refine P.no_foreign (P.fo (show s ≤ x₀ by omega) (by omega) (by omega) (by omega) hq) h (by omega) (cols b' l' (D.lead' x₀)) N ?_ ?_
        · exact le_trans (by linarith [nj.1]) (le_abs_self _)
        · linarith [aq.1.2]
      · linarith [nj.1, N.2]
    · linarith [nj.2, aq.1.1]
  obtain ⟨q, q', q1, q2, q3⟩ := S.two
  exact q3 ((same q q1).trans (same q' q2).symm)

/-- **After a signal and a last signal both leaders are on their base columns for the rest of the stretch.** -/
theorem stays : ∀ k, u ≤ k → k ≤ T → ∀ β p, Leads (plc r α c k) β p → (plc r α c k p).1 = β := by
  have le0 := P.le₀; have p1 := P.h1; have p2 := P.h2; have p3 := P.h3
  have F := P.field
  have D := F.duo
  intro k k1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro k2 β p hp
    rcases k1.eq_or_lt with rfl | k1
    · exact P.last.2.2 β p hp
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hc : ∀ x, u ≤ x → x ≤ k → ∀ β p, Leads (plc r α c x) β p → (plc r α c x p).1 = β := fun x x1 x2 => ih x (by omega) x1 (by omega)
    by_contra n1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨x₀, Z, x1, x2, x3, st, S, g, g1, g2, g3⟩ :=
        SevenStillSignals.leaves F P.e₁ le0.1 (show m₁ ≤ k by omega) (by omega) (hc k (by omega) le_rfl _ _ (D.lead k)) n1
      rcases Nat.lt_or_ge v x₀ with h | h
      · exact P.no_leave (by omega) (by omega) hc (D.lead x₀) h x2 x3 (by rw [st x₀ le_rfl x2.le]) S g1 g2 g3
      · exact gives_off F (show s ≤ v by omega) (by omega) P.gives (by rw [st v h (by omega)])
    · obtain ⟨x₀, Z, x1, x2, x3, st, S, g, g1, g2, g3⟩ :=
        SevenStillSignals.leaves F.symm P.e₁ le0.1 (show m₁ ≤ k by omega) (by omega) (hc k (by omega) le_rfl _ _ (D.lead' k)) n1
      rcases Nat.lt_or_ge v x₀ with h | h
      · exact P.no_leave (by omega) (by omega) hc (D.lead' x₀) h x2 x3 (by rw [st x₀ le_rfl x2.le]) S g1 g2 g3
      · exact P.no_old x1 h x3 (fun x a1 a2 => st x a1 (by omega)) S g1 g2 g3

end Chain

/-! ## Signals do not return -/

/-- **After a signal and a last signal there is no signal any more**: from two epochs after `s` on, in a stretch with held signals. -/
theorem no_return (F : Field r α c e b b' l l' s T) (H : AllHeld r α c s T) (E₀ : r.Epoch s m₀) (E₁ : r.Epoch m₀ m₁) {v₀ : ℕ} (h1 : m₁ ≤ v₀)
    (hf : Foll w.1.n (plc r α c v₀ f).1) (hM : Moves r α c v₀ f) (hno : ¬ LastSignal r α c v₀ f) (h2 : v₀ < t) (L : LastSignal r α c t g)
    (h3 : t ≤ k) (h4 : k ≤ T) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c k) β p) : (plc r α c k p).1 = β := by
  have s0 := E₀.1
  have s1 := E₁.1
  have hex : ∃ x, v₀ < x ∧ ∃ q, LastSignal r α c x q := ⟨t, h2, g, L⟩
  obtain ⟨u, ⟨u1, j, Lu⟩, um⟩ : ∃ x, (v₀ < x ∧ ∃ q, LastSignal r α c x q) ∧ ∀ y, y < x → ¬ (v₀ < y ∧ ∃ q, LastSignal r α c y q) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun y hy => Nat.find_min hex hy⟩
  have ut : u ≤ t := by by_contra h; exact um t (by omega) ⟨h2, g, L⟩
  obtain ⟨v, v1, v2, ⟨q, q1, q2, q3⟩, v3⟩ := SevenLastThenSignal.last_such (P := fun x => ∃ q, Foll w.1.n (plc r α c x q).1 ∧ Moves r α c x q ∧
    ¬ LastSignal r α c x q) (u₀ := v₀) (k := u) ⟨v₀, le_rfl, u1, f, hf, hM, hno⟩
  have quiet : ∀ k g, v < k → k < u → Foll w.1.n (plc r α c k g).1 → ¬ Moves r α c k g := fun x y x1 x2 x3 x4 => by
    by_cases hL : LastSignal r α c x y
    · exact um x x2 ⟨by omega, y, hL⟩
    · exact v3 x x1 x2 ⟨y, x3, x4, hL⟩
  rcases half_or F (t := v) (plc r α c v q).1 with ho | ho
  · obtain ⟨Y, G, K⟩ := signal_of F H (show s ≤ v by omega) (by omega) q1 ho q2 q3
    exact Chain.stays ⟨F, H, E₀, E₁, by omega, v2, by omega, G, K, Lu, quiet⟩ k (by omega) h4 β p hp
  · obtain ⟨Y, G, K⟩ := signal_of F.symm H (show s ≤ v by omega) (by omega) q1 ho q2 q3
    exact Chain.stays ⟨F.symm, H, E₀, E₁, by omega, v2, by omega, G, K, Lu, quiet⟩ k (by omega) h4 β p hp

/-- **After `68` epochs with held signals no signal follows a last signal**: from a last signal on, both leaders are on their base columns. -/
theorem still_from (F : Field r α c e b b' l l' s T) (H : AllHeld r α c s T) (E : r.EpochsBetween 68 s m₁) (h1 : m₁ ≤ t)
    (L : LastSignal r α c t g) (h2 : t ≤ k) (h3 : k < T) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c k) β p) : (plc r α c k p).1 = β := by
  obtain ⟨a, E₀, E⟩ := Sys.split_epoch E
  obtain ⟨a₁, E₁, E⟩ := Sys.split_epoch E.1
  have s0 := E₀.1
  have s1 := E₁.1
  have s2 := epochs_le E.1
  by_cases hex : ∃ v q, a₁ ≤ v ∧ v < m₁ ∧ Foll w.1.n (plc r α c v q).1 ∧ Moves r α c v q ∧ ¬ LastSignal r α c v q
  · obtain ⟨v, q, v1, v2, q1, q2, q3⟩ := hex
    exact no_return F H E₀ E₁ v1 q1 q2 q3 (by omega) L h2 h3.le hp
  · refine SevenLateStill.never_again (F.mono (show s ≤ a₁ by omega) le_rfl) (H.mono (by omega) le_rfl) E.1 (fun x q x1 x2 x3 x4 => ?_) h1 h2 h3 L hp
    by_contra hno
    exact hex ⟨x, q, x1, x2, x3, x4, hno⟩

/-! ## Runs from a frame -/

/-- **`LateHeld` gives `LateStill`**, even `n ≥ 8`, any number of colours. -/
theorem lateStill_of_held (hH : SevenHeldSignals.LateHeld) : SevenHeldService.LateStill := by
  obtain ⟨C, hH⟩ := hH
  refine ⟨C + 68, fun δ hδ w hn ho h2 r hr α c hF s m T hE hm hyp t t' g f h1 h3 h4 L _ _ β p hp => ?_⟩
  obtain ⟨a, E₁, E₂⟩ := epochs_add C hE
  have x1 := epochs_le E₁
  have x2 := epochs_le E₂
  obtain ⟨e, b, b', l, l', F⟩ := SevenHeldSignals.field_of hδ hr hn ho h2 hF hyp.1 hyp.2
  have H : AllHeld r α c a T := hH δ hδ w hn ho h2 r hr α c hF s a T E₁ (by omega) hyp
  exact still_from (F.mono x1 le_rfl) H E₂ h1 L h3 h4 hp

/-- **`LateGap` under `LateHeld`**: signals and last signals do not alternate for ever. -/
theorem lateGap_of_held (hH : SevenHeldSignals.LateHeld) : SevenLateStill.LateGap := SevenLateStill.gap_of_lateStill (lateStill_of_held hH)

/-- Under `LateHeld` a foreign rank is not read late. -/
theorem lateOwn_of_held (hH : SevenHeldSignals.LateHeld) : SevenStillSignals.LateOwn :=
  (SevenForeignChain.lateStill_iff_own hH).1 (lateStill_of_held hH)

/-- **Under `LateRight` the open statements `LateHeld` and `LateStill` say the same.** -/
theorem lateHeld_iff_still (hR : SevenLateSignals.LateRight) : SevenHeldSignals.LateHeld ↔ SevenHeldService.LateStill :=
  ⟨lateStill_of_held, SevenHeldService.lateHeld_of_still hR⟩

/-- **`LateHeld` alone ends the stretches of the seventh revision**, even `n ≥ 8`: a stretch in which every leader looks, sees and is not outside gets
to a time that is `Over`, within a number of epochs that depends on `δ` and the start. -/
theorem over_of_held (hH : SevenHeldSignals.LateHeld) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) → ∃ u ≤ T, Over r α c u :=
  SevenHeldService.over_of_held hH (lateStill_of_held hH)

end SevenLateGap

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
