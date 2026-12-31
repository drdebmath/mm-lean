module

public import MobilityMatters.Survey.Separation.Async.SevenEarlySignals
public import MobilityMatters.Survey.Separation.Async.SevenOwnRank

@[expose] public section

/-!
# Seventh revision for `separation/async`: a wrong signal after a last signal of the same half.  Even `n ≥ 8`

Hub task 7273, which continues 7263.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The
program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says
that the paper is right or wrong.  The paper has no statement of this form; all statements below are ours.  No survey row is booked.

**Item (1) of the task is proved, for any number of colours** (`shape_of`, `right_or_lifted`): what the first wrong signal of a half looks like,
who was lifted, and what the leader read before.  **Items (2) and (3) are NEITHER PROVED NOR REFUTED**: that it does not occur late is shown
only under open statements, and no run with it was found for `n ≥ 8`.

| source | Lean (`SevenSameHalf.`) | status |
|---|---|---|
| ours: the leg of a leader between two *Looks* | `ray_of`, `Ray.column` | PROVED (CONDITIONAL: `Field`) |
| ours, item (1): under a wrong reading all other followers of the half were lifted; or the called one was | `clear_of`, `shape_of` | PROVED (CONDITIONAL: `Field`, `AllHeld` before the signal, one epoch) |
| ours, item (1): a signal is right, or its leg has a `Shape` | `right_or_shape` | PROVED (CONDITIONAL: `Field`, `AllHeld` before the signal, one epoch) |
| ours: at least two others are lifted | `Lifted.two` | PROVED (CONDITIONAL: `Field`) |
| ours: a `Shape` contains an `Overlap` | `Shape.overlap` | PROVED (CONDITIONAL: `Field`) |
| ours: a `Shape` needs a foreign rank | `Shape.foreign` | PROVED (CONDITIONAL: `Field`, `AllHeld`; four epochs) |
| ours, item (1) in a run from a frame | `right_or_lifted` | PROVED (CONDITIONAL: `Seen`, `Inside`; five epochs) |
| ours: a wrong signal needs an earlier wrong one or a foreign rank | `right_or_foreign` | PROVED (CONDITIONAL: `Seen`, `Inside`; seven epochs); the disjunction is what is left open |
| ours: seven epochs of right signals stay right | `stays_right` | PROVED (CONDITIONAL: `Seen`, `Inside`, no `Foreign` in the stretch) |
| ours: every long stretch has seven epochs of right signals | `SomeRight` | **OPEN**, STATED ONLY |
| ours, items (2) and (3): `LateRight` | `lateRight_of` | PROVED (CONDITIONAL: `LateOwn`, `SomeRight`, both open) |
| ours: `LateRight` contains `SomeRight` | `someRight_of` | PROVED (an implication between open statements) |
| ours: `LateRight ↔ SomeRight` | `lateRight_iff` | PROVED (CONDITIONAL: `LateOwn`, open) |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no
homecoming, every view of a leader a service or a final phase; `field_of` gives it from `Seen` (`SevenStartEnds.lean`) and `Inside`
(`SevenSeen.lean`) on the stretch, in an admitted run whose start has the frame `(α, c)`, with two colours or more.  That these two hold
late is not proved here.  `AllHeld` (`SevenHeldService.lean`): every signal is right and held.  `AllRight` (`SevenOwnRank.lean`): every
signal is right.  `Foreign`, `LetGo` (`SevenEarlySignals.lean`): some last signal was read under a rank that is not the reader's own; some signal
was not right or was let go.  `LateRight` (`SevenLateSignals.lean`) and `LateOwn` (`SevenStillSignals.lean`) are open.

## Why

Let `l` be the leader of the half, `a` its last *Look* before the signal, `X` what it read there, `Y` what the follower `f` reads.

1. **The leg** (`ray_of`).  `l` stays on the ray to a signal point under `X`, at the fraction `σ` at first and `σ'` at last.  A signal point under
   `Y` on this ray gives `X ≤ Y ≤ X + 1/3`.
2. **Nobody was called at `a`** (`clear_of`).  A follower on its way from a right, held signal keeps `l` at its signal point, and then `Y = X`
   and `l` is not about to leave.
3. **Who is lifted** (`shape_of`).  What `l` saw at `a` puts every follower on `X` or on its row under `X`; what `f` sees puts every other one on `Y`
   or on its row under `Y`.  With `X < Y` the exact heights leave one way: each other follower rose by exactly `Y - X`, or obeyed a last signal
   during the leg.  A rise that nobody asked for since `a` comes from a last signal before `a`.  With `Y = X` only `f` itself can be off.
4. **It is an `Overlap`** (`Shape.overlap`): a rise from a last signal while `l` is on its leg.  By `SevenEarlySignals.overlap_needs` this needs an
   event of the last four epochs: a signal let go, or a foreign rank.
5. **Right signals are held under own ranks** (`held_of`, from `SevenLateClear.Late.held`), so seven epochs of right signals repeat for ever
   (`stays_right`).

**What this is worth.**  Given `LateOwn`, `LateRight` no longer has to be shown from some time on: one window of seven epochs in every long stretch
is enough.  It is a reduction between open statements, not a proof of `LateRight`.

## What is left (a flat list)

1. `LateOwn`: no foreign rank is read late.
2. `SomeRight`: every long stretch has seven epochs with right signals only.
3. For item (2) of the task with no open statement: exclude `Foreign` in `Shape.foreign`, or find a run from a frame with a `Shape`.

## Search: evidence, not a proof

Run before the proof: the exact program of task 7271 (integer vectors, no tolerance) with a count of signals read under another level than the
last view of the leader, and of the followers lifted since.  About 10 CPU-minutes.

* **Idle starts**, which a run has at time 0, `(n, colours) = (8, 2), (10, 2), (8, 3)`: 431212 signals, no other reading, no foreign rank, no signal
  let go, and no leg given while a rise was pending in the half.  So the shape was **not** met from starts that a run has.
* **Planted old targets**, the same sizes, first epoch only: 4899 legs with two or more planted rises in the half, no other reading; 29832
  foreign ranks.  A run need not reach these states, and they say nothing about late times.
* **`n = 6`, planted, first epoch**: eight other readings, one of them with all signals before right and held and all others of the half lifted.
* Control: the homecoming of task 7160 is found for `n = 6` (151 times) and `n = 8` (199 times).  **Limits**: random, not exhaustive.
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

namespace SevenSameHalf

open SevenSpan (plc tgt)
open SevenNoSink (looks_same Moves)
open SevenSeenService
open SevenLateSignals (last_look gate_both half_three obeyed_of LeadReads RightSignal Reads LateRight)
open SevenHeldSignals (Field Gives HeldUntil field_of sigA_ne)
open SevenHeldService (AllHeld OnSignal way_on still foll_at abs_at tgt_col signal_of at_point_of one_pending rest_or look_view point_off)
open SevenLiftedSignals (Overlap)
open SevenApartTwo (Old drift one_way)
open SevenLateClear (OwnRank mix_on Late)
open SevenOwnRank (AllRight)
open SevenStillSignals (LateOwn)
open SevenEarlySignals (LetGo Foreign letGo_iff overlap_needs)

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-! ## The leg of a leader between two *Looks* -/

/-- **The leg of `l` from its *Look* at the time `a` until `t`**, counted from the base `b` and in the numbers of the half at the time
`a`: the leader read `X`; from the fraction `σ` of the ray to the signal point of `g₀` under `X` it goes to the fraction `σ'`, and at
the time `t` it is off its base column.  `seen` and `back` are what it saw.  Nothing is asked of the followers after the time `a`. -/
structure Ray (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (a t : ℕ) (X : ℝ) (g₀ : Fin w.1.n)
    (σ σ' : ℝ) : Prop where
  mem : g₀ ∈ halfOf (plc r α c a) b
  s0 : 0 ≤ σ
  s1 : σ ≤ 1
  t0 : 0 ≤ σ'
  t1 : σ' ≤ 1
  start : On (sigA w.1.col (plc r α c a) b g₀) (sigD w.1.col (plc r α c a) b g₀) X σ ((plc r α c a l).1 - b) (plc r α c a l).2
  goal : ∀ k, a < k → k ≤ t →
    On (sigA w.1.col (plc r α c a) b g₀) (sigD w.1.col (plc r α c a) b g₀) X σ' ((tgt r α c k l).1 - b) (tgt r α c k l).2
  way : ∀ k, a ≤ k → k ≤ t → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧
    On (sigA w.1.col (plc r α c a) b g₀) (sigD w.1.col (plc r α c a) b g₀) X (σ + β * (σ' - σ)) ((plc r α c k l).1 - b) (plc r α c k l).2
  seen : ∀ g ∈ halfOf (plc r α c a) b, Seen1 (sigA w.1.col (plc r α c a) b g) (sigD w.1.col (plc r α c a) b g) (below w.1.col g) X
    (plc r α c a g).2 ((plc r α c a l).1 - b) (plc r α c a l).2
  back : σ' < σ → (plc r α c a g₀).2 = X - below w.1.col g₀
  off : (plc r α c t l).1 ≠ b

/-- **Every leg is a `Ray`**: `a` is the last *Look* of `l` before the time `t`, and `l` is off its base column at the time `t`. -/
theorem ray_of (F : Field r α c e b b' l l' s T) {a t : ℕ} (h1 : s ≤ a) (h2 : a < t) (h3 : t ≤ T) (hl : r.Looks a l)
    (nl : ∀ k, a < k → k < t → ¬ r.Looks k l) (off : (plc r α c t l).1 ≠ b) :
    ∃ X g₀ σ σ', LeadReads w.1.col (plc r α c a) l X ∧ Ray r α c b l a t X g₀ σ σ' := by
  have D := F.duo
  have x2 := (D.look hl).2.1
  have on : ∀ k, a < k → k ≤ t → tgt r α c k l = tgt r α c (a + 1) l ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧
      plc r α c k l = partWay (plc r α c a l) (tgt r α c (a + 1) l) β := fun k k1 k2 => by
    have := way_on D (i := l) (show a + 1 ≤ k from k1) fun i c1 c2 => nl i (by omega) (by omega)
    rwa [x2] at this
  rcases look_view F h1 (by omega) hl with ⟨X, hX, V1, g₀, hg, σ, σ', s0, s1, t0, t1, o1, o2, -, back, -⟩ | ⟨k1, k2⟩
  · refine ⟨X, g₀, σ, σ', hX, hg, s0, s1, t0, t1, o1, fun k k1 k2 => by rw [(on k k1 k2).1]; exact o2, fun k k1 k2 => ?_, V1,
      back, off⟩
    rcases k1.eq_or_lt with rfl | k1
    · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul, add_zero]; exact o1⟩
    · obtain ⟨-, β, b0, b1, h⟩ := on k k1 k2
      exact ⟨β, b0, b1, by rw [h]; exact mix_on o1 o2⟩
  · obtain ⟨-, β, -, -, h⟩ := on t h2 le_rfl
    exact absurd (by rw [h]; unfold partWay; simp only; linear_combination (1 - β) * k1 + β * k2) off

/-- While the leader of a leg is on its base column it is at `(b, X)`, it began there, and its target is off the column. -/
theorem Ray.column (F : Field r α c e b b' l l' s T) {a t : ℕ} (h1 : s ≤ a) (h3 : t ≤ T) {X σ σ' : ℝ} {g₀ : Fin w.1.n}
    (R : Ray r α c b l a t X g₀ σ σ') (nl : ∀ k, a < k → k < t → ¬ r.Looks k l) {u : ℕ} (u1 : a < u) (u2 : u < t)
    (hu : (plc r α c u l).1 = b) : plc r α c u l = (b, X) ∧ (tgt r α c u l).1 ≠ b ∧ σ = 0 := by
  have D := F.duo
  obtain ⟨m1, m2⟩ := mem_half.1 R.mem
  have hA := sigA_ne (col := w.1.col) (F.team h1 (by omega)) (D.lead a).1 m1 m2
  have ht : (tgt r α c u l).1 ≠ b := fun h => by
    obtain ⟨-, β, -, -, e2⟩ := way_on D (i := l) u2.le fun i c1 c2 => nl i (by omega) c2
    exact R.off (by rw [e2]; unfold partWay; simp only; rw [hu, h]; ring)
  obtain ⟨β, b0, b1, o1, o2⟩ := R.way u u1.le u2.le
  have g := (R.goal u u1 u2.le).1
  have z : σ + β * (σ' - σ) = 0 := by
    rw [hu, sub_self] at o1
    exact (mul_eq_zero.1 o1.symm).resolve_right hA
  have s0 := R.s0
  have t0 := R.t0
  have z' : (1 - β) * σ + β * σ' = 0 := by linear_combination z
  have p1 := mul_nonneg (sub_nonneg.2 b1) s0
  have p2 := mul_nonneg b0 t0
  refine ⟨Prod.ext hu (by rw [o2, z]; ring), ht, ?_⟩
  rcases mul_eq_zero.1 (show (1 - β) * σ = 0 by linarith) with h | h
  · exfalso
    have : σ' = 0 := by
      have : β = 1 := by linarith
      subst this; linarith
    rw [this, zero_mul] at g
    exact ht (by linarith)
  · exact h

/-! ## Who is lifted -/

/-- **The last move of `g` before the time `t` came from a last signal** that it obeyed before the time `a`. -/
def LastMove (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s a t : ℕ) (g : Fin w.1.n) : Prop :=
  ∃ v, s ≤ v ∧ v < a ∧ LastSignal r α c v g ∧ ∀ k, v < k → k < t → ¬ Moves r α c k g

/-- **A signal under a wrong reading, and who was lifted**: at its last *Look*, at the time `a`, the leader `l` of the half of `f` read
`X`; at the time `t` the follower `f` reads `Y`.  Then `X < Y ≤ X + 1/3`; no follower of the half was on its way from a signal at the time `a`;
and **every other follower** `g` of the half obeyed a last signal in between, while `l` stood at `(b, X)` with its target off the
base column, or it was lifted by exactly `Y - X`, from `X` to `Y` or from its row to its row, by a last signal obeyed before `a`. -/
structure Lifted (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l f : Fin w.1.n) (s a t : ℕ) (X Y : ℝ) : Prop where
  lt : X < Y
  le : Y ≤ X + 1 / 3
  clear : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → ¬ OnSignal r α c s a g
  other : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → g ≠ f →
    (∃ u, a < u ∧ u < t ∧ LastSignal r α c u g ∧ plc r α c u l = (b, X) ∧ (tgt r α c u l).1 ≠ b) ∨
    ((plc r α c t g).2 = (plc r α c a g).2 + (Y - X) ∧ ((plc r α c a g).2 = X ∨ (plc r α c a g).2 = rowOf w.1.col X g) ∧
      LastMove r α c s a t g)

/-- **A signal that the leader is about to take back**: at the signal point of `f` under `X` the leader `l` saw `f` exactly on its row
and turned home, but `f` itself was on its way up from a last signal, by `1/2` at most, and at the time `t` it is above its row. -/
structure Raised (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l f : Fin w.1.n) (s a t : ℕ) (X : ℝ) : Prop where
  point : plc r α c a l = signalFor w.1.col (plc r α c a) b X f
  row : (plc r α c a f).2 = rowOf w.1.col X f
  up : rowOf w.1.col X f < (plc r α c t f).2
  half : (plc r α c t f).2 ≤ rowOf w.1.col X f + 1 / 2
  last : LastMove r α c s a t f

/-- **No follower of the half is on its way from a signal** when the leader takes the look before a signal that is read wrongly
(`Y ≠ X`) or that the leader is about to take back (`σ' < 1`). -/
theorem clear_of (F : Field r α c e b b' l l' s T) {a t : ℕ} (h1 : s ≤ a) (h2 : a < t) (h3 : t ≤ T) (H : AllHeld r α c s t)
    {m : ℕ} (E : r.Epoch s m) (hm : m ≤ a) (hl : r.Looks a l) (nl : ∀ k, a < k → k < t → ¬ r.Looks k l) {X σ σ' : ℝ} {g₀ : Fin w.1.n}
    (R : Ray r α c b l a t X g₀ σ σ')
    (hno : ∀ k, a < k → k < t → ∀ g, Foll w.1.n (plc r α c k g).1 → Own b (plc r α c k g).1 → Moves r α c k g → LastSignal r α c k g)
    {f : Fin w.1.n} {Y y : ℝ} (O : Obeyed (halfOf (plc r α c a) b) (sigA w.1.col (plc r α c a) b) (sigD w.1.col (plc r α c a) b)
      (below w.1.col) (fun g => (plc r α c t g).2) f Y ((plc r α c t l).1 - b) (plc r α c t l).2 y) (hbad : Y ≠ X ∨ σ' < 1) :
    ∀ g ∈ halfOf (plc r α c a) b, ¬ OnSignal r α c s a g := by
  intro g hg P
  have F' := F.mono le_rfl h3
  have D := F.duo
  have hn := F.n8
  have ha := F'.team h1 h2.le
  have ht := F'.team (h1.trans h2.le) le_rfl
  have G := geo_of ha D.even (by omega) (D.lead a).1
  obtain ⟨g1, g2⟩ := mem_half.1 hg
  obtain ⟨u, u1, u2, hM, hnl, hnj, hp⟩ := id P
  have fu := foll_at F' h1 h2.le u1 (by omega) g1
  obtain ⟨Ξ, Gv, K⟩ := signal_of F' H u1 (by omega) fu (by rw [abs_at F' h1 h2.le u1 (by omega) g1]; exact g2) hM hnl
  -- until `a` the follower is on its way
  have way : ∀ j, u < j → j ≤ a → tgt r α c j g ≠ plc r α c j g := fun j j1 j2 h => by
    obtain ⟨q1, q2⟩ := still D j2 h fun i c1 c2 hM => hnj i (by omega) c2 hM.1
    exact hp (by rw [q2, q1])
  have pt : ∀ j, u < j → j ≤ a → plc r α c j l = signalFor w.1.col (plc r α c j) b Ξ g ∧ rowOf w.1.col Ξ g < (plc r α c j g).2 :=
    fun j j1 j2 => at_point_of F' Gv K u1 j1 (by omega) (fun i c1 c2 => hnj i c1 (by omega)) (way j j1 j2)
  obtain ⟨p1, p2⟩ := pt a u2 le_rfl
  -- so the leader does not leave the signal point before `t`
  have hold : ∀ k, u ≤ k → k ≤ t → plc r α c k l = signalFor w.1.col (plc r α c a) b Ξ g := fun k k1 k2 => by
    rw [(F'.team u1 (by omega)).same_signal ha fu]
    rcases K k k1 k2 with h | ⟨v, v1, v2, v3, v4⟩
    · exact h
    exfalso
    have hvu : v ≠ u := fun h => (F'.team u1 (by omega)).not_foll (D.lead u) (looks_same (h ▸ v3) Gv.look ▸ fu)
    have hva : v ≤ a := by
      by_contra h
      exact nl v (by omega) (by omega) v3
    exact absurd v4 (pt v (by omega) hva).2.ne'
  have oa : On (sigA w.1.col (plc r α c a) b g) (sigD w.1.col (plc r α c a) b g) Ξ 1 ((plc r α c a l).1 - b) (plc r α c a l).2 := by
    rw [on_iff, onWay_one]; exact p1
  have ot : On (sigA w.1.col (plc r α c a) b g) (sigD w.1.col (plc r α c a) b g) Ξ 1 ((plc r α c t l).1 - b) (plc r α c t l).2 := by
    rw [on_iff, onWay_one]; exact hold t (by omega) le_rfl
  obtain ⟨A, d, W, hd0, hAd, hA, hd, ho, hdec, -⟩ := O
  obtain rfl : Y = Ξ := G.at_point hg ot hd0 hAd hA hd
  obtain ⟨β, b0, b1, wt⟩ := R.way t h2.le le_rfl
  have z0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 R.t0, mul_nonneg (sub_nonneg.2 b1) R.s0]
  have z1 : σ + β * (σ' - σ) ≤ 1 := by
    nlinarith [mul_nonneg b0 (sub_nonneg.2 R.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 R.s1)]
  obtain ⟨c1, c2, c3⟩ := G.circle R.mem z0 z1 wt hd0 hAd hA hd
  have hrow : Y - below w.1.col g < (plc r α c a g).2 := p2
  by_cases hY : Y = X
  · -- the leader is about to leave, so it saw `g` on its row
    subst hY
    have hs := hbad.resolve_left fun h => h rfl
    have := (c3 rfl).1
    have h5 := mul_nonneg b0 (sub_nonneg.2 hs.le)
    have h6 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 R.s1)
    have hb : β = 0 := by
      rcases mul_eq_zero.1 (show β * (1 - σ') = 0 by nlinarith) with h | h
      · exact h
      · linarith
    have hσ : σ = 1 := by rw [hb] at this; linarith
    obtain ⟨-, rfl⟩ := G.ray hg R.mem one_pos R.s0 oa R.start
    rw [R.back (by rw [hσ]; exact hs)] at hrow
    exact lt_irrefl _ hrow
  -- a third follower would have gone up and down on one move
  have hXY : X < Y := lt_of_le_of_ne c1 (Ne.symm hY)
  have h3' := half_three ha D.even hn (D.lead a).1
  obtain ⟨q, hq, hqg, hqf⟩ : ∃ q ∈ halfOf (plc r α c a) b, q ≠ g ∧ q ≠ f := by
    obtain ⟨q, hq, h⟩ := Finset.exists_mem_ne (show 1 < ((halfOf (plc r α c a) b).erase g).card by
      rw [Finset.card_erase_of_mem hg]; omega) f
    exact ⟨q, (Finset.mem_erase.1 hq).2, (Finset.mem_erase.1 hq).1, h⟩
  obtain ⟨q1, q2⟩ := mem_half.1 hq
  have rq := G.row q hq
  have offp : ∀ k, u ≤ k → k ≤ t → (plc r α c k l).1 ≠ b := fun k k1 k2 h =>
    point_off ha (D.lead a).1 g1 g2 (by rw [← hold k k1 k2]; exact h)
  have nq : ∀ k, a ≤ k → k < t → ¬ Moves r α c k q := fun k k1 k2 hMk => by
    rcases k1.eq_or_lt with rfl | k1
    · exact ha.not_foll (D.lead a) (looks_same hMk.1 hl ▸ q1)
    · exact offp k (by omega) k2.le ((hno k k1 k2 q (foll_at F' h1 h2.le (by omega) k2.le q1)
        (by rw [abs_at F' h1 h2.le (by omega) k2.le q1]; exact q2) hMk).2.2 b l (D.lead k))
  have sa : (plc r α c a q).2 = X ∨ (plc r α c a q).2 = X - below w.1.col q := by
    rcases R.seen q hq with h | h | ⟨-, -, h⟩
    · exact .inl h
    · exact .inr h
    · exact absurd (G.at_point hq h (G.pos g hg) (G.norm g hg) (by rw [oa.1, one_mul]) (by rw [oa.2, one_mul])) hY
  have st : (plc r α c t q).2 = Y ∨ (plc r α c t q).2 = Y - below w.1.col q := ho q hq hqf
  have Oq : Old r α c s a q := (rest_or F' E hm q).imp_right fun h => h.resolve_left fun h' =>
    hqg (one_pending F' H h1 h2.le q1 q2 g1 g2 h' P)
  have hh := abs_le.1 (Old.half F' Oq h2.le le_rfl nq)
  have up : (plc r α c a q).2 < (plc r α c t q).2 := by
    rcases sa with h | h <;> rcases st with h' | h' <;> rw [h, h'] at hh ⊢ <;> linarith [hh.1, hh.2]
  rcases Oq with hr | ⟨v, v1, v2, hL, v4⟩
  · obtain ⟨⟨γ, -, -, h⟩, -⟩ := drift D h2.le nq
    rw [h, hr] at up; linarith
  have hvu : v < u := by
    rcases lt_trichotomy v u with h | h | h
    · exact h
    · subst h; exact absurd (looks_same hL.2.1.1 Gv.look) hqg
    · exact absurd (hL.2.2 b l (D.lead v)) (offp v h.le (by omega))
  have nq' : ∀ k, u ≤ k → k < t → ¬ Moves r α c k q := fun k k1 k2 hMk => by
    rcases Nat.lt_or_ge k a with h | h
    · exact v4 k (by omega) h hMk.1
    · exact nq k h k2 hMk
  have su : (plc r α c u q).2 = Y ∨ (plc r α c u q).2 = Y - below w.1.col q :=
    Gv.reads.half q (foll_at F' h1 h2.le u1 (by omega) q1) (by rw [abs_at F' h1 h2.le u1 (by omega) q1]; exact q2) hqg
  have hh' := abs_le.1 (Old.half F' (j := a) (.inr ⟨v, v1, hvu, hL, fun j j1 j2 => v4 j j1 (by omega)⟩ : Old r α c s u q) u2.le h2.le
    fun k k1 k2 => nq' k k1 (by omega))
  rcases one_way D u2.le h2.le nq' with ⟨h, -⟩ | ⟨h, h'⟩
  · rcases sa with k | k <;> rcases su with k' | k' <;> rw [k, k'] at h hh' <;> linarith [hh'.1, hh'.2]
  · linarith

/-- **The first signal of a leg that is read wrongly, or that the leader is about to take back**: `Lifted` or `Raised`.  Between the *Look*
of `l` at the time `a` and the time `t` the half obeys last signals only. -/
theorem shape_of (F : Field r α c e b b' l l' s T) {a t : ℕ} (h1 : s ≤ a) (h2 : a < t) (h3 : t ≤ T) (H : AllHeld r α c s t)
    {m : ℕ} (E : r.Epoch s m) (hm : m ≤ a) (hl : r.Looks a l) (nl : ∀ k, a < k → k < t → ¬ r.Looks k l) {X σ σ' : ℝ} {g₀ : Fin w.1.n}
    (R : Ray r α c b l a t X g₀ σ σ')
    (hno : ∀ k, a < k → k < t → ∀ g, Foll w.1.n (plc r α c k g).1 → Own b (plc r α c k g).1 → Moves r α c k g → LastSignal r α c k g)
    {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1) (hM : Moves r α c t f)
    {Y : ℝ} (O : Obeyed (halfOf (plc r α c a) b) (sigA w.1.col (plc r α c a) b) (sigD w.1.col (plc r α c a) b)
      (below w.1.col) (fun g => (plc r α c t g).2) f Y ((plc r α c t l).1 - b) (plc r α c t l).2 (tgt r α c (t + 1) f).2)
    (hbad : Y ≠ X ∨ σ' < 1) : Lifted r α c b l f s a t X Y ∨ (Y = X ∧ Raised r α c b l f s a t X) := by
  have F' := F.mono le_rfl h3
  have D := F.duo
  have hn := F.n8
  have ha := F'.team h1 h2.le
  have ht := F'.team (h1.trans h2.le) le_rfl
  have G := geo_of ha D.even (by omega) (D.lead a).1
  have clr := clear_of F h1 h2 h3 H E hm hl nl R hno O hbad
  obtain ⟨A, d, W, hd0, hAd, hA, hd, ho, hdec, -, z1, z2⟩ := O
  obtain ⟨β, b0, b1, wt⟩ := R.way t h2.le le_rfl
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 R.t0, mul_nonneg (sub_nonneg.2 b1) R.s0]
  have y1 : σ + β * (σ' - σ) ≤ 1 := by
    nlinarith [mul_nonneg b0 (sub_nonneg.2 R.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 R.s1)]
  obtain ⟨c1, c2, c3⟩ := G.circle R.mem y0 y1 wt hd0 hAd hA hd
  -- a follower of the half that obeys no last signal after `a` moves by `1/2` at most, and only on the way of an older last signal
  have old : ∀ g ∈ halfOf (plc r α c a) b, (∀ u, a < u → u < t → ¬ LastSignal r α c u g) →
      |(plc r α c t g).2 - (plc r α c a g).2| ≤ 1 / 2 ∧ ((plc r α c t g).2 ≠ (plc r α c a g).2 → LastMove r α c s a t g) := by
    intro g hg hL
    obtain ⟨g1, g2⟩ := mem_half.1 hg
    have ng : ∀ k, a ≤ k → k < t → ¬ Moves r α c k g := fun k k1 k2 hMk => by
      rcases k1.eq_or_lt with rfl | k1
      · exact ha.not_foll (D.lead a) (looks_same hMk.1 hl ▸ g1)
      · exact hL k k1 k2 (hno k k1 k2 g (foll_at F' h1 h2.le (by omega) k2.le g1)
          (by rw [abs_at F' h1 h2.le (by omega) k2.le g1]; exact g2) hMk)
    have Og : Old r α c s a g := (rest_or F' E hm g).imp_right fun h => h.resolve_left (clr g hg)
    refine ⟨Old.half F' Og h2.le le_rfl ng, fun hne => ?_⟩
    rcases Og with hr | ⟨v, v1, v2, hLv, v4⟩
    · obtain ⟨⟨γ, -, -, h⟩, -⟩ := drift D h2.le ng
      exact absurd (by rw [h, hr]; ring) hne
    · refine ⟨v, v1, v2, hLv, fun k k1 k2 hMk => ?_⟩
      rcases Nat.lt_or_ge k a with h | h
      · exact v4 k k1 h hMk.1
      · exact ng k h k2 hMk
  by_cases hY : Y = X
  · right
    refine ⟨hY, ?_⟩
    subst hY
    have hs := hbad.resolve_left fun h => h rfl
    obtain ⟨e1, e2, e3⟩ := c3 rfl
    have h5 := mul_nonneg b0 (sub_nonneg.2 hs.le)
    have h6 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 R.s1)
    have hb : β = 0 := by
      rcases mul_eq_zero.1 (show β * (1 - σ') = 0 by nlinarith) with h | h
      · exact h
      · linarith
    have hσ : σ = 1 := by rw [hb] at e1; linarith
    obtain ⟨rfl, hW⟩ := hdec g₀ R.mem e2 e3
    obtain ⟨g1, g2⟩ := mem_half.1 R.mem
    have row := R.back (by rw [hσ]; exact hs)
    have up : Y - below w.1.col g₀ < (plc r α c t g₀).2 := by
      rw [← hW]
      refine lt_of_le_of_ne (z1.trans z2) fun h => hM.2 (Prod.ext ?_ (le_antisymm z2 (h ▸ z1)))
      exact (tgt_col F' (t + 1) (h1.trans h2.le) le_rfl hf)
    obtain ⟨o1, o2⟩ := old g₀ R.mem fun u u1 u2 hL => by
      have := (R.column F h1 h3 nl u1 u2 (hL.2.2 b l (D.lead u))).2.2
      rw [hσ] at this
      exact one_ne_zero this
    have st := R.start
    rw [hσ, on_iff, onWay_one] at st
    exact ⟨st, row, up, by rw [row] at o1; rw [row_at]; linarith [(abs_le.1 o1).2], o2 (by rw [row]; exact up.ne')⟩
  · left
    have hXY : X < Y := lt_of_le_of_ne c1 (Ne.symm hY)
    refine ⟨hXY, c2, fun g g1 g2 => clr g ((same_half ha ht).2 ⟨g1, g2⟩), fun g g1 g2 hgf => ?_⟩
    have hg := (same_half ha ht).2 ⟨g1, g2⟩
    by_cases hL : ∃ u, a < u ∧ u < t ∧ LastSignal r α c u g
    · obtain ⟨u, u1, u2, hL⟩ := hL
      obtain ⟨q1, q2, -⟩ := R.column F h1 h3 nl u1 u2 (hL.2.2 b l (D.lead u))
      exact .inl ⟨u, u1, u2, hL, q1, q2⟩
    right
    push Not at hL
    obtain ⟨o1, o2⟩ := old g hg hL
    have rg := G.row g hg
    have o1 := abs_le.1 o1
    have sa : (plc r α c a g).2 = X ∨ (plc r α c a g).2 = X - below w.1.col g := by
      rcases R.seen g hg with h | h | ⟨h4, -, h⟩
      · exact .inl h
      · exact .inr h
      -- seen on its way: the leader stays at the signal point of `g`
      exfalso
      obtain ⟨rfl, rfl⟩ := G.ray hg R.mem one_pos R.s0 h R.start
      have hs : σ' = 1 := le_antisymm R.t1 (not_lt.1 fun hx => h4.ne' (R.back hx))
      rw [hs, sub_self, mul_zero, add_zero] at wt
      exact hY (G.at_point hg wt hd0 hAd hA hd)
    have st : (plc r α c t g).2 = Y ∨ (plc r α c t g).2 = Y - below w.1.col g := ho g hg hgf
    have lift : (plc r α c t g).2 = (plc r α c a g).2 + (Y - X) := by
      rcases sa with h | h <;> rcases st with h' | h' <;> rw [h, h'] at o1 ⊢ <;> first | (exfalso; linarith [o1.1, o1.2]) | ring
    exact ⟨lift, sa, o2 (by rw [lift]; intro h; linarith)⟩

/-- **What a leg looks like in which a signal is not right**, although all signals before it are right and held.  The leader `l` of the
half looks at the time `a`, not again before `t`, and reads `X`; the first signal of this leg that is read wrongly or that `l` is
about to take back goes to a follower `f₁` at a time `t₁` with `a < t₁ ≤ t`; and then it is `Lifted` or `Raised`. -/
def Shape (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (s a t : ℕ) : Prop :=
  r.Looks a l ∧ (∀ k, a < k → k < t → ¬ r.Looks k l) ∧ ∃ X, LeadReads w.1.col (plc r α c a) l X ∧ ∃ t₁ f₁ Y k, a < t₁ ∧ t₁ ≤ t ∧
    Foll w.1.n (plc r α c t₁ f₁).1 ∧ Own b (plc r α c t₁ f₁).1 ∧ Moves r α c t₁ f₁ ∧ (plc r α c t₁ l).1 ≠ b ∧
    Reads w.1.col (plc r α c t₁) b Y l f₁ k ∧
    (Lifted r α c b l f₁ s a t₁ X Y ∨ (Y = X ∧ Raised r α c b l f₁ s a t₁ X))

/-- A signal is given from off the base column. -/
theorem reads_off {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} (h : Team x col e) {β Ξ : ℝ} {q i : Fin n}
    {k : ℕ} (hi : Foll n (x i).1) (Rd : Reads col x β Ξ q i k) : (x q).1 ≠ β := fun h0 => by
  obtain ⟨σ, a, d, hσ, ha, -, -, -, hs⟩ := sig_form Rd.lead.1 (h.onCol hi) Rd.own hi Rd.k1 Rd.k2
  have h9 : (x q).1 = β + σ * a := congrArg Prod.fst (Rd.point.trans (hs Ξ))
  rcases hσ with rfl | rfl <;> linarith

/-- **If all signals before the time `t` are right and held, a signal at `t` is right, or its leg has a `Shape`**: even `n ≥ 8`, any
number of colours, one epoch after the start before the last *Look* of the leader. -/
theorem right_or_shape (F : Field r α c e b b' l l' s T) {m a t : ℕ} (E : r.Epoch s m) (hm : m ≤ a) (h2 : a < t) (h3 : t < T)
    (H : AllHeld r α c s t) (hl : r.Looks a l) (nl : ∀ k, a < k → k < t → ¬ r.Looks k l) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) : RightSignal r α c b l t f ∨ Shape r α c b l s a t := by
  have h1 : s ≤ a := E.1.trans hm
  have D := F.duo
  have hn := F.n8
  have ha := F.team h1 (by omega)
  have G := geo_of ha D.even (by omega) (D.lead a).1
  -- every signal of the leg, in the numbers of the half
  have sig : ∀ k g, a < k → k ≤ t → Foll w.1.n (plc r α c k g).1 → Own b (plc r α c k g).1 → Moves r α c k g →
      (∃ β p, Leads (plc r α c k) β p ∧ (plc r α c k p).1 ≠ β) → ∃ Y j, Reads w.1.col (plc r α c k) b Y l g j ∧
        row Y j ≤ (tgt r α c (k + 1) g).2 ∧
        Obeyed (halfOf (plc r α c a) b) (sigA w.1.col (plc r α c a) b) (sigD w.1.col (plc r α c a) b) (below w.1.col)
          (fun g => (plc r α c k g).2) g Y ((plc r α c k l).1 - b) (plc r α c k l).2 (tgt r α c (k + 1) g).2 := by
    intro k g k1 k2 hg hgo hMg hof
    have hk := F.team (show s ≤ k by omega) (show k ≤ T by omega)
    obtain ⟨q1, q2⟩ := F.quiet k (by omega) (by omega)
    obtain ⟨b₁, l₁, Y, j, Rd, r1, r2⟩ := gate_both hk (by omega) D.even q1 q2 hg (D.look hMg.1).2.2 hMg.2 hof
    obtain rfl := own_unique (D.lead k).1 Rd.lead.1 (hk.onCol hg) hgo Rd.own
    obtain rfl := hk.lead_one (D.lead k) Rd.lead
    exact ⟨Y, j, Rd, r1, obeyed_of ha hk hg Rd r1 r2⟩
  obtain ⟨Y, j, Rd, r1, O⟩ := sig t f h2 le_rfl hf ho hM hoff
  have ht := F.team (show s ≤ t by omega) h3.le
  obtain ⟨X, g₀, σ, σ', hX, R⟩ := ray_of F h1 h2 h3.le hl nl (reads_off ht hf Rd)
  -- the signal is read under `X`, and the leader stays
  by_cases hbad : Y = X ∧ σ' = 1
  · obtain ⟨rfl, hs⟩ := hbad
    left
    obtain ⟨A, d, W, hd0, hAd, hA, hd, -, hdec, -⟩ := O
    obtain ⟨β, b0, b1, wt⟩ := R.way t h2.le le_rfl
    have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 R.t0, mul_nonneg (sub_nonneg.2 b1) R.s0]
    have y1 : σ + β * (σ' - σ) ≤ 1 := by
      nlinarith [mul_nonneg b0 (sub_nonneg.2 R.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 R.s1)]
    obtain ⟨e1, e2, e3⟩ := (G.circle R.mem y0 y1 wt hd0 hAd hA hd).2.2 rfl
    obtain ⟨rfl, -⟩ := hdec g₀ R.mem e2 e3
    have f1 := (mem_half.1 R.mem).1
    rw [e1, on_iff, onWay_one, ← ha.same_signal ht f1] at wt
    have gt := R.goal t h2 le_rfl
    rw [hs, on_iff, onWay_one, ← ha.same_signal ht f1] at gt
    have hk : j = rk (palette w.1.col) (w.1.col g₀) := (ht.way_decode (Ξ := Y) (D.lead t).1 hf ho hf ho zero_le_one le_rfl Rd.k1 Rd.k2 (by
      rw [onWay_one, ← wt]; exact Rd.point)).2.2
    subst hk
    refine ⟨Y, a, h2, hl, nl, hX, Rd, r1, fun t' t1 hn' => ?_⟩
    obtain ⟨-, γ, -, -, h⟩ := way_on D (i := l) t1 hn'
    rw [h, wt, gt]
    exact SevenSeenInside.way_rest _ _
  right
  -- the first signal of the leg
  have hex : ∃ k, a < k ∧ k ≤ t ∧ ∃ g, Foll w.1.n (plc r α c k g).1 ∧ Own b (plc r α c k g).1 ∧ Moves r α c k g ∧
      ∃ β p, Leads (plc r α c k) β p ∧ (plc r α c k p).1 ≠ β := ⟨t, h2, le_rfl, f, hf, ho, hM, hoff⟩
  obtain ⟨t₁, e₁⟩ : ∃ t₁, t₁ = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨k1, k2, f₁, hf₁, ho₁, hM₁, hoff₁⟩ := e₁ ▸ Nat.find_spec hex
  have hno : ∀ k, a < k → k < t₁ → ∀ g, Foll w.1.n (plc r α c k g).1 → Own b (plc r α c k g).1 → Moves r α c k g →
      LastSignal r α c k g := fun k c1 c2 g hg hgo hMg => by
    refine ⟨hg, hMg, fun β p hp => ?_⟩
    by_contra h
    exact Nat.find_min hex (e₁ ▸ c2) ⟨c1, by omega, g, hg, hgo, hMg, β, p, hp, h⟩
  obtain ⟨Y₁, j₁, Rd₁, -, O₁⟩ := sig t₁ f₁ k1 k2 hf₁ ho₁ hM₁ hoff₁
  have ht₁ := F.team (show s ≤ t₁ by omega) (show t₁ ≤ T by omega)
  have off₁ := reads_off ht₁ hf₁ Rd₁
  have R₁ : Ray r α c b l a t₁ X g₀ σ σ' := ⟨R.mem, R.s0, R.s1, R.t0, R.t1, R.start, fun k c1 c2 => R.goal k c1 (by omega),
    fun k c1 c2 => R.way k c1 (by omega), R.seen, R.back, off₁⟩
  refine ⟨hl, nl, X, hX, t₁, f₁, Y₁, j₁, k1, k2, hf₁, ho₁, hM₁, off₁, Rd₁, ?_⟩
  refine shape_of F h1 k1 (by omega) (H.mono le_rfl k2) E hm hl (fun k c1 c2 => nl k c1 (by omega)) R₁ hno hf₁ hM₁ O₁ ?_
  -- if it is read under `X` and the leader stays, then so it is at the time `t`
  by_contra hc
  push Not at hc
  obtain ⟨rfl, hs⟩ := hc
  have hs : σ' = 1 := le_antisymm R.t1 hs
  refine hbad ⟨?_, hs⟩
  obtain ⟨A, d, W, hd0, hAd, hA, hd, -⟩ := O₁
  obtain ⟨β, b0, b1, wt⟩ := R.way t₁ k1.le k2
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 R.t0, mul_nonneg (sub_nonneg.2 b1) R.s0]
  have y1 : σ + β * (σ' - σ) ≤ 1 := by
    nlinarith [mul_nonneg b0 (sub_nonneg.2 R.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 R.s1)]
  have e1 := ((G.circle R.mem y0 y1 wt hd0 hAd hA hd).2.2 rfl).1
  rw [e1] at wt
  have gt := R.goal t₁ k1 k2
  rw [hs] at gt
  obtain ⟨-, γ, -, -, h⟩ := way_on D (i := l) k2 fun i c1 c2 => nl i (by omega) c2
  have := mix_on (β := γ) wt gt
  rw [← h, sub_self, mul_zero, add_zero] at this
  obtain ⟨A, d, W, hd0, hAd, hA, hd, -⟩ := O
  exact G.at_point R.mem this hd0 hAd hA hd

/-! ## What such a leg needs -/

/-- **At least two other followers of the half are lifted**, or obey a last signal during the leg, when a reading is wrong. -/
theorem Lifted.two (F : Field r α c e b b' l l' s T) {f : Fin w.1.n} {a t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {X Y : ℝ}
    (L : Lifted r α c b l f s a t X Y) : ∃ g g', g ≠ g' ∧ ∀ q, q = g ∨ q = g' → q ≠ f ∧ Foll w.1.n (plc r α c t q).1 ∧
      Own b (plc r α c t q).1 ∧ ((∃ u, a < u ∧ u < t ∧ LastSignal r α c u q) ∨ (plc r α c a q).2 < (plc r α c t q).2) := by
  have h3 := half_three (F.team h1 h2) F.duo.even F.n8 (F.duo.lead t).1
  have hc : 1 < ((halfOf (plc r α c t) b).erase f).card := by
    have := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b) (a := f)
    omega
  obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 hc
  have key : ∀ q ∈ (halfOf (plc r α c t) b).erase f, q ≠ f ∧ Foll w.1.n (plc r α c t q).1 ∧ Own b (plc r α c t q).1 ∧
      ((∃ u, a < u ∧ u < t ∧ LastSignal r α c u q) ∨ (plc r α c a q).2 < (plc r α c t q).2) := fun q hq => by
    obtain ⟨q0, hq⟩ := Finset.mem_erase.1 hq
    obtain ⟨q1, q2⟩ := mem_half.1 hq
    refine ⟨q0, q1, q2, (L.other q q1 q2 q0).imp (fun ⟨u, u1, u2, u3, _⟩ => ⟨u, u1, u2, u3⟩) fun ⟨h, _⟩ => ?_⟩
    rw [h]; linarith [L.lt]
  exact ⟨g, g', hne, fun q hq => by rcases hq with rfl | rfl; exacts [key _ hg, key _ hg']⟩

/-- A follower that gets higher during a leg without a new target makes an `Overlap`. -/
theorem overlap_of_rise (F : Field r α c e b b' l l' s T) {a t : ℕ} (h1 : s ≤ a) (h2 : a < t) (h3 : t ≤ T) (hl : r.Looks a l)
    (nl : ∀ k, a < k → k < t → ¬ r.Looks k l) (off : (plc r α c t l).1 ≠ b) {g : Fin w.1.n} (hg : Foll w.1.n (plc r α c t g).1)
    (ho : Own b (plc r α c t g).1) (M : LastMove r α c s a t g) (up : (plc r α c a g).2 < (plc r α c t g).2) :
    ∃ u, a < u ∧ u < t ∧ Overlap r α c b l u := by
  have D := F.duo
  have x2 := (D.look hl).2.1
  obtain ⟨v, v1, v2, -, hn⟩ := M
  have h4 : a + 1 < t := by
    by_contra h
    obtain rfl : t = a + 1 := by omega
    rw [x2] at up
    exact lt_irrefl _ up
  have f1 := foll_at F (show s ≤ t by omega) h3 (show s ≤ a + 1 by omega) (by omega) hg
  refine ⟨a + 1, Nat.lt_succ_self a, h4, D.lead _, ?_, g, f1, by rw [abs_at F (show s ≤ t by omega) h3 (by omega) (by omega) hg]; exact ho,
    .inl ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨-, β, -, -, h⟩ := way_on D (i := l) h4.le fun i c1 c2 => nl i (by omega) c2
    exact off (by rw [h]; unfold partWay; simp only; rw [hc.1, hc.2]; ring)
  · obtain ⟨⟨β, b0, -, h⟩, -⟩ := drift D h4.le fun k c1 c2 => hn k (by omega) c2
    by_contra hc
    have := mul_nonneg b0 (sub_nonneg.2 (not_lt.1 hc))
    rw [← x2] at up
    linarith

/-- **A leg with a `Shape` has an `Overlap`**: a last signal, or a rise from one, while the leader of the half is on the leg. -/
theorem Shape.overlap (F : Field r α c e b b' l l' s T) {a t : ℕ} (h1 : s ≤ a) (h3 : t ≤ T) (S : Shape r α c b l s a t) :
    ∃ u, a < u ∧ u < t ∧ Overlap r α c b l u := by
  have D := F.duo
  obtain ⟨hl, nl, X, -, t₁, f₁, Y, k, k1, k2, hf, ho, -, off, -, hS⟩ := S
  have nl' : ∀ k, a < k → k < t₁ → ¬ r.Looks k l := fun k c1 c2 => nl k c1 (by omega)
  suffices h : ∃ u, a < u ∧ u < t₁ ∧ Overlap r α c b l u by
    obtain ⟨u, u1, u2, h⟩ := h
    exact ⟨u, u1, by omega, h⟩
  rcases hS with L | ⟨-, L⟩
  · obtain ⟨g, g', -, hg⟩ := L.two F (by omega) (by omega)
    obtain ⟨g0, g1, g2, -⟩ := hg g (.inl rfl)
    rcases L.other g g1 g2 g0 with ⟨u, u1, u2, hL, -, h⟩ | ⟨h, -, M⟩
    · exact ⟨u, u1, u2, D.lead u, .inr h, g, hL.1, by
        rw [abs_at F (show s ≤ t₁ by omega) (by omega) (show s ≤ u by omega) (by omega) g1]; exact g2, .inr hL⟩
    · exact overlap_of_rise F h1 k1 (by omega) hl nl' off g1 g2 M (by rw [h]; linarith [L.lt])
  · exact overlap_of_rise F h1 k1 (by omega) hl nl' off hf ho L.last (by rw [L.row]; exact L.up)

/-- **A leg with a `Shape` needs a last signal read under a foreign rank**, if all signals before are right and held: four epochs. -/
theorem Shape.foreign (F : Field r α c e b b' l l' s T) {m a t : ℕ} (E : r.EpochsBetween 4 s m) (hm : m ≤ a) (h3 : t ≤ T)
    (H : AllHeld r α c s t) (S : Shape r α c b l s a t) : Foreign r α c s t := by
  have sm := epochs_le E
  obtain ⟨u, u1, u2, hO⟩ := S.overlap F (by omega) h3
  rcases overlap_needs F E (show m ≤ u by omega) (by omega) hO with h | ⟨v, i, v1, v2, hL, h⟩
  · exact absurd (H.mono le_rfl (show u + 1 ≤ t from u2)) (letGo_iff.1 h)
  · exact ⟨v, i, v1, by omega, hL, h⟩

/-- **What a signal that is not right needs**, for the half of `l`, even `n ≥ 8`, any number of colours, five epochs after `s`: an earlier signal that
was not right or was let go; or all signals before it are right and held, its leg has a `Shape`, and a foreign rank was read. -/
theorem half_right_or (F : Field r α c e b b' l l' s T) {m t : ℕ} (E : r.EpochsBetween 5 s m) (h1 : m ≤ t) (h2 : t < T) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    RightSignal r α c b l t f ∨ LetGo r α c s t ∨ (∃ a, s ≤ a ∧ a < t ∧ Shape r α c b l s a t) ∧ Foreign r α c s t := by
  by_cases hG : LetGo r α c s t
  · exact .inr (.inl hG)
  have H : AllHeld r α c s t := not_not.1 fun h => hG (letGo_iff.2 h)
  obtain ⟨m₄, E₄, E₅⟩ := epochs_add 4 (show r.EpochsBetween (4 + 1) s m from E)
  obtain ⟨m₅, E₅, -, l5⟩ := Sys.split_epoch (k := 0) E₅
  have sm := epochs_le E₄
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E₅ l
  obtain ⟨a, a1, a2, a3, a4⟩ := last_look (k := t) ⟨u₀, v1, by omega, v3⟩
  obtain ⟨n₁, D₁, D₂, -⟩ := Sys.split_epoch (k := 3) E₄
  have d2 := epochs_le D₂
  rcases right_or_shape F D₁ (by omega) a2 h2 H a3 a4 hf ho hM hoff with h | S
  · exact .inl h
  · exact .inr (.inr ⟨⟨a, by omega, a2, S⟩, S.foreign F E₄ a1 h2.le H⟩)

/-- **Right signals are held if every last signal is read under the own rank**, two epochs after the start. -/
theorem held_of (F : Field r α c e b b' l l' s T) (hR : AllRight r α c s T) (hN : ¬ Foreign r α c s T) {m₀ m : ℕ} (E₀ : r.Epoch s m₀)
    (E : r.Epoch m₀ m) : AllHeld r α c m T := by
  intro t f h1 h2 hf hM hoff
  have e0 := E₀.1
  have e1 := E.1
  obtain ⟨β, p, hp, ho, R⟩ := hR t f (by omega) h2 hf hM hoff
  obtain ⟨Ξ, Gv⟩ := F.gives_of (show s ≤ t by omega) h2 hf hM hoff R
  have W : Late r α c e b b' l l' s T := ⟨F, hR, fun u g _ _ u1 u2 _ _ hL => by
    by_contra h
    exact hN ⟨u, g, u1, u2, hL, h⟩⟩
  refine ⟨β, p, Ξ, hp, ho, Gv, ?_⟩
  rcases F.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact W.held E₀ E h1 h2 Gv
  · exact W.symm.held E₀ E h1 h2 Gv

/-- **A signal that is not right needs an earlier one that is not right, or a foreign rank**, seven epochs, for the half of `l`. -/
theorem half_right_or_foreign (F : Field r α c e b b' l l' s T) {m t : ℕ} (E : r.EpochsBetween 7 s m) (h1 : m ≤ t) (h2 : t < T)
    {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) (hR : AllRight r α c s t) :
    RightSignal r α c b l t f ∨ Foreign r α c s t := by
  by_cases hN : Foreign r α c s t
  · exact .inr hN
  obtain ⟨m₀, E₀, E, -⟩ := Sys.split_epoch E
  obtain ⟨m₁, E₁, E, -⟩ := Sys.split_epoch E
  have e0 := E₀.1
  have e1 := E₁.1
  have H := held_of (F.mono le_rfl h2.le) hR hN E₀ E₁
  rcases half_right_or (F.mono (show s ≤ m₁ by omega) le_rfl) E h1 h2 hf ho hM hoff with h | h | ⟨-, v, i, v1, v2, h⟩
  · exact .inl h
  · exact absurd H (letGo_iff.1 h)
  · exact .inr ⟨v, i, by omega, v2, h⟩

/-! ## In a run from a frame -/

section frame

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n) (hc : ∃ i j, w.1.col i ≠ w.1.col j)
  (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
  (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)

include hδ hr hn ho hc hF hS hI

/-- **What a wrong signal looks like**, even `n ≥ 8`, any number of colours, under `Seen` and `Inside`.  Five epochs after `s` a signal is right;
or since `s` an earlier signal was not right or was let go; or the last leg of the leader has a `Shape` (all other followers of the half were lifted
or obeyed a last signal during the leg, or the called follower itself was lifted off its row), and since `s` a last signal was read under a foreign rank. -/
theorem right_or_lifted {m t : ℕ} (E : r.EpochsBetween 5 s m) (h1 : m ≤ t) (h2 : t < T) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) (hM : Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧
      (RightSignal r α c b l t f ∨ LetGo r α c s t ∨ (∃ a, s ≤ a ∧ a < t ∧ Shape r α c b l s a t) ∧ Foreign r α c s t) := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho hc hF hS hI
  rcases SevenHeldService.half_or F (t := t) (plc r α c t f).1 with h | h
  · exact ⟨b, l, F.duo.lead t, h, half_right_or F E h1 h2 hf h hM hoff⟩
  · exact ⟨b', l', F.duo.lead' t, h, half_right_or F.symm E h1 h2 hf h hM hoff⟩

/-- **A wrong signal needs an earlier wrong signal, or a last signal read under a foreign rank**, in every window of seven epochs before
it: even `n ≥ 8`, any number of colours, under `Seen` and `Inside`. -/
theorem right_or_foreign {m t : ℕ} (E : r.EpochsBetween 7 s m) (h1 : m ≤ t) (h2 : t < T) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) (hM : Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    (∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f) ∨ ¬ AllRight r α c s t ∨ Foreign r α c s t := by
  by_cases hR : AllRight r α c s t
  swap
  · exact .inr (.inl hR)
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho hc hF hS hI
  rcases SevenHeldService.half_or F (t := t) (plc r α c t f).1 with h | h
  · exact (half_right_or_foreign F E h1 h2 hf h hM hoff hR).imp (fun h' => ⟨b, l, F.duo.lead t, h, h'⟩) .inr
  · exact (half_right_or_foreign F.symm E h1 h2 hf h hM hoff hR).imp (fun h' => ⟨b', l', F.duo.lead' t, h, h'⟩) .inr

/-- **Once right, always right**: if all signals of seven epochs are right and from then on, these epochs included, every last signal is read under
the own rank of its reader, then all signals up to the end of the stretch are right. -/
theorem stays_right {m : ℕ} (E : r.EpochsBetween 7 s m) (hR : AllRight r α c s m) (hN : ¬ Foreign r α c s T) : AllRight r α c s T := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro f h1 h2 hf hM hoff
  rcases Nat.lt_or_ge t m with h | h
  · exact hR t f h1 h hf hM hoff
  rcases right_or_foreign hδ hr hn ho hc hF hS hI E h h2 hf hM hoff with h' | h' | ⟨v, i, v1, v2, h'⟩
  · exact h'
  · exact absurd (fun k g k1 k2 => ih k k2 g k1 (by omega)) h'
  · exact absurd ⟨v, i, v1, by omega, h'⟩ hN

end frame

/-! ## What is left of `LateRight` -/

/-- **Every long stretch has seven epochs with right signals only**, even `n ≥ 8`: STATED, OPEN.  The number `C` is chosen before the team, the run and
the stretch; the seven epochs may come at any time, from `C'` epochs on, for every `C'` chosen before. -/
def SomeRight : Prop := ∀ C' : ℕ, ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∃ s₀ s₁ s₂, r.EpochsBetween C' s s₀ ∧ s₀ ≤ s₁ ∧ r.EpochsBetween 7 s₁ s₂ ∧ s₂ ≤ m ∧ AllRight r α c s₁ s₂

/-- **`LateRight` follows from `LateOwn` and `SomeRight`**; all three are open. -/
theorem lateRight_of (hO : LateOwn) (hW : SomeRight) : LateRight := by
  obtain ⟨C', hO⟩ := hO
  obtain ⟨C, hW⟩ := hW C'
  refine ⟨C, fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp t f h1 h3 hf hM hoff => ?_⟩
  obtain ⟨s₀, s₁, s₂, E₀, h01, E, h2m, hR⟩ := hW δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp
  have a0 := epochs_le E₀
  have a1 := epochs_le E
  refine stays_right hδ hr hn ho hc hF (fun l t a => hyp.1 l t (by omega)) (fun t a => hyp.2 t (by omega)) E hR ?_ t f (by omega) h3 hf hM hoff
  rintro ⟨v, i, v1, v2, hL, h⟩
  exact h (hO δ hδ w hn ho hc r hr α c hF s s₀ T E₀ (by omega) hyp v i (by omega) v2 hL)

/-- `SomeRight` is not more than `LateRight`. -/
theorem someRight_of (hR : LateRight) : SomeRight := by
  obtain ⟨C, hR⟩ := hR
  refine fun C' => ⟨C + C' + 7, fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp => ?_⟩
  obtain ⟨s₁, E₁, E⟩ := epochs_add (C + C') hE
  have a1 := epochs_le E₁
  have a2 := epochs_le E
  obtain ⟨p, P, P'⟩ := epochs_add C E₁
  obtain ⟨p', Q, Q'⟩ := epochs_add C' (show r.EpochsBetween (C' + C) s s₁ by rwa [Nat.add_comm])
  have b1 := epochs_le P'
  have b2 := epochs_le Q'
  exact ⟨p', s₁, m, Q, b2, E, le_rfl, fun t f h1 h2 => hR δ hδ w hn ho hc r hr α c hF s p T P (by omega) hyp t f (by omega) (by omega)⟩

/-- **Under `LateOwn`, `LateRight` says no more than `SomeRight`.** -/
theorem lateRight_iff (hO : LateOwn) : LateRight ↔ SomeRight := ⟨someRight_of, lateRight_of hO⟩

end runs

end SevenSameHalf
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
