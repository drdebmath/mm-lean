module

public import MobilityMatters.Survey.Separation.Async.SevenHeldSignals
public import MobilityMatters.Survey.Separation.Async.SevenLastThenSignal
public import MobilityMatters.Survey.Separation.Async.SevenServiceFirst

@[expose] public section

/-!
# Seventh revision for `separation/async`: held signals, last signals and final phases, even `n ≥ 8`

Hub task 7247, which continues 7236 (`Async/SevenHeldSignals.lean`, item 2 of its list).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the
final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`,
task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`LateHeld → LateServiceFirst` is neither proved nor refuted.**  Proved is a way around it: `LateHeld` and one new open statement,
`LateStill` (after a last signal no signal is obeyed), give the conclusion of `SevenSeen.InsideEnds` for even `n ≥ 8`; and
`LateStill` with `LateRight` gives `LateHeld`.  So **`LateRight` and `LateStill` are what is left** on this way; `LateServiceFirst` and
`LateClear` are not needed for it.  `SevenSeen.InsideEnds`, `LateRight`, `LateHeld`, `LateClear` and `LateServiceFirst` stay OPEN.

| source | Lean | status |
|---|---|---|
| ours: from `C` epochs on, every signal is right and held | `SevenHeldSignals.LateHeld` | **OPEN**, STATED ONLY there; a hypothesis here |
| ours: from `C` epochs on, every signal is right | `SevenLateSignals.LateRight` | **OPEN**, STATED ONLY there; a hypothesis here |
| ours: from `C` epochs on, services come first | `SevenLateSignals.LateServiceFirst` | **OPEN**, STATED ONLY there; not reached and not used here |
| ours: from `C` epochs on, no signal is obeyed after a last signal | `SevenHeldService.LateStill` | **OPEN**, STATED ONLY |
| pp. 187-188: at most one move from a signal is pending in each half | `SevenHeldService.one_pending` | PROVED (CONDITIONAL: `Field`, `AllHeld`); only moves from *Looks* at the time `s` or later are counted |
| ours: while a leader is on its base column no move from a signal is pending in its half | `SevenHeldService.column_clear` | PROVED (CONDITIONAL: `Field`, `AllHeld`) |
| p. 188: at a last signal no move from a signal is pending | `SevenHeldService.last_clear` | PROVED (CONDITIONAL: `Field`, `AllHeld`) |
| pp. 187-188: at a view of a final phase no move from a signal is pending | `SevenHeldService.final_clear` | PROVED (CONDITIONAL: `Field`, `AllHeld`) |
| ours: at both events a follower rests or is on its way from an earlier last signal | `SevenHeldService.event_clear` | PROVED (CONDITIONAL: `Field`, `AllHeld`, one epoch before) |
| ours: after a view of a final phase no follower moves | `SevenHeldService.final_then_none` | PROVED (CONDITIONAL: `Field`, `AllHeld`, two epochs before, and no last signal in the window) |
| ours: `LateHeld` | `SevenHeldService.lateHeld_of_still` | PROVED (CONDITIONAL: `LateRight` and `LateStill`, both open) |
| ours: the conclusion of `InsideEnds`, even `n ≥ 8` | `SevenHeldService.over_of_held` | PROVED (CONDITIONAL: `LateHeld` and `LateStill`, both open) |
| ours: the same | `SevenHeldService.over_of_right` | PROVED (CONDITIONAL: `LateRight` and `LateStill`, both open) |

The hypotheses about a stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenHeldSignals.Field`: even `n ≥ 8`, two colours, the two leaders named, both within `1/3` of their base columns and not
  outside, no waiting state and no homecoming, and every *Look* of a leader sees a service or a final phase.  `field_of` proves it
  from the hypotheses `Seen` and `Inside` of `InsideEnds`.  Old targets are allowed.
* `AllHeld`: every signal obeyed from `s` to `T` is right and held.  `LateHeld` gives it from `C` epochs on.

`OnSignal` says that a move from a signal is pending: the last *Look* of the follower, at the time `s` or later, moved it, was no
last signal, and its place is not yet its target.  A move from before `s` is not counted; after one epoch there is none (`rest_or`).

## Why

1. **One pending move** (`at_point_of`, `one_pending`).  While a follower is on its way from a held signal, the leader of its half
   stands at the signal point.  A place is a signal point for one follower and one `Ξ` only (`one_point`).
2. **Last signals** (`last_clear`).  A signal point is off the base column, and at a last signal both leaders are on theirs.
3. **Final phases** (`final_clear`).  A leader that is off its base column is on a ray under `X`, and all followers are on their rows
   under `X`.  A signal point on this ray belongs to some `Ξ ≥ X`, so the called follower is not above its row under `Ξ`.
4. **After a final phase, without last signals** (`final_then_none`).  Take the first signal after it, under `Y`.  Its leader left
   the base column at some *Look*, and its half did not move since (`half_level`).  Near the rows of `X` nobody waits on `Y` while
   another one is on its row under `Y` (`no_mix`), so the whole half waits on `Y`.  The same holds for the other half: either nobody
   there is on the way down, or its leader is at a signal point under `Y` too, and `half_level` applies to it.  So all followers are
   on `Y` and have one colour (`same_hue`).  But the leader saw two colours when it left.
5. **The end** (`over_of_held`).  If the 25 epochs after the start have services only, the state is clean (`Busy.clean`).  If not,
   no signal is obeyed after them, by 4 or by `LateStill`, and `SevenServiceFirst.over_of_noSignal` ends the start.

## What is left on this way (a flat list)

1. `LateStill`.  At a last signal only moves of earlier last signals are pending (`event_clear`).  The proof of 4 uses that the
   followers rest at the final phase; a pending last signal can still carry a follower by up to `1/2`, away from its row, and a
   follower that takes a wrong colour for its own can stand near a wrong row.  Not done.
2. `LateRight` (items 1 and 2 of `Async/SevenLateSignals.lean`; two colours in `Async/SevenLastThenSignal.lean`).
3. For `LateServiceFirst` itself: that every view after such an event is a final phase.  Not shown here, also not in the situation of
   `final_then_none`, which only says that no follower moves.

## Search: evidence, not a proof

Run before the proof: the program of task 7236 (exact arithmetic, integer vectors over a cyclotomic basis, no tolerance) with new
counts, about 10 CPU-minutes, `(n, colours) = (8, 2), (8, 3), (8, 4), (10, 2)`.  Three runs start as a run of the model may start, with
all robots idle in a frame and both leaders on their base columns; six random runs and two best-first runs start from planted old
targets, which a run need not reach.  From epoch 1 on, with about 562,000 last signals: no two signal moves pending in one half, no
signal move pending at a last signal or a view of a final phase, and no signal and no service that is not a final phase after one of
these events.  In epoch 0, only from planted states, two events came with a signal move pending.  Control: for `n = 6` the program
finds the homecoming of task 7160.  Limits: sampled, not exhaustive; stops come from a finite list; neighbours of the start of task
7160 with `n ≥ 8` were not run.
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

namespace SevenHeldService

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same Moves)
open SevenSeenInside (seenBy lev NoSignal)
open SevenSeenService
open SevenLateSignals (last_look LeadReads LateRight)
open SevenHeldSignals (Field Gives HeldUntil LateHeld field_of sigA_ne)

/-! ## Places at one time -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g : Fin n} {b Ξ Ξ' X Y : ℝ}

/-- **A place is a signal point for one follower and one `Ξ` only.** -/
theorem one_point (h : Team x col e) (ho : ¬ Odd n) (hn : 6 ≤ n) (hb : Base n b) (hf : Foll n (x f).1) (hfo : Own b (x f).1)
    (hg : Foll n (x g).1) (hgo : Own b (x g).1) {y : ℝ × ℝ} (e1 : y = signalFor col x b Ξ f) (e2 : y = signalFor col x b Ξ' g) :
    f = g ∧ Ξ' = Ξ := by
  have G := geo_of h ho hn hb
  have mf := mem_half.2 ⟨hf, hfo⟩
  have mg := mem_half.2 ⟨hg, hgo⟩
  have o1 : On (sigA col x b f) (sigD col x b f) Ξ 1 (y.1 - b) y.2 := by rw [on_iff, onWay_one]; exact e1
  have o2 : On (sigA col x b g) (sigD col x b g) Ξ' 1 (y.1 - b) y.2 := by rw [on_iff, onWay_one]; exact e2
  have e3 := G.at_point mf o1 (G.pos g mg) (G.norm g mg) (by rw [o2.1, one_mul]) (by rw [o2.2, one_mul])
  subst e3
  exact ⟨G.inj f mf g mg (by linarith [o1.1, o2.1]) (by linarith [o1.2, o2.2]), rfl⟩

/-- A signal point is off the base column. -/
theorem point_off (h : Team x col e) (hb : Base n b) (hf : Foll n (x f).1) (hfo : Own b (x f).1) :
    (signalFor col x b Ξ f).1 ≠ b := by
  have := sigA_ne (col := col) h hb hf hfo
  rw [signal_at]
  intro h'
  simp only at h'
  exact this (by linarith)

theorem below_ge (col : Fin n → Fin m) (g : Fin n) : 3 / 2 ≤ below col g := by
  have : (1 : ℝ) ≤ rk (palette col) (col g) := by exact_mod_cast rk_pos (mem_palette col g)
  unfold below; linarith

/-- **Near the rows of `X` no follower is on `Y` while another one is on its row under `Y`.** -/
theorem no_mix (h1 : |(x f).2 + below col f - X| ≤ 1 / 4) (h2 : |(x g).2 + below col g - X| ≤ 1 / 4) (e1 : (x f).2 = Y)
    (e2 : (x g).2 = Y - below col g) : False := by
  have := below_ge col f
  rw [abs_le] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Near the rows of `X` two followers on one height have one colour.** -/
theorem same_hue (h1 : |(x f).2 + below col f - X| ≤ 1 / 4) (h2 : |(x g).2 + below col g - X| ≤ 1 / 4)
    (e1 : (x f).2 = (x g).2) : col f = col g := by
  rw [abs_le] at h1 h2
  unfold below at h1 h2
  refine rk_inj (mem_palette col f) (mem_palette col g) ?_
  have a1 : (rk (palette col) (col f) : ℝ) < rk (palette col) (col g) + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have a2 : (rk (palette col) (col g) : ℝ) < rk (palette col) (col f) + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have a1 : rk (palette col) (col f) < rk (palette col) (col g) + 1 := by exact_mod_cast a1
  have a2 : rk (palette col) (col g) < rk (palette col) (col f) + 1 := by exact_mod_cast a2
  omega

end places

/-! ## Moves that are pending -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **All signals from `s` to `T` are right and held**: what `LateHeld` says about the part of a stretch from `C` epochs on. -/
def AllHeld (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∀ t f, s ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
    (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
    ∃ b l Ξ, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T

theorem AllHeld.mono {s' T' : ℕ} (H : AllHeld r α c s T) (h1 : s ≤ s') (h2 : T' ≤ T) : AllHeld r α c s' T' := by
  intro t f a1 a2 hf hM hoff
  obtain ⟨b, l, Ξ, q1, q2, q3, q4⟩ := H t f (h1.trans a1) (by omega) hf hM hoff
  exact ⟨b, l, Ξ, q1, q2, q3, fun t' c1 c2 => q4 t' c1 (c2.trans h2)⟩

/-- **The follower `g` is on its way from a signal at the time `k`**: its last *Look*, at a time `u ≥ s`, moved it, this was no last
signal, and its place is not yet its target. -/
def OnSignal (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s k : ℕ) (g : Fin w.1.n) : Prop :=
  ∃ u, s ≤ u ∧ u < k ∧ Moves r α c u g ∧ ¬ LastSignal r α c u g ∧ (∀ j, u < j → j < k → ¬ r.Looks j g) ∧
    tgt r α c k g ≠ plc r α c k g

section way

variable (D : Duo r α c e b b' l l')

include D

/-- Without a *Look* a robot keeps its target and is on the way to it. -/
theorem way_on {i : Fin w.1.n} {u t : ℕ} (h : u ≤ t) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k i) :
    tgt r α c t i = tgt r α c u i ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c t i = partWay (plc r α c u i) (tgt r α c u i) β := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨rfl, 0, le_rfl, zero_le_one, by unfold partWay; simp⟩
  | succ t h ih =>
    obtain ⟨i1, β, b0, b1, i2⟩ := ih fun k a1 a2 => hn k a1 (by omega)
    obtain ⟨β', b0', b1', x1, x2⟩ := (D.one t i).resolve_right fun hx => hn t h (by omega) hx.1
    refine ⟨x2.trans i1, β + β' * (1 - β), by nlinarith, by nlinarith, ?_⟩
    rw [x1, i1, i2]
    unfold partWay
    exact Prod.ext (by simp only; ring) (by simp only; ring)

/-- A robot at rest stays there as long as no *Look* moves it. -/
theorem still {i : Fin w.1.n} {u t : ℕ} (h : u ≤ t) (h0 : tgt r α c u i = plc r α c u i)
    (hn : ∀ k, u ≤ k → k < t → ¬ Moves r α c k i) : plc r α c t i = plc r α c u i ∧ tgt r α c t i = plc r α c u i := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨rfl, h0⟩
  | succ t h ih =>
    obtain ⟨i1, i2⟩ := ih fun k a1 a2 => hn k a1 (by omega)
    rcases D.one t i with ⟨β, -, -, x1, x2⟩ | ⟨hl, -, x1, -⟩
    · exact ⟨by rw [x1, i1, i2, SevenSeenInside.way_rest], x2.trans i2⟩
    · refine ⟨by rw [x1]; exact i1, ?_⟩
      by_contra hx
      exact hn t h (by omega) ⟨hl, fun e' => hx (e'.trans i1)⟩

end way

section field

variable (F : Field r α c e b b' l l' s T)

include F

theorem foll_at {t t' : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) (h1' : s ≤ t') (h2' : t' ≤ T) {g : Fin w.1.n}
    (hg : Foll w.1.n (plc r α c t g).1) : Foll w.1.n (plc r α c t' g).1 :=
  ((F.team h1 h2).same_foll (F.team h1' h2')).2 hg

theorem abs_at {t t' : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) (h1' : s ≤ t') (h2' : t' ≤ T) {g : Fin w.1.n}
    (hg : Foll w.1.n (plc r α c t g).1) : (plc r α c t' g).1 = (plc r α c t g).1 :=
  (F.team h1 h2).same_abs (F.team h1' h2') hg

theorem inner_of {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {g : Fin w.1.n} (hg : Foll w.1.n (plc r α c t g).1) :
    Inner w.1.n (plc r α c t g).1 := fun _ hb hw => (F.team h1 h2).not_foll ⟨hb, hw⟩ hg

/-- The targets of a follower are on its column. -/
theorem tgt_col {t : ℕ} (t' : ℕ) (h1 : s ≤ t) (h2 : t ≤ T) {g : Fin w.1.n} (hg : Foll w.1.n (plc r α c t g).1) :
    (tgt r α c t' g).1 = (plc r α c t g).1 := by
  have D := F.duo
  have hi := inner_of F h1 h2 hg
  have hc : Settle.Cells (tgt r α c t') e := fun j => ((D.stay t').2 j).2
  rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hi), Settle.inner_at D.n5 (D.cells t) hi]

/-- A follower is in one of the two halves. -/
theorem half_or {t : ℕ} (y : ℝ) : Own b y ∨ Own b' y := by
  by_contra hc
  push Not at hc
  exact F.duo.ne (not_own_one (F.duo.lead t).1 (F.duo.lead' t).1 hc.1 hc.2)

/-- A follower that obeys no last signal obeys a signal of the leader of its half, which is right and held. -/
theorem signal_of (H : AllHeld r α c s T) {t : ℕ} {g : Fin w.1.n} (h1 : s ≤ t) (h2 : t < T) (hg : Foll w.1.n (plc r α c t g).1)
    (ho : Own b (plc r α c t g).1) (hM : Moves r α c t g) (hno : ¬ LastSignal r α c t g) :
    ∃ Ξ, Gives r α c b l t g Ξ ∧ HeldUntil r α c b l g Ξ t T := by
  have hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β := by
    by_contra hc
    push Not at hc
    exact hno ⟨hg, hM, hc⟩
  obtain ⟨b₁, l₁, Ξ, hl, ho₁, G, K⟩ := H t g h1 h2 hg hM hoff
  have h := F.team h1 h2.le
  obtain rfl := own_unique (F.duo.lead t).1 hl.1 (h.onCol hg) ho ho₁
  obtain rfl := h.lead_one (F.duo.lead t) hl
  exact ⟨Ξ, G, K⟩

/-- **While a follower is on its way from a held signal, its leader is at the signal point** and the follower is above its row. -/
theorem at_point_of {t k : ℕ} {f : Fin w.1.n} {Ξ : ℝ} (Gv : Gives r α c b l t f Ξ) (K : HeldUntil r α c b l f Ξ t T) (h1 : s ≤ t)
    (h2 : t < k) (h3 : k ≤ T) (hn : ∀ j, t < j → j < k → ¬ r.Looks j f) (hp : tgt r α c k f ≠ plc r α c k f) :
    plc r α c k l = signalFor w.1.col (plc r α c k) b Ξ f ∧ rowOf w.1.col Ξ f < (plc r α c k f).2 := by
  have D := F.duo
  have h := F.team h1 (by omega)
  have hx := (D.look Gv.look).2.1
  have z1 := Gv.low
  have z2 := Gv.le
  have way : ∀ j, t < j → j ≤ k → tgt r α c j f = tgt r α c (t + 1) f ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧
      plc r α c j f = partWay (plc r α c t f) (tgt r α c (t + 1) f) β := fun j a1 a2 => by
    have := way_on D (i := f) (show t + 1 ≤ j from a1) fun i c1 c2 => hn i (by omega) (by omega)
    rwa [hx] at this
  have low : ∀ j, t < j → j ≤ k → rowOf w.1.col Ξ f ≤ (plc r α c j f).2 := fun j a1 a2 => by
    obtain ⟨-, β, b0, b1, y2⟩ := way j a1 a2
    rw [y2]; unfold partWay; simp only
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 z2)]
  -- once on its row it is at its target
  have key : ∀ j, t < j → j ≤ k → (plc r α c j f).2 ≠ rowOf w.1.col Ξ f := fun j a1 a2 h4 => by
    obtain ⟨y1, β, b0, b1, y2⟩ := way j a1 a2
    have h5 : (tgt r α c (t + 1) f).2 = rowOf w.1.col Ξ f := by
      rw [y2] at h4; unfold partWay at h4; simp only at h4
      refine le_antisymm ?_ z1
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 z2)]
    have h6 : tgt r α c j f = plc r α c j f := Prod.ext
      ((tgt_col F j h1 (by omega) Gv.foll).trans (abs_at F h1 (by omega) (by omega) (by omega) Gv.foll).symm)
      (by rw [y1, h5, h4])
    obtain ⟨q1, q2⟩ := still D a2 h6 fun i c1 c2 hM => hn i (by omega) c2 hM.1
    exact hp (by rw [q2, q1])
  refine ⟨?_, lt_of_le_of_ne (low k h2 le_rfl) (key k h2 le_rfl).symm⟩
  rcases K k h2.le h3 with h4 | ⟨v, v1, v2, v3, v4⟩
  · rw [h4]; exact (h.same_signal (F.team (by omega) h3) Gv.foll).symm
  · have hvt : v ≠ t := fun e' => h.not_foll (D.lead t) (looks_same (e' ▸ v3) Gv.look ▸ Gv.foll)
    exact absurd v4 (key v (by omega) v2.le)

theorem OnSignal.point (H : AllHeld r α c s T) {k : ℕ} {g : Fin w.1.n} (h3 : k ≤ T) (hg : Foll w.1.n (plc r α c k g).1)
    (ho : Own b (plc r α c k g).1) (P : OnSignal r α c s k g) :
    ∃ Ξ, plc r α c k l = signalFor w.1.col (plc r α c k) b Ξ g ∧ rowOf w.1.col Ξ g < (plc r α c k g).2 := by
  obtain ⟨u, u1, u2, hM, hno, hn, hp⟩ := P
  have hg' := foll_at F (by omega) h3 u1 (by omega) hg
  obtain ⟨Ξ, Gv, K⟩ := signal_of F H u1 (by omega) hg' (by rw [abs_at F (by omega) h3 u1 (by omega) hg]; exact ho) hM hno
  exact ⟨Ξ, at_point_of F Gv K u1 u2 h3 hn hp⟩

/-- **At most one move from a signal is pending in each half.** -/
theorem one_pending (H : AllHeld r α c s T) {k : ℕ} (h1 : s ≤ k) (h3 : k ≤ T) {f g : Fin w.1.n} (hf : Foll w.1.n (plc r α c k f).1)
    (hfo : Own b (plc r α c k f).1) (hg : Foll w.1.n (plc r α c k g).1) (hgo : Own b (plc r α c k g).1)
    (Pf : OnSignal r α c s k f) (Pg : OnSignal r α c s k g) : f = g := by
  obtain ⟨Ξ, e1, -⟩ := OnSignal.point F H h3 hf hfo Pf
  obtain ⟨Ξ', e2, -⟩ := OnSignal.point F H h3 hg hgo Pg
  have := F.n8
  exact (one_point (F.team h1 h3) F.duo.even (by omega) (F.duo.lead k).1 hf hfo hg hgo e1 e2).1

/-- **While a leader is on its base column no move from a signal is pending in its half.** -/
theorem column_clear (H : AllHeld r α c s T) {k : ℕ} (h1 : s ≤ k) (h3 : k ≤ T) (hl : (plc r α c k l).1 = b) {g : Fin w.1.n}
    (hg : Foll w.1.n (plc r α c k g).1) (ho : Own b (plc r α c k g).1) : ¬ OnSignal r α c s k g := fun P => by
  obtain ⟨Ξ, e1, -⟩ := OnSignal.point F H h3 hg ho P
  exact point_off (F.team h1 h3) (F.duo.lead k).1 hg ho (by rw [← e1]; exact hl)

/-- **At a last signal no move from a signal is pending**, in either half. -/
theorem last_clear (H : AllHeld r α c s T) {k : ℕ} (h1 : s ≤ k) (h3 : k ≤ T) {i : Fin w.1.n} (hL : LastSignal r α c k i)
    {g : Fin w.1.n} (hg : Foll w.1.n (plc r α c k g).1) : ¬ OnSignal r α c s k g := by
  rcases half_or F (t := k) (plc r α c k g).1 with ho | ho
  · exact column_clear F H h1 h3 (hL.2.2 b l (F.duo.lead k)) hg ho
  · exact column_clear F.symm H h1 h3 (hL.2.2 b' l' (F.duo.lead' k)) hg ho

/-- **At a view of a final phase no move from a signal is pending**, one half. -/
theorem final_clear_half (H : AllHeld r α c s T) {k : ℕ} (h1 : s ≤ k) (h3 : k ≤ T) {β : ℝ} {p : Fin w.1.n}
    (hp : Leads (plc r α c k) β p) (hS : SeesFinal r α c k p) {g : Fin w.1.n}
    (hg : Foll w.1.n (plc r α c k g).1) (ho : Own b (plc r α c k g).1) : ¬ OnSignal r α c s k g := fun P => by
  have h := F.team h1 h3
  have hn := F.n8
  by_cases hl : (plc r α c k l).1 = b
  · exact column_clear F H h1 h3 hl hg ho P
  obtain ⟨a, -, X, hF⟩ := hS
  obtain ⟨g0, f, hf, hfo, σ, s0, s1, e1⟩ := SevenSeenOver.off_ray hF (fun f hf e' => h.not_foll hp (e' ▸ hf)) (F.duo.lead k) hl
  obtain ⟨Ξ, e2, e3⟩ := OnSignal.point F H h3 hg ho P
  have G := geo_of h F.duo.even (by omega) (F.duo.lead k).1
  have mg := mem_half.2 ⟨hg, ho⟩
  have o2 : On (sigA w.1.col (plc r α c k) b g) (sigD w.1.col (plc r α c k) b g) Ξ 1 ((plc r α c k l).1 - b)
      (plc r α c k l).2 := by rw [on_iff, onWay_one]; exact e2
  obtain ⟨q1, -, -⟩ := G.circle (mem_half.2 ⟨hf, hfo⟩) s0 s1 (on_iff.2 e1) (G.pos g mg) (G.norm g mg) (by rw [o2.1, one_mul])
    (by rw [o2.2, one_mul])
  have := g0 g hg
  unfold gap at this
  rw [row_at] at this e3
  linarith

/-- **At a view of a final phase no move from a signal is pending**, in either half. -/
theorem final_clear (H : AllHeld r α c s T) {k : ℕ} (h1 : s ≤ k) (h3 : k ≤ T) {β : ℝ} {p : Fin w.1.n}
    (hp : Leads (plc r α c k) β p) (hS : SeesFinal r α c k p) {g : Fin w.1.n}
    (hg : Foll w.1.n (plc r α c k g).1) : ¬ OnSignal r α c s k g := by
  rcases half_or F (t := k) (plc r α c k g).1 with ho | ho
  · exact final_clear_half F H h1 h3 hp hS hg ho
  · exact final_clear_half F.symm H h1 h3 hp hS hg ho

/-- **What can be pending after one epoch**: a follower rests, or it is on its way from a signal, or from a last signal. -/
theorem rest_or {m k : ℕ} (E : r.Epoch s m) (h1 : m ≤ k) (g : Fin w.1.n) :
    tgt r α c k g = plc r α c k g ∨ OnSignal r α c s k g ∨
      ∃ u, s ≤ u ∧ u < k ∧ LastSignal r α c u g ∧ ∀ j, u < j → j < k → ¬ r.Looks j g := by
  obtain ⟨u₀, u1, u2, u3⟩ := Sys.look_in E g
  obtain ⟨u, v1, v2, v3, v4⟩ := last_look (k := k) ⟨u₀, u1, by omega, u3⟩
  by_cases hp : tgt r α c k g = plc r α c k g
  · exact .inl hp
  right
  by_cases hL : LastSignal r α c u g
  · exact .inr ⟨u, v1, v2, hL, v4⟩
  refine .inl ⟨u, v1, v2, ?_, hL, v4, hp⟩
  by_contra hM
  obtain ⟨q1, q2⟩ := SevenSeenInside.stuck F.duo v3 v2 fun j j1 j2 => by
    rcases j1.eq_or_lt with rfl | j1
    · exact hM
    · exact fun h => v4 j j1 j2 h.1
  exact hp (by rw [q1, q2])

/-- **What is pending at a last signal or at a view of a final phase**, one epoch after the start of the window: a follower rests, or it
is on its way from an earlier last signal. -/
theorem event_clear (H : AllHeld r α c s T) {m k : ℕ} (E : r.Epoch s m) (h1 : m ≤ k) (h3 : k ≤ T)
    (hE : (∃ β p, Leads (plc r α c k) β p ∧ SeesFinal r α c k p) ∨ ∃ i, LastSignal r α c k i) {g : Fin w.1.n}
    (hg : Foll w.1.n (plc r α c k g).1) : tgt r α c k g = plc r α c k g ∨
      ∃ u, s ≤ u ∧ u < k ∧ LastSignal r α c u g ∧ ∀ j, u < j → j < k → ¬ r.Looks j g := by
  have sm := E.1
  refine (rest_or F E h1 g).imp_right fun h => h.resolve_left ?_
  rcases hE with ⟨β, p, hp, hS⟩ | ⟨i, hL⟩
  · exact final_clear F H (by omega) h3 hp hS hg
  · exact last_clear F H (by omega) h3 hL hg

/-- One *Look* of a leader, in the numbers of its half at this time; or it looks on its base column and its target is on it too. -/
theorem look_view {k : ℕ} (h1 : s ≤ k) (h2 : k < T) (hq : r.Looks k l) : (∃ Ξ, LeadReads w.1.col (plc r α c k) l Ξ ∧
    View (halfOf (plc r α c k) b) (sigA w.1.col (plc r α c k) b) (sigD w.1.col (plc r α c k) b) (below w.1.col)
      (far (plc r α c k) b) (fun g => (plc r α c k g).2) Ξ ((plc r α c k l).1 - b) (plc r α c k l).2
      ((tgt r α c (k + 1) l).1 - b) (tgt r α c (k + 1) l).2) ∨
    ((plc r α c k l).1 - b = 0 ∧ (tgt r α c (k + 1) l).1 - b = 0) := by
  have B : SevenLastThenSignal.Unlifted r α c e b b' l l' k (k + 1) := by
    refine ⟨F.duo, F.n8, fun t a1 a2 => F.near t (by omega) (by omega), fun t a1 a2 => F.quiet t (by omega) (by omega),
      fun t a1 a2 hl => F.view t (by omega) (by omega) b l (F.duo.lead t) hl, fun t a1 a2 g _ hL => ?_⟩
    obtain rfl : t = k := by omega
    exact (F.team h1 h2.le).not_foll (F.duo.lead t) (looks_same hL.2.1.1 hq ▸ hL.1)
  exact B.look le_rfl (Nat.lt_succ_self k) hq

/-! ## After a final phase, without last signals -/

/-- **A leader that is off its base column all the time since a final phase** is at no signal point of a follower that is off its
row, as long as no follower moves. -/
theorem ray_only {m₁ u t : ℕ} (E : r.Epoch s m₁) (h1 : m₁ ≤ u) (ut : u ≤ t) (tT : t < T) {X β : ℝ} {a : Fin w.1.m} {p : Fin w.1.n}
    (hp : Leads (plc r α c u) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) p a) X)
    (rest : ∀ g, Foll w.1.n (plc r α c u g).1 → ∀ k, u ≤ k → k ≤ t → plc r α c k g = plc r α c u g)
    (off : ∀ k, u ≤ k → k ≤ t → (plc r α c k l).1 ≠ b) {f : Fin w.1.n} {Y : ℝ} (hf : Foll w.1.n (plc r α c t f).1)
    (ho : Own b (plc r α c t f).1) (pt : plc r α c t l = signalFor w.1.col (plc r α c t) b Y f)
    (hr : (plc r α c t f).2 ≠ rowOf w.1.col Y f)
    (oth : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → g ≠ f →
      (plc r α c t g).2 = Y ∨ (plc r α c t g).2 = rowOf w.1.col Y g) : False := by
  have D := F.duo
  have hn := F.n8
  have e1 := E.1
  have hu := F.team (show s ≤ u by omega) (by omega)
  obtain ⟨g0, f₁, hf₁, hfo₁, σ, s0, s1, ray⟩ := SevenSeenOver.off_ray hF (fun f hf e' => hu.not_foll hp (e' ▸ hf)) (D.lead u)
    (off u le_rfl ut)
  have rows : ∀ k, u ≤ k → k ≤ t → ∀ g, Foll w.1.n (plc r α c k g).1 → (plc r α c k g).2 = X - below w.1.col g :=
    fun k a1 a2 g hg => by
      have hg' := foll_at F (by omega) (by omega) (show s ≤ u by omega) (by omega) hg
      have := g0 g hg'
      unfold gap at this
      rw [row_at] at this
      rw [rest g hg' k a1 a2]; linarith
  have band := SevenServiceFirst.ray_band (Ξ := X) hu (D.lead u).1 hf₁ hfo₁ s0 s1
  rw [← ray] at band
  -- a point of a ray is at most `1/3` below its base
  have near : ∀ {k : ℕ} {g : Fin w.1.n} {Ξ σ q y : ℝ}, s ≤ k → k ≤ T → g ∈ halfOf (plc r α c k) b → 0 ≤ σ → σ ≤ 1 →
      On (sigA w.1.col (plc r α c k) b g) (sigD w.1.col (plc r α c k) b g) Ξ σ q y → y ≤ Ξ ∧ Ξ - 1 / 3 ≤ y := by
    intro k g Ξ σ q y a1 a2 hg c0 c1 o
    have G := geo_of (F.team a1 a2) D.even (by omega) (D.lead k).1
    have d0 := G.pos g hg
    have d1 := G.le hg
    rw [o.2]
    constructor <;> nlinarith [mul_nonneg c0 d0.le, mul_nonneg (sub_nonneg.2 c1) d0.le]
  have mix : ∀ {A B β : ℝ}, 0 ≤ β → β ≤ 1 → X - 2 / 3 ≤ A → X - 2 / 3 ≤ B → X - 2 / 3 ≤ A + β * (B - A) := by
    intro A B β c0 c1 hA hB
    nlinarith [mul_nonneg c0 (sub_nonneg.2 hB), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 hA)]
  have inv : ∀ k, u ≤ k → k ≤ t → X - 2 / 3 ≤ (plc r α c k l).2 ∧ X - 2 / 3 ≤ (tgt r α c k l).2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      refine ⟨by linarith [band.2], ?_⟩
      obtain ⟨v₀, v1, v2, v3⟩ := Sys.look_in E l
      obtain ⟨v, u1, u2, u3, u4⟩ := last_look (k := u) ⟨v₀, v1, by omega, v3⟩
      obtain ⟨y1, β, b0, b1, y2⟩ := way_on D (i := l) (show v + 1 ≤ u from u2) fun k c1 c2 => u4 k (by omega) c2
      rw [(D.look u3).2.1] at y2
      rcases look_view F u1 (by omega) u3 with ⟨Ξ, -, V⟩ | ⟨c1, c2⟩
      · obtain ⟨-, g, hg, σ₁, σ₂, t0, t1, t0', t1', o1, o2, -⟩ := V
        have n1 := near u1 (by omega) hg t0 t1 o1
        have n2 := near u1 (by omega) hg t0' t1' o2
        rw [y1]
        have : (plc r α c u l).2 = (plc r α c v l).2 + β * ((tgt r α c (v + 1) l).2 - (plc r α c v l).2) := by rw [y2]; rfl
        have : (plc r α c u l).2 ≤ Ξ := by
          rw [this]
          nlinarith [mul_nonneg b0 (sub_nonneg.2 n2.1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 n1.1)]
        linarith [band.2]
      · refine absurd ?_ (off u le_rfl ut)
        have : (plc r α c u l).1 = (plc r α c v l).1 + β * ((tgt r α c (v + 1) l).1 - (plc r α c v l).1) := by rw [y2]; rfl
        rw [this, sub_eq_zero.1 c1, sub_eq_zero.1 c2]; ring
    | succ k hk ih =>
      intro hk'
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one k l with ⟨β, b0, b1, x1, x2⟩ | ⟨hl, -, x1, -⟩
      · rw [x2]
        have : (plc r α c (k + 1) l).2 = (plc r α c k l).2 + β * ((tgt r α c k l).2 - (plc r α c k l).2) := by rw [x1]; rfl
        exact ⟨by rw [this]; exact mix b0 b1 i1 i2, i2⟩
      · refine ⟨by rw [x1]; exact i1, ?_⟩
        obtain ⟨Ξ, -, V1, g, hg, σ₁, σ₂, t0, t1, t0', t1', o1, o2, -⟩ := (look_view F (by omega) (by omega) hl).resolve_right
          fun h => off k hk (by omega) (sub_eq_zero.1 h.1)
        have n1 := near (by omega) (by omega) hg t0 t1 o1
        have n2 := near (by omega) (by omega) hg t0' t1' o2
        have hk2 := F.team (show s ≤ k by omega) (by omega)
        have G := geo_of hk2 D.even (by omega) (D.lead k).1
        obtain ⟨g₁, hg₁, g₂, hg₂, hne⟩ := Finset.one_lt_card.1 (show 1 < (halfOf (plc r α c k) b).card by
          have := G.two; omega)
        have one : ∀ g ∈ halfOf (plc r α c k) b, Ξ = X ∨
            On (sigA w.1.col (plc r α c k) b g) (sigD w.1.col (plc r α c k) b g) Ξ 1 ((plc r α c k l).1 - b)
              (plc r α c k l).2 := by
          intro g hg
          have q1 := rows k hk (by omega) g (mem_half.1 hg).1
          have q2 := G.row g hg
          rcases V1 g hg with h | h | ⟨-, -, h⟩
          · simp only at h; linarith
          · simp only at h; left; linarith
          · exact .inr h
        have : Ξ = X := by
          rcases one g₁ hg₁ with h | h
          · exact h
          rcases one g₂ hg₂ with h' | h'
          · exact h'
          exact absurd (G.inj g₁ hg₁ g₂ hg₂ (by linarith [h.1, h'.1]) (by linarith [h.2, h'.2])) hne
        linarith [n2.2]
  have ht := F.team (show s ≤ t by omega) tT.le
  have G := geo_of ht D.even (by omega) (D.lead t).1
  have hfH := mem_half.2 ⟨hf, ho⟩
  obtain ⟨g, hg, hgf⟩ := G.other f
  obtain ⟨g1, g2⟩ := mem_half.1 hg
  have o : On (sigA w.1.col (plc r α c t) b f) (sigD w.1.col (plc r α c t) b f) Y 1 ((plc r α c t l).1 - b)
      (plc r α c t l).2 := by rw [on_iff, onWay_one]; exact pt
  have n1 := near (show s ≤ t by omega) tT.le hfH zero_le_one le_rfl o
  have q0 := (inv t ut le_rfl).1
  have q1 := rows t ut le_rfl g g1
  have q2 := G.row g hg
  have : Y = X := by
    rcases oth g g1 g2 hgf with h | h
    · linarith
    · rw [row_at] at h; linarith
  exact hr (by rw [rows t ut le_rfl f hf, this, row_at])

/-- **How a leader gets to a signal point after a final phase**, without last signals: `u` is a time with a view of a final phase, no
follower moves from `u` to `t`, and at the time `t` the leader is at the signal point of `f` under `Y`, while `f` is off its row and
all others of the half are on `Y` or on their rows.  Then all followers of the half are on `Y`, and two followers have different
colours. -/
theorem half_level (H : AllHeld r α c s T) {m₀ m₁ u t : ℕ} (E₁ : r.Epoch s m₀) (E₂ : r.Epoch m₀ m₁) (h1 : m₁ ≤ u) (ut : u ≤ t)
    (tT : t < T) (hL : ∀ k, s ≤ k → k < t → ∀ g, ¬ LastSignal r α c k g) {X β : ℝ} {a : Fin w.1.m} {p : Fin w.1.n}
    (hp : Leads (plc r α c u) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) p a) X)
    (rest : ∀ g, Foll w.1.n (plc r α c u g).1 → ∀ k, u ≤ k → k ≤ t → plc r α c k g = plc r α c u g)
    (hno : ∀ k, u ≤ k → k < t → ∀ g, Foll w.1.n (plc r α c k g).1 → ¬ Moves r α c k g)
    (near : ∀ g, Foll w.1.n (plc r α c t g).1 → |(plc r α c t g).2 + below w.1.col g - X| ≤ 1 / 4)
    {f : Fin w.1.n} {Y : ℝ} (hf : Foll w.1.n (plc r α c t f).1)
    (ho : Own b (plc r α c t f).1) (pt : plc r α c t l = signalFor w.1.col (plc r α c t) b Y f)
    (hr : (plc r α c t f).2 ≠ rowOf w.1.col Y f)
    (oth : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → g ≠ f →
      (plc r α c t g).2 = Y ∨ (plc r α c t g).2 = rowOf w.1.col Y g) :
    (∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → (plc r α c t g).2 = Y) ∧
      ∃ q q', Foll w.1.n (plc r α c t q).1 ∧ Foll w.1.n (plc r α c t q').1 ∧ w.1.col q ≠ w.1.col q' := by
  have D := F.duo
  have hn := F.n8
  have e1 := E₁.1
  have e2 := E₂.1
  have ht := F.team (show s ≤ t by omega) tT.le
  have offt : (plc r α c t l).1 ≠ b := by rw [pt]; exact point_off ht (D.lead t).1 hf ho
  by_cases hk : ∃ k₀, u ≤ k₀ ∧ k₀ < t ∧ (plc r α c k₀ l).1 = b
  swap
  · push Not at hk
    refine (ray_only F ⟨e1.trans e2, fun i => ?_⟩ h1 ut tT hp hF rest (fun k a1 a2 => ?_) hf ho pt hr oth).elim
    · obtain ⟨a, d, q1, q2, q3, q4⟩ := E₂.2 i
      exact ⟨a, d, e1.trans q1, q2, q3, q4⟩
    · rcases a2.eq_or_lt with rfl | a2
      · exact offt
      · exact hk k a1 a2
  -- the last time on the base column, and the last *Look* before it
  obtain ⟨k₁, a1, a2, a3, a4⟩ := SevenLastThenSignal.last_such (P := fun k => (plc r α c k l).1 = b) hk
  have n1 : (plc r α c (k₁ + 1) l).1 ≠ b := by
    rcases (show k₁ + 1 ≤ t from a2).eq_or_lt with h | h
    · rw [h]; exact offt
    · exact a4 _ (Nat.lt_succ_self _) h
  obtain ⟨β₀, -, -, x1, -⟩ := (D.one k₁ l).resolve_right fun hx => n1 (by rw [hx.2.2.1]; exact a3)
  have d1 : (tgt r α c k₁ l).1 ≠ b := fun h => n1 (by rw [x1]; unfold partWay; simp only; rw [a3, h]; ring)
  obtain ⟨v₀, v1, v2, v3⟩ := Sys.look_in E₂ l
  obtain ⟨v, u1, u2, u3, u4⟩ := last_look (k := k₁) ⟨v₀, v1, by omega, v3⟩
  obtain ⟨y1, β₁, b0, b1, y2⟩ := way_on D (i := l) (show v + 1 ≤ k₁ from u2) fun k c1 c2 => u4 k (by omega) c2
  have hv := F.team (show s ≤ v by omega) (by omega)
  have G := geo_of hv D.even (by omega) (D.lead v).1
  obtain ⟨Yv, hR, V1, g₁, hg₁, σ, σ', s0, s1, s0', s1', o1, o2, c1, -⟩ :=
    (look_view F (show s ≤ v by omega) (by omega) u3).resolve_right fun h => d1 (by rw [y1]; exact sub_eq_zero.1 h.2)
  have ha := sigA_ne (col := w.1.col) hv (D.lead v).1 (mem_half.1 hg₁).1 (mem_half.1 hg₁).2
  obtain ⟨A, hA⟩ : ∃ A, A = sigA w.1.col (plc r α c v) b g₁ := ⟨_, rfl⟩
  rw [← hA] at o1 o2 ha
  have p2 : (tgt r α c (v + 1) l).1 = b + σ' * A := by linarith [o2.1]
  have hσ' : 0 < σ' := lt_of_le_of_ne s0' fun h => d1 (by rw [y1, p2, ← h]; ring)
  rw [(D.look u3).2.1] at y2
  have p3 : (plc r α c k₁ l).1 = (plc r α c v l).1 + β₁ * ((tgt r α c (v + 1) l).1 - (plc r α c v l).1) := by rw [y2]; rfl
  have p4 : (σ + β₁ * (σ' - σ)) * A = 0 := by
    have : (plc r α c v l).1 = b + σ * A := by linarith [o1.1]
    rw [a3, p2, this] at p3; linarith
  have p5 := (mul_eq_zero.1 p4).resolve_right ha
  have p6 : β₁ * σ' = 0 := by nlinarith [mul_nonneg b0 s0', mul_nonneg (sub_nonneg.2 b1) s0]
  have p7 : β₁ = 0 := (mul_eq_zero.1 p6).resolve_right hσ'.ne'
  have p8 : σ = 0 := by rw [p7] at p5; linarith
  have colv : (plc r α c v l).1 = b := by have := o1.1; rw [p8, zero_mul] at this; linarith
  -- on the base column from `v` to `k₁`
  have stay : ∀ k, v ≤ k → k ≤ k₁ → (plc r α c k l).1 = b := by
    intro k c1 c2
    rcases c1.eq_or_lt with rfl | c1
    · exact colv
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
    rw [z4, z8]; ring
  -- the half does not move from `v` to `t`
  have froz : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → plc r α c t g = plc r α c v g := by
    intro g hg hgo
    have at' : ∀ k, s ≤ k → k ≤ T → Foll w.1.n (plc r α c k g).1 ∧ Own b (plc r α c k g).1 := fun k c1 c2 =>
      ⟨foll_at F (by omega) tT.le c1 c2 hg, by rw [abs_at F (show s ≤ t by omega) tT.le c1 c2 hg]; exact hgo⟩
    refine (still D (show v ≤ t by omega) ?_ fun k c1 c2 hM => ?_).1
    · obtain ⟨q1, q2⟩ := at' v (by omega) (by omega)
      rcases rest_or F E₁ u1 g with h | h | ⟨j, j1, j2, j3, -⟩
      · exact h
      · exact absurd h (column_clear F H (by omega) (by omega) colv q1 q2)
      · exact absurd j3 (hL j j1 (by omega) g)
    · obtain ⟨q1, q2⟩ := at' k (by omega) (by omega)
      rcases Nat.lt_or_ge k u with h | h
      · obtain ⟨Ξ, Gv, -⟩ := signal_of F H (by omega) (by omega) q1 q2 hM (hL k (by omega) c2 g)
        exact point_off (Ξ := Ξ) (F.team (by omega) (by omega)) (D.lead k).1 q1 q2
          ((congrArg Prod.fst Gv.reads.point).symm.trans (stay k c1 (by omega)))
      · exact hno k h c2 g q1 hM
  have toV : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → g ∈ halfOf (plc r α c v) b := fun g hg hgo =>
    mem_half.2 ⟨foll_at F (by omega) tT.le (by omega) (by omega) hg,
      by rw [abs_at F (show s ≤ t by omega) tT.le (by omega) (by omega) hg]; exact hgo⟩
  obtain ⟨f₁, k₁'⟩ := mem_half.1 hg₁
  have ft₁ := foll_at F (show s ≤ v by omega) (by omega) (show s ≤ t by omega) tT.le f₁
  have ot₁ : Own b (plc r α c t g₁).1 := by
    rw [abs_at F (show s ≤ v by omega) (by omega) (show s ≤ t by omega) tT.le f₁]; exact k₁'
  have two : ∀ g ∈ halfOf (plc r α c v) b, (plc r α c v g).2 = Yv ∨ (plc r α c v g).2 = Yv - below w.1.col g := by
    intro g hg
    rcases V1 g hg with h | h | ⟨-, -, h⟩
    · exact .inl h
    · exact .inr h
    · refine absurd h.1 ?_
      rw [colv, sub_self, one_mul]
      exact (sigA_ne hv (D.lead v).1 (mem_half.1 hg).1 (mem_half.1 hg).2).symm
  have top₁ : (plc r α c t g₁).2 = Yv := by
    rw [froz g₁ ft₁ ot₁]
    exact (two g₁ hg₁).resolve_right (c1 (by rw [p8]; exact hσ'))
  have all : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → (plc r α c t g).2 = Yv := by
    intro g hg hgo
    have := two g (toV g hg hgo)
    rw [← froz g hg hgo] at this
    exact this.resolve_right fun h => no_mix (near g₁ ft₁) (near g hg) top₁ h
  have hY : Yv = Y := by
    have Gt := geo_of ht D.even (by omega) (D.lead t).1
    obtain ⟨g, hg, hgf⟩ := Gt.other f
    obtain ⟨q1, q2⟩ := mem_half.1 hg
    rcases oth g q1 q2 hgf with h | h
    · rw [← h, all g q1 q2]
    · exfalso
      have hc := same_hue (near f hf) (near g q1) ((all f hf ho).trans (all g q1 q2).symm)
      refine hr ?_
      rw [all f hf ho, ← all g q1 q2, h, row_at, row_at]
      unfold below; rw [hc]
  subst hY
  refine ⟨all, ?_⟩
  -- the view at the time `v` has two colours
  have ne : ∀ {j}, Foll w.1.n (plc r α c v j).1 → j ≠ l := fun hj e' => hv.not_foll (D.lead v) (e' ▸ hj)
  rcases hR with ⟨a', hI⟩ | ⟨a', -, hI⟩
  · obtain ⟨⟨q, hq, q', hq', i1, i2, i3⟩, -⟩ := hI
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq'
    refine ⟨j, j', foll_at F (by omega) (by omega) (by omega) tT.le i1, foll_at F (by omega) (by omega) (by omega) tT.le i2, ?_⟩
    simpa only [ne i1, ne i2, ite_false] using i3
  · exfalso
    have := SevenSeenInside.final_near hI (inner_of F (by omega) (by omega) f₁) (ne f₁)
    rw [froz g₁ ft₁ ot₁] at top₁
    unfold lev at this
    rw [top₁] at this
    have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g₁) := by exact_mod_cast rk_pos (mem_palette w.1.col g₁)
    linarith [(abs_le.1 this).2]

/-- **After a view of a final phase no signal is obeyed**, as long as no last signal is obeyed: all signals are right and held from `s`
on, the view is two epochs after `s`, and no last signal is obeyed from `s` to `T`. -/
theorem final_then_none (H : AllHeld r α c s T) {m₀ m₁ u : ℕ} (E₁ : r.Epoch s m₀) (E₂ : r.Epoch m₀ m₁) (h1 : m₁ ≤ u)
    (hL : ∀ k, s ≤ k → k < T → ∀ g, ¬ LastSignal r α c k g) {β : ℝ} {p : Fin w.1.n}
    (hp : Leads (plc r α c u) β p) (hS : SeesFinal r α c u p) :
    ∀ t, u ≤ t → t < T → ∀ f, Foll w.1.n (plc r α c t f).1 → ¬ Moves r α c t f := by
  by_contra hcon
  push Not at hcon
  have hex : ∃ t, u ≤ t ∧ t < T ∧ ∃ f, Foll w.1.n (plc r α c t f).1 ∧ Moves r α c t f := hcon
  obtain ⟨ut, tT, f, hf, hM⟩ := Nat.find_spec hex
  have hmin := fun {k : ℕ} (hk : k < Nat.find hex) => Nat.find_min hex hk
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.find hex := ⟨_, rfl⟩
  rw [← ht] at ut tT hf hM hmin
  have hno : ∀ k, u ≤ k → k < t → ∀ g, Foll w.1.n (plc r α c k g).1 → ¬ Moves r α c k g := fun k c1 c2 g hg hg' =>
    hmin c2 ⟨c1, by omega, g, hg, hg'⟩
  have e1 := E₁.1
  have e2 := E₂.1
  have hn := F.n8
  have rest : ∀ g, Foll w.1.n (plc r α c u g).1 → ∀ k, u ≤ k → k ≤ t → plc r α c k g = plc r α c u g := by
    intro g hg k c1 c2
    refine (still F.duo c1 ?_ fun j j1 j2 => hno j j1 (by omega) g (foll_at F (by omega) (by omega) (by omega) (by omega) hg)).1
    rcases rest_or F E₁ (show m₀ ≤ u by omega) g with h | h | ⟨j, j1, j2, j3, -⟩
    · exact h
    · exact absurd h (final_clear F H (by omega) (by omega) hp hS hg)
    · exact absurd j3 (hL j j1 (by omega) g)
  obtain ⟨a, -, X, hF⟩ := hS
  have hu := F.team (show s ≤ u by omega) (by omega)
  have near : ∀ g, Foll w.1.n (plc r α c t g).1 → |(plc r α c t g).2 + below w.1.col g - X| ≤ 1 / 4 := by
    intro g hg
    have hg' := foll_at F (show s ≤ t by omega) tT.le (show s ≤ u by omega) (by omega) hg
    have := SevenSeenInside.final_near hF (inner_of F (by omega) (by omega) hg') fun e' => hu.not_foll hp (e' ▸ hg')
    rw [rest g hg' t ut le_rfl]
    unfold lev at this
    unfold below
    rwa [← add_assoc]
  have hT := F.team (show s ≤ t by omega) tT.le
  -- the half of `f`
  have main : ∀ {b b' l l'}, Field r α c e b b' l l' s T → Own b (plc r α c t f).1 → False := by
    intro b b' l l' F ho
    have D := F.duo
    obtain ⟨Y, Gv, -⟩ := signal_of F H (by omega) tT hf ho hM (hL t (by omega) tT f)
    have R := Gv.reads
    have hr : (plc r α c t f).2 ≠ rowOf w.1.col Y f := fun h =>
      hM.2 (Prod.ext (tgt_col F _ (by omega) tT.le hf) (le_antisymm Gv.le (h ▸ Gv.low)))
    have hL' := fun k (a1 : s ≤ k) (a2 : k < t) => hL k a1 (by omega)
    obtain ⟨A, q, q', hq, hq', hqq⟩ := half_level F H E₁ E₂ h1 ut tT hL' hp hF rest hno near hf ho R.point hr R.half
    -- the other half is on `Y` too
    have ex : ∀ {g}, Foll w.1.n (plc r α c t g).1 → Own b' (plc r α c t g).1 → g ≠ f := fun hg hgo e' =>
      D.ne (own_unique (D.lead t).1 (D.lead' t).1 (hT.onCol hf) ho (e' ▸ hgo))
    have A' : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b' (plc r α c t g).1 → (plc r α c t g).2 = Y := by
      have named : ∀ {g}, Foll w.1.n (plc r α c t g).1 → Own b' (plc r α c t g).1 →
          (∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t g).1 ∧ β ≠ b ∧ plc r α c t p = signalFor w.1.col (plc r α c t) β Y g) →
          plc r α c t l' = signalFor w.1.col (plc r α c t) b' Y g := by
        rintro g hg hgo ⟨β, p, i1, i2, -, i4⟩
        obtain rfl := own_unique (D.lead' t).1 i1.1 (hT.onCol hg) hgo i2
        obtain rfl := hT.lead_one (D.lead' t) i1
        exact i4
      by_cases hd : ∃ g, Foll w.1.n (plc r α c t g).1 ∧ Own b' (plc r α c t g).1 ∧
          ¬ ((plc r α c t g).2 = Y ∨ (plc r α c t g).2 = rowOf w.1.col Y g)
      · obtain ⟨g, hg, hgo, hgn⟩ := hd
        obtain ⟨-, -, i3⟩ := (R.other g hg (ex hg hgo)).resolve_left hgn
        have pg := named hg hgo i3
        refine (half_level F.symm H E₁ E₂ h1 ut tT hL' hp hF rest hno near hg hgo pg (fun h => hgn (.inr h))
          fun g₂ hg₂ hgo₂ hne => ?_).1
        refine (R.other g₂ hg₂ (ex hg₂ hgo₂)).resolve_right fun j3 => hne ?_
        exact (one_point hT D.even (by omega) (D.lead' t).1 hg₂ hgo₂ hg hgo (named hg₂ hgo₂ j3.2.2) pg).1
      · push Not at hd
        intro g hg hgo
        by_contra hx
        exact no_mix (near f hf) (near g hg) (A f hf ho) ((hd g hg hgo).resolve_left hx)
    have B : ∀ g, Foll w.1.n (plc r α c t g).1 → (plc r α c t g).2 = Y := fun g hg =>
      (half_or F (t := t) (plc r α c t g).1).elim (A g hg) (A' g hg)
    exact hqq (same_hue (near q hq) (near q' hq') ((B q hq).trans (B q' hq').symm))
  rcases half_or F (t := t) (plc r α c t f).1 with ho | ho
  · exact main F ho
  · exact main F.symm ho

end field

/-! ## The conclusion of `InsideEnds` from two open statements -/

/-- **After a last signal no signal is obeyed**, even `n ≥ 8`: STATED, OPEN.  From `C` epochs on, once a follower obeyed a last signal,
every *Look* that moves a follower finds both leaders on their base columns, so it is a last signal too. -/
def LateStill : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ t t' g f, m ≤ t → t ≤ t' → t' < T → LastSignal r α c t g → Foll w.1.n (plc r α c t' f).1 → Moves r α c t' f →
    ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β

/-- **The conclusion of `SevenSeen.InsideEnds` for even `n ≥ 8` follows from `LateHeld` and `LateStill`**, both open.
`LateServiceFirst` is not used. -/
theorem over_of_held (hH : LateHeld) (hS : LateStill) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) → ∃ u ≤ T, Over r α c u := by
  obtain ⟨C, hH⟩ := hH
  obtain ⟨C', hS⟩ := hS
  refine ⟨C + C' + 27 + 102, fun δ hδ w hn ho h2 r hr α c hF s T hE hyp => ?_⟩
  have hz := SevenSeen.size_pos hδ w
  have hsz : (C + C') + (2 + (25 + 102 * SevenStartEnds.size δ w.1)) ≤ (C + C' + 27 + 102) * SevenStartEnds.size δ w.1 := by
    rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right (C + C' + 27) hz
    omega
  obtain ⟨m, E₀, hE⟩ := epochs_add (C + C') (epochs_fewer hE hsz)
  obtain ⟨m₁, E₁, hE⟩ := epochs_add 2 hE
  obtain ⟨m₂, E₂, E₃⟩ := epochs_add 25 hE
  obtain ⟨m₀, e₁, E₁', -⟩ := Sys.split_epoch E₁
  obtain ⟨m₁', e₂, -, l₁⟩ := Sys.split_epoch E₁'
  have a0 := epochs_le E₀
  have a1 := epochs_le E₁
  have a2 := epochs_le E₂
  have a3 := epochs_le E₃
  have H : AllHeld r α c m T := hH δ hδ w hn ho h2 r hr α c hF s m T (epochs_fewer E₀ (by omega)) (by omega) hyp
  have St := hS δ hδ w hn ho h2 r hr α c hF s m T (epochs_fewer E₀ (by omega)) (by omega) hyp
  obtain ⟨e, b, b', l, l', F₀⟩ := field_of hδ hr hn ho h2 hF hyp.1 hyp.2
  have F := F₀.mono a0 le_rfl
  have D := F.duo
  by_cases hev : ∃ u, m₁ ≤ u ∧ u < m₂ ∧
      ((∃ β p, Leads (plc r α c u) β p ∧ r.Looks u p ∧ SeesFinal r α c u p) ∨ ∃ g, LastSignal r α c u g)
  · -- something else than a service: no signal is obeyed after it
    obtain ⟨u, u1, u2, hu⟩ := hev
    refine SevenServiceFirst.over_of_noSignal hδ hn ho h2 hr hF E₃ (fun l t c1 c2 => hyp.1 l t (by omega) c2)
      (fun t c1 c2 => hyp.2 t (by omega) c2) fun k k1 k2 g hg hM => ?_
    by_cases hx : ∃ j i, m ≤ j ∧ j ≤ k ∧ LastSignal r α c j i
    · obtain ⟨j, i, j1, j2, j3⟩ := hx
      exact St j k i g j1 j2 k2 j3 hg.foll hM
    · push Not at hx
      rcases hu with ⟨β, p, hp, -, hSF⟩ | ⟨g', hL⟩
      · exact absurd hM (final_then_none (F.mono le_rfl (show k + 1 ≤ T by omega)) (H.mono le_rfl (by omega)) e₁ e₂ (by omega)
          (fun j j1 j2 i => hx j i j1 (by omega)) hp hSF k (by omega) (Nat.lt_succ_self k) g hg.foll)
      · exact absurd hL (hx u g' (by omega) (by omega))
  · -- services only
    push Not at hev
    have B : Busy r α c e b b' l l' m₁ m₂ := by
      refine ⟨D, by omega, fun t c1 c2 => F.near t (by omega) (by omega), fun t c1 c2 => F.quiet t (by omega) (by omega),
        fun t c1 c2 β p hp hl => ?_, fun t c1 c2 => (hev t c1 c2).2⟩
      have hnf := (hev t c1 c2).1 β p hp hl
      exact ⟨(F.view t (by omega) (by omega) β p hp hl).resolve_right hnf, hnf⟩
    obtain ⟨u, hu, hC⟩ := B.clean le_rfl E₂
    exact ⟨u, by omega, .inl hC⟩

/-- **`LateRight` and `LateStill` give `LateHeld`**, so `SevenHeldSignals.LateClear` is not needed: a signal is let go only while a
last signal of the same half is on its way (`Field.held_or_last`), and after a last signal no signal is obeyed. -/
theorem lateHeld_of_still (hL : LateRight) (hS : LateStill) : LateHeld := by
  obtain ⟨C, hL⟩ := hL
  obtain ⟨C', hS⟩ := hS
  refine ⟨C + C' + 1, fun δ hδ w hn ho h2 r hr α c hF s m T hE hmT hyp t f h1 h3 hf hM hoff => ?_⟩
  obtain ⟨m₀, E₁, E₂⟩ := epochs_add (C + C') hE
  obtain ⟨m₁, E, -, hm⟩ := Sys.split_epoch E₂
  have sm := epochs_le E₁
  have mm := E.1
  have hR := hL δ hδ w hn ho h2 r hr α c hF s m₀ T (epochs_fewer E₁ (by omega)) (by omega) hyp
  have St := hS δ hδ w hn ho h2 r hr α c hF s m₀ T (epochs_fewer E₁ (by omega)) (by omega) hyp
  obtain ⟨b₁, l₁, hl₁, ho₁, R⟩ := hR t f (by omega) h3 hf hM hoff
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho h2 hF hyp.1 hyp.2
  have main : ∀ {b b' l l'}, Field r α c e b b' l l' s T → Own b (plc r α c t f).1 →
      ∃ b l Ξ, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := by
    intro b b' l l' F hfo
    have h := F.team (show s ≤ t by omega) h3.le
    obtain rfl := own_unique (F.duo.lead t).1 hl₁.1 (h.onCol hf) hfo ho₁
    obtain rfl := h.lead_one (F.duo.lead t) hl₁
    obtain ⟨Ξ, Gv⟩ := F.gives_of (by omega) h3 hf hM hoff R
    refine ⟨b, l, Ξ, hl₁, ho₁, Gv, (F.held_or_last sm E (by omega) h3 hR Gv).resolve_right ?_⟩
    rintro ⟨g, u, u1, u2, u3, -⟩
    obtain ⟨β, p, hp, hne⟩ := hoff
    exact hne (St u t g f u1 u2.le h3 u3 hf hM β p hp)
  rcases half_or F (t := t) (plc r α c t f).1 with hfo | hfo
  · exact main F hfo
  · exact main F.symm hfo

/-- **The conclusion of `SevenSeen.InsideEnds` for even `n ≥ 8` follows from `LateRight` and `LateStill`**, both open. -/
theorem over_of_right (hL : LateRight) (hS : LateStill) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) → ∃ u ≤ T, Over r α c u :=
  over_of_held (lateHeld_of_still hL hS) hS

end runs

end SevenHeldService

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
