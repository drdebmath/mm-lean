module

public import MobilityMatters.Survey.Separation.Async.SevenHeldSignals

@[expose] public section

/-!
# Seventh revision for `separation/async`: no late signal while a last signal is on its way?  Even `n ≥ 8`

Hub task 7248, which continues 7236 (`Async/SevenHeldSignals.lean`, item 1 of its list).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the
final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`,
task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`LateClear` is neither proved nor refuted; it stays OPEN.**  Two results, both under open hypotheses:

* **`LateHeld` does not need `LateClear`.**  It follows from `LateRight` and one statement about a single *Look*, `LateRank`: the closest
  follower of a half reads its own rank in a late last signal.  So `LateHeld` does not fall if `LateClear` is false.
* **The case of equal levels is excluded** (item 1 of the task), under the same two hypotheses.  Of the case of different levels one
  situation is left, `Waited`.

| source | Lean | status |
|---|---|---|
| ours: from `C` epochs on, every signal given while a leader is off its base column is right | `SevenLateSignals.LateRight` | **OPEN**, STATED ONLY there; a hypothesis here |
| ours: from `C` epochs on, the closest follower of a half reads its own rank in a last signal | `SevenLateClear.LateRank` | **OPEN**, STATED ONLY; a hypothesis here |
| ours: from `C` epochs on, no signal is given in the situation `LastOnWay` | `SevenHeldSignals.LateClear` | **OPEN**, STATED ONLY there |
| ours: `LateClear` for the case `Waited` only | `SevenLateClear.LateWait` | **OPEN**, STATED ONLY |
| p. 188, LAST SIGNAL: what a follower reads when it obeys one | `SevenLateClear.last_reads` | PROVED, one *Look* (CONDITIONAL: no waiting view, no homecoming, all leaders on their base columns) |
| ours: every right signal is held until the follower is on its row, two epochs after the start | `SevenLateClear.Late.held` | PROVED (CONDITIONAL: `Late`) |
| ours: `LateHeld` | `SevenLateClear.lateHeld_of_rank` | PROVED (CONDITIONAL: `LateRight` and `LateRank`, both open) |
| ours: a signal in the situation `LastOnWay` is given only after `Waited` | `SevenLateClear.Late.waited` | PROVED (CONDITIONAL: `Late`) |
| ours: item (1), no signal in the situation `LastOnWay` if both levels are equal | `SevenLateClear.Late.no_equal` | PROVED (CONDITIONAL: `Late`) |
| ours: the last two late in a stretch | `SevenLateClear.clear_or_waited` | PROVED (CONDITIONAL: `LateRight` and `LateRank`, both open) |
| ours: `LateClear` | `SevenLateClear.lateClear_of` | PROVED (CONDITIONAL: `LateRight`, `LateRank` and `LateWait`, all open) |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `Late`: `SevenHeldSignals.Field` (even `n ≥ 8`, two colours, both leaders near their bases and not outside, no waiting state and no
  homecoming, every view of a leader a service or a final phase); every signal that moves a follower while a leader is off its base
  column is right; and the closest follower of a half reads its own rank in its last signals (`OwnRank`).
* `LastReads`: the level `Ξ` and the rank `k` that a follower reads.  The other followers are within `1/4` of their **true** rows, the
  reader only within `1/4` of the row of the rank `k` that it takes for its own.  A robot does not know its colour, so `k` may be
  wrong; the brief of the task takes the true rank for granted.
* `Waited`: at its last *Look* before the last signal the leader was at `(b, X)` with `Ξ - 1/3 ≤ X < Ξ`, the closest follower of the
  half waited on `X`, and the leader has not left `(b, X)` when the last signal is obeyed.

## Why

Let the closest follower `g` obey a last signal at the time `u` under `Ξ₀`, and let `f` get a signal under `Ξ` at the time `t`, before `g`
looks again.  `g` is on its row under `Ξ` then, with a lower target.

1. **The called follower is far below** (`Late.low`, `Late.way`).  `g` read its own rank, so `Ξ₀ < Ξ + 1/4`.  At the time `u` the
   follower `f` is `5/4` or more below `Ξ₀`.  Until `t` it cannot come higher than `Ξ₀ - 3/4`: signals only lower it, and
   whoever obeys a last signal sees `g` near its true row (`Late.level`).
2. **So the signal is held** (`Late.held`).  A signal is let go only when `f` is found on some `Y ≥ Ξ - 1/3`
   (`SevenHeldSignals.Field.lets_go`), and `f` only falls while its leader is at the signal point.
3. **The leader did not get its target after `u`** (`Late.waited`).  It would have seen `f` waiting on `Ξ`, against 1.  So its last
   *Look* `a` was before `u`, at `(b, X)`, with a follower `f₁` waiting on `X`.
4. **If `g` was on its row at the time `a`** there is no last signal after `a` (`Late.no_mixed`).  A last signal needs `f₁` at least
   `1` lower against `g` than it is.  By 2 only last signals are pending at `a`, so both move by at most `1/2`.  Two moves of
   exactly `1/2` would do; but then the later of the two *Looks* saw the same mixed places, which are not those of a final phase.
5. **If `g` waited on `X`**, then `X ≠ Ξ`: this is `Waited`.  If `Ξ₀ = Ξ`, then `g` was sent below its row, which happens only when
   every leader is on `Ξ₀` or on a row, and `X` is neither (`Late.no_equal`).

## What is left (a flat list)

1. `LateRank`.  At the time of a misread last signal all others fit `Ξ₀` while the reader is a whole number of rows off, within `1/4`.
   So since the last view of its leader all others have moved against it.  Bounds on heights alone do not exclude this, since moves of
   `1/2` up and down are pending; the exact places have to be used.  For `Late.held` only a rank **greater** than the own one does
   harm (by hand; the hypothesis asks for the own rank).
2. `LateWait`.  All that is left of the case of different levels: the leader leaves for `g` under `X`, all followers of the half come
   down by last signals only, and the leader is stopped by chance at the signal point of `f` under `Ξ`.
3. `LateRight` itself, and from `LateHeld` to `LateServiceFirst` (task 7247).

## Search: evidence, not a proof

Run before the proof: the program of task 7236 (exact arithmetic, integer vectors over a cyclotomic basis, no tolerance) with counters
for `LastOnWay` and for last signals read under a foreign rank, and with **starts built backwards from `LastOnWay`**.
`(n, colours) = (8, 2), (8, 3), (10, 2)`, and `(8, 3)` with misread ranks planted, 35 CPU-seconds each.  `LastOnWay` occurs 28264 times at a
signal, always in the first epoch, and each time the called follower is at least `5/4` below `Ξ`.  Last signals read under a foreign
rank: 369, all in the first epoch; after it none among about 71000 of closest followers.  Control: two earlier runs whose starts gave
no `LastOnWay` even in the first epoch do not count; that this program finds the fault of task 7160 was not checked here, and the
neighbours of `SevenPhi.bad_run` were not run.  **Limits**: sampled; the starts are planted, and it is not shown that a run
from a frame reaches them, so they do not refute `LateClear`.  All these starts have `X = Ξ`, so the search says nothing about
`Waited`.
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

namespace SevenLateClear

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same Moves)
open SevenSeenInside (seenBy)
open SevenSeenService
open SevenLateSignals (last_look final_view RightSignal LateRight)
open SevenHeldSignals

/-! ## One *Look*: what a follower reads in a last signal -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {ρ : ℝ} {z : ℝ × ℝ}

/-- **The follower `i` reads the final phase under `Ξ` and takes `k` for its own rank**; `z` is its new target.  All other
followers are within `1/4` of the rows of their true colours, place and target of `i` are within `1/4` of the row of rank `k`, and
if `i` goes from its row or higher to below its row, then every leader is on `Ξ` or on a row. -/
structure LastReads (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (z : ℝ × ℝ) (Ξ : ℝ) (k : ℕ) : Prop where
  k1 : 1 ≤ k
  near : ∀ g, Foll n (x g).1 → g ≠ i → |(x g).2 - rowOf col Ξ g| ≤ 1 / 4
  own : |(x i).2 - row Ξ k| ≤ 1 / 4
  aim : |z.2 - row Ξ k| ≤ 1 / 4
  call : z.2 < row Ξ k → row Ξ k ≤ (x i).2 → ∀ β p, Leads x β p → (x p).2 = Ξ ∨ ∃ j : ℕ, 1 ≤ j ∧ (x p).2 = row Ξ j

/-- **Every last signal is read as `LastReads` says**, for some level and some rank. -/
theorem last_reads (h : Team x col e) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (hon : ∀ β p, Leads x β p → (x p).1 = β) :
    ∃ Ξ k, LastReads col x i z Ξ k := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz', -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [hz', h]; exact SevenSpan.way_self (x i) β)
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hq, hn, Ξ, k, ⟨hs1, k1, k2, ho, -, -⟩, -, -, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, k, hk, Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · -- a signal is given from off the base column
    exfalso
    obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    have e1 := hon b l ⟨hb, wide_of_near hn⟩
    obtain ⟨s, a, d, hs, ha, -, -, -, F⟩ := sig_form hb (h.onCol hi) ho hi k1 k2
    have e2 : (x l).1 = b + s * a := congrArg Prod.fst (hs1.trans (F Ξ))
    rcases hs with rfl | rfl <;> linarith
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  have mem : ∀ {g}, g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ insert ((((x i).1, 0) : ℝ × ℝ), k) Q := fun {g} hg =>
    Finset.mem_insert_of_mem (hQ.mem hg)
  have hoff := (hR.1.1.2.1 _ (Finset.mem_insert_self _ _) hi).1
  have up : ∀ j : ℕ, row (Ξ + (x i).2) j = row Ξ j + (x i).2 := fun j => by unfold row; ring
  obtain ⟨R, hRd⟩ : ∃ R, R = row Ξ (rk (palette col) k) := ⟨_, rfl⟩
  have ho := abs_le.1 hoff
  unfold off at ho
  simp only [← hRd] at ho
  have ez : z.2 = (x i).2 + β * t.2 := by rw [hz']; unfold partWay; simp only; ring
  have goal : ∀ θ : ℝ, -(1 / 4) ≤ θ → θ ≤ 1 / 4 → t.2 = R + θ → (θ < 0 → ∀ β p, Leads x β p →
      (x p).2 = Ξ + (x i).2 ∨ ∃ j : ℕ, 1 ≤ j ∧ (x p).2 = row (Ξ + (x i).2) j) → ∃ Ξ k, LastReads col x i z Ξ k := by
    intro θ t1 t2 ht hset
    have b1' := sub_nonneg.2 b1
    refine ⟨Ξ + (x i).2, rk (palette col) k, rk_pos hk, fun g hg hgi => ?_, ?_, ?_, fun h1 h2 => hset ?_⟩
    · have h1 := (hR.1.1.2.1 _ (mem hgi) hg).1
      unfold off at h1
      unfold rowOf
      rw [up]
      simp only at h1
      convert h1 using 2; ring
    · rw [up, ← hRd, abs_le]; constructor <;> linarith [ho.1, ho.2]
    · rw [up, ← hRd, ez, ht, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left t1 b0, mul_le_mul_of_nonneg_left t2 b0,
        mul_nonneg b1' (sub_nonneg.2 ho.1), mul_nonneg b1' (sub_nonneg.2 ho.2)]
    · rw [up, ← hRd] at h1 h2
      rw [ez, ht] at h1
      by_contra hcon
      nlinarith [mul_nonneg b0 (not_lt.1 hcon), mul_nonneg b1' (show 0 ≤ -R by linarith)]
  unfold Reply at hRep
  rw [← hRd] at hRep
  rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨-, ⟨hSt, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
  · exact absurd ht stay
  · refine goal (-(1 / 4)) le_rfl (by norm_num) (by rw [ht]; ring) fun _ β' p hp => ?_
    have hpi : p ≠ i := fun e' => hu β' hp.1 (e' ▸ hp.2)
    rcases (hSt.1 β' hp.1 _ (mem hpi) (h.lead_near hp)).2 with h1 | ⟨j, j1, -, h1⟩
    · exact .inl (by simp only at h1; linarith)
    · exact .inr ⟨j, j1, by rw [up]; simp only at h1; linarith⟩
  · exact goal (1 / 4) (by norm_num) le_rfl (by rw [ht]) fun h => absurd h (by norm_num)
  · exact absurd ht stay
  · exact goal 0 (by norm_num) (by norm_num) (by rw [ht, add_zero]) fun h => absurd h (lt_irrefl _)

/-- A way between two points of a ray stays on the ray. -/
theorem mix_on {A D X σ σ' β b : ℝ} {q q' : ℝ × ℝ} (h1 : On A D X σ (q.1 - b) q.2) (h2 : On A D X σ' (q'.1 - b) q'.2) :
    On A D X (σ + β * (σ' - σ)) ((partWay q q' β).1 - b) (partWay q q' β).2 := by
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨c1, c2⟩ := h2
  unfold partWay
  constructor <;> simp only
  · linear_combination (1 - β) * a1 + β * c1
  · linear_combination (1 - β) * a2 + β * c2

end look

/-! ## Stretches in which signals are right and closest followers read their own rank -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' Ξ : ℝ} {l l' f g : Fin w.1.n} {s T : ℕ}

/-- **The follower `g` reads its own rank** in the last signal that it obeys at the time `u`. -/
def OwnRank (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (u : ℕ) (g : Fin w.1.n) : Prop :=
  ∃ Ξ, LastReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ (rk (palette w.1.col) (w.1.col g))

/-- `g` is served from the base `b`, and every other follower served from there is farther from `b`. -/
def Nearest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (u : ℕ) (g : Fin w.1.n) : Prop :=
  Own b (plc r α c u g).1 ∧ ∀ g', Foll w.1.n (plc r α c u g').1 → Own b (plc r α c u g').1 → g' ≠ g →
    |(plc r α c u g).1 - b| < |(plc r α c u g').1 - b|

/-- **A stretch in which signals are right**: `Field`; every signal that moves a follower while a leader is off its base column
is right; and the closest follower of a half reads its own rank in every last signal that it obeys. -/
structure Late (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  field : Field r α c e b b' l l' s T
  right : ∀ t f, s ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
    (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f
  rank : ∀ u g β p, s ≤ u → u < T → Leads (plc r α c u) β p → Nearest r α c β u g → LastSignal r α c u g → OwnRank r α c u g

/-- **The leader waited at `(b, X)` under a lower level.**  At its last *Look* before the last signal of `g` at the time `u`, the
leader `l` was at `(b, X)` with `Ξ - 1/3 ≤ X < Ξ`, the closest follower `g` waited on `X`, and `l` is still there at the time `u`. -/
def Waited (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (u : ℕ) (g : Fin w.1.n) (Ξ : ℝ) : Prop :=
  ∃ a X, a < u ∧ r.Looks a l ∧ (∀ k, a < k → k ≤ u → ¬ r.Looks k l) ∧ plc r α c a l = (b, X) ∧ plc r α c u l = (b, X) ∧
    (plc r α c a g).2 = X ∧ X < Ξ ∧ Ξ ≤ X + 1 / 3

section way

variable (D : Duo r α c e b b' l l')

include D

/-- Without a *Look* a robot keeps its target and is on the straight way to it. -/
theorem glide_pt {i : Fin w.1.n} {u t : ℕ} (h : u ≤ t) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k i) :
    tgt r α c t i = tgt r α c u i ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c t i = partWay (plc r α c u i) (tgt r α c u i) β := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨rfl, 0, le_rfl, zero_le_one, by unfold partWay; simp⟩
  | succ t h ih =>
    obtain ⟨i1, β, b0, b1, i2⟩ := ih fun k a1 a2 => hn k a1 (by omega)
    obtain ⟨β', b0', b1', x1, x2⟩ := (D.one t i).resolve_right fun hx => hn t h (by omega) hx.1
    refine ⟨x2.trans i1, β + β' * (1 - β), by nlinarith, by nlinarith, ?_⟩
    rw [x1, i1, i2]
    unfold partWay
    refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem glide_le {i : Fin w.1.n} {u t : ℕ} (h : u ≤ t) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k i) :
    (plc r α c t i).2 ≤ max (plc r α c u i).2 (tgt r α c u i).2 := by
  obtain ⟨-, β, b0, b1, x1⟩ := glide D h hn
  have h1 := le_max_left (plc r α c u i).2 (tgt r α c u i).2
  have h2 := le_max_right (plc r α c u i).2 (tgt r α c u i).2
  rw [x1]
  nlinarith [mul_le_mul_of_nonneg_left h2 b0, mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 b1)]

theorem le_glide {i : Fin w.1.n} {u t : ℕ} (h : u ≤ t) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k i) :
    min (plc r α c u i).2 (tgt r α c u i).2 ≤ (plc r α c t i).2 := by
  obtain ⟨-, β, b0, b1, x1⟩ := glide D h hn
  have h1 := min_le_left (plc r α c u i).2 (tgt r α c u i).2
  have h2 := min_le_right (plc r α c u i).2 (tgt r α c u i).2
  rw [x1]
  nlinarith [mul_le_mul_of_nonneg_left h2 b0, mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 b1)]

end way

theorem Nearest.at {u t : ℕ} (hu : Team (plc r α c u) w.1.col e) (ht : Team (plc r α c t) w.1.col e)
    (hg : Foll w.1.n (plc r α c u g).1) (h : Nearest r α c b u g) : Nearest r α c b t g := by
  refine ⟨by rw [hu.same_abs ht hg]; exact h.1, fun g' h1 h2 h3 => ?_⟩
  have h1' := (hu.same_foll ht).1 h1
  rw [hu.same_abs ht hg, hu.same_abs ht h1']
  exact h.2 g' h1' (by rw [← hu.same_abs ht h1']; exact h2) h3

/-- A last signal in a run. -/
theorem reads_at (F : Field r α c e b b' l l' s T) {u : ℕ} (h1 : s ≤ u) (h2 : u ≤ T) (hL : LastSignal r α c u g) :
    ∃ Ξ k, LastReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ k := by
  obtain ⟨-, -, hT⟩ := F.duo.look hL.2.1.1
  obtain ⟨q1, q2⟩ := F.quiet u h1 h2
  exact last_reads (F.team h1 h2) q1 q2 hL.1 hT hL.2.1.2 hL.2.2

/-- A signal point is off the base column. -/
theorem signal_off (F : Field r α c e b b' l l' s T) {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) (hf : Foll w.1.n (plc r α c t f).1)
    (ho : Own b (plc r α c t f).1) : (signalFor w.1.col (plc r α c t) b Ξ f).1 ≠ b := fun h =>
  sigA_ne (F.team h1 h2) (F.duo.lead t).1 hf ho (sub_eq_zero.2 h)

namespace Late

variable (W : Late r α c e b b' l l' s T)

include W

theorem symm : Late r α c e b' b l' l s T := ⟨W.field.symm, W.right, W.rank⟩

theorem mono {s' : ℕ} (h : s ≤ s') : Late r α c e b b' l l' s' T :=
  ⟨W.field.mono h le_rfl, fun t f a => W.right t f (h.trans a), fun u g β p a => W.rank u g β p (h.trans a)⟩

/-- **A *Look* of a follower**: it stays, or it obeys a last signal, or its leader gives it a right signal. -/
theorem look {k : ℕ} (h1 : s ≤ k) (h2 : k < T) (hl : r.Looks k f) (hf : Foll w.1.n (plc r α c k f).1)
    (ho : Own b (plc r α c k f).1) :
    (tgt r α c (k + 1) f).2 = (plc r α c k f).2 ∨ LastSignal r α c k f ∨ ∃ Ξ, Gives r α c b l k f Ξ := by
  have F := W.field
  have D := F.duo
  by_cases hM : tgt r α c (k + 1) f = plc r α c k f
  · exact .inl (by rw [hM])
  right
  by_cases hoff : ∃ β p, Leads (plc r α c k) β p ∧ (plc r α c k p).1 ≠ β
  swap
  · push Not at hoff
    exact .inl ⟨hf, ⟨hl, hM⟩, hoff⟩
  right
  have h := F.team h1 h2.le
  obtain ⟨b₁, l₁, hl₁, ho₁, R⟩ := W.right k f h1 h2 hf ⟨hl, hM⟩ hoff
  obtain rfl := own_unique (D.lead k).1 hl₁.1 (h.onCol hf) ho ho₁
  obtain rfl := h.lead_one (D.lead k) hl₁
  exact F.gives_of h1 h2 hf ⟨hl, hM⟩ hoff R

/-- **The level of a last signal**, obeyed by any robot `x`, seen from the closest follower `g` of a half: `g` is within `1/4` of its
true row, and every other follower `f` is at least `5/4` below the level, also after its own *Look*. -/
theorem level {k : ℕ} {x : Fin w.1.n} (h1 : s ≤ k) (h2 : k < T) (hL : LastSignal r α c k x) (hN : Nearest r α c b k g)
    (hg : Foll w.1.n (plc r α c k g).1) (hf : Foll w.1.n (plc r α c k f).1) (hfg : f ≠ g) :
    ∃ Ξ, |(plc r α c k g).2 - rowOf w.1.col Ξ g| ≤ 1 / 4 ∧ (plc r α c k f).2 ≤ Ξ - 5 / 4 ∧
      (x = f → (tgt r α c (k + 1) f).2 ≤ Ξ - 5 / 4) := by
  by_cases hx : x = g
  · subst hx
    obtain ⟨Ξ, R⟩ := W.rank k x b l h1 h2 (W.field.duo.lead k) hN hL
    refine ⟨Ξ, R.own, ?_, fun h => absurd h.symm hfg⟩
    linarith [(abs_le.1 (R.near f hf hfg)).2, rowOf_le w.1.col Ξ f]
  obtain ⟨Ξ, j, R⟩ := reads_at W.field h1 h2.le hL
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast R.k1
  refine ⟨Ξ, R.near g hg (Ne.symm hx), ?_, fun h => ?_⟩
  · by_cases hxf : x = f
    · subst hxf
      have := (abs_le.1 R.own).2
      unfold row at this; linarith
    · linarith [(abs_le.1 (R.near f hf (Ne.symm hxf))).2, rowOf_le w.1.col Ξ f]
  · subst h
    have := (abs_le.1 R.aim).2
    unfold row at this; linarith

/-- **After a last signal of the closest follower `g`** under `Ξ₀`, and until its next *Look*, every other follower of the half
stays at least `3/4` below `Ξ₀`, place and target. -/
theorem low {m u t : ℕ} {Ξ₀ : ℝ} (E : r.Epoch s m) (h1 : m ≤ u) (h2 : u ≤ t) (h3 : t ≤ T) (hL : LastSignal r α c u g)
    (hN : Nearest r α c b u g) (R : LastReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ₀ (rk (palette w.1.col) (w.1.col g)))
    (hdn : (tgt r α c (u + 1) g).2 ≤ (plc r α c u g).2) (hn : ∀ k, u < k → k < t → ¬ r.Looks k g)
    (hf : Foll w.1.n (plc r α c u f).1) (ho : Own b (plc r α c u f).1) (hfg : f ≠ g) :
    (plc r α c t f).2 ≤ Ξ₀ - 3 / 4 ∧ (tgt r α c t f).2 ≤ Ξ₀ - 3 / 4 := by
  have F := W.field
  have D := F.duo
  have hs := E.1
  have hu := F.team (show s ≤ u by omega) (show u ≤ T by omega)
  induction t, h2 using Nat.le_induction with
  | base =>
    have a1 := (abs_le.1 (R.near f hf hfg)).2
    have a2 := rowOf_le w.1.col Ξ₀ f
    have a3 := F.up E h1 h3 hf
    constructor <;> linarith
  | succ t h2 ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun k a1 a2 => hn k a1 (by omega)
    have ht := F.team (show s ≤ t by omega) (show t ≤ T by omega)
    have hft := (hu.same_foll ht).2 hf
    by_cases hl : r.Looks t f
    · rw [(D.look hl).2.1]
      refine ⟨i1, ?_⟩
      rcases W.look (by omega) (by omega) hl hft (by rw [hu.same_abs ht hf]; exact ho) with h | h | ⟨Ξ, h⟩
      · rw [h]; exact i1
      · have hut : u < t := lt_of_le_of_ne h2 fun e' => hfg (looks_same hl (e' ▸ hL.2.1.1))
        have hgt := (hu.same_foll ht).2 hL.1
        obtain ⟨Ξ', c1, -, c3⟩ := W.level (by omega) (by omega) h (hN.at hu ht hL.1) hgt hft hfg
        have c4 := glide_le D (i := g) (show u + 1 ≤ t from hut) fun k a1 a2 => hn k (by omega) (by omega)
        rw [(D.look hL.2.1.1).2.1, max_eq_left hdn] at c4
        have c5 := (abs_le.1 R.own).2
        have c6 := (abs_le.1 c1).1
        have c7 := c3 rfl
        unfold rowOf row at c6
        unfold row at c5
        linarith
      · exact h.le.trans i1
    · obtain ⟨β, b0, b1, x1, x2⟩ := (D.one t f).resolve_right fun hx => hl hx.1
      rw [x1, x2]
      refine ⟨?_, i2⟩
      unfold partWay
      simp only
      nlinarith [mul_le_mul_of_nonneg_left i2 b0, mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 b1)]

/-- **The facts of `LastOnWay`**, with the level `Ξ₀` of the last signal: `Ξ₀ < Ξ + 1/4`, and until the later signal every other
follower of the half is at least `3/4` below `Ξ₀`. -/
theorem way {m m' t : ℕ} (E : r.Epoch s m) (hm : m ≤ m') (h3 : t ≤ T) (hO : LastOnWay r α c b m' t f Ξ)
    (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) :
    ∃ g u Ξ₀, m' ≤ u ∧ u < t ∧ LastSignal r α c u g ∧ (∀ k, u < k → k < t → ¬ r.Looks k g) ∧ Nearest r α c b t g ∧
      Foll w.1.n (plc r α c t g).1 ∧ |(plc r α c t g).1 - b| < |(plc r α c t f).1 - b| ∧
      (plc r α c t g).2 = rowOf w.1.col Ξ g ∧ (tgt r α c (u + 1) g).2 < rowOf w.1.col Ξ g ∧ rowOf w.1.col Ξ g ≤ (plc r α c u g).2 ∧
      LastReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ₀ (rk (palette w.1.col) (w.1.col g)) ∧ Ξ₀ < Ξ + 1 / 4 ∧
      ∀ k, u ≤ k → k ≤ t → (plc r α c k f).2 ≤ Ξ₀ - 3 / 4 := by
  have F := W.field
  have D := F.duo
  have hs := E.1
  obtain ⟨g, u, u1, u2, hL, u3, ⟨g1, g2⟩, g3, g4, g5, g6⟩ := hO
  have hgf : g ≠ f := fun e' => by subst e'; exact lt_irrefl _ g3
  have ht := F.team (show s ≤ t by omega) h3
  have hu := F.team (show s ≤ u by omega) (show u ≤ T by omega)
  have hNt : Nearest r α c b t g := ⟨g2, g4⟩
  have hN := hNt.at ht hu g1
  obtain ⟨Ξ₀, R⟩ := W.rank u g b l (by omega) (by omega) (D.lead u) hN hL
  have t1 := (glide D (i := g) (show u + 1 ≤ t from u2) fun k a1 a2 => u3 k (by omega) a2).1
  have t2 := glide_le D (i := g) (show u + 1 ≤ t from u2) fun k a1 a2 => u3 k (by omega) a2
  have t3 := g6 g g1 g2 hgf
  rw [t1, g5] at t3
  rw [(D.look hL.2.1.1).2.1, g5] at t2
  have t4 : rowOf w.1.col Ξ g ≤ (plc r α c u g).2 := (le_max_iff.1 t2).resolve_right (not_le.2 t3)
  have t5 := (abs_le.1 R.aim).1
  refine ⟨g, u, Ξ₀, u1, u2, hL, u3, hNt, g1, g3, g5, t3, t4, R, ?_, fun k k1 k2 => ?_⟩
  · unfold rowOf row at t3
    unfold row at t5
    linarith
  · exact (W.low E (by omega) k1 (by omega) hL hN R (t3.le.trans t4) (fun j a1 a2 => u3 j a1 (by omega))
      ((ht.same_foll hu).2 hf) (by rw [ht.same_abs hu hf]; exact ho) hgf.symm).1

/-- **Every right signal is held** until the called follower is on its row, two epochs after the start, also while a last signal of
the closest follower is on its way. -/
theorem held {m m₁ t : ℕ} (E₀ : r.Epoch s m) (E : r.Epoch m m₁) (h1 : m₁ ≤ t) (h2 : t < T) (Gv : Gives r α c b l t f Ξ) :
    HeldUntil r α c b l f Ξ t T := by
  have F := W.field
  have D := F.duo
  have hs := E₀.1
  have hs' := E.1
  rcases F.held_or_last hs E h1 h2 (fun t f a1 => W.right t f (by omega)) Gv with h | hO
  · exact h
  have hfo := Gv.reads.own
  obtain ⟨g, u, Ξ₀, -, u2, -, -, -, -, -, -, -, -, -, c1, c2⟩ := W.way E₀ le_rfl h2.le hO Gv.foll hfo
  have lo := c2 t u2.le le_rfl
  by_contra hH
  unfold HeldUntil at hH
  push Not at hH
  -- the first time at which the signal is let go
  have sp := Nat.find_spec hH
  have mn := fun k => Nat.find_min (H := hH) (m := k)
  obtain ⟨N, hN⟩ : ∃ N, N = Nat.find hH := ⟨_, rfl⟩
  rw [← hN] at sp mn
  obtain ⟨a1, a2, a3, a4⟩ := sp
  obtain ⟨j, Y, j1, j2, -, -, y2, y3, -⟩ := F.lets_go (by omega) a1 a2 Gv a3 a4
  have hS := signal_off F (Ξ := Ξ) (show s ≤ t by omega) h2.le Gv.foll hfo
  have atS : ∀ k, t ≤ k → k < N → plc r α c k l = signalFor w.1.col (plc r α c t) b Ξ f := fun k k1 k2 => by
    by_contra hne
    exact mn k k2 ⟨k1, by omega, hne, fun v v1 v2 => a4 v v1 (by omega)⟩
  have ht := F.team (show s ≤ t by omega) h2.le
  have fall : ∀ k, t + 1 ≤ k → k ≤ j → (plc r α c k f).2 ≤ (plc r α c t f).2 ∧ (tgt r α c k f).2 ≤ (plc r α c t f).2 := by
    intro k k1
    induction k, k1 using Nat.le_induction with
    | base => exact fun _ => ⟨by rw [(D.look Gv.look).2.1], Gv.le⟩
    | succ k k1 ih =>
      intro k2
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hk := F.team (show s ≤ k by omega) (show k ≤ T by omega)
      by_cases hl : r.Looks k f
      · rw [(D.look hl).2.1]
        refine ⟨i1, ?_⟩
        rcases W.look (by omega) (by omega) hl ((ht.same_foll hk).2 Gv.foll) (by rw [ht.same_abs hk Gv.foll]; exact hfo) with
          h | h | ⟨Ξ', h⟩
        · rw [h]; exact i1
        · exact absurd (by rw [← atS k (by omega) (by omega)]; exact h.2.2 b l (D.lead k)) hS
        · exact h.le.trans i1
      · obtain ⟨β, b0, b1, x1, x2⟩ := (D.one k f).resolve_right fun hx => hl hx.1
        rw [x1, x2]
        refine ⟨?_, i2⟩
        unfold partWay
        simp only
        nlinarith [mul_le_mul_of_nonneg_left i2 b0, mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 b1)]
  linarith [(fall j j1 le_rfl).1]

/-! ### Where the leader comes from -/

/-- **A *Look* of the leader** from which it goes off its base column, or that it does off its base column, is a view of a service in
the numbers of its half. -/
theorem view_at {a t : ℕ} (h1 : s ≤ a) (h2 : a < T) (h3 : s ≤ t) (h4 : t ≤ T) (hl : r.Looks a l)
    (hne : (plc r α c a l).1 = b → (tgt r α c (a + 1) l).1 ≠ b) :
    ∃ X, View (halfOf (plc r α c t) b) (sigA w.1.col (plc r α c t) b) (sigD w.1.col (plc r α c t) b) (below w.1.col)
      (far (plc r α c t) b) (fun g => (plc r α c a g).2) X ((plc r α c a l).1 - b) (plc r α c a l).2
      ((tgt r α c (a + 1) l).1 - b) (tgt r α c (a + 1) l).2 := by
  have F := W.field
  have D := F.duo
  have h₀ := F.team h3 h4
  have h := F.team h1 h2.le
  obtain ⟨-, -, hT⟩ := D.look hl
  obtain ⟨q1, q2⟩ := F.quiet a h1 h2.le
  by_cases hF : SeesFinal r α c a l
  · obtain ⟨a', ha, Ξ, hI⟩ := id hF
    by_cases hx : (plc r α c a l).1 = b
    · exfalso
      have hex : ∃ f, Foll w.1.n (plc r α c a f).1 ∧ gap w.1.col (plc r α c a) Ξ f = 0 := by
        obtain ⟨N, hN, hNK⟩ := SevenSeenInside.many D
        have h8 := F.n8
        obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
        obtain ⟨i1, k1⟩ := (hNK g).1 hg
        obtain ⟨i2, k2⟩ := (hNK g').1 hg'
        rcases SevenSeenInside.one_off D (D.lead a) hI i1 i2 k1 k2 hne with h | h
        · exact ⟨g, (D.inner a i1).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
        · exact ⟨g', (D.inner a i2).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
      obtain ⟨zt, β, b0, b1, hz, -, hc⟩ := SevenSeenOver.lead_go h D.even (D.lead a) hT q2 q1
        (fun β p hp => (F.near a h1 h2.le β p hp).2) ha hI hex
      have base : zt.1 = b := by
        rcases hc with ⟨-, h⟩ | ⟨-, h, -⟩
        · rw [h]
        · exact h
      refine hne hx ?_
      rw [hz]; unfold partWay; simp only; rw [base, hx]; ring
    · exact ⟨Ξ, final_view h₀ h D.even (D.lead a) hT q2 q1 (fun β p hp => (F.near a h1 h2.le β p hp).2) ha hI hx⟩
  · obtain ⟨a', Ξ, hI⟩ := (F.view a h1 h2 b l (D.lead a) hl).resolve_right hF
    obtain ⟨S, O⟩ := lead_look h (D.lead a) hT hI hF
    have V := view_of h₀ h (D.lead a) S O fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    exact ⟨Ξ, V⟩

/-- **Pending moves while the leader is on its base column**: a follower has its place as target, or its last *Look* obeyed a last
signal; a right signal would have been held. -/
theorem pending {m m₁ a : ℕ} {x : Fin w.1.n} (E₀ : r.Epoch s m) (E : r.Epoch m m₁) (haT : a < T)
    (hx : Foll w.1.n (plc r α c a x).1) (ho : Own b (plc r α c a x).1) (hcol : (plc r α c a l).1 = b)
    (hex : ∃ v, m₁ ≤ v ∧ v < a ∧ r.Looks v x) : (tgt r α c a x).2 = (plc r α c a x).2 ∨
      ∃ v, m₁ ≤ v ∧ v < a ∧ LastSignal r α c v x ∧ ∀ k, v < k → k < a → ¬ r.Looks k x := by
  have F := W.field
  have D := F.duo
  have hs := E₀.1
  have hs' := E.1
  obtain ⟨v, v1, v2, v3, v4⟩ := last_look hex
  have ha := F.team (show s ≤ a by omega) haT.le
  have hv := F.team (show s ≤ v by omega) (show v ≤ T by omega)
  have hxv := (ha.same_foll hv).2 hx
  have hov : Own b (plc r α c v x).1 := by rw [ha.same_abs hv hx]; exact ho
  obtain ⟨t1, β, b0, b1, t2⟩ := glide D (i := x) (show v + 1 ≤ a from v2) fun k c1 c2 => v4 k (by omega) c2
  have hp := (D.look v3).2.1
  rw [hp] at t2
  rcases W.look (by omega) (by omega) v3 hxv hov with h | h | ⟨Ξ, Gv⟩
  · left; rw [t1, t2, h]; ring
  · exact .inr ⟨v, v1, v2, h, v4⟩
  left
  rcases W.held E₀ E v1 (by omega) Gv a v2.le haT.le with h4 | ⟨j, w1, w2, w3, w4⟩
  · exact absurd (by rw [← h4]; exact hcol) (signal_off F (show s ≤ v by omega) (show v ≤ T by omega) hxv hov)
  · have hjv : j ≠ v := fun e' => hv.not_foll (D.lead v) (looks_same (e' ▸ w3) v3 ▸ hxv)
    obtain ⟨s1, β₁, c0, c1, s2⟩ := glide D (i := x) (show v + 1 ≤ j by omega) fun k d1 d2 => v4 k (by omega) (by omega)
    obtain ⟨-, β₂, -, -, s4⟩ := glide D (i := x) w2.le fun k d1 d2 => v4 k (by omega) d2
    rw [hp, w4] at s2
    have z1 := Gv.low
    have z2 := Gv.le
    have z3 : (tgt r α c (v + 1) x).2 = rowOf w.1.col Ξ x := by
      refine le_antisymm ?_ z1
      rw [s2]
      nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 z2)]
    rw [s1, z3, w4] at s4
    rw [t1, z3, s4]; ring

/-- **While the leader stands on its base column and nobody obeys a last signal**, a follower stays in every interval that has its
place and its target. -/
theorem calm {a k₀ u : ℕ} {x : Fin w.1.n} {A B : ℝ} (h1 : s ≤ a) (h2 : k₀ ≤ u) (h3 : u ≤ T) (hla : r.Looks a l)
    (hnl : ∀ k, a < k → k < u → ¬ r.Looks k l) (hcol : (plc r α c u l).1 = b)
    (hno : ∀ k, a < k → k < k₀ → ¬ LastSignal r α c k x) (hx : Foll w.1.n (plc r α c a x).1) (ho : Own b (plc r α c a x).1)
    (h0 : (A ≤ (plc r α c a x).2 ∧ (plc r α c a x).2 ≤ B) ∧ A ≤ (tgt r α c a x).2 ∧ (tgt r α c a x).2 ≤ B) {k : ℕ} (k1 : a ≤ k)
    (k2 : k ≤ k₀) : (A ≤ (plc r α c k x).2 ∧ (plc r α c k x).2 ≤ B) ∧ A ≤ (tgt r α c k x).2 ∧ (tgt r α c k x).2 ≤ B := by
  have F := W.field
  have D := F.duo
  have ha := F.team h1 (show a ≤ T by omega)
  induction k, k1 using Nat.le_induction with
  | base => exact h0
  | succ k k1 ih =>
    obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
    have hk := F.team (show s ≤ k by omega) (show k ≤ T by omega)
    by_cases hl : r.Looks k x
    · have hxk := (ha.same_foll hk).2 hx
      have hok : Own b (plc r α c k x).1 := by rw [ha.same_abs hk hx]; exact ho
      have hka : a < k := lt_of_le_of_ne k1 fun e' => ha.not_foll (D.lead a) (looks_same hl (e' ▸ hla) ▸ hx)
      rw [(D.look hl).2.1]
      refine ⟨⟨i1, i2⟩, ?_⟩
      rcases W.look (by omega) (by omega) hl hxk hok with h | h | ⟨Ξ, h⟩
      · rw [h]; exact ⟨i1, i2⟩
      · exact absurd h (hno k hka (by omega))
      · have := h.stay u (by omega) fun j j1 j2 => hnl j (by omega) j2
        exact absurd (by rw [← this]; exact hcol) (signal_off F (show s ≤ k by omega) (show k ≤ T by omega) hxk hok)
    · obtain ⟨β, b0, b1, x1, x2⟩ := (D.one k x).resolve_right fun hx => hl hx.1
      have b1' := sub_nonneg.2 b1
      rw [x1, x2]
      unfold partWay
      simp only
      refine ⟨⟨?_, ?_⟩, i3, i4⟩
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 i3), mul_nonneg b1' (sub_nonneg.2 i1)]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 i4), mul_nonneg b1' (sub_nonneg.2 i2)]

/-- **No last signal follows a view in which the closest follower `g` is on its row and another follower `f` of the half waits.**
The leader looks at the time `a` on its base column and is on it at the time `u` without another *Look*; some follower obeys a last
signal after `a` and not after `u`.  This is impossible. -/
theorem no_mixed {m m₁ m₂ a u : ℕ} {X : ℝ} {x₀ : Fin w.1.n} (E₀ : r.Epoch s m) (E₁ : r.Epoch m m₁) (E₂ : r.Epoch m₁ m₂)
    (h1 : m₂ ≤ a) (h2 : a < u) (h3 : u < T) (hla : r.Looks a l) (hnl : ∀ k, a < k → k < u → ¬ r.Looks k l)
    (hca : (plc r α c a l).1 = b) (hcu : (plc r α c u l).1 = b) (hL : LastSignal r α c u x₀) (hN : Nearest r α c b a g)
    (hg : Foll w.1.n (plc r α c a g).1) (hf : Foll w.1.n (plc r α c a f).1) (ho : Own b (plc r α c a f).1) (hfg : f ≠ g)
    (pf : (plc r α c a f).2 = X) (pg : (plc r α c a g).2 = X - below w.1.col g) : False := by
  have F := W.field
  have D := F.duo
  have e0 := E₀.1
  have e1 := E₁.1
  have e2 := E₂.1
  have ha := F.team (show s ≤ a by omega) (show a ≤ T by omega)
  have rg : ∀ Y, rowOf w.1.col Y g = Y - below w.1.col g := fun Y => row_at Y g
  -- the first last signal after `a`
  have hex : ∃ k, a < k ∧ k ≤ u ∧ ∃ x, LastSignal r α c k x := ⟨u, h2, le_rfl, x₀, hL⟩
  have sp := Nat.find_spec hex
  have mn := fun k => Nat.find_min (H := hex) (m := k)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = Nat.find hex := ⟨_, rfl⟩
  rw [← hk₀] at sp mn
  obtain ⟨k1, k2, x, hx⟩ := sp
  have hno : ∀ y k, a < k → k < k₀ → ¬ LastSignal r α c k y := fun y k a1 a2 h => mn k a2 ⟨a1, by omega, y, h⟩
  have hk := F.team (show s ≤ k₀ by omega) (show k₀ ≤ T by omega)
  obtain ⟨Ξ', c1, c2, -⟩ := W.level (by omega) (by omega) hx (hN.at ha hk hg) ((ha.same_foll hk).2 hg) ((ha.same_foll hk).2 hf) hfg
  have bf := (W.calm (A := min X (tgt r α c a f).2) (B := max X (tgt r α c a f).2) (by omega) k2 h3.le hla hnl hcu (hno f) hf ho
    ⟨⟨by rw [pf]; exact min_le_left _ _, by rw [pf]; exact le_max_left _ _⟩, min_le_right _ _, le_max_right _ _⟩ k1.le le_rfl).1.1
  have bg := (W.calm (A := min (plc r α c a g).2 (tgt r α c a g).2) (B := max (plc r α c a g).2 (tgt r α c a g).2) (by omega) k2
    h3.le hla hnl hcu (hno g) hg hN.1 ⟨⟨min_le_left _ _, le_max_left _ _⟩, min_le_right _ _, le_max_right _ _⟩ k1.le le_rfl).1.2
  rw [pg] at bg
  have c1' := (abs_le.1 c1).1
  rw [rg] at c1'
  have key : min X (tgt r α c a f).2 + 1 ≤ max (X - below w.1.col g) (tgt r α c a g).2 + below w.1.col g := by linarith
  -- both pending moves are from last signals, so at most `1/2`
  have half : ∀ {v : ℕ} {y : Fin w.1.n}, m₁ ≤ v → v < a → LastSignal r α c v y → (∀ k, v < k → k < a → ¬ r.Looks k y) →
      tgt r α c a y = tgt r α c (v + 1) y ∧ (plc r α c v y).2 ≤ (tgt r α c a y).2 + 1 / 2 ∧
        (tgt r α c a y).2 ≤ (plc r α c v y).2 + 1 / 2 := by
    intro v y v1 v2 hL v4
    obtain ⟨Y, j, R⟩ := reads_at F (show s ≤ v by omega) (show v ≤ T by omega) hL
    have t1 := (glide_pt D (i := y) (show v + 1 ≤ a from v2) fun k c1 c2 => v4 k (by omega) c2).1
    have a1 := abs_le.1 R.own
    have a2 := abs_le.1 R.aim
    rw [t1]
    exact ⟨rfl, by linarith [a1.2, a2.1], by linarith [a1.1, a2.2]⟩
  obtain ⟨v₀, o1, o2, o3⟩ := Sys.look_in E₂ f
  obtain ⟨v₀', o1', o2', o3'⟩ := Sys.look_in E₂ g
  have pf' := W.pending E₀ E₁ (by omega) hf ho hca ⟨v₀, o1, by omega, o3⟩
  have pg' := W.pending E₀ E₁ (by omega) hg hN.1 hca ⟨v₀', o1', by omega, o3'⟩
  have low : X - 1 / 2 ≤ (tgt r α c a f).2 := by
    rcases pf' with h | ⟨v, v1, v2, v3, v4⟩
    · rw [h, pf]; linarith
    · obtain ⟨t1, t2, t3⟩ := half v1 v2 v3 v4
      by_contra hcon
      have t5 := glide_le D (i := f) (show v + 1 ≤ a from v2) fun k c1 c2 => v4 k (by omega) c2
      rw [pf, (D.look v3.2.1.1).2.1, ← t1] at t5
      rcases le_max_iff.1 t5 with h | h <;> linarith
  have high : (tgt r α c a g).2 ≤ X - below w.1.col g + 1 / 2 := by
    rcases pg' with h | ⟨v, v1, v2, v3, v4⟩
    · rw [h, pg]; linarith
    · obtain ⟨t1, t2, t3⟩ := half v1 v2 v3 v4
      by_contra hcon
      have t5 := le_glide D (i := g) (show v + 1 ≤ a from v2) fun k c1 c2 => v4 k (by omega) c2
      rw [pg, (D.look v3.2.1.1).2.1, ← t1] at t5
      rcases min_le_iff.1 t5 with h | h <;> linarith
  have ef : (tgt r α c a f).2 = X - 1 / 2 := by
    rcases min_choice X (tgt r α c a f).2 with h | h <;> rcases max_choice (X - below w.1.col g) (tgt r α c a g).2 with h' | h' <;>
      rw [h, h'] at key <;> linarith
  have eg : (tgt r α c a g).2 = X - below w.1.col g + 1 / 2 := by
    rcases min_choice X (tgt r α c a f).2 with h | h <;> rcases max_choice (X - below w.1.col g) (tgt r α c a g).2 with h' | h' <;>
      rw [h, h'] at key <;> linarith
  -- both moves are of exactly `1/2`, so none of the two has left its place, and the later *Look* sees the same mixed places
  obtain ⟨v, v1, v2, v3, v4⟩ := pf'.resolve_left fun h => by rw [ef, pf] at h; linarith
  obtain ⟨v', v1', v2', v3', v4'⟩ := pg'.resolve_left fun h => by rw [eg, pg] at h; linarith
  have waitf : ∀ k, v < k → k < a → X ≤ (plc r α c k f).2 := fun k a1 a2 => by
    have t5 := glide_le D (i := f) a2.le fun j c1 c2 => v4 j (by omega) c2
    have t6 := (glide_pt D (i := f) a2.le fun j c1 c2 => v4 j (by omega) c2).1
    rw [pf, ← t6, ef] at t5
    exact (le_max_iff.1 t5).resolve_right (by linarith)
  have restg : ∀ k, v' < k → k < a → (plc r α c k g).2 ≤ X - below w.1.col g := fun k a1 a2 => by
    have t5 := le_glide D (i := g) a2.le fun j c1 c2 => v4' j (by omega) c2
    have t6 := (glide_pt D (i := g) a2.le fun j c1 c2 => v4' j (by omega) c2).1
    rw [pg, ← t6, eg] at t5
    exact (min_le_iff.1 t5).resolve_right (by linarith)
  have clash : ∀ {k y}, m₁ ≤ k → k < a → LastSignal r α c k y → X ≤ (plc r α c k f).2 →
      (plc r α c k g).2 ≤ X - below w.1.col g → False := by
    intro k y a1 a2 hL a3 a4
    have hk := F.team (show s ≤ k by omega) (show k ≤ T by omega)
    obtain ⟨Y, d1, d2, -⟩ := W.level (by omega) (by omega) hL (hN.at ha hk hg) ((ha.same_foll hk).2 hg) ((ha.same_foll hk).2 hf) hfg
    have d1' := (abs_le.1 d1).1
    rw [rg] at d1'
    linarith
  rcases lt_trichotomy v v' with h | h | h
  · refine clash v1' v2' v3' (waitf v' h v2') ?_
    have t5 := le_glide D (i := g) (show v' + 1 ≤ a from v2') fun j c1 c2 => v4' j (by omega) c2
    rw [pg, (D.look v3'.2.1.1).2.1, ← (half v1' v2' v3' v4').1, eg] at t5
    exact (min_le_iff.1 t5).resolve_right (by linarith)
  · exact hfg (looks_same v3.2.1.1 (h ▸ v3'.2.1.1))
  · refine clash v1 v2 v3 ?_ (restg v h v2)
    have t5 := glide_le D (i := f) (show v + 1 ≤ a from v2) fun j c1 c2 => v4 j (by omega) c2
    rw [pf, (D.look v3.2.1.1).2.1, ← (half v1 v2 v3 v4).1, ef] at t5
    exact (le_max_iff.1 t5).resolve_right (by linarith)

/-- **A signal while a last signal is on its way**, five epochs after the start: the one case left is `Waited`. -/
theorem waited {m m₁ m₂ m₃ m₄ t : ℕ} (E₀ : r.Epoch s m) (E₁ : r.Epoch m m₁) (E₂ : r.Epoch m₁ m₂) (E₃ : r.Epoch m₂ m₃)
    (E₄ : r.Epoch m₃ m₄) (h1 : m₄ ≤ t) (h2 : t < T) (Gv : Gives r α c b l t f Ξ) (hO : LastOnWay r α c b s t f Ξ) :
    ∃ g u, s ≤ u ∧ u < t ∧ LastSignal r α c u g ∧ (∀ k, u < k → k < t → ¬ r.Looks k g) ∧ Nearest r α c b t g ∧
      (plc r α c t g).2 = rowOf w.1.col Ξ g ∧ (tgt r α c (u + 1) g).2 < rowOf w.1.col Ξ g ∧
      rowOf w.1.col Ξ g ≤ (plc r α c u g).2 ∧ Waited r α c b l u g Ξ := by
  have F := W.field
  have D := F.duo
  have hn := F.n8
  have e0 := E₀.1
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  have hfo := Gv.reads.own
  have hO' : LastOnWay r α c b m₃ t f Ξ := by
    obtain ⟨g, u, -, u2, u3, u4, u5⟩ := hO
    obtain ⟨v, v1, v2, v3⟩ := Sys.look_in E₄ g
    refine ⟨g, u, ?_, u2, u3, u4, u5⟩
    by_contra hlt
    exact u4 v (by omega) (by omega) v3
  obtain ⟨g, u, Ξ₀, u1, u2, hL, u3, hN, hg, gf, g5, g6, g7, R, c1, c2⟩ := W.way E₀ (by omega) h2.le hO' Gv.foll hfo
  refine ⟨g, u, by omega, u2, hL, u3, hN, g5, g6, g7, ?_⟩
  have hgf : g ≠ f := fun e' => by subst e'; exact lt_irrefl _ gf
  have h := F.team (show s ≤ t by omega) h2.le
  have hu := F.team (show s ≤ u by omega) (show u ≤ T by omega)
  have G := geo_of h D.even (by omega) (D.lead t).1
  have hfH : f ∈ halfOf (plc r α c t) b := mem_half.2 ⟨Gv.foll, hfo⟩
  have hgH : g ∈ halfOf (plc r α c t) b := mem_half.2 ⟨hg, hN.1⟩
  have ρg := G.row g hgH
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = signalFor w.1.col (plc r α c t) b Ξ f := ⟨_, rfl⟩
  have hoff : S₀.1 ≠ b := by rw [hS₀]; exact signal_off F (show s ≤ t by omega) h2.le Gv.foll hfo
  have on : ∀ y : ℝ × ℝ, On (sigA w.1.col (plc r α c t) b f) (sigD w.1.col (plc r α c t) b f) Ξ 1 (y.1 - b) y.2 ↔ y = S₀ :=
    fun y => by rw [on_iff, onWay_one, hS₀]
  have hcu : (plc r α c u l).1 = b := hL.2.2 b l (D.lead u)
  -- how high `g` can be between `u` and `t`
  have fallg : ∀ k, u ≤ k → k ≤ t → rowOf w.1.col Ξ g ≤ (plc r α c k g).2 ∧ (plc r α c k g).2 < rowOf w.1.col Ξ g + 1 / 2 := by
    intro k k1 k2
    have a1 := (abs_le.1 R.own).2
    have a2 := (abs_le.1 R.aim).1
    rcases k1.eq_or_lt with rfl | k1
    · exact ⟨g7, by linarith⟩
    have t1 := glide_le D (i := g) (show u + 1 ≤ k from k1) fun j c1 c2 => u3 j (by omega) (by omega)
    have t2 := glide_le D (i := g) k2 fun j c1 c2 => u3 j (by omega) c2
    have t3 := (glide_pt D (i := g) (show u + 1 ≤ k from k1) fun j c1 c2 => u3 j (by omega) (by omega)).1
    rw [(D.look hL.2.1.1).2.1] at t1
    rw [g5, t3] at t2
    refine ⟨(le_max_iff.1 t2).resolve_right (not_le.2 g6), ?_⟩
    rcases le_max_iff.1 t1 with h | h <;> linarith
  rw [row_at] at fallg
  -- the first time after `u` at which the leader is at the signal point
  have hex : ∃ k, u < k ∧ plc r α c k l = S₀ := ⟨t, u2, by rw [hS₀]; exact Gv.reads.point⟩
  have sp := Nat.find_spec hex
  have mn := fun k => Nat.find_min (H := hex) (m := k)
  have k3 : Nat.find hex ≤ t := Nat.find_min' hex ⟨u2, by rw [hS₀]; exact Gv.reads.point⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = Nat.find hex := ⟨_, rfl⟩
  rw [← hk₀] at sp mn k3
  obtain ⟨k1, k2⟩ := sp
  -- the last *Look* of the leader before it
  obtain ⟨v₀, o1, o2, o3⟩ := Sys.look_in E₃ l
  obtain ⟨a, a1, a2, a3, a4⟩ := last_look (k := k₀) ⟨v₀, o1, by omega, o3⟩
  obtain ⟨-, β, b0, b1, hβ⟩ := glide_pt D (i := l) (show a + 1 ≤ k₀ from a2) fun k d1 d2 => a4 k (by omega) d2
  have hpa := (D.look a3).2.1
  rw [hpa, k2] at hβ
  obtain ⟨X, V⟩ := W.view_at (show s ≤ a by omega) (show a < T by omega) (show s ≤ t by omega) h2.le a3 fun x1 x2 => hoff (by
    rw [hβ]; unfold partWay; simp only; rw [x1, x2]; ring)
  obtain ⟨V1, f₁, hf₁, σ, σ', s0, s1, s0', s1', p1, p2, v1, v2, v3⟩ := id V
  have oS := (on S₀).2 rfl
  have p3 := mix_on (β := β) p1 p2
  rw [← hβ] at p3
  have m0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 s0', mul_nonneg (sub_nonneg.2 b1) s0]
  have m1 : σ + β * (σ' - σ) ≤ 1 := by
    nlinarith [mul_nonneg b0 (sub_nonneg.2 s1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 s1)]
  obtain ⟨x1, x2, x3⟩ := G.circle hf₁ m0 m1 p3 (G.pos f hfH) (G.norm f hfH) (by rw [oS.1, one_mul]) (by rw [oS.2, one_mul])
  have same : Ξ = X → σ + β * (σ' - σ) = 1 ∧ f₁ = f := fun e' => by
    obtain ⟨y1, y2, y3⟩ := x3 e'
    exact ⟨y1, G.inj f₁ hf₁ f hfH y2 y3⟩
  rcases Nat.lt_trichotomy a u with hau | hau | hau
  · -- the leader has looked before `u`
    have hnl : ∀ k, a < k → k < u → ¬ r.Looks k l := fun k d1 d2 => a4 k d1 (by omega)
    have hnu : ¬ r.Looks u l := a4 u hau k1
    have ha := F.team (show s ≤ a by omega) (show a ≤ T by omega)
    have A1 : sigA w.1.col (plc r α c t) b f₁ ≠ 0 :=
      sigA_ne h (D.lead t).1 (mem_half.1 hf₁).1 (mem_half.1 hf₁).2
    obtain ⟨-, γ, g0, g1, hγ⟩ := glide_pt D (i := l) (show a + 1 ≤ u from hau) fun k d1 d2 => a4 k (by omega) (by omega)
    rw [hpa] at hγ
    have p4 := mix_on (β := γ) p1 p2
    rw [← hγ] at p4
    have z1 : σ + γ * (σ' - σ) = 0 := by
      have := p4.1
      rw [hcu, sub_self] at this
      exact (mul_eq_zero.1 this.symm).resolve_right A1
    have z2 : 0 < σ' := by
      refine s0'.lt_of_ne fun h0 => ?_
      -- the target is on the base column, so the leader stays on the column after `u`
      obtain ⟨tl, γ', -, -, hγ'⟩ := glide_pt D (i := l) k1.le fun k d1 d2 => a4 k (by omega) d2
      have tl' := (glide_pt D (i := l) (show a + 1 ≤ u from hau) fun k d1 d2 => a4 k (by omega) (by omega)).1
      have q1 : (tgt r α c (a + 1) l).1 = b := by have := p2.1; rw [← h0, zero_mul] at this; linarith
      refine hoff ?_
      rw [← k2, hγ', tl']; unfold partWay; simp only; rw [hcu, q1]; ring
    have z3 : γ = 0 := by
      have a1 : 0 ≤ (1 - γ) * σ := mul_nonneg (sub_nonneg.2 g1) s0
      have a2 : γ * σ' = 0 := le_antisymm (by linarith) (mul_nonneg g0 z2.le)
      exact (mul_eq_zero.1 a2).resolve_right z2.ne'
    have z4 : σ = 0 := by rw [z3, zero_mul, add_zero] at z1; exact z1
    subst z4
    have pa : plc r α c a l = (b, X) := Prod.ext (by have := p1.1; rw [zero_mul] at this; simp only; linarith)
      (by have := p1.2; rw [zero_mul, sub_zero] at this; exact this)
    have pu : plc r α c u l = (b, X) := by rw [hγ, z3, pa]; unfold partWay; simp
    have hf₁X : (plc r α c a f₁).2 = X := by
      rcases V1 f₁ hf₁ with h1 | h1 | ⟨-, -, h1⟩
      · exact h1
      · exact absurd h1 (v1 z2)
      · refine absurd ?_ A1
        have := h1.1
        rw [pa] at this; simp only [sub_self, one_mul] at this; exact this.symm
    have back : ∀ {y}, y ∈ halfOf (plc r α c t) b → Foll w.1.n (plc r α c a y).1 ∧ Own b (plc r α c a y).1 := fun hy => by
      obtain ⟨y1, y2⟩ := mem_half.1 hy
      exact ⟨(h.same_foll ha).2 y1, by rw [h.same_abs ha y1]; exact y2⟩
    by_cases hfg : f₁ = g
    · subst hfg
      refine ⟨a, X, hau, a3, fun k d1 d2 => a4 k d1 (by omega), pa, pu, hf₁X, lt_of_le_of_ne x1 fun e' => ?_, x2⟩
      exact hgf (same e'.symm).2
    · exfalso
      have gX := v3 (.inr z2) g hgH (hN.2 f₁ (mem_half.1 hf₁).1 (mem_half.1 hf₁).2 hfg)
      exact W.no_mixed E₀ E₁ E₂ a1 hau (by omega) a3 hnl (by rw [pa]) hcu hL (hN.at h ha hg) (back hgH).1 (back hf₁).1 (back hf₁).2
        hfg hf₁X gX
  · have a3' : r.Looks u l := by rw [← hau]; exact a3
    have e' : l = g := looks_same a3' hL.2.1.1
    exact absurd (by rw [e']; exact hL.1) (hu.not_foll (D.lead u))
  · -- the leader has looked after `u`: then it was at the signal point before
    exfalso
    obtain ⟨l1, l2⟩ := fallg a hau.le (by omega)
    have lf := c2 a hau.le (by omega)
    have back : plc r α c a l = S₀ → False := fun e' => mn a a2 ⟨hau, e'⟩
    rcases V1 g hgH with q1 | q1 | ⟨q1, q2, q3⟩
    · linarith
    · obtain ⟨y1, y2⟩ := same (le_antisymm (by linarith) x1)
      have e' : Ξ = X := le_antisymm (by linarith) x1
      subst e'
      subst y2
      rcases V1 f₁ hf₁ with q4 | q4 | ⟨-, -, q4⟩
      · linarith
      · have hσ : σ = 1 := by
          have : σ' ≤ σ := not_lt.1 fun hlt => v1 hlt q4
          nlinarith [mul_nonneg b0 (sub_nonneg.2 this)]
        rw [hσ] at p1
        exact back ((on _).1 p1)
      · exact back ((on _).1 q4)
    · obtain ⟨y1, y2⟩ := G.ray hgH hf₁ one_pos s0 q3 p1
      subst y2
      subst y1
      have hσ' : σ' = 1 := s1'.eq_or_lt.resolve_right fun hlt => by linarith [v2 hlt]
      rw [hσ', sub_self, mul_zero, add_zero] at p3
      have e' := G.at_point hgH p3 (G.pos f hfH) (G.norm f hfH) (by rw [oS.1, one_mul]) (by rw [oS.2, one_mul])
      exact hgf (same e').2

/-- **Equal levels**: if the last signal of the closest follower was read under the same `Ξ`, no signal is given while it is on its
way.  The conclusion is about every rank `k`; the hypothesis `Late` already asks that a closest follower reads its own rank. -/
theorem no_equal {m m₁ m₂ m₃ m₄ t : ℕ} (E₀ : r.Epoch s m) (E₁ : r.Epoch m m₁) (E₂ : r.Epoch m₁ m₂) (E₃ : r.Epoch m₂ m₃)
    (E₄ : r.Epoch m₃ m₄) (h1 : m₄ ≤ t) (h2 : t < T) (Gv : Gives r α c b l t f Ξ) (hO : LastOnWay r α c b s t f Ξ) :
    ∃ g u, s ≤ u ∧ u < t ∧ LastSignal r α c u g ∧ (∀ k, u < k → k < t → ¬ r.Looks k g) ∧ Nearest r α c b t g ∧
      ¬ ∃ k, LastReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ k := by
  obtain ⟨g, u, u1, u2, hL, u3, hN, -, g6, g7, a, X, -, -, -, -, pu, -, x1, x2⟩ := W.waited E₀ E₁ E₂ E₃ E₄ h1 h2 Gv hO
  refine ⟨g, u, u1, u2, hL, u3, hN, fun ⟨k, R⟩ => ?_⟩
  have a1 := abs_le.1 R.own
  have a2 := abs_le.1 R.aim
  have hk : rk (palette w.1.col) (w.1.col g) = k := by
    unfold rowOf row at g6 g7
    unfold row at a1 a2
    have d1 : (rk (palette w.1.col) (w.1.col g) : ℝ) < k + 1 := by linarith [a2.1]
    have d2 : (k : ℝ) < rk (palette w.1.col) (w.1.col g) + 1 := by linarith [a1.2]
    have d1 : rk (palette w.1.col) (w.1.col g) < k + 1 := by exact_mod_cast d1
    have d2 : k < rk (palette w.1.col) (w.1.col g) + 1 := by exact_mod_cast d2
    omega
  subst hk
  rcases R.call g6 g7 b l (W.field.duo.lead u) with h | ⟨j, j1, h⟩ <;> rw [pu] at h <;> simp only at h
  · linarith
  · have : (1 : ℝ) ≤ j := by exact_mod_cast j1
    unfold row at h; linarith

end Late

/-! ## Late in a stretch -/

/-- **Late last signals are read with the own rank**, even `n ≥ 8`: STATED, OPEN.  From `C` epochs on, the closest follower of a half
reads the rank of its own colour in every last signal that it obeys. -/
def LateRank : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ u g b l, m ≤ u → u < T → Leads (plc r α c u) b l → Nearest r α c b u g → LastSignal r α c u g → OwnRank r α c u g

/-- **Late in a stretch it is `Late`** for the half of any given follower, under `LateRight` and `LateRank`. -/
theorem late_of (hR : LateRight) (hK : LateRank) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t b l f, m ≤ t → t ≤ T → Leads (plc r α c t) b l → Foll w.1.n (plc r α c t f).1 → Own b (plc r α c t f).1 →
      ∃ e b' l', Late r α c e b b' l l' m T := by
  obtain ⟨C₁, h1⟩ := hR
  obtain ⟨C₂, h2⟩ := hK
  refine ⟨C₁ + C₂, fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp t b l f a1 a2 hl hf hfo => ?_⟩
  obtain ⟨m₁, E₁, E₁'⟩ := epochs_add C₁ hE
  obtain ⟨m₂, E₂, E₂'⟩ := epochs_add C₂ (show r.EpochsBetween (C₂ + C₁) s m by rwa [Nat.add_comm])
  have := epochs_le E₁'
  have := epochs_le E₂'
  have sm := epochs_le hE
  obtain ⟨e, β, β', p, p', F⟩ := field_of hδ hr hn ho hc hF hyp.1 hyp.2
  have W : Late r α c e β β' p p' m T := ⟨F.mono sm le_rfl,
    fun t f d1 => h1 δ hδ w hn ho hc r hr α c hF s m₁ T E₁ (by omega) hyp t f (by omega),
    fun u g b l d1 => h2 δ hδ w hn ho hc r hr α c hF s m₂ T E₂ (by omega) hyp u g b l (by omega)⟩
  have h := F.team (show s ≤ t by omega) a2
  by_cases hfo' : Own β (plc r α c t f).1
  · obtain rfl := own_unique (F.duo.lead t).1 hl.1 (h.onCol hf) hfo' hfo
    obtain rfl := h.lead_one (F.duo.lead t) hl
    exact ⟨e, β', p', W⟩
  · have hfo'' : Own β' (plc r α c t f).1 := by
      by_contra hno
      exact F.duo.ne (not_own_one (F.duo.lead t).1 (F.duo.lead' t).1 hfo' hno)
    obtain rfl := own_unique (F.duo.lead' t).1 hl.1 (h.onCol hf) hfo'' hfo
    obtain rfl := h.lead_one (F.duo.lead' t) hl
    exact ⟨e, β, p, W.symm⟩

/-- **`LateHeld` does not need `LateClear`**: `LateRight` and `LateRank` give `LateHeld`. -/
theorem lateHeld_of_rank (hR : LateRight) (hK : LateRank) : LateHeld := by
  obtain ⟨C, hW⟩ := late_of hR hK
  obtain ⟨C₁, h1⟩ := hR
  refine ⟨C₁ + (C + 2), fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp t f a1 a2 hf hM hoff => ?_⟩
  obtain ⟨m₁, E₁, E₁'⟩ := epochs_add C₁ hE
  obtain ⟨m₂, E₂, E₂'⟩ := epochs_add (C + 2) (show r.EpochsBetween (C + 2 + C₁) s m by rwa [Nat.add_comm])
  obtain ⟨n₀, E₃, E₄⟩ := epochs_add C E₂
  obtain ⟨n₁, D₁, E₄, -⟩ := Sys.split_epoch E₄
  obtain ⟨n₂, D₂, E₄, -⟩ := Sys.split_epoch E₄
  have := epochs_le E₁'
  have := epochs_le E₂'
  have := epochs_le E₄
  have := epochs_le hE
  have d1 := D₁.1
  have d2 := D₂.1
  obtain ⟨b, l, hl, hfo, R⟩ := h1 δ hδ w hn ho hc r hr α c hF s m₁ T E₁ (by omega) hyp t f (by omega) a2 hf hM hoff
  obtain ⟨e, b', l', W⟩ := hW δ hδ w hn ho hc r hr α c hF s n₀ T E₃ (by omega) hyp t b l f (by omega) a2.le hl hf hfo
  obtain ⟨Ξ, Gv⟩ := W.field.gives_of (by omega) a2 hf hM hoff R
  exact ⟨b, l, Ξ, hl, hfo, Gv, W.held D₁ D₂ (by omega) a2 Gv⟩

/-- **The one case of `LateClear` that is left**, under `LateRight` and `LateRank`: a late signal in the situation `LastOnWay` is only
possible if the leader waited under a lower level (`Waited`); and the last signal was not read under the `Ξ` of the later signal. -/
theorem clear_or_waited (hR : LateRight) (hK : LateRank) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n →
    ¬ Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t f b l Ξ, m ≤ t → t < T → Gives r α c b l t f Ξ → LastOnWay r α c b s t f Ξ →
      ∃ g u, s ≤ u ∧ u < t ∧ LastSignal r α c u g ∧ (∀ k, u < k → k < t → ¬ r.Looks k g) ∧ Nearest r α c b t g ∧
        Waited r α c b l u g Ξ ∧ ¬ ∃ k, LastReads w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ k := by
  obtain ⟨C, hW⟩ := late_of hR hK
  refine ⟨C + 5, fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp t f b l Ξ a1 a2 Gv hO => ?_⟩
  obtain ⟨n₀, E₃, E⟩ := epochs_add C hE
  obtain ⟨n₁, D₁, E, -⟩ := Sys.split_epoch E
  obtain ⟨n₂, D₂, E, -⟩ := Sys.split_epoch E
  obtain ⟨n₃, D₃, E, -⟩ := Sys.split_epoch E
  obtain ⟨n₄, D₄, E, -⟩ := Sys.split_epoch E
  obtain ⟨n₅, D₅, E, -⟩ := Sys.split_epoch E
  have := epochs_le E
  have := epochs_le E₃
  have d1 := D₁.1
  have d2 := D₂.1
  have d3 := D₃.1
  have d4 := D₄.1
  have d5 := D₅.1
  obtain ⟨e, b', l', W⟩ := hW δ hδ w hn ho hc r hr α c hF s n₀ T E₃ (by omega) hyp t b l f (by omega) a2.le Gv.reads.lead Gv.foll
    Gv.reads.own
  have hO' : LastOnWay r α c b n₀ t f Ξ := by
    obtain ⟨g, u, -, u2, u3, u4, u5⟩ := hO
    obtain ⟨v, v1, v2, v3⟩ := Sys.look_in D₅ g
    refine ⟨g, u, ?_, u2, u3, u4, u5⟩
    by_contra hlt
    exact u4 v (by omega) (by omega) v3
  obtain ⟨g, u, u1, u2, hL, u3, hN, -, -, -, hw⟩ := W.waited D₁ D₂ D₃ D₄ D₅ (by omega) a2 Gv hO'
  obtain ⟨g', u', u1', u2', hL', u3', hN', hne⟩ := W.no_equal D₁ D₂ D₃ D₄ D₅ (by omega) a2 Gv hO'
  have h := W.field.team (show n₀ ≤ t by omega) a2.le
  have fo : ∀ {y k}, n₀ ≤ k → k < t → LastSignal r α c k y → Foll w.1.n (plc r α c t y).1 := fun k1 k2 hy =>
    ((W.field.team k1 (by omega)).same_foll h).2 hy.1
  obtain rfl : g' = g := by
    by_contra hx
    exact lt_asymm (hN.2 g' (fo u1' u2' hL') hN'.1 hx) (hN'.2 g (fo u1 u2 hL) hN.1 (Ne.symm hx))
  obtain rfl : u' = u := by
    rcases Nat.lt_trichotomy u' u with hx | hx | hx
    · exact absurd hL.2.1.1 (u3' u hx u2)
    · exact hx
    · exact absurd hL'.2.1.1 (u3 u' hx u2')
  exact ⟨g', u', by omega, u2, hL, u3, hN, hw, hne⟩

/-- **No late last signal while the leader waited under a lower level**, even `n ≥ 8`: STATED, OPEN.  This is what is left of
`LateClear` under `LateRight` and `LateRank`. -/
def LateWait : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ t f b l Ξ, m ≤ t → t < T → Gives r α c b l t f Ξ → LastOnWay r α c b s t f Ξ →
    ∀ g u, u < t → LastSignal r α c u g → (∀ k, u < k → k < t → ¬ r.Looks k g) → Nearest r α c b t g → ¬ Waited r α c b l u g Ξ

/-- `LateRight`, `LateRank` and `LateWait` give `LateClear`. -/
theorem lateClear_of (hR : LateRight) (hK : LateRank) (hW : LateWait) : LateClear := by
  obtain ⟨C, h1⟩ := clear_or_waited hR hK
  obtain ⟨C', h2⟩ := hW
  refine ⟨C + C', fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp t f b l Ξ a1 a2 Gv hO => ?_⟩
  obtain ⟨m₁, E₁, E₁'⟩ := epochs_add C hE
  obtain ⟨m₂, E₂, E₂'⟩ := epochs_add C' (show r.EpochsBetween (C' + C) s m by rwa [Nat.add_comm])
  have := epochs_le E₁'
  have := epochs_le E₂'
  obtain ⟨g, u, -, u2, hL, u3, hN, hw, -⟩ :=
    h1 δ hδ w hn ho hc r hr α c hF s m₁ T E₁ (by omega) hyp t f b l Ξ (by omega) a2 Gv hO
  exact h2 δ hδ w hn ho hc r hr α c hF s m₂ T E₂ (by omega) hyp t f b l Ξ (by omega) a2 Gv hO g u u2 hL u3 hN hw

end runs

end SevenLateClear

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
