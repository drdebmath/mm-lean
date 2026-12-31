module

public import MobilityMatters.Survey.Separation.Async.SevenSpan

@[expose] public section

/-!
# Seventh revision for `separation/async`: `FirstTargets`, reduced to two kinds of late *Looks*

Hub task 7170.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenSpan.FirstTargets` is neither proved nor refuted here.**  It is proved to be equivalent to two statements about
single late *Looks*; every other *Look* before the first complete break is proved to stay in the range.

| source | Lean | status |
|---|---|---|
| ours, on pp. 187-188: before the first complete break the followers' targets stay in their range | `SevenSpan.FirstTargets` by `SevenFirstTargets.firstTargets_iff` | PROVED (CONDITIONAL: `LowLooks`, `HighLooks`); by the equivalence neither can be spared; `LowLooks` is false, so `FirstTargets` is |
| open part 1: a *Look* when **all** followers are more than `3/10` below the start, and a leader is off its base column at such a height, or the robot itself is more than `κ + 3/10` below | `SevenFirstTargets.LowLooks` | REFUTED: `not_lowLooks` (`Async/SevenLowLooks.lean`, task 7190) |
| open part 2: a *Look* of a follower that is already above the start | `SevenFirstTargets.HighLooks` | PROVED in `Async/SevenLateLooks.lean` (`highLooks`, task 7180) |
| p. 188, signals: a leader that shows a signal under `Ξ` while the places are sound has every follower, of both halves, at most at `Ξ` | `SevenFirstTargets.signal_top` | PROVED |
| one *Look* of a follower, every rule but the complete break | `SevenFirstTargets.follower_look` | PROVED, no hypothesis on the run |
| the lower bound, as long as one follower is at most `3/10` below the start | `SevenFirstTargets.low_of_top` | PROVED (CONDITIONAL on this property of the run) |
| the upper bound, as long as no follower is above the start | `SevenFirstTargets.high_of_low` | PROVED (CONDITIONAL on this property of the run) |
| `Span` | `SevenFirstTargets.span_of_looks` | PROVED (CONDITIONAL: `LowLooks`, `HighLooks`, `SevenSpan.TrueBreaks`); `LowLooks` and `Span` are false |
| `PhiDrops` (false), `FewReturns`, `RowOver`, `OverClean` | | not used here |

`κ` is the number of colours; heights are in grid units.

## Why

A follower obeys a signal only if the gate is open, that is, if the places are sound for some `Ξ'` (and some colours of the
leaders).  The leader that signals under `Ξ` is on the circle of radius `1/3` about `(b, Ξ)`; in sound places it is also in
the disc of radius `1/3` about `(b, Ξ')`, on the same vertical line and below both centres.  So `Ξ' ≤ Ξ`
(`reach_le`).  In sound places no follower is above `Ξ'`.  So **a signal sends a follower at most `κ + 1/2` below the highest
follower**, and a second, lower service needs *all* followers, of both halves, to be low already.  A last signal moves a
robot by at most `1/2`, and only while all leaders are on their base columns.

## What is left (a flat list)

1. `LowLooks`, signals: when all followers are more than `3/10` below the start, no leader inside its base shows, at such a
   height, a signal that sends a follower below the range.  **By hand**: a leader that has served its half sees a follower
   more than `3/4` below and goes out, not down; a leader that is pending on its way down keeps its abscissa, so it can serve
   one follower only.  The step that is missing in Lean: this is an argument over the history of a leader.
2. `LowLooks`, last signals: the `Ξ` that is read then is not more than `1/20` below the start.  By hand: at most one
   follower for each leader is called, so the other followers keep `Ξ`.
3. `HighLooks`: a follower that has risen above the start is not called up again from a higher row.  By hand, as in 2.

## Search: evidence, not a proof

Own C++ program with the literal rule, **doubles, tolerance `10⁻⁷`, not exact arithmetic**, about 19 CPU-minutes, 24 runs,
`n = 5, 6, 7` and `8`, two and three colours; idle starts that are frames; for `n = 6` with two colours also the start of
`SevenPhi.bad_run` and its neighbours.  Comparisons that fell between `10⁻¹¹` and `10⁻⁵`: at most 12 in a run.

* Deepest target of a follower: `κ + 3/4` below the start (`n = 5, 7`), `κ + 1/2` (`n = 6`); allowed `κ + 4/5`.  No hit.
* **The upper half was hardly tested**: no target above the highest robot of a start was reached.
* **Controls**: sixth revision, `16.75` and `15.75` below the start (`n = 5, 6`); the transient homecoming of task 7160 is
  found again.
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

namespace SevenFirstTargets

open SevenSpan (Look Event plc tgt Complete FirstTargets TrueBreaks)

/-! ## The `Ξ` of a signal in sound places -/

section signals

variable {n m : ℕ} {K : Finset (Fin m)} {S : GridView m} {b Ξ Ξ' : ℝ}

/-- A signal point is at an angle strictly between `0` and `π/2` below `(b, Ξ)`, at the distance `1/3`. -/
theorem signal_form {κ k : ℕ} {v : ℝ} (hb : Base n b) (hv : OnCol n v) (ho : Own b v) (hf : Foll n v) (k1 : 1 ≤ k)
    (k2 : k ≤ κ) (Ξ : ℝ) : ∃ s θ : ℝ, (s = 1 ∨ s = -1) ∧ (0 < θ ∧ θ < Real.pi / 2) ∧
      sig n κ b Ξ v k = (b + s * (Real.cos θ / 3), Ξ - Real.sin θ / 3) := by
  obtain ⟨i, s, hi, hi2, hs, rfl⟩ := col_offset hb hv ho hf
  exact ⟨s, theta n κ i k, hs, theta_mem hi hi2 k1 k2, sig_eval n κ b Ξ k hi hs⟩

/-- **A place on the circle about `(b, Ξ)` that a service under `Ξ'` allows has `Ξ' ≤ Ξ`.** -/
theorem reach_le {L : ℝ × ℝ} (hr : Reach n K S b Ξ' L) {s θ : ℝ} (hs : s = 1 ∨ s = -1) (h0 : 0 < θ) (h1 : θ < Real.pi / 2)
    (e1 : L.1 = b + s * (Real.cos θ / 3)) (e2 : L.2 = Ξ - Real.sin θ / 3) : Ξ' ≤ Ξ := by
  have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have d0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  rcases hr with rfl | ⟨q, -, -, -, ⟨t, t0, t1, a1, a2⟩, -⟩
  · exfalso
    change b = _ at e1
    rcases hs with rfl | rfl <;> linarith
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ang n K.card b q.1.1 (rk K q.2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = Real.sign (q.1.1 - b) := ⟨_, rfl⟩
  have b1 : L.1 - b = t * (g * (Real.cos φ / 3)) := by
    rw [a1]; unfold sigOf sig; rw [← hφ, ← hg]; ring
  have b2 : L.2 - Ξ' = -(t * (Real.sin φ / 3)) := by
    rw [a2]; unfold sigOf sig; rw [← hφ]; ring
  have g2 : g ^ 2 ≤ 1 := by
    rw [hg]; rcases Real.sign_apply_eq (q.1.1 - b) with h | h | h <;> rw [h] <;> norm_num
  have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have k1 : s * Real.cos θ = t * g * Real.cos φ := by linarith
  have k2 : Real.sin θ < t * Real.sin φ := by linarith
  have m1 : Real.cos θ ^ 2 ≤ t ^ 2 * Real.cos φ ^ 2 := by
    calc Real.cos θ ^ 2 = (s * Real.cos θ) ^ 2 := by rw [mul_pow, s2, one_mul]
      _ = g ^ 2 * (t * Real.cos φ) ^ 2 := by rw [k1]; ring
      _ ≤ 1 * (t * Real.cos φ) ^ 2 := mul_le_mul_of_nonneg_right g2 (sq_nonneg _)
      _ = _ := by ring
  have m2 : Real.sin θ ^ 2 < (t * Real.sin φ) ^ 2 := by nlinarith
  have m3 := Real.sin_sq_add_cos_sq θ
  have m4 : t ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) = t ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  nlinarith

/-- **In sound places a leader at a signal point for `Ξ` has no follower above `Ξ`**, in either half. -/
theorem signal_top (hS : Sound n K S) (hb : Base n b) {l q : (ℝ × ℝ) × Fin m} (hl : l ∈ S) (hw : Wide l.1.1 b) {s θ : ℝ}
    (hs : s = 1 ∨ s = -1) (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (e1 : l.1.1 = b + s * (Real.cos θ / 3))
    (e2 : l.1.2 = Ξ - Real.sin θ / 3) (hq : q ∈ S) (hf : Foll n q.1.1) : q.1.2 ≤ Ξ := by
  have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hq0 : (0 : ℝ) ≤ rk K q.2 := Nat.cast_nonneg _
  have hx : l.1.1 ≠ b := by rw [e1]; rcases hs with rfl | rfl <;> intro h <;> linarith
  obtain ⟨-, Ξ', ⟨-, hg, hlead⟩ | ⟨-, hlead⟩⟩ := hS
  · refine le_trans ?_ (reach_le (hlead b hb l hl hw) hs h0 h1 e1 e2)
    rcases hg q hq hf with (e | e) | ⟨_, -, -, ⟨-, h⟩, -⟩
    · exact e.le
    · rw [show q.1.2 = row Ξ' (rk K q.2) from e]; unfold row; linarith
    · exact h.le
  · rcases hlead b hb l hl hw with ⟨-, e, -⟩ | e | ⟨e, -⟩ | ⟨hr, h | ⟨-, e, -⟩⟩
    · exact absurd e hx
    · exact absurd (congrArg Prod.fst e) hx
    · exact absurd e hx
    · refine le_trans ?_ (reach_le h hs h0 h1 e1 e2)
      rw [show q.1.2 = row Ξ' (rk K q.2) from hr q hq hf]; unfold row; linarith
    · exact absurd e hx

end signals

/-! ## One *Look* of a follower -/

section states

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {z : ℝ × ℝ}

/-- **One *Look* of a follower while the break is not complete.**  Its new target is its place; or it obeys a signal under
some `Ξ`: a leader off its base column is at most `1/3` below `Ξ`, no follower is above `Ξ`, and the target is at most
`κ + 1/2` below `Ξ` and not above the robot; or all leaders are on their base columns, the target is at most `1/2` from the
robot, and all followers are at least `5/4` below the `Ξ` that is read. -/
theorem follower_look (_hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hi : Inner n (x i).1) (hL : Look col x i z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) :
    z = x i ∨
    (∃ b l Ξ, Leads x b l ∧ (x l).1 ≠ b ∧ (Ξ - 1 / 3 ≤ (x l).2 ∧ (x l).2 < Ξ) ∧ (∀ g, Inner n (x g).1 → (x g).2 ≤ Ξ) ∧
      Ξ - (palette col).card - 1 / 2 ≤ z.2 ∧ z.2 ≤ (x i).2) ∨
    ((∀ b l, Leads x b l → (x l).1 = b) ∧ ((x i).2 - 1 / 2 ≤ z.2 ∧ z.2 ≤ (x i).2 + 1 / 2) ∧
      ∃ Ξ, (∀ g, Inner n (x g).1 → (x g).2 ≤ Ξ - 5 / 4) ∧ ((x i).2 ≤ z.2 ∨ Ξ - (palette col).card - 3 / 4 ≤ z.2)) := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have stay : t = ((x i).1, 0) → partWay (x i) (t.1, t.2 + (x i).2) β = x i := fun h => by
    rw [h]; exact SevenSpan.way_self (x i) β
  have ez : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * t.2 := by unfold partWay; simp only; ring
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact .inl (stay ht)
  · exact absurd hi hu
  · exfalso
    obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff hA).1 hW'
    refine hW ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2 ⟨fun b j hl => ⟨(h1 b j hl).1, ?_⟩, fun j hj => ?_⟩⟩
    · linarith [(h1 b j hl).2]
    · linarith [h2 j hj]
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd hi hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  have rk1 : ∀ {a : Fin m}, a ∈ palette col → (1 : ℝ) ≤ rk (palette col) a := fun h => by exact_mod_cast rk_pos h
  have rk2 : ∀ a : Fin m, (rk (palette col) a : ℝ) ≤ (palette col).card := fun a => by exact_mod_cast rk_le _ a
  rcases ht with ⟨-, ⟨-, b, hb, l, hl, hnear, Ξ, k, ⟨hsig, k1, k2, ho, hfo, -⟩, hr, h0, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨hno, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · -- a signal
    right; left
    have hl' := hin l hl
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    have hcol : OnCol n (x i).1 := by
      rcases hc i with ⟨hb', hw'⟩ | ⟨-, e'⟩
      · exact absurd hw' (hi _ hb')
      · exact ⟨e i, (e i).isLt, e'⟩
    obtain ⟨s, θ, hs1, ⟨θ0, θ1⟩, hform⟩ := signal_form hb hcol ho hfo k1 k2 Ξ
    have hL := hsig.trans hform
    have e1 : (x j).1 = b + s * (Real.cos θ / 3) := congrArg Prod.fst hL
    have e2 : (x j).2 - (x i).2 = Ξ - Real.sin θ / 3 := congrArg Prod.snd hL
    have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, θ1⟩
    have d0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi θ0 (by linarith [Real.pi_pos])
    have d1 := Real.sin_le_one θ
    have hw : Wide (x j).1 b := wide_of_near hnear
    have k2' : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    refine ⟨b, j, Ξ + (x i).2, ⟨hb, hw⟩, ?_, ⟨by linarith, by linarith⟩, fun g hg => ?_, ?_, ?_⟩
    · rw [e1]; rcases hs1 with rfl | rfl <;> intro h <;> linarith
    · by_cases hgi : g = i
      · subst hgi; linarith
      · have := signal_top (Ξ := Ξ) hS hb hl' hw hs1 θ0 θ1 e1 e2 (hin _ (hQ.mem hgi)) hg.foll
        change (x g).2 - (x i).2 ≤ Ξ at this
        linarith
    · rw [ez, ht]
      change _ ≤ (x i).2 + β * row Ξ k
      have : row Ξ k ≤ β * row Ξ k := by nlinarith
      unfold row at this ⊢
      linarith
    · rw [ez, ht]
      change (x i).2 + β * row Ξ k ≤ _
      nlinarith
  · exact .inl (stay ht)
  · exact .inl (stay ht)
  · -- a last signal, or back to the row
    have hown := (hR.1.1.2.1 _ (Finset.mem_insert_self _ _) hi.foll).1
    have p1 := abs_le.1 hown
    change -(1 / 4) ≤ (0 : ℝ) - row Ξ (rk (palette col) c') ∧ (0 : ℝ) - row Ξ (rk (palette col) c') ≤ 1 / 4 at p1
    have r1 := rk1 hc'
    have r2 := rk2 c'
    have tops : ∀ g, Inner n (x g).1 → (x g).2 ≤ Ξ + (x i).2 - 5 / 4 := fun g hg => by
      by_cases hgi : g = i
      · subst hgi; unfold row at p1; linarith [p1.2]
      · have a := (abs_le.1 (hR.1.1.2.1 _ (Finset.mem_insert_of_mem (hQ.mem hgi)) hg.foll).1).2
        change (x g).2 - (x i).2 - row Ξ (rk (palette col) (col g)) ≤ 1 / 4 at a
        have := rk1 (mem_palette col g)
        unfold row at a
        linarith
    have key : ∀ τ : ℝ, t = ((x i).1, τ) → (-(1 / 2) ≤ τ ∧ τ ≤ 1 / 2) → Ξ - (palette col).card - 3 / 4 ≤ τ →
        ((x i).2 - 1 / 2 ≤ (x i).2 + β * t.2 ∧ (x i).2 + β * t.2 ≤ (x i).2 + 1 / 2) ∧
          ((x i).2 ≤ (x i).2 + β * t.2 ∨ Ξ + (x i).2 - (palette col).card - 3 / 4 ≤ (x i).2 + β * t.2) := by
      rintro τ rfl ⟨t0, t1⟩ t2
      simp only
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      rcases le_total 0 τ with h | h
      · exact .inl (by nlinarith)
      · exact .inr (by nlinarith)
    refine or_iff_not_imp_left.2 fun hmove => .inr ⟨fun b l hl => ?_, ?_⟩
    · by_contra hne
      have hli : l ≠ i := fun h => hi b hl.1 (h ▸ hl.2)
      exact hno ⟨b, hl.1, _, hQ.mem hli, hl.2, hne⟩
    have fin : ((x i).2 - 1 / 2 ≤ (x i).2 + β * t.2 ∧ (x i).2 + β * t.2 ≤ (x i).2 + 1 / 2) ∧
        ((x i).2 ≤ (x i).2 + β * t.2 ∨ Ξ + (x i).2 - (palette col).card - 3 / 4 ≤ (x i).2 + β * t.2) := by
      rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨-, ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
      · exact absurd (stay ht) hmove
      · refine key _ ht ⟨by linarith [p1.2], by linarith [p1.1]⟩ ?_
        unfold row; linarith
      · refine key _ ht ⟨by linarith [p1.2], by linarith [p1.1]⟩ ?_
        unfold row; linarith
      · exact absurd (stay ht) hmove
      · refine key _ ht ⟨by linarith [p1.2], by linarith [p1.1]⟩ ?_
        unfold row; linarith
    rw [ez]
    exact ⟨fin.1, Ξ + (x i).2, tops, fin.2⟩
  · exact .inl (stay ht)

end states

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- Up to time `t` no state is clean and no break is complete. -/
def Early (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∀ s ≤ t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s

/-- At time `t` **all followers** are more than `3/10` grid unit below the height `lo`, and a leader is off its base column at
such a height, or all leaders are on their base columns and the robot `i` is more than `κ + 3/10` below `lo`. -/
def LowState (r : SepERun (axesAt δ) program w.1 w.junk) (α c lo : ℝ) (t : ℕ) (i : Fin w.1.n) : Prop :=
  (∀ f, Inner w.1.n (plc r α c t f).1 → r.posAt t f 1 < lo - 3 / 10 * α) ∧
  ((∃ b l, Leads (plc r α c t) b l ∧ (plc r α c t l).1 ≠ b ∧ r.posAt t l 1 < lo - 3 / 10 * α) ∨
    (∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b) ∧
      r.posAt t i 1 < lo - ((palette w.1.col).card + 3 / 10) * α)

/-- Followers keep a convex range of heights, for places and targets, if every new target of a *Look* is in it. -/
theorem range_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) {I : ℝ → Prop}
    (hI : ∀ p q β, I p → I q → 0 ≤ β → β ≤ 1 → I (p + β * (q - p)))
    (h0 : ∀ i, I (plc r α c 0 i).2 ∧ I (tgt r α c 0 i).2) {T : ℕ}
    (hL : ∀ t < T, ∀ i, Inner w.1.n (plc r α c t i).1 → I (plc r α c t i).2 → aimAt r (t + 1) i ≠ aimAt r t i →
      Look w.1.col (plc r α c t) i (tgt r α c (t + 1) i) → I (tgt r α c (t + 1) i).2) :
    ∀ t ≤ T, ∀ f, Inner w.1.n (plc r α c t f).1 → I (plc r α c t f).2 ∧ I (tgt r α c t f).2 := by
  intro t
  induction t with
  | zero => exact fun _ f _ => h0 f
  | succ t ih =>
    intro ht f hf
    have hFr := p2_frame δ hδ w r hr hn h2 α c 0 hF t (Nat.zero_le t)
    obtain ⟨-, e, he⟩ := id hFr
    have hc : ∀ j, FCol w.1.n (e j) (plc r α c t j).1 := fun j => (he j).1
    have hf' := SevenSpan.inner_same hn (SevenSpan.cells_succ hr hn hFr he) hc hf
    have a := ih (by omega) f hf'
    rcases SevenSpan.run_units hr hn h2 hFr with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, hi, hx, hy, hK⟩
    · rw [hx, hy]; exact a
    · rw [hy]
      refine ⟨?_, a.2⟩
      by_cases hfi : f = i
      · subst hfi; rw [hx]; exact hI _ _ β a.1 a.2 b0 b1
      · rw [hj f hfi]; exact a.1
    · rw [hx]
      refine ⟨a.1, ?_⟩
      by_cases hfi : f = i
      · subst hfi
        by_cases hch : aimAt r (t + 1) f = aimAt r t f
        · have : tgt r α c (t + 1) f = tgt r α c t f := congrArg (spot w.1.n α c 0) hch
          rw [this]; exact a.2
        · exact hL t (by omega) f hf' a.1 hch hK
      · rw [hy f hfi]; exact a.2

/-- Heights in the plane and in grid units. -/
theorem height_eq (hα : 0 < α) (c : ℝ) (n : ℕ) (q : P) : q 1 = α * (spot n α c 0 q).2 := by
  show q 1 = α * ((q 1 - 0) / α)
  rw [sub_zero, mul_div_cancel₀ _ hα.ne']

theorem start_framed (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) : Framed α c (r.posAt 0) (aimAt r 0) ∧ aimAt r 0 = r.posAt 0 := by
  have hg : aimAt r 0 = w.1.start := by rw [← start_at hr]; rfl
  rw [start_at hr, hg]
  exact ⟨framed_of_vert hn hF fun _ => rfl, rfl⟩

/-- **The lower bound**, if every *Look* in a low state keeps it. -/
theorem low_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {lo : ℝ} (h0 : ∀ i, lo ≤ w.1.start i 1) {T : ℕ}
    (hT : ∀ s < T, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s)
    (hL : ∀ t < T, ∀ i, Inner w.1.n (plc r α c t i).1 → aimAt r (t + 1) i ≠ aimAt r t i → LowState r α c lo t i →
      lo - ((palette w.1.col).card + 4 / 5) * α ≤ aimAt r (t + 1) i 1) (f : Fin w.1.n)
    (hf : Inner w.1.n (plc r α c T f).1) : lo - ((palette w.1.col).card + 4 / 5) * α ≤ aimAt r T f 1 := by
  have hα := hF.1
  obtain ⟨hFr0, h00⟩ := start_framed hr hn hF
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (palette w.1.col).card := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact Nat.cast_nonneg _
  obtain ⟨L, rfl⟩ : ∃ L, lo = α * L := ⟨lo / α, (mul_div_cancel₀ _ hα.ne').symm⟩
  have pl : ∀ t i, r.posAt t i 1 = α * (plc r α c t i).2 := fun t i => height_eq hα c _ _
  have ta : ∀ t i, aimAt r t i 1 = α * (tgt r α c t i).2 := fun t i => height_eq hα c _ _
  have up : ∀ {a q : ℝ}, α * L - (κ + a) * α ≤ α * q ↔ L - κ - a ≤ q := fun {a q} => by
    rw [show α * L - (κ + a) * α = α * (L - κ - a) by ring]
    exact ⟨fun h => le_of_mul_le_mul_left h hα, fun h => mul_le_mul_of_nonneg_left h hα.le⟩
  have dn : ∀ {a q : ℝ}, q < L - a → α * q < α * L - a * α := fun {a q} h => by
    rw [show α * L - a * α = α * (L - a) by ring]; exact mul_lt_mul_of_pos_left h hα
  rw [← hκ] at hL ⊢
  rw [ta, up]
  refine (range_run (I := fun v => L - κ - 4 / 5 ≤ v) hδ hr hn h2 hFr0 (fun p q β hp hq b0 b1 => ?_) (fun i => ?_)
    (fun t ht i hi hp hch hK => ?_) T le_rfl f hf).2
  · nlinarith [mul_nonneg b0 (sub_nonneg.2 hq), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hp)]
  · have a : L ≤ (plc r α c 0 i).2 := by
      have := h0 i
      rw [← start_at hr, pl] at this
      exact le_of_mul_le_mul_left this hα
    have e1 : tgt r α c 0 i = plc r α c 0 i := by unfold tgt plc; rw [h00]
    rw [e1]
    constructor <;> linarith
  · have hFr := p2_frame δ hδ w r hr hn h2 α c 0 hFr0 t (Nat.zero_le t)
    obtain ⟨-, e, he⟩ := id hFr
    by_contra hbad
    have bad : ¬ LowState r α c (α * L) t i := fun h => hbad (up.1 (by rw [← ta]; exact hL t ht i hi hch h))
    rw [not_le] at hbad
    have low : ∀ {Ξ : ℝ}, Ξ - κ - 1 / 2 ≤ (tgt r α c (t + 1) i).2 → (∀ g, Inner w.1.n (plc r α c t g).1 →
        (plc r α c t g).2 ≤ Ξ) → ∀ g, Inner w.1.n (plc r α c t g).1 → r.posAt t g 1 < α * L - 3 / 10 * α :=
      fun h1 h3 g hg => by rw [pl]; exact dn (by linarith [h3 g hg])
    rcases follower_look (x := plc r α c t) hn (fun j => (he j).1) hi hK (hT t ht).2 with
      e1 | ⟨b, l, Ξ, hl, hne, ⟨-, a2⟩, a3, a4, -⟩ | ⟨a1, ⟨a2, -⟩, Ξ, a3, a4⟩
    · rw [e1] at hbad; exact absurd hbad (not_lt.2 hp)
    · rw [← hκ] at a4
      exact bad ⟨low a4 a3, .inl ⟨b, l, hl, hne, by rw [pl]; exact dn (by linarith)⟩⟩
    · rw [← hκ] at a4
      have a5 : Ξ - κ - 3 / 4 ≤ (tgt r α c (t + 1) i).2 := a4.resolve_left fun h => by linarith
      refine bad ⟨low (Ξ := Ξ - 5 / 4) (by linarith) a3, .inr ⟨a1, ?_⟩⟩
      rw [pl, ← hκ]
      exact dn (by linarith)

/-- **The upper bound**, if every *Look* of a follower above the start keeps it. -/
theorem high_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {hi : ℝ} (h0 : ∀ i, w.1.start i 1 ≤ hi) {T : ℕ}
    (hT : ∀ s < T, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s)
    (hL : ∀ t < T, ∀ i, Inner w.1.n (plc r α c t i).1 → aimAt r (t + 1) i ≠ aimAt r t i → hi < r.posAt t i 1 →
      aimAt r (t + 1) i 1 ≤ hi + 1 / 2 * α) (f : Fin w.1.n)
    (hf : Inner w.1.n (plc r α c T f).1) : aimAt r T f 1 ≤ hi + 1 / 2 * α := by
  have hα := hF.1
  obtain ⟨hFr0, h00⟩ := start_framed hr hn hF
  obtain ⟨B, rfl⟩ : ∃ B, hi = α * B := ⟨hi / α, (mul_div_cancel₀ _ hα.ne').symm⟩
  have pl : ∀ t i, r.posAt t i 1 = α * (plc r α c t i).2 := fun t i => height_eq hα c _ _
  have ta : ∀ t i, aimAt r t i 1 = α * (tgt r α c t i).2 := fun t i => height_eq hα c _ _
  have up : ∀ {q : ℝ}, α * q ≤ α * B + 1 / 2 * α ↔ q ≤ B + 1 / 2 := fun {q} => by
    rw [show α * B + 1 / 2 * α = α * (B + 1 / 2) by ring]
    exact ⟨fun h => le_of_mul_le_mul_left h hα, fun h => mul_le_mul_of_nonneg_left h hα.le⟩
  rw [ta, up]
  refine (range_run (I := fun v => v ≤ B + 1 / 2) hδ hr hn h2 hFr0 (fun p q β hp hq b0 b1 => ?_) (fun i => ?_)
    (fun t ht i hi hp hch hK => ?_) T le_rfl f hf).2
  · nlinarith [mul_nonneg b0 (sub_nonneg.2 hq), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hp)]
  · have a : (plc r α c 0 i).2 ≤ B := by
      have := h0 i
      rw [← start_at hr, pl] at this
      exact le_of_mul_le_mul_left this hα
    have e1 : tgt r α c 0 i = plc r α c 0 i := by unfold tgt plc; rw [h00]
    rw [e1]
    constructor <;> linarith
  · have hFr := p2_frame δ hδ w r hr hn h2 α c 0 hFr0 t (Nat.zero_le t)
    obtain ⟨-, e, he⟩ := id hFr
    by_cases hB : (plc r α c t i).2 ≤ B
    swap
    · refine up.1 ?_
      rw [← ta]
      refine hL t ht i hi hch ?_
      rw [pl]; exact mul_lt_mul_of_pos_left (not_le.1 hB) hα
    rcases follower_look (x := plc r α c t) hn (fun j => (he j).1) hi hK (hT t ht).2 with
      e1 | ⟨-, -, -, -, -, -, -, -, a5⟩ | ⟨-, ⟨-, a2⟩, -⟩
    · show (tgt r α c (t + 1) i).2 ≤ _; rw [e1]; exact hp
    · exact a5.trans hp
    · show (tgt r α c (t + 1) i).2 ≤ _; linarith

/-- **The lower bound as long as one follower is at most `3/10` below the start**, no open statement used. -/
theorem low_of_top (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {lo : ℝ} (h0 : ∀ i, lo ≤ w.1.start i 1) {T : ℕ}
    (hT : ∀ s < T, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s)
    (htop : ∀ s < T, ∃ f, Inner w.1.n (plc r α c s f).1 ∧ lo - 3 / 10 * α ≤ r.posAt s f 1) (f : Fin w.1.n)
    (hf : Inner w.1.n (plc r α c T f).1) : lo - ((palette w.1.col).card + 4 / 5) * α ≤ aimAt r T f 1 :=
  low_run hδ hr hn h2 hF h0 hT (fun t ht _ _ _ h => by
    obtain ⟨g, hg, hh⟩ := htop t ht
    exact absurd (h.1 g hg) (not_lt.2 hh)) f hf

/-- **The upper bound as long as no follower is above the start**, no open statement used. -/
theorem high_of_low (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {hi : ℝ} (h0 : ∀ i, w.1.start i 1 ≤ hi) {T : ℕ}
    (hT : ∀ s < T, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s)
    (htop : ∀ s < T, ∀ f, Inner w.1.n (plc r α c s f).1 → r.posAt s f 1 ≤ hi) (f : Fin w.1.n)
    (hf : Inner w.1.n (plc r α c T f).1) : aimAt r T f 1 ≤ hi + 1 / 2 * α :=
  high_run hδ hr hn h2 hF h0 hT (fun t ht i hi' _ h => absurd h (not_lt.2 (htop t ht i hi'))) f hf

end runs

/-! ## The two open parts, and the equivalence -/

/-- **Part 1**, REFUTED (`SevenLowLooks.not_lowLooks`): before the first clean state and the first complete break, a *Look* in
a low state
(`LowState`: all followers are more than `3/10` below the start, and so on) gives no target below the range. -/
def LowLooks : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ lo : ℝ, (∀ i, lo ≤ w.1.start i 1) →
  ∀ t, Early r α c t → ∀ i, Inner w.1.n (plc r α c t i).1 → aimAt r (t + 1) i ≠ aimAt r t i → LowState r α c lo t i →
    lo - ((palette w.1.col).card + 4 / 5) * α ≤ aimAt r (t + 1) i 1

/-- **Part 2**, PROVED in `Async/SevenLateLooks.lean` (`highLooks`): before the first clean state and the first complete break, a *Look* of a follower that is
above the start gives no target more than `1/2` above the start. -/
def HighLooks : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ hi : ℝ, (∀ i, w.1.start i 1 ≤ hi) →
  ∀ t, Early r α c t → ∀ i, Inner w.1.n (plc r α c t i).1 → aimAt r (t + 1) i ≠ aimAt r t i → hi < r.posAt t i 1 →
    aimAt r (t + 1) i 1 ≤ hi + 1 / 2 * α

/-- A height below and a height above all robots of a team. -/
theorem heights_bound {n : ℕ} (p : Fin n → P) : ∃ a b : ℝ, ∀ i, a ≤ p i 1 ∧ p i 1 ≤ b := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun i => p i 1).bddAbove
  obtain ⟨a, ha⟩ := (Set.finite_range fun i => p i 1).bddBelow
  exact ⟨a, b, fun i => ⟨ha ⟨i, rfl⟩, hb ⟨i, rfl⟩⟩⟩

/-- **`FirstTargets` is equivalent to the two open parts.** -/
theorem firstTargets_iff : FirstTargets ↔ LowLooks ∧ HighLooks := by
  have later : ∀ {δ : ℝ} (_ : 0 < δ) {w : SepWorld} (_ : 5 ≤ w.1.n) (_ : ∃ i j, w.1.col i ≠ w.1.col j)
      {r : SepERun (axesAt δ) program w.1 w.junk} (_ : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
      (_ : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {t : ℕ} {i : Fin w.1.n},
      Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c (t + 1) i).1 := by
    intro δ hδ w hn h2 r hr α c hF t i hi
    have hFr := p2_frame δ hδ w r hr hn h2 α c 0 (start_framed hr hn hF).1 t (Nat.zero_le t)
    obtain ⟨-, e, he⟩ := id hFr
    have hc : ∀ j, FCol w.1.n (e j) (plc r α c t j).1 := fun j => (he j).1
    exact SevenSpan.inner_same hn hc (SevenSpan.cells_succ hr hn hFr he) hi
  constructor
  · intro h
    refine ⟨fun δ hδ w hn h2 r hr α c hF lo h0 t hE i hi _ _ => ?_, fun δ hδ w hn h2 r hr α c hF hi h0 t hE i hin _ _ => ?_⟩
    · obtain ⟨_a, b, hb⟩ := heights_bound w.1.start
      exact (h δ hδ w hn h2 r hr α c hF lo b (fun j => ⟨h0 j, (hb j).2⟩) (t + 1) (fun s hs => hE s (by omega)) i
        (later hδ hn h2 hr hF hi)).1
    · obtain ⟨a, _b, ha⟩ := heights_bound w.1.start
      exact (h δ hδ w hn h2 r hr α c hF a hi (fun j => ⟨(ha j).1, h0 j⟩) (t + 1) (fun s hs => hE s (by omega)) i
        (later hδ hn h2 hr hF hin)).2
  · rintro ⟨h1, h3⟩ δ hδ w hn h2 r hr α c hF lo hi h0 T hT f hf
    exact ⟨low_run hδ hr hn h2 hF (fun i => (h0 i).1) hT (fun t ht i hin hch hs =>
        h1 δ hδ w hn h2 r hr α c hF lo (fun i => (h0 i).1) t (fun s hs => hT s (by omega)) i hin hch hs) f hf,
      high_run hδ hr hn h2 hF (fun i => (h0 i).2) hT (fun t ht i hin hch hs =>
        h3 δ hδ w hn h2 r hr α c hF hi (fun i => (h0 i).2) t (fun s hs => hT s (by omega)) i hin hch hs) f hf⟩

/-- `Span` from the two open parts and `SevenSpan.TrueBreaks`. -/
theorem span_of_looks (h1 : LowLooks) (h2 : HighLooks) (hB : TrueBreaks) : Span :=
  SevenSpan.span_of (firstTargets_iff.2 ⟨h1, h2⟩) hB

end SevenFirstTargets

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
