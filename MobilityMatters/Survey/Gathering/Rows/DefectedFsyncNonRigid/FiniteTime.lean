module

public import MobilityMatters.Survey.Gathering.Rows.DefectedFsyncNonRigid

@[expose] public section

/-!
# gathering / defected_fsync_non_rigid: four robots gather in finite time (hub task 6910)

| source | Lean name | status |
|---|---|---|
| [Shukla2026Gathering] Thm 4.1, p. 11 (`n = 4`, `K = 2`, FSYNC, non-rigid, finite time), `Claims.gathering.obligation_Shukla2026Gathering_defected_fsync_non_rigid_0_at_model` | `finite_time_defected_fsync_non_rigid` | PROVED (for a program of the library, not for Algorithm 1) |
| the same for the named program `DefectedFsyncNonRigid.alg` | `alg_gathers`, `alg_meets` | PROVED |
| correctness of Algorithm 1 of [Shukla2026Gathering] itself | none | NOT STATED |
| no source: the program has no round bound that depends only on the instance | `not_timeBounded`, `time_eq_zero` | PROVED |

**The program is ours and not Algorithm 1 of the paper.** It is the program of hub task 6082
(`DefectedFsyncNonRigid.goal`, described in `Rows/DefectedFsyncNonRigid.lean`), and the proof that it
gathers is the one of that task; this file imports it. The row asks for some program, so it does not
say that Algorithm 1 is correct.

**What the row asks.** In `ClaimT M (exact 4) (atMost 0) finite finite` the two slots `finite` (memory
and time) are `True` (`Bound.holdsOn`, `TimeHoldsOn`). The model counts `0` colours and `0` bits for every
program. The content is `Solves`: for every start of four robots, every `δ > 0` and every run (frames,
views, stops) there is a round from which on all robots are at one point. The round may depend on the
run. This is the "finite time" of Theorem 4.1.

**Round bound: none.** The proof is by contradiction on an infinite run and gives no number of rounds.
No bound per instance exists for this program: the measure `timeBounded` of the model (one round `T` for
all runs of the instance) fails on `slowWorld` (`δ = 1/2`, robots `0` and `1` at `(0, 10)`, robot `2` at
`(-1, 0)`, robot `3` at `(1, 0)`), so there `time` reads `0`, the infimum of the empty set
(`time_eq_zero`). The runs, for a small `ε > 0`:

* Round 1: all four destinations are `(0, 9)`. The adversary stops the robots at `(0, 9.5 - ε)`,
  `(0, 9.5)`, `(-ε, 9 - 9ε)` and `(ε, 9 - 9ε)`.
* Later rounds are rigid. Robots `0` and `1` see `2` and `3`; robots `2` and `3` see `0` and `1`. With
  heights `u < v` of robots `0`, `1` above the line of `2`, `3` and half base `b`, one round gives
  `0.9 u - 0.5 v`, `0.4 v` and `b / 2` (`kite_step`). The four points stay distinct for as many rounds as
  one likes if `ε` is small enough (`kite_run`).

This says nothing about other programs; the survey's question on the number of rounds stays open.
-/

namespace MobilityMatters.Survey.Gathering.RowsDefectedFsyncNonRigidFiniteTime

open MobilityMatters.Plane (P Frame NonRigidMove RigidMove compassFrame)
open MobilityMatters.Formalization
open DefectedView (Config Gathered)
open DefectedPointsView (PointsView RoundStep IsRun World dest offPoints)
open DefectedFsyncNonRigid

noncomputable section

/-! ## The row -/

/-- **Every run of four robots gathers**, for every start and every `δ > 0`. -/
theorem alg_gathers {δ : ℝ} (hδ : 0 < δ) (start : Config 4) :
    DefectedPointsView.Gathers 2 δ alg start :=
  gathers_of_rigid (gathers_of_injective
    (no_injective_run RowsDefectedFsyncNonRigid.certs)) hδ start

/-- The program meets the bounds of the row on every instance with four robots. -/
theorem alg_meets :
    MeetsOn Models.model_defected_fsync_non_rigid
      (Covers Models.model_defected_fsync_non_rigid (Bound.exact 4) 0 alg)
      (Bound.atMost (fun _ => 0)) .finite .finite alg := by
  refine ⟨⟨DefectedPointsView.witness, ⟨by change 3 ≤ 4; omega, rfl⟩⟩,
    fun _ _ => le_rfl, trivial, trivial, ?_⟩
  rintro ⟨n, δ, hδ, start⟩ hw
  obtain rfl : n = 4 := hw.2
  exact alg_gathers hδ start

/-- **Four robots with the adversarial `(4, 2)`-defected view gather in finite time** (the row of
[Shukla2026Gathering] Thm 4.1, p. 11), by the program of hub task 6082. -/
theorem finite_time_defected_fsync_non_rigid :
    Claims.gathering.obligation_Shukla2026Gathering_defected_fsync_non_rigid_0_at_model :=
  ⟨alg, 0, alg_meets⟩

/-! ## The program has no round bound -/

/-- The point with the coordinates `x`, `y`. -/
def pt (x y : ℝ) : P := WithLp.toLp 2 ![x, y]

theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl

theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

theorem sq_pt (x y x' y' : ℝ) : sq (pt x y) (pt x' y') = (x - x') ^ 2 + (y - y') ^ 2 := rfl

theorem pt_ne {x y x' y' : ℝ} (h : x ≠ x' ∨ y ≠ y') : pt x y ≠ pt x' y' := fun e =>
  h.elim (fun h => h (congrFun (congrArg WithLp.ofLp e) 0))
    (fun h => h (congrFun (congrArg WithLp.ofLp e) 1))

theorem mid_pt (x y x' y' : ℝ) :
    MobilityMatters.Plane.midpoint (pt x y) (pt x' y') = pt ((x + x') / 2) ((y + y') / 2) := by
  ext i
  fin_cases i
  · exact mid_apply _ _ 0
  · exact mid_apply _ _ 1

theorem tall_pt (x y x' y' x'' y'' : ℝ) :
    tall (pt x y) (pt x' y') (pt x'' y'') =
      pt (9 / 10 * x + 1 / 20 * x' + 1 / 20 * x'') (9 / 10 * y + 1 / 20 * y' + 1 / 20 * y'') := by
  ext i
  fin_cases i <;> rfl

/-- Two different points off the own point are a legal view. -/
theorem view_pair {c : Config 4} {i : Fin 4} (a b : Fin 4) (ha : c a ≠ c i) (hb : c b ≠ c i)
    (hab : c a ≠ c b) : PointsView 2 c i {c a, c b} := by
  classical
  have hs : ({c a, c b} : Finset P) ⊆ offPoints c i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [offPoints, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl
    exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]
  have h2 : ({c a, c b} : Finset P).card = 2 := Finset.card_pair hab
  exact ⟨hs, by rw [h2, min_eq_left (h2 ▸ Finset.card_le_card hs)]⟩

/-- One robot's part of a round, when it sees the robots `a` and `b`. -/
theorem robot_step {δ : ℝ} {c : Config 4} {i : Fin 4} {q : P} (a b : Fin 4) (ha : c a ≠ c i)
    (hb : c b ≠ c i) (hab : c a ≠ c b) (h : NonRigidMove δ (c i) (goal (c i) (c a) (c b)) q) :
    ∃ S, PointsView 2 c i S ∧ NonRigidMove δ (c i) (dest alg compassFrame (c i) S) q :=
  ⟨_, view_pair a b ha hb hab, by rw [dest_pair _ _ hab]; exact h⟩

/-- Robots `0`, `1` on the axis at the heights `u`, `v` above the line of the robots `2`, `3`. -/
def kite (y u v b : ℝ) : Config 4 := ![pt 0 (y + u), pt 0 (y + v), pt (-b) y, pt b y]

/-- One rigid round from a kite to the next one. -/
theorem kite_step {δ y u v b : ℝ} (hb : 0 < b) (huv : u < v) (h1 : v < 2 * u) (h2 : 4 * b < u) :
    RoundStep 2 δ alg (fun _ => compassFrame) (kite y u v b)
      (kite (y + v / 2) (9 / 10 * u - v / 2) (2 / 5 * v) (b / 2)) := by
  have hu : 0 < u := by linarith
  have hbu : 16 * b ^ 2 < u ^ 2 := by nlinarith
  have huv2 : u ^ 2 < v ^ 2 := by nlinarith
  have hd : (v - u) ^ 2 < u ^ 2 := by nlinarith
  have hb2 : 0 < b ^ 2 := by positivity
  intro i
  match i with
  | 0 =>
    refine robot_step 2 3 (pt_ne (.inl (by linarith))) (pt_ne (.inl (by linarith)))
      (pt_ne (.inl (by linarith))) (RigidMove.nonRigid ?_)
    change pt 0 _ = goal (pt 0 (y + u)) (pt (-b) y) (pt b y)
    rw [goal_tall_apex (by simp only [sq_pt]; ring) (by simp only [sq_pt]; nlinarith), tall_pt]
    congr 1 <;> ring
  | 1 =>
    refine robot_step 2 3 (pt_ne (.inl (by linarith))) (pt_ne (.inl (by linarith)))
      (pt_ne (.inl (by linarith))) (RigidMove.nonRigid ?_)
    change pt 0 _ = goal (pt 0 (y + v)) (pt (-b) y) (pt b y)
    rw [goal_tall_apex (by simp only [sq_pt]; ring) (by simp only [sq_pt]; nlinarith), tall_pt]
    congr 1 <;> ring
  | 2 =>
    refine robot_step 1 0 (pt_ne (.inl (by linarith))) (pt_ne (.inl (by linarith)))
      (pt_ne (.inr (by linarith))) (RigidMove.nonRigid ?_)
    change pt (-(b / 2)) _ = goal (pt (-b) y) (pt 0 (y + v)) (pt 0 (y + u))
    rw [goal_own (by simp only [sq_pt]; nlinarith) (by simp only [sq_pt]; nlinarith)
      (fun h => by have := h.1; simp only [sq_pt] at this; nlinarith), mid_pt]
    congr 1 <;> ring
  | 3 =>
    refine robot_step 1 0 (pt_ne (.inl (by linarith))) (pt_ne (.inl (by linarith)))
      (pt_ne (.inr (by linarith))) (RigidMove.nonRigid ?_)
    change pt (b / 2) _ = goal (pt b y) (pt 0 (y + v)) (pt 0 (y + u))
    rw [goal_own (by simp only [sq_pt]; nlinarith) (by simp only [sq_pt]; nlinarith)
      (fun h => by have := h.1; simp only [sq_pt] at this; nlinarith), mid_pt]
    congr 1 <;> ring

/-- A round followed by a run is a run. -/
theorem run_cons {δ : ℝ} {c : Config 4} {pos : ℕ → Config 4}
    (h0 : RoundStep 2 δ alg (fun _ => compassFrame) c (pos 0))
    (h : ∀ t, RoundStep 2 δ alg (fun _ => compassFrame) (pos t) (pos (t + 1))) :
    ∃ pos' : ℕ → Config 4, pos' 0 = c ∧ (∀ t, pos' (t + 1) = pos t) ∧
      ∀ t, RoundStep 2 δ alg (fun _ => compassFrame) (pos' t) (pos' (t + 1)) :=
  ⟨fun t => Nat.casesOn t c pos, rfl, fun _ => rfl, fun t => by cases t with
    | zero => exact h0
    | succ t => exact h t⟩

/-- A flat enough kite with nearly equal heights has a run that is not gathered after `n` rounds. -/
theorem kite_run (δ : ℝ) (n : ℕ) : ∀ {y u v b : ℝ}, 0 < b → u < v →
    4 * b + 2 * (v - u) < (2 / 5) ^ n * v →
    ∃ pos : ℕ → Config 4, pos 0 = kite y u v b ∧
      (∀ t, RoundStep 2 δ alg (fun _ => compassFrame) (pos t) (pos (t + 1))) ∧
      ¬ Gathered (pos n) := by
  induction n with
  | zero =>
    intro y u v b hb _ _
    refine ⟨DefectedPointsView.someRun 2 δ alg (kite y u v b), rfl, fun t =>
      Classical.choose_spec (DefectedPointsView.exists_roundStep 2 δ alg (fun _ => compassFrame) _),
      fun h => ?_⟩
    exact pt_ne (x := -b) (y := y) (x' := b) (y' := y) (.inl (by linarith)) (h 2 3)
  | succ n ih =>
    intro y u v b hb huv h
    have hp : ((2 : ℝ) / 5) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hv : 0 < v := by
      by_contra hv
      have : ((2 : ℝ) / 5) ^ (n + 1) * v ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hv)
      linarith
    have hv1 : ((2 : ℝ) / 5) ^ (n + 1) * v ≤ v := mul_le_of_le_one_left hv.le hp
    have e : ((2 : ℝ) / 5) ^ n * (2 / 5 * v) = (2 / 5) ^ (n + 1) * v := by ring
    obtain ⟨pos, p0, p1, p2⟩ := ih (y := y + v / 2) (u := 9 / 10 * u - v / 2) (v := 2 / 5 * v)
      (b := b / 2) (by linarith) (by linarith) (by rw [e]; linarith)
    obtain ⟨pos', q0, q1, q2⟩ := run_cons (δ := δ) (c := kite y u v b) (pos := pos)
      (by rw [p0]; exact kite_step hb huv (by linarith) (by linarith)) p1
    exact ⟨pos', q0, q2, by rw [q1]; exact p2⟩

/-- The start of the slow runs: two robots at `(0, 10)`, one at `(-1, 0)`, one at `(1, 0)`. -/
def slowStart : Config 4 := ![pt 0 10, pt 0 10, pt (-1) 0, pt 1 0]

/-- The instance with the slow runs, `δ = 1/2`. -/
def slowWorld : World := ⟨4, 1 / 2, by norm_num, slowStart⟩

/-- A stop on the way to `(0, 9)`, after the part `s` of the way. -/
theorem stop_move {x y x' y' s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : x' = (1 - s) * x)
    (hy : y' = (1 - s) * y + s * 9) (hd : 1 / 4 ≤ (x - x') ^ 2 + (y - y') ^ 2) :
    NonRigidMove (1 / 2) (pt x y) (pt 0 9) (pt x' y') := by
  refine ⟨⟨1 - s, s, by linarith, h0, by ring, ?_⟩, .inr ?_⟩
  · subst hx hy
    ext i
    fin_cases i
    · change (1 - s) * x + s * 0 = (1 - s) * x
      ring
    · rfl
  · have h := sq_eq (pt x y) (pt x' y')
    rw [sq_pt] at h
    exact le_of_sq_le_sq (by linarith) dist_nonneg

/-- The first round of the slow runs: all robots move towards `(0, 9)`, and the adversary stops them
in a kite with half base `ε` and heights that differ by `ε`. -/
theorem slow_step {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 4) :
    RoundStep 2 (1 / 2) alg (fun _ => compassFrame) slowStart
      (kite (9 - 9 * ε) (1 / 2 + 9 * ε - ε) (1 / 2 + 9 * ε) ε) := by
  have g : goal (pt 0 10) (pt (-1) 0) (pt 1 0) = pt 0 9 := by
    rw [goal_tall_apex (by simp only [sq_pt]; norm_num) (by simp only [sq_pt]; norm_num), tall_pt]
    congr 1 <;> norm_num
  intro i
  match i with
  | 0 =>
    refine robot_step 2 3 (pt_ne (.inl (by norm_num))) (pt_ne (.inl (by norm_num)))
      (pt_ne (.inl (by norm_num))) ?_
    change NonRigidMove _ (pt 0 10) (goal (pt 0 10) (pt (-1) 0) (pt 1 0)) (pt 0 _)
    rw [g]
    exact stop_move (s := 1 / 2 + ε) (by linarith) (by linarith) (by ring) (by ring) (by nlinarith)
  | 1 =>
    refine robot_step 2 3 (pt_ne (.inl (by norm_num))) (pt_ne (.inl (by norm_num)))
      (pt_ne (.inl (by norm_num))) ?_
    change NonRigidMove _ (pt 0 10) (goal (pt 0 10) (pt (-1) 0) (pt 1 0)) (pt 0 _)
    rw [g]
    exact stop_move (s := 1 / 2) (by norm_num) (by norm_num) (by ring) (by ring) (by nlinarith)
  | 2 =>
    refine robot_step 0 3 (pt_ne (.inl (by norm_num))) (pt_ne (.inl (by norm_num)))
      (pt_ne (.inl (by norm_num))) ?_
    change NonRigidMove _ (pt (-1) 0) (goal (pt (-1) 0) (pt 0 10) (pt 1 0)) (pt (-ε) _)
    rw [goal_tall_base (by simp only [sq_pt]; norm_num) (by simp only [sq_pt]; norm_num),
      ← goal_tall_apex (by simp only [sq_pt]; norm_num) (by simp only [sq_pt]; norm_num), g]
    exact stop_move (s := 1 - ε) (by linarith) (by linarith) (by ring) (by ring) (by nlinarith)
  | 3 =>
    refine robot_step 0 2 (pt_ne (.inl (by norm_num))) (pt_ne (.inl (by norm_num)))
      (pt_ne (.inl (by norm_num))) ?_
    change NonRigidMove _ (pt 1 0) (goal (pt 1 0) (pt 0 10) (pt (-1) 0)) (pt ε _)
    rw [goal_tall_base (by simp only [sq_pt]; norm_num) (by simp only [sq_pt]; norm_num),
      tall_comm, ← goal_tall_apex (by simp only [sq_pt]; norm_num)
        (by simp only [sq_pt]; norm_num), g]
    exact stop_move (s := 1 - ε) (by linarith) (by linarith) (by ring) (by ring) (by nlinarith)

/-- For every `n` some run from `slowStart` is not gathered after `n + 1` rounds. -/
theorem slow_run (n : ℕ) :
    ∃ pos, IsRun 2 (1 / 2) alg slowStart pos ∧ ¬ Gathered (pos (n + 1)) := by
  have hp : 0 < ((2 : ℝ) / 5) ^ n := by positivity
  have hp1 : ((2 : ℝ) / 5) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨ε, he⟩ : ∃ ε : ℝ, ε = (2 / 5) ^ n / 13 := ⟨_, rfl⟩
  have h0 : 0 < ε := by rw [he]; positivity
  obtain ⟨pos, p0, p1, p2⟩ := kite_run (1 / 2) n (y := 9 - 9 * ε) (u := 1 / 2 + 9 * ε - ε)
    (v := 1 / 2 + 9 * ε) (b := ε) h0 (by linarith) (by nlinarith [mul_pos hp h0])
  obtain ⟨pos', q0, q1, q2⟩ := run_cons (pos := pos)
    (by rw [p0]; exact slow_step h0 (by linarith)) p1
  exact ⟨pos', ⟨q0, _, q2⟩, by rw [q1]; exact p2⟩

/-- **The program has no round bound on `slowWorld`**, an admitted instance with four robots: no round
`T` serves all its runs, although every run gathers (`alg_gathers`). -/
theorem not_timeBounded :
    Covers Models.model_defected_fsync_non_rigid (Bound.exact 4) 0 alg slowWorld ∧
      Models.model_defected_fsync_non_rigid.Solves alg slowWorld ∧
      ¬ Models.model_defected_fsync_non_rigid.timeBounded alg slowWorld := by
  refine ⟨⟨by change 3 ≤ 4; omega, rfl⟩, alg_gathers slowWorld.δ_pos slowStart, ?_⟩
  rintro ⟨T, hT⟩
  obtain ⟨pos, hr, hn⟩ := slow_run T
  obtain ⟨h1, h2⟩ := hT pos hr
  exact hn (by rw [h2 (T + 1) (Nat.le_succ T)]; exact h1)

/-- The time measure of the model reads `0` on `slowWorld`: the infimum of the empty set, not a
number of rounds. -/
theorem time_eq_zero : Models.model_defected_fsync_non_rigid.time alg slowWorld = 0 := by
  have h : {T | DefectedPointsView.GathersWithin 2 slowWorld.δ alg slowWorld.start T} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun T hT => not_timeBounded.2.2 ⟨T, hT⟩
  change sInf {T | DefectedPointsView.GathersWithin 2 slowWorld.δ alg slowWorld.start T} = 0
  rw [h, Nat.sInf_empty]

end

end MobilityMatters.Survey.Gathering.RowsDefectedFsyncNonRigidFiniteTime
