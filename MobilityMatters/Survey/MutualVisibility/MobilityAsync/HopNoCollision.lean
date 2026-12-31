module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop
public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedStageOne

@[expose] public section

/-!
# The seven-colour program with hop rule T: no two robots ever meet

Hub task 6985.  It proves `HopNoCollisionStmtT` of `RepairedHop.lean` (design, task 6971), for every
mantissa.  Source of the row: [Pramanick2026Mutual], publisher PDF, pp. 470-486; Theorem 1, p. 486
("without collisions").  **The program is our own, not the printed algorithm of
[Pramanick2026Mutual].**  No survey row is booked.

**The argument.**  A robot makes at most three hops (`hops`).  A hop is short against the distance to
every seen robot (`hop_short`).  It is then short against the distance to every robot, since a hidden
robot is farther away than some seen robot on the way to it.  Let `D` be the distance of two robots
at the start.  By induction over the events, a robot that has started `n` hops is within `n D / 7` of
its start (`Near`), and so is its target; the same holds in every stored snapshot, however old.  So
the distance of the two robots in a snapshot is at most `D + 6 D / 7 = 13 D / 7`, and the next hop is
at most a thirteenth of that, which is `D / 7`.  Hence their distance is never less than `D / 7`
(`dist_ge`).  The direction of the hops, the mantissa, the waiting rule and the faults play no role.

**The step bound** `1 / 128` of `SmallStepT` is used in `hop_short` only, and only as `1 / 13`: for any
other constant from 13 on, the last line of that proof is all that may change.

`HopStep` is one event of a run in global coordinates, for any program that agrees with `TableT`
(`hopStep_of_run`).  Its proof follows `toState_step` of `RepairedStageOne.lean`, which is the same
statement for table B.  Both are independent of the rest of this file.

| source | Lean name | status |
|---|---|---|
| own, the Compute of the engine follows `TableT` in global coordinates | `agreesT_global` | PROVED (hypotheses: `AgreesT`; the snapshot shows another robot at another point) |
| own, every event of a run is a `HopStep` | `hopStep_of_run` | PROVED (hypothesis: `AgreesT`) |
| own, a hop is at most 1/13 of the distance to every seen robot | `hop_short` | PROVED |
| own, displacements stay small | `HInv`, `hInv_run` | DEFINED; PROVED (hypotheses: `AgreesT`, distinct start) |
| own, two robots keep a seventh of their distance | `dist_ge` | PROVED (hypotheses: `AgreesT`, distinct start) |
| own, no two robots meet; every mantissa | `hopNoCollision_stmtT` : `HopNoCollisionStmtT` | PROVED (no hypothesis; `MarginStmt` is not used) |
| p. 486 Theorem 1, the survey row | none | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopNoCollision

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedProgram
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop

noncomputable section

open Classical

variable {k : ℕ} {L : Type}

/-! ## The rule in global coordinates -/

/-- The view with the colours of the program read as the seven colours. -/
def recol (ι : HopColour ≃ L) (O : Finset (P × L)) : HView := O.image fun x => (x.1, ι.symm x.2)

theorem mem_pts_recol {ι : HopColour ≃ L} {O : Finset (P × L)} {x : P × L} (h : x ∈ O) :
    x.1 ∈ pts (recol ι O) :=
  Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _ h, rfl⟩

/-- Towards every robot at another point a robot is seen, and it is not farther away. -/
theorem seen_towards (cf : Fin k → P × L) {i j : Fin k} (h : (cf i).1 ≠ (cf j).1) :
    ∃ x ∈ viewOf cf i, x.1 ≠ (cf i).1 ∧ dist (cf i).1 x.1 ≤ dist (cf i).1 (cf j).1 := by
  obtain ⟨l, -, hl, a, a0, a1, ea⟩ := exists_seen (fun j => (cf j).1) h
  refine ⟨cf l, LayerRun.mem_view (.inr hl), fun e => ?_, ?_⟩
  · have h0 : a • ((cf j).1 - (cf i).1) = 0 := by rw [← ea]; exact sub_eq_zero.2 e
    rcases smul_eq_zero.1 h0 with h0 | h0
    · exact a0.ne' h0
    · exact h (sub_eq_zero.1 h0).symm
  · have e : dist (cf i).1 (cf l).1 = a * dist (cf i).1 (cf j).1 := by
      rw [dist_comm, dist_eq_norm, dist_comm (cf i).1 (cf j).1, dist_eq_norm]
      have := congrArg norm ea
      rwa [norm_smul, Real.norm_of_nonneg a0.le] at this
    rw [e]
    exact mul_le_of_le_one_left dist_nonneg a1

/-- **The *Compute* of the engine follows `TableT` in global coordinates**, if the snapshot has a robot
at another point. -/
theorem agreesT_global {μ : Mantissa} {alg : PlaneAlgo axes_mobility_async k}
    {ι : HopColour ≃ Fin alg.c} (h : AgreesT μ alg ι) (a : PlaneAdv k)
    (cf : Fin k → P × Fin alg.c) (i : Fin k) (hne : ∃ j, (cf i).1 ≠ (cf j).1) :
    TableT μ (cf i).1 (ι.symm (cf i).2) (recol ι (viewOf cf i))
      (ι.symm (outOf alg (engineView alg a cf i)).1,
        (a.frames i).toGlobal (outOf alg (engineView alg a cf i)).2) := by
  have hS : Sim (frameEquiv (a.frames i)) (a.frames i).scale :=
    ⟨(frameEquiv_sim _).1, (frameEquiv_sim _).2⟩
  have hv : (engineView alg a cf i).othersLights =
      mapView (frameEquiv (a.frames i)) (viewOf cf i) := engineView_lights alg a cf i
  have hi : ι (ι.symm (cf i).2) = (cf i).2 := ι.apply_symm_apply _
  obtain ⟨j, hj⟩ := hne
  obtain ⟨x, hx, hxi, -⟩ := seen_towards cf hj
  have T := h.rule (engineView alg a cf i) (ι.symm (cf i).2) (congrArg some hi.symm)
    (by
      rw [hv]
      exact mem_mapView.2 ⟨cf i, LayerRun.mem_view (Or.inl rfl), by rw [hi]; rfl⟩)
    ⟨(frameEquiv (a.frames i) x.1, x.2), by rw [hv]; exact mem_mapView.2 ⟨x, hx, rfl⟩,
      fun e => hxi ((frameEquiv (a.frames i)).injective e)⟩
  have e : Finset.image (fun x : P × Fin alg.c => (x.1, ι.symm x.2))
      (engineView alg a cf i).othersLights =
        img (frameEquiv (a.frames i)) (recol ι (viewOf cf i)) := by
    rw [hv]; simp [mapView, img, recol, Finset.image_image, Function.comp_def]
  rw [e] at T
  refine (tableT_equivariant hS).1 ?_
  rw [frameEquiv_apply (a.frames i) ((a.frames i).toGlobal _), Frame.toLocal_toGlobal]
  exact T

/-! ## Runs in global coordinates -/

/-- **One event** of a run of a program that agrees with `TableT`; the robots of `F` may stop anywhere
on their way. -/
inductive HopStep (μ : Mantissa) (ι : HopColour ≃ L) (F : Set (Fin k)) (s s' : LState k L) :
    Prop where
  | rest (h : s' = s)
  | look (i : Fin k) (h : s.ph i = .idle) (hp : s'.pos = s.pos) (hc : s'.col = s.col)
      (hh : s'.ph = Function.update s.ph i (.looked s.snap))
  | compute (i : Fin k) (cf : Fin k → P × L) (c' : L) (y : P) (h : s.ph i = .looked cf)
      (hp : s'.pos = s.pos) (hc : s'.col = Function.update s.col i c')
      (hh : s'.ph = Function.update s.ph i (.moving y))
      (hT : (∃ j, (cf i).1 ≠ (cf j).1) →
        TableT μ (cf i).1 (ι.symm (cf i).2) (recol ι (viewOf cf i)) (ι.symm c', y))
  | advance (i : Fin k) (y q : P) (h : s.ph i = .moving y) (hq : q ∈ segment ℝ (s.pos i) y)
      (hp : s'.pos = Function.update s.pos i q) (hc : s'.col = s.col) (hh : s'.ph = s.ph)
  | arrive (i : Fin k) (y q : P) (h : s.ph i = .moving y) (hq : q = y ∨ q = s.pos i ∧ i ∈ F)
      (hp : s'.pos = Function.update s.pos i q) (hc : s'.col = s.col)
      (hh : s'.ph = Function.update s.ph i .idle)

/-- **Every event of a mobility run is a `HopStep`.** -/
theorem hopStep_of_run {μ : Mantissa} {alg : PlaneAlgo axes_mobility_async k}
    {ι : HopColour ≃ Fin alg.c} (hA : AgreesT μ alg ι)
    (r : PlaneMobilityRun axes_mobility_async alg) (t : ℕ) :
    HopStep μ ι r.data.faulty (toState r t) (toState r (t + 1)) := by
  have hs : r.state (t + 1) = (r.state t).mrun _ _ r.data (r.adv t) t (r.ev t) := rfl
  have rest : r.state (t + 1) = r.state t →
      HopStep μ ι r.data.faulty (toState r t) (toState r (t + 1)) := fun h =>
    .rest (congrArg ofState h)
  have posU : ∀ (i : Fin k) (v : (P × Fin alg.c) × planeState axes_mobility_async.memory),
      (r.state (t + 1)).conf = Function.update (r.state t).conf i v →
      (toState r (t + 1)).pos = Function.update (toState r t).pos i v.1.1 ∧
      (toState r (t + 1)).col = Function.update (toState r t).col i v.1.2 := by
    intro i v h
    have e1 : (r.state (t + 1)).conf i = v := (congrFun h i).trans (conf_update_self _ _ _)
    have e2 : ∀ j, j ≠ i → (r.state (t + 1)).conf j = (r.state t).conf j := fun j hj =>
      (congrFun h j).trans (conf_update_ne hj _ _)
    constructor <;> funext j <;> by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact congrArg (fun v => v.1.1) e1
    · rw [Function.update_of_ne hj]
      exact congrArg (fun v => v.1.1) (e2 j hj)
    · subst hj
      rw [Function.update_self]
      exact congrArg (fun v => v.1.2) e1
    · rw [Function.update_of_ne hj]
      exact congrArg (fun v => v.1.2) (e2 j hj)
  have phU : ∀ (i : Fin k) v, (r.state (t + 1)).phase = Function.update (r.state t).phase i v →
      (toState r (t + 1)).ph = Function.update (toState r t).ph i (toPhase alg v) := by
    intro i v h
    change (fun j => toPhase alg ((r.state (t + 1)).phase j)) = _
    rw [h]; exact toPhase_update _ _ _
  have confE : (r.state (t + 1)).conf = (r.state t).conf →
      (toState r (t + 1)).pos = (toState r t).pos ∧
        (toState r (t + 1)).col = (toState r t).col := by
    intro h
    constructor <;> funext j
    · exact congrArg (fun v => v.1.1) (congrFun h j)
    · exact congrArg (fun v => v.1.2) (congrFun h j)
  have phE : ∀ {i : Fin k} {v}, (r.state t).phase i = v → (toState r t).ph i = toPhase alg v :=
    fun h => congrArg (toPhase alg) h
  cases he : r.ev t with
  | idle => exact rest (by rw [hs, he]; rfl)
  | look i =>
    cases hp : (r.state t).phase i with
    | idle =>
      have h1 : r.state (t + 1) = ⟨(r.state t).conf, Function.update (r.state t).phase i
          (.looked (r.adv t) (r.state t).seen)⟩ := by
        rw [hs, he]; simp only [EState.mrun, EState.run, hp]
      have hc := confE ((congrArg EState.conf h1).trans rfl)
      have hph := phU i _ (congrArg EState.phase h1)
      exact .look i (phE hp) hc.1 hc.2 hph
    | looked a cf => exact rest (by rw [hs, he]; simp only [EState.mrun, EState.run, hp])
    | moving y => exact rest (by rw [hs, he]; simp only [EState.mrun, EState.run, hp])
  | compute i =>
    cases hp : (r.state t).phase i with
    | idle => exact rest (by rw [hs, he]; simp only [EState.mrun, EState.run, hp])
    | moving y => exact rest (by rw [hs, he]; simp only [EState.mrun, EState.run, hp])
    | looked a cf =>
      have hw := planePaths_plain (alg.noKeep_of_axes (axes := axes_mobility_async) rfl)
      have h1 : r.state (t + 1) =
          ⟨Function.update (r.state t).conf i
              ((((r.state t).conf i).1.1, (outOf alg (engineView alg a cf i)).1),
                (alg.compute (engineView alg a cf i)).1),
            Function.update (r.state t).phase i
              (.moving ((PlaneAdv.frames a i).toGlobal
                (outOf alg (engineView alg a cf i)).2))⟩ := by
        rw [hs, he]; simp only [EState.mrun, EState.run, hp]
        rw [hw]; rfl
      have hc := posU i _ (congrArg EState.conf h1)
      have hph := phU i _ (congrArg EState.phase h1)
      refine .compute i cf _ _ (phE hp) ?_ hc.2 hph ?_
      · rw [hc.1]; exact Function.update_eq_self i _
      · exact agreesT_global hA a cf i
  | progress i q =>
    by_cases hI : r.data.Immobile t i
    · exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_true])
    · cases hp : (r.state t).phase i with
      | idle => exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp])
      | looked a cf =>
        exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp])
      | moving y =>
        by_cases hq : (planePaths axes_mobility_async alg).on ((r.state t).conf i).1.1 y q
        · have h1 : r.state (t + 1) = ⟨Function.update (r.state t).conf i
              ((q, ((r.state t).conf i).1.2), ((r.state t).conf i).2), (r.state t).phase⟩ := by
            rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp, hq, ite_true]
          have hc := posU i _ (congrArg EState.conf h1)
          refine .advance i y q (phE hp) hq hc.1 ?_ ?_
          · rw [hc.2]; exact Function.update_eq_self i _
          · change (fun j => toPhase alg ((r.state (t + 1)).phase j)) = _
            rw [h1]; rfl
        · exact rest (by
            rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp, hq])
  | arrive i =>
    by_cases hI : r.data.Immobile t i
    · cases hp : (r.state t).phase i with
      | idle => exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_true, hp])
      | looked a cf => exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_true, hp])
      | moving y =>
        have h1 : r.state (t + 1) = ⟨(r.state t).conf,
            Function.update (r.state t).phase i .idle⟩ := by
          rw [hs, he]; simp only [EState.mrun, hI, ite_true, hp]
        have hc := confE ((congrArg EState.conf h1).trans rfl)
        have hph := phU i _ (congrArg EState.phase h1)
        refine .arrive i y ((toState r t).pos i) (phE hp) (Or.inr ⟨rfl, hI.1⟩) ?_ hc.2
          hph
        rw [hc.1]; exact (Function.update_eq_self i _).symm
    · cases hp : (r.state t).phase i with
      | idle => exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp])
      | looked a cf =>
        exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp])
      | moving y =>
        have h1 : r.state (t + 1) =
            ⟨Function.update (r.state t).conf i
                ((y, ((r.state t).conf i).1.2), ((r.state t).conf i).2),
              Function.update (r.state t).phase i .idle⟩ := by
          rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp]
        have hc := posU i _ (congrArg EState.conf h1)
        have hph := phU i _ (congrArg EState.phase h1)
        refine .arrive i y y (phE hp) (Or.inl rfl) hc.1 ?_ hph
        rw [hc.2]; exact Function.update_eq_self i _

/-! ## A hop is short -/

/-- **The step bound**, the only place that uses the constant 128 of `SmallStepT`: a hop is at most a
thirteenth of the distance to every seen robot. -/
theorem hop_short {μ : Mantissa} {p y z : P} {c : HopColour} {O : HView} (h : IsHopT μ p c O y)
    (hz : z ∈ pts O) (hzp : z ≠ p) : 13 * dist y p ≤ dist p z := by
  obtain ⟨δ, v, ⟨ρ, ⟨⟨x, -, -, hx⟩, -⟩, n, hδ, ⟨u, σ, hu, hs, -⟩, -⟩, hv, rfl⟩ := h
  have h0 : 0 ≤ δ := by
    have h1 : (0 : ℝ) ≤ μ.val p c O := by linarith [(μ.mem p c O).1]
    have h2 : 0 ≤ ρ := hx ▸ dist_nonneg
    rw [hδ]; positivity
  have h3 : dist (p + δ • v) p = δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv.1, mul_one, Real.norm_of_nonneg h0]
  have h4 : σ * dist p z ≤ dist p z := by
    refine (hu.2 z hz hzp).trans ((abs_wedge_le _ _).trans ?_)
    rw [hu.1, one_mul, dist_comm, dist_eq_norm]
  rw [h3]
  linarith [hs z hz hzp]

/-- The number of **hops started** by a robot that shows the colour. -/
def hops : HopColour → ℕ
  | .off => 0
  | .move h => h + 1
  | .done h => h + 1

theorem hops_le (c : HopColour) : hops c ≤ 3 := by
  cases c <;> simp only [hops] <;> omega

/-- An output of the rule stays with the same number of hops, or is a hop and counts it. -/
theorem table_cases {μ : Mantissa} {p : P} {c : HopColour} {O : HView} {out : HopColour × P}
    (T : TableT μ p c O out) :
    out.2 = p ∧ hops out.1 = hops c ∨ hops out.1 = hops c + 1 ∧ IsHopT μ p c O out.2 := by
  cases c with
  | off =>
    by_cases hb : HopBlocked p O
    · rw [T.1 hb]; exact .inl ⟨rfl, rfl⟩
    · have := T.2 hb
      exact .inr ⟨by rw [this.1]; rfl, this.2⟩
  | move h =>
    have : out = (.done h, p) := T
    rw [this]; exact .inl ⟨rfl, rfl⟩
  | done h =>
    dsimp only [TableT] at T
    split at T
    · by_cases hb : SeesEarlier (.done h) O
      · rw [T.1 hb]; exact .inl ⟨rfl, rfl⟩
      · have := T.2 hb
        exact .inr ⟨by rw [this.1]; rfl, this.2⟩
    · rw [T]; exact .inl ⟨rfl, rfl⟩

/-! ## The invariant -/

/-- `q` is within `n / 7` of the distance from the start of robot `i` to every other start. -/
def Near (s : Config k) (i : Fin k) (n : ℕ) (q : P) : Prop :=
  ∀ j, j ≠ i → dist q (s i) ≤ n * (dist (s i) (s j) / 7)

theorem Near.mono {s : Config k} {i : Fin k} {n m : ℕ} {q : P} (h : Near s i n q) (hnm : n ≤ m) :
    Near s i m q := fun j hj =>
  (h j hj).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) (by positivity))

theorem Near.segment {s : Config k} {i : Fin k} {n : ℕ} {p y q : P} (hp : Near s i n p)
    (hy : Near s i n y) (hq : q ∈ segment ℝ p y) : Near s i n q := fun j hj =>
  Metric.mem_closedBall.1 ((convex_closedBall (s i) _).segment_subset
    (Metric.mem_closedBall.2 (hp j hj)) (Metric.mem_closedBall.2 (hy j hj)) hq)

/-- After at most three hops each, the distance of two robots is between 1/7 and 13/7 of that at the
start. -/
theorem Near.pair {s : Config k} {i j : Fin k} {p q : P} (hij : j ≠ i) (hp : Near s i 3 p)
    (hq : Near s j 3 q) :
    dist (s i) (s j) / 7 ≤ dist p q ∧ dist p q ≤ 13 * (dist (s i) (s j) / 7) := by
  have h1 := hp j hij
  have h2 := hq i hij.symm
  rw [dist_comm (s j) (s i)] at h2
  push_cast at h1 h2
  have h3 := dist_triangle4 (s i) p q (s j)
  have h4 := dist_triangle4 p (s i) (s j) q
  rw [dist_comm (s i) p] at h3
  rw [dist_comm (s j) q] at h4
  constructor <;> linarith

/-- **The invariant** of robot `i` with position `p`, colour `c` and phase `h`: it is near its start,
its target too, and its snapshot shows it as it is and every robot near its start. -/
structure HInv (s : Config k) (ι : HopColour ≃ L) (i : Fin k) (p : P) (c : L) (h : LPhase k L) :
    Prop where
  here : Near s i (hops (ι.symm c)) p
  look : ∀ cf, h = .looked cf → cf i = (p, c) ∧ ∀ j, Near s j 3 (cf j).1
  move : ∀ y, h = .moving y → Near s i (hops (ι.symm c)) y

/-- **A Compute keeps the robot and its target near its start.** -/
theorem near_compute {μ : Mantissa} {s : Config k} (hs : Function.Injective s) {ι : HopColour ≃ L}
    {i : Fin k} {cf : Fin k → P × L} {c' : L} {y : P}
    (hi : Near s i (hops (ι.symm (cf i).2)) (cf i).1) (H : ∀ j, Near s j 3 (cf j).1)
    (hT : (∃ j, (cf i).1 ≠ (cf j).1) →
      TableT μ (cf i).1 (ι.symm (cf i).2) (recol ι (viewOf cf i)) (ι.symm c', y)) :
    Near s i (hops (ι.symm c')) (cf i).1 ∧ Near s i (hops (ι.symm c')) y := by
  have key : ∀ j, j ≠ i → hops (ι.symm (cf i).2) ≤ hops (ι.symm c') ∧
      dist y (s i) ≤ hops (ι.symm c') * (dist (s i) (s j) / 7) := by
    intro j hj
    have hD : 0 < dist (s i) (s j) := dist_pos.2 fun e => hj (hs e).symm
    obtain ⟨h1, h2⟩ := Near.pair hj (H i) (H j)
    have hne : (cf i).1 ≠ (cf j).1 := dist_pos.1 (by linarith)
    rcases table_cases (hT ⟨j, hne⟩) with ⟨e, hn⟩ | ⟨hn, hh⟩
    · dsimp only at e hn
      rw [hn, e]; exact ⟨le_rfl, hi j hj⟩
    · dsimp only at hn hh
      obtain ⟨x, hx, hxi, hd⟩ := seen_towards cf hne
      have h3 := hop_short hh (mem_pts_recol hx) hxi
      have h4 := hi j hj
      have h5 := dist_triangle y (cf i).1 (s i)
      rw [hn]
      refine ⟨Nat.le_succ _, ?_⟩
      push_cast
      linarith
  exact ⟨fun j hj => hi.mono (key j hj).1 j hj, fun j hj => (key j hj).2⟩

/-- **One event keeps the invariant.** -/
theorem HopStep.hInv {μ : Mantissa} {s : Config k} (hs : Function.Injective s) {ι : HopColour ≃ L}
    {F : Set (Fin k)} {a b : LState k L} (h : HopStep μ ι F a b)
    (H : ∀ i, HInv s ι i (a.pos i) (a.col i) (a.ph i)) (l : Fin k) :
    HInv s ι l (b.pos l) (b.col l) (b.ph l) := by
  cases h with
  | rest h => rw [h]; exact H l
  | look i h hp hc hh =>
    rw [hp, hc, hh]
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self]
      refine ⟨(H l).here, fun cf e => ?_, fun y e => by cases e⟩
      cases e
      exact ⟨rfl, fun j => (H j).here.mono (hops_le _)⟩
    · rw [Function.update_of_ne hl]; exact H l
  | compute i cf c' y h hp hc hh hT =>
    rw [hp, hc, hh]
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, Function.update_self]
      obtain ⟨e, hcf⟩ := (H l).look cf h
      have hi := (H l).here
      have e1 : (cf l).1 = a.pos l := by rw [e]
      have e2 : (cf l).2 = a.col l := by rw [e]
      rw [← e1, ← e2] at hi
      obtain ⟨n1, n2⟩ := near_compute hs hi hcf hT
      rw [e1] at n1
      refine ⟨n1, fun cf e => (by cases e), fun z e => ?_⟩
      cases e; exact n2
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]; exact H l
  | advance i y q h hq hp hc hh =>
    rw [hp, hc, hh]
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self]
      refine ⟨(H l).here.segment ((H l).move y h) hq, fun cf e => ?_, (H l).move⟩
      rw [h] at e; cases e
    · rw [Function.update_of_ne hl]; exact H l
  | arrive i y q h hq hp hc hh =>
    rw [hp, hc, hh]
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, Function.update_self]
      refine ⟨?_, fun cf e => (by cases e), fun z e => (by cases e)⟩
      rcases hq with rfl | ⟨rfl, -⟩
      · exact (H l).move _ h
      · exact (H l).here
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]; exact H l

/-! ## Runs of the model -/

section Run

variable {μ : Mantissa} {alg : PlaneAlgo axes_mobility_async k} {ι : HopColour ≃ Fin alg.c}

/-- **The invariant holds at all times.** -/
theorem hInv_run (hA : AgreesT μ alg ι) {w : PlaneInstance k} (hw : Function.Injective w.start)
    (r : PlaneMobilityRun axes_mobility_async alg)
    (h0 : r.c₀ = PlaneInstance.initialConf axes_mobility_async alg rfl w) (t : ℕ) (i : Fin k) :
    HInv w.start ι i ((toState r t).pos i) ((toState r t).col i) ((toState r t).ph i) := by
  induction t generalizing i with
  | zero =>
    have hp : (toState r 0).pos i = w.start i := by
      change (r.c₀ i).1.1 = _; rw [h0]; rfl
    refine ⟨fun j _ => ?_, fun cf e => (by cases e), fun y e => (by cases e)⟩
    rw [hp, dist_self]; positivity
  | succ t ih => exact (hopStep_of_run hA r t).hInv hw ih i

/-- **Two robots keep a seventh of their distance at the start**, faulty robots included. -/
theorem dist_ge (hA : AgreesT μ alg ι) {w : PlaneInstance k} (hw : Function.Injective w.start)
    (r : PlaneMobilityRun axes_mobility_async alg)
    (h0 : r.c₀ = PlaneInstance.initialConf axes_mobility_async alg rfl w) (t : ℕ) {i j : Fin k}
    (hij : i ≠ j) : dist (w.start i) (w.start j) / 7 ≤ dist (r.posAt t i) (r.posAt t j) :=
  (Near.pair hij.symm ((hInv_run hA hw r h0 t i).here.mono (hops_le _))
    ((hInv_run hA hw r h0 t j).here.mono (hops_le _))).1

end Run

/-- **NoCollision** for hop rule T, for every mantissa: no two robots, faulty ones included, are ever
at the same point. -/
theorem hopNoCollision_stmtT : HopNoCollisionStmtT := by
  intro μ k alg ι _ hA w hw r hr t i j hij e
  have h1 := dist_ge hA hw r hr.1 t hij
  have h2 : 0 < dist (w.start i) (w.start j) := dist_pos.2 fun h => hij (hw h)
  rw [e, dist_self] at h1
  linarith

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopNoCollision
