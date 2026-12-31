module

public import MobilityMatters.Survey.NearGathering.AsyncOneAxisModel
public import MobilityMatters.Survey.NearGathering.OneAxis.Runs

/-!
# Near-gathering, ASYNC, one common axis: Figure 2 turned by 45 degrees

Hub task 6836.  The program of the proof of [Pagli2015Near] Corollary 5 (p. 23) with the stop test as
a parameter `St`, and the bridge from its admitted event runs to the abstract runs of `Runs.lean`.
`Rows/AsyncOneAxis.lean` uses it with the corrected stop test, `Figure2.lean` with the printed one.

| source | Lean name | status |
|---|---|---|
| the turn by 45 degrees, p. 23 | `tilt`, `untilt` | DEFINED |
| Figure 2, p. 10, turned, with a stop test `St` | `prog` | DEFINED |
| Figure 2, p. 10: `ρ = min {V/4, V - D}`, `ε0 = min {ε, ρ/2}` | `rho`, `eps0` | DEFINED |
| a reflected frame exchanges the two turned axes, p. 23 | `turned_observe`, `turned_step` | PROVED |
| every admitted event run is an abstract run | `run_turned` | PROVED |

The bridge holds for every stop test that does not change when the two axes are exchanged.
-/

@[expose] public section

namespace MobilityMatters.Survey.NearGathering.OneAxis

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Survey.NearGathering.AsyncOneAxisModel

noncomputable section

/-! ## The turn by 45 degrees -/

/-- The coordinates of a vector in axes turned by 45 degrees: along `y = x` and along `y = -x`, so
that the common axis is the diagonal of the new axes. -/
def tilt (v : P) : ℝ × ℝ := ((v 0 + v 1) / √2, (v 1 - v 0) / √2)

/-- The vector with the turned coordinates `d`. -/
def untilt (d : ℝ × ℝ) : P := !₂[(d.1 - d.2) / √2, (d.1 + d.2) / √2]

theorem tilt_untilt (d : ℝ × ℝ) : tilt (untilt d) = d := by
  have h : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  have h0 : √2 ≠ (0 : ℝ) := by positivity
  ext <;> simp only [tilt, untilt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] <;> field_simp <;> rw [h] <;> ring

theorem tilt_add (u v : P) : tilt (u + v) = tilt u + tilt v := by
  ext <;> simp only [tilt, PiLp.add_apply, Prod.fst_add, Prod.snd_add] <;> ring

theorem tilt_sub (u v : P) : tilt (u - v) = tilt u - tilt v := by
  ext <;> simp only [tilt, PiLp.sub_apply, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem tilt_smul (a : ℝ) (v : P) : tilt (a • v) = a • tilt v := by
  ext <;> simp only [tilt, PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- The turn keeps distances. -/
theorem tilt_sq (u v : P) :
    (tilt u - tilt v).1 ^ 2 + (tilt u - tilt v).2 ^ 2 = dist u v ^ 2 := by
  have h : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  rw [← tilt_sub, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [tilt, div_pow, h]
  ring

theorem tilt_injective : Function.Injective tilt := by
  intro u v h
  have := tilt_sq u v
  rw [h, sub_self] at this
  have h2 : dist u v ^ 2 = 0 := by rw [← this]; simp
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

theorem tilt_segment {a b q : P} (h : q ∈ segment ℝ a b) :
    tilt q ∈ segment ℝ (tilt a) (tilt b) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := h
  exact ⟨s, t, hs, ht, hst, by rw [tilt_add, tilt_smul, tilt_smul]⟩

/-! ## The program -/

open scoped Classical in
/-- The seen points in turned coordinates relative to the robot. -/
def turned (S : Finset P) (o : P) : Finset (ℝ × ℝ) := S.image fun q => tilt (q - o)

/-- The last line of Figure 2: `dp = (dp.x/2, 0)` if `dp.x > dp.y`, else `(0, dp.y/2)`. -/
def disp (ρ : ℝ) (Z : Finset (ℝ × ℝ)) : ℝ × ℝ :=
  if reachY ρ Z < reach ρ Z then (reach ρ Z / 2, 0) else (0, reachY ρ Z / 2)

open scoped Classical in
/-- **The algorithm of Corollary 5** (p. 23) with the stop test `St`: turn the snapshot by 45 degrees,
apply Figure 2 (p. 10), turn the destination back. -/
def prog (ρ : ℝ) (St : Finset (ℝ × ℝ) → Prop) : PlaneUniformProgram (axesAt 1) where
  c := 1
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), if St (turned v.seen v.own) then v.own
    else v.own + untilt (disp ρ (turned v.seen v.own)))
  halt := fun _ v => decide (St (turned v.seen v.own))

/-! ## One Look in the plane -/

/-- What a frame with the common North and the common unit does to a vector: nothing, or the
reflection that changes the sign of the first coordinate. -/
theorem frame_cases (F : Frame) (hs : F.scale = 1) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    (∀ p q u, tilt (F.toLocal q - F.toLocal p) = tilt (q - p) ∧
      tilt (F.toGlobal (F.toLocal p + u) - p) = tilt u) ∨
    (∀ p q u, tilt (F.toLocal q - F.toLocal p) = (tilt (q - p)).swap ∧
      tilt (F.toGlobal (F.toLocal p + u) - p) = (tilt u).swap) := by
  have hO := F.orthogonal
  have e01 := congrFun (congrFun hO 0) 1
  have e00 := congrFun (congrFun hO 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h11] at e01 e00
  rw [e01] at e00
  have hloc : ∀ p q : P, (F.toLocal q - F.toLocal p) 0 = F.R 0 0 * (q - p) 0 ∧
      (F.toLocal q - F.toLocal p) 1 = (q - p) 1 := by
    intro p q
    constructor <;>
      (simp [Frame.toLocal, hs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h11, e01]; try ring)
  have hglob : ∀ p u : P, (F.toGlobal (F.toLocal p + u) - p) 0 = F.R 0 0 * u 0 ∧
      (F.toGlobal (F.toLocal p + u) - p) 1 = u 1 := by
    intro p u
    have h := F.toGlobal_toLocal p
    have h2 : F.toGlobal (F.toLocal p + u) - p =
        F.toGlobal (F.toLocal p + u) - F.toGlobal (F.toLocal p) := by rw [h]
    rw [h2]
    constructor <;>
      (simp [Frame.toGlobal, hs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h11, e01,
        Matrix.transpose_apply]; try ring)
  have hr : F.R 0 0 = 1 ∨ F.R 0 0 = -1 := by
    have : (F.R 0 0 - 1) * (F.R 0 0 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hr with hr | hr
  · refine Or.inl fun p q u => ⟨?_, ?_⟩
    · simp only [tilt, (hloc p q).1, (hloc p q).2, hr, one_mul]
    · simp only [tilt, (hglob p u).1, (hglob p u).2, hr, one_mul]
  · refine Or.inr fun p q u => ⟨?_, ?_⟩
    · ext <;> simp only [tilt, (hloc p q).1, (hloc p q).2, hr, Prod.fst_swap, Prod.snd_swap] <;> ring
    · ext <;> simp only [tilt, (hglob p u).1, (hglob p u).2, hr, Prod.fst_swap, Prod.snd_swap] <;>
        ring

/-- What robot `i` observes with the visibility radius `1`. -/
theorem mem_observe (F : Frame) {k : ℕ} (c : Config k) (i : Fin k) (v : P) :
    v ∈ Common.Multiplicity.observe .none (visiblePositions (.limited 1) F c i) ↔
      ∃ j, dist (c i) (c j) ≤ 1 ∧ F.toLocal (c j) = v := by
  rw [Common.Multiplicity.observe_none_mem]
  simp only [visiblePositions, visibleRobots, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨j, ⟨-, hj⟩, rfl⟩)
    · exact ⟨i, by rw [dist_self]; exact zero_le_one, rfl⟩
    · exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j = i
    · subst h; exact Or.inl rfl
    · exact Or.inr ⟨j, ⟨h, hj⟩, rfl⟩

/-- A move cut short by the scheduler, in turned coordinates: a fraction `b` of the full move, which is
everything or has length at least `δ`. -/
theorem nonRigid_turned {δ : ℝ} {p D q : P} (h : NonRigidMove δ p D q) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ tilt q - tilt p = b • tilt (D - p) ∧ (b • tilt (D - p) = tilt (D - p) ∨
      ∃ s, 0 ≤ s ∧ δ ≤ s ∧ s ^ 2 = (b • tilt (D - p)).1 ^ 2 + (b • tilt (D - p)).2 ^ 2) := by
  obtain ⟨⟨a, b, ha, hb, hab, rfl⟩, hd⟩ := h
  obtain rfl : a = 1 - b := by linarith
  have hq : tilt ((1 - b) • p + b • D) - tilt p = b • tilt (D - p) := by
    rw [← tilt_sub, ← tilt_smul]
    congr 1
    module
  refine ⟨b, hb, by linarith, hq, ?_⟩
  rcases hd with hd | hd
  · left
    rw [← hq, hd, tilt_sub]
  · right
    exact ⟨_, dist_nonneg, hd, by rw [← hq, tilt_sq, dist_comm]⟩

/-- A full move of Figure 2, cut short by the scheduler, is a move `Goes`. -/
theorem goes_of_disp {ρ δ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) {Z : Finset (ℝ × ℝ)} {b : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hd : b • disp ρ Z = disp ρ Z ∨
      ∃ s, 0 ≤ s ∧ δ ≤ s ∧ s ^ 2 = (b • disp ρ Z).1 ^ 2 + (b • disp ρ Z).2 ^ 2) :
    Goes ρ δ Z (b • disp ρ Z) := by
  have hr := reach_nonneg h0 h1 Z
  have hr' : 0 ≤ reachY ρ Z := reach_nonneg h0 h1 _
  have key : ∀ m : ℝ, 0 ≤ m → (disp ρ Z = (m, 0) ∨ disp ρ Z = (0, m)) →
      Stopped δ m (b * m) := by
    intro m hm hdm
    refine ⟨mul_nonneg hb hm, by nlinarith, ?_⟩
    rcases hd with hd | ⟨s, hs, hs1, hs2⟩
    · left
      rcases hdm with h | h <;> rw [h] at hd
      · simpa using congrArg Prod.fst hd
      · simpa using congrArg Prod.snd hd
    · right
      refine hs1.trans (le_of_eq ((sq_eq_sq₀ hs (mul_nonneg hb hm)).1 ?_))
      rw [hs2]
      rcases hdm with h | h <;> rw [h] <;> simp
  by_cases h : reachY ρ Z < reach ρ Z
  · have hdm : disp ρ Z = (reach ρ Z / 2, 0) := ite_eq_left h
    exact Or.inl ⟨h.le, _, key _ (by linarith) (Or.inl hdm), by rw [hdm]; simp⟩
  · have hdm : disp ρ Z = (0, reachY ρ Z / 2) := ite_eq_right h
    exact Or.inr ⟨not_lt.1 h, _, key _ (by linarith) (Or.inr hdm), by rw [hdm]; simp⟩

variable {ρ δ : ℝ} {St : Finset (ℝ × ℝ) → Prop} {k : ℕ} {w : PlaneInstance k}

/-- The view of robot `i` in turned coordinates of its own frame: the relative positions of the robots
at distance at most `1`, up to an exchange of the two coordinates (Observation 4, p. 12). -/
theorem turned_observe (F : Frame) (c : Config k) (i : Fin k) (f : ℝ × ℝ → ℝ × ℝ) {S : Finset P}
    (hS : ∀ v, v ∈ S ↔ ∃ j, dist (c i) (c j) ≤ 1 ∧ F.toLocal (c j) = v)
    (hf : ∀ q, tilt (F.toLocal q - F.toLocal (c i)) = f (tilt (q - c i))) :
    turned S (F.toLocal (c i)) = (rel (fun j => tilt (c j)) i).image f := by
  classical
  ext u
  simp only [turned, Finset.mem_image, hS, mem_rel]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨tilt (c j) - tilt (c i), ⟨j, ?_, rfl⟩, by rw [hf, tilt_sub]⟩
    rw [tilt_sq, dist_comm]
    exact pow_le_one₀ dist_nonneg hj
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨_, ⟨j, ?_, rfl⟩, by rw [hf, tilt_sub]⟩
    rw [tilt_sq, dist_comm] at hj
    exact (sq_le_one_iff₀ dist_nonneg).1 hj

/-- One Look, for the seen points `S` in the coordinates of the frame `F`. -/
theorem turned_step (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (hSt : ∀ Z, St (Z.image Prod.swap) ↔ St Z)
    (F : Frame) (hs : F.scale = 1) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (c : Config k) (i : Fin k)
    {S : Finset P} (hS : ∀ v, v ∈ S ↔ ∃ j, dist (c i) (c j) ≤ 1 ∧ F.toLocal (c j) = v) :
    (St (turned S (F.toLocal (c i))) ↔ St (rel (fun j => tilt (c j)) i)) ∧
    ∀ q, NonRigidMove δ (c i) (F.toGlobal (F.toLocal (c i) +
      untilt (disp ρ (turned S (F.toLocal (c i)))))) q →
        Goes ρ δ (rel (fun j => tilt (c j)) i) (tilt q - tilt (c i)) := by
  rcases frame_cases F hs h01 h11 with h | h
  · have hVZ := turned_observe F c i id hS fun q => (h _ q 0).1
    rw [Finset.image_id] at hVZ
    rw [hVZ]
    refine ⟨Iff.rfl, fun q hq => ?_⟩
    obtain ⟨b, hb, hb1, e1, e2⟩ := nonRigid_turned hq
    rw [(h (c i) 0 _).2, tilt_untilt] at e1 e2
    rw [e1]
    exact goes_of_disp h0 h1 hb hb1 e2
  · have hVZ := turned_observe F c i Prod.swap hS fun q => (h _ q 0).1
    generalize rel (fun j => tilt (c j)) i = Z at hVZ ⊢
    rw [hVZ]
    refine ⟨hSt Z, fun q hq => ?_⟩
    obtain ⟨b, hb, hb1, e1, e2⟩ := nonRigid_turned hq
    rw [(h (c i) 0 _).2, tilt_untilt] at e1 e2
    have e3 : b • (disp ρ (Z.image Prod.swap)).swap = (b • disp ρ (Z.image Prod.swap)).swap := rfl
    rw [e3] at e1 e2
    have h5 := (goes_of_disp (δ := δ) h0 h1 hb hb1
      (e2.imp (fun e => Prod.swap_injective e) fun ⟨s, h2, h3, h4⟩ =>
        ⟨s, h2, h3, by rw [h4, Prod.fst_swap, Prod.snd_swap, add_comm]⟩)).swap
    rw [image_swap_swap] at h5
    rw [e1]
    exact h5

/-- **One Look of the program**, in turned global coordinates: the answer of the stop test and the end
of the next move do not depend on the frame, up to the choice in the case `dp.x = dp.y`. -/
theorem look_step (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (hSt : ∀ Z, St (Z.image Prod.swap) ↔ St Z)
    (a : PlaneAdv k) (cf : Fin k → P × Unit) (i : Fin k) (hs : (a.frames i).scale = 1)
    (h01 : (a.frames i).R 0 1 = 0) (h11 : (a.frames i).R 1 1 = 1) :
    (Ends (algAt (prog ρ St) δ w) a cf i ↔ St (rel (fun j => tilt (cf j).1) i)) ∧
    (St (rel (fun j => tilt (cf j).1) i) → goal (algAt (prog ρ St) δ w) a cf i = (cf i).1) ∧
    (¬ St (rel (fun j => tilt (cf j).1) i) → Goes ρ δ (rel (fun j => tilt (cf j).1) i)
      (tilt (goal (algAt (prog ρ St) δ w) a cf i) - tilt (cf i).1)) := by
  classical
  obtain ⟨S, hS, hE, hg⟩ : ∃ S : Finset P,
      (∀ v, v ∈ S ↔ ∃ j, dist (cf i).1 (cf j).1 ≤ 1 ∧ (a.frames i).toLocal (cf j).1 = v) ∧
      (Ends (algAt (prog ρ St) δ w) a cf i ↔ St (turned S ((a.frames i).toLocal (cf i).1))) ∧
      goal (algAt (prog ρ St) δ w) a cf i = stopPoint (cf i).1
        ((a.frames i).toGlobal (if St (turned S ((a.frames i).toLocal (cf i).1))
          then (a.frames i).toLocal (cf i).1 else (a.frames i).toLocal (cf i).1 +
            untilt (disp ρ (turned S ((a.frames i).toLocal (cf i).1))))) (a.travel i) δ :=
    ⟨_, mem_observe (a.frames i) (fun j => (cf j).1) i, decide_eq_true_iff, rfl⟩
  obtain ⟨m1, m2⟩ := turned_step (δ := δ) h0 h1 hSt (a.frames i) hs h01 h11
    (fun j => (cf j).1) i hS
  rw [hE, hg]
  refine ⟨m1, fun hZ => ?_, fun hZ => ?_⟩
  · rw [ite_eq_left (m1.2 hZ), Frame.toGlobal_toLocal, stopPoint_self]
  · rw [ite_eq_right (mt m1.1 hZ)]
    exact m2 _ (stopPoint_nonRigid _ _ _ _)

/-! ## The runs of the model -/

/-- The frames of an admitted run: the common unit and the common North. -/
theorem frames_of_admitted {σ : ℝ} {p : PlaneUniformProgram (axesAt 1)} {r d}
    (h : AdmittedRun σ δ p w r d) (t : ℕ) (i : Fin k) :
    ((show PlaneAdv k from r.adv t).frames i).scale = 1 ∧
      ((show PlaneAdv k from r.adv t).frames i).R 0 1 = 0 ∧
      ((show PlaneAdv k from r.adv t).frames i).R 1 1 = 1 := by
  have hf := h.2.1
  have h1 : ∀ t i, ((show PlaneAdv k from r.adv t).frames i).scale = 1 :=
    PlaneUnit.withUnit.holds (u := .known) hf
  have h2 := PlaneUnit.withUnit.left (u := .known) hf
  exact ⟨h1 t i, mem_oneAxisFrames_similarity.1 (h2 t i)⟩

/-- **An admitted run of the program is a run of Figure 2 in turned coordinates**, for every stop test
that does not depend on the order of the axes. -/
theorem run_turned (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (hSt : ∀ Z, St (Z.image Prod.swap) ↔ St Z)
    {σ : ℝ} (hk : 0 < k) (hw : Function.Injective w.start) {r d}
    (h : AdmittedRun σ δ (prog ρ St) w r d) :
    Run St ρ δ (fun t i => tilt (r.posAt t i)) (fun t i => tilt (pend r t i)) ∧
      ∀ t i, r.Looks t i → LookAt St ρ δ (fun t i => tilt (r.posAt t i))
        (fun t i => tilt (pend r t i)) t i := by
  have hx : r.posAt 0 = w.start := funext fun i => congrArg (fun c => ((c i).1.1 : P)) h.1
  have hlook : ∀ t i, (∀ j, r.posAt (t + 1) j = r.posAt t j) → pend r t i = r.posAt t i →
      (∀ j, j ≠ i → pend r (t + 1) j = pend r t j) →
      pend r (t + 1) i = goal (algAt (prog ρ St) δ w) (r.adv t) (r.state t).seen i →
      LookStep St ρ δ (fun i => tilt (r.posAt t i)) (fun i => tilt (pend r t i))
        (fun i => tilt (r.posAt (t + 1) i)) (fun i => tilt (pend r (t + 1) i)) i := by
    intro t i e1 e2 e3 e4
    obtain ⟨f1, f2, f3⟩ := frames_of_admitted h t i
    obtain ⟨-, g1, g2⟩ := look_step (w := w) (δ := δ) h0 h1 hSt (r.adv t) (r.state t).seen i f1 f2 f3
    refine ⟨funext fun j => congrArg tilt (e1 j), congrArg tilt e2,
      fun j hj => congrArg tilt (e3 j hj), ?_⟩
    by_cases hs : St (rel (fun j => tilt (r.posAt t j)) i)
    · exact Or.inl ⟨hs, congrArg tilt (e4.trans (g1 hs))⟩
    · refine Or.inr ⟨hs, ?_⟩
      have := g2 hs
      rw [← e4] at this
      exact this
  refine ⟨⟨rfl, fun i j hij => ?_, fun t => ?_⟩, fun t i hl => ?_⟩
  · have := tilt_injective hij
    rw [hx] at this
    exact hw this
  · obtain ⟨i, ⟨e1, e2, e3⟩ | ⟨-, e1, e2, e3, e4⟩⟩ := event_step r hk t
    · exact ⟨i, Or.inl ⟨funext fun j => congrArg tilt (e1 j), fun j hj => congrArg tilt (e2 j hj),
        tilt_segment e3⟩⟩
    · exact ⟨i, Or.inr (hlook t i e1 e2 e3 e4)⟩
  · obtain ⟨e1, e2, e3, e4⟩ := look_facts r hl
    exact hlook t i e1 e2 e3 e4

/-! ## The constants of Figure 2 -/

/-- `ρ = min {V/4, V - D}` of Figure 2, with `V = 1` and `D = 1 - σ`. -/
def rho (σ : ℝ) : ℝ := min (1 / 4) σ

/-- `ε₀ = min {ε, ρ/2}` of Figure 2. -/
def eps0 (σ ε : ℝ) : ℝ := min ε (rho σ / 2)

end

end MobilityMatters.Survey.NearGathering.OneAxis
