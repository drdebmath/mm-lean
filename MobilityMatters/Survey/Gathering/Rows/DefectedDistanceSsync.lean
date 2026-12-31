module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.DefectedDistanceSsync

@[expose] public section

/-!
# The variant `defected_distance_ssync` of the family `gathering`: partial results (hub tasks 6081, 6195, 6244)

**The row `obligation_optimal_colours_defected_distance_ssync` is NOT proved here** (and neither is
its negation). It is Theorem 2 of [Aliberti2025Defected] (p. 126): no program gathers four robots
under SSYNC in the distance-based `(4, 2)`-defected view from every start at four distinct points.
The source reduces it to the uniqueness of its algorithm A3P (Lemma 3, p. 125). Case (S1) of that
proof dismisses a move to an unoccupied point in one sentence ("does not contribute toward
gathering"), and Lemma 4 then refutes A3P only. This file proves what is certain.

| item | Lean | status |
|---|---|---|
| the row (Theorem 2, four distinct starts) | `obligation_optimal_colours_defected_distance_ssync` | **NOT PROVED** |
| Theorem 1 (two points, two robots each) | `pairs_fail` | PROVED |
| Theorem 1 as a question (team 4, starts with two points) | `two_points_question` | PROVED |
| a solver of the row never sends a lone robot to a point it sees | `Solver.not_to_seen` | PROVED |
| a solver sends the apex of a right isosceles view to the midpoint | `Solver.square_midpoint` | PROVED |
| a solver moves a robot at the centre of an equilateral triangle | `Solver.centre_leaves` | PROVED |
| a solver has a "blind jump": a robot forced onto a robot it does not see | `Solver.blind_jump` | PROVED |
| a solver has a trap: a robot whose activation always merges two robots | `Solver.trap` | PROVED (hub task 6195) |
| in a trap the robot jumped on stays, or jumps itself onto a third robot | `Solver.trap_partner` | PROVED (hub task 6195) |
| for some view, a solver sends the robot at least as far as the farther robot seen | `Solver.overshoot` | PROVED (hub task 6195) |
| no program confined to the triangle of the robot and the two robots seen is a solver | `Confined.not_solver` | PROVED (hub task 6195) |
| from no four distinct points can the adversary make the robots of a solver only permute the points | `Solver.not_permuting` | PROVED (hub task 6244) |
| from every four distinct points a solver has a robot that every look without reflection sends away | `Solver.someone_leaves` | PROVED (hub task 6244) |
| a solver never blindly completes the parallelogram over the largest angle of the triangle seen | `Solver.not_fourth_corner` | PROVED (hub task 6244) |
| in a triangle, if the robot at the largest angle may stay, no other corner may stay or jump to the fourth corner (frames without reflection) | `Solver.no_idle_triangle` | PROVED (hub task 6244) |
| the same for the two kinds of corners of a parallelogram with sides at most its diagonals | `Solver.no_idle_parallelogram` | PROVED (hub task 6244) |
| no hesitant program (stays or jumps to the fourth corner in the strict near views, anything elsewhere) is a solver | `Hesitant.not_solver` | PROVED (hub task 6244) |
| some hesitant program overshoots | `exists_hesitant_not_confined` | PROVED (hub task 6244) |
| the row holds if no program with the properties of `Candidate` is a solver (a restatement: every solver has them) | `row_of_no_candidate` | PROVED, its hypothesis is OPEN |

`Solver.not_to_seen` rules out both the moves (S2) and (S3) of the source's Lemma 3 at once, and so
A3P itself (read from the source; A3P is not defined in this file). `Confined.not_solver` settles its
case (S1) for the moves inside the triangle of the robot and the two robots it sees. What remains open
is (S1) for programs that, for some view, go outside that triangle, at least as far as the farther
robot seen, and that are not `Hesitant`. The source's sentence does not cover them, and no solver is
known either.

Points are written as complex numbers (`cx`), so that a frame without reflection is the map
`v ↦ o + u * v`.
-/

namespace MobilityMatters.Survey.Gathering.RowsDefectedDistanceSsync

open MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Survey.Gathering.DefectedView
open MobilityMatters.Survey.Gathering.DefectedSsync
open MobilityMatters.Survey.Gathering.Models

noncomputable section
open Classical

/-! ## Points as complex numbers -/

/-- The point of the plane with the coordinates of `z`. -/
def cx (z : ℂ) : P := !₂[z.re, z.im]

/-- The complex number of a point. -/
def xc (p : P) : ℂ := ⟨p 0, p 1⟩

theorem cx_xc (p : P) : cx (xc p) = p := by
  ext i
  fin_cases i <;> simp [cx, xc]

theorem xc_cx (z : ℂ) : xc (cx z) = z := by
  apply Complex.ext <;> simp [cx, xc]

theorem cx_inj : Function.Injective cx := fun a b h => by
  rw [← xc_cx a, h, xc_cx]

theorem dist_cx (a b : ℂ) : dist (cx a) (cx b) = ‖a - b‖ := by
  rw [EuclideanSpace.dist_eq, Complex.norm_def, Complex.normSq_apply]
  simp [cx, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  ring_nf

/-- The frame centred at `o` whose local-to-global map is `v ↦ o + u * v`. -/
theorem exists_frame (o u : ℂ) (hu : u ≠ 0) :
    ∃ F : Frame, F.origin = cx o ∧ ∀ v, F.toGlobal (cx v) = cx (o + u * v) := by
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hsq : u.re * u.re + u.im * u.im = ‖u‖ * ‖u‖ := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
  refine ⟨⟨cx o, ‖u‖⁻¹, inv_pos.2 hr,
    !![u.re / ‖u‖, u.im / ‖u‖; -(u.im / ‖u‖), u.re / ‖u‖], ?_⟩, rfl, ?_⟩
  · have h1 : u.re / ‖u‖ * (u.re / ‖u‖) + u.im / ‖u‖ * (u.im / ‖u‖) = 1 := by
      field_simp
      nlinarith [hsq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [h1]
  · intro v
    ext i
    fin_cases i
    · simp [Frame.toGlobal, cx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring
    · simp [Frame.toGlobal, cx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring

/-! ## The adversary -/

theorem mkStep {alg : Program} {A : Set (Fin 4)} {c c' : DefectedView.Config 4}
    (hA : ∀ i ∈ A, ∃ (F : Frame) (S : Finset (Fin 4)), F.origin = c i ∧ DistanceView 2 c i S ∧
      c' i = F.toGlobal (alg (observe F c i S)))
    (hN : ∀ i, i ∉ A → c' i = c i) : SsyncStep 2 alg A c c' := by
  have h : ∀ i, ∃ (F : Frame) (S : Finset (Fin 4)), F.origin = c i ∧ DistanceView 2 c i S ∧
      (i ∈ A → c' i = F.toGlobal (alg (observe F c i S))) := by
    intro i
    by_cases hi : i ∈ A
    · obtain ⟨F, S, h1, h2, h3⟩ := hA i hi
      exact ⟨F, S, h1, h2, fun _ => h3⟩
    · obtain ⟨S, hS⟩ := exists_distanceView 2 c i
      exact ⟨frameAt (c i), S, rfl, hS, fun h => absurd h hi⟩
  choose F S h1 h2 h3 using h
  refine ⟨F, S, h1, h2, fun i => ?_⟩
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]; exact h3 i hi
  · rw [ite_eq_right hi]; exact hN i hi

/-- If the adversary can keep an invariant that excludes gathering, along a fair schedule, the
program does not gather. -/
theorem not_gathers_of_inv {alg : Program} (Inv : DefectedView.Config 4 → Prop)
    (σ : RoundSchedule (Fin 4)) (hσ : IsSSync σ)
    (hs : ∀ t c, Inv c → ∃ c', SsyncStep 2 alg (σ t) c c' ∧ Inv c')
    (hng : ∀ c, Inv c → ¬ DefectedView.Gathered c) {c : DefectedView.Config 4} (h : Inv c) :
    ¬ DefectedSsync.Gathers 2 alg c := by
  choose next hn using hs
  let run : ℕ → {c // Inv c} :=
    fun t => Nat.rec ⟨c, h⟩ (fun t x => ⟨next t x.1 x.2, (hn t x.1 x.2).2⟩) t
  intro hg
  obtain ⟨T, hT, -⟩ := hg σ (fun t => (run t).1) ⟨hσ, rfl, fun t => (hn t (run t).1 (run t).2).1⟩
  exact hng _ (run T).2 hT

/-- Put `a` in front of a sequence. -/
def cons {α : Type*} (a : α) (f : ℕ → α) : ℕ → α
  | 0 => a
  | t + 1 => f t

/-- Gathering is inherited by every configuration the adversary can reach. -/
theorem gathers_step {alg : Program} {A : Set (Fin 4)} (hA : A.Nonempty)
    {c c' : DefectedView.Config 4} (hs : SsyncStep 2 alg A c c')
    (h : DefectedSsync.Gathers 2 alg c) : DefectedSsync.Gathers 2 alg c' := by
  rintro σ pos ⟨⟨hne, hfair⟩, h0, hst⟩
  have h1 : ∀ t, (cons A σ t).Nonempty := by
    intro t
    cases t with
    | zero => exact hA
    | succ t => exact hne t
  have h2 : ∀ a t, ∃ t' ≥ t, a ∈ cons A σ t' := by
    intro a t
    obtain ⟨t', ht', hm⟩ := hfair a t
    exact ⟨t' + 1, by omega, hm⟩
  have h3 : ∀ t, SsyncStep 2 alg (cons A σ t) (cons c pos t) (cons c pos (t + 1)) := by
    intro t
    cases t with
    | zero => show SsyncStep 2 alg A c (pos 0); rw [h0]; exact hs
    | succ t => exact hst t
  obtain ⟨T, hT1, hT2⟩ := h (cons A σ) (cons c pos) ⟨⟨h1, h2⟩, rfl, h3⟩
  have e : pos T = cons c pos T := hT2 (T + 1) (Nat.le_succ T)
  refine ⟨T, by rw [e]; exact hT1, fun t ht => ?_⟩
  rw [e]
  exact hT2 (t + 1) (by omega)

/-! ## Two points with two robots each (Theorem 1) -/

/-- Robots `0, 2` at `p`, robots `1, 3` at `q`. -/
def pq (p q : ℂ) : DefectedView.Config 4 := ![cx p, cx q, cx p, cx q]

/-- What every robot sees at two points with two robots each, in a suitable frame. -/
def pairObs : Obs := ⟨true, {(cx 1, true)}⟩

theorem look_pair (alg : Program) {c : DefectedView.Config 4} {i j a b : Fin 4} {x y : ℂ}
    (hxy : x ≠ y) (hi : c i = cx x) (hj : j ≠ i) (hji : c j = c i) (hab : a ≠ b)
    (hoff : offRobots c i = {a, b}) (ha : c a = cx y) (hb : c b = cx y) :
    ∃ (F : Frame) (S : Finset (Fin 4)), F.origin = c i ∧ DistanceView 2 c i S ∧
      cx (x + (y - x) * xc (alg pairObs)) = F.toGlobal (alg (observe F c i S)) := by
  obtain ⟨F, hF, hG⟩ := exists_frame x (y - x) (sub_ne_zero.2 hxy.symm)
  have hl : F.toLocal (cx y) = cx 1 := by
    have : F.toGlobal (cx 1) = cx y := by rw [hG]; congr 1; ring
    rw [← this, Frame.toLocal_toGlobal]
  have hcard : ({a, b} : Finset (Fin 4)).card = 2 := Finset.card_pair hab
  refine ⟨F, {a, b}, hF.trans hi.symm, ⟨hoff ▸ Finset.Subset.refl _, by rw [hoff, hcard]; rfl, ?_⟩, ?_⟩
  · intro j _ l hl hl'
    rw [hoff] at hl
    exact absurd hl hl'
  · have hall : ∀ l ∈ ({a, b} : Finset (Fin 4)), c l = cx y := by
      intro l hl
      rcases Finset.mem_insert.1 hl with h | h
      · rw [h, ha]
      · rw [Finset.mem_singleton.1 h, hb]
    have hobs : observe F c i {a, b} = pairObs := by
      have h1 : ({a, b} : Finset (Fin 4)).filter (fun l => c l = cx y) = {a, b} :=
        Finset.filter_true_of_mem hall
      have h2 : (decide (∃ j, j ≠ i ∧ c j = c i)) = true := decide_eq_true ⟨j, hj, hji⟩
      have h3 : (decide (1 < ({a, b} : Finset (Fin 4)).card)) = true :=
        decide_eq_true (by rw [hcard]; norm_num)
      unfold observe pairObs
      rw [h2]
      congr 1
      rw [Finset.image_insert, Finset.image_singleton, ha, hb, h1, h3, hl]
      simp
    rw [hobs, ← hG, cx_xc]

theorem off_even {p q : ℂ} (h : p ≠ q) (i : Fin 4) (hi : i = 0 ∨ i = 2) :
    offRobots (pq p q) i = {1, 3} := by
  have h' : cx q ≠ cx p := fun e => h (cx_inj e).symm
  have m : ∀ j, j ∈ offRobots (pq p q) i ↔ pq p q j ≠ pq p q i := by
    intro j
    simp [offRobots]
  ext j
  rw [m]
  rcases hi with rfl | rfl <;> fin_cases j <;>
    first
    | exact iff_of_true h' (by decide)
    | exact iff_of_false (fun e => e rfl) (by decide)

theorem off_odd {p q : ℂ} (h : p ≠ q) (i : Fin 4) (hi : i = 1 ∨ i = 3) :
    offRobots (pq p q) i = {0, 2} := by
  have h' : cx p ≠ cx q := fun e => h (cx_inj e)
  have m : ∀ j, j ∈ offRobots (pq p q) i ↔ pq p q j ≠ pq p q i := by
    intro j
    simp [offRobots]
  ext j
  rw [m]
  rcases hi with rfl | rfl <;> fin_cases j <;>
    first
    | exact iff_of_true h' (by decide)
    | exact iff_of_false (fun e => e rfl) (by decide)

theorem look_even (alg : Program) {p q : ℂ} (h : p ≠ q) (i : Fin 4) (hi : i = 0 ∨ i = 2) :
    ∃ (F : Frame) (S : Finset (Fin 4)), F.origin = pq p q i ∧ DistanceView 2 (pq p q) i S ∧
      cx (p + (q - p) * xc (alg pairObs)) = F.toGlobal (alg (observe F (pq p q) i S)) := by
  rcases hi with rfl | rfl
  · exact look_pair alg (j := 2) (a := 1) (b := 3) h rfl (by decide) rfl (by decide)
      (off_even h 0 (Or.inl rfl)) rfl rfl
  · exact look_pair alg (j := 0) (a := 1) (b := 3) h rfl (by decide) rfl (by decide)
      (off_even h 2 (Or.inr rfl)) rfl rfl

theorem look_odd (alg : Program) {p q : ℂ} (h : p ≠ q) (i : Fin 4) (hi : i = 1 ∨ i = 3) :
    ∃ (F : Frame) (S : Finset (Fin 4)), F.origin = pq p q i ∧ DistanceView 2 (pq p q) i S ∧
      cx (q + (p - q) * xc (alg pairObs)) = F.toGlobal (alg (observe F (pq p q) i S)) := by
  rcases hi with rfl | rfl
  · exact look_pair alg (j := 3) (a := 0) (b := 2) h.symm rfl (by decide) rfl (by decide)
      (off_odd h 1 (Or.inl rfl)) rfl rfl
  · exact look_pair alg (j := 1) (a := 0) (b := 2) h.symm rfl (by decide) rfl (by decide)
      (off_odd h 3 (Or.inr rfl)) rfl rfl

/-- The schedule that activates the robots `0, 2` and the robots `1, 3` in turn. -/
def altSched : RoundSchedule (Fin 4) := fun t => if t % 2 = 0 then {0, 2} else {1, 3}

theorem altSched_isSSync : IsSSync altSched := by
  constructor
  · intro t
    unfold altSched
    split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · intro a t
    have h0 : altSched (2 * t) = {0, 2} := ite_eq_left (by omega)
    have h1 : altSched (2 * t + 1) = {1, 3} := ite_eq_right (by omega)
    fin_cases a
    · exact ⟨2 * t, by omega, by rw [h0]; simp⟩
    · exact ⟨2 * t + 1, by omega, by rw [h1]; simp⟩
    · exact ⟨2 * t, by omega, by rw [h0]; simp⟩
    · exact ⟨2 * t + 1, by omega, by rw [h1]; simp⟩

/-- **Theorem 1 of [Aliberti2025Defected]** (pp. 123-124): from two points with two robots each,
no program gathers. If a robot goes to the other point, activating everybody swaps the two points;
otherwise the two pairs are activated in turn and never meet. -/
theorem pairs_fail (alg : Program) {p q : ℂ} (h : p ≠ q) :
    ¬ DefectedSsync.Gathers 2 alg (pq p q) := by
  have hng : ∀ c, (∃ p q : ℂ, p ≠ q ∧ c = pq p q) → ¬ DefectedView.Gathered c := by
    rintro c ⟨p, q, hpq, rfl⟩ hg
    exact hpq (cx_inj (hg 0 1))
  by_cases ht : xc (alg pairObs) = 1
  · refine not_gathers_of_inv (fun c => ∃ p q : ℂ, p ≠ q ∧ c = pq p q) (allActive 4)
      (allActive_isSSync (by norm_num)) ?_ hng ⟨p, q, h, rfl⟩
    rintro t c ⟨p, q, hpq, rfl⟩
    refine ⟨pq q p, mkStep ?_ fun i hi => absurd (Set.mem_univ i) hi, q, p, hpq.symm, rfl⟩
    have e1 : p + (q - p) * xc (alg pairObs) = q := by rw [ht]; ring
    have e2 : q + (p - q) * xc (alg pairObs) = p := by rw [ht]; ring
    have hev := look_even alg hpq
    have hod := look_odd alg hpq
    rw [e1] at hev
    rw [e2] at hod
    intro i _
    fin_cases i
    · exact hev 0 (Or.inl rfl)
    · exact hod 1 (Or.inl rfl)
    · exact hev 2 (Or.inr rfl)
    · exact hod 3 (Or.inr rfl)
  · refine not_gathers_of_inv (fun c => ∃ p q : ℂ, p ≠ q ∧ c = pq p q) altSched
      altSched_isSSync ?_ hng ⟨p, q, h, rfl⟩
    have key : ∀ p q : ℂ, p ≠ q → p + (q - p) * xc (alg pairObs) ≠ q := by
      intro p q hpq e
      have : (q - p) * (xc (alg pairObs) - 1) = 0 := by linear_combination e
      rcases mul_eq_zero.1 this with h0 | h0
      · exact hpq (sub_eq_zero.1 h0).symm
      · exact ht (sub_eq_zero.1 h0)
    rintro t c ⟨p, q, hpq, rfl⟩
    by_cases hpar : t % 2 = 0
    · have hs : altSched t = {0, 2} := ite_eq_left hpar
      refine ⟨pq (p + (q - p) * xc (alg pairObs)) q, ?_, _, q, key p q hpq, rfl⟩
      rw [hs]
      refine mkStep ?_ ?_
      · rintro i (rfl | rfl)
        · exact look_even alg hpq 0 (Or.inl rfl)
        · exact look_even alg hpq 2 (Or.inr rfl)
      · intro i hi
        fin_cases i
        · exact absurd (by simp) hi
        · rfl
        · exact absurd (by simp) hi
        · rfl
    · have hs : altSched t = {1, 3} := ite_eq_right hpar
      refine ⟨pq p (q + (p - q) * xc (alg pairObs)), ?_, p, _, (key q p hpq.symm).symm, rfl⟩
      rw [hs]
      refine mkStep ?_ ?_
      · rintro i (rfl | rfl)
        · exact look_odd alg hpq 1 (Or.inl rfl)
        · exact look_odd alg hpq 3 (Or.inr rfl)
      · intro i hi
        fin_cases i
        · rfl
        · exact absurd (by simp) hi
        · rfl
        · exact absurd (by simp) hi

/-! ## Looks from four distinct points -/

/-- The view of a lone robot that sees two lone robots, at the local points `a` and `b`. -/
def two (a b : ℂ) : Obs := ⟨false, {(cx a, false), (cx b, false)}⟩

theorem two_comm (a b : ℂ) : two a b = two b a := by
  unfold two
  rw [Finset.pair_comm]

theorem observe_pair (F : Frame) {c : DefectedView.Config 4} (hc : Function.Injective c)
    (i j₁ j₂ : Fin 4) :
    observe F c i {j₁, j₂} = ⟨false, {(F.toLocal (c j₁), false), (F.toLocal (c j₂), false)}⟩ := by
  have h1 : (decide (∃ j, j ≠ i ∧ c j = c i)) = false :=
    decide_eq_false (by rintro ⟨j, hj, e⟩; exact hj (hc e))
  have h2 : ∀ j, (decide (1 < (({j₁, j₂} : Finset (Fin 4)).filter (fun l => c l = c j)).card))
      = false := by
    intro j
    refine decide_eq_false (not_lt.2 (Finset.card_le_one.2 ?_))
    intro a ha b hb
    exact hc ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  unfold observe
  rw [h1]
  congr 1
  rw [Finset.image_insert, Finset.image_singleton, h2, h2]

theorem card_off {c : DefectedView.Config 4} (hc : Function.Injective c) (i : Fin 4) :
    (offRobots c i).card = 3 := by
  have : offRobots c i = Finset.univ.erase i := by
    ext j
    simp [offRobots, hc.eq_iff]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ i)]
  rfl

theorem look_two (alg : Program) {g : Fin 4 → ℂ} (hg : Function.Injective g)
    (i j₁ j₂ l : Fin 4) (hd : j₁ ≠ i ∧ j₂ ≠ i ∧ j₁ ≠ j₂)
    (hcov : ∀ x, x = i ∨ x = j₁ ∨ x = j₂ ∨ x = l)
    (n₁ : ‖g i - g j₁‖ ≤ ‖g i - g l‖) (n₂ : ‖g i - g j₂‖ ≤ ‖g i - g l‖)
    (u a b : ℂ) (hu : u ≠ 0) (ha : g j₁ = g i + u * a) (hb : g j₂ = g i + u * b) :
    ∃ (F : Frame) (S : Finset (Fin 4)), F.origin = cx (g i) ∧
      DistanceView 2 (fun k => cx (g k)) i S ∧
      cx (g i + u * xc (alg (two a b))) = F.toGlobal (alg (observe F (fun k => cx (g k)) i S)) := by
  have hc : Function.Injective (fun k => cx (g k)) := cx_inj.comp hg
  obtain ⟨F, hF, hG⟩ := exists_frame (g i) u hu
  refine ⟨F, {j₁, j₂}, hF, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [offRobots, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_insert.1 hx with h | h
    · rw [h]; exact fun e => hd.1 (hc e)
    · rw [Finset.mem_singleton.1 h]; exact fun e => hd.2.1 (hc e)
  · rw [card_off hc, Finset.card_pair hd.2.2]; rfl
  · intro x hx y hy hy'
    have hyl : y = l := by
      rcases hcov y with h | h | h | h
      · exact absurd (by rw [h]) (Finset.mem_filter.1 hy).2
      · exact absurd (by simp [h]) hy'
      · exact absurd (by simp [h]) hy'
      · exact h
    rw [hyl, dist_cx, dist_cx]
    rcases Finset.mem_insert.1 hx with h | h
    · rw [h]; exact n₁
    · rw [Finset.mem_singleton.1 h]; exact n₂
  · rw [observe_pair F hc]
    have e1 : F.toLocal (cx (g j₁)) = cx a := by rw [ha, ← hG, Frame.toLocal_toGlobal]
    have e2 : F.toLocal (cx (g j₂)) = cx b := by rw [hb, ← hG, Frame.toLocal_toGlobal]
    rw [e1, e2, ← hG, cx_xc]
    rfl

theorem inj4 {x₀ x₁ x₂ x₃ : ℂ} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h12 : x₁ ≠ x₂)
    (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) : Function.Injective ![x₀, x₁, x₂, x₃] := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd h h01
    | exact absurd h h02
    | exact absurd h h03
    | exact absurd h h12
    | exact absurd h h13
    | exact absurd h h23
    | exact absurd h.symm h01
    | exact absurd h.symm h02
    | exact absurd h.symm h03
    | exact absurd h.symm h12
    | exact absurd h.symm h13
    | exact absurd h.symm h23

/-! ## What a solver of the row must do -/

/-- The program gathers from every start at four distinct points: what the row denies. -/
def Solver (alg : Program) : Prop :=
  ∀ c : DefectedView.Config 4, Function.Injective c → DefectedSsync.Gathers 2 alg c

theorem norm_le_add {a b : ℂ} (h : 0 ≤ a.re * b.re + a.im * b.im) : ‖a‖ ≤ ‖a + b‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [mul_self_nonneg b.re, mul_self_nonneg b.im]

theorem normSq_pos' {a : ℂ} (h : a ≠ 0) : 0 < a.re * a.re + a.im * a.im := by
  rw [← Complex.normSq_apply]
  exact Complex.normSq_pos.2 h

/-- **A solver never sends a lone robot that sees two lone robots to one of them.** The two points
and the robot are completed to a parallelogram in which the opposite robot has the same view; the
two are activated together and make two points with two robots each. This excludes the cases (S2)
and (S3) of Lemma 3 of [Aliberti2025Defected], hence its algorithm A3P. -/
theorem Solver.not_to_seen {alg : Program} (hs : Solver alg) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) : xc (alg (two a b)) ≠ a := by
  intro ht
  have hA : ({0, 1} : Set (Fin 4)).Nonempty := ⟨0, by simp⟩
  have pa := normSq_pos' ha
  have pb := normSq_pos' hb
  rcases le_total 0 (a.re * b.re + a.im * b.im) with hd | hd
  · have hsum : a + b ≠ 0 := by
      intro e
      have e1 : b = -a := by linear_combination e
      rw [e1, Complex.neg_re, Complex.neg_im] at hd
      nlinarith
    have hg : Function.Injective ![0, a + b, a, b] :=
      inj4 hsum.symm ha.symm hb.symm (fun e => hb (by linear_combination e))
        (fun e => ha (by linear_combination e)) hab
    have na : ‖a‖ ≤ ‖a + b‖ := norm_le_add hd
    have nb : ‖b‖ ≤ ‖a + b‖ := by
      rw [add_comm a b]
      exact norm_le_add (by linarith)
    refine pairs_fail alg hab (gathers_step hA (mkStep ?_ ?_) (hs _ (cx_inj.comp hg)))
    · rintro i (rfl | rfl)
      · have := look_two alg hg 0 2 3 1 (by decide) (by decide)
          (by show ‖0 - a‖ ≤ ‖0 - (a + b)‖; simpa only [zero_sub, norm_neg] using na)
          (by show ‖0 - b‖ ≤ ‖0 - (a + b)‖; simpa only [zero_sub, norm_neg] using nb)
          1 a b one_ne_zero (by show a = 0 + 1 * a; ring) (by show b = 0 + 1 * b; ring)
        rw [ht] at this
        have e : (![0, a + b, a, b] : Fin 4 → ℂ) 0 + 1 * a = a := by
          show 0 + 1 * a = a; ring
        rw [e] at this
        exact this
      · have := look_two alg hg 1 3 2 0 (by decide) (by decide)
          (by show ‖a + b - b‖ ≤ ‖a + b - 0‖; simpa using na)
          (by show ‖a + b - a‖ ≤ ‖a + b - 0‖; simpa using nb)
          (-1) a b (by norm_num) (by show b = a + b + -1 * a; ring)
          (by show a = a + b + -1 * b; ring)
        rw [ht] at this
        have e : (![0, a + b, a, b] : Fin 4 → ℂ) 1 + -1 * a = b := by
          show a + b + -1 * a = b; ring
        rw [e] at this
        exact this
    · intro i hi
      fin_cases i
      · exact absurd (by simp) hi
      · exact absurd (by simp) hi
      · rfl
      · rfl
  · have hne : a ≠ b - a := by
      intro e
      have e1 : b = 2 * a := by linear_combination -e
      have r : b.re = 2 * a.re := by rw [e1]; simp
      have m : b.im = 2 * a.im := by rw [e1]; simp
      rw [r, m] at hd
      nlinarith
    have hg : Function.Injective ![0, b, a, b - a] :=
      inj4 hb.symm ha.symm (fun e => hab (by linear_combination e)) hab.symm
        (fun e => ha (by linear_combination e)) hne
    have na : ‖a‖ ≤ ‖b - a‖ := by
      have := norm_le_add (a := -a) (b := b) (by
        rw [Complex.neg_re, Complex.neg_im]; linarith)
      rwa [norm_neg, neg_add_eq_sub] at this
    have nb : ‖b‖ ≤ ‖b - a‖ := by
      have := norm_le_add (a := b) (b := -a) (by
        rw [Complex.neg_re, Complex.neg_im]; linarith)
      rwa [← sub_eq_add_neg] at this
    refine pairs_fail alg hne (gathers_step hA (mkStep ?_ ?_) (hs _ (cx_inj.comp hg)))
    · rintro i (rfl | rfl)
      · have := look_two alg hg 0 2 1 3 (by decide) (by decide)
          (by show ‖0 - a‖ ≤ ‖0 - (b - a)‖; simpa only [zero_sub, norm_neg] using na)
          (by show ‖0 - b‖ ≤ ‖0 - (b - a)‖; simpa only [zero_sub, norm_neg] using nb)
          1 a b one_ne_zero (by show a = 0 + 1 * a; ring) (by show b = 0 + 1 * b; ring)
        rw [ht] at this
        have e : (![0, b, a, b - a] : Fin 4 → ℂ) 0 + 1 * a = a := by
          show 0 + 1 * a = a; ring
        rw [e] at this
        exact this
      · have := look_two alg hg 1 3 0 2 (by decide) (by decide)
          (by show ‖b - (b - a)‖ ≤ ‖b - a‖; simpa using na)
          (by show ‖b - 0‖ ≤ ‖b - a‖; simpa using nb)
          (-1) a b (by norm_num) (by show b - a = b + -1 * a; ring)
          (by show 0 = b + -1 * b; ring)
        rw [ht] at this
        have e : (![0, b, a, b - a] : Fin 4 → ℂ) 1 + -1 * a = b - a := by
          show b + -1 * a = b - a; ring
        rw [e] at this
        exact this
    · intro i hi
      fin_cases i
      · exact absurd (by simp) hi
      · exact absurd (by simp) hi
      · rfl
      · rfl

theorem norm_le_of_mul {A B w s τ : ℂ} (hA : A = w * s) (hB : B = 2 * w * τ) (hs : ‖s‖ ≤ 2)
    (hτ : ‖τ‖ = 1) : ‖A‖ ≤ ‖B‖ := by
  rw [hA, hB, norm_mul, norm_mul, norm_mul, hτ, Complex.norm_ofNat]
  nlinarith [norm_nonneg w]

theorem sq_not_gathered {z w : ℂ} (hw : w ≠ 0) {y₁ y₃ : ℂ} :
    ¬ DefectedView.Gathered (fun k => cx ((![z + w, y₁, z - w, y₃] : Fin 4 → ℂ) k)) := by
  intro hg
  have h : z + w = z - w := cx_inj (hg 0 2)
  have : 2 * w = 0 := by linear_combination h
  exact hw (by simpa using this)

/-- **A solver sends the apex of a right isosceles view to the midpoint of the hypotenuse** (the
view of a corner of a square: the midpoint is the centre `h`). Otherwise the four robots of a square
are activated together for ever and stay at the corners of a square with the same centre. -/
theorem Solver.square_midpoint {alg : Program} (hs : Solver alg) {h : ℂ} (hh : h ≠ 0) :
    xc (alg (two (h - Complex.I * h) (h + Complex.I * h))) = h := by
  by_contra hne
  set t := xc (alg (two (h - Complex.I * h) (h + Complex.I * h))) with ht
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have s1 : ‖(1 : ℂ) - Complex.I‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  have s2 : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
  have s3 : ‖Complex.I - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  have s4 : ‖-((1 : ℂ) + Complex.I)‖ ≤ 2 := by rw [norm_neg]; exact s2
  have injsq : ∀ z w : ℂ, w ≠ 0 →
      Function.Injective ![z + w, z + Complex.I * w, z - w, z - Complex.I * w] := by
    intro z w hw
    have hIw : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw
    have r1 : (1 : ℂ) - Complex.I ≠ 0 := fun e => by simpa using congrArg Complex.re e
    have r2 : (1 : ℂ) + Complex.I ≠ 0 := fun e => by simpa using congrArg Complex.re e
    refine inj4 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro e
    · exact mul_ne_zero r1 hw (by linear_combination e)
    · exact hw (by linear_combination e / 2)
    · exact mul_ne_zero r2 hw (by linear_combination e)
    · exact mul_ne_zero r2 hw (by linear_combination e)
    · exact hIw (by linear_combination e / 2)
    · exact mul_ne_zero r1 hw (by linear_combination -e)
  refine not_gathers_of_inv (alg := alg)
    (fun c => ∃ z w : ℂ, w ≠ 0 ∧
      c = fun k => cx ((![z + w, z + Complex.I * w, z - w, z - Complex.I * w] : Fin 4 → ℂ) k))
    (allActive 4) (allActive_isSSync (by norm_num)) ?_ ?_ ⟨0, 1, one_ne_zero, rfl⟩
    (hs _ (cx_inj.comp (injsq 0 1 one_ne_zero)))
  · rintro _ c ⟨z, w, hw, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, w = k * h := ⟨w / h, by field_simp⟩
    have hk : k ≠ 0 := fun e => hw (by rw [e, zero_mul])
    have hIk : Complex.I * k ≠ 0 := mul_ne_zero Complex.I_ne_zero hk
    have hg := injsq z (k * h) hw
    refine ⟨_, mkStep (c' := fun i => cx ((![z + k * (h - t), z + Complex.I * (k * (h - t)),
      z - k * (h - t), z - Complex.I * (k * (h - t))] : Fin 4 → ℂ) i)) ?_
      fun i hi => absurd (Set.mem_univ i) hi,
      z, k * (h - t), mul_ne_zero hk (sub_ne_zero.2 (Ne.symm hne)), rfl⟩
    intro i _
    fin_cases i
    · have := look_two alg hg 0 1 3 2 (by decide) (by decide)
        (norm_le_of_mul (w := k * h) (s := 1 - Complex.I) (τ := 1)
          (by show z + k * h - (z + Complex.I * (k * h)) = _; ring)
          (by show z + k * h - (z - k * h) = _; ring) s1 (by simp))
        (norm_le_of_mul (w := k * h) (s := 1 + Complex.I) (τ := 1)
          (by show z + k * h - (z - Complex.I * (k * h)) = _; ring)
          (by show z + k * h - (z - k * h) = _; ring) s2 (by simp))
        (-k) (h - Complex.I * h) (h + Complex.I * h) (neg_ne_zero.2 hk)
        (by show z + Complex.I * (k * h) = z + k * h + -k * (h - Complex.I * h); ring)
        (by show z - Complex.I * (k * h) = z + k * h + -k * (h + Complex.I * h); ring)
      rw [← ht] at this
      have e : (![z + k * h, z + Complex.I * (k * h), z - k * h, z - Complex.I * (k * h)] :
          Fin 4 → ℂ) 0 + -k * t = z + k * (h - t) := by
        show z + k * h + -k * t = _; ring
      rw [e] at this
      exact this
    · have := look_two alg hg 1 2 0 3 (by decide) (by decide)
        (norm_le_of_mul (w := k * h) (s := 1 + Complex.I) (τ := Complex.I)
          (by show z + Complex.I * (k * h) - (z - k * h) = _; ring)
          (by show z + Complex.I * (k * h) - (z - Complex.I * (k * h)) = _; ring) s2 (by simp))
        (norm_le_of_mul (w := k * h) (s := Complex.I - 1) (τ := Complex.I)
          (by show z + Complex.I * (k * h) - (z + k * h) = _; ring)
          (by show z + Complex.I * (k * h) - (z - Complex.I * (k * h)) = _; ring) s3 (by simp))
        (-(Complex.I * k)) (h - Complex.I * h) (h + Complex.I * h) (neg_ne_zero.2 hIk)
        (by show z - k * h = z + Complex.I * (k * h) + -(Complex.I * k) * (h - Complex.I * h)
            linear_combination (-(k * h)) * hI)
        (by show z + k * h = z + Complex.I * (k * h) + -(Complex.I * k) * (h + Complex.I * h)
            linear_combination (k * h) * hI)
      rw [← ht] at this
      have e : (![z + k * h, z + Complex.I * (k * h), z - k * h, z - Complex.I * (k * h)] :
          Fin 4 → ℂ) 1 + -(Complex.I * k) * t = z + Complex.I * (k * (h - t)) := by
        show z + Complex.I * (k * h) + -(Complex.I * k) * t = _; ring
      rw [e] at this
      exact this
    · have := look_two alg hg 2 3 1 0 (by decide) (by decide)
        (norm_le_of_mul (w := k * h) (s := Complex.I - 1) (τ := -1)
          (by show z - k * h - (z - Complex.I * (k * h)) = _; ring)
          (by show z - k * h - (z + k * h) = _; ring) s3 (by simp))
        (norm_le_of_mul (w := k * h) (s := -(1 + Complex.I)) (τ := -1)
          (by show z - k * h - (z + Complex.I * (k * h)) = _; ring)
          (by show z - k * h - (z + k * h) = _; ring) s4 (by simp))
        k (h - Complex.I * h) (h + Complex.I * h) hk
        (by show z - Complex.I * (k * h) = z - k * h + k * (h - Complex.I * h); ring)
        (by show z + Complex.I * (k * h) = z - k * h + k * (h + Complex.I * h); ring)
      rw [← ht] at this
      have e : (![z + k * h, z + Complex.I * (k * h), z - k * h, z - Complex.I * (k * h)] :
          Fin 4 → ℂ) 2 + k * t = z - k * (h - t) := by
        show z - k * h + k * t = _; ring
      rw [e] at this
      exact this
    · have := look_two alg hg 3 0 2 1 (by decide) (by decide)
        (norm_le_of_mul (w := k * h) (s := -(1 + Complex.I)) (τ := -Complex.I)
          (by show z - Complex.I * (k * h) - (z + k * h) = _; ring)
          (by show z - Complex.I * (k * h) - (z + Complex.I * (k * h)) = _; ring) s4 (by simp))
        (norm_le_of_mul (w := k * h) (s := 1 - Complex.I) (τ := -Complex.I)
          (by show z - Complex.I * (k * h) - (z - k * h) = _; ring)
          (by show z - Complex.I * (k * h) - (z + Complex.I * (k * h)) = _; ring) s1 (by simp))
        (Complex.I * k) (h - Complex.I * h) (h + Complex.I * h) hIk
        (by show z + k * h = z - Complex.I * (k * h) + Complex.I * k * (h - Complex.I * h)
            linear_combination (k * h) * hI)
        (by show z - k * h = z - Complex.I * (k * h) + Complex.I * k * (h + Complex.I * h)
            linear_combination (-(k * h)) * hI)
      rw [← ht] at this
      have e : (![z + k * h, z + Complex.I * (k * h), z - k * h, z - Complex.I * (k * h)] :
          Fin 4 → ℂ) 3 + Complex.I * k * t = z - Complex.I * (k * (h - t)) := by
        show z - Complex.I * (k * h) + Complex.I * k * t = _; ring
      rw [e] at this
      exact this
  · rintro c ⟨z, w, hw, rfl⟩
    exact sq_not_gathered hw

/-- **A solver moves a robot that is at the centre of an equilateral triangle** and sees two of its
corners (`ω` is a primitive cube root of unity). Otherwise start with a robot at the centre and
three at the corners, and activate everybody for ever: each corner looks at the centre and at the
next corner, so the corners stay an equilateral triangle around the centre, and they never reach
the centre by `Solver.not_to_seen`. -/
theorem Solver.centre_leaves {alg : Program} (hs : Solver alg) {ω v : ℂ}
    (hω : ω * ω + ω + 1 = 0) (hv : v ≠ 0) : xc (alg (two v (v * ω))) ≠ 0 := by
  intro h0
  have h3 : ω * ω * ω = 1 := by linear_combination (ω - 1) * hω
  have hω1 : ω ≠ 1 := by
    rintro rfl
    norm_num at hω
  have hωm : 1 + ω ≠ 0 := by
    intro e
    have : ω * ω = 0 := by linear_combination hω - e
    rcases mul_eq_zero.1 this with h | h <;> · rw [h] at hω; norm_num at hω
  have hω0 : ω ≠ 0 := by
    rintro rfl
    norm_num at hω
  have nω : ‖ω‖ = 1 := by
    have h : ‖ω‖ ^ 3 = 1 := by
      rw [← norm_pow, show ω ^ 3 = 1 by linear_combination h3, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have nωω : ‖ω * ω‖ = 1 := by rw [norm_mul, nω, one_mul]
  have d1 : ‖1 - ω‖ ≤ ‖1 - ω * ω‖ := by
    have : 1 - ω * ω = (1 - ω) * -(ω * ω) := by linear_combination -h3
    rw [this, norm_mul, norm_neg, nωω, mul_one]
  have d2 : (1 : ℝ) ≤ ‖1 - ω * ω‖ := by
    refine le_trans ?_ d1
    have h : ‖1 - ω‖ * ‖1 - ω‖ = 3 := by
      rw [← norm_mul, show (1 - ω) * (1 - ω) = -3 * ω by linear_combination hω, norm_mul, nω]
      simp
    nlinarith [norm_nonneg (1 - ω)]
  set t := xc (alg (two (-1) (ω - 1))) with ht
  have htne : 1 + t ≠ 0 := by
    intro e
    refine hs.not_to_seen (a := -1) (b := ω - 1) (by norm_num) (sub_ne_zero.2 hω1) ?_ ?_
    · intro e'
      exact hω0 (by linear_combination -e')
    · linear_combination e
  have injtr : ∀ z w : ℂ, w ≠ 0 →
      Function.Injective ![z, z + w, z + ω * w, z + ω * ω * w] := by
    intro z w hw
    refine inj4 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro e
    · exact hw (by linear_combination -e)
    · exact mul_ne_zero hω0 hw (by linear_combination -e)
    · exact mul_ne_zero (mul_ne_zero hω0 hω0) hw (by linear_combination -e)
    · exact mul_ne_zero (sub_ne_zero.2 hω1.symm) hw (by linear_combination e)
    · exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hω1.symm) hωm) hw (by linear_combination e)
    · exact mul_ne_zero (mul_ne_zero hω0 (sub_ne_zero.2 hω1.symm)) hw (by linear_combination e)
  have nle : ∀ {A B w e s r : ℂ}, A = w * e * s → B = w * e * r → ‖s‖ ≤ ‖r‖ → ‖A‖ ≤ ‖B‖ := by
    intro A B w e s r hA hB h
    rw [hA, hB, norm_mul, norm_mul (w * e)]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have d2' : ‖(1 : ℂ)‖ ≤ ‖1 - ω * ω‖ := by rw [norm_one]; exact d2
  refine not_gathers_of_inv (alg := alg)
    (fun c => ∃ z w : ℂ, w ≠ 0 ∧
      c = fun k => cx ((![z, z + w, z + ω * w, z + ω * ω * w] : Fin 4 → ℂ) k))
    (allActive 4) (allActive_isSSync (by norm_num)) ?_ ?_ ⟨0, 1, one_ne_zero, rfl⟩
    (hs _ (cx_inj.comp (injtr 0 1 one_ne_zero)))
  · rintro _ c ⟨z, w, hw, rfl⟩
    have hg := injtr z w hw
    refine ⟨_, mkStep (c' := fun i => cx ((![z, z + w * (1 + t), z + ω * (w * (1 + t)),
      z + ω * ω * (w * (1 + t))] : Fin 4 → ℂ) i)) ?_ fun i hi => absurd (Set.mem_univ i) hi,
      z, w * (1 + t), mul_ne_zero hw htne, rfl⟩
    intro i _
    fin_cases i
    · have := look_two alg hg 0 1 2 3 (by decide) (by decide)
        (by show ‖z - (z + w)‖ ≤ ‖z - (z + ω * ω * w)‖
            rw [sub_add_cancel_left, sub_add_cancel_left, norm_neg, norm_neg, norm_mul, nωω,
              one_mul])
        (by show ‖z - (z + ω * w)‖ ≤ ‖z - (z + ω * ω * w)‖
            rw [sub_add_cancel_left, sub_add_cancel_left, norm_neg, norm_neg, norm_mul, norm_mul,
              nωω, nω])
        (w / v) v (v * ω) (div_ne_zero hw hv)
        (by show z + w = z + w / v * v; field_simp)
        (by show z + ω * w = z + w / v * (v * ω); field_simp)
      rw [h0] at this
      have e : (![z, z + w, z + ω * w, z + ω * ω * w] : Fin 4 → ℂ) 0 + w / v * 0 = z := by
        show z + w / v * 0 = z; ring
      rw [e] at this
      exact this
    · have := look_two alg hg 1 0 2 3 (by decide) (by decide)
        (nle (w := w) (e := 1) (s := 1) (r := 1 - ω * ω)
          (by show z + w - z = _; ring) (by show z + w - (z + ω * ω * w) = _; ring) d2')
        (nle (w := w) (e := 1) (s := 1 - ω) (r := 1 - ω * ω)
          (by show z + w - (z + ω * w) = _; ring) (by show z + w - (z + ω * ω * w) = _; ring) d1)
        w (-1) (ω - 1) hw (by show z = z + w + w * -1; ring)
        (by show z + ω * w = z + w + w * (ω - 1); ring)
      rw [← ht] at this
      have e : (![z, z + w, z + ω * w, z + ω * ω * w] : Fin 4 → ℂ) 1 + w * t =
          z + w * (1 + t) := by
        show z + w + w * t = _; ring
      rw [e] at this
      exact this
    · have := look_two alg hg 2 0 3 1 (by decide) (by decide)
        (nle (w := w) (e := ω) (s := 1) (r := 1 - ω * ω)
          (by show z + ω * w - z = _; ring)
          (by show z + ω * w - (z + w) = _; linear_combination w * h3) d2')
        (nle (w := w) (e := ω) (s := 1 - ω) (r := 1 - ω * ω)
          (by show z + ω * w - (z + ω * ω * w) = _; ring)
          (by show z + ω * w - (z + w) = _; linear_combination w * h3) d1)
        (ω * w) (-1) (ω - 1) (mul_ne_zero hω0 hw) (by show z = z + ω * w + ω * w * -1; ring)
        (by show z + ω * ω * w = z + ω * w + ω * w * (ω - 1); ring)
      rw [← ht] at this
      have e : (![z, z + w, z + ω * w, z + ω * ω * w] : Fin 4 → ℂ) 2 + ω * w * t =
          z + ω * (w * (1 + t)) := by
        show z + ω * w + ω * w * t = _; ring
      rw [e] at this
      exact this
    · have := look_two alg hg 3 0 1 2 (by decide) (by decide)
        (nle (w := w) (e := ω * ω) (s := 1) (r := 1 - ω * ω)
          (by show z + ω * ω * w - z = _; ring)
          (by show z + ω * ω * w - (z + ω * w) = _; linear_combination w * ω * h3) d2')
        (nle (w := w) (e := ω * ω) (s := 1 - ω) (r := 1 - ω * ω)
          (by show z + ω * ω * w - (z + w) = _; linear_combination w * h3)
          (by show z + ω * ω * w - (z + ω * w) = _; linear_combination w * ω * h3) d1)
        (ω * ω * w) (-1) (ω - 1) (mul_ne_zero (mul_ne_zero hω0 hω0) hw)
        (by show z = z + ω * ω * w + ω * ω * w * -1; ring)
        (by show z + w = z + ω * ω * w + ω * ω * w * (ω - 1); linear_combination -w * h3)
      rw [← ht] at this
      have e : (![z, z + w, z + ω * w, z + ω * ω * w] : Fin 4 → ℂ) 3 + ω * ω * w * t =
          z + ω * ω * (w * (1 + t)) := by
        show z + ω * ω * w + ω * ω * w * t = _; ring
      rw [e] at this
      exact this
  · rintro c ⟨z, w, hw, rfl⟩ hg
    have h : z = z + w := cx_inj (hg 0 1)
    exact hw (by linear_combination -h)

/-! ## A solver must jump on a robot it does not see -/

theorem toLocal_ne {F F' : Frame} (e : F = F') {x y : P} (h : x ≠ y) :
    F.toLocal x ≠ F'.toLocal y := by
  subst e
  intro h'
  exact h (by rw [← F.toGlobal_toLocal x, h', F.toGlobal_toLocal])

/-- From four distinct points, no frame and no view send a robot of a solver to a robot it sees. -/
theorem Solver.target_ne_seen {alg : Program} (hs : Solver alg) {c : DefectedView.Config 4}
    (hc : Function.Injective c) {i : Fin 4} {F : Frame} {S : Finset (Fin 4)}
    (hF : F.origin = c i) (hS : DistanceView 2 c i S) {j : Fin 4} (hj : j ∈ S) :
    F.toGlobal (alg (observe F c i S)) ≠ c j := by
  intro h
  have hcard : S.card = 2 := by rw [hS.card, card_off hc]; rfl
  have h0 : F.toLocal (c i) = 0 := by
    rw [← hF, ← toGlobal_zero F, Frame.toLocal_toGlobal]
  have hne0 : ∀ k ∈ S, xc (F.toLocal (c k)) ≠ 0 := by
    intro k hk e
    have hk' : c k ≠ c i := (Finset.mem_filter.1 (hS.sub hk)).2
    refine toLocal_ne (F := F) rfl hk' ?_
    have hz : cx 0 = 0 := by ext m; fin_cases m <;> simp [cx]
    rw [h0, ← cx_xc (F.toLocal (c k)), e, hz]
  have key : ∀ a b : Fin 4, a ≠ b → S = {a, b} → F.toGlobal (alg (observe F c i S)) ≠ c a := by
    rintro a b hab rfl h
    rw [observe_pair F hc] at h
    refine hs.not_to_seen (hne0 a (by simp)) (hne0 b (by simp)) ?_ (?_ :
      xc (alg (two (xc (F.toLocal (c a))) (xc (F.toLocal (c b))))) = _)
    · intro e
      refine toLocal_ne (F := F) rfl (fun e => hab (hc e) : c a ≠ c b) ?_
      rw [← cx_xc (F.toLocal (c a)), e, cx_xc]
    · have h' := congrArg F.toLocal h
      rw [Frame.toLocal_toGlobal] at h'
      unfold two
      rw [cx_xc, cx_xc]
      exact congrArg xc h'
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
  rcases Finset.mem_insert.1 hj with e | e
  · exact key a b hab rfl (e ▸ h)
  · exact key b a hab.symm (Finset.pair_comm a b) (Finset.mem_singleton.1 e ▸ h)

/-- The schedule that activates the four robots one by one. -/
def robin : RoundSchedule (Fin 4) := fun t => {⟨t % 4, Nat.mod_lt _ (by norm_num)⟩}

theorem robin_isSSync : IsSSync robin := by
  refine ⟨fun t => Set.singleton_nonempty _, fun a t => ⟨4 * t + a.1, by omega, ?_⟩⟩
  have ha := a.2
  exact Set.mem_singleton_iff.2 (Fin.ext (show a.1 = (4 * t + a.1) % 4 by omega))

/-- **A solver has a blind jump**: there are four distinct points and a robot that, in every frame
and with every choice of the ties, goes to the point of a robot it does not see. Otherwise the
robots are activated one by one and always stay at four distinct points. -/
theorem Solver.blind_jump {alg : Program} (hs : Solver alg) :
    ∃ c : DefectedView.Config 4, Function.Injective c ∧ ∃ i, ∀ (F : Frame) (S : Finset (Fin 4)),
      F.origin = c i → DistanceView 2 c i S →
      ∃ j, j ≠ i ∧ j ∉ S ∧ F.toGlobal (alg (observe F c i S)) = c j := by
  by_contra hno
  push Not at hno
  refine not_gathers_of_inv (alg := alg) (fun c => Function.Injective c) robin robin_isSSync ?_ ?_
    (c := DefectedDistanceSsyncSanity.startSquare) DefectedDistanceSsyncSanity.square_injective
    (hs _ DefectedDistanceSsyncSanity.square_injective)
  · intro t c hc
    set i : Fin 4 := ⟨t % 4, Nat.mod_lt _ (by norm_num)⟩ with hi
    obtain ⟨F, S, hF, hS, hj⟩ := hno c hc i
    have hall : ∀ j, j ≠ i → F.toGlobal (alg (observe F c i S)) ≠ c j := by
      intro j hji
      by_cases hjS : j ∈ S
      · exact hs.target_ne_seen hc hF hS hjS
      · exact hj j hji hjS
    refine ⟨Function.update c i (F.toGlobal (alg (observe F c i S))), mkStep ?_ ?_, ?_⟩
    · intro k hk
      have hk' : k = i := hk
      subst hk'
      exact ⟨F, S, hF, hS, Function.update_self _ _ _⟩
    · intro k hk
      exact Function.update_of_ne (fun e => hk e) _ _
    · intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
        exact absurd hab (hall b hb)
      · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
        exact absurd hab.symm (hall a ha)
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact hc hab
  · intro c hc hg
    exact absurd (hc (hg 0 1)) (by decide)

/-! ## Traps: what the adversary cannot dodge (case (S1)) -/

/-- As `not_gathers_of_inv`, but the adversary chooses the active set from the current
configuration; robot `t % 4` must be active in round `t`, which makes the schedule fair. -/
theorem not_gathers_of_adaptive {alg : Program} (Inv : DefectedView.Config 4 → Prop)
    (hs : ∀ (a : Fin 4) c, Inv c → ∃ (A : Set (Fin 4)) (c' : DefectedView.Config 4),
      a ∈ A ∧ SsyncStep 2 alg A c c' ∧ Inv c')
    (hng : ∀ c, Inv c → ¬ DefectedView.Gathered c) {c : DefectedView.Config 4} (h : Inv c) :
    ¬ DefectedSsync.Gathers 2 alg c := by
  choose act next ha hn hi using hs
  let tk : ℕ → Fin 4 := fun t => ⟨t % 4, Nat.mod_lt _ (by norm_num)⟩
  let run : ℕ → {c // Inv c} :=
    fun t => Nat.rec ⟨c, h⟩ (fun t x => ⟨next (tk t) x.1 x.2, hi (tk t) x.1 x.2⟩) t
  let σ : RoundSchedule (Fin 4) := fun t => act (tk t) (run t).1 (run t).2
  have hσ : IsSSync σ := by
    refine ⟨fun t => ⟨tk t, ha _ _ _⟩, fun a t => ⟨4 * t + a.1, by omega, ?_⟩⟩
    have e : tk (4 * t + a.1) = a := Fin.ext (by
      show (4 * t + a.1) % 4 = a.1
      have := a.2
      omega)
    have hm : tk (4 * t + a.1) ∈ σ (4 * t + a.1) := ha _ _ _
    exact Eq.subst (motive := fun x => x ∈ σ (4 * t + a.1)) e hm
  intro hg
  obtain ⟨T, hT, -⟩ := hg σ (fun t => (run t).1)
    ⟨hσ, rfl, fun t => hn (tk t) (run t).1 (run t).2⟩
  exact hng _ (run T).2 hT

/-- **A solver has a trap**: four distinct points and a robot `i` such that every round in which `i`
is active, whoever else is active and whatever the frames and ties, puts two robots on one point. -/
theorem Solver.trap {alg : Program} (hs : Solver alg) :
    ∃ c : DefectedView.Config 4, Function.Injective c ∧ ∃ i, ∀ A : Set (Fin 4), i ∈ A →
      ∀ c', SsyncStep 2 alg A c c' → ¬ Function.Injective c' := by
  by_contra hno
  refine not_gathers_of_adaptive (alg := alg) (fun c => Function.Injective c) ?_ ?_
    (c := DefectedDistanceSsyncSanity.startSquare) DefectedDistanceSsyncSanity.square_injective
    (hs _ DefectedDistanceSsyncSanity.square_injective)
  · intro a c hc
    by_contra hn
    exact hno ⟨c, hc, a, fun A hA c' hst hinj => hn ⟨A, c', hA, hst, hinj⟩⟩
  · intro c hc hg
    exact absurd (hc (hg 0 1)) (by decide)

/-- **The partner in a trap**: a solver has four distinct points and two robots `i ≠ j` such that
every look sends `i` onto a robot it does not see, some look sends it onto `j`, and no look sends
`j` away from the occupied points: `j` stays, or jumps itself onto a third robot that it does not
see. -/
theorem Solver.trap_partner {alg : Program} (hs : Solver alg) :
    ∃ c : DefectedView.Config 4, Function.Injective c ∧ ∃ i j, i ≠ j ∧
      (∀ (F : Frame) (S : Finset (Fin 4)), F.origin = c i → DistanceView 2 c i S →
        ∃ l, l ≠ i ∧ l ∉ S ∧ F.toGlobal (alg (observe F c i S)) = c l) ∧
      (∃ (F : Frame) (S : Finset (Fin 4)), F.origin = c i ∧ DistanceView 2 c i S ∧
        F.toGlobal (alg (observe F c i S)) = c j) ∧
      ∀ (F : Frame) (S : Finset (Fin 4)), F.origin = c j → DistanceView 2 c j S →
        F.toGlobal (alg (observe F c j S)) = c j ∨
          ∃ l, l ≠ i ∧ l ≠ j ∧ l ∉ S ∧ F.toGlobal (alg (observe F c j S)) = c l := by
  obtain ⟨c, hc, i, htr⟩ := hs.trap
  have hblind : ∀ (F : Frame) (S : Finset (Fin 4)), F.origin = c i → DistanceView 2 c i S →
      ∃ l, l ≠ i ∧ l ∉ S ∧ F.toGlobal (alg (observe F c i S)) = c l := by
    intro F S hF hS
    by_contra hno
    have hne : ∀ l, l ≠ i → F.toGlobal (alg (observe F c i S)) ≠ c l := by
      intro l hl e
      by_cases hlS : l ∈ S
      · exact hs.target_ne_seen hc hF hS hlS e
      · exact hno ⟨l, hl, hlS, e⟩
    refine htr {i} rfl (Function.update c i (F.toGlobal (alg (observe F c i S)))) (mkStep ?_ ?_) ?_
    · intro m hm
      have hm' : m = i := hm
      subst hm'
      exact ⟨F, S, hF, hS, Function.update_self _ _ _⟩
    · intro m hm
      exact Function.update_of_ne (fun e => hm e) _ _
    · intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
        exact absurd hab (hne b hb)
      · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
        exact absurd hab.symm (hne a ha)
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact hc hab
  obtain ⟨S₀, hS₀⟩ := exists_distanceView 2 c i
  obtain ⟨j, hji, -, hj⟩ := hblind (frameAt (c i)) S₀ rfl hS₀
  refine ⟨c, hc, i, j, hji.symm, hblind, ⟨frameAt (c i), S₀, rfl, hS₀, hj⟩, ?_⟩
  intro F S hF hS
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hstay, hjump⟩ := hno
  have hne : ∀ l, l ≠ i → F.toGlobal (alg (observe F c j S)) ≠ c l := by
    intro l hl e
    by_cases hlj : l = j
    · exact hstay (hlj ▸ e)
    by_cases hlS : l ∈ S
    · exact hs.target_ne_seen hc hF hS hlS e
    · exact hjump ⟨l, hl, hlj, hlS, e⟩
  -- `i` jumps onto the point that `j` leaves in the same round
  set y := F.toGlobal (alg (observe F c j S)) with hy
  have vi : Function.update (Function.update c i (c j)) j y i = c j := by
    rw [Function.update_of_ne hji.symm, Function.update_self]
  have vj : Function.update (Function.update c i (c j)) j y j = y := Function.update_self _ _ _
  have vo : ∀ m, m ≠ i → m ≠ j → Function.update (Function.update c i (c j)) j y m = c m := by
    intro m h1 h2
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  refine htr {i, j} (by simp) (Function.update (Function.update c i (c j)) j y) (mkStep ?_ ?_) ?_
  · rintro m (rfl | hm)
    · exact ⟨frameAt (c m), S₀, rfl, hS₀, vi.trans hj.symm⟩
    · have hm' : m = j := hm
      subst hm'
      exact ⟨F, S, hF, hS, vj⟩
  · intro m hm
    exact vo m (fun e => hm (Or.inl e)) (fun e => hm (Or.inr e))
  · intro a b hab
    by_cases ha : a = i
    · by_cases hb : b = i
      · rw [ha, hb]
      by_cases hb' : b = j
      · rw [ha, hb', vi, vj] at hab
        exact absurd hab.symm hstay
      · rw [ha, vi, vo b hb hb'] at hab
        exact absurd (hc hab).symm hb'
    by_cases ha' : a = j
    · by_cases hb : b = i
      · rw [ha', hb, vi, vj] at hab
        exact absurd hab hstay
      by_cases hb' : b = j
      · rw [ha', hb']
      · rw [ha', vj, vo b hb hb'] at hab
        exact absurd hab (hne b hb)
    by_cases hb : b = i
    · rw [hb, vi, vo a ha ha'] at hab
      exact absurd (hc hab) ha'
    by_cases hb' : b = j
    · rw [hb', vj, vo a ha ha'] at hab
      exact absurd hab.symm (hne a ha)
    · rw [vo a ha ha', vo b hb hb'] at hab
      exact hc hab

/-- **A solver overshoots**: for some shape `(a, b)` of the two seen robots, in every frame (scaled
and turned by `u`), it sends the robot at least as far as the farther of the two. -/
theorem Solver.overshoot {alg : Program} (hs : Solver alg) :
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ ∀ u : ℂ, u ≠ 0 →
      ‖u * a‖ ≤ ‖xc (alg (two (u * a) (u * b)))‖ ∧
      ‖u * b‖ ≤ ‖xc (alg (two (u * a) (u * b)))‖ := by
  obtain ⟨c, hc, i, hj⟩ := hs.blind_jump
  obtain ⟨S, hS⟩ := exists_distanceView 2 c i
  have hcard : S.card = 2 := by rw [hS.card, card_off hc]; rfl
  obtain ⟨j₁, j₂, h12, rfl⟩ := Finset.card_eq_two.1 hcard
  have xinj : ∀ {p q : Fin 4}, p ≠ q → xc (c p) - xc (c q) ≠ 0 := by
    intro p q hpq e
    refine hpq (hc ?_)
    rw [← cx_xc (c p), sub_eq_zero.1 e, cx_xc]
  have h1 : j₁ ≠ i := fun e => (Finset.mem_filter.1 (hS.sub (by simp : j₁ ∈ _))).2 (by rw [e])
  have h2 : j₂ ≠ i := fun e => (Finset.mem_filter.1 (hS.sub (by simp : j₂ ∈ _))).2 (by rw [e])
  refine ⟨xc (c j₁) - xc (c i), xc (c j₂) - xc (c i), xinj h1, xinj h2, ?_, ?_⟩
  · intro e
    exact xinj h12 (by linear_combination e)
  intro u hu
  obtain ⟨F, hF, hG⟩ := exists_frame (xc (c i)) u⁻¹ (inv_ne_zero hu)
  have hloc : ∀ j, F.toLocal (c j) = cx (u * (xc (c j) - xc (c i))) := by
    intro j
    have e : F.toGlobal (cx (u * (xc (c j) - xc (c i)))) = c j := by
      rw [hG, inv_mul_cancel_left₀ hu, add_sub_cancel, cx_xc]
    rw [← Frame.toLocal_toGlobal F (cx (u * (xc (c j) - xc (c i)))), e]
  obtain ⟨j, hji, hjS, ht⟩ := hj F _ (hF.trans (cx_xc _)) hS
  rw [observe_pair F hc, hloc, hloc] at ht
  change F.toGlobal (alg (two (u * (xc (c j₁) - xc (c i))) (u * (xc (c j₂) - xc (c i))))) = c j at ht
  set T := alg (two (u * (xc (c j₁) - xc (c i))) (u * (xc (c j₂) - xc (c i)))) with hT
  rw [← cx_xc T, hG] at ht
  have ht' := congrArg xc ht
  rw [xc_cx] at ht'
  have hTe : xc T = u * (xc (c j) - xc (c i)) := by
    rw [← ht', add_sub_cancel_left, mul_inv_cancel_left₀ hu]
  have hd : ∀ m, dist (c i) (c m) = ‖xc (c m) - xc (c i)‖ := by
    intro m
    rw [← cx_xc (c i), ← cx_xc (c m), dist_cx, xc_cx, xc_cx, norm_sub_rev]
  have hoff : j ∈ offRobots c i :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => hji (hc e)⟩
  have hnear : ∀ m ∈ ({j₁, j₂} : Finset (Fin 4)),
      ‖xc (c m) - xc (c i)‖ ≤ ‖xc (c j) - xc (c i)‖ := by
    intro m hm
    have := hS.3 m hm j hoff hjS
    rwa [hd, hd] at this
  rw [hTe]
  simp only [norm_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hnear j₁ (by simp)) (norm_nonneg _),
    mul_le_mul_of_nonneg_left (hnear j₂ (by simp)) (norm_nonneg _)⟩

/-- **Hull-confined programs**: a lone robot that sees two lone robots goes to a point of the
triangle formed by itself (the origin) and the two. -/
def Confined (alg : Program) : Prop :=
  ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a ≠ b →
    ∃ s r : ℝ, 0 ≤ s ∧ 0 ≤ r ∧ s + r ≤ 1 ∧ xc (alg (two a b)) = s * a + r * b

theorem hull_real {A B D s r : ℝ} (hA : 0 < A) (hBA : B ≤ A) (hD : 0 < D) (s0 : 0 ≤ s)
    (r0 : 0 ≤ r) (hsr : s + r ≤ 1) (h : A ≤ (s + r) * (s * A + r * B) - s * r * D) :
    (s = 1 ∧ r = 0) ∨ (s = 0 ∧ r = 1) := by
  have h1 : s * A + r * B ≤ (s + r) * A := by nlinarith [mul_le_mul_of_nonneg_left hBA r0]
  have h2 := mul_le_mul_of_nonneg_left h1 (add_nonneg s0 r0)
  have h3 : (s + r) * (s + r) ≤ 1 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 hA.le
  have h5 : s * r = 0 := by
    refine le_antisymm (not_lt.1 fun hh => ?_) (mul_nonneg s0 r0)
    have := mul_pos hh hD
    linarith
  have h6 : s + r = 1 := by
    by_contra hne
    have hlt : s + r < 1 := lt_of_le_of_ne hsr hne
    have h7 : (s + r) * (s + r) < 1 := by nlinarith
    have h8 := mul_lt_mul_of_pos_right h7 hA
    rw [h5, zero_mul] at h
    linarith
  rcases mul_eq_zero.1 h5 with e | e
  · exact Or.inr ⟨e, by linarith⟩
  · exact Or.inl ⟨by linarith, e⟩

/-- In a triangle with a corner at the origin, a point at least as far as both other corners is one
of them. -/
theorem hull_far {a b : ℂ} {s r : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s0 : 0 ≤ s)
    (r0 : 0 ≤ r) (hsr : s + r ≤ 1) (h1 : ‖a‖ ≤ ‖(s : ℂ) * a + r * b‖)
    (h2 : ‖b‖ ≤ ‖(s : ℂ) * a + r * b‖) :
    (s : ℂ) * a + r * b = a ∨ (s : ℂ) * a + r * b = b := by
  have pa := normSq_pos' ha
  have pb := normSq_pos' hb
  have pd := normSq_pos' (sub_ne_zero.2 hab)
  have q1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have q2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply] at q1 q2
  have er : ((s : ℂ) * a + r * b).re = s * a.re + r * b.re := by simp
  have ei : ((s : ℂ) * a + r * b).im = s * a.im + r * b.im := by simp
  rw [er, ei] at q1 q2
  rw [Complex.sub_re, Complex.sub_im] at pd
  have hor : (s = 1 ∧ r = 0) ∨ (s = 0 ∧ r = 1) := by
    rcases le_total (b.re * b.re + b.im * b.im) (a.re * a.re + a.im * a.im) with hle | hle
    · refine hull_real pa hle pd s0 r0 hsr (q1.trans (le_of_eq ?_))
      ring
    · have := hull_real pb hle pd r0 s0 (by linarith) (q2.trans (le_of_eq (by ring)))
      tauto
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; simp
  · right; simp

/-- **No hull-confined program is a solver**: for each there is a start at four distinct points from
which it does not gather. This settles case (S1) of Lemma 3 of [Aliberti2025Defected] for the programs
all of whose moves stay inside the triangle of the robot and the two robots it sees. -/
theorem Confined.not_solver {alg : Program} (hcf : Confined alg) :
    ∃ c : DefectedView.Config 4, Function.Injective c ∧ ¬ DefectedSsync.Gathers 2 alg c := by
  by_contra hno
  have hs : Solver alg := fun c hc => by_contra fun h => hno ⟨c, hc, h⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hs.overshoot
  obtain ⟨h1, h2⟩ := h 1 one_ne_zero
  rw [one_mul, one_mul] at h1 h2
  obtain ⟨s, r, s0, r0, hsr, hT⟩ := hcf a b ha hb hab
  rw [hT] at h1 h2
  rcases hull_far ha hb hab s0 r0 hsr h1 h2 with e | e
  · exact hs.not_to_seen ha hb hab (hT.trans e)
  · exact hs.not_to_seen hb ha hab.symm (by rw [two_comm]; exact hT.trans e)

/-! ## Robots that only permute the occupied points (hub task 6244) -/

/-- From the four points `B`, some look in a frame without reflection (such a frame and a choice of
the ties) sends the robot at `B k` to `t`: it sees the robots `k₁` and `k₂`, no farther than the
hidden robot `l`. The engine also admits reflected frames; they are not covered here, so `¬ Look`
says nothing about them. -/
def Look (alg : Program) (B : Fin 4 → ℂ) (k : Fin 4) (t : ℂ) : Prop :=
  ∃ (k₁ k₂ l : Fin 4) (u a b : ℂ), (k₁ ≠ k ∧ k₂ ≠ k ∧ k₁ ≠ k₂) ∧
    (∀ x, x = k ∨ x = k₁ ∨ x = k₂ ∨ x = l) ∧
    ‖B k - B k₁‖ ≤ ‖B k - B l‖ ∧ ‖B k - B k₂‖ ≤ ‖B k - B l‖ ∧ u ≠ 0 ∧
    B k₁ = B k + u * a ∧ B k₂ = B k + u * b ∧ t = B k + u * xc (alg (two a b))

/-- **A solver never lets the robots only permute the occupied points.** Let `B` be four distinct
points. If every robot `k` belongs to a set `A` of robots that have looks which permute the points
of `A` among themselves (staying is the identity), the adversary repeats these rounds for ever. -/
theorem Solver.not_permuting {alg : Program} (hs : Solver alg) {B : Fin 4 → ℂ}
    (hB : Function.Injective B) :
    ¬ ∀ k, ∃ (A : Set (Fin 4)) (ρ : Equiv.Perm (Fin 4)), k ∈ A ∧
      (∀ j ∈ A, Look alg B j (B (ρ j))) ∧ ∀ j, j ∉ A → ρ j = j := by
  intro h
  refine not_gathers_of_adaptive (alg := alg)
    (fun c => ∃ π : Equiv.Perm (Fin 4), c = fun i => cx (B (π i))) ?_ ?_
    ⟨Equiv.refl _, rfl⟩ (hs _ (cx_inj.comp hB))
  · rintro r c ⟨π, rfl⟩
    obtain ⟨A, ρ, hk, hA, hN⟩ := h (π r)
    refine ⟨{i | π i ∈ A}, fun i => cx (B (ρ (π i))), hk, mkStep ?_ ?_, π.trans ρ, rfl⟩
    · intro i hi
      obtain ⟨k₁, k₂, l, u, a, b, hd, hcov, n₁, n₂, hu, ha, hb, ht⟩ := hA (π i) hi
      have := look_two alg (g := fun m => B (π m)) (hB.comp π.injective) i
        (π.symm k₁) (π.symm k₂) (π.symm l)
        ⟨fun e => hd.1 (by rw [← e, Equiv.apply_symm_apply]),
          fun e => hd.2.1 (by rw [← e, Equiv.apply_symm_apply]),
          fun e => hd.2.2 (π.symm.injective e)⟩
        (fun x => by
          rcases hcov (π x) with e | e | e | e
          · exact Or.inl (π.injective e)
          · exact Or.inr (Or.inl (by rw [← e, Equiv.symm_apply_apply]))
          · exact Or.inr (Or.inr (Or.inl (by rw [← e, Equiv.symm_apply_apply])))
          · exact Or.inr (Or.inr (Or.inr (by rw [← e, Equiv.symm_apply_apply]))))
        (by simpa only [Equiv.apply_symm_apply] using n₁)
        (by simpa only [Equiv.apply_symm_apply] using n₂)
        u a b hu (by simpa only [Equiv.apply_symm_apply] using ha)
        (by simpa only [Equiv.apply_symm_apply] using hb)
      rw [ht]
      exact this
    · intro i hi
      show cx (B (ρ (π i))) = cx (B (π i))
      rw [hN _ hi]
  · rintro c ⟨π, rfl⟩ hg
    exact absurd (π.injective (hB (cx_inj (hg 0 1)))) (by decide)

/-- **No robot stays put everywhere**: from every four distinct points, a solver has a robot that
every look without reflection (`Look`) sends away from its point. -/
theorem Solver.someone_leaves {alg : Program} (hs : Solver alg) {B : Fin 4 → ℂ}
    (hB : Function.Injective B) : ∃ k, ¬ Look alg B k (B k) := by
  by_contra h
  push Not at h
  exact hs.not_permuting hB fun k => ⟨Set.univ, Equiv.refl _, Set.mem_univ k,
    fun j _ => h j, fun _ _ => rfl⟩

/-- Two pairs of robots, `{0, 2}` and `{1, 3}`, that stay or swap: no solver. -/
theorem Solver.not_swapping {alg : Program} (hs : Solver alg) {B : Fin 4 → ℂ}
    (hB : Function.Injective B)
    (h0 : (Look alg B 0 (B 0) ∧ Look alg B 2 (B 2)) ∨ (Look alg B 0 (B 2) ∧ Look alg B 2 (B 0)))
    (h1 : (Look alg B 1 (B 1) ∧ Look alg B 3 (B 3)) ∨ (Look alg B 1 (B 3) ∧ Look alg B 3 (B 1))) :
    False := by
  have pair : ∀ i j : Fin 4, i ≠ j →
      (Look alg B i (B i) ∧ Look alg B j (B j)) ∨ (Look alg B i (B j) ∧ Look alg B j (B i)) →
      ∃ (A : Set (Fin 4)) (ρ : Equiv.Perm (Fin 4)), (i ∈ A ∧ j ∈ A) ∧
        (∀ m ∈ A, Look alg B m (B (ρ m))) ∧ ∀ m, m ∉ A → ρ m = m := by
    rintro i j hij (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · refine ⟨{i, j}, Equiv.refl _, by simp, ?_, fun _ _ => rfl⟩
      rintro m (rfl | rfl)
      exacts [hi, hj]
    · refine ⟨{i, j}, Equiv.swap i j, by simp, ?_, ?_⟩
      · rintro m (rfl | rfl)
        · rw [Equiv.swap_apply_left]; exact hi
        · rw [Equiv.swap_apply_right]; exact hj
      · intro m hm
        exact Equiv.swap_apply_of_ne_of_ne (fun e => hm (Or.inl e)) (fun e => hm (Or.inr e))
  obtain ⟨A, ρ, ⟨m0, m2⟩, hA, hN⟩ := pair 0 2 (by decide) h0
  obtain ⟨A', ρ', ⟨m1, m3⟩, hA', hN'⟩ := pair 1 3 (by decide) h1
  refine hs.not_permuting hB fun k => ?_
  fin_cases k
  exacts [⟨A, ρ, m0, hA, hN⟩, ⟨A', ρ', m1, hA', hN'⟩, ⟨A, ρ, m2, hA, hN⟩, ⟨A', ρ', m3, hA', hN'⟩]

/-- **A solver never completes the parallelogram over the largest angle**: a lone robot (at the
origin) that sees `a` and `b`, at most as far from it as from each other, does not jump to `b - a`,
the point that makes `0, a, b, b - a` a parallelogram with the diagonal from `0` to `b`. This is a
blind jump: otherwise the robot at `b` jumps to `a` in the same round, and two points with two
robots each remain. -/
theorem Solver.not_fourth_corner {alg : Program} (hs : Solver alg) {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (na : ‖a‖ ≤ ‖b - a‖) (nb : ‖b‖ ≤ ‖b - a‖) :
    xc (alg (two a b)) ≠ b - a := by
  intro ht
  have hne : b - a ≠ a := by
    intro e
    have e1 : b = 2 * a := by linear_combination e
    rw [e, e1, norm_mul, Complex.norm_ofNat] at nb
    have := norm_pos_iff.2 ha
    linarith
  have hg : Function.Injective ![0, b, b - a, a] :=
    inj4 hb.symm (sub_ne_zero.2 hab.symm).symm ha.symm (fun e => ha (by linear_combination e))
      hab.symm hne
  have hA : ({0, 1} : Set (Fin 4)).Nonempty := ⟨0, by simp⟩
  refine pairs_fail alg hne (gathers_step hA (mkStep ?_ ?_) (hs _ (cx_inj.comp hg)))
  · rintro i (rfl | rfl)
    · have := look_two alg hg 0 3 1 2 (by decide) (by decide)
        (by show ‖0 - a‖ ≤ ‖0 - (b - a)‖; simpa only [zero_sub, norm_neg] using na)
        (by show ‖0 - b‖ ≤ ‖0 - (b - a)‖; simpa only [zero_sub, norm_neg] using nb)
        1 a b one_ne_zero (by show a = 0 + 1 * a; ring) (by show b = 0 + 1 * b; ring)
      rw [ht] at this
      have e : (![0, b, b - a, a] : Fin 4 → ℂ) 0 + 1 * (b - a) = b - a := by
        show 0 + 1 * (b - a) = b - a; ring
      rw [e] at this
      exact this
    · have := look_two alg hg 1 2 0 3 (by decide) (by decide)
        (by show ‖b - (b - a)‖ ≤ ‖b - a‖; simpa using na)
        (by show ‖b - 0‖ ≤ ‖b - a‖; simpa using nb)
        (-1) a b (by norm_num) (by show b - a = b + -1 * a; ring)
        (by show 0 = b + -1 * b; ring)
      rw [ht] at this
      have e : (![0, b, b - a, a] : Fin 4 → ℂ) 1 + -1 * (b - a) = a := by
        show b + -1 * (b - a) = a; ring
      rw [e] at this
      exact this
  · intro i hi
    fin_cases i
    · exact absurd (by simp) hi
    · exact absurd (by simp) hi
    · rfl
    · rfl

/-- **No idle triangle**: let `0, a, b` be a triangle (possibly flat) whose largest angle is at `0`.
If a solver lets the robot at `0`, seeing `a` and `b`, stay in some frame without reflection, then
in no such frame does the robot at `a`, seeing `0` and `b`, stay or jump to `b - a`. (The names of
`a` and `b` may be exchanged.) Otherwise complete the triangle to the parallelogram `0, a, b, b - a`. -/
theorem Solver.no_idle_triangle {alg : Program} (hs : Solver alg) {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (na : ‖a‖ ≤ ‖b - a‖) (nb : ‖b‖ ≤ ‖b - a‖) {r s : ℂ} (hr : r ≠ 0)
    (hs0 : s ≠ 0) (h0 : xc (alg (two (r * a) (r * b))) = 0) :
    xc (alg (two (s * -a) (s * (b - a)))) ≠ 0 ∧
      xc (alg (two (s * -a) (s * (b - a)))) ≠ s * (b - 2 * a) := by
  have hne : a ≠ b - a := by
    intro e
    have e1 : b = 2 * a := by linear_combination -e
    rw [← e, e1, norm_mul, Complex.norm_ofNat] at nb
    have := norm_pos_iff.2 ha
    linarith
  have hB : Function.Injective ![0, a, b, b - a] :=
    inj4 ha.symm hb.symm (sub_ne_zero.2 hab.symm).symm hab hne
      (fun e => ha (by linear_combination e))
  -- the long diagonal
  have hlaw : ‖b - 2 * a‖ * ‖b - 2 * a‖ + ‖b‖ * ‖b‖ =
      2 * (‖a‖ * ‖a‖) + 2 * (‖b - a‖ * ‖b - a‖) := by
    simp only [← sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hbb := mul_self_le_mul_self (norm_nonneg b) nb
  have haa := mul_self_le_mul_self (norm_nonneg a) na
  have d1 : ‖b - a‖ ≤ ‖b - 2 * a‖ :=
    (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 (by
      nlinarith [mul_self_nonneg ‖a‖])
  have d2 : ‖a‖ ≤ ‖b - 2 * a‖ := na.trans d1
  have l0 : Look alg ![0, a, b, b - a] 0 0 := by
    refine ⟨1, 2, 3, r⁻¹, r * a, r * b, by decide, by decide, ?_, ?_, inv_ne_zero hr, ?_, ?_, ?_⟩
    · show ‖0 - a‖ ≤ ‖0 - (b - a)‖; simpa only [zero_sub, norm_neg] using na
    · show ‖0 - b‖ ≤ ‖0 - (b - a)‖; simpa only [zero_sub, norm_neg] using nb
    · show a = 0 + r⁻¹ * (r * a); field_simp; ring
    · show b = 0 + r⁻¹ * (r * b); field_simp; ring
    · rw [h0]; show (0 : ℂ) = 0 + r⁻¹ * 0; ring
  have l2 : Look alg ![0, a, b, b - a] 2 b := by
    refine ⟨3, 0, 1, -r⁻¹, r * a, r * b, by decide, by decide, ?_, ?_,
      neg_ne_zero.2 (inv_ne_zero hr), ?_, ?_, ?_⟩
    · show ‖b - (b - a)‖ ≤ ‖b - a‖; simpa using na
    · show ‖b - 0‖ ≤ ‖b - a‖; simpa using nb
    · show b - a = b + -r⁻¹ * (r * a); field_simp; ring
    · show 0 = b + -r⁻¹ * (r * b); field_simp; ring
    · rw [h0]; show b = b + -r⁻¹ * 0; ring
  have l1 : ∀ t, t = a + s⁻¹ * xc (alg (two (s * -a) (s * (b - a)))) →
      Look alg ![0, a, b, b - a] 1 t := by
    intro t ht
    refine ⟨0, 2, 3, s⁻¹, s * -a, s * (b - a), by decide, by decide, ?_, ?_, inv_ne_zero hs0,
      ?_, ?_, ht⟩
    · show ‖a - 0‖ ≤ ‖a - (b - a)‖
      rw [sub_zero, show a - (b - a) = -(b - 2 * a) by ring, norm_neg]; exact d2
    · show ‖a - b‖ ≤ ‖a - (b - a)‖
      rw [norm_sub_rev, show a - (b - a) = -(b - 2 * a) by ring, norm_neg]; exact d1
    · show 0 = a + s⁻¹ * (s * -a); field_simp; ring
    · show b = a + s⁻¹ * (s * (b - a)); field_simp; ring
  have l3 : ∀ t, t = b - a + -s⁻¹ * xc (alg (two (s * -a) (s * (b - a)))) →
      Look alg ![0, a, b, b - a] 3 t := by
    intro t ht
    refine ⟨2, 0, 1, -s⁻¹, s * -a, s * (b - a), by decide, by decide, ?_, ?_,
      neg_ne_zero.2 (inv_ne_zero hs0), ?_, ?_, ht⟩
    · show ‖b - a - b‖ ≤ ‖b - a - a‖
      rw [show b - a - b = -a by ring, norm_neg, show b - a - a = b - 2 * a by ring]; exact d2
    · show ‖b - a - 0‖ ≤ ‖b - a - a‖
      rw [sub_zero, show b - a - a = b - 2 * a by ring]; exact d1
    · show b = b - a + -s⁻¹ * (s * -a); field_simp; ring
    · show 0 = b - a + -s⁻¹ * (s * (b - a)); field_simp; ring
  constructor
  · intro e
    refine hs.not_swapping hB (Or.inl ⟨l0, l2⟩) (Or.inl ⟨l1 _ ?_, l3 _ ?_⟩) <;> rw [e]
    · show a = a + s⁻¹ * 0; ring
    · show b - a = b - a + -s⁻¹ * 0; ring
  · intro e
    refine hs.not_swapping hB (Or.inl ⟨l0, l2⟩) (Or.inr ⟨l1 _ ?_, l3 _ ?_⟩) <;> rw [e]
    · show b - a = a + s⁻¹ * (s * (b - 2 * a)); field_simp; ring
    · show a = b - a + -s⁻¹ * (s * (b - 2 * a)); field_simp; ring

/-- **No idle parallelogram**: let the sides `a`, `b` of the parallelogram `0, a, a + b, b` be at
most as long as its diagonals (every rectangle is one). Every corner sees its two neighbours. A
solver does not let both kinds of corners stay or jump to the opposite corner. -/
theorem Solver.no_idle_parallelogram {alg : Program} (hs : Solver alg) {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (na : ‖a‖ ≤ ‖a + b‖) (nb : ‖b‖ ≤ ‖a + b‖) (na' : ‖a‖ ≤ ‖b - a‖)
    (nb' : ‖b‖ ≤ ‖b - a‖)
    (h0 : xc (alg (two a b)) = 0 ∨ xc (alg (two a b)) = a + b) :
    xc (alg (two (-a) b)) ≠ 0 ∧ xc (alg (two (-a) b)) ≠ b - a := by
  have hab : a ≠ b := by
    rintro rfl
    rw [sub_self, norm_zero] at na'
    exact ha (norm_le_zero_iff.1 na')
  have hsum : a + b ≠ 0 := by
    intro e
    rw [e, norm_zero] at na
    exact ha (norm_le_zero_iff.1 na)
  have hB : Function.Injective ![0, a, a + b, b] :=
    inj4 ha.symm hsum.symm hb.symm (fun e => hb (by linear_combination -e)) hab
      (fun e => ha (by linear_combination e))
  have l0 : ∀ t, t = 0 + 1 * xc (alg (two a b)) → Look alg ![0, a, a + b, b] 0 t := by
    intro t ht
    refine ⟨1, 3, 2, 1, a, b, by decide, by decide, ?_, ?_, one_ne_zero, ?_, ?_, ht⟩
    · show ‖0 - a‖ ≤ ‖0 - (a + b)‖; simpa only [zero_sub, norm_neg] using na
    · show ‖0 - b‖ ≤ ‖0 - (a + b)‖; simpa only [zero_sub, norm_neg] using nb
    · show a = 0 + 1 * a; ring
    · show b = 0 + 1 * b; ring
  have l2 : ∀ t, t = a + b + -1 * xc (alg (two a b)) → Look alg ![0, a, a + b, b] 2 t := by
    intro t ht
    refine ⟨3, 1, 0, -1, a, b, by decide, by decide, ?_, ?_, by norm_num, ?_, ?_, ht⟩
    · show ‖a + b - b‖ ≤ ‖a + b - 0‖; simpa using na
    · show ‖a + b - a‖ ≤ ‖a + b - 0‖; simpa using nb
    · show b = a + b + -1 * a; ring
    · show a = a + b + -1 * b; ring
  have l1 : ∀ t, t = a + 1 * xc (alg (two (-a) b)) → Look alg ![0, a, a + b, b] 1 t := by
    intro t ht
    refine ⟨0, 2, 3, 1, -a, b, by decide, by decide, ?_, ?_, one_ne_zero, ?_, ?_, ht⟩
    · show ‖a - 0‖ ≤ ‖a - b‖; rw [sub_zero, norm_sub_rev]; exact na'
    · show ‖a - (a + b)‖ ≤ ‖a - b‖
      rw [show a - (a + b) = -b by ring, norm_neg, norm_sub_rev]; exact nb'
    · show 0 = a + 1 * -a; ring
    · show a + b = a + 1 * b; ring
  have l3 : ∀ t, t = b + -1 * xc (alg (two (-a) b)) → Look alg ![0, a, a + b, b] 3 t := by
    intro t ht
    refine ⟨2, 0, 1, -1, -a, b, by decide, by decide, ?_, ?_, by norm_num, ?_, ?_, ht⟩
    · show ‖b - (a + b)‖ ≤ ‖b - a‖
      rw [show b - (a + b) = -a by ring, norm_neg]; exact na'
    · show ‖b - 0‖ ≤ ‖b - a‖; rw [sub_zero]; exact nb'
    · show a + b = b + -1 * -a; ring
    · show 0 = b + -1 * b; ring
  have h02 : (Look alg ![0, a, a + b, b] 0 0 ∧ Look alg ![0, a, a + b, b] 2 (a + b)) ∨
      (Look alg ![0, a, a + b, b] 0 (a + b) ∧ Look alg ![0, a, a + b, b] 2 0) := by
    rcases h0 with e | e
    · exact Or.inl ⟨l0 _ (by rw [e]; ring), l2 _ (by rw [e]; ring)⟩
    · exact Or.inr ⟨l0 _ (by rw [e]; ring), l2 _ (by rw [e]; ring)⟩
  exact ⟨fun e => hs.not_swapping hB h02
      (Or.inl ⟨l1 _ (by rw [e]; show a = _; ring), l3 _ (by rw [e]; show b = _; ring)⟩),
    fun e => hs.not_swapping hB h02
      (Or.inr ⟨l1 _ (by rw [e]; show b = _; ring), l3 _ (by rw [e]; show a = _; ring)⟩)⟩

/-- **Hesitant programs**: a lone robot whose nearest robot `a` is strictly nearer to it than the
other robot `b` it sees, and strictly nearer than `a` and `b` are to each other, stays or jumps to
the fourth corner `a + b`. Nothing is asked of the other views (equal distances, or two robots that
are as close to each other as the nearer is to the robot): there the program may overshoot. -/
def Hesitant (alg : Program) : Prop :=
  ∀ a b : ℂ, a ≠ 0 → ‖a‖ < ‖b‖ → ‖a‖ < ‖b - a‖ →
    xc (alg (two a b)) = 0 ∨ xc (alg (two a b)) = a + b

/-- **No hesitant program is a solver** (it fails from the corners of a `1 × 2` rectangle). -/
theorem Hesitant.not_solver {alg : Program} (hh : Hesitant alg) :
    ∃ c : DefectedView.Config 4, Function.Injective c ∧ ¬ DefectedSsync.Gathers 2 alg c := by
  by_contra hno
  have hs : Solver alg := fun c hc => by_contra fun h => hno ⟨c, hc, h⟩
  have n1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have n2 : ‖2 * Complex.I‖ = 2 := by simp
  have big : ∀ z : ℂ, z.re * z.re = 1 → z.im = 2 → 2 ≤ ‖z‖ := by
    intro z h1 h2
    refine (mul_self_le_mul_self_iff (by norm_num) (norm_nonneg _)).2 ?_
    rw [← sq ‖z‖, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1, h2]
    norm_num
  have s1 : 2 ≤ ‖1 + 2 * Complex.I‖ := big _ (by simp) (by simp)
  have s2 : 2 ≤ ‖2 * Complex.I - 1‖ := big _ (by simp) (by simp)
  have s3 : 2 ≤ ‖2 * Complex.I - -1‖ := big _ (by simp) (by simp)
  have h0 := hh 1 (2 * Complex.I) one_ne_zero (by rw [n1, n2]; norm_num) (by rw [n1]; linarith)
  have h1 := hh (-1) (2 * Complex.I) (by norm_num) (by rw [norm_neg, n1, n2]; norm_num)
    (by rw [norm_neg, n1]; linarith)
  obtain ⟨e1, e2⟩ := hs.no_idle_parallelogram (a := 1) (b := 2 * Complex.I) one_ne_zero (by simp)
    (by rw [n1]; linarith) (by rw [n2]; exact s1) (by rw [n1]; linarith) (by rw [n2]; exact s2) h0
  rcases h1 with e | e
  · exact e1 e
  · exact e2 (e.trans (by ring))

/-- The class of `Hesitant.not_solver` is not covered by `Confined.not_solver`: some hesitant
program overshoots (it sends a robot that sees `2` and `3` to `5`), so it is not confined. -/
theorem exists_hesitant_not_confined : ∃ alg : Program, Hesitant alg ∧ ¬ Confined alg := by
  refine ⟨fun o => if o = two 2 3 then cx 5 else cx 0, ?_, ?_⟩
  · intro a b _ h1 h2
    by_cases e : two a b = two 2 3
    · exfalso
      have e' : ({(cx a, false), (cx b, false)} : Finset (P × Bool)) =
          {(cx 2, false), (cx 3, false)} := congrArg Obs.seen e
      have ma : (cx a, false) ∈ ({(cx 2, false), (cx 3, false)} : Finset (P × Bool)) := by
        rw [← e']; simp
      have mb : (cx b, false) ∈ ({(cx 2, false), (cx 3, false)} : Finset (P × Bool)) := by
        rw [← e']; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true,
        cx_inj.eq_iff] at ma mb
      rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;>
        first
        | (norm_num at h1; done)
        | (norm_num at h2)
    · left
      show xc (if two a b = two 2 3 then cx 5 else cx 0) = 0
      rw [ite_eq_right e, xc_cx]
  · intro hc
    obtain ⟨s, r, s0, r0, hsr, h⟩ := hc 2 3 (by norm_num) (by norm_num) (by norm_num)
    have h' : xc (if two 2 3 = two 2 3 then cx 5 else cx 0) = s * 2 + r * 3 := h
    rw [ite_eq_left rfl, xc_cx] at h'
    have := congrArg Complex.re h'
    simp at this
    linarith

/-! ## The statements over the generated model -/

/-- **Theorem 1 of [Aliberti2025Defected] over the generated model**: no program gathers four
robots from every start with exactly two occupied points. This is not the row. -/
theorem two_points_question :
    QuestionOnT model_defected_distance_ssync (fun w => model_defected_distance_ssync.size w = 2)
      (Bound.exact 4) Bound.finite Bound.finite Bound.finite := by
  refine QuestionOnT.of_forall fun alg C _ => ?_
  have h01 : (0 : ℂ) ≠ 1 := zero_ne_one
  refine ⟨(⟨4, pq 0 1⟩ : DefectedView.World), ⟨show 3 ≤ 4 by norm_num, show (4 : ℕ) = 4 from rfl⟩,
    ?_, pairs_fail alg h01⟩
  show (Finset.univ.image (pq 0 1)).card = 2
  have : Finset.univ.image (pq 0 1) = {cx 0, cx 1} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [this, Finset.card_pair fun e => h01 (cx_inj e)]

/-- The necessary conditions proved above, for a program. -/
structure Candidate (alg : Program) : Prop where
  not_to_seen : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a ≠ b → xc (alg (two a b)) ≠ a
  square_midpoint : ∀ h : ℂ, h ≠ 0 →
    xc (alg (two (h - Complex.I * h) (h + Complex.I * h))) = h
  centre_leaves : ∀ ω v : ℂ, ω * ω + ω + 1 = 0 → v ≠ 0 → xc (alg (two v (v * ω))) ≠ 0
  blind_jump : ∃ c : DefectedView.Config 4, Function.Injective c ∧ ∃ i,
    ∀ (F : Frame) (S : Finset (Fin 4)), F.origin = c i → DistanceView 2 c i S →
      ∃ j, j ≠ i ∧ j ∉ S ∧ F.toGlobal (alg (observe F c i S)) = c j
  trap : ∃ c : DefectedView.Config 4, Function.Injective c ∧ ∃ i, ∀ A : Set (Fin 4), i ∈ A →
    ∀ c', SsyncStep 2 alg A c c' → ¬ Function.Injective c'
  not_fourth_corner : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a ≠ b → ‖a‖ ≤ ‖b - a‖ → ‖b‖ ≤ ‖b - a‖ →
    xc (alg (two a b)) ≠ b - a
  not_permuting : ∀ B : Fin 4 → ℂ, Function.Injective B →
    ¬ ∀ k, ∃ (A : Set (Fin 4)) (ρ : Equiv.Perm (Fin 4)), k ∈ A ∧
      (∀ j ∈ A, Look alg B j (B (ρ j))) ∧ ∀ j, j ∉ A → ρ j = j

theorem Solver.candidate {alg : Program} (hs : Solver alg) : Candidate alg :=
  ⟨fun _ _ ha hb hab => hs.not_to_seen ha hb hab, fun _ hh => hs.square_midpoint hh,
    fun _ _ hω hv => hs.centre_leaves hω hv, hs.blind_jump, hs.trap,
    fun _ _ ha hb hab na nb => hs.not_fourth_corner ha hb hab na nb,
    fun _ hB => hs.not_permuting hB⟩

/-- **A reduction, not the row**: the row holds if every `Candidate` fails from some start at four
distinct points. The hypothesis is OPEN. -/
theorem row_of_no_candidate (hopen : ∀ alg, Candidate alg → ¬ Solver alg) :
    Claims.gathering.obligation_optimal_colours_defected_distance_ssync
      model_defected_distance_ssync model_defected_distance_ssync_assumptions := by
  rintro ⟨alg, C, -, -, -, -, hall⟩
  have hs : Solver alg := by
    intro c hc
    refine hall (⟨4, c⟩ : DefectedView.World)
      ⟨⟨show 3 ≤ 4 by norm_num, show (4 : ℕ) = 4 from rfl⟩, ?_⟩
    show (Finset.univ.image c).card = 4
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  exact hopen alg hs.candidate hs

end

end MobilityMatters.Survey.Gathering.RowsDefectedDistanceSsync
