module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.LinearCombination.Lemmas

@[expose] public section

namespace MobilityMatters.Variants.Separation.AsyncHaiku

open Finset

/-!
# Separation of unconscious coloured robots, variant `async` (one common axis)

Survey variant `separation/async` (ASYNC, one common axis; lower bound "impossible if some
robot is uniquely coloured"). Source paper: Flocchini, Pattanayak, Piselli, Santoro, Yamauchi,
*Asynchronous Separation of Unconscious Colored Robots*, CANDARW 2024, IEEE, pp. 183-190
(`papers/Flocchini2025Separation.pdf`, read with `pdftotext`; IEEE pages 184-189).

## The model (what is formalised)

* Robots are points of the plane `Pt := ℝ × ℝ`, indexed by `Robot := Fin 6`. Each robot has a
  fixed colour `Colour := Fin 2` (the colours are given, not chosen). A robot does not see its
  own colour (unconscious); it sees the position and colour of the others.
* A Look gives a *snapshot*: the multiset of (position, colour) of the other robots, in the
  robot's own coordinates (origin at the robot). The snapshot is anonymous (no robot labels).
  Compute is a function `Alg` of the snapshot only (oblivious, silent, homogeneous).
* Frames: robot `i` sees the plane through the rotation `R^[f i]`, where `R` is the rotation by
  120 degrees. This is an instance of the *no-axis* model (frames arbitrary, as in the paper's
  Theorem 1), not of the one-common-axis model of the survey variant: a common axis forces every
  frame to fix the direction of the y-axis, and `R^[k]` with `k % 3 ≠ 0` does not.
* Scheduler: the executions formalised are fully synchronous (every robot runs one cycle per
  step, with rigid moves). A fully synchronous execution is a legal ASYNC execution (fair, all
  cycles of equal length), so an impossibility for these executions is an impossibility for ASYNC.
* Goal, separation into lines (weak form, `SepL`): every colour class is collinear, and robots of
  different colours are at different points. Separation into parallel lines implies this, so
  "never `SepL`" implies "never separated into lines".
* Start (`startOK`): the paper's assumptions, distinct positions and every colour held by at
  least two robots.

## Table: paper statement -> Lean name -> status

| Source (Flocchini et al., 2024) | Lean name | Status |
|---|---|---|
| Theorem 1 (p. 185): no agreement on the axis, `n ≥ 6`: impossible from every start | `no_axis_impossible` (`n = 6`: two colours of three robots, rotational frames, fully synchronous executions, every algorithm) | PROVED (for `n = 6` only; the paper's argument is for `n = g·k` with groups on regular `k`-gons, and only the `6`-robot instance is formalised) |
| Theorem 1, non-vacuity (the goal is reachable in this model) | `no_axis_nonvacuous` (the stay-still algorithm from a separated start) | PROVED |
| Survey lower bound `async`: impossible if some robot is uniquely coloured | none | STATED ONLY. The paper has no such statement or proof. Its only impossibility is Theorem 1 (no axis). With one axis, the uniquely coloured case is only excluded as a hypothesis (Section V: "provided that no robot is uniquely colored"). |
| Theorem 2 (p. 188): ASYNC separation into lines with one common axis, no uniquely coloured robot, `O(n(h+w)/δ)` epochs | none | STATED ONLY (the algorithm is not formalised) |
| Section IV (p. 189): solutions for `n ≤ 4` | none | STATED ONLY |

## Proof of Theorem 1 as formalised

Take the rotation `R` by 120 degrees and six robots. Colour 0 is the orbit `(1,0), R(1,0),
R²(1,0)` and colour 1 is the orbit `(2,0), R(2,0), R²(2,0)`; `sig i` is the next robot of the
orbit of `i`. The frame exponents satisfy `fr (sig i) ≡ fr i + 2 (mod 3)`, so the frame of
`sig i` is the frame of `i` composed with `R⁻¹`. By induction on the steps of a fully
synchronous execution, for *every* algorithm `ψ`, the configuration satisfies
`pos (sig i) = R (pos i)`: the snapshots of `sig i` and `i` coincide, so the two robots compute
the same destination in their frames, and the global destinations are related by `R`.
A colour class containing a point `x ≠ 0` contains the non-collinear triangle `x, R x, R² x`
(its determinant is `3√3/2 · |x|²`). If `pos 0 = 0` and `pos 3 = 0`, two colours share a point.
So at each time some colour class is not collinear, or the two colours meet.

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(c) result in its own model, no bridge possible**. Record
`separation/async/lower_bound/Flocchini2025Separation`: catalogue linkage
`UNSUPPORTED_OR_COMMENT_ONLY`, no generated declaration; the result here is Theorem 1 (no axis),
not that record's bound, and it is false in the one-axis model of the variant. It duplicates the
`n = 6` instance of `Variants/Separation/Async.lean` (`no_algorithm_separates_n6`) in another
encoding and adds the non-vacuity witness `no_axis_nonvacuous`. Only the root
`MobilityMatters.lean` imports this module.
-/

/-- The plane. -/
abbrev Pt := ℝ × ℝ

/-- The colours (two colours). -/
abbrev Colour := Fin 2

/-- Six robots (`n = 6`). -/
abbrev Robot := Fin 6

/-- The rotation by 120 degrees about the origin. -/
noncomputable def R (x : Pt) : Pt :=
  (-(1/2) * x.1 - (Real.sqrt 3 / 2) * x.2, (Real.sqrt 3 / 2) * x.1 - (1/2) * x.2)

/-- The compute function of an oblivious, anonymous algorithm: it sees the multiset of
(position, colour) of the other robots, in its own coordinates, and returns a destination in
its own coordinates. -/
abbrev Alg := Multiset (Pt × Colour) → Pt

/-- The snapshot of robot `i` in the configuration `p`, with colours `c` and frame exponents
`f` (the frame of `i` is `R^[f i]`, its origin at `p i`). -/
noncomputable def snap (f : Robot → ℕ) (c : Robot → Colour) (p : Robot → Pt) (i : Robot) :
    Multiset (Pt × Colour) :=
  ∑ j ∈ univ.erase i, ({(R^[f i] (p j - p i), c j)} : Multiset (Pt × Colour))

/-- One fully synchronous step: robot `i` moves to `p i + R^[2 f i] d`, where `d` is its
destination in its frame (`R^[2 f i]` inverts `R^[f i]`, since `R^[3] = id`). -/
noncomputable def stepP (f : Robot → ℕ) (c : Robot → Colour) (ψ : Alg) (p : Robot → Pt) :
    Robot → Pt :=
  fun i => p i + R^[2 * f i] (ψ (snap f c p i))

/-- The execution from `p0`: `exec f c ψ p0 t` is the configuration after `t` steps. -/
noncomputable def exec (f : Robot → ℕ) (c : Robot → Colour) (ψ : Alg) (p0 : Robot → Pt) :
    ℕ → (Robot → Pt)
  | 0 => p0
  | t + 1 => stepP f c ψ (exec f c ψ p0 t)

/-- Three points are collinear. -/
def Collinear3 (x y z : Pt) : Prop :=
  (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1) = 0

/-- Separation into lines (weak form): every colour class is collinear, and robots of different
colours are at different points. -/
def SepL (c : Robot → Colour) (p : Robot → Pt) : Prop :=
  (∀ i j k, c j = c i → c k = c i → Collinear3 (p i) (p j) (p k)) ∧
    (∀ i j, c i ≠ c j → p i ≠ p j)

/-- The paper's start assumptions: distinct positions, and every colour held by at least two
robots. -/
def startOK (c : Robot → Colour) (p : Robot → Pt) : Prop :=
  Function.Injective p ∧ ∀ i, ∃ j, j ≠ i ∧ c j = c i

/-! ## The rotation -/

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma R_add (x y : Pt) : R (x + y) = R x + R y := by
  refine Prod.ext ?_ ?_ <;> simp only [R, Prod.fst_add, Prod.snd_add] <;> ring

lemma R_sub (x y : Pt) : R (x - y) = R x - R y := by
  refine Prod.ext ?_ ?_ <;> simp only [R, Prod.fst_sub, Prod.snd_sub] <;> ring

lemma R_zero : R 0 = 0 := by
  refine Prod.ext ?_ ?_ <;> simp [R]

/-- `R³ = id` (uses `√3² = 3`). -/
lemma R_cube (x : Pt) : R (R (R x)) = x := by
  refine Prod.ext ?_ ?_
  · simp only [R]
    linear_combination ((3/8) * x.1 + (Real.sqrt 3 / 8) * x.2) * sqrt3_sq
  · simp only [R]
    linear_combination (-(Real.sqrt 3 / 8) * x.1 + (3/8) * x.2) * sqrt3_sq

/-- `R² x` in coordinates (uses `√3² = 3`). -/
lemma R_sq (x : Pt) :
    R (R x) = (-(1/2) * x.1 + (Real.sqrt 3 / 2) * x.2, -(Real.sqrt 3 / 2) * x.1 - (1/2) * x.2) := by
  refine Prod.ext ?_ ?_
  · simp only [R]
    linear_combination (-(1/4) * x.1) * sqrt3_sq
  · simp only [R]
    linear_combination (-(1/4) * x.2) * sqrt3_sq

/-- The determinant of the triangle `x, R x, R² x` is `3√3/2 · |x|²`. -/
lemma det_formula (x : Pt) :
    ((R x).1 - x.1) * ((R (R x)).2 - x.2) - ((R x).2 - x.2) * ((R (R x)).1 - x.1)
      = 3 * Real.sqrt 3 / 2 * (x.1 ^ 2 + x.2 ^ 2) := by
  rw [R_sq]
  simp only [R]
  ring

lemma sumsq_pos (x : Pt) (hx : x ≠ 0) : 0 < x.1 ^ 2 + x.2 ^ 2 := by
  by_contra h
  apply hx
  have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  exact Prod.ext h1 h2

/-- The orbit `x, R x, R² x` of a non-zero point is not collinear. -/
lemma not_collinear_orbit (x : Pt) (hx : x ≠ 0) : ¬ Collinear3 x (R x) (R (R x)) := by
  intro h
  unfold Collinear3 at h
  rw [det_formula] at h
  have hpos : 0 < 3 * Real.sqrt 3 / 2 * (x.1 ^ 2 + x.2 ^ 2) :=
    mul_pos (by positivity) (sumsq_pos x hx)
  linarith

lemma iter_mod (k : ℕ) (x : Pt) : R^[k] x = R^[k % 3] x := by
  have key : ∀ q r : ℕ, ∀ y : Pt, R^[3 * q + r] y = R^[r] y := by
    intro q
    induction q with
    | zero => intro r y; simp
    | succ q ih =>
      intro r y
      rw [show 3 * (q + 1) + r = (3 * q + r) + 3 by ring, Function.iterate_add_apply]
      have h3 : R^[3] y = y := R_cube y
      rw [h3]
      exact ih r y
  conv_lhs => rw [← Nat.div_add_mod k 3]
  exact key _ _ _

lemma iter_shift (k : ℕ) (x : Pt) : R^[k] (R x) = R^[k + 1] x :=
  (Function.iterate_succ_apply R k x).symm

lemma iter_shift' (k : ℕ) (x : Pt) : R (R^[k] x) = R^[k + 1] x :=
  (Function.iterate_succ_apply' R k x).symm

/-! ## The symmetric start and frames -/

/-- `sig i` is the next robot of the orbit of `i`. -/
def sig : Robot → Robot := ![1, 2, 0, 4, 5, 3]

/-- Frame exponents: robot `i` sees the plane through `R^[fr i]`. -/
def fr : Robot → ℕ := ![0, 2, 1, 0, 2, 1]

/-- Colours: robots 0, 1, 2 have colour 0; robots 3, 4, 5 have colour 1. -/
def col : Robot → Colour := ![0, 0, 0, 1, 1, 1]

/-- The start: two triangles, the orbit of `(1,0)` and the orbit of `(2,0)` under `R`. -/
noncomputable def p0 : Robot → Pt :=
  ![(1, 0), (-1/2, Real.sqrt 3 / 2), (-1/2, -(Real.sqrt 3 / 2)),
    (2, 0), (-1, Real.sqrt 3), (-1, -Real.sqrt 3)]

lemma sig_ne : ∀ i a : Robot, a ≠ i → sig a ≠ sig i := by decide

lemma sig_surj : ∀ i b : Robot, b ≠ sig i → ∃ a, a ≠ i ∧ sig a = b := by decide

lemma fr_shift : ∀ i : Robot, (fr (sig i) + 1) % 3 = fr i % 3 := by decide

lemma fr_double : ∀ i : Robot, (2 * fr (sig i)) % 3 = (2 * fr i + 1) % 3 := by decide

lemma col_sig : ∀ i : Robot, col (sig i) = col i := by decide

lemma p0_equiv : ∀ i : Robot, p0 (sig i) = R (p0 i) := by
  intro i
  fin_cases i <;> refine Prod.ext ?_ ?_ <;> simp [p0, sig, R] <;> nlinarith [sqrt3_sq]

lemma p0_inj : Function.Injective p0 := by
  intro a b h
  by_contra hne
  have hs := sqrt3_pos
  fin_cases a <;> fin_cases b <;>
    first
    | exact hne rfl
    | (simp [p0, Prod.ext_iff] at h <;> norm_num at h <;> linarith)

lemma p0_start : startOK col p0 := by
  refine ⟨p0_inj, ?_⟩
  decide

/-- The snapshot of `sig i` equals the snapshot of `i`, when the configuration is `R`-symmetric
along `sig`. -/
lemma snap_equiv (p : Robot → Pt) (hp : ∀ j, p (sig j) = R (p j)) (i : Robot) :
    snap fr col p (sig i) = snap fr col p i := by
  unfold snap
  symm
  apply Finset.sum_nbij sig
  · intro a ha
    simp only [Finset.mem_erase, mem_univ, and_true] at ha ⊢
    exact sig_ne i a ha
  · intro a _ b _ hab
    by_contra hne
    exact sig_ne b a hne hab
  · intro b hb
    have hb' : b ≠ sig i := Finset.ne_of_mem_erase (Finset.mem_coe.mp hb)
    obtain ⟨a, ha, hab⟩ := sig_surj i b hb'
    exact ⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩), hab⟩
  · intro a _
    have key : ∀ v : Pt, R^[fr (sig i)] (R v) = R^[fr i] v := by
      intro v
      rw [iter_shift, iter_mod (fr (sig i) + 1) v, fr_shift i, ← iter_mod (fr i) v]
    show ({(R^[fr i] (p a - p i), col a)} : Multiset (Pt × Colour))
        = ({(R^[fr (sig i)] (p (sig a) - p (sig i)), col (sig a))} : Multiset (Pt × Colour))
    rw [hp a, hp i, col_sig, ← R_sub, key]

/-- Invariance: in every fully synchronous execution the configuration stays `R`-symmetric along
`sig`, for every algorithm. -/
lemma invariant (ψ : Alg) : ∀ t : ℕ, ∀ i : Robot,
    exec fr col ψ p0 t (sig i) = R (exec fr col ψ p0 t i) := by
  intro t
  induction t with
  | zero => intro i; exact p0_equiv i
  | succ t ih =>
    intro i
    have hit : ∀ d : Pt, R^[2 * fr (sig i)] d = R (R^[2 * fr i] d) := by
      intro d
      rw [iter_shift' (2 * fr i) d, iter_mod (2 * fr (sig i)) d, fr_double i]
      exact (iter_mod _ d).symm
    show stepP fr col ψ (exec fr col ψ p0 t) (sig i)
        = R (stepP fr col ψ (exec fr col ψ p0 t) i)
    unfold stepP
    rw [snap_equiv (exec fr col ψ p0 t) ih i, ih i, hit, R_add]

/-- A configuration with the symmetry of the invariant is not separated into lines. -/
lemma not_sepL_of_symmetric (p : Robot → Pt) (hp : ∀ j, p (sig j) = R (p j)) (hsep : SepL col p) :
    False := by
  obtain ⟨hcol, hdis⟩ := hsep
  have h1 : p 1 = R (p 0) := hp 0
  have h2 : p 2 = R (p 1) := hp 1
  have h4 : p 4 = R (p 3) := hp 3
  have h5 : p 5 = R (p 4) := hp 4
  by_cases h0 : p 0 = 0
  · by_cases h3 : p 3 = 0
    · exact hdis 0 3 (by decide) (by rw [h0, h3])
    · have hc := hcol 3 4 5 (by decide) (by decide)
      rw [h5, h4] at hc
      exact not_collinear_orbit (p 3) h3 hc
  · have hc := hcol 0 1 2 (by decide) (by decide)
    rw [h2, h1] at hc
    exact not_collinear_orbit (p 0) h0 hc

/-- **Theorem 1 of Flocchini et al. (no axis agreement), `n = 6`.** There is a start satisfying
the paper's assumptions and rotational frames such that, for every algorithm and at every time
of the fully synchronous execution, the robots are not separated into lines. -/
theorem no_axis_impossible :
    ∃ (p : Robot → Pt) (f : Robot → ℕ), startOK col p ∧
      ∀ (ψ : Alg) (t : ℕ), ¬ SepL col (exec f col ψ p t) :=
  ⟨p0, fr, p0_start, fun ψ t hsep => not_sepL_of_symmetric _ (invariant ψ t) hsep⟩

/-! ## Non-vacuity: the goal is reachable in the same model -/

/-- A separated start: colour 0 on the line `y = 0`, colour 1 on the line `y = 1`. -/
noncomputable def q0 : Robot → Pt :=
  ![(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)]

lemma q0_start : startOK col q0 := by
  refine ⟨?_, ?_⟩
  · intro a b h
    by_contra hne
    fin_cases a <;> fin_cases b <;>
      first
      | exact hne rfl
      | (simp [q0, Prod.ext_iff] at h)
  · decide

lemma q0_sep : SepL col q0 := by
  constructor
  · intro i j k hj hk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [col, q0, Collinear3]
  · intro i j hne
    fin_cases i <;> fin_cases j <;> simp_all [col, q0]

/-- The algorithm that never moves. -/
def stay : Alg := fun _ => 0

lemma stay_exec (t : ℕ) : exec (fun _ => 0) col stay q0 t = q0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [exec, ih]
    funext i
    simp [stepP, stay, Function.iterate_fixed R_zero]

/-- Non-vacuity of Theorem 1: some algorithm and some start meet the goal in this model. -/
theorem no_axis_nonvacuous :
    ∃ (p : Robot → Pt) (f : Robot → ℕ) (ψ : Alg), startOK col p ∧
      ∀ t : ℕ, SepL col (exec f col ψ p t) :=
  ⟨q0, fun _ => 0, stay, q0_start, fun t => by rw [stay_exec]; exact q0_sep⟩

end MobilityMatters.Variants.Separation.AsyncHaiku
