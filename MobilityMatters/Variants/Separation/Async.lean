module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# Variant `separation/async`

Survey variant: unconscious coloured robots (the colour of a robot is visible to the others but
not to itself) must separate by colour into parallel lines; scheduler ASYNC, visibility
unlimited, transparent, no faults, point robots, frames `one-axis` (the robots agree on the
direction of one axis).  Source: Flocchini, Pattanayak, Piselli, Santoro, Yamauchi,
*Asynchronous Separation of Unconscious Colored Robots* (CANDARW 2024), `Flocchini2025Separation`.

## The model (defined in this module)

Robots are points of `ℂ` with a colour in `κ`.  A *view* is the multiset of (position, colour)
of the other robots in the local frame of the robot; the robot's own colour is not part of it
(`view`).  An algorithm `ψ` maps views to a destination in local coordinates.  A local frame of
robot `i` is `z ↦ u i * (z - pos i)` with `u i ≠ 0` (rotation and scaling about the robot).
`step` is one round in which every robot looks, computes and moves rigidly to its destination.
`exec` iterates it with frames chosen for each round by the adversary.  Such an execution is one
admissible execution of a scheduler (FSYNC is a special case of ASYNC); only this single
execution is used, so no general ASYNC scheduler is formalised.  `SepL` is the paper's predicate
(eventually constant, one line per present colour, lines parallel and distinct).

## Status table

| source (statement, page) | Lean name | status |
|---|---|---|
| model (Section II) | `Config`, `view`, `step`, `exec`, `SepL` | DEFINED (ASYNC only through one fully synchronous, rigid execution) |
| Theorem 1, Sect. II.A, p. 185: for `n ≥ 6`, without agreement on an axis, `SepL` is not achievable from every initial configuration | `no_algorithm_separates_n6` (instance `n = 6`: two colours, three robots each, no axis agreement) | PROVED for `n = 6` (no algorithm, hence none for the larger model) |
| same, general symmetric configurations (`g` groups of `k ≥ 3` robots) | `symmetric_exec_not_separated` | PROVED (abstract rotation of order `≥ 3`, any `g ≥ 2` colours present) |
| Section III, Theorem 2: algorithm SeparateLines separates into parallel lines in ASYNC with one common axis when no robot is uniquely coloured | none | STATED ONLY (algorithm and its lemmas 1-7 not formalised) |
| survey lower bound: separation is impossible with one common axis if some robot is uniquely coloured | none | STATED ONLY (the paper assumes "no uniquely coloured robot" and proves no such impossibility; it is not in the paper's text) |

## Caveats

* Theorem 1 is about robots **without** axis agreement; it is the paper's justification that the
  agreement is needed, and it is not the survey's lower bound for this variant (that one is about
  uniquely coloured robots, with one common axis).  The model here differs from the survey
  model in the frames (arbitrary rotations); there is no bridge to the one-axis model, because
  the theorem is false there.
* The paper states Theorem 1 for every `n ≥ 6`; its argument needs `n = g * k` with `g > 1`
  and `k > 2` (for example `n = 7` is prime).  We prove the abstract symmetry argument and
  instantiate it at `n = 6`.
* Non-vacuity: we did **not** formalise an algorithm meeting the goal in this model (the paper's
  algorithm needs the common axis).  So the result is a no-algorithm statement whose
  "some algorithm succeeds" side is outside this module.

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(c) result in its own model, no bridge possible**. Record
`separation/async/lower_bound/Flocchini2025Separation` ("impossible if some robot is uniquely
coloured"): catalogue linkage `UNSUPPORTED_OR_COMMENT_ONLY`, no generated declaration. This module
proves a different statement (the paper's Theorem 1, without axis agreement), as the caveats say.
The variant has claims (`Formalization/Claims/Separation/Async.lean`) but no generated model file
under `Survey/Separation/`. `Variants/Separation/AsyncHaiku.lean` proves the same `n = 6` instance
in another encoding (`no_axis_impossible`), with a non-vacuity witness this module lacks, while
this module has the general symmetric argument (`symmetric_exec_not_separated`); neither replaces
the other. Only the root `MobilityMatters.lean` imports this module.
-/

namespace MobilityMatters.Variants.Separation.Async

open Finset

/-- A configuration of robots in the plane `ℂ`, with a colour for each robot. -/
structure Config (ι κ : Type) where
  pos : ι → ℂ
  col : ι → κ

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- The view of robot `i` in the local frame `z ↦ u * (z - pos i)`: positions and colours of the
other robots; the colour of `i` itself is not seen (unconscious robot). -/
def view (c : Config ι κ) (u : ℂ) (i : ι) : Multiset (ℂ × κ) :=
  (univ.erase i).val.map (fun j => (u * (c.pos j - c.pos i), c.col j))

/-- One fully synchronous round with rigid moves; the destination `ψ v` is in local coordinates. -/
noncomputable def step (ψ : Multiset (ℂ × κ) → ℂ) (u : ι → ℂ) (c : Config ι κ) : Config ι κ :=
  { pos := fun i => c.pos i + ψ (view c (u i) i) / u i, col := c.col }

/-- Execution with the frames `fr t i` of round `t` chosen by the adversary. -/
noncomputable def exec (ψ : Multiset (ℂ × κ) → ℂ) (fr : ℕ → ι → ℂ) (c₀ : Config ι κ) :
    ℕ → Config ι κ
  | 0 => c₀
  | t + 1 => step ψ (fr t) (exec ψ fr c₀ t)

/-- A configuration is separated into parallel lines: a direction `d`, one line per colour
(`s c` is the offset of the line of colour `c`), distinct for distinct present colours, and a
robot has colour `c` iff it lies on the line of `c`. -/
def Sep (c : Config ι κ) : Prop :=
  ∃ (d : ℂ) (s : κ → ℝ), d ≠ 0 ∧
    (∀ a b, (∃ i, c.col i = a) → (∃ j, c.col j = b) → a ≠ b → s a ≠ s b) ∧
    ∀ i a, (∃ j, c.col j = a) → (c.col i = a ↔ ((starRingEnd ℂ) d * c.pos i).im = s a)

/-- The paper's predicate `SepL` on an execution: eventually constant, and separated. -/
def SepL (P : ℕ → Config ι κ) : Prop :=
  ∃ t, (∀ t' > t, (P t').pos = (P t).pos) ∧ Sep (P t)

/-- `σ` is a colour-preserving rotation by `ω` of the configuration. -/
def RotSymm (σ : Equiv.Perm ι) (ω : ℂ) (c : Config ι κ) : Prop :=
  (∀ i, c.pos (σ i) = ω * c.pos i) ∧ ∀ i, c.col (σ i) = c.col i

lemma view_symm (σ : Equiv.Perm ι) (ω : ℂ) (c : Config ι κ) (h : RotSymm σ ω c)
    (u : ι → ℂ) (hu : ∀ i, u (σ i) * ω = u i) (i : ι) :
    view c (u (σ i)) (σ i) = view c (u i) i := by
  unfold view
  have : (univ.erase (σ i)) = (univ.erase i).map σ.toEmbedding := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hj; exact ⟨σ.symm j, fun e => hj (by rw [← e]; simp), by simp⟩
    · rintro ⟨k, hk, rfl⟩ e; exact hk (σ.injective e)
  rw [this, Finset.map_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro j _
  simp only [Function.comp, Equiv.coe_toEmbedding, h.1, h.2]
  congr 1
  rw [← hu i]; ring

lemma step_symm (ψ : Multiset (ℂ × κ) → ℂ) (σ : Equiv.Perm ι) (ω : ℂ) (c : Config ι κ)
    (h : RotSymm σ ω c) (u : ι → ℂ) (hu : ∀ i, u (σ i) * ω = u i) (hu0 : ∀ i, u i ≠ 0)
    (hω : ω ≠ 0) : RotSymm σ ω (step ψ u c) := by
  refine ⟨fun i => ?_, fun i => h.2 i⟩
  simp only [step, h.1, view_symm σ ω c h u hu i]
  have h1 := hu0 (σ i)
  have h2 := hu0 i
  have : u i = u (σ i) * ω := (hu i).symm
  rw [this]
  field_simp

lemma exec_symm (ψ : Multiset (ℂ × κ) → ℂ) (σ : Equiv.Perm ι) (ω : ℂ) (c₀ : Config ι κ)
    (h : RotSymm σ ω c₀) (fr : ℕ → ι → ℂ) (hu : ∀ t i, fr t (σ i) * ω = fr t i)
    (hu0 : ∀ t i, fr t i ≠ 0) (hω : ω ≠ 0) (t : ℕ) : RotSymm σ ω (exec ψ fr c₀ t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact step_symm ψ σ ω _ ih (fr t) (hu t) (hu0 t) hω

lemma exec_col (ψ : Multiset (ℂ × κ) → ℂ) (fr : ℕ → ι → ℂ) (c₀ : Config ι κ) (t : ℕ) :
    (exec ψ fr c₀ t).col = c₀.col := by
  induction t with
  | zero => rfl
  | succ t ih => simp [exec, step, ih]

/-- A rotation-symmetric configuration with `ω` of norm 1, `ω ≠ 1`, `ω² ≠ 1` (a rotation of order
at least 3) and two colours present is never separated into parallel lines. -/
lemma sep_not_of_symm (σ : Equiv.Perm ι) (ω : ℂ) (c : Config ι κ) (h : RotSymm σ ω c)
    (hn : ‖ω‖ = 1) (h1 : ω ≠ 1) (h2 : ω ^ 2 ≠ 1)
    (a b : κ) (hab : a ≠ b) (ha : ∃ i, c.col i = a) (hb : ∃ i, c.col i = b) : ¬ Sep c := by
  rintro ⟨d, s, hd, hs, hl⟩
  -- every robot lies at the origin and its line has offset 0
  have key : ∀ i, c.pos i = 0 ∧ s (c.col i) = 0 := by
    intro i
    have hi : ∃ j, c.col j = c.col i := ⟨i, rfl⟩
    have e0 := (hl i _ hi).1 rfl
    have e1 := (hl (σ i) _ hi).1 (h.2 i)
    have e2 := (hl (σ (σ i)) _ hi).1 (by rw [h.2, h.2])
    rw [h.1] at e1
    rw [h.1, h.1] at e2
    set w := (starRingEnd ℂ) d * c.pos i with hw
    have hw1 : (ω * w).im = w.im := by
      have : (starRingEnd ℂ) d * (ω * c.pos i) = ω * w := by rw [hw]; ring
      rw [← this, e1, e0]
    have hw2 : (ω * (ω * w)).im = w.im := by
      have : (starRingEnd ℂ) d * (ω * (ω * c.pos i)) = ω * (ω * w) := by rw [hw]; ring
      rw [← this, e2, e0]
    have hv : ((ω - 1) * w).im = 0 := by
      rw [sub_mul, Complex.sub_im, one_mul, hw1]; ring
    have hv2 : ((ω ^ 2 - 1) * w).im = 0 := by
      rw [sub_mul, Complex.sub_im, one_mul, ← hw2]; ring_nf
    have hw0 : w = 0 := by
      by_contra hne
      have hω1 : ω - 1 ≠ 0 := sub_ne_zero.mpr h1
      have hv0 : (ω - 1) * w ≠ 0 := mul_ne_zero hω1 hne
      -- ω^2 - 1 = (ω+1)(ω-1), so (ω+1) * v is real, v real nonzero ⇒ ω+1 real
      have hv' : (ω ^ 2 - 1) * w = (ω + 1) * ((ω - 1) * w) := by ring
      rw [hv', Complex.mul_im, hv] at hv2
      simp only [mul_zero, zero_add] at hv2
      have hre : ((ω - 1) * w).re ≠ 0 := by
        intro hr; exact hv0 (Complex.ext hr hv)
      have him : (ω + 1).im = 0 := by
        rcases mul_eq_zero.mp hv2 with h | h
        · simpa using h
        · exact absurd h hre
      have hωim : ω.im = 0 := by simpa using him
      have hsq : ω.re ^ 2 = 1 := by
        have := Complex.sq_norm ω
        rw [hn, Complex.normSq_apply, hωim] at this
        nlinarith
      apply h2
      apply Complex.ext
      · simp [pow_two, hωim]; nlinarith
      · simp [pow_two, hωim]
    have : c.pos i = 0 := by
      rw [hw] at hw0
      rcases mul_eq_zero.mp hw0 with h | h
      · exact absurd (by simpa using h) hd
      · exact h
    refine ⟨this, ?_⟩
    rw [← e0, hw0]; simp
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have := hs a b ⟨i, hi⟩ ⟨j, hj⟩ hab
  apply this
  have e1 := (key i).2
  have e2 := (key j).2
  rw [hi] at e1; rw [hj] at e2
  rw [e1, e2]

/-- Theorem 1 (general form): from a rotation-symmetric start (rotation `ω` of order at least 3,
colour classes invariant, two colours present), under every algorithm and for the adversary's
rotation-compatible frames, the execution never satisfies `SepL`. -/
theorem symmetric_exec_not_separated (ψ : Multiset (ℂ × κ) → ℂ) (σ : Equiv.Perm ι) (ω : ℂ)
    (c₀ : Config ι κ) (h : RotSymm σ ω c₀) (hn : ‖ω‖ = 1) (h1 : ω ≠ 1) (h2 : ω ^ 2 ≠ 1)
    (a b : κ) (hab : a ≠ b) (ha : ∃ i, c₀.col i = a) (hb : ∃ i, c₀.col i = b)
    (fr : ℕ → ι → ℂ) (hu : ∀ t i, fr t (σ i) * ω = fr t i) (hu0 : ∀ t i, fr t i ≠ 0) :
    ¬ SepL (exec ψ fr c₀) := by
  rintro ⟨t, -, hS⟩
  have hω : ω ≠ 0 := by intro e; rw [e] at hn; simp at hn
  have hs := exec_symm ψ σ ω c₀ h fr hu hu0 hω t
  exact sep_not_of_symm σ ω _ hs hn h1 h2 a b hab (by simpa [exec_col] using ha) (by simpa [exec_col] using hb) hS

/-- The rotation by `2π/3`. -/
noncomputable def ω3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma ω3_cube : ω3 ^ 3 = 1 := by
  have := sqrt3_sq
  apply Complex.ext <;> simp [ω3, pow_succ, Complex.mul_re, Complex.mul_im] <;>
    first | linear_combination (-(Real.sqrt 3) / 8) * this | nlinarith

lemma ω3_norm : ‖ω3‖ = 1 := by
  have := sqrt3_sq
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [ω3]
  nlinarith

lemma ω3_ne_one : ω3 ≠ 1 := by
  intro h; have := congrArg Complex.re h; simp [ω3] at this; norm_num at this

lemma ω3_sq_ne_one : ω3 ^ 2 ≠ 1 := by
  have := sqrt3_sq
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro h; have := congrArg Complex.im h
  simp [ω3, pow_two, Complex.mul_im] at this; nlinarith

/-- Two colours, three robots each, on two concentric equilateral triangles. -/
noncomputable def start6 : Config (Fin 2 × Fin 3) (Fin 2) :=
  { pos := fun x => ((x.1.val : ℂ) + 1) * ω3 ^ x.2.val, col := fun x => x.1 }

/-- Rotation `j ↦ j + 1` inside each triangle. -/
def rot6 : Equiv.Perm (Fin 2 × Fin 3) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)

lemma start6_symm : RotSymm rot6 ω3 start6 := by
  refine ⟨?_, fun _ => rfl⟩
  rintro ⟨a, j⟩
  have h3 := ω3_cube
  fin_cases j
  · simp [start6, rot6]; ring
  · simp [start6, rot6]; ring
  · simp [start6, rot6]; linear_combination (-((a.val : ℂ) + 1)) * h3

lemma start6_inj : Function.Injective start6.pos := by
  have h3 := ω3_cube
  have := sqrt3_sq
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rintro ⟨a, j⟩ ⟨a', j'⟩ h
  fin_cases a <;> fin_cases j <;> fin_cases a' <;> fin_cases j' <;>
    simp [start6, ω3, pow_succ, Complex.ext_iff, Complex.mul_re, Complex.mul_im] at h ⊢ <;>
    first | rfl | (exfalso; nlinarith) | skip

/-- Theorem 1 of the paper at `n = 6`: whatever the algorithm, there is an initial configuration
of six robots at distinct locations, each colour held by three robots, and a choice of local
frames (no agreement on any axis), from which the execution never separates into lines. -/
theorem no_algorithm_separates_n6 (ψ : Multiset (ℂ × Fin 2) → ℂ) :
    ∃ (c₀ : Config (Fin 2 × Fin 3) (Fin 2)) (fr : ℕ → (Fin 2 × Fin 3) → ℂ),
      Function.Injective c₀.pos ∧ (∀ i, ∃ j, j ≠ i ∧ c₀.col j = c₀.col i) ∧
      (∀ t i, fr t i ≠ 0) ∧ ¬ SepL (exec ψ fr c₀) := by
  have h3 := ω3_cube
  have hne : ω3 ≠ 0 := by intro e; have := ω3_norm; rw [e] at this; simp at this
  refine ⟨start6, fun _ x => (ω3 ^ x.2.val)⁻¹, start6_inj, ?_, ?_, ?_⟩
  · rintro ⟨a, j⟩
    exact ⟨(a, j + 1), by simp, rfl⟩
  · intro t x; exact inv_ne_zero (pow_ne_zero _ hne)
  · apply symmetric_exec_not_separated ψ rot6 ω3 start6 start6_symm ω3_norm ω3_ne_one
      ω3_sq_ne_one 0 1 (by decide) ⟨(0, 0), rfl⟩ ⟨(1, 0), rfl⟩
    · rintro t ⟨a, j⟩
      fin_cases j
      · simp [rot6]; field_simp
      · simp [rot6]; field_simp
      · simp [rot6]; field_simp; exact h3
    · intro t x; exact inv_ne_zero (pow_ne_zero _ hne)

end MobilityMatters.Variants.Separation.Async
