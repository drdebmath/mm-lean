module

public import Mathlib.Tactic

@[expose] public section

/-!
# Variant `gathering/limited-compass` (Flocchini, Prencipe, Santoro, Widmayer 2005)

**Model (own, defined in this module).** Two robots are points of the Euclidean plane `ℝ × ℝ`.
They are anonymous and oblivious, with limited visibility radius `V > 0`: a robot sees the other
robot exactly when their distance is at most `V`, and then it sees its relative position. All
robots share one orientation (a common compass, `Flocchini2005Limited` §2.1), with the same unit,
so the relative positions in a view are the coordinates of the displacement. The algorithm is a
map `Algo : Set Pt → Pt` from the view to a destination displacement (`Flocchini2005Limited` §2.2).
The execution modelled here is fully synchronous (FSYNC): in each round every robot looks,
computes and moves to its destination. This is one legal execution of the fully asynchronous
model of the paper (a scheduler that activates all robots in lock step, moves that reach the
destination). The goal is gathering: the two robots are at one point at some time.

The paper's lower bound (Lemma 4.7) uses an instance with the same unit for both robots; the
adversary chooses the frames, so that instance is legal, and the statement below is about the
sub-model of equal units. Only instances with two robots are used.

**Statuses.**

| source (paper, statement, page) | Lean name | status |
|---|---|---|
| Flocchini2005Limited, Lemma 4.7 (§4.2, p. 158): if the distance graph `D(0)` is disconnected, no deterministic algorithm gathers (FSYNC proof, two robots at distance more than `V`) | `no_gathering_of_far_pair`, `impossible_disconnected` | PROVED (for two robots in the equal-unit compass model; the instance of the paper's proof is the one used) |
| Non-vacuity of the goal: a legal algorithm gathers a connected two-robot instance | `meet_gathers_close_pair` | PROVED for one instance (distance 1 = V); the general statement is not formalised |
| Flocchini2005Limited, Theorem 4.2 (§4, end): all robots gather in finite time from a connected `D(0)` under ASYNC with non-rigid moves | — | STATED ONLY (the geometric correctness proof, Lemmas 4.1–4.14, is not formalised) |
| Flocchini2005Limited, Theorem 4.1 (§4.2): `D(t)` stays connected | — | STATED ONLY |
| Time bound of the variant (survey `time: impossible` is the disconnected case only) | — | STATED ONLY (the paper does not analyse time) |

**Caveats.** The lower bound is discharged on the sub-model with equal units and FSYNC; the
paper's proof is for the same scheduler. The non-vacuity is shown on one instance only:
Theorem 4.2 is the claim that the goal is attainable on connected instances, and it is not
formalised, so the impossibility is not shown to be non-vacuous in general. No gap or error in
the paper is claimed.

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(d) superseded** by the native discharge of
`gathering/limited-compass/lower_bound/Flocchini2005Limited`
(`Claims.gathering.obligation_lb_Flocchini2005Limited_limited_compass_0`) in `Survey/Gathering/Proofs.lean`
(`obligation_lb_Flocchini2005Limited_limited_compass_0_disconnected`), and duplicated by
`Variants/Gathering/LimitedCompass.lean` (the same Lemma 4.7 in an own FSYNC model). No library module
uses this file; it is reachable only from the root `MobilityMatters.lean`.
-/

namespace MobilityMatters.Variants.Gathering.LimitedCompassHaiku

/-- Points of the plane. -/
abbrev Pt := ℝ × ℝ

/-- Squared Euclidean distance. -/
def sqDist (p q : Pt) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

lemma sqDist_comm (p q : Pt) : sqDist p q = sqDist q p := by
  unfold sqDist; ring

lemma sqDist_self (p : Pt) : sqDist p p = 0 := by
  unfold sqDist; ring

lemma sqDist_eq_of_sub_eq {a b c d : Pt} (h : a - b = c - d) : sqDist a b = sqDist c d := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
  unfold sqDist
  rw [h1, h2]

/-- The view of robot `r` with visibility radius `V`: the relative positions of the other robots
at distance at most `V`. With a common compass the coordinates are the displacement. -/
def view (V : ℝ) (p : Fin 2 → Pt) (r : Fin 2) : Set Pt :=
  {x | ∃ s : Fin 2, s ≠ r ∧ x = p s - p r ∧ sqDist (p s) (p r) ≤ V ^ 2}

/-- An oblivious algorithm: from the view, a destination displacement. -/
abbrev Algo := Set Pt → Pt

/-- One FSYNC round: all robots look, compute and move to their destinations. -/
def step (alg : Algo) (V : ℝ) (p : Fin 2 → Pt) : Fin 2 → Pt :=
  fun r => p r + alg (view V p r)

/-- The execution from `p0`: `run alg V p0 t` is the configuration after `t` rounds. -/
def run (alg : Algo) (V : ℝ) (p0 : Fin 2 → Pt) : ℕ → (Fin 2 → Pt)
  | 0 => p0
  | t + 1 => step alg V (run alg V p0 t)

/-- The two robots are at one point. -/
def GatheredAt (p : Fin 2 → Pt) : Prop := p 0 = p 1

lemma fin_two_ne_cases (a b : Fin 2) (h : a ≠ b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  revert a b
  decide

/-- A view is empty when the two robots are farther apart than `V`. -/
lemma view_eq_empty_of_far {V : ℝ} {p : Fin 2 → Pt} (h : V ^ 2 < sqDist (p 0) (p 1))
    (r : Fin 2) : view V p r = ∅ := by
  ext x
  constructor
  · rintro ⟨s, hs, _, hd⟩
    exfalso
    have hc := sqDist_comm (p 0) (p 1)
    rcases fin_two_ne_cases s r hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · linarith
  · intro hx
    exact absurd hx (Set.notMem_empty x)

/-- In one FSYNC round two far robots keep their difference: both receive the same displacement
`alg ∅`, because their views are empty. -/
lemma step_difference {alg : Algo} {V : ℝ} {p : Fin 2 → Pt}
    (h : V ^ 2 < sqDist (p 0) (p 1)) :
    step alg V p 0 - step alg V p 1 = p 0 - p 1 := by
  simp only [step, view_eq_empty_of_far h]
  abel

/-- Invariant: the difference of the two positions never changes. -/
lemma run_difference (alg : Algo) (V : ℝ) (p0 : Fin 2 → Pt)
    (h : V ^ 2 < sqDist (p0 0) (p0 1)) :
    ∀ t : ℕ, run alg V p0 t 0 - run alg V p0 t 1 = p0 0 - p0 1
  | 0 => rfl
  | t + 1 => by
    have ih := run_difference alg V p0 h t
    have hfar : V ^ 2 < sqDist (run alg V p0 t 0) (run alg V p0 t 1) := by
      rw [sqDist_eq_of_sub_eq (c := p0 0) (d := p0 1) ih]
      exact h
    show step alg V (run alg V p0 t) 0 - step alg V (run alg V p0 t) 1 = p0 0 - p0 1
    rw [step_difference hfar]
    exact ih

/-- **Lemma 4.7 (equal-unit compass model, FSYNC).** If two robots start farther apart than the
visibility radius, no robot pair meets at any round, for any deterministic algorithm. -/
theorem no_gathering_of_far_pair (alg : Algo) (V : ℝ) (p0 : Fin 2 → Pt)
    (h : V ^ 2 < sqDist (p0 0) (p0 1)) (t : ℕ) : ¬ GatheredAt (run alg V p0 t) := by
  intro hg
  have hd := run_difference alg V p0 h t
  unfold GatheredAt at hg
  rw [hg, sub_self] at hd
  have heq : p0 0 = p0 1 := (sub_eq_zero.mp hd.symm)
  rw [heq, sqDist_self] at h
  nlinarith [sq_nonneg V]

/-- **Lemma 4.7, existential form.** For every algorithm there is an instance with two robots at
distance larger than `V` (so the initial distance graph is disconnected) that never gathers. -/
theorem impossible_disconnected (alg : Algo) :
    ∃ (V : ℝ) (p0 : Fin 2 → Pt), 0 < V ∧ V ^ 2 < sqDist (p0 0) (p0 1) ∧
      ∀ t : ℕ, ¬ GatheredAt (run alg V p0 t) := by
  refine ⟨1, ![(0, 0), (2, 0)], by norm_num, ?_, fun t => no_gathering_of_far_pair alg 1 _ ?_ t⟩
  · norm_num [sqDist]
  · norm_num [sqDist]

open Classical in
/-- The midpoint algorithm: a robot that sees one other robot moves half way towards it; with
an empty view it stays. -/
noncomputable def meet : Algo := fun S =>
  if h : S.Nonempty then (1 / 2 : ℝ) • h.some else 0

/-- Non-vacuity (one instance): two robots at distance `1 = V` gather in one round under `meet`. -/
theorem meet_gathers_close_pair : GatheredAt (run meet 1 ![(0, 0), (1, 0)] 1) := by
  have hv0 : view 1 ![((0 : ℝ), (0 : ℝ)), (1, 0)] 0 = {(1, 0)} := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl, -⟩
      fin_cases s
      · exact absurd rfl hs
      · simp
    · rintro rfl
      refine ⟨1, by decide, ?_, ?_⟩
      · simp
      · norm_num [sqDist]
  have hv1 : view 1 ![((0 : ℝ), (0 : ℝ)), (1, 0)] 1 = {(-1, 0)} := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl, -⟩
      fin_cases s
      · simp
      · exact absurd rfl hs
    · rintro rfl
      refine ⟨0, by decide, ?_, ?_⟩
      · simp
      · norm_num [sqDist]
  have hm : ∀ x : Pt, meet {x} = (1 / 2 : ℝ) • x := by
    intro x
    have key : ∀ h : ({x} : Set Pt).Nonempty, h.some = x := fun h => by
      simpa using h.some_mem
    simp [meet, key]
  show step meet 1 ![((0 : ℝ), (0 : ℝ)), (1, 0)] 0 = step meet 1 ![((0 : ℝ), (0 : ℝ)), (1, 0)] 1
  simp only [step, hv0, hv1, hm]
  refine Prod.ext ?_ ?_ <;> norm_num

end MobilityMatters.Variants.Gathering.LimitedCompassHaiku
