module

public import MobilityMatters.Specs.Plane
public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# Symmetric starts of the plane: the instance classes of two scoped impossibilities

Task #46 (step 2a, 16 Nov 2026), additive module: no existing declaration is changed and no
existing file imports this one.  It gives the **native predicates** on an instance
`PlaneInstance k` (the start and the pattern of `k` robots) that bind the parameter
`instances` of two `QuestionOn` obligations of the family `pattern-formation`
(`Formalization/Previews/SymmetryImpossibilities.lean`).  Frames and activations are the
adversary's in the plane engine, so only the class of the starts and patterns is stated here.

| source | Lean | status |
|---|---|---|
| [Flocchini2008Arbitrary] Thm 7.1, PDF p.29 (printed 440), with the patterns of §2.3 (PDF p.5, sets of points): start a regular `n`-gon, pattern a set of `n` points neither a regular `n`-gon nor a point | `RegularPolygonStartNonPolygonPattern` | DEFINITION |
| [Flocchini2008Arbitrary] Thm 2.2 (PDF p.5–6, Fig. 2) and the pattern of Thm 2.1 (PDF p.5), joined by Cor 2.1 (PDF p.6): `n` even, `n > 2`, a start specular about a line parallel to the agreed axis, the leader pattern | `EvenMirrorStartLeaderPattern` | DEFINITION |
| the vertices of a regular `n`-gon are distinct (`r ≠ 0`) | `ngonVertex_injective` | PROVED |
| the leader pattern has `n` distinct points | `leaderPattern_card`, `leaderPattern_nodup` | PROVED |
| the points of a regular-polygon pattern lie on one circle | `IsRegularPolygonPattern.concyclic` | PROVED |

The regular `n`-gon is `Specs.ngonVertex` (centre `o`, radius `r`, turn `θ`), the one of the
family `uniform-circle-formation`.  The agreed axis of the variant `one-axis` is the North
direction (`Plane/Frames.lean`, `oneAxisFrames`: the frames fix the direction and orientation of
the second coordinate), so a line parallel to it is a vertical line `x = c`, and the specular
partner of a point is `northMirror c`.
-/

namespace MobilityMatters.Assemble.Plane.Symmetry

open MobilityMatters.Plane MobilityMatters.Specs MobilityMatters.Assemble.Plane

/-- **The vertices of a regular `n`-gon are distinct** when its radius is not `0`. -/
theorem ngonVertex_injective {n : ℕ} (o : P) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    Function.Injective (ngonVertex (n := n) o r θ) := by
  intro i j h
  have h0 := congrArg (fun x : P => x 0) h
  have h1 := congrArg (fun x : P => x 1) h
  simp [ngonVertex, hr] at h0 h1
  set A := θ + 2 * Real.pi * ((i : ℕ) : ℝ) / n
  set B := θ + 2 * Real.pi * ((j : ℕ) : ℝ) / n
  have hc : Real.cos (A - B) = 1 := by
    rw [Real.cos_sub, h0, h1]; nlinarith [Real.cos_sq_add_sin_sq B]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hc
  have hn : (0 : ℝ) < n := by
    have := i.pos; exact_mod_cast this
  have hAB : A - B = 2 * Real.pi * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / n := by
    simp only [A, B]; ring
  rw [hAB] at hm
  have key : (m : ℝ) * n = ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := by
    field_simp at hm
    nlinarith [hm, Real.pi_pos]
  have keyZ : m * (n : ℤ) = (i : ℤ) - (j : ℤ) := by exact_mod_cast key
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
  · nlinarith
  · subst hm0; omega
  · nlinarith

/-! ## `async-disoriented`: [Flocchini2008Arbitrary], Theorem 7.1 -/

/-- **The robots start at the vertices of a regular `k`-gon**, one robot per vertex (in some
order), of positive radius: "let the initial positions be such that the robots form a regular
n-gon" ([Flocchini2008Arbitrary], proof of Theorem 7.1, PDF p.29). -/
def RegularPolygonStart {k : ℕ} (w : PlaneInstance k) : Prop :=
  ∃ (o : P) (r θ : ℝ) (σ : Fin k ≃ Fin k), 0 < r ∧ ∀ i, w.start (σ i) = ngonVertex o r θ i

/-- **The pattern is a regular `k`-gon**: the multiset of the vertices of a regular `k`-gon of
positive radius, in any place, size and turn.  A mirror image of a regular `k`-gon is again
one, so this is "similar to a regular `k`-gon". -/
def IsRegularPolygonPattern (k : ℕ) (F : Multiset P) : Prop :=
  ∃ (o : P) (r θ : ℝ), 0 < r ∧ F = (Finset.univ : Finset (Fin k)).val.map (ngonVertex o r θ)

/-- **The pattern is a single point**: its `k` points coincide. -/
def IsPointPattern (k : ℕ) (F : Multiset P) : Prop := ∃ p : P, F = Multiset.replicate k p

/-- **The class of Theorem 7.1** of [Flocchini2008Arbitrary] (PDF p.29): `k ≥ 3` robots start
at the vertices of a regular `k`-gon (so on distinct points, `RegularPolygonStart.injective`),
and the pattern is a **set** of `k` points (no point repeats: §2.3, PDF p.5, "a pattern P is a
set of points p0, ..., pn") that is neither a regular `k`-gon nor a single point: "Consider
any pattern different from a regular n-gon or a single point, and let the initial positions be
such that the robots form a regular n-gon" (Thm 7.1, PDF p.29).  The frames rotated by
`360°/n` from one robot to the next (Fig. 13) and the synchronous schedule are the adversary's
choices, not part of the instance.  (With `w.pattern.Nodup` the clause "not a single point" is
implied for `k ≥ 2`; it is kept to follow the theorem's wording.) -/
def RegularPolygonStartNonPolygonPattern {k : ℕ} (w : PlaneInstance k) : Prop :=
  3 ≤ k ∧ RegularPolygonStart w ∧ w.pattern.card = k ∧ w.pattern.Nodup ∧
    ¬ IsRegularPolygonPattern k w.pattern ∧ ¬ IsPointPattern k w.pattern

/-- A regular-polygon start puts the robots on **distinct points**. -/
theorem RegularPolygonStart.injective {k : ℕ} {w : PlaneInstance k}
    (h : RegularPolygonStart w) : Function.Injective w.start := by
  obtain ⟨o, r, θ, σ, hr, hv⟩ := h
  intro i j hij
  have : ngonVertex o r θ (σ.symm i) = ngonVertex o r θ (σ.symm j) := by
    rw [← hv, ← hv]; simpa using hij
  exact σ.symm.injective (ngonVertex_injective o hr.ne' θ this)

/-- A regular-polygon pattern has **no repeated point**. -/
theorem IsRegularPolygonPattern.nodup {k : ℕ} {F : Multiset P}
    (h : IsRegularPolygonPattern k F) : F.Nodup := by
  obtain ⟨o, r, θ, hr, rfl⟩ := h
  exact (Finset.univ.nodup).map (ngonVertex_injective o hr.ne' θ)

/-- The points of a regular-polygon pattern **lie on one circle** (centre `o`, radius `r`). -/
theorem IsRegularPolygonPattern.concyclic {k : ℕ} {F : Multiset P}
    (h : IsRegularPolygonPattern k F) :
    ∃ (o : P) (r : ℝ), ∀ p ∈ F, (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = r ^ 2 := by
  obtain ⟨o, r, θ, -, rfl⟩ := h
  refine ⟨o, r, fun p hp => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
  simp [ngonVertex]
  nlinarith [Real.cos_sq_add_sin_sq (θ + 2 * Real.pi * ((i : ℕ) : ℝ) / k)]

/-! ## `one-axis`: [Flocchini2008Arbitrary], Corollary 2.1 with Theorems 2.1 and 2.2 -/

/-- The **mirror image** of a point in the vertical line `x = c`: the line is parallel to the
agreed (North) axis, and the reflection keeps the direction and orientation of that axis. -/
noncomputable def northMirror (c : ℝ) (p : P) : P := !₂[2 * c - p 0, p 1]

/-- **A start specular about a line parallel to the agreed axis**, with a pairing of the robots
without fixed points ([Flocchini2008Arbitrary], proof of Theorem 2.2, PDF p.6 and Fig. 2: "an
initial placement of the robots symmetric with respect to a vertical axis; i.e., each robot `r`
has a specular partner `r̂`"): an involution `σ` of the robots without fixed points, no robot on
the line `x = c`, and the partner of each robot at its mirror image. -/
def MirrorPairedStart {k : ℕ} (w : PlaneInstance k) : Prop :=
  ∃ (c : ℝ) (σ : Equiv.Perm (Fin k)), (∀ i, σ i ≠ i) ∧ (∀ i, σ (σ i) = i) ∧
    (∀ i, w.start i 0 ≠ c) ∧ ∀ i, w.start (σ i) = northMirror c (w.start i)

/-- **The pattern of Theorem 2.1** of [Flocchini2008Arbitrary] (PDF p.5), of `k` points: "All the
robots but one are evenly placed on the same line `l`; the distance between two adjacent robots
is `d`; and the last robot is on `l`, but the distance from its unique adjacent robot is `2d`".
The points are `a + i • u` for `i < k - 1` and `a + k • u`; the vector `u ≠ 0` carries the
direction of `l` and `d = ‖u‖`. -/
noncomputable def leaderPattern (k : ℕ) (a u : P) : Multiset P :=
  (Multiset.range (k - 1)).map (fun i : ℕ => a + (i : ℝ) • u) + {a + (k : ℝ) • u}

/-- **The class of Corollary 2.1** of [Flocchini2008Arbitrary] (PDF p.6: "In a system with
`n > 2` anonymous robots that agree only on one axis direction and orientation, the pattern
formation problem is unsolvable when `n` is even"; proof: Theorems 2.1 and 2.2): `k` even,
`k > 2`, the start of Theorem 2.2 (`MirrorPairedStart`) and the pattern of Theorem 2.1
(`leaderPattern`).  The specular frames and the semi-synchronous scheduler that activates the
partners together are the adversary's choices, not part of the instance. -/
def EvenMirrorStartLeaderPattern {k : ℕ} (w : PlaneInstance k) : Prop :=
  Even k ∧ 2 < k ∧ MirrorPairedStart w ∧ ∃ a u : P, u ≠ 0 ∧ w.pattern = leaderPattern k a u

/-- The leader pattern has `k` points. -/
theorem leaderPattern_card {k : ℕ} (hk : 1 ≤ k) (a u : P) : (leaderPattern k a u).card = k := by
  simp [leaderPattern]; omega

/-- The points of the leader pattern are **distinct**. -/
theorem leaderPattern_nodup (k : ℕ) (a : P) {u : P} (hu : u ≠ 0) :
    (leaderPattern k a u).Nodup := by
  have hinj : Function.Injective (fun i : ℕ => a + (i : ℝ) • u) := by
    intro i j h
    have h' : (i : ℝ) • u = (j : ℝ) • u := add_left_cancel h
    exact_mod_cast smul_left_injective ℝ hu h'
  unfold leaderPattern
  rw [Multiset.nodup_add]
  refine ⟨(Multiset.nodup_range _).map hinj, Multiset.nodup_singleton _, ?_⟩
  rw [Multiset.disjoint_singleton]
  intro hmem
  obtain ⟨i, hi, he⟩ := Multiset.mem_map.1 hmem
  have hik : ((i : ℕ) : ℝ) = (k : ℝ) := by
    have h' : (i : ℝ) • u = (k : ℝ) • u := add_left_cancel he
    exact smul_left_injective ℝ hu h'
  have : i = k := by exact_mod_cast hik
  rw [Multiset.mem_range] at hi
  omega

end MobilityMatters.Assemble.Plane.Symmetry
