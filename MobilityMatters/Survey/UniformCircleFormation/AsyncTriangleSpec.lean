module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

@[expose] public section

/-!
# Uniform circle formation in ASYNC, three robots: the destination rule

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.1, p. 72.

`triDest A B C` is the set of global destinations that the algorithm of Theorem 5.4.1 allows to
the robot at `C` when the two other robots stand at `A` and `B`:

* equilateral triangle: stay (`{C}`);
* `C` equidistant from `A` and `B` (the apex of an isosceles triangle, or the midpoint of `AB`
  on a line): the points that form an equilateral triangle with `A` and `B` and are closest to
  `C` (one point, or both when `C` is the midpoint of `AB`: the robot's own axes choose);
* `AB` the unique longest side (scalene, possibly collinear): the point of the perpendicular
  bisector of `AB` on the line through `C` parallel to `AB`;
* otherwise (the robot is not the one that has to move): stay.

`TriSpec target` says that the local rule `target`, read in any similarity frame `F` of the
robot at `C`, sends it to a destination of `triDest A B C`.

The rule `triTarget` reads its view `{c, a, b}` and moves to a chosen point of
`triDest a b c` in its own coordinates (the choice is the same for both orders of `a, b`, since
`triDest` is symmetric). Similarities preserve every case condition and every destination set
(`mem_triDest_of_toLocal`), so the global destination lies in `triDest A B C`. The midpoint tie
is resolved by the choice in local coordinates, as the paper allows.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.1, p. 72, the algorithm | `triDest`, `TriSpec` | DEFINITION |
| Thm 5.4.1, the destination sets are nonempty | `triDest_nonempty` | PROVED |
| Thm 5.4.1, the rule is symmetric and similarity-invariant | `triDest_swap`, `mem_triDest_of_toLocal` | PROVED |
| Thm 5.4.1, a local rule realizes the algorithm in every frame | `exists_triSpec` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncTriangleSpec

open Classical
open MobilityMatters.Plane

/-- The destinations of the robot at `C` when the other robots stand at `A` and `B`
([Flocchini2017Uniform] Thm 5.4.1, p. 72). -/
def triDest (A B C : P) : Set P :=
  if dist A B = dist A C ∧ dist A B = dist B C then {C}
  else if dist C A = dist C B then
    {E | dist E A = dist A B ∧ dist E B = dist A B ∧
      ∀ E', dist E' A = dist A B → dist E' B = dist A B → dist C E ≤ dist C E'}
  else if dist C A < dist A B ∧ dist C B < dist A B then
    {E | dist E A = dist E B ∧ ∃ t : ℝ, E = C + t • (B - A)}
  else {C}

/-- A local rule **realizes** the algorithm: in every frame of the robot at `C`, with the other
robots at `A` and `B` (three distinct points), the global destination of its view is one that
`triDest A B C` allows. -/
def TriSpec (target : View .none → P) : Prop :=
  ∀ (F : Frame) (A B C : P), A ≠ B → A ≠ C → B ≠ C →
    F.toGlobal (target ⟨F.toLocal C, {F.toLocal C, F.toLocal A, F.toLocal B}⟩) ∈ triDest A B C

/-- A frame scales every distance by its unit. -/
private theorem dist_toLocal (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y := by
  have h00 := congrFun (congrFun F.orthogonal 0) 0
  have h01 := congrFun (congrFun F.orthogonal 0) 1
  have h11 := congrFun (congrFun F.orthogonal 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one] at h00 h01 h11
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    ← Real.sqrt_sq F.scale_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [Frame.toLocal, Real.dist_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    WithLp.ofLp_toLp, WithLp.ofLp_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sq_abs]
  linear_combination (F.scale ^ 2 * (x.ofLp 0 - y.ofLp 0) ^ 2) * h00 +
    (2 * F.scale ^ 2 * (x.ofLp 0 - y.ofLp 0) * (x.ofLp 1 - y.ofLp 1)) * h01 +
    (F.scale ^ 2 * (x.ofLp 1 - y.ofLp 1) ^ 2) * h11

/-- A frame is injective on points: `F.toLocal x = F.toLocal y` implies `x = y`, since `toGlobal` is a left inverse. -/
private theorem toLocal_injective (F : Frame) : Function.Injective F.toLocal := by
  intro x y h
  have hg := congrArg F.toGlobal h
  simpa only [Frame.toGlobal_toLocal] using hg

/-- A frame maps parallel displacements to parallel displacements. -/
private theorem toLocal_par (F : Frame) (A B C : P) (t : ℝ) :
    F.toLocal C + t • (F.toLocal B - F.toLocal A) = F.toLocal (C + t • (B - A)) := by
  apply WithLp.ofLp_injective
  simp only [Frame.toLocal, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
    WithLp.ofLp_toLp]
  rw [show C.ofLp + t • (B.ofLp - A.ofLp) - F.origin.ofLp =
    (C.ofLp - F.origin.ofLp) + t • ((B.ofLp - F.origin.ofLp) - (A.ofLp - F.origin.ofLp))
    by abel_nf]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
  module

/-- `triDest` is symmetric in the two other robots. -/
theorem triDest_swap (A B C : P) : triDest A B C = triDest B A C := by
  have h1 : (dist A B = dist A C ∧ dist A B = dist B C) ↔
      (dist B A = dist B C ∧ dist B A = dist A C) := by rw [dist_comm B A]; tauto
  have h3 : (dist C A < dist A B ∧ dist C B < dist A B) ↔
      (dist C B < dist B A ∧ dist C A < dist B A) := by rw [dist_comm B A]; tauto
  unfold triDest
  by_cases c1 : dist A B = dist A C ∧ dist A B = dist B C
  · rw [ite_eq_left c1, ite_eq_left (h1.1 c1)]
  rw [ite_eq_right c1, ite_eq_right (mt h1.2 c1)]
  by_cases c2 : dist C A = dist C B
  · rw [ite_eq_left c2, ite_eq_left c2.symm]
    ext E
    simp only [Set.mem_ofPred_eq, dist_comm B A]
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨b, a, fun E' h h' => c E' h' h⟩
  rw [ite_eq_right c2, ite_eq_right (show ¬ dist C B = dist C A from fun h => c2 h.symm)]
  by_cases c3 : dist C A < dist A B ∧ dist C B < dist A B
  · rw [ite_eq_left c3, ite_eq_left (h3.1 c3)]
    ext E
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h, t, rfl⟩ <;> exact ⟨h.symm, -t, by module⟩
  · rw [ite_eq_right c3, ite_eq_right (mt h3.2 c3)]

/-- Equivariance: a destination read in a frame is a destination in the plane. -/
theorem mem_triDest_of_toLocal (F : Frame) (A B C E : P)
    (h : F.toLocal E ∈ triDest (F.toLocal A) (F.toLocal B) (F.toLocal C)) :
    E ∈ triDest A B C := by
  have hs := F.scale_pos
  have e1 : ∀ a b : ℝ, F.scale * a = F.scale * b ↔ a = b := fun a b => mul_right_inj' hs.ne'
  have l1 : ∀ a b : ℝ, F.scale * a < F.scale * b ↔ a < b :=
    fun a b => ⟨fun h => lt_of_mul_lt_mul_left h hs.le, fun h => mul_lt_mul_of_pos_left h hs⟩
  unfold triDest at h ⊢
  simp only [dist_toLocal, e1, l1] at h
  split_ifs at h ⊢ with c1 c2 c3
  · exact toLocal_injective F (Set.mem_singleton_iff.1 h)
  · simp only [Set.mem_ofPred_eq, dist_toLocal, e1] at h ⊢
    refine ⟨h.1, h.2.1, fun G hA hB => ?_⟩
    have := h.2.2 (F.toLocal G) (by rw [dist_toLocal, hA]) (by rw [dist_toLocal, hB])
    rw [dist_toLocal] at this
    exact le_of_mul_le_mul_left this hs
  · simp only [Set.mem_ofPred_eq, dist_toLocal, e1] at h ⊢
    obtain ⟨hAB, t, ht⟩ := h
    refine ⟨hAB, t, ?_⟩
    rw [toLocal_par] at ht
    exact toLocal_injective F ht
  · exact toLocal_injective F (Set.mem_singleton_iff.1 h)

/-- The distance of two points as the square root of the sum of squared coordinate differences. -/
private theorem sqdist (x y : P) :
    dist x y = Real.sqrt ((x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- `triDest` is never empty. -/
theorem triDest_nonempty (A B C : P) (hAB : A ≠ B) : (triDest A B C).Nonempty := by
  have hn : 0 < (B.ofLp 0 - A.ofLp 0) ^ 2 + (B.ofLp 1 - A.ofLp 1) ^ 2 := by
    have hd : 0 < dist B A := dist_pos.2 hAB.symm
    rw [sqdist] at hd
    exact Real.sqrt_pos.1 hd
  unfold triDest
  split_ifs with c1 c2 c3
  · exact ⟨C, rfl⟩
  · -- the equilateral points of `AB` form a nonempty compact set
    set S : Set P := {E | dist E A = dist A B ∧ dist E B = dist A B}
    have hS : IsCompact S := by
      apply Metric.isCompact_of_isClosed_isBounded
      · exact (isClosed_eq (continuous_id.dist continuous_const) continuous_const).inter
          (isClosed_eq (continuous_id.dist continuous_const) continuous_const)
      · exact (Metric.isBounded_closedBall (x := A) (r := dist A B)).subset
          (fun E hE => Metric.mem_closedBall.2 hE.1.le)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : S.Nonempty := by
      refine ⟨!₂[A.ofLp 0 + (B.ofLp 0 - A.ofLp 0) / 2 - Real.sqrt 3 / 2 * (B.ofLp 1 - A.ofLp 1),
        A.ofLp 1 + (B.ofLp 1 - A.ofLp 1) / 2 + Real.sqrt 3 / 2 * (B.ofLp 0 - A.ofLp 0)], ?_, ?_⟩
      · rw [sqdist, sqdist]
        congr 1
        simp
        linear_combination ((B.ofLp 0 - A.ofLp 0) ^ 2 + (B.ofLp 1 - A.ofLp 1) ^ 2) / 4 * h3
      · rw [sqdist, sqdist]
        congr 1
        simp
        linear_combination ((B.ofLp 0 - A.ofLp 0) ^ 2 + (B.ofLp 1 - A.ofLp 1) ^ 2) / 4 * h3
    obtain ⟨E, hE, hmin⟩ :=
      hS.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
    exact ⟨E, hE.1, hE.2, fun E' h1 h2 => hmin (show E' ∈ S from ⟨h1, h2⟩)⟩
  · set n := (B.ofLp 0 - A.ofLp 0) ^ 2 + (B.ofLp 1 - A.ofLp 1) ^ 2
    set t := (((C.ofLp 0 - B.ofLp 0) ^ 2 + (C.ofLp 1 - B.ofLp 1) ^ 2) -
      ((C.ofLp 0 - A.ofLp 0) ^ 2 + (C.ofLp 1 - A.ofLp 1) ^ 2)) / (2 * n)
    have ht : t * (2 * n) = ((C.ofLp 0 - B.ofLp 0) ^ 2 + (C.ofLp 1 - B.ofLp 1) ^ 2) -
      ((C.ofLp 0 - A.ofLp 0) ^ 2 + (C.ofLp 1 - A.ofLp 1) ^ 2) := by
      simp only [t]; field_simp
    refine ⟨C + t • (B - A), ?_, t, rfl⟩
    rw [sqdist, sqdist]
    congr 1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    linear_combination ht
  · exact ⟨C, rfl⟩

/-- The local rule: move to a chosen destination of `triDest` read in local coordinates. -/
noncomputable def triTarget (v : View .none) : P :=
  if h : ∃ E a b, a ≠ b ∧ a ≠ v.own ∧ b ≠ v.own ∧ (v.seen : Finset P) = {v.own, a, b} ∧
      E ∈ triDest a b v.own then Classical.choose h else v.own

/-- If some destination `E` of `triDest a b v.own` exists for a view of three distinct points `{own, a, b}`, then the chosen target `triTarget v` is a destination of `triDest a b v.own` for some such `a, b`. -/
private theorem triTarget_spec (v : View .none)
    (h : ∃ E a b, a ≠ b ∧ a ≠ v.own ∧ b ≠ v.own ∧ (v.seen : Finset P) = {v.own, a, b} ∧
      E ∈ triDest a b v.own) :
    ∃ a b, a ≠ b ∧ a ≠ v.own ∧ b ≠ v.own ∧ (v.seen : Finset P) = {v.own, a, b} ∧
      triTarget v ∈ triDest a b v.own := by
  unfold triTarget
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- The local rule `triTarget` realizes the algorithm: in every frame, its global destination lies in `triDest A B C`. The proof reads the view in local coordinates, uses symmetry of `triDest` to identify the chosen pair with `a, b`, and transfers the destination back with `mem_triDest_of_toLocal`. -/
theorem triTarget_triSpec : TriSpec triTarget := by
  intro F A B C hAB hAC hBC
  set a := F.toLocal A
  set b := F.toLocal B
  set c := F.toLocal C
  have hab : a ≠ b := fun h => hAB (toLocal_injective F h)
  have hac : a ≠ c := fun h => hAC (toLocal_injective F h)
  have hbc : b ≠ c := fun h => hBC (toLocal_injective F h)
  obtain ⟨E, hE⟩ := triDest_nonempty a b c hab
  obtain ⟨a', b', hab', ha', hb', hseen, hT⟩ :=
    triTarget_spec ⟨c, {c, a, b}⟩ ⟨E, a, b, hab, hac, hbc, rfl, hE⟩
  dsimp only at hab' ha' hb' hseen hT
  have ma : a' ∈ ({c, a, b} : Finset P) := by rw [hseen]; simp
  have mb : b' ∈ ({c, a, b} : Finset P) := by rw [hseen]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ma mb
  have hD : triDest a' b' c = triDest a b c := by
    rcases ma with h | h | h
    · exact absurd h ha'
    · rcases mb with h' | h' | h'
      · exact absurd h' hb'
      · exact absurd (h.trans h'.symm) hab'
      · rw [h, h']
    · rcases mb with h' | h' | h'
      · exact absurd h' hb'
      · rw [h, h', triDest_swap]
      · exact absurd (h.trans h'.symm) hab'
  rw [hD] at hT
  apply mem_triDest_of_toLocal F
  rw [Frame.toLocal_toGlobal]
  exact hT

/-- **A local rule realizes the algorithm** of Theorem 5.4.1 in every similarity frame. -/
theorem exists_triSpec : ∃ target : View .none → P, TriSpec target :=
  ⟨triTarget, triTarget_triSpec⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncTriangleSpec
