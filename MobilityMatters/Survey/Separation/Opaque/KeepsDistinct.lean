module

public import MobilityMatters.Survey.Separation.Opaque.Stages
public import MobilityMatters.Survey.Separation.Shared.NotStagepropsRevstep

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: the revised program can still bring two robots to one point

Hub task #6894.  `Stages.KeepsDistinct` for `Stages.revStep`, the step of the revised program (repairs G1 to
G14, R1 to R5) of `Opaque/Revised.lean`, is **false**.  Source of the algorithm: [Pyati2026Separation],
Theorem 1, arXiv version 2510.22434 (the journal version was not read).  This is a finding about our
revised program, never about the algorithm as printed.  It does not refute the paper's Theorem 1, and no
survey row is booked.

| source | Lean name | status |
|---|---|---|
| "without collision", p. 23, for the revised program | `not_keepsDistinct_revStep` | `KeepsDistinct revStep` is FALSE; the refutation is PROVED, without hypotheses |
| the round of the collision, all robots active | `collision_hidden` | PROVED, hypothesis: every sign is `1` or `-1` |
| the same in an admitted run from a well-formed start | `revised_run_collides` | PROVED, without hypotheses |
| the statements about all stages together | `not_stageProps_revStep` | `StageProps revStep c` is FALSE for every `c`, PROVED |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

So `Stages.theorem1_of_stages` is true but cannot be used: its hypothesis is false.

## The collision

Five robots, two colours: the diameter robots `0`, `1` of different colours at `(-1, 0)`, `(1, 0)`; robot `2`
on the semicircle at 45 degrees; robot `3` inside at `(sin del, -1/4)`; robot `4` half way between `2` and
`3`, so that it hides them from each other (`five_hidden`).  Robot `2` sees no leader and a robot inside, and
becomes the leader that shows nothing.  Repair R2 sends it to the first point `View.lowPt` in the column of
no robot **in sight**, which is `(sin del, -cos del)`.  Robot `3` projects vertically to the same point.  R2
excludes this only for robots in sight.

## Scratch simulation (no proof), `ownscratch/lane5/t6894`

* The same happens with other long moves to the semicircle: in a legal view a robot goes to a slot, and a
  robot inside, hidden from it, projects to that slot (`ce10.py`).
* A change of the leader alone (a small step instead of the point "nothing") removes the first kind and not
  the second.
* **Proposed change, NOT in Lean (R6)**: a robot that would go straight down to the semicircle and sees
  another robot inside goes to a nearby column, nearer than a third of the gap to the next column in
  sight, at an angle that is no rational multiple of `π`.  All long moves to the semicircle end at rational
  multiples of `π`, and a robot inside that is hidden from a robot of the semicircle sees the robot inside
  that hides it.  In the simulation a fixed irregular fraction stands for the generic one.  The 1 960
  configurations with a collision of `ce10.py` have none with it, and 6 635 runs with `n ≤ 8` separate.
* The two cases named in the brief (a hidden robot outside that sees fewer than three robots of the
  semicircle; long moves to places inside) were NOT searched by simulation and are NOT SETTLED.
-/

namespace MobilityMatters.Survey.Separation.Opaque.KeepsDistinct

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Distinct
open MobilityMatters.Survey.Separation.Opaque.Stages

noncomputable section

open Classical

/-! ## The start -/

/-- The angle between the lowest point and the first point "nothing" (`View.lowPt`, `t = 0`) for four
robots in sight, the observer included, and a palette of two colours. -/
def del : ℝ := Real.pi / 32 / (((308 : ℕ) + 1) * ((0 : ℕ) + 2))

theorem del_bounds : 0 < del ∧ del < 1 / 100 := by
  have h := Real.pi_pos
  have h' := Real.pi_le_four
  constructor
  · unfold del; positivity
  · unfold del; push_cast; linarith

theorem sinDel_bounds : 0 < Real.sin del ∧ Real.sin del < 1 / 100 := by
  obtain ⟨h0, h1⟩ := del_bounds
  have := Real.two_le_pi
  exact ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith), (Real.sin_lt h0).trans h1⟩

/-- The abscissas. -/
def fiveX : Fin 5 → ℝ := ![-1, 1, cQ, Real.sin del, (cQ + Real.sin del) / 2]
/-- The ordinates. -/
def fiveY : Fin 5 → ℝ := ![0, 0, -cQ, -1/4, (-cQ - 1/4) / 2]
/-- **The start**: the diameter robots `0` and `1`, robot `2` on a grid point of the semicircle, robot
`3` inside, and robot `4` inside, half way between `2` and `3`, which it hides from each other. -/
def five : Config 5 := fun i => !₂[fiveX i, fiveY i]
/-- Two colours, on three and on two robots. -/
def fiveCol : Fin 5 → Fin 2 := ![0, 1, 0, 1, 0]

@[simp] theorem five_zero (i : Fin 5) : five i 0 = fiveX i := by simp [five]
@[simp] theorem five_one (i : Fin 5) : five i 1 = fiveY i := by simp [five]

theorem five_injective : Function.Injective five := by
  obtain ⟨c0, c1, -⟩ := cQ_bounds
  obtain ⟨e0, e1⟩ := sinDel_bounds
  intro i j h
  have h0 := congrArg (fun q : P => q 0) h
  simp only [five_zero] at h0
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [fiveX] at h0; linarith)

/-- The robots in sight of the robots `2` and `3`. -/
def inSight : Finset (Fin 5) := {0, 1, 4}

theorem five_sees : ∀ i j : Fin 5, i = 2 ∨ i = 3 → j ∈ inSight → SeesOpaque five i j := by
  obtain ⟨c0, c1, -⟩ := cQ_bounds
  obtain ⟨e0, e1⟩ := sinDel_bounds
  intro i j hi hj
  refine sees_of fun l hl hl' b h0 h1 a0 a1 => ?_
  simp only [five_zero, five_one] at a0 a1
  have p1 := mul_pos h0 e0
  have p2 : 0 < b * cQ := mul_pos h0 (by linarith)
  have p3 : 0 < b * (1 - cQ) := mul_pos h0 (by linarith)
  have p4 : 0 < b * (cQ - 7/10) := mul_pos h0 (by linarith)
  have p5 : 0 < b * (71/100 - cQ) := mul_pos h0 (by linarith)
  have hj : j = 0 ∨ j = 1 ∨ j = 4 := by simpa [inSight] using hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> fin_cases l <;>
    first | exact hl rfl | exact hl' rfl | skip
  all_goals simp [fiveX, fiveY] at a0 a1
  all_goals nlinarith [p1, p2, p3, p4, p5]

/-- **Robot `4` hides the robots `2` and `3` from each other.** -/
theorem five_hidden : ¬ SeesOpaque five 2 3 ∧ ¬ SeesOpaque five 3 2 := by
  constructor <;>
  · intro h
    refine h 4 (by decide) (by decide) ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    refine P_ext ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, five_zero, five_one] <;>
      simp [fiveX, fiveY] <;> ring

theorem sees_iff {i j : Fin 5} (hi : i = 2 ∨ i = 3) :
    (j ≠ i ∧ SeesOpaque five i j) ↔ j ∈ inSight := by
  constructor
  · rintro ⟨hj, h⟩
    rcases hi with rfl | rfl <;> fin_cases j <;> first
      | decide
      | exact absurd rfl hj
      | exact absurd h five_hidden.1
      | exact absurd h five_hidden.2
  · intro h
    refine ⟨?_, five_sees i j hi h⟩
    rintro rfl
    rcases hi with rfl | rfl <;> exact absurd h (by decide)

/-! ## The views of the robots `2` and `3` -/

theorem mem_five {s : ℝ} {i : Fin 5} (hi : i = 2 ∨ i = 3) {q : P} :
    q ∈ (localView fiveCol s five i).image Prod.fst ↔ ∃ j ∈ inSight, flip s (five j) = q := by
  rw [mem_localPos]
  constructor
  · rintro ⟨j, h, h', e⟩; exact ⟨j, (sees_iff hi).1 ⟨h, h'⟩, e⟩
  · rintro ⟨j, h, e⟩; exact ⟨j, ((sees_iff hi).2 h).1, ((sees_iff hi).2 h).2, e⟩

/-- The view of robot `i` in unit coordinates. -/
def fiveView (s : ℝ) (i : Fin 5) : Revised.View 2 :=
  ⟨(s * fiveX i, fiveY i), inSight.image fun j => ((s * fiveX j, fiveY j), fiveCol j)⟩

theorem fiveView_eq (s : ℝ) {i : Fin 5} (hi : i = 2 ∨ i = 3) :
    Revised.viewAt eL eR (flip s (five i)) (localView fiveCol s five i) = fiveView s i := by
  unfold Revised.viewAt fiveView
  congr 1
  · rw [unit_e]; simp
  · ext o
    simp only [localView, globalView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, unit_e]
    constructor
    · rintro ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j, (sees_iff hi).1 hj, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, ⟨_, ⟨j, (sees_iff hi).2 hj, rfl⟩, rfl⟩, by simp⟩

/-- The revised rule in a view of the triangular shape with the extreme robots `a` and `b`. -/
theorem revised_shaped {m : ℕ} {z a b : P} {V : Finset (P × Fin m)} (ha : a ∈ V.image Prod.fst)
    (hb : b ∈ V.image Prod.fst)
    (hL : ∀ q ∈ V.image Prod.fst, a 0 < q 0 ∨ (q 0 = a 0 ∧ a 1 ≤ q 1))
    (hR : ∀ q ∈ V.image Prod.fst, q 0 < b 0 ∨ (q 0 = b 0 ∧ b 1 ≤ q 1))
    (haz : a 0 < z 0) (hzb : z 0 < b 0) (hs : Shaped a b z (V.image Prod.fst)) :
    Revised.rule z V = Revised.shapedDest a b z V (V.image Prod.fst) := by
  have hT : ¬ (LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst)) := by
    rintro (h | h)
    · rcases h a ha with h | ⟨h, -⟩ <;> linarith
    · rcases h b hb with h | ⟨h, -⟩ <;> linarith
  unfold Revised.rule
  simp only
  rw [ite_eq_right hT, leftEnd_eq ha hL, rightEnd_eq hb hR, ite_eq_left hs]

/-- The robots `2` and `3` run the stages 3 to 5, for both signs. -/
theorem five_rule {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin 5} (hi : i = 2 ∨ i = 3) :
    Revised.rule (flip s (five i)) (localView fiveCol s five i) =
      Revised.perform eL eR (flip s (five i)) ((localView fiveCol s five i).image Prod.fst)
        (fiveView s i).act := by
  obtain ⟨c0, c1, c2⟩ := cQ_bounds
  obtain ⟨e0, e1⟩ := sinDel_bounds
  have m0 := (mem_five (s := s) hi).2 ⟨0, by decide, rfl⟩
  have m1 := (mem_five (s := s) hi).2 ⟨1, by decide, rfl⟩
  have hends : (flip s (five 0) = eL ∧ flip s (five 1) = eR) ∨
      (flip s (five 1) = eL ∧ flip s (five 0) = eR) := by
    rcases hs with rfl | rfl
    · left; constructor <;> refine P_ext ?_ ?_ <;> simp [fiveX, fiveY, eL, eR]
    · right; constructor <;> refine P_ext ?_ ?_ <;> simp [fiveX, fiveY, eL, eR]
  have hL : eL ∈ (localView fiveCol s five i).image Prod.fst := by
    rcases hends with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [← h] <;> assumption
  have hR : eR ∈ (localView fiveCol s five i).image Prod.fst := by
    rcases hends with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [← h] <;> assumption
  have low : ∀ j : Fin 5, 2 ≤ j → -1 < flip s (five j) 0 ∧ flip s (five j) 0 < 1 ∧
      flip s (five j) 1 < 0 ∧ InRegion eL eR (flip s (five j)) := by
    intro j hj
    have hy : fiveY j < 0 := by
      fin_cases j <;> first | exact absurd hj (by decide) | (simp [fiveY]; try linarith)
    have hx : fiveX j ^ 2 + fiveY j ^ 2 ≤ 1 := by
      fin_cases j <;> first | exact absurd hj (by decide) | (simp [fiveX, fiveY]; nlinarith)
    have hx1 : fiveX j ^ 2 < 1 := by nlinarith
    have hx2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hx1)
    have hss : (s * fiveX j) ^ 2 = fiveX j ^ 2 := by rcases hs with rfl | rfl <;> ring
    refine ⟨?_, ?_, by simpa using hy, Or.inr ⟨by simpa [eL] using hy, ?_⟩⟩
    · rcases hs with rfl | rfl <;> simp <;> linarith
    · rcases hs with rfl | rfl <;> simp <;> linarith
    · unfold InDisc
      rw [midX_e, radius_e, flip_zero, flip_one, five_zero, five_one, sub_zero, hss]
      simpa [eL] using hx
  have all : ∀ q ∈ (localView fiveCol s five i).image Prod.fst, q = eL ∨ q = eR ∨
      (-1 < q 0 ∧ q 0 < 1 ∧ q 1 < 0 ∧ InRegion eL eR q) := by
    intro q hq
    obtain ⟨j, -, rfl⟩ := (mem_five hi).1 hq
    by_cases hj : 2 ≤ j
    · exact Or.inr (Or.inr (low j hj))
    · have : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 5, ¬ 2 ≤ j → j = 0 ∨ j = 1) j hj
      rcases this with rfl | rfl <;> rcases hends with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
  have L0 : eL 0 = -1 := by simp [eL]
  have L1 : eL 1 = 0 := by simp [eL]
  have R0 : eR 0 = 1 := by simp [eR]
  have R1 : eR 1 = 0 := by simp [eR]
  obtain ⟨z0, z1, z2, z3⟩ := low i (by rcases hi with rfl | rfl <;> decide)
  rw [revised_shaped hL hR ?_ ?_ (by rw [L0]; exact z0) (by rw [R0]; exact z1)
    ⟨by rw [L1, R1], z3, ?_⟩]
  · unfold Revised.shapedDest
    rw [ite_eq_right (by rw [L1]; exact not_lt.2 z2.le), ite_eq_right, fiveView_eq s hi]
    rintro ⟨q, hq, h⟩
    rw [L1] at h
    rcases all q hq with rfl | rfl | ⟨-, -, h', -⟩ <;> linarith
  · intro q hq
    rcases all q hq with rfl | rfl | ⟨h, -⟩
    · exact Or.inr ⟨rfl, le_rfl⟩
    · left; rw [L0, R0]; norm_num
    · left; rw [L0]; exact h
  · intro q hq
    rcases all q hq with rfl | rfl | ⟨-, h, -⟩
    · left; rw [L0, R0]; norm_num
    · exact Or.inr ⟨rfl, le_rfl⟩
    · left; rw [R0]; exact h
  · intro q hq h h'
    rcases all q hq with h1 | h1 | h1
    · exact absurd h1 h
    · exact absurd h1 h'
    · exact h1.2.2.2

theorem mem_seen_five {s : ℝ} {i : Fin 5} {o : (ℝ × ℝ) × Fin 2} :
    o ∈ (fiveView s i).seen ↔ ∃ j ∈ inSight, ((s * fiveX j, fiveY j), fiveCol j) = o := by
  simp [fiveView]

/-- Both colours are in sight. -/
theorem five_k (s : ℝ) (i : Fin 5) : (fiveView s i).k = 2 := by
  have : (fiveView s i).seen.image Prod.snd = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro c
    rw [Finset.mem_image]
    fin_cases c
    · exact ⟨_, mem_seen_five.2 ⟨0, by decide, rfl⟩, rfl⟩
    · exact ⟨_, mem_seen_five.2 ⟨1, by decide, rfl⟩, rfl⟩
  rw [Revised.View.k, this]; rfl

theorem five_n {s : ℝ} (hs : s = 1 ∨ s = -1) (i : Fin 5) : (fiveView s i).n = 4 := by
  have : (fiveView s i).seen.card = 3 := by
    rw [fiveView, Finset.card_image_of_injective]
    · decide
    · intro j l h
      have h := congrArg Prod.fst h
      have h0 := congrArg Prod.fst h
      have h1 := congrArg Prod.snd h
      simp only at h0 h1
      refine five_injective (P_ext ?_ ?_)
      · rw [five_zero, five_zero]; rcases hs with rfl | rfl <;> linarith
      · rw [five_one, five_one]; exact h1
  rw [Revised.View.n, this]

/-- The diameter robots have different colours, so no view is one of a final stage. -/
theorem five_not_sameEnds {s : ℝ} (i : Fin 5) : ¬ (fiveView s i).SameEnds := by
  have hy : ∀ (j : Fin 5) (x : ℝ), (s * fiveX j, fiveY j) = (x, (0 : ℝ)) → j = 0 ∨ j = 1 := by
    intro j x h
    have h1 := congrArg Prod.snd h
    have c0 := cQ_bounds.1
    simp only at h1
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
    all_goals exfalso; simp [fiveY] at h1; try linarith
  rintro ⟨c, h, h'⟩
  obtain ⟨j, -, hj⟩ := mem_seen_five.1 h
  obtain ⟨l, -, hl⟩ := mem_seen_five.1 h'
  have ej := congrArg Prod.fst hj
  have el := congrArg Prod.fst hl
  have hc : fiveCol j = fiveCol l := (congrArg Prod.snd hj).trans (congrArg Prod.snd hl).symm
  have hjl : j = l := by
    rcases hy j _ ej with rfl | rfl <;> rcases hy l _ el with rfl | rfl <;>
      first | rfl | exact absurd hc (by decide)
  subst hjl
  have := congrArg Prod.fst (ej.symm.trans el)
  simp only [endL, endR] at this
  norm_num at this

theorem five_not_legit {s : ℝ} (i : Fin 5) : ¬ (fiveView s i).Legit :=
  fun h => five_not_sameEnds i h.1.1.2.1

/-! ## The two destinations -/

/-- Robot `3`, inside, projects vertically to the semicircle. -/
theorem five_dest_three {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Revised.destOf Revised.revised fiveCol s five 3 = !₂[Real.sin del, -Real.cos del] := by
  obtain ⟨c0, c1, c2⟩ := cQ_bounds
  obtain ⟨e0, e1⟩ := sinDel_bounds
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hC : ¬ OnC (fiveView s 3).me := by
    show ¬ ((s * Real.sin del) ^ 2 + (-1/4 : ℝ) ^ 2 = 1)
    rw [mul_pow, pow_two s, hss]; nlinarith
  have hact : (fiveView s 3).act = .project := by
    unfold Revised.View.act
    rw [ite_eq_right (by rw [five_k]; norm_num), ite_eq_left hC, ite_eq_right (five_not_legit 3)]
  show flip s (Revised.rule (flip s (five 3)) (localView fiveCol s five 3)) = _
  rw [five_rule hs (Or.inr rfl), hact, Revised.perform, Revised.project, ite_eq_right]
  · have hcos : 0 < Real.cos del := by
      have := del_bounds
      have := Real.two_le_pi
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hq : √(radius eL eR ^ 2 - (flip s (five 3) 0 - midX eL eR) ^ 2) = Real.cos del := by
      rw [radius_e, midX_e, flip_zero, five_zero, sub_zero, mul_pow, pow_two s, hss, one_mul, one_pow]
      show √(1 - Real.sin del ^ 2) = _
      rw [← Real.cos_sq', Real.sqrt_sq hcos.le]
    rw [hq]
    refine P_ext ?_ ?_
    · simp [← mul_assoc, hss, fiveX]
    · simp [eL]
  · rintro ⟨q, hq, h0, -⟩
    obtain ⟨j, hj, rfl⟩ := (mem_five (Or.inr rfl)).1 hq
    simp only [flip_zero, five_zero] at h0
    have h0 : fiveX j = fiveX 3 := by rcases hs with rfl | rfl <;> linarith
    have hj : j = 0 ∨ j = 1 ∨ j = 4 := by simpa [inSight] using hj
    rcases hj with rfl | rfl | rfl <;> simp [fiveX] at h0 <;> linarith

/-- Robot `2`, on the semicircle, is elected and goes to the first point "nothing": no robot **in
sight** is in its column. -/
theorem five_dest_two {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Revised.destOf Revised.revised fiveCol s five 2 = !₂[Real.sin del, -Real.cos del] := by
  obtain ⟨c0, c1, c2⟩ := cQ_bounds
  obtain ⟨e0, e1⟩ := sinDel_bounds
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hpi := Real.pi_pos
  have hme : (fiveView s 2).me = (s * cQ, -cQ) := rfl
  have hC : OnC (fiveView s 2).me := by
    show (s * cQ) ^ 2 + (-cQ) ^ 2 = 1
    rw [mul_pow, pow_two s, hss]; linarith
  have hI : (fiveView s 2).I = 16 := by rw [Revised.View.I, five_n hs]
  have hG : (fiveView s 2).G = 308 := by rw [Revised.View.G, Revised.View.M, hI]
  have hal : (fiveView s 2).alpha = Real.pi / 32 := by
    rw [Revised.View.alpha, hI]; push_cast; ring
  have hA : ¬ (fiveView s 2).Arc (fiveView s 2).me := by
    rintro ⟨-, h⟩
    rw [hme, hI, hal] at h
    have h2 : Real.sin (Real.pi / 4) < Real.sin (((16 : ℕ) - 1) * (Real.pi / 32)) := by
      apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> push_cast <;> linarith
    rw [Real.sin_pi_div_four] at h2
    simp only [cQ] at h
    linarith
  -- the only robot in sight off the diameter is robot `4`, inside
  have hB : ¬ OnC (s * ((cQ + Real.sin del) / 2), (-cQ - 1/4) / 2) := by
    show ¬ ((s * ((cQ + Real.sin del) / 2)) ^ 2 + ((-cQ - 1/4) / 2) ^ 2 = 1)
    rw [mul_pow, pow_two s, hss]; nlinarith
  have hoth : ∀ o ∈ (fiveView s 2).others,
      o.1 = (s * ((cQ + Real.sin del) / 2), (-cQ - 1/4) / 2) := by
    intro o ho
    obtain ⟨ho, hl, hr⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, hj, rfl⟩ := mem_seen_five.1 ho
    have hj : j = 0 ∨ j = 1 ∨ j = 4 := by simpa [inSight] using hj
    rcases hj with rfl | rfl | rfl
    · exfalso
      rcases hs with rfl | rfl
      · exact hl (by simp [endL, fiveX, fiveY])
      · exact hr (by simp [endR, fiveX, fiveY])
    · exfalso
      rcases hs with rfl | rfl
      · exact hr (by simp [endR, fiveX, fiveY])
      · exact hl (by simp [endL, fiveX, fiveY])
    · rfl
  have hoff : ∀ o ∈ (fiveView s 2).others, ¬ OnC o.1 := fun o ho => by rw [hoth o ho]; exact hB
  have harcs : (fiveView s 2).arcs = ∅ :=
    Finset.filter_eq_empty_iff.2 fun o ho h => hoff o ho h.1
  have honW : (fiveView s 2).onW = ∅ :=
    Finset.filter_eq_empty_iff.2 fun o ho h => hoff o (Finset.mem_filter.1 ho).1 h
  have hin : (fiveView s 2).inner.Nonempty := by
    have h3 : ((s * ((cQ + Real.sin del) / 2), (-cQ - 1/4) / 2), (0 : Fin 2)) ∈
        (fiveView s 2).others := by
      refine Finset.mem_filter.2 ⟨mem_seen_five.2 ⟨4, by decide, rfl⟩, fun h => ?_, fun h => ?_⟩
      · have := congrArg Prod.snd h; simp only [endL] at this; linarith
      · have := congrArg Prod.snd h; simp only [endR] at this; linarith
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h3, fun h => hoff _ h3 h.1⟩, hoff _ h3⟩⟩
  have hidx : 0 < (fiveView s 2).idx (fiveView s 2).me := by
    have hex : ∃ i : ℕ, 0 < i ∧ i < (fiveView s 2).I ∧
        (fiveView s 2).me.2 = -Real.sin (i * (fiveView s 2).alpha) := by
      refine ⟨8, by norm_num, by rw [hI]; norm_num, ?_⟩
      rw [hal, hme, show ((8 : ℕ) : ℝ) * (Real.pi / 32) = Real.pi / 4 by push_cast; ring,
        Real.sin_pi_div_four]; rfl
    rw [Revised.View.idx, dite_eq_left hex]
    exact (Nat.find_spec hex).1
  have hgrid : (fiveView s 2).GridOK := by
    refine ⟨Or.inr ⟨hA, Or.inl (by rw [harcs]; simp)⟩, ?_, fun _ _ => hidx⟩
    rw [honW]; intro o ho; simp at ho
  have hown : ownSide (fiveView s 2).me = s := by
    rw [hme]
    rcases hs with rfl | rfl
    · have : (0 : ℝ) < 1 * cQ := by linarith
      simp only [ownSide, side, ite_eq_left this]; norm_num
    · have h1 : ¬ (0 : ℝ) < -1 * cQ := by linarith
      have h2 : -1 * cQ < 0 := by linarith
      simp only [ownSide, side, ite_eq_right h1, ite_eq_left h2]; norm_num
  have hlow : (fiveView s 2).lowPt s 0 = (s * Real.sin del, -Real.cos del) := by
    unfold Revised.View.lowPt
    rw [hal, hG]
    show polar s (Real.pi / 2 - del) 1 = _
    simp [polar, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hno : (fiveView s 2).nothing s = (s * Real.sin del, -Real.cos del) := by
    have h0 : ∀ o ∈ (fiveView s 2).others, |o.1.1| ≠ |((fiveView s 2).lowPt s 0).1| := by
      intro o ho
      rw [hoth o ho, hlow]
      simp only [abs_mul, habs, one_mul]
      rw [abs_of_pos (by linarith), abs_of_pos e0]
      intro h; linarith
    have hex : ∃ t, ∀ o ∈ (fiveView s 2).others, |o.1.1| ≠ |((fiveView s 2).lowPt s t).1| := ⟨0, h0⟩
    unfold Revised.View.nothing
    rw [ite_eq_right fun h => hA h.1, dite_eq_left hex, (Nat.find_eq_zero hex).2 h0, hlow]
  have hact : (fiveView s 2).act = .go (s * Real.sin del, -Real.cos del) := by
    unfold Revised.View.act
    rw [ite_eq_right (by rw [five_k]; norm_num), ite_eq_right (not_not.2 hC),
      ite_eq_right (not_not.2 hgrid), ite_eq_right hA, ite_eq_right (by rw [harcs]; simp)]
    unfold Revised.View.unled
    rw [ite_eq_right (five_not_legit 2), ite_eq_right (by rw [honW]; simp),
      ite_eq_right (by rintro ⟨⟨o, ho, -⟩, -⟩; rw [honW] at ho; simp at ho), ite_eq_left hin, hown, hno]
  show flip s (Revised.rule (flip s (five 2)) (localView fiveCol s five 2)) = _
  rw [five_rule hs (Or.inl rfl), hact, Revised.perform, Program.perform, midX_e, radius_e]
  refine P_ext ?_ ?_
  · simp [← mul_assoc, hss]
  · simp [eL]

/-! ## The refutation -/

/-- **Counterexample for the revised rule**: five robots at distinct places, two colours, each on two
robots or more, all active.  Robot `2` goes to a point "nothing", and robot `3`, inside and hidden from
it, projects to the same point.  This holds for all signs. -/
theorem collision_hidden {s : Fin 5 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Function.Injective five ∧ ¬ Function.Injective (revStep 5 2 fiveCol Set.univ s five) := by
  refine ⟨five_injective, fun h => ?_⟩
  have e : revStep 5 2 fiveCol Set.univ s five 2 = revStep 5 2 fiveCol Set.univ s five 3 := by
    show Revised.stepOf Revised.revised fiveCol Set.univ s five 2 =
      Revised.stepOf Revised.revised fiveCol Set.univ s five 3
    rw [Revised.stepOf, ite_eq_left (Set.mem_univ _), Revised.stepOf, ite_eq_left (Set.mem_univ _),
      five_dest_two (hs 2), five_dest_three (hs 3)]
  exact absurd (h e) (by decide)

/-- **`KeepsDistinct` is false for the revised program** (repairs G1 to G14, R1 to R5). -/
theorem not_keepsDistinct_revStep : ¬ KeepsDistinct revStep := fun h =>
  (collision_hidden (s := fun _ => 1) fun _ => Or.inl rfl).2
    (h 5 2 fiveCol (by unfold Twice; decide) Set.univ _ five (fun _ => Or.inl rfl) five_injective)

/-- So the hypothesis of `Stages.theorem1_of_stages` is false for every constant. -/
theorem not_stageProps_revStep (c : ℕ) : ¬ StageProps revStep c :=
  MobilityMatters.Survey.Separation.Shared.not_stageProps_of_field (fun h => h.distinct) not_keepsDistinct_revStep

/-- The same start as an instance of the model. -/
def fiveWorld : ColouredWorld := ⟨5, 2, fiveCol, five⟩

theorem fiveWorld_wellFormed : fiveWorld.WellFormed :=
  ⟨by decide, five_injective, show ∀ i, ∃ j, j ≠ i ∧ fiveCol j = fiveCol i by decide⟩

/-- **Two robots collide in an admitted run of the revised program**: from a well-formed start with
distinct places, the places at time `1` are not distinct. -/
theorem revised_run_collides :
    ∃ (w : ColouredWorld) (j0 : Fin w.m) (e : SepRun axes_v_opaque Revised.program w j0),
      w.WellFormed ∧ Admitted axes_v_opaque w e ∧ Function.Injective (e.pos 0) ∧
        ¬ Function.Injective (e.pos 1) := by
  obtain ⟨j0⟩ : Nonempty (Fin fiveWorld.m) := ⟨(0 : Fin 2)⟩
  have ha := syncRun_admitted Revised.program fiveWorld (by decide) j0
  obtain ⟨s, hs, h0, h1⟩ := Revised.run_eq_stepOf Revised.revised_equivariant fiveWorld j0 _ ha
  have e := (h1 0).trans (congrArg (Revised.stepOf Revised.revised fiveCol Set.univ (s 0)) h0)
  exact ⟨fiveWorld, j0, _, fiveWorld_wellFormed, ha, (congrArg Function.Injective h0).mpr five_injective,
    fun h => (collision_hidden (hs 0)).2 ((congrArg Function.Injective e).mp h)⟩

end

end MobilityMatters.Survey.Separation.Opaque.KeepsDistinct
