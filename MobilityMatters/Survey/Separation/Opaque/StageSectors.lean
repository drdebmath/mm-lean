module

public import MobilityMatters.Survey.Separation.Opaque.Stages
public import MobilityMatters.Survey.Separation.Shared.NotStagepropsRevstep

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: `Lemma5` is false for the revised program

Hub task #6896, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434; the journal version was
not read).  The task asks for a proof of `Stages.Lemma5 revStep c` (Lemma 5, p. 21, from the grid points
to the sectors) for the revised program (repairs G1 to G14, R1 to R5, `Opaque/Revised.lean`).  **The
statement is refuted for the revised program (G1 to G14, R1 to R5)**: it is false for every constant `c`,
and this file proves that.  The fault is in a rule of our revised program (`View.Skip`).  **Neither the
printed Lemma 5 (p. 21) nor Theorem 1 (p. 23) is refuted.**

| source | Lean name | status |
|---|---|---|
| Lemma 5, p. 21, for the revised program | `not_lemma5_revStep` | refuted for the revised program (G1 to G14, R1 to R5): `Stages.Lemma5 revStep c` is FALSE for every `c`, PROVED |
| Lemma 5, p. 21, as printed | none | NOT STATED here, not refuted |
| the start: grid points, two colours, diameter robots of one colour | `stuck_start` | PROVED |
| nobody ever moves from it | `stuck_step` | PROVED, for all sets of active robots and all signs |
| it is no state of the sectors and not separated | `stuck_not_sectors`, `stuck_not_separated` | PROVED |
| the statements of the stages together | `not_stageProps_revStep'` | FALSE for every `c`, PROVED |
| the revised program solves the model | `revised_program_fails` | FALSE, PROVED (a well-formed start) |
| the hypothesis of `Revised.theorem1_of_rule` | `revised_hypothesis_false` | FALSE for every constant, PROVED |
| Lemma 5 for a corrected rule | none | NOT STATED |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY, not refuted |

No theorem of this file has a hypothesis about the program.  No survey row is booked.

## The start

Five robots, a palette of two colours.  The diameter robots `0`, `1` and robot `2` have the colour `0`, so
its number is `k = 2`; the robots `3` and `4` have the colour `1` with the number `1`.  Robot `2` is on
the grid point `6` of the right half, the **marked** slot of sector 1 for the number `1`; the robots `3`
and `4` are on the grid points `1` of the two halves.  There is no leader and nobody is hidden.

* Robot `2` is misplaced, and it cannot know this, because it does not see its own colour.  It takes
  itself for a robot of sector 1 with a mark, so its view is legal (`View.EndState`, `View.MeU`), and
  it waits until the unmarked robots `3` and `4` have gone inside (`View.unled`).
* The robots `3` and `4` see that robot `2` is misplaced, so their view is not legal and a leader is
  needed.  They wait for robot `2`, which is lower.  `View.Skip` lets a robot pass over a misplaced robot
  that takes the state for a legal one, but it asks for `EndState` in the view of the **observer**.
  There robot `2` has the number `2 = k` and is not in `View.U`, so its mark is not counted.

A correction to discuss: `View.Skip` also counts the mark of the skipped robot, if its sector is below
`k`.  This is a change of the rule and is NOT made here: it is repair R8 of the second revision (#6899).
It is only simulated, not proved; the simulations are in the notes of #6896.
-/

namespace MobilityMatters.Survey.Separation.Opaque.StageSectors

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.InnerPoint
open MobilityMatters.Survey.Separation.Opaque.Distinct
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages

noncomputable section

open Classical

/-! ## The start -/

/-- The angle between two grid points for five robots and a palette of two colours. -/
def al : ℝ := Real.pi / 40
/-- The index of the grid point of a robot; `0` for the diameter robots. -/
def ix : Fin 5 → ℕ := ![0, 0, 6, 1, 1]
/-- The half of a robot. -/
def hf : Fin 5 → ℤ := ![-1, 1, 1, 1, -1]
/-- The colours: `0` on three robots, `1` on two. -/
def stuckCol : Fin 5 → Fin 2 := ![0, 0, 0, 1, 1]
/-- The places. -/
def st (j : Fin 5) : ℝ × ℝ := ((hf j : ℝ) * Real.cos (ix j * al), -Real.sin (ix j * al))
/-- **The start.** -/
def stuck : Config 5 := fun i => !₂[(st i).1, (st i).2]

@[simp] theorem stuck_zero (i : Fin 5) : stuck i 0 = (st i).1 := by simp [stuck]
@[simp] theorem stuck_one (i : Fin 5) : stuck i 1 = (st i).2 := by simp [stuck]

theorem al_pos : 0 < al := by unfold al; positivity

theorem sin_lt {i i' : ℕ} (h : i < i') (h' : i' ≤ 20) : Real.sin (i * al) < Real.sin (i' * al) := by
  have ha := al_pos
  have h1 : (i : ℝ) < i' := by exact_mod_cast h
  have h2 : (i' : ℝ) ≤ 20 := by exact_mod_cast h'
  refine Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ (mul_lt_mul_of_pos_right h1 ha)
  · have : 0 ≤ (i : ℝ) * al := by positivity
    linarith [Real.pi_pos]
  · calc (i' : ℝ) * al ≤ 20 * al := mul_le_mul_of_nonneg_right h2 ha.le
      _ = Real.pi / 2 := by unfold al; ring

theorem sin_inj' {i i' : ℕ} (h : i ≤ 20) (h' : i' ≤ 20)
    (e : Real.sin (i * al) = Real.sin (i' * al)) : i = i' := by
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd e (sin_lt h1 h').ne
  · exact h1
  · exact absurd e (sin_lt h1 h).ne'

theorem ix_le (j : Fin 5) : ix j ≤ 6 := by revert j; decide

theorem cos_ix (j : Fin 5) : 0 < Real.cos (ix j * al) := by
  have ha := al_pos
  have h2 : (ix j : ℝ) ≤ 6 := by exact_mod_cast ix_le j
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have : 0 ≤ (ix j : ℝ) * al := by positivity
    linarith [Real.pi_pos]
  · calc (ix j : ℝ) * al ≤ 6 * al := mul_le_mul_of_nonneg_right h2 ha.le
      _ < Real.pi / 2 := by unfold al; linarith [Real.pi_pos]

theorem hf_sq (j : Fin 5) : (hf j : ℝ) ^ 2 = 1 := by
  have : hf j ^ 2 = 1 := by revert j; decide
  exact_mod_cast this

theorem st_onC (j : Fin 5) : OnC (st j) := by
  show ((hf j : ℝ) * Real.cos (ix j * al)) ^ 2 + (-Real.sin (ix j * al)) ^ 2 = 1
  rw [mul_pow, hf_sq, neg_sq, one_mul]
  exact Real.cos_sq_add_sin_sq _

theorem st_injective : Function.Injective st := by
  intro i j h
  have h1 : ix i = ix j := sin_inj' ((ix_le i).trans (by norm_num)) ((ix_le j).trans (by norm_num))
    (neg_inj.1 (congrArg Prod.snd h))
  have h2 := congrArg Prod.fst h
  simp only [st, h1] at h2
  have h3 : hf i = hf j := by exact_mod_cast mul_right_cancel₀ (cos_ix j).ne' h2
  have key : ∀ i j : Fin 5, ix i = ix j → hf i = hf j → i = j := by decide
  exact key i j h1 h3

theorem st_left : st 0 = endL := by simp [st, ix, hf, endL]
theorem st_right : st 1 = endR := by simp [st, ix, hf, endR]

theorem ix_pos {j : Fin 5} (h0 : j ≠ 0) (h1 : j ≠ 1) : 0 < ix j := by revert j; decide

theorem st_below {j : Fin 5} (h0 : j ≠ 0) (h1 : j ≠ 1) : (st j).2 < 0 := by
  have h := sin_lt (ix_pos h0 h1) ((ix_le j).trans (by norm_num))
  simp only [Nat.cast_zero, zero_mul, Real.sin_zero] at h
  show -Real.sin (ix j * al) < 0
  linarith

theorem stuck_injective : Function.Injective stuck := by
  intro i j h
  have h0 := congrArg (fun q : P => q 0) h
  have h1 := congrArg (fun q : P => q 1) h
  simp only [stuck_zero, stuck_one] at h0 h1
  exact st_injective (Prod.ext h0 h1)

theorem stuck_mid : midX (stuck 0) (stuck 1) = 0 := by
  simp [midX, st_left, st_right, endL, endR]
theorem stuck_radius : radius (stuck 0) (stuck 1) = 1 := by
  simp [radius, st_left, st_right, endL, endR]; norm_num

theorem stuck_unit (i : Fin 5) : unitOf stuck 0 1 i = st i := by
  unfold unitOf Program.unit
  rw [stuck_mid, stuck_radius]
  refine Prod.ext ?_ ?_ <;> simp [st_left, endL]

theorem stuck_diam : Diam stuck 0 1 := by
  refine ⟨by simp [st_left, st_right, endL, endR], by simp [st_left, st_right, endL, endR],
    fun i h0 h1 => ⟨by simpa [st_left, endL] using st_below h0 h1, ?_⟩⟩
  unfold InDisc
  rw [stuck_mid, stuck_radius]
  have h : (st i).1 ^ 2 + (st i).2 ^ 2 = 1 := st_onC i
  simp only [stuck_zero, stuck_one, st_left, endL]
  linarith

theorem stuck_circle : Circle stuck :=
  ⟨0, 1, stuck_diam, fun i => by rw [stuck_unit]; exact st_onC i⟩

theorem stuck_sees : ∀ i j : Fin 5, i ≠ j → SeesOpaque stuck i j := fun _ _ h =>
  stuck_circle.sees stuck_injective h

theorem stuck_twice : Twice stuckCol := by unfold Twice; decide

theorem stuck_world : UnitWorld st stuckCol 0 1 :=
  ⟨st_left, st_right, fun _ h0 h1 => st_below h0 h1, st_injective, stuck_twice⟩

/-! ## The views -/

/-- The view of robot `i` in its own frame of sign `s`. -/
def vw (s : ℝ) (i : Fin 5) : View 2 :=
  ⟨refl s (st i), (Finset.univ.filter fun j => j ≠ i).image fun j => (refl s (st j), stuckCol j)⟩

section View

variable {s : ℝ} {i : Fin 5}

theorem vw_n (hs : s = 1 ∨ s = -1) : (vw s i).n = 5 := viewIn_n stuck_world hs i
theorem vw_k : (vw s i).k = 2 :=
  (viewIn_k stuck_world s i).trans (by decide)
theorem vw_I (hs : s = 1 ∨ s = -1) : (vw s i).I = 20 := by unfold View.I; rw [vw_n hs]
theorem vw_al (hs : s = 1 ∨ s = -1) : (vw s i).alpha = al := by
  unfold View.alpha al; rw [vw_I hs]; norm_num

theorem vw_idx (hs : s = 1 ∨ s = -1) {j : Fin 5} (h0 : j ≠ 0) (h1 : j ≠ 1) :
    (vw s i).idx (refl s (st j)) = ix j := by
  have hj := ix_le j
  have hex : ∃ l : ℕ, 0 < l ∧ l < (vw s i).I ∧ (refl s (st j)).2 = -Real.sin (l * (vw s i).alpha) :=
    ⟨ix j, ix_pos h0 h1, by rw [vw_I hs]; omega, by rw [vw_al hs]; rfl⟩
  unfold View.idx
  rw [dite_eq_left hex]
  have key : ∀ l : ℕ, l < (vw s i).I → (refl s (st j)).2 = -Real.sin (l * (vw s i).alpha) →
      l = ix j := by
    intro l h3 h4
    rw [vw_I hs] at h3
    rw [vw_al hs] at h4
    exact (sin_inj' (by omega) h3.le (neg_inj.1 h4)).symm
  exact key _ (Nat.find_spec hex).2.1 (Nat.find_spec hex).2.2

theorem vw_not_arc (hs : s = 1 ∨ s = -1) (j : Fin 5) : ¬ (vw s i).Arc (refl s (st j)) := by
  rintro ⟨-, h⟩
  rw [vw_I hs, vw_al hs] at h
  have h2 := sin_lt (i := ix j) (i' := 19) (by have := ix_le j; omega) (by norm_num)
  have h3 : ((20 : ℕ) : ℝ) - 1 = (19 : ℕ) := by norm_num
  rw [h3] at h
  have h4 : -Real.sin (ix j * al) < -Real.sin ((19 : ℕ) * al) := h
  linarith

theorem refl_onC (hs : s = 1 ∨ s = -1) (j : Fin 5) : OnC (refl s (st j)) := by
  have h : (st j).1 ^ 2 + (st j).2 ^ 2 = 1 := st_onC j
  show (s * (st j).1) ^ 2 + (st j).2 ^ 2 = 1
  rcases hs with rfl | rfl <;> linarith

theorem vw_others (hs : s = 1 ∨ s = -1) {o : (ℝ × ℝ) × Fin 2} : o ∈ (vw s i).others ↔
    ∃ j, j ≠ i ∧ j ≠ 0 ∧ j ≠ 1 ∧ o = (refl s (st j), stuckCol j) := mem_others stuck_world hs

theorem vw_arcs (hs : s = 1 ∨ s = -1) : (vw s i).arcs = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun o ho => ?_
  obtain ⟨j, -, -, -, rfl⟩ := (vw_others hs).1 ho
  exact vw_not_arc hs j

theorem vw_onW (hs : s = 1 ∨ s = -1) {o : (ℝ × ℝ) × Fin 2} : o ∈ (vw s i).onW ↔
    ∃ j, j ≠ i ∧ j ≠ 0 ∧ j ≠ 1 ∧ o = (refl s (st j), stuckCol j) := by
  unfold View.onW View.rest
  rw [Finset.mem_filter, Finset.mem_filter, vw_others hs]
  constructor
  · exact fun h => h.1.1
  · rintro ⟨j, h1, h2, h3, rfl⟩
    exact ⟨⟨⟨j, h1, h2, h3, rfl⟩, vw_not_arc hs j⟩, refl_onC hs j⟩

theorem vw_inner (hs : s = 1 ∨ s = -1) : (vw s i).inner = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun o ho => ?_
  obtain ⟨j, -, -, -, rfl⟩ := (vw_others hs).1 (Finset.mem_filter.1 ho).1
  exact not_not.2 (refl_onC hs j)

/-- The two ends of the diameter are seen, in the colour `0` only. -/
theorem vw_end (hs : s = 1 ∨ s = -1) (h0 : i ≠ 0) (h1 : i ≠ 1) {e : ℝ × ℝ} (he : e = endL ∨ e = endR)
    {c : Fin 2} : (e, c) ∈ (vw s i).seen ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    obtain ⟨h2, rfl⟩ := Prod.mk.inj hj
    by_cases e0 : j = 0
    · rw [e0]; rfl
    by_cases e1 : j = 1
    · rw [e1]; rfl
    have h3 := congrArg Prod.snd h2
    change (st j).2 = e.2 at h3
    have h4 := st_below e0 e1
    rcases he with rfl | rfl <;> simp [endL, endR] at h3 <;> linarith
  · rintro rfl
    have m0 : (refl s endL, (0 : Fin 2)) ∈ (vw s i).seen :=
      Finset.mem_image.2 ⟨0, by simp [h0.symm], by rw [st_left]; rfl⟩
    have m1 : (refl s endR, (0 : Fin 2)) ∈ (vw s i).seen :=
      Finset.mem_image.2 ⟨1, by simp [h1.symm], by rw [st_right]; rfl⟩
    rcases hs with rfl | rfl <;> rcases he with rfl | rfl <;>
      first
        | simpa [InnerPoint.refl, endL, endR] using m0
        | simpa [InnerPoint.refl, endL, endR] using m1

theorem vw_rank (hs : s = 1 ∨ s = -1) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (vw s i).rank 0 = 2 ∧ (vw s i).rank 1 = 1 := by
  constructor
  · unfold View.rank
    rw [ite_eq_left ((vw_end hs h0 h1 (Or.inl rfl)).2 rfl), vw_k]
  · unfold View.rank
    rw [ite_eq_right (fun h => absurd ((vw_end hs h0 h1 (Or.inl rfl)).1 h) (by decide))]
    rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
    rintro c - ⟨h2, h3⟩
    exact h2 ((vw_end hs h0 h1 (Or.inl rfl)).2 (by omega))

theorem vw_sameEnds (hs : s = 1 ∨ s = -1) (h0 : i ≠ 0) (h1 : i ≠ 1) : (vw s i).SameEnds :=
  ⟨0, (vw_end hs h0 h1 (Or.inl rfl)).2 rfl, (vw_end hs h0 h1 (Or.inr rfl)).2 rfl⟩

theorem vw_sect (hs : s = 1 ∨ s = -1) (j : Fin 5) : (vw s i).sect (ix j) = 1 := by
  unfold View.sect; rw [vw_n hs]; revert j; decide

/-- Only the grid point of robot `2` is marked. -/
theorem vw_mark (hs : s = 1 ∨ s = -1) : (vw s i).mark 6 = 1 ∧ (vw s i).mark 1 = 0 := by
  unfold View.mark View.off
  rw [vw_n hs, vw_I hs, vw_k]
  constructor <;> norm_num

theorem vw_gridOK (hs : s = 1 ∨ s = -1) (h0 : i ≠ 0) (h1 : i ≠ 1) : (vw s i).GridOK := by
  refine ⟨Or.inr ⟨vw_not_arc hs i, Or.inl (by rw [vw_arcs hs]; simp)⟩, fun o ho => ?_, fun _ _ => ?_⟩
  · obtain ⟨j, -, h2, h3, rfl⟩ := (vw_onW hs).1 ho
    rw [vw_idx hs h2 h3]; exact ix_pos h2 h3
  · show 0 < (vw s i).idx (refl s (st i))
    rw [vw_idx hs h0 h1]; exact ix_pos h0 h1

/-- Without a leader the stages 3 to 5 are `unled`. -/
theorem vw_act (hs : s = 1 ∨ s = -1) (h0 : i ≠ 0) (h1 : i ≠ 1) : (vw s i).act = (vw s i).unled := by
  have hk : ¬ (vw s i).k ≤ 1 := by rw [vw_k]; norm_num
  have hA : ¬ (vw s i).arcs.Nonempty := by rw [vw_arcs hs]; simp
  unfold View.act
  rw [ite_eq_right hk, ite_eq_right (not_not.2 (show OnC (vw s i).me from refl_onC hs i)),
    ite_eq_right (not_not.2 (vw_gridOK hs h0 h1)),
    ite_eq_right (show ¬ (vw s i).Arc (vw s i).me from vw_not_arc hs i), ite_eq_right hA]

end View

/-! ## Everybody waits -/

section Wait

variable {s : ℝ}

theorem two_idx (hs : s = 1 ∨ s = -1) : (vw s 2).idx (vw s 2).me = 6 :=
  vw_idx (i := 2) hs (j := 2) (by decide) (by decide)

theorem two_meU (hs : s = 1 ∨ s = -1) : (vw s 2).MeU := by
  refine ⟨⟨refl_onC hs 2, vw_not_arc hs 2⟩, ?_⟩
  rw [two_idx hs, vw_k]
  have := vw_sect (i := 2) hs 2
  rw [show ix 2 = 6 from rfl] at this
  omega

/-- The colours of the robots seen by robot `2` below the diameter. -/
theorem two_sees (hs : s = 1 ∨ s = -1) {o : (ℝ × ℝ) × Fin 2} (ho : o ∈ (vw s 2).onW) :
    (vw s 2).idx o.1 = 1 ∧ o.2 = 1 := by
  obtain ⟨j, h1, h2, h3, rfl⟩ := (vw_onW hs).1 ho
  have key : ∀ j : Fin 5, j ≠ 2 → j ≠ 0 → j ≠ 1 → ix j = 1 ∧ stuckCol j = 1 := by decide
  exact ⟨(vw_idx hs h2 h3).trans (key j h1 h2 h3).1, (key j h1 h2 h3).2⟩

/-- **The misplaced robot takes its view for a legal one.** -/
theorem two_legit (hs : s = 1 ∨ s = -1) : (vw s 2).Legit := by
  have hG := vw_gridOK (i := 2) hs (by decide) (by decide)
  have hr := vw_rank (i := 2) hs (by decide) (by decide)
  have hm := vw_mark (i := 2) hs
  have hA : ¬ ((vw s 2).Arc (vw s 2).me ∨ (vw s 2).arcs.Nonempty) := by
    rintro (h | h)
    · exact vw_not_arc hs 2 h
    · rw [vw_arcs hs] at h; simp at h
  refine ⟨⟨⟨hG, vw_sameEnds hs (by decide) (by decide), fun o ho => ?_, fun o ho => ?_⟩,
    Or.inr (Or.inl ⟨refl_onC hs 2, Or.inr ?_⟩), fun z hz hzC => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := two_sees hs ho
    unfold View.Sorted
    rw [h1, h2, hr.2]
    refine ⟨Or.inl ⟨le_rfl, by rw [vw_I hs]; norm_num, ?_⟩, vw_sect (i := 2) hs 3⟩
    unfold View.off; rw [vw_n hs]; norm_num
  · rw [vw_inner hs] at ho; simp at ho
  · rw [two_idx hs, hm.1]; norm_num
  · exfalso
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hzC (refl_onC hs 2)
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ho
      exact hzC (refl_onC hs j)
  · rw [ite_eq_right hA]
    exact Or.inr (Or.inl ⟨two_meU hs, by rw [two_idx hs, hm.1]; norm_num⟩)

/-- **Robot `2` waits** for the unmarked robots `3` and `4`. -/
theorem two_act (hs : s = 1 ∨ s = -1) : (vw s 2).act = .stay := by
  have hm := vw_mark (i := 2) hs
  have hr := vw_rank (i := 2) hs (by decide) (by decide)
  have h3 : ((refl s (st 3), 1) : (ℝ × ℝ) × Fin 2) ∈ (vw s 2).onW :=
    (vw_onW hs).2 ⟨3, by decide, by decide, by decide, rfl⟩
  have hU : ∃ o ∈ (vw s 2).U, (vw s 2).mark ((vw s 2).idx o.1) = 0 := by
    refine ⟨_, Finset.mem_filter.2 ⟨h3, ?_⟩, ?_⟩
    · show (vw s 2).rank 1 < (vw s 2).k
      rw [hr.2, vw_k]; norm_num
    · rw [(two_sees hs h3).1, hm.2]
  rw [vw_act hs (by decide) (by decide)]
  unfold View.unled
  rw [ite_eq_left (two_legit hs), ite_eq_right (not_not.2 (two_meU hs)),
    ite_eq_right (by rw [two_idx hs, hm.1]; norm_num), ite_eq_left hU]

variable {i : Fin 5}

/-- Robot `2` in the view of the robots `3` and `4`: misplaced. -/
theorem two_unsorted (hs : s = 1 ∨ s = -1) (hi : i = 3 ∨ i = 4) :
    ((refl s (st 2), 0) : (ℝ × ℝ) × Fin 2) ∈ (vw s i).onW ∧
      ¬ (vw s i).Sorted (refl s (st 2), 0) := by
  have h0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have h1 : i ≠ 1 := by rcases hi with rfl | rfl <;> decide
  refine ⟨(vw_onW hs).2 ⟨2, by rcases hi with rfl | rfl <;> decide, by decide, by decide, rfl⟩, ?_⟩
  rintro ⟨-, h⟩
  simp only at h
  rw [vw_idx hs (by decide) (by decide), vw_sect hs, (vw_rank hs h0 h1).1] at h
  norm_num at h

theorem other_not_legit (hs : s = 1 ∨ s = -1) (hi : i = 3 ∨ i = 4) : ¬ (vw s i).Legit := fun h =>
  (two_unsorted hs hi).2 (h.1.1.2.2.1 _ (two_unsorted hs hi).1)

/-- The robots `3` and `4` do not find the mark that robot `2` counts. -/
theorem other_not_endState (hs : s = 1 ∨ s = -1) (hi : i = 3 ∨ i = 4) : ¬ (vw s i).EndState := by
  have h0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have h1 : i ≠ 1 := by rcases hi with rfl | rfl <;> decide
  have hr := vw_rank hs h0 h1
  have hm := vw_mark (i := i) hs
  have key : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → j = 2 ∨ ix j = 1 ∧ stuckCol j = 1 := by decide
  rintro (⟨o, ho, h⟩ | ⟨-, h⟩ | ⟨h, -⟩)
  · obtain ⟨hW, hk⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, -, h2, h3, rfl⟩ := (vw_onW hs).1 hW
    rcases key j h2 h3 with rfl | ⟨h4, -⟩
    · have hk' : (vw s i).rank 0 < (vw s i).k := hk
      rw [hr.1, vw_k] at hk'; exact lt_irrefl _ hk'
    · simp only at h
      rw [vw_idx hs h2 h3, h4, hm.2] at h; exact lt_irrefl _ h
  · have e : (vw s i).idx (vw s i).me = 1 :=
      (vw_idx (i := i) hs h0 h1).trans (by rcases hi with rfl | rfl <;> rfl)
    rw [e, hm.2] at h; exact lt_irrefl _ h
  · obtain ⟨j, hj, h2, h3, h4⟩ : ∃ j : Fin 5, j ≠ i ∧ j ≠ 0 ∧ j ≠ 1 ∧ stuckCol j = 1 := by
      rcases hi with rfl | rfl
      · exact ⟨4, by decide⟩
      · exact ⟨3, by decide⟩
    have : (refl s (st j), stuckCol j) ∈ (vw s i).U := by
      refine Finset.mem_filter.2 ⟨(vw_onW hs).2 ⟨j, hj, h2, h3, rfl⟩, ?_⟩
      show (vw s i).rank (stuckCol j) < (vw s i).k
      rw [h4, hr.2, vw_k]; norm_num
    rw [h] at this; simp at this

/-- **The robots `3` and `4` wait** for robot `2`, which is lower. -/
theorem other_act (hs : s = 1 ∨ s = -1) (hi : i = 3 ∨ i = 4) : (vw s i).act = .stay := by
  have h0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have h1 : i ≠ 1 := by rcases hi with rfl | rfl <;> decide
  have hlow : ∃ o ∈ (vw s i).onW, ¬ (vw s i).Skip o ∧ o.1.2 < (vw s i).me.2 := by
    refine ⟨_, (two_unsorted hs hi).1, fun h => other_not_endState hs hi h.1, ?_⟩
    have e : ix i = 1 := by rcases hi with rfl | rfl <;> rfl
    have h := sin_lt (i := ix i) (i' := ix 2) (by rw [e]; decide) (by decide)
    show -Real.sin (ix 2 * al) < -Real.sin (ix i * al)
    linarith
  rw [vw_act hs h0 h1]
  unfold View.unled
  rw [ite_eq_right (other_not_legit hs hi), ite_eq_left hlow]

theorem vw_stay (hs : s = 1 ∨ s = -1) (h0 : i ≠ 0) (h1 : i ≠ 1) : (vw s i).act = .stay := by
  have key : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases key i h0 h1 with rfl | h
  · exact two_act hs
  · exact other_act hs h

end Wait

/-! ## The step -/

/-- The view of the program in the frame of the plane is `vw`. -/
theorem viewOf_stuck {i : Fin 5} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    Revised.viewOf stuckCol 1 stuck i = vw 1 i := by
  unfold Revised.viewOf
  simp only
  rw [globalView_all stuck_sees]
  simp only [InnerPoint.flip_one]
  rw [(ends stuck_diam h0 h1).1, (ends stuck_diam h0 h1).2, viewAt_all]
  unfold Revised.viewIn vw
  simp only [stuck_unit, refl_one]

/-- **Nobody moves**, whoever is active and whatever the signs of the frames are. -/
theorem stuck_step (σ : Set (Fin 5)) {s : Fin 5 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    revStep 5 2 stuckCol σ s stuck = stuck := by
  funext i
  show stepOf revised stuckCol σ s stuck i = stuck i
  by_cases hi : i ∈ σ
  · rw [stepOf, ite_eq_left hi, destOf, globalView_all stuck_sees]
    show Program.flip (s i) (Revised.rule _ _) = stuck i
    rcases hs i with e | e
    · rw [e]
      simp only [InnerPoint.flip_one]
      by_cases h0 : i = 0
      · subst h0; exact (Revised.rule_ends stuck_diam).1
      by_cases h1 : i = 1
      · subst h1; exact (Revised.rule_ends stuck_diam).2
      have hv : Revised.viewIn stuck 0 1 stuckCol i = vw 1 i := by
        unfold Revised.viewIn vw
        simp only [stuck_unit, refl_one]
      rw [Revised.rule_below stuck_diam h0 h1, hv, vw_stay (Or.inl rfl) h0 h1]
      rfl
    · rw [e]
      have H := diam_mirror stuck_diam
      have h : Revised.rule (Program.flip (-1) (stuck i))
          (allOthers (fun j => Program.flip (-1) (stuck j)) stuckCol i) =
            Program.flip (-1) (stuck i) := by
        by_cases h0 : i = 0
        · subst h0; exact (Revised.rule_ends H).2
        by_cases h1 : i = 1
        · subst h1; exact (Revised.rule_ends H).1
        have hv : Revised.viewIn (fun j => Program.flip (-1) (stuck j)) 1 0 stuckCol i =
            vw (-1) i := by
          unfold Revised.viewIn vw
          simp only [unitOf_mirror stuck_diam, stuck_unit]
        have hb := Revised.rule_below (col := stuckCol) H h1 h0
        rw [hv, vw_stay (Or.inr rfl) h0 h1] at hb
        exact hb
      rw [h]
      exact flip_flip (Or.inr rfl) _
  · rw [stepOf, ite_eq_right hi]

/-! ## The statements that fail -/

/-- **The start satisfies all hypotheses of `Lemma5`**: distinct places, every colour on two robots, two
colours, all robots on grid points, and extreme robots of one colour. -/
theorem stuck_start : Function.Injective stuck ∧ Twice stuckCol ∧ TwoColours stuckCol ∧
    Grid stuckCol stuck ∧ SameExt stuckCol stuck := by
  refine ⟨stuck_injective, stuck_twice, ⟨0, 3, by decide⟩, ⟨0, 1, stuck_diam, fun i => ?_,
    fun i h0 h1 => ?_⟩, ⟨0, 1, stuck_diam.left, rfl, fun i h0 h1 => stuck_diam.between h0 h1⟩⟩
  · rw [stuck_unit]; exact st_onC i
  · rw [viewOf_stuck h0 h1]; exact vw_gridOK (Or.inl rfl) h0 h1

/-- Robot `3` sees the misplaced robot, so the start is no legal state of the last stage. -/
theorem stuck_not_legal : ¬ Legal stuckCol stuck := by
  rintro ⟨a, b, H, -, h⟩
  have h3 : (st 3).2 < 0 := st_below (by decide) (by decide)
  have top : ∀ j : Fin 5, j = 0 ∨ j = 1 → stuck j 1 = 0 := by
    rintro j (rfl | rfl)
    · simp [st_left, endL]
    · simp [st_right, endR]
  -- robot `3` is below the robots `0` and `1`, so it is no diameter robot
  have aux : ∀ c d : Fin 5, stuck c 1 = stuck d 1 → (∀ i, i ≠ c → i ≠ d → stuck i 1 < stuck c 1) →
      (3 : Fin 5) ≠ c := by
    rintro c d hcd hb rfl
    have e3 : stuck 3 1 = (st 3).2 := stuck_one 3
    by_cases hd : d = 0
    · rw [hd, top 0 (Or.inl rfl)] at hcd; linarith
    · have := hb 0 (by decide) (Ne.symm hd)
      rw [top 0 (Or.inl rfl)] at this; linarith
  have ha := aux a b H.level fun i h1 h2 => (H.below i h1 h2).1
  have hb := aux b a H.level.symm fun i h1 h2 => H.level ▸ (H.below i h2 h1).1
  have := h 3 ha hb
  rw [viewOf_stuck (by decide) (by decide)] at this
  exact other_not_legit (Or.inl rfl) (Or.inl rfl) this

theorem stuck_not_sectors : ¬ Sectors stuckCol stuck := fun h => stuck_not_legal h.2

/-- The fully synchronous schedule. -/
theorem sync_ssync : IsSSync (fun _ => Set.univ : RoundSchedule (Fin 5)) :=
  ⟨fun _ => Set.univ_nonempty, fun _ t => ⟨t, le_rfl, trivial⟩⟩

/-- Staying at the start is a run of the revised program. -/
theorem stuck_run : Run revStep stuckCol (fun _ => Set.univ) fun _ => stuck :=
  ⟨stuck_twice, sync_ssync, fun _ => stuck_injective,
    fun _ => ⟨fun _ => 1, fun _ => Or.inl rfl, (stuck_step _ fun _ => Or.inl rfl).symm⟩⟩

/-- **`Lemma5` is false for the revised program** (repairs G1 to G14, R1 to R5), for every constant. -/
theorem not_lemma5_revStep (c : ℕ) : ¬ Lemma5 revStep c := by
  intro h
  obtain ⟨T, hT⟩ := exists_epochsBetween sync_ssync.2 (c * 5) 0
  obtain ⟨u, -, -, hu⟩ := h 5 2 stuckCol _ _ stuck_run 0 T
    ⟨stuck_start.2.2.1, stuck_start.2.2.2.1, stuck_start.2.2.2.2⟩ hT
  exact stuck_not_sectors hu

/-- So the hypothesis of `Stages.theorem1_of_stages` is false for the revised program, also apart from
distinct positions (`KeepsDistinct`). -/
theorem not_stageProps_revStep' (c : ℕ) : ¬ StageProps revStep c :=
  MobilityMatters.Survey.Separation.Shared.not_stageProps_of_field (fun h => h.lemma5) (not_lemma5_revStep c)

/-- **The start is not separated**: robots of both colours are on one circle, and three robots of the
colour `0` determine its centre. -/
theorem stuck_not_separated : ¬ SemicirclesAt stuckCol stuck := by
  rintro ⟨o, rad, up, idx, hrad, ⟨hinj, -⟩, hmem⟩
  have hd : ∀ i, ((st i).1 - o 0) ^ 2 + ((st i).2 - o 1) ^ 2 = ((idx (stuckCol i) : ℝ) * rad) ^ 2 := by
    intro i
    have h : dist (stuck i) o = (idx (stuckCol i) : ℝ) * rad := (hmem i).1
    rw [← h, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp only [Real.dist_eq, sq_abs, stuck_zero, stuck_one]
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  have c2 : (st 2).1 ^ 2 + (st 2).2 ^ 2 = 1 := st_onC 2
  have c3 : (st 3).1 ^ 2 + (st 3).2 ^ 2 = 1 := st_onC 3
  have n2 : (st 2).2 < 0 := st_below (by decide) (by decide)
  rw [st_left] at h0
  rw [st_right] at h1
  rw [show stuckCol 0 = 0 from rfl] at h0
  rw [show stuckCol 1 = 0 from rfl] at h1
  rw [show stuckCol 2 = 0 from rfl] at h2
  rw [show stuckCol 3 = 1 from rfl] at h3
  simp only [endL, endR] at h0 h1
  have x0 : o 0 = 0 := by linarith
  rw [x0] at h0 h2 h3
  have y0 : (st 2).2 * o 1 = 0 := by linarith
  have y1 : o 1 = 0 := (mul_eq_zero.1 y0).resolve_left n2.ne
  rw [y1] at h0 h3
  have e : ((idx 0 : ℝ) * rad) ^ 2 = ((idx 1 : ℝ) * rad) ^ 2 := by linarith
  have e2 := (sq_eq_sq₀ (by positivity) (by positivity)).1 e
  have e3 : idx 0 = idx 1 := by exact_mod_cast mul_right_cancel₀ hrad.ne' e2
  have m0 : (0 : Fin 2) ∈ (PresentColours stuckCol : Set (Fin 2)) := by
    simpa [PresentColours] using ⟨(0 : Fin 5), rfl⟩
  have m1 : (1 : Fin 2) ∈ (PresentColours stuckCol : Set (Fin 2)) := by
    simpa [PresentColours] using ⟨(3 : Fin 5), rfl⟩
  exact absurd (hinj m0 m1 e3) (by decide)

/-- The start as an instance of the model. -/
def stuckWorld : ColouredWorld := ⟨5, 2, stuckCol, stuck⟩

theorem stuckWorld_wellFormed : stuckWorld.WellFormed :=
  ⟨by decide, stuck_injective, show ∀ i, ∃ j, j ≠ i ∧ stuckCol j = stuckCol i by decide⟩

/-- The start as a world of the model. -/
def stuckW : model_v_opaque.World := ⟨stuckWorld, stuckWorld_wellFormed⟩

/-- **The revised program does not solve the model**: from a well-formed start nobody ever moves. -/
theorem revised_program_fails : ¬ model_v_opaque.Solves Revised.program stuckW := by
  intro h
  have ha := syncRun_admitted Revised.program stuckWorld (by decide) stuckW.junk
  obtain ⟨s, hs, h0, h1⟩ := run_eq_stepOf revised_equivariant stuckWorld _ _ ha
  obtain ⟨T, hT⟩ : GoalOpaque stuckCol (syncRun Revised.program stuckWorld stuckW.junk).pos := h _ ha
  have hp : ∀ t, (syncRun Revised.program stuckWorld stuckW.junk).pos t = stuck := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      exact (h1 t).trans ((congrArg (stepOf revised stuckCol _ (s t)) ih).trans (stuck_step _ (hs t)))
  have h2 := hT.2
  rw [hp T] at h2
  exact stuck_not_separated h2

/-- **The hypothesis of `Revised.theorem1_of_rule` is false for the revised rule and every constant**, so
`Theorem1` cannot be proved with this rule. -/
theorem revised_hypothesis_false (C : ℕ) :
    ¬ ∀ (w : model_v_opaque.World) (σ : RoundSchedule (Fin w.1.n)) (s : ℕ → Fin w.1.n → ℝ)
      (p : ℕ → Config w.1.n), IsSSync σ → (∀ t i, s t i = 1 ∨ s t i = -1) → p 0 = w.1.start →
      (∀ t, p (t + 1) = stepOf revised w.1.col (σ t) (s t) (p t)) →
      ∀ T, EpochsBetween σ (C * w.1.n) 0 T → opaqueGoal.holdsFrom w.1.col p T := by
  intro h
  obtain ⟨T, hT⟩ := exists_epochsBetween sync_ssync.2 (C * 5) 0
  exact stuck_not_separated (h stuckW (fun _ => Set.univ) (fun _ _ => 1) (fun _ => stuck) sync_ssync
    (fun _ _ => Or.inl rfl) rfl (fun _ => (stuck_step _ fun _ => Or.inl rfl).symm) T hT).2

end

end MobilityMatters.Survey.Separation.Opaque.StageSectors
