module

public import MobilityMatters.Survey.CircleFormation.DirectRule
public import MobilityMatters.Plane.SmallestDiskBoundary
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Assemble.Plane.EventCore
public import MobilityMatters.Assemble.Plane.EventCycles
public import MobilityMatters.Assemble.Plane.Uniform
public import Mathlib.Order.WellFounded
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-!
# The direct rule for circle formation: every fair asynchronous run ends on the circle

A run is read as two sequences: the positions `X t` and the ends `Y t` of the pending moves (`Y t i`
is the position of an idle robot).  The program is deterministic and oblivious, so the end of a move
is fixed by the snapshot at the *Look*; it is recorded there, and no stale snapshot has to be
followed afterwards.  A step changes one robot: a *Look* sets the end of its move, by the rule and
the adversary's stop, and a partial move brings its position anywhere on the rest of its segment.

**Invariant** (`Main`, relative to the centre).  Every robot has a fixed home direction `h i`; robots
of one home ray are ordered by a fixed rank `r`.  (1) `OneOk` for each robot.  (2) `far`: a robot
turns by at most a third of the distance of its home direction to any other home direction; hence
robots of different homes are never on one ray, also with stale Looks.  (3) `Behind` for two robots
of one home ray; in particular a robot that looks while the one ahead is in the middle of its
lateral move aims within a quarter of the present turn of that robot, which never decreases.
While a robot is at the centre nobody else moves (`Centre`).

**Termination.**  The set of robots on the circle and the set of robots that turned away from home
only grow.  Once both are constant, the last-ranked robot inside the circle gains at least `1`
in distance from the centre by each of its moves, or lands: impossible.

| statement | Lean name | status |
|---|---|---|
| one step, relative to the centre and in the plane | `StepV`, `StepAt` | DEFINED |
| the invariant holds at the start and is kept | `Main.init`, `Main.move`, `Main.look`, `Centre.step` | PROVED |
| no collision | `Main.injective` | PROVED |
| the circle never changes | `inv_step` | PROVED |
| every fair run ends with all robots on the circle | `all_land` | PROVED |
| every fair run forms a circle and keeps it | `formsCircle_of_run` | PROVED |
| the rule as one program for every team size, for any scheduler value of the axes | `directAxes`, `directProgram` | DEFINED |
| one event of the engine is one step (`pend`: the end of a move, fixed at the *Look*) | `step_nxt` | PROVED |
| every fair event run of the engine forms a circle and keeps it | `formsCircle_of_eventRun` | PROVED |

Own argument (hub task #6903).  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CircleFormation.DirectRule

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

variable {n : ℕ} {R : ℝ}

/-- A *Look* at `x`: the move goes towards a destination of the rule and stops at `y`, at the
destination or after a distance of at least `1`. -/
def LookTo (R : ℝ) (V : Set P) (x y : P) : Prop :=
  ∃ D, Choice R V x D ∧ y ∈ segment ℝ x D ∧ (y = D ∨ 1 ≤ ‖y - x‖)

/-- One step of one robot, relative to the centre. -/
def StepV (R : ℝ) (U W U' W' : Fin n → P) : Prop :=
  ∃ i, (∀ j, j ≠ i → U' j = U j ∧ W' j = W j) ∧
    ((W i = U i ∧ U' i = U i ∧ LookTo R (Set.range U) (U i) (W' i)) ∨
      (W' i = W i ∧ U' i ∈ segment ℝ (U i) (W i)))

/-- The invariant once no robot is at the centre. -/
structure Main (R : ℝ) (h : Fin n → P) (r : Fin n → ℝ) (U W : Fin n → P) : Prop where
  one : ∀ i, OneOk R (h i) (U i) (W i)
  far : ∀ i j, h i ≠ h j → ‖dir (W i) - h i‖ ≤ ‖h i - h j‖ / 3
  rank : ∀ i j, i ≠ j → h i = h j → r i ≠ r j
  behind : ∀ i j, h i = h j → r i < r j → Behind R (h i) (U i) (W i) (U j)

namespace Main

variable {h : Fin n → P} {r : Fin n → ℝ} {U W U' W' : Fin n → P}

/-- Two robots on one ray have the same home and are on their home ray. -/
theorem dir_eq (m : Main R h r U W) {i j : Fin n} (hij : i ≠ j) (hd : dir (U i) = dir (U j)) :
    h i = h j ∧ dir (U i) = h i := by
  have hh : h i = h j := by
    by_contra hne
    have h1 := (m.one i).le.trans (m.far i j hne)
    have h2 := (m.one j).le.trans (m.far j i (Ne.symm hne))
    have h3 : ‖h i - h j‖ ≤ ‖dir (U i) - h i‖ + ‖dir (U j) - h j‖ := by
      calc ‖h i - h j‖ = ‖(dir (U j) - h j) - (dir (U i) - h i)‖ := by rw [hd]; congr 1; abel
        _ ≤ _ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have h4 : 0 < ‖h i - h j‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [norm_sub_rev (h j) (h i)] at h2
    linarith
  refine ⟨hh, ?_⟩
  by_contra hne
  have h4 : 0 < ‖dir (U i) - h i‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rcases lt_or_gt_of_ne (m.rank i j hij hh) with hr | hr
  · have h1 := (m.behind i j hh hr).turned (hd ▸ hne)
    have h2 := (m.one i).le
    rw [← hd] at h1
    linarith
  · have h1 := (m.behind j i hh.symm hr).turned (hh ▸ hne)
    have h2 := (m.one j).le
    rw [← hh] at h1 h2
    rw [← hd] at h2
    linarith

/-- **No collision.** -/
theorem injective (m : Main R h r U W) : Function.Injective U := by
  have key : ∀ i j, h i = h j → r i < r j → dir (U i) = h i → U i ≠ U j := by
    intro i j hh hr hd he
    have b := m.behind i j hh hr
    rcases (m.one j).nx.lt_or_eq with h1 | h1
    · have := (b.wait (he ▸ hd) h1).2.2
      rw [he] at this
      exact lt_irrefl _ this
    · have := (b.landed (he ▸ hd) h1).1 hd
      rw [he] at this
      exact this.ne h1
  intro i j he
  by_contra hij
  obtain ⟨hh, hd⟩ := m.dir_eq hij (congrArg dir he)
  rcases lt_or_gt_of_ne (m.rank i j hij hh) with hr | hr
  · exact key i j hh hr hd he
  · exact key j i hh.symm hr (by rw [← he, hd, hh]) he.symm

/-- The invariant is kept by a partial move. -/
theorem move (m : Main R h r U W) {i : Fin n} (hne : ∀ j, j ≠ i → U' j = U j ∧ W' j = W j)
    (hW : W' i = W i) (hx : U' i ∈ segment ℝ (U i) (W i)) : Main R h r U' W' := by
  have hWW : W' = W := by
    funext j
    by_cases hj : j = i
    · rw [hj, hW]
    · exact (hne j hj).2
  subst hWW
  refine ⟨fun j => ?_, m.far, m.rank, fun a b hh hr => ?_⟩
  · by_cases hj : j = i
    · subst hj; exact (m.one j).move hx
    · rw [(hne j hj).1]; exact m.one j
  · have hab : a ≠ b := fun e => by rw [e] at hr; exact lt_irrefl _ hr
    by_cases ha : a = i
    · subst ha
      rw [(hne b (Ne.symm hab)).1]
      exact (m.behind a b hh hr).move_self (m.one a) hx
    · rw [(hne a ha).1]
      by_cases hb : b = i
      · subst hb
        exact (m.behind a b hh hr).move_ahead (hh ▸ m.one b) hx
      · rw [(hne b hb).1]; exact m.behind a b hh hr

/-- What a *Look* can lead to: staying (on the circle, or behind a robot inside it), a radial move,
or a lateral move of a robot on its home ray. -/
theorem look_cases (m : Main R h r U W) {i : Fin n} {y : P}
    (hl : LookTo R (Set.range U) (U i) y) :
    (y = U i ∧ (‖U i‖ = R ∨ FartherInside R (Set.range U) (U i))) ∨
      (‖U i‖ < R ∧ ¬ FartherInside R (Set.range U) (U i) ∧
        ((R • dir (U i) ∉ Set.range U ∧ ∃ l : ℝ, 1 ≤ l ∧ y = l • U i ∧ ‖y‖ ≤ R ∧
            (‖y‖ = R ∨ ‖U i‖ + 1 ≤ ‖y‖)) ∨
          (dir (U i) = h i ∧ OneOk R (h i) (U i) y ∧ dir y ≠ h i ∧
            ∀ k, dir (U k) ≠ h i → ‖dir y - h i‖ ≤ ‖dir (U k) - h i‖ / 4))) := by
  obtain ⟨D, hc, hy, hs⟩ := hl
  have stay : D = U i → y = U i := fun e => by
    rwa [e, segment_same, Set.mem_singleton_iff] at hy
  have hx0 := (m.one i).x_ne
  have h0 : (0 : P) ∉ Set.range U := fun ⟨k, hk⟩ => (m.one k).x_ne hk
  by_cases h1 : ‖U i‖ = R
  · exact Or.inl ⟨stay (hc.onCircle h1), Or.inl h1⟩
  by_cases h2 : FartherInside R (Set.range U) (U i)
  · exact Or.inl ⟨stay (hc.waitRay h1 hx0 h0 h2), Or.inr h2⟩
  have hlt : ‖U i‖ < R := lt_of_le_of_ne (m.one i).nx h1
  have hN : 0 < ‖U i‖ := norm_pos_iff.2 hx0
  have hR : 0 < R := hN.trans hlt
  refine Or.inr ⟨hlt, h2, ?_⟩
  by_cases h3 : R • dir (U i) ∈ Set.range U
  · right
    obtain ⟨hDn, hDne, hDhalf, hDall⟩ := hc.lateral h1 hx0 h0 h2 h3
    have hon : dir (U i) = h i := by
      obtain ⟨k, hk⟩ := h3
      have hki : i ≠ k := by
        rintro rfl
        apply h1
        rw [hk, norm_smul, norm_dir hx0, mul_one, Real.norm_of_nonneg hR.le]
      refine (m.dir_eq hki ?_).2
      rw [hk, dir_smul_unit (norm_dir hx0) hR]
    rw [hon] at hDne hDhalf hDall
    have hD0 : D ≠ 0 := by rintro rfl; rw [norm_zero] at hDn; exact hR.ne hDn
    have hip : 0 < inner ℝ (h i) D := by
      have e1 := norm_sub_sq_unit (norm_dir hD0) (m.one i).unit
      have e2 : inner ℝ (h i) D = R * inner ℝ (dir D) (h i) := by
        conv_lhs => rw [← norm_smul_dir D, hDn]
        rw [real_inner_smul_right, real_inner_comm]
      rw [e2]
      refine mul_pos hR ?_
      nlinarith [norm_nonneg (dir D - h i)]
    have o : OneOk R (h i) (U i) D := ⟨(m.one i).unit, (m.one i).hx, hip, hlt.le, hDn.le,
      ⟨‖U i‖, 0, hN.le, le_rfl, by rw [zero_smul, add_zero]; exact eq_smul_of_dir hon⟩,
      fun e => absurd e h1, fun e => absurd e hDne⟩
    have oy := o.move hy
    have hyx : y ≠ U i := by
      rintro rfl
      rcases hs with hs | hs
      · exact h1 (hs ▸ hDn)
      · rw [sub_self, norm_zero] at hs; linarith
    have hyne : dir y ≠ h i := fun e => by
      rcases o.same_or_on hy hon e with e' | e'
      · exact hyx e'
      · exact hDne e'
    refine ⟨hon, ⟨oy.unit, (m.one i).hx, oy.hx, hlt.le, oy.nx,
      ⟨‖U i‖, 0, hN.le, le_rfl, by rw [zero_smul, add_zero]; exact eq_smul_of_dir hon⟩,
      fun e => absurd e h1, fun e => absurd e hyne⟩, hyne, fun k hk => ?_⟩
    exact oy.le.trans (hDall _ ⟨k, rfl⟩ hk)
  · left
    refine ⟨h3, ?_⟩
    have hD := hc.radial h1 hx0 h0 h2 h3
    obtain ⟨a, b, ha, hb, hab, e⟩ := hy
    have hDl : D = (R / ‖U i‖) • U i := by rw [hD, dir, smul_smul, div_eq_mul_inv]
    have hq : 1 ≤ R / ‖U i‖ := (one_le_div hN).2 hlt.le
    have hl1 : 1 ≤ a + b * (R / ‖U i‖) := by nlinarith
    have hyl : y = (a + b * (R / ‖U i‖)) • U i := by rw [← e, hDl]; module
    have hny : ‖y‖ = (a + b * (R / ‖U i‖)) * ‖U i‖ := by
      rw [hyl, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hDR : ‖D‖ = R := by
      rw [hD, norm_smul, norm_dir hx0, mul_one, Real.norm_of_nonneg hR.le]
    refine ⟨_, hl1, hyl, ?_, ?_⟩
    · have : ‖y‖ = a * ‖U i‖ + b * R := by rw [hny]; field_simp
      have e1 : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
      linarith [mul_le_mul_of_nonneg_left hlt.le ha]
    · rcases hs with hs | hs
      · left; rw [hs, hDR]
      · right
        have : y - U i = (a + b * (R / ‖U i‖) - 1) • U i := by
          rw [sub_smul, one_smul, ← hyl]
        rw [this, norm_smul, Real.norm_of_nonneg (by linarith)] at hs
        rw [hny]; linarith

/-- The invariant is kept by a *Look*. -/
theorem look (m : Main R h r U W) {i : Fin n} (hne : ∀ j, j ≠ i → U' j = U j ∧ W' j = W j)
    (hidle : W i = U i) (hU : U' i = U i) (hl : LookTo R (Set.range U) (U i) (W' i)) :
    Main R h r U' W' ∧ (dir (W i) ≠ h i → dir (W' i) ≠ h i) := by
  have hUU : U' = U := by
    funext j
    by_cases hj : j = i
    · rw [hj, hU]
    · exact (hne j hj).1
  subst hUU
  have hx0 := (m.one i).x_ne
  -- the three facts about the new end of the move
  suffices H : OneOk R (h i) (U' i) (W' i) ∧
      (∀ j, h i ≠ h j → ‖dir (W' i) - h i‖ ≤ ‖h i - h j‖ / 3) ∧
      (∀ j, h i = h j → r i < r j → Behind R (h i) (U' i) (W' i) (U' j)) ∧
      (dir (W i) ≠ h i → dir (W' i) ≠ h i) by
    obtain ⟨H1, H2, H3, H4⟩ := H
    refine ⟨⟨fun j => ?_, fun a b hab => ?_, m.rank, fun a b hh hr => ?_⟩, H4⟩
    · by_cases hj : j = i
      · subst hj; exact H1
      · rw [(hne j hj).2]; exact m.one j
    · by_cases ha : a = i
      · subst ha; exact H2 b hab
      · rw [(hne a ha).2]; exact m.far a b hab
    · by_cases ha : a = i
      · subst ha; exact H3 b hh hr
      · rw [(hne a ha).2]; exact m.behind a b hh hr
  have o := m.one i
  have far := m.far i
  have beh := m.behind i
  rw [hidle] at o far beh ⊢
  generalize W' i = y at hl
  rcases m.look_cases hl with ⟨hy, -⟩ | ⟨hlt, hnf, ⟨hfree, l, hl1, hy, hyR, -⟩ | ⟨hon, oy, hyne, hall⟩⟩
  · rw [hy]; exact ⟨o, far, beh, id⟩
  · have hl0 : 0 < l := by linarith
    have hdy : dir y = dir (U' i) := by rw [hy, dir_smul hl0]
    refine ⟨⟨o.unit, o.hx, ?_, o.nx, hyR, ⟨0, l⁻¹, le_rfl, by positivity, ?_⟩,
      fun e => absurd e hlt.ne, fun _ => ?_⟩, ?_, fun j hh hr => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_,
        fun h1 => ?_⟩, ?_⟩
    · rw [hy, real_inner_smul_right]; exact mul_pos hl0 o.hx
    · rw [hy, smul_smul, inv_mul_cancel₀ hl0.ne']; simp
    · rw [hy, norm_smul, Real.norm_of_nonneg hl0.le]
      nlinarith [norm_nonneg (U' i)]
    · rw [hdy]; exact far
    · obtain ⟨-, q, s⟩ := (beh j hh hr).wait h1 h2
      exact absurd ⟨_, ⟨j, rfl⟩, h1.trans q.symm, s, h2⟩ hnf
    · refine ⟨((beh j hh hr).landed h1 h2).1, Or.inr fun e => hfree ⟨j, ?_⟩⟩
      rw [← hdy, e, ← h2]; exact eq_smul_of_dir h1
    · rw [hdy]; exact (beh j hh hr).turned h1
    · rw [hdy]; exact id
  · refine ⟨oy, fun j hhj => ?_, fun j hh hr => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩,
      fun _ => hyne⟩
    · have hij : i ≠ j := fun e => hhj (by rw [e])
      have hdj : dir (U' j) ≠ h i := fun e =>
        hhj (m.dir_eq hij (hon.trans e.symm)).1
      have h1 := hall j hdj
      have h2 := (m.one j).le.trans (m.far j i (Ne.symm hhj))
      have h3 : ‖dir (U' j) - h i‖ ≤ ‖dir (U' j) - h j‖ + ‖h j - h i‖ := by
        calc _ = ‖(dir (U' j) - h j) + (h j - h i)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev (h i) (h j)]
      linarith
    · obtain ⟨-, q, s⟩ := (beh j hh hr).wait h1 h2
      exact absurd ⟨_, ⟨j, rfl⟩, h1.trans q.symm, s, h2⟩ hnf
    · exact ⟨((beh j hh hr).landed h1 h2).1, Or.inr hyne⟩
    · exact hall j h1

/-- The invariant is kept by every step. -/
theorem step (m : Main R h r U W) (hs : StepV R U W U' W') : Main R h r U' W' := by
  obtain ⟨i, hne, ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩ := hs
  · exact (m.look hne h1 h2 h3).1
  · exact m.move hne h1 h2

/-- **The invariant at the start**: distinct robots, none at the centre, each idle or on its way
outwards on a ray of its own; homes are the present directions, ranks the present distances. -/
theorem init (hinj : Function.Injective U) (h0 : ∀ i, U i ≠ 0) (hU : ∀ i, ‖U i‖ ≤ R)
    (hW : ∀ i, W i = U i ∨ ((∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ U i = t • W i) ∧ ‖W i‖ ≤ R ∧
      ∀ j, j ≠ i → dir (U j) ≠ dir (U i))) :
    Main R (fun i => dir (U i)) (fun i => ‖U i‖) U W := by
  have hall : ∀ i, (∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ U i = t • W i) ∧ ‖W i‖ ≤ R := by
    intro i
    rcases hW i with e | ⟨h1, h2, -⟩
    · exact ⟨⟨1, one_pos, le_rfl, by rw [e, one_smul]⟩, e ▸ hU i⟩
    · exact ⟨h1, h2⟩
  have hdW : ∀ i, dir (W i) = dir (U i) := by
    intro i
    obtain ⟨⟨t, ht, -, e⟩, -⟩ := hall i
    rw [e, dir_smul ht]
  have hin : ∀ v : P, v ≠ 0 → 0 < inner ℝ (dir v) v := by
    intro v hv
    have hN := norm_pos_iff.2 hv
    rw [dir, real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity
  refine ⟨fun i => ?_, fun i j _ => ?_, fun i j hij hd he => ?_, fun i j hd hr => ?_⟩
  · obtain ⟨⟨t, ht, ht1, e⟩, hWR⟩ := hall i
    have hW0 : W i ≠ 0 := fun e0 => h0 i (by rw [e, e0, smul_zero])
    have hn : ‖U i‖ = t * ‖W i‖ := by rw [e, norm_smul, Real.norm_of_nonneg ht.le]
    have hNW := norm_pos_iff.2 hW0
    refine ⟨norm_dir (h0 i), hin _ (h0 i), ?_, hU i, hWR,
      ⟨0, t, le_rfl, ht.le, by rw [zero_smul, zero_add]; exact e⟩, fun hR => ?_, fun _ => ?_⟩
    · rw [← hdW i]; exact hin _ hW0
    · have : t = 1 := by
        rcases ht1.lt_or_eq with h1 | h1
        · nlinarith
        · exact h1
      rw [e, this, one_smul]
    · rw [hn]; nlinarith
  · rw [hdW i, sub_self, norm_zero]; positivity
  · apply hij
    apply hinj
    have hd' : dir (U i) = dir (U j) := hd
    have he' : ‖U i‖ = ‖U j‖ := he
    rw [← norm_smul_dir (U i), ← norm_smul_dir (U j), hd', he']
  · have hd' : dir (U i) = dir (U j) := hd
    have hr' : ‖U i‖ < ‖U j‖ := hr
    have hij : j ≠ i := by rintro rfl; exact lt_irrefl _ hr'
    have hWi : W i = U i := by
      rcases hW i with e | ⟨-, -, h3⟩
      · exact e
      · exact absurd hd'.symm (h3 j hij)
    exact ⟨fun _ _ => ⟨hWi, rfl, hr'⟩, fun _ h2 => ⟨fun _ => h2 ▸ hr', Or.inl hWi⟩,
      fun h1 => absurd hd'.symm h1⟩

end Main

/-! ## A robot at the centre -/

/-- The invariant while robot `m` is at the centre: all other robots stand still, and `m` is idle or
about to leave on a free ray. -/
structure Centre (R : ℝ) (m : Fin n) (U W : Fin n → P) : Prop where
  inj : Function.Injective U
  zero : U m = 0
  stay : ∀ j, j ≠ m → W j = U j
  nx : ∀ j, ‖U j‖ ≤ R
  ny : ‖W m‖ ≤ R
  free : W m ≠ 0 → ∀ j, j ≠ m → dir (U j) ≠ dir (W m)

/-- The robot at the centre leaves on a free ray. -/
theorem centre_look (hR : 0 < R) {V : Set P} {y : P} (hl : LookTo R V 0 y) :
    y ≠ 0 ∧ ‖y‖ ≤ R ∧ ∀ v ∈ V, v ≠ 0 → dir v ≠ dir y := by
  obtain ⟨D, hc, hy, hs⟩ := hl
  obtain ⟨hD, hfree⟩ := hc.centre (by rw [norm_zero]; exact hR.ne) rfl
  have hD0 : D ≠ 0 := by rintro rfl; rw [norm_zero] at hD; exact hR.ne hD
  have hy0 : y ≠ 0 := by
    rcases hs with rfl | hs
    · exact hD0
    · rintro rfl; rw [sub_zero, norm_zero] at hs; linarith
  obtain ⟨a, b, ha, hb, hab, e⟩ := hy
  rw [smul_zero, zero_add] at e
  have hb0 : 0 < b := by
    rcases hb.eq_or_lt with h | h
    · exact absurd (by rw [← e, ← h, zero_smul]) hy0
    · exact h
  refine ⟨hy0, ?_, fun v hv hv0 => ?_⟩
  · rw [← e, norm_smul, hD, Real.norm_of_nonneg hb]; nlinarith
  · rw [← e, dir_smul hb0]; exact hfree v hv hv0

/-- A step while a robot is at the centre: it stays there, or it leaves and `Main` begins. -/
theorem Centre.step {m : Fin n} {U W U' W' : Fin n → P} (hR : 0 < R) (c : Centre R m U W)
    (hs : StepV R U W U' W') : Centre R m U' W' ∨ ∃ h r, Main R h r U' W' := by
  have nz : ∀ j, j ≠ m → U j ≠ 0 := fun j hj e => hj (c.inj (e.trans c.zero.symm))
  obtain ⟨i, hne, hcase⟩ := hs
  by_cases him : i = m
  · subst him
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · left
      have hUU : U' = U := by
        funext j
        by_cases hj : j = i
        · rw [hj, h2]
        · exact (hne j hj).1
      subst hUU
      rw [c.zero] at h3
      obtain ⟨-, p, q⟩ := centre_look hR h3
      exact ⟨c.inj, c.zero, fun j hj => (hne j hj).2.trans (c.stay j hj), c.nx, p,
        fun _ j hj => q _ ⟨j, rfl⟩ (nz j hj)⟩
    · rw [c.zero] at h2
      obtain ⟨a, b, ha, hb, hab, e⟩ := h2
      rw [smul_zero, zero_add] at e
      have hW : ∀ j, j ≠ i → W' j = U' j := fun j hj => by
        rw [(hne j hj).1, (hne j hj).2, c.stay j hj]
      by_cases h0 : U' i = 0
      · left
        have hUU : U' = U := by
          funext j
          by_cases hj : j = i
          · rw [hj, h0, c.zero]
          · exact (hne j hj).1
        subst hUU
        exact ⟨c.inj, c.zero, hW, c.nx, h1 ▸ c.ny, h1 ▸ c.free⟩
      · right
        have hb0 : 0 < b := by
          rcases hb.eq_or_lt with h | h
          · exact absurd (by rw [← e, ← h, zero_smul]) h0
          · exact h
        have hWi : W i ≠ 0 := fun h => h0 (by rw [← e, h, smul_zero])
        have hd : dir (U' i) = dir (W i) := by rw [← e, dir_smul hb0]
        have hfree : ∀ j, j ≠ i → dir (U' j) ≠ dir (U' i) := fun j hj => by
          rw [(hne j hj).1, hd]; exact c.free hWi j hj
        refine ⟨_, _, Main.init ?_ ?_ ?_ ?_⟩
        · intro j k hjk
          by_contra hne'
          by_cases hj : j = i
          · subst hj
            exact hfree k (Ne.symm hne') (by rw [hjk])
          · by_cases hk : k = i
            · subst hk
              exact hfree j hj (by rw [hjk])
            · rw [(hne j hj).1, (hne k hk).1] at hjk
              exact hne' (c.inj hjk)
        · intro j
          by_cases hj : j = i
          · rw [hj]; exact h0
          · rw [(hne j hj).1]; exact nz j hj
        · intro j
          by_cases hj : j = i
          · rw [hj, ← e, norm_smul, Real.norm_of_nonneg hb]
            nlinarith [c.ny, norm_nonneg (W i)]
          · rw [(hne j hj).1]; exact c.nx j
        · intro j
          by_cases hj : j = i
          · subst hj
            exact Or.inr ⟨⟨b, hb0, by linarith, by rw [h1, e]⟩, h1 ▸ c.ny, hfree⟩
          · exact Or.inl (hW j hj)
  · left
    have hUm := (hne m (Ne.symm him)).1
    have hWm := (hne m (Ne.symm him)).2
    have hWi := c.stay i him
    have key : U' i = U i ∧ W' i = U i := by
      rcases hcase with ⟨h1, h2, D, hc, hy, -⟩ | ⟨h1, h2⟩
      · refine ⟨h2, ?_⟩
        have hD : D = U i := by
          by_cases hn : ‖U i‖ = R
          · exact hc.onCircle hn
          · exact hc.waitCentre hn (nz i him) ⟨m, c.zero⟩
        rwa [hD, segment_same, Set.mem_singleton_iff] at hy
      · rw [hWi, segment_same, Set.mem_singleton_iff] at h2
        exact ⟨h2, h1.trans hWi⟩
    have hUU : U' = U := by
      funext j
      by_cases hj : j = i
      · rw [hj, key.1]
      · exact (hne j hj).1
    have hWW : W' = W := by
      funext j
      by_cases hj : j = i
      · rw [hj, key.2, hWi]
      · exact (hne j hj).2
    rw [hUU, hWW]; exact c

/-- The invariant of a run, relative to the centre. -/
def Inv (R : ℝ) (U W : Fin n → P) : Prop := (∃ h r, Main R h r U W) ∨ ∃ m, Centre R m U W

/-- The invariant is kept by every step. -/
theorem Inv.step {U W U' W' : Fin n → P} (hR : 0 < R) (I : Inv R U W) (hs : StepV R U W U' W') :
    Inv R U' W' := by
  rcases I with ⟨h, r, m⟩ | ⟨m, c⟩
  · exact Or.inl ⟨h, r, m.step hs⟩
  · rcases c.step hR hs with c' | m'
    · exact Or.inr ⟨m, c'⟩
    · exact Or.inl m'

/-- Every robot is in the disk. -/
theorem Inv.nx {U W : Fin n → P} (I : Inv R U W) (i : Fin n) : ‖U i‖ ≤ R := by
  rcases I with ⟨h, r, m⟩ | ⟨m, c⟩
  · exact (m.one i).nx
  · exact c.nx i

/-- A robot on the circle has no pending move. -/
theorem Inv.land {U W : Fin n → P} (hR : 0 < R) (I : Inv R U W) {i : Fin n} (hi : ‖U i‖ = R) :
    W i = U i := by
  rcases I with ⟨h, r, m⟩ | ⟨m, c⟩
  · exact (m.one i).land hi
  · by_cases him : i = m
    · rw [him, c.zero, norm_zero] at hi; exact absurd hi hR.ne
    · exact c.stay i him

/-- **A robot on the circle never moves.** -/
theorem Inv.fixed {U W U' W' : Fin n → P} (hR : 0 < R) (I : Inv R U W) (hs : StepV R U W U' W')
    {i : Fin n} (hi : ‖U i‖ = R) : U' i = U i := by
  obtain ⟨k, hne, hcase⟩ := hs
  by_cases hik : i = k
  · subst hik
    rcases hcase with ⟨-, h2, -⟩ | ⟨-, h2⟩
    · exact h2
    · rwa [I.land hR hi, segment_same, Set.mem_singleton_iff] at h2
  · exact (hne i hik).1

/-! ## Termination -/

/-- The run, relative to the centre: steps and full cycles of every robot. -/
structure RunV (R : ℝ) (U W : ℕ → Fin n → P) : Prop where
  step : ∀ t, StepV R (U t) (W t) (U (t + 1)) (W (t + 1))
  fair : ∀ i s, ∃ a b, s ≤ a ∧ a < b ∧
    (W a i = U a i ∧ LookTo R (Set.range (U a)) (U a i) (W (a + 1) i)) ∧ U (b + 1) i = W b i

namespace RunV

variable {U W : ℕ → Fin n → P}

/-- The robot at the centre leaves. -/
theorem exists_main (hR : 0 < R) (run : RunV R U W) (I : Inv R (U 0) (W 0)) :
    ∃ T h r, Main R h r (U T) (W T) := by
  rcases I with ⟨h, r, m⟩ | ⟨m, c⟩
  · exact ⟨0, h, r, m⟩
  by_contra hno
  have hC : ∀ t, Centre R m (U t) (W t) := by
    intro t
    induction t with
    | zero => exact c
    | succ t ih =>
      rcases ih.step hR (run.step t) with h1 | ⟨h, r, h1⟩
      · exact h1
      · exact absurd ⟨t + 1, h, r, h1⟩ hno
  obtain ⟨a, b, -, hab, ⟨-, hl⟩, hb⟩ := run.fair m 0
  rw [(hC a).zero] at hl
  have hne : ∀ t, a + 1 ≤ t → W t m ≠ 0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact (centre_look hR hl).1
    | succ t _ ih =>
      obtain ⟨i, hi, hcase⟩ := run.step t
      by_cases him : m = i
      · subst him
        rcases hcase with ⟨h1, -, -⟩ | ⟨h1, -⟩
        · exact absurd (h1.trans (hC t).zero) ih
        · rw [h1]; exact ih
      · rw [(hi m him).2]; exact ih
  exact hne b hab (hb.symm.trans (hC (b + 1)).zero)

/-- **Every robot lands on the circle.** -/
theorem all_land (hR : 0 < R) (run : RunV R U W) (I : Inv R (U 0) (W 0)) :
    ∃ T, (∃ h r, Main R h r (U T) (W T)) ∧ ∀ i, ‖U T i‖ = R := by
  obtain ⟨T₀, h, r, m₀⟩ := run.exists_main hR I
  have hM : ∀ t, T₀ ≤ t → Main R h r (U t) (W t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact m₀
    | succ t _ ih => exact ih.step (run.step t)
  let f : ℕ → Set (Fin n) × Set (Fin n) := fun t =>
    ({i | ‖U (T₀ + t) i‖ = R}, {i | dir (W (T₀ + t) i) ≠ h i})
  have hf : Monotone f := by
    refine monotone_nat_of_le_succ fun t => ?_
    have m := hM (T₀ + t) (Nat.le_add_right _ _)
    have hs := run.step (T₀ + t)
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi' : ‖U (T₀ + t) i‖ = R := hi
      show ‖U (T₀ + t + 1) i‖ = R
      rw [Inv.fixed hR (Or.inl ⟨h, r, m⟩) hs hi', hi']
    · have hi' : dir (W (T₀ + t) i) ≠ h i := hi
      show dir (W (T₀ + t + 1) i) ≠ h i
      obtain ⟨k, hne, hcase⟩ := hs
      by_cases hik : i = k
      · subst hik
        rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, -⟩
        · exact (m.look hne h1 h2 h3).2 hi'
        · rw [h1]; exact hi'
      · rw [(hne i hik).2]; exact hi'
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition (⟨f, hf⟩ : ℕ →o _)
  have hconst : ∀ t, T₀ + N ≤ t → ∀ i, (‖U t i‖ = R ↔ ‖U (T₀ + N) i‖ = R) ∧
      (dir (W t i) ≠ h i ↔ dir (W (T₀ + N) i) ≠ h i) := by
    intro t ht i
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    have e : f N = f (N + d) := hN (N + d) (Nat.le_add_right _ _)
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    rw [show T₀ + N + d = T₀ + (N + d) by omega]
    exact ⟨(Set.ext_iff.1 e1 i).symm, (Set.ext_iff.1 e2 i).symm⟩
  generalize hTe : T₀ + N = T at hconst
  have hT0 : T₀ ≤ T := by omega
  refine ⟨T, ⟨h, r, hM T hT0⟩, ?_⟩
  by_contra hno
  rw [not_forall] at hno
  obtain ⟨k, hk, hmax⟩ := Set.exists_max_image {i | ¬ ‖U T i‖ = R} r (Set.toFinite _) hno
  -- a Look of the last-ranked robot inside the circle
  have hlook : ∀ t, T ≤ t → W t k = U t k → LookTo R (Set.range (U t)) (U t k) (W (t + 1) k) →
      ‖W (t + 1) k‖ = R ∨ ‖W t k‖ + 1 ≤ ‖W (t + 1) k‖ := by
    intro t ht hidle hl
    have m := hM t (hT0.trans ht)
    have hkt : ‖U t k‖ ≠ R := fun e => hk (((hconst t ht k).1).1 e)
    rcases m.look_cases hl with ⟨-, hstay⟩ | ⟨-, -, ⟨-, l, -, -, -, hgain⟩ | ⟨hon, -, hyne, -⟩⟩
    · exfalso
      rcases hstay with h1 | ⟨_, ⟨j, rfl⟩, hd, hlt, hjR⟩
      · exact hkt h1
      have hjk : j ≠ k := by rintro rfl; exact lt_irrefl _ hlt
      obtain ⟨hh, hdj⟩ := m.dir_eq hjk hd
      have hjT : ¬ ‖U T j‖ = R := fun e => hjR.ne (((hconst t ht j).1).2 e)
      have hrle : r j ≤ r k := hmax j hjT
      have hr : r j < r k := lt_of_le_of_ne hrle (m.rank j k hjk hh)
      have := ((m.behind j k hh hr).wait (hd ▸ hdj)
        (lt_of_le_of_ne (m.one k).nx hkt)).2.2
      exact lt_asymm hlt this
    · rw [hidle]; exact hgain
    · exfalso
      have h1 := ((hconst (t + 1) (by omega) k).2).1 hyne
      have h2 := ((hconst t ht k).2).2 h1
      rw [hidle] at h2
      exact h2 hon
  have hstep : ∀ t, T ≤ t → W (t + 1) k = W t k ∨ ‖W (t + 1) k‖ = R ∨
      ‖W t k‖ + 1 ≤ ‖W (t + 1) k‖ := by
    intro t ht
    obtain ⟨i, hne, hcase⟩ := run.step t
    by_cases hik : k = i
    · subst hik
      rcases hcase with ⟨h1, -, h3⟩ | ⟨h1, -⟩
      · exact Or.inr (hlook t ht h1 h3)
      · exact Or.inl h1
    · exact Or.inl (hne k hik).2
  have hnR : ∀ s, T ≤ s → ‖W s k‖ ≠ R := by
    intro s hs hsR
    have hall : ∀ t, s ≤ t → ‖W t k‖ = R := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hsR
      | succ t ht ih =>
        rcases hstep t (hs.trans ht) with e | e | e
        · rw [e]; exact ih
        · exact e
        · have := ((hM (t + 1) (by omega)).one k).ny
          linarith
    obtain ⟨a, b, ha, hab, -, hb⟩ := run.fair k s
    have h1 := hall b (by omega)
    rw [← hb] at h1
    exact hk (((hconst (b + 1) (by omega) k).1).1 h1)
  have hmono : ∀ s, T ≤ s → ∀ t, s ≤ t → ‖W s k‖ ≤ ‖W t k‖ := by
    intro s hs t ht
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      rcases hstep t (hs.trans ht) with e | e | e
      · rw [e]; exact ih
      · exact absurd e (hnR (t + 1) (by omega))
      · linarith
  have hgrow : ∀ q : ℕ, ∃ t, T ≤ t ∧ (q : ℝ) ≤ ‖W t k‖ := by
    intro q
    induction q with
    | zero => exact ⟨T, le_rfl, by simp⟩
    | succ q ih =>
      obtain ⟨t, ht, hq⟩ := ih
      obtain ⟨a, b, ha, -, ⟨h1, h2⟩, -⟩ := run.fair k t
      refine ⟨a + 1, by omega, ?_⟩
      rcases hlook a (ht.trans ha) h1 h2 with e | e
      · exact absurd e (hnR (a + 1) (by omega))
      · have := hmono t ht a ha
        push_cast
        linarith
  obtain ⟨q, hq⟩ := exists_nat_gt R
  obtain ⟨t, ht, hqt⟩ := hgrow q
  have := ((hM t (hT0.trans ht)).one k).ny
  linarith

end RunV

/-! ## Runs in the plane -/

/-- The occupied points. -/
noncomputable def pts (X : Fin n → P) : Finset P := Finset.univ.image X

/-- A *Look* in the plane: the robot at `x` moves towards a destination of the rule and stops at `y`,
at the destination or after a distance of at least `1`. -/
def LookAt (S : Finset P) (x y : P) : Prop :=
  ∃ D, ChoiceAt S x D ∧ y ∈ segment ℝ x D ∧ (y = D ∨ 1 ≤ dist x y)

/-- One step of one robot in the plane. -/
def StepAt (X Y X' Y' : Fin n → P) : Prop :=
  ∃ i, (∀ j, j ≠ i → X' j = X j ∧ Y' j = Y j) ∧
    ((Y i = X i ∧ X' i = X i ∧ LookAt (pts X) (X i) (Y' i)) ∨
      (Y' i = Y i ∧ X' i ∈ segment ℝ (X i) (Y i)))

/-- A fair run in the plane: positions `X`, ends of the pending moves `Y`. -/
structure RunAt (X Y : ℕ → Fin n → P) : Prop where
  start : Y 0 = X 0
  step : ∀ t, StepAt (X t) (Y t) (X (t + 1)) (Y (t + 1))
  fair : ∀ i s, ∃ a b, s ≤ a ∧ a < b ∧
    (Y a i = X a i ∧ LookAt (pts (X a)) (X a i) (Y (a + 1) i)) ∧ X (b + 1) i = Y b i

/-- Segments are translated with their ends. -/
theorem segment_sub {x y z : P} (c : P) (hz : z ∈ segment ℝ x y) :
    z - c ∈ segment ℝ (x - c) (y - c) := by
  obtain ⟨a, b, ha, hb, hab, e⟩ := hz
  refine ⟨a, b, ha, hb, hab, ?_⟩
  have : c = (a + b) • c := by rw [hab, one_smul]
  rw [← e]
  conv_rhs => rw [this]
  module

/-- A *Look* in the plane, relative to the centre of the smallest enclosing disk. -/
theorem lookTo_of_lookAt {X : Fin n → P} {c : P} (hS : IsSED (pts X) c R) {x y : P}
    (h : LookAt (pts X) x y) : LookTo R (Set.range fun i => X i - c) (x - c) (y - c) := by
  obtain ⟨D, hc, hy, hs⟩ := h
  obtain ⟨e1, e2⟩ := isSED_unique (isSED_center (isSED_nonempty hS)) hS
  rw [ChoiceAt, e1, e2] at hc
  refine ⟨D - c, ?_, segment_sub c hy, ?_⟩
  · convert hc using 1
    ext v
    simp [pts]
  · rcases hs with rfl | hs
    · exact Or.inl rfl
    · right; rwa [sub_sub_sub_cancel_right, ← dist_eq_norm, dist_comm]

/-- A step in the plane, relative to the centre of the smallest enclosing disk. -/
theorem stepV_of_stepAt {X Y X' Y' : Fin n → P} {c : P} (hS : IsSED (pts X) c R)
    (h : StepAt X Y X' Y') :
    StepV R (fun i => X i - c) (fun i => Y i - c) (fun i => X' i - c) (fun i => Y' i - c) := by
  obtain ⟨i, hne, hcase⟩ := h
  refine ⟨i, fun j hj => ⟨by simp only [(hne j hj).1], by simp only [(hne j hj).2]⟩, ?_⟩
  rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by simp only [h1], by simp only [h2], lookTo_of_lookAt hS h3⟩
  · exact Or.inr ⟨by simp only [h1], segment_sub c h2⟩

/-- **The smallest enclosing circle never changes, and the invariant is kept.** -/
theorem inv_step {X Y X' Y' : Fin n → P} {c : P} (hR : 0 < R) (hS : IsSED (pts X) c R)
    (I : Inv R (fun i => X i - c) (fun i => Y i - c)) (h : StepAt X Y X' Y') :
    IsSED (pts X') c R ∧ Inv R (fun i => X' i - c) (fun i => Y' i - c) := by
  have hs := stepV_of_stepAt hS h
  have I' := I.step hR hs
  refine ⟨isSED_of_boundary hS (fun x hx hxR => ?_) (fun x hx => ?_), I'⟩
  · simp only [pts, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨i, rfl⟩ := hx
    have := Inv.fixed hR I hs (i := i) (by rw [← hxR, dist_eq_norm])
    exact ⟨i, sub_left_injective this⟩
  · simp only [pts, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [dist_eq_norm]; exact I'.nx i

/-- **Every fair run of the direct rule from distinct points forms a circle and keeps it.** -/
theorem formsCircle_of_run (hn : 2 ≤ n) {X Y : ℕ → Fin n → P} (run : RunAt X Y)
    (hinj : Function.Injective (X 0)) : Specs.FormsCircle X := by
  have hne : (pts (X 0)).Nonempty := ⟨X 0 ⟨0, by omega⟩, by simp [pts]⟩
  obtain ⟨c, R, hS⟩ := exists_isSED hne
  have hdisk : ∀ i, ‖X 0 i - c‖ ≤ R := fun i => by
    rw [← dist_eq_norm]; exact hS.1 _ (by simp [pts])
  have hR : 0 < R := by
    by_contra hle
    have h0 : ∀ i, X 0 i = c := fun i => by
      have := (hdisk i).trans (not_lt.1 hle)
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have := hinj ((h0 ⟨0, by omega⟩).trans (h0 ⟨1, by omega⟩).symm)
    simp at this
  have hinjV : Function.Injective fun i => X 0 i - c := fun i j e => hinj (sub_left_injective e)
  have I0 : Inv R (fun i => X 0 i - c) (fun i => Y 0 i - c) := by
    rw [run.start]
    by_cases hz : ∃ m, X 0 m - c = 0
    · obtain ⟨m, hm⟩ := hz
      exact Or.inr ⟨m, hinjV, hm, fun _ _ => rfl, hdisk, hdisk m, fun h => absurd hm h⟩
    · exact Or.inl ⟨_, _, Main.init hinjV (fun i hi => hz ⟨i, hi⟩) hdisk fun _ => Or.inl rfl⟩
  have hall : ∀ t, IsSED (pts (X t)) c R ∧ Inv R (fun i => X t i - c) (fun i => Y t i - c) := by
    intro t
    induction t with
    | zero => exact ⟨hS, I0⟩
    | succ t ih => exact inv_step hR ih.1 ih.2 (run.step t)
  have runV : RunV R (fun t i => X t i - c) (fun t i => Y t i - c) := by
    refine ⟨fun t => stepV_of_stepAt (hall t).1 (run.step t), fun i s => ?_⟩
    obtain ⟨a, b, h1, h2, ⟨h3, h4⟩, h5⟩ := run.fair i s
    exact ⟨a, b, h1, h2, ⟨by simp only [h3], lookTo_of_lookAt (hall a).1 h4⟩, by simp only [h5]⟩
  obtain ⟨T, ⟨h, r, m⟩, hland⟩ := runV.all_land hR I0
  have hstay : ∀ t, T ≤ t → X t = X T := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      funext i
      have h1 : ‖X t i - c‖ = R := by rw [ih]; exact hland i
      have := Inv.fixed hR (hall t).2 (runV.step t) (i := i) h1
      rw [← ih]; exact sub_left_injective this
  refine ⟨T, c, R, hR, fun i j e => m.injective (by simp only [e]), fun i => ?_, hstay⟩
  rw [dist_eq_norm]; exact hland i

/-! ## The event runs of the engine -/

open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.PlaneEvents

/-- The axes of circle formation under the scheduler `s₀`: point robots, oblivious, any similarity
frame, non-rigid moves with `δ = 1`, no multiplicity detection, unlimited transparent views. -/
def directAxes (s₀ : PlaneScheduler) : PlaneAxes where
  body := .point
  scheduler := s₀
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The direct rule as a team-free oblivious program. -/
noncomputable def directProgram (s₀ : PlaneScheduler) : PlaneUniformProgram (directAxes s₀) where
  c := 1
  init := idleState (directAxes s₀).memory
  initLight := idleLight (directAxes s₀).memory
  compute := fun _ v => (idleState (directAxes s₀).memory, idleLight (directAxes s₀).memory,
    ruleDest (show View .none from v).seen (show View .none from v).own)

/-- The program run by `k` robots (the pattern is not read). -/
noncomputable abbrev Alg (s₀ : PlaneScheduler) (k : ℕ) : PlaneAlgo (directAxes s₀) k := ((directProgram s₀).run k).at 0

/-- Its system. -/
noncomputable abbrev Sys (s₀ : PlaneScheduler) (k : ℕ) := PlaneAlgo.system (directAxes s₀) (Alg s₀ k)

/-- The states of its event runs. -/
abbrev St (s₀ : PlaneScheduler) (k : ℕ) := EState (Sys s₀ k) (planeState (directAxes s₀).memory)

variable {k : ℕ} {s₀ : PlaneScheduler}

/-- The position of a robot. -/
def posS (s : St s₀ k) (i : Fin k) : P := (s.conf i).1.1

/-- One event. -/
noncomputable def nxt (s : St s₀ k) (adv : PlaneAdv k) (e : Ev k P) : St s₀ k :=
  s.run (PlaneAlgo.algorithm (directAxes s₀) (Alg s₀ k)) (planePaths (directAxes s₀) (Alg s₀ k)) adv e

/-- The end of the *Move* computed from a snapshot. -/
noncomputable def mv (a : PlaneAdv k) (cf : Fin k → (Sys s₀ k).Pos × (Sys s₀ k).Light) (i : Fin k) : P :=
  stopPoint (cf i).1 ((a.frames i).toGlobal (ruleDest
    (visiblePositions .unlimited (a.frames i) (fun j => (cf j).1) i).toFinset
      ((a.frames i).toLocal (cf i).1))) (a.travel i) 1

/-- `mv` is the engine's *Compute* and *Move*; the state is not read. -/
theorem mv_eq (a : PlaneAdv k) (cf : Fin k → (Sys s₀ k).Pos × (Sys s₀ k).Light) (i : Fin k)
    (st : planeState (directAxes s₀).memory) :
    (Sys s₀ k).move a cf i ((PlaneAlgo.algorithm (directAxes s₀) (Alg s₀ k)).compute st
      ((Sys s₀ k).look a cf i)).2.2 = mv a cf i := rfl

/-- The end of the pending move: fixed at the *Look*; the position itself for an idle robot. -/
noncomputable def pend (s : St s₀ k) (i : Fin k) : P :=
  match s.phase i with
  | .idle => posS s i
  | .looked a cf => mv a cf i
  | .moving y => y

/-- With unlimited visibility the view is the set of all points, in the robot's frame. -/
theorem seen_eq (F : Frame) (c : Fin k → P) (i : Fin k) :
    (visiblePositions .unlimited F c i).toFinset = (pts c).image F.toLocal := by
  ext x
  simp only [visiblePositions, visibleRobots, Multiset.mem_toFinset, Multiset.mem_cons,
    Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, pts,
    Finset.mem_image, exists_exists_eq_and, Visibility.Sees, SeesUnlimited, and_true]
  constructor
  · rintro (h | ⟨a, -, rfl⟩)
    · exact ⟨i, h.symm⟩
    · exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    by_cases h : a = i
    · subst h; exact Or.inl rfl
    · exact Or.inr ⟨a, h, rfl⟩

/-- A *Look* in any frame, with any stop, is a *Look* of the direct rule. -/
theorem lookAt_stop (F : Frame) (c : Fin k → P) (i : Fin k) (τ : ℝ) :
    LookAt (pts c) (c i) (stopPoint (c i) (F.toGlobal (ruleDest
      (visiblePositions .unlimited F c i).toFinset (F.toLocal (c i)))) τ 1) := by
  have hmem : c i ∈ pts c := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [seen_eq]
  exact ⟨_, ruleDest_spec F hmem, stopPoint_mem_segment _ _ _ _, stopPoint_reaches_or_far _ _ _ _⟩

/-- A *Look* of the engine is a *Look* of the direct rule. -/
theorem lookAt_mv (a : PlaneAdv k) (cf : Fin k → (Sys s₀ k).Pos × (Sys s₀ k).Light) (i : Fin k) :
    LookAt (pts fun j => ((cf j).1 : P)) (cf i).1 (mv a cf i) :=
  lookAt_stop (a.frames i) (fun j => (cf j).1) i (a.travel i)

/-- One event is one step of one robot. -/
theorem step_nxt (i₀ : Fin k) (s : St s₀ k) (adv : PlaneAdv k) (e : Ev k P) :
    StepAt (posS s) (pend s) (posS (nxt s adv e)) (pend (nxt s adv e)) := by
  have same : nxt s adv e = s →
      StepAt (posS s) (pend s) (posS (nxt s adv e)) (pend (nxt s adv e)) := fun h => by
    rw [h]; exact ⟨i₀, fun _ _ => ⟨rfl, rfl⟩, Or.inr ⟨rfl, left_mem_segment ℝ _ _⟩⟩
  cases e with
  | idle => exact same rfl
  | look m =>
    cases hph : s.phase m with
    | looked a cf => exact same (by simp only [nxt, EState.run, hph])
    | moving y => exact same (by simp only [nxt, EState.run, hph])
    | idle =>
      have hc : ∀ j, posS (nxt s adv (.look m)) j = posS s j := fun j => by
        simp only [posS, nxt, EState.run, hph]; rfl
      refine ⟨m, fun j hj => ⟨hc j, ?_⟩, Or.inl ⟨by simp only [pend, hph], hc m, ?_⟩⟩
      · have : (nxt s adv (.look m)).phase j = s.phase j := by
          simp [nxt, EState.run, hph, Function.update_of_ne hj]
        simp only [pend, this, hc]
      · have : (nxt s adv (.look m)).phase m = .looked adv s.seen := by
          simp [nxt, EState.run, hph]
        simp only [pend, this]
        exact lookAt_mv adv s.seen m
  | compute m =>
    cases hph : s.phase m with
    | idle => exact same (by simp only [nxt, EState.run, hph])
    | moving y => exact same (by simp only [nxt, EState.run, hph])
    | looked a cf =>
      have hc : ∀ j, posS (nxt s adv (.compute m)) j = posS s j := fun j => by
        by_cases hj : j = m
        · subst hj
          simp only [posS, nxt, EState.run, hph]
          erw [Function.update_self]
        · simp only [posS, nxt, EState.run, hph]
          erw [Function.update_of_ne hj]
      refine ⟨m, fun j hj => ⟨hc j, ?_⟩, Or.inr ⟨?_, by rw [hc]; exact left_mem_segment ℝ _ _⟩⟩
      · have : (nxt s adv (.compute m)).phase j = s.phase j := by
          simp [nxt, EState.run, hph, Function.update_of_ne hj]
        simp only [pend, this, hc]
      · have : (nxt s adv (.compute m)).phase m = .moving (mv a cf m) := by
          simp only [nxt, EState.run, hph, Function.update_self]
          rfl
        simp only [pend, this, hph]
  | progress m q =>
    cases hph : s.phase m with
    | idle => exact same (by simp only [nxt, EState.run, hph])
    | looked a cf => exact same (by simp only [nxt, EState.run, hph])
    | moving y =>
      by_cases hon : q ∈ segment ℝ (posS s m) y
      · have hon' : (planePaths (directAxes s₀) (Alg s₀ k)).on (s.conf m).1.1 y q := hon
        have hp : (nxt s adv (.progress m q)).phase = s.phase := by
          simp [nxt, EState.run, hph, hon']
        have hc : ∀ j, j ≠ m → posS (nxt s adv (.progress m q)) j = posS s j := fun j hj => by
          simp only [posS, nxt, EState.run, hph, hon', ite_true]
          erw [Function.update_of_ne hj]
        have hcm : posS (nxt s adv (.progress m q)) m = q := by
          simp only [posS, nxt, EState.run, hph, hon', ite_true]
          erw [Function.update_self]
        refine ⟨m, fun j hj => ⟨hc j hj, by simp only [pend, hp, hc j hj]⟩, Or.inr ⟨?_, ?_⟩⟩
        · simp only [pend, hp, hph]; rfl
        · rw [hcm]; simp only [pend, hph]; exact hon
      · have hon' : ¬ (planePaths (directAxes s₀) (Alg s₀ k)).on (s.conf m).1.1 y q := hon
        exact same (by simp only [nxt, EState.run, hph, hon', ite_false])
  | arrive m =>
    cases hph : s.phase m with
    | idle => exact same (by simp only [nxt, EState.run, hph])
    | looked a cf => exact same (by simp only [nxt, EState.run, hph])
    | moving y =>
      have hc : ∀ j, j ≠ m → posS (nxt s adv (.arrive m)) j = posS s j := fun j hj => by
        simp only [posS, nxt, EState.run, hph]
        erw [Function.update_of_ne hj]
      have hcm : posS (nxt s adv (.arrive m)) m = y := by
        simp only [posS, nxt, EState.run, hph]
        erw [Function.update_self]
      have hpm : (nxt s adv (.arrive m)).phase m = .idle := by simp [nxt, EState.run, hph]
      refine ⟨m, fun j hj => ⟨hc j hj, ?_⟩, Or.inr ⟨?_, ?_⟩⟩
      · have : (nxt s adv (.arrive m)).phase j = s.phase j := by
          simp [nxt, EState.run, hph, Function.update_of_ne hj]
        simp only [pend, this, hc j hj]
      · simp only [pend, hpm, hph, hcm]; rfl
      · rw [hcm]; simp only [pend, hph]; exact right_mem_segment ℝ _ _

/-- **Every fair event run of the direct rule from distinct points forms a circle and keeps it.** -/
theorem formsCircle_of_eventRun (hk : 2 ≤ k) (r : PlaneEventRun (directAxes s₀) (Alg s₀ k))
    (h₀ : Function.Injective (r.posAt 0)) (hfair : r.Fair) : Specs.FormsCircle r.posAt := by
  refine formsCircle_of_run hk (Y := fun t => pend (r.state t)) ⟨rfl, fun t => ?_, fun i s => ?_⟩ h₀
  · exact step_nxt ⟨0, by omega⟩ (r.state t) (r.adv t) (r.ev t)
  · obtain ⟨a, b, hsa, hab, ⟨hev, hid⟩, ⟨hev', y, hy⟩⟩ := r.cycle_of_fair hfair i s
    have hne : a ≠ b := by rintro rfl; rw [hev] at hev'; cases hev'
    refine ⟨a, b, hsa, lt_of_le_of_ne hab hne, ⟨by simp only [pend, hid]; rfl, ?_⟩, ?_⟩
    · have hs : r.state (a + 1) = nxt (r.state a) (r.adv a) (.look i) :=
        congrArg (nxt (r.state a) (r.adv a)) hev
      have : (r.state (a + 1)).phase i = .looked (r.adv a) (r.state a).seen := by
        rw [hs]; simp [nxt, EState.run, hid]
      simp only [pend, this]
      exact lookAt_mv (r.adv a) (r.state a).seen i
    · have hs : r.state (b + 1) = nxt (r.state b) (r.adv b) (.arrive i) :=
        congrArg (nxt (r.state b) (r.adv b)) hev'
      show posS (r.state (b + 1)) i = pend (r.state b) i
      rw [hs]
      simp only [pend, hy, posS, nxt, EState.run]
      erw [Function.update_self]

end MobilityMatters.Survey.CircleFormation.DirectRule
