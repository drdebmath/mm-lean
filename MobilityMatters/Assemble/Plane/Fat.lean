module

public import MobilityMatters.Plane.Robots
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

/-!
# Fat robots along moves

Positions are centres of discs of radius one. The radius is the common unit when the
model routes `PlaneUnit.known`. The contact rule is selected by the source. The swept
test quantifies over independent progress along each robot's move, as needed when
relative move timing is unrestricted.

| Source | Lean declaration | Status |
| --- | --- | --- |
| Mondal2017Uniform §1.1 and Thm. 1, Mondal2020Uniform §4.1 | `SweptFree`, `CollisionFreeRun` | DEFINED |
| Bose2020Fat §2, Alsaedi2022Fat §2 | `SeesFatBoundary` | DEFINED |
| Hub #718 | `parallel_run`, `swap_not_sweptFree`, `seesFatBoundary_strict` | PROVED (engine checks) |
| Hub #924: under `.touchAtRest` a robot may leave a contact it starts the step in | `leave_contact_sweptFree` | PROVED (engine check) |
| Hub #718 objective 2: the common unit routed into the plane models | — | NOT FORMALISED (the engine integration task filed at #718's acceptance) |
| Hub #718 objective 3: the visibility range as an instance field (#321 D1) | — | NOT FORMALISED (the same task) |

Nothing imports these predicates into the plane engine yet: the fat variants' models, goals and
rows are unchanged by this file.
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.Plane

variable {n : ℕ}

/-- Which contacts count as collisions for unit discs. -/
inductive ContactRule
  | touchAllowed
  | noTouch
  | touchAtRest
  deriving DecidableEq

/-- Strict separation at the start, in radius units. -/
def StrictFatConfig (c : Config n) : Prop :=
  ∀ i j, i ≠ j → 2 < dist (c i) (c j)

/-- Separation of two positions during a step. `moving`: one of the two robots moves in the
step; `atStart`: the two positions are the two robots' positions at the step start.  Under
`.touchAtRest` two discs never overlap, and they may touch only if both robots stay at their
initial positions throughout the step, or at the **common start pair**: two robots touching at
the step start may leave that contact (hub task 924, [Bhagat2024Fat] §2 p. 86, starts may
touch).  Every other pair of swept points needs strict separation when either robot moves, so
contact reached during or at the end of a move is a collision. -/
def ContactRule.separated (rule : ContactRule) (moving atStart : Prop) (p q : P) : Prop :=
  match rule with
  | .touchAllowed => 2 ≤ dist p q
  | .noTouch => 2 < dist p q
  | .touchAtRest => 2 ≤ dist p q ∧ (moving → atStart ∨ 2 < dist p q)

/-- For every pair of independently chosen positions on two distinct robots' moves,
their unit discs satisfy the contact rule. A stationary robot sweeps a singleton. The pair
of the two start positions is the common start pair (`ContactRule.separated`). -/
def SweptFree (rule : ContactRule) (c d : Config n) : Prop :=
  ∀ i j, i ≠ j →
    ∀ p ∈ segment ℝ (c i) (d i), ∀ q ∈ segment ℝ (c j) (d j),
      rule.separated (c i ≠ d i ∨ c j ≠ d j) (p = c i ∧ q = c j) p q

/-- Collision freedom on every interval between successive rounds or events. -/
def CollisionFreeRun (rule : ContactRule) (pos : ℕ → Config n) : Prop :=
  ∀ t, SweptFree rule (pos t) (pos (t + 1))

theorem SweptFree.touchAtRest {c d : Config n} (h : SweptFree .noTouch c d) :
    SweptFree .touchAtRest c d := by
  intro i j hij p hp q hq
  have hs : 2 < dist p q := h i j hij p hp q hq
  exact ⟨hs.le, fun _ => Or.inr hs⟩

theorem SweptFree.touchAllowed {c d : Config n} (h : SweptFree .touchAtRest c d) :
    SweptFree .touchAllowed c d := by
  intro i j hij p hp q hq
  exact (h i j hij p hp q hq).1

theorem SweptFree.fatConfig_endpoints {c d : Config n} (h : SweptFree .touchAllowed c d) :
    FatConfig c ∧ FatConfig d := by
  constructor <;> intro i j hij
  · exact h i j hij _ (left_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _)
  · exact h i j hij _ (right_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)

theorem SweptFree.of_strict_start_at_rest (rule : ContactRule) {c : Config n}
    (h : StrictFatConfig c) : SweptFree rule c c := by
  intro i j hij p hp q hq
  simp only [segment_same, Set.mem_singleton_iff] at hp hq
  subst p
  subst q
  have hs := h i j hij
  cases rule
  · exact hs.le
  · exact hs
  · exact ⟨hs.le, fun _ => Or.inr hs⟩

theorem collisionFreeRun_constant (rule : ContactRule) {c : Config n}
    (h : StrictFatConfig c) : CollisionFreeRun rule (fun _ => c) :=
  fun _ => SweptFree.of_strict_start_at_rest rule h

theorem collisionFreeRun_constant_touchAllowed {c : Config n} (h : FatConfig c) :
    CollisionFreeRun .touchAllowed (fun _ => c) := by
  intro t i j hij p hp q hq
  simp only [segment_same, Set.mem_singleton_iff] at hp hq
  change 2 ≤ dist p q
  simpa only [hp, hq] using h i j hij

/-- A move whose final centres are closer than two violates non-overlap. -/
theorem not_sweptFree_of_close_end {c d : Config n} {i j : Fin n}
    (hij : i ≠ j) (hclose : dist (d i) (d j) < 2) : ¬ SweptFree .touchAllowed c d :=
  fun h => (not_le_of_gt hclose) (h.fatConfig_endpoints.2 i j hij)

/-- Two robots see one another when some segment between their boundaries misses
every third closed disc, including at the segment's endpoints. -/
def SeesFatBoundary (c : Config n) (i j : Fin n) : Prop :=
  ∃ p ∈ Metric.sphere (c i) 1, ∃ q ∈ Metric.sphere (c j) 1,
    ∀ l, l ≠ i → l ≠ j → segment ℝ p q ∩ Metric.closedBall (c l) 1 = ∅

/-- The facing boundary points lie inside the open centre segment. -/
theorem seesFatBoundary_of_openSegment {c : Config n} {i j : Fin n}
    (hsep : 2 ≤ dist (c i) (c j))
    (h : ∀ l, l ≠ i → l ≠ j →
      openSegment ℝ (c i) (c j) ∩ Metric.closedBall (c l) 1 = ∅) :
    SeesFatBoundary c i j := by
  let d := dist (c i) (c j)
  let a := d⁻¹
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hsep
  have ha : 0 < a := inv_pos.mpr hd
  have ha' : a < 1 := by
    exact inv_lt_one_of_one_lt₀ (lt_of_lt_of_le (by norm_num) hsep)
  have had : a * d = 1 := inv_mul_cancel₀ hd.ne'
  let p := AffineMap.lineMap (c i) (c j) a
  let q := AffineMap.lineMap (c i) (c j) (1 - a)
  have hp : p ∈ Metric.sphere (c i) 1 := by
    rw [Metric.mem_sphere, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ha]
    exact had
  have hq : q ∈ Metric.sphere (c j) 1 := by
    rw [Metric.mem_sphere, dist_lineMap_right, sub_sub_cancel, Real.norm_eq_abs, abs_of_pos ha]
    exact had
  have hp' : p ∈ openSegment ℝ (c i) (c j) := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨a, ⟨ha, ha'⟩, rfl⟩
  have hq' : q ∈ openSegment ℝ (c i) (c j) := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨1 - a, ⟨sub_pos.mpr ha', sub_lt_self _ ha⟩, rfl⟩
  refine ⟨p, hp, q, hq, fun l hli hlj => Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  have hx' := (convex_openSegment (𝕜 := ℝ) (c i) (c j)).segment_subset hp' hq' hx.1
  have hmem : x ∈ openSegment ℝ (c i) (c j) ∩ Metric.closedBall (c l) 1 := ⟨hx', hx.2⟩
  simp only [h l hli hlj, Set.mem_empty_iff_false] at hmem

private theorem coord_dist_le (p q : P) (k : Fin 2) :
    |p.ofLp k - q.ofLp k| ≤ dist p q := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le p q k

private theorem coord_eq_of_mem_segment {p a b : P} {k : Fin 2}
    (h : p ∈ segment ℝ a b) (hab : a.ofLp k = b.ofLp k) :
    p.ofLp k = a.ofLp k := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨s, _, rfl⟩ := h
  simp [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hab]

private theorem dist_sq_coords (p q : P) :
    dist p q ^ 2 = (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private theorem strict_pair {c : Config 2} (h : 2 < dist (c 0) (c 1)) :
    StrictFatConfig c := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h
  · exact (dist_comm (c 0) (c 1)) ▸ h
  · exact (hij rfl).elim

/-- Two robots three units apart can move in parallel with strict separation for
all relative timings, then remain stationary. -/
theorem parallel_run (rule : ContactRule) :
    ∃ pos : ℕ → Config 2, CollisionFreeRun rule pos ∧ ∀ i, pos 0 i ≠ pos 1 i := by
  let c : Config 2 := ![!₂[0, 0], !₂[3, 0]]
  let d : Config 2 := ![!₂[0, 1], !₂[3, 1]]
  have hx (i : Fin 2) : (c i).ofLp 0 = (d i).ofLp 0 := by
    fin_cases i <;> rfl
  have hs (i j : Fin 2) (hij : i ≠ j) : 2 < |(c i).ofLp 0 - (c j).ofLp 0| := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change 2 < |(0 : ℝ) - 3|
      norm_num
    · change 2 < |(3 : ℝ) - 0|
      norm_num
    · exact (hij rfl).elim
  have hmove : SweptFree .noTouch c d := by
    intro i j hij p hp q hq
    have hp' := coord_eq_of_mem_segment hp (hx i)
    have hq' := coord_eq_of_mem_segment hq (hx j)
    exact (hs i j hij).trans_le (by simpa only [hp', hq'] using coord_dist_le p q 0)
  have hrest : StrictFatConfig d := by
    intro i j hij
    exact hmove i j hij _ (right_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)
  let pos : ℕ → Config 2 := fun t => if t = 0 then c else d
  refine ⟨pos, ?_, ?_⟩
  · intro t
    cases t with
    | zero =>
      simpa [pos] using (show SweptFree rule c d by
        cases rule
        · exact hmove.touchAtRest.touchAllowed
        · exact hmove
        · exact hmove.touchAtRest)
    | succ t =>
      simpa [pos] using SweptFree.of_strict_start_at_rest rule hrest
  · intro i heq
    have heq' := congrArg (fun p : P => p.ofLp 1) heq
    fin_cases i <;> change (0 : ℝ) = 1 at heq' <;> norm_num at heq'

/-- Swapping two centres four units apart passes the sampled checks but fails
the along-move check: both robots' segments contain the first centre. -/
theorem swap_not_sweptFree :
    ∃ c d : Config 2, FatConfig c ∧ FatConfig d ∧ ¬ SweptFree .touchAllowed c d := by
  let c : Config 2 := ![!₂[0, 0], !₂[4, 0]]
  let d : Config 2 := ![!₂[4, 0], !₂[0, 0]]
  have hcd : 2 < dist (c 0) (c 1) := by
    refine lt_of_lt_of_le ?_ (coord_dist_le (c 0) (c 1) 0)
    change 2 < |(0 : ℝ) - 4|
    norm_num
  have hd : 2 < dist (d 0) (d 1) := (dist_comm (c 0) (c 1)) ▸ hcd
  refine ⟨c, d, fun i j hij => (strict_pair hcd i j hij).le,
    fun i j hij => (strict_pair hd i j hij).le, fun h => ?_⟩
  have hsame : 2 ≤ dist (c 0) (c 0) :=
    h 0 1 (by decide) _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ (c 1) (d 1))
  norm_num at hsame

/-- **A robot may leave a contact it starts the step in** (hub task 924). Two discs touch at the
step start; one moves straight away from the other. Under `.touchAtRest` the step is
collision-free: only the common start pair is at distance two. -/
theorem leave_contact_sweptFree :
    ∃ c d : Config 2, dist (c 0) (c 1) = 2 ∧ c 0 ≠ d 0 ∧ SweptFree .touchAtRest c d := by
  let c : Config 2 := ![!₂[0, 0], !₂[2, 0]]
  let d : Config 2 := ![!₂[-1, 0], !₂[2, 0]]
  have hd1 : d 1 = c 1 := rfl
  have hc : dist (c 0) (c 1) = 2 := by
    have hs := dist_sq_coords (c 0) (c 1)
    change dist (c 0) (c 1) ^ 2 = (0 - 2 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2 at hs
    nlinarith [dist_nonneg (x := c 0) (y := c 1)]
  have hmove : ∀ p ∈ segment ℝ (c 0) (d 0), p = c 0 ∨ 2 < dist p (c 1) := by
    intro p hp
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨s, ⟨hs0, _⟩, rfl⟩ := hp
    rcases eq_or_lt_of_le hs0 with h | h
    · left
      subst h
      simp
    · right
      refine lt_of_lt_of_le ?_ (coord_dist_le _ (c 1) 0)
      have hx : (AffineMap.lineMap (c 0) (d 0) s : P).ofLp 0 = -s := by
        norm_num [c, d, AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply]
      rw [hx]
      change 2 < |-s - (2 : ℝ)|
      rw [abs_of_neg (by linarith)]
      linarith
  refine ⟨c, d, hc, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun p : P => p.ofLp 0) heq
    change (0 : ℝ) = -1 at h0
    norm_num at h0
  · intro i j hij p hp q hq
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change p ∈ segment ℝ (c 0) (d 0) at hp
      change q ∈ segment ℝ (c 1) (d 1) at hq
      rw [hd1, segment_same, Set.mem_singleton_iff] at hq
      subst q
      show 2 ≤ dist p (c 1) ∧ (_ → (p = c 0 ∧ c 1 = c 1) ∨ 2 < dist p (c 1))
      rcases hmove p hp with h | h
      · subst p
        exact ⟨hc.ge, fun _ => Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨h.le, fun _ => Or.inr h⟩
    · change p ∈ segment ℝ (c 1) (d 1) at hp
      change q ∈ segment ℝ (c 0) (d 0) at hq
      rw [hd1, segment_same, Set.mem_singleton_iff] at hp
      subst p
      show 2 ≤ dist (c 1) q ∧ (_ → (c 1 = c 1 ∧ q = c 0) ∨ 2 < dist (c 1) q)
      rw [dist_comm]
      rcases hmove q hq with h | h
      · subst q
        exact ⟨hc.ge, fun _ => Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨h.le, fun _ => Or.inr h⟩
    · exact (hij rfl).elim

/-- The boundary reading can see past a disc that blocks the centre segment,
even with strict separation between all starting centres. -/
theorem seesFatBoundary_strict :
    ∃ c : Config 3, StrictFatConfig c ∧ SeesFatBoundary c 0 1 ∧
      ∃ x ∈ openSegment ℝ (c 0) (c 1), x ∈ Metric.closedBall (c 2) 1 := by
  let c : Config 3 := ![!₂[0, 0], !₂[6, 0], !₂[3, 1 / 2]]
  let p : P := !₂[0, -1]
  let q : P := !₂[6, -1]
  let x : P := AffineMap.lineMap (c 0) (c 1) (1 / 2 : ℝ)
  refine ⟨c, ?_, ⟨p, ?_, q, ?_, ?_⟩, x, ?_, ?_⟩
  · intro i j hij
    refine lt_of_lt_of_le ?_ (coord_dist_le (c i) (c j) 0)
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [c]
  · rw [Metric.mem_sphere]
    have hs := dist_sq_coords p (c 0)
    change dist p (c 0) ^ 2 = (0 - 0 : ℝ) ^ 2 + (-1 - 0 : ℝ) ^ 2 at hs
    nlinarith [dist_nonneg (x := p) (y := c 0)]
  · rw [Metric.mem_sphere]
    have hs := dist_sq_coords q (c 1)
    change dist q (c 1) ^ 2 = (6 - 6 : ℝ) ^ 2 + (-1 - 0 : ℝ) ^ 2 at hs
    nlinarith [dist_nonneg (x := q) (y := c 1)]
  · intro l hli hlj
    have hl : l = 2 := by omega
    subst l
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hcoord : z.ofLp 1 = -1 := coord_eq_of_mem_segment hz.1 (by rfl)
    have hdist := coord_dist_le z (c 2) 1
    change |z.ofLp 1 - (1 / 2 : ℝ)| ≤ dist z (c 2) at hdist
    rw [hcoord] at hdist
    norm_num at hdist
    exact (not_le_of_gt (by linarith : 1 < dist z (c 2))) (Metric.mem_closedBall.mp hz.2)
  · rw [openSegment_eq_image_lineMap]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  · rw [Metric.mem_closedBall]
    have hs := dist_sq_coords x (c 2)
    have hx0 : x.ofLp 0 = 3 := by
      norm_num [x, c, AffineMap.lineMap_apply_module', PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply]
    have hx1 : x.ofLp 1 = 0 := coord_eq_of_mem_segment
      (show x ∈ segment ℝ (c 0) (c 1) by
        rw [segment_eq_image_lineMap]
        exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩) (by rfl)
    change dist x (c 2) ^ 2 = (x.ofLp 0 - 3) ^ 2 + (x.ofLp 1 - 1 / 2) ^ 2 at hs
    rw [hx0, hx1] at hs
    by_contra! hn
    nlinarith

end MobilityMatters.Assemble.Plane
