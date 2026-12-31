module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.InfiniteGridRr

@[expose] public section

/-!
# Infinite grid, round robin: two adjacent occupied nodes are ungatherable

Source: [Cicerone2025Gathering] Theorem 1 p.6 (two neighbouring occupied vertices of a vertex- and
edge-transitive graph; the square tessellation `G_S`, section 6.1 p.19, is one), section 3 p.4
(an occupancy is gatherable if one algorithm gathers all its placements). Subtask of #774 (row
`obligation_lb_Cicerone2025Gathering_infinite_grid_rr_0`, the indices `some S`).

| Source | Lean name | Status |
| --- | --- | --- |
| Theorem 1 p.6, on the grid | `grid_P2_question` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridP2

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Proof (hub task #1153): `grid_P2_question` is PROVED

The proof of Theorem 1 p.6, on the grid.  Let `S = {p, q}` with `p, q` adjacent, and let `V0` be
the view of a robot whose only other occupied node is the east neighbour of its frame.  In the
frame `fr (y − x)` (one of the 8 grid symmetries, sending east to `y − x`) a robot at `x` whose
only other occupied node is `y` sees exactly `V0` (`view_V0`), whatever the multiplicities
(no multiplicity detection, `cap .none`).
* If the rule does not answer `east` to `V0`, two single robots on `p` and `q` never meet: an
  adjacent robot never steps onto the other one (`no_onto`), and a robot farther away moves at
  most one edge (`pos2_apart`, placement `w2`).
* If it answers `east`, the placement `w3` (two robots on `p`, one on `q`) with the round-robin
  order `a, c, b` goes round six configurations, each with both nodes occupied (`orbV`,
  `exec3`): Lemma 2 forces the move, the hidden tower makes it loop.
Both placements are in the class `occClass_infinite_grid_rr (some {p, q})` (`w2_class`,
`w3_class`).  Readings: E4 (the adversary picks the frame), E6 (occupancy classes).  Axioms:
propext, Classical.choice, Quot.sound.
-/

/-- The four unit vectors of the grid. -/
def IsUnitV (f : ℤ × ℤ) : Prop := f = (1, 0) ∨ f = (-1, 0) ∨ f = (0, 1) ∨ f = (0, -1)

/-- A grid symmetry sending east `(1, 0)` to the unit vector `f`. -/
def fr (f : ℤ × ℤ) : Bool × Bool × Bool :=
  if f = (1, 0) then (false, false, false)
  else if f = (-1, 0) then (false, true, false)
  else if f = (0, 1) then (true, false, false)
  else (true, false, true)

/-- The symmetry `fr f` fixes the origin and sends east `(1, 0)` to `f`. For a unit vector `f`, `gsym (fr f) z = (0, 0)` exactly when `z = (0, 0)`, and `gsym (fr f) z = f` exactly when `z = (1, 0)`. -/
theorem fr_spec {f : ℤ × ℤ} (hf : IsUnitV f) (z : ℤ × ℤ) :
    (gsym (fr f) z = (0, 0) ↔ z = (0, 0)) ∧ (gsym (fr f) z = f ↔ z = (1, 0)) := by
  obtain ⟨a, b⟩ := z
  rcases hf with rfl | rfl | rfl | rfl <;>
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    simp [fr, gsym, Prod.ext_iff] at h ⊢ <;> omega

/-- The view of two occupied nodes, the other one east of the robot. -/
def V0 : (ℤ × ℤ) → ℕ := fun z => if z = (0, 0) ∨ z = (1, 0) then 1 else 0

/-- Manhattan distance `0` between `x` and `y` means `x = y`. -/
theorem man_zero {x y : ℤ × ℤ} (h : manhattan x y = 0) : x = y := by
  simp only [manhattan] at h
  exact Prod.ext (by omega) (by omega)

/-- If `x` and `y` are at Manhattan distance `1`, then the displacement `y - x` is one of the four unit vectors. -/
theorem unit_of_man {x y : ℤ × ℤ} (h : manhattan x y = 1) : IsUnitV (y - x) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [manhattan] at h
  unfold IsUnitV
  simp only [Prod.mk_sub_mk, Prod.mk.injEq]
  omega

/-- A move in the identity frame changes the node by at most one edge. -/
theorem man_delta (p : ℤ × ℤ) (m : GMove) :
    manhattan p (p + gsym (false, false, false) m.delta) ≤ 1 := by
  cases m <;>
    simp only [manhattan, gsym, GMove.delta, Bool.false_eq_true, ↓reduceIte, Prod.fst_add,
      Prod.snd_add] <;> omega

/-- A move whose displacement `m.delta` is `(1, 0)` is the east move `.east`. -/
theorem delta_east (m : GMove) (h : m.delta = (1, 0)) : m = .east := by
  cases m <;> simp [GMove.delta] at h ⊢

/-- What the view reports at a node when exactly the nodes `x, y` are occupied. -/
theorem occ_iff {k : ℕ} {c : Fin k → ℤ × ℤ} {x y : ℤ × ℤ} (h1 : ∀ j, c j = x ∨ c j = y)
    (hx : ∃ j, c j = x) (hy : ∃ j, c j = y) (z : ℤ × ℤ) :
    min (gcount c z) 1 = if z = x ∨ z = y then 1 else 0 := by
  unfold gcount
  split_ifs with hz
  · obtain ⟨j, hj⟩ : ∃ j, c j = z := by
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have : 0 < (Finset.univ.filter (fun i => c i = z)).card :=
      Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    omega
  · have : (Finset.univ.filter (fun i => c i = z)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      apply hz
      rw [← hi]
      exact h1 i
    omega

/-- **The canonical view**: a robot at `x` whose only other occupied node is the neighbour `y`
sees `V0` in the frame `fr (y − x)`. -/
theorem view_V0 {k : ℕ} {c : Fin k → ℤ × ℤ} {x y : ℤ × ℤ} (h1 : ∀ j, c j = x ∨ c j = y)
    (hx : ∃ j, c j = x) (hy : ∃ j, c j = y) (hf : IsUnitV (y - x)) :
    gview .none c x (fr (y - x)) = V0 := by
  funext z
  have e1 : x + gsym (fr (y - x)) z = x ↔ gsym (fr (y - x)) z = (0, 0) := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    omega
  have e2 : x + gsym (fr (y - x)) z = y ↔ gsym (fr (y - x)) z = y - x := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    omega
  obtain ⟨s0, s1⟩ := fr_spec hf z
  show min (gcount c (x + gsym (fr (y - x)) z)) 1 = V0 z
  rw [occ_iff h1 hx hy]
  unfold V0
  simp only [e1, e2, s0, s1]

/-- **Lemma 2 forces the move**: answering `east` to `V0`, the robot steps onto the other node. -/
theorem move_onto (u : GRule) (hu : u.move V0 = .east) {k : ℕ} {c : Fin k → ℤ × ℤ}
    {x y : ℤ × ℤ} (h1 : ∀ j, c j = x ∨ c j = y) (hx : ∃ j, c j = x) (hy : ∃ j, c j = y)
    (hf : IsUnitV (y - x)) : gdest .none u c x (fr (y - x)) = y := by
  unfold gdest
  rw [view_V0 h1 hx hy hf, hu]
  show x + gsym (fr (y - x)) (1, 0) = y
  rw [(fr_spec hf (1, 0)).2.mpr rfl]
  abel

/-- The frame of a robot at `x` whose other occupied node is `y`. -/
def frameOf (x y : ℤ × ℤ) : Bool × Bool × Bool :=
  if manhattan x y = 1 then fr (y - x) else (false, false, false)

/-- **The robot does not land on the other one** when the rule does not answer `east` to `V0`. -/
theorem no_onto (u : GRule) (hu : u.move V0 ≠ .east) {k : ℕ} {c : Fin k → ℤ × ℤ}
    {x y : ℤ × ℤ} (h1 : ∀ j, c j = x ∨ c j = y) (hx : ∃ j, c j = x) (hy : ∃ j, c j = y)
    (hne : x ≠ y) : gdest .none u c x (frameOf x y) ≠ y := by
  by_cases hm : manhattan x y = 1
  · have hfr : frameOf x y = fr (y - x) := by
      unfold frameOf
      exact ite_eq_left hm
    have hf := unit_of_man hm
    rw [hfr]
    unfold gdest
    rw [view_V0 h1 hx hy hf]
    intro h
    apply hu
    apply delta_east
    apply (fr_spec hf _).2.mp
    have h' := h
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h' ⊢
    omega
  · have hfr : frameOf x y = (false, false, false) := by
      unfold frameOf
      exact ite_eq_right hm
    rw [hfr]
    intro h
    have hs := man_delta x (u.move (gview .none c x (false, false, false)))
    have hs' : manhattan x y ≤ 1 := by
      rw [← h]
      exact hs
    have h0 : manhattan x y ≠ 0 := fun h0 => hne (man_zero h0)
    omega

/-! ### Two single robots -/

/-- The robot activated in round `t`, order `0, 1`. -/
def act2 (t : ℕ) : Fin 2 := ⟨t % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The other robot. -/
def oth2 (j : Fin 2) : Fin 2 := ⟨1 - j.val, by omega⟩

/-- The positions of the run of the rule `u` from `p, q`. -/
noncomputable def pos2 (u : GRule) (p q : ℤ × ℤ) : ℕ → Fin 2 → ℤ × ℤ
  | 0 => ![p, q]
  | t + 1 => Function.update (pos2 u p q t) (act2 t)
      (gdest .none u (pos2 u p q t) (pos2 u p q t (act2 t))
        (frameOf (pos2 u p q t (act2 t)) (pos2 u p q t (oth2 (act2 t)))))

/-- **The two robots stay apart** when the rule does not answer `east` to `V0`. -/
theorem pos2_apart (u : GRule) (hu : u.move V0 ≠ .east) {p q : ℤ × ℤ} (hne : p ≠ q) :
    ∀ t, pos2 u p q t 0 ≠ pos2 u p q t 1 := by
  intro t
  induction t with
  | zero => exact hne
  | succ t ih =>
    have hstep : pos2 u p q (t + 1) = Function.update (pos2 u p q t) (act2 t)
        (gdest .none u (pos2 u p q t) (pos2 u p q t (act2 t))
          (frameOf (pos2 u p q t (act2 t)) (pos2 u p q t (oth2 (act2 t))))) := rfl
    rw [hstep]
    generalize pos2 u p q t = c at ih ⊢
    have h1 : ∀ j : Fin 2, c j = c 0 ∨ c j = c 1 := by
      intro j
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have ha : act2 t = 0 := Fin.ext h
      rw [ha, Function.update_self, Function.update_of_ne (by decide)]
      exact no_onto u hu h1 ⟨0, rfl⟩ ⟨1, rfl⟩ ih
    · have ha : act2 t = 1 := Fin.ext h
      rw [ha, Function.update_self, Function.update_of_ne (by decide)]
      have h1' : ∀ j : Fin 2, c j = c 1 ∨ c j = c 0 := fun j => (h1 j).symm
      exact fun h' => no_onto u hu h1' ⟨1, rfl⟩ ⟨0, rfl⟩ (Ne.symm ih) h'.symm

open MobilityMatters.Schedule in
/-- The round-robin scheduler allows activating the single robot `act2 t` at round `t`: the schedule is sequential and round-robin, with period `2` and the identity permutation on `Fin 2`. -/
theorem sched2_ok : infiniteGridRrAxes.scheduler.allows infiniteGridRrAxes.order
    (fun t => ({act2 t} : Set (Fin 2))) := by
  show IsSequential _ ∧ RoundRobin _
  refine ⟨⟨fun t => ⟨act2 t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨2 * t + a.val, by omega, ?_⟩
    show a ∈ ({act2 (2 * t + a.val)} : Set (Fin 2))
    rw [Set.mem_singleton_iff]
    unfold act2; ext; simp; omega
  · show ({act2 t} : Set (Fin 2)) = {(1 : Equiv.Perm (Fin 2)) j}
    unfold act2; congr 1; ext; simp [hj]

/-- Two single robots on `p` and `q`. -/
def w2 (p q : ℤ × ℤ) : GInstance := ⟨2, by norm_num, ![p, q]⟩

/-- **The execution of a rule on `w2`.** -/
noncomputable def exec2 (u : GRule) (p q : ℤ × ℤ) : GExecution infiniteGridRrAxes (w2 p q) u where
  pos := pos2 u p q
  active := fun t => {act2 t}
  frame t j := frameOf (pos2 u p q t j) (pos2 u p q t (oth2 (show Fin 2 from j)))
  start := rfl
  step_active t j hj := by
    have hj' : j = act2 t := hj
    subst hj'
    show Function.update _ _ _ (act2 t) = _
    rw [Function.update_self]; rfl
  step_idle t j hj := by
    have hj' : j ≠ act2 t := hj
    exact Function.update_of_ne hj' _ _
  sched := sched2_ok

/-! ### The hidden tower -/

/-- The six configurations of the period: robots `a, b` on `p` and `c` on `q`, and so on. -/
def orbV (p q : ℤ × ℤ) : Fin 6 → Fin 3 → ℤ × ℤ :=
  ![![p, p, q], ![q, p, q], ![q, p, p], ![q, q, p], ![p, q, p], ![p, q, q]]

/-- The robot activated at the step `i` of the period (order `a, c, b`). -/
def actF : Fin 6 → Fin 3 := ![0, 2, 1, 0, 2, 1]

/-- The node of the active robot, and the other occupied node. -/
def ownT (p q : ℤ × ℤ) (i : Fin 6) : ℤ × ℤ := if i.val % 2 = 0 then p else q

/-- The other occupied node at step `i` of the hidden-tower period: `q` when `i.val` is even, and `p` otherwise — the opposite of `ownT p q i`. -/
def othT (p q : ℤ × ℤ) (i : Fin 6) : ℤ × ℤ := if i.val % 2 = 0 then q else p

/-- The step of the period at round `t`. -/
def it (t : ℕ) : Fin 6 := ⟨t % 6, Nat.mod_lt _ (by norm_num)⟩

/-- The step index advances by one: `it (t + 1) = it t + 1` in `Fin 6`, i.e. modulo `6`. -/
theorem it_succ (t : ℕ) : it (t + 1) = it t + 1 :=
  Fin.ext (by rw [Fin.val_add]; show (t + 1) % 6 = (t % 6 + 1) % 6; omega)

/-- At step `i` of the period, the active robot `actF i` is at its own node `ownT p q i`. -/
theorem T1 (p q : ℤ × ℤ) : ∀ i, orbV p q i (actF i) = ownT p q i := by
  intro i; fin_cases i <;> rfl

/-- After the step from `i` to `i + 1`, the robot that was active at `i` is at the other node `othT p q i`. -/
theorem T2 (p q : ℤ × ℤ) : ∀ i, orbV p q (i + 1) (actF i) = othT p q i := by
  intro i; fin_cases i <;> rfl

/-- Robots other than the active robot `actF i` do not move from step `i` to step `i + 1`. -/
theorem T3 (p q : ℤ × ℤ) : ∀ (i : Fin 6) (j : Fin 3), j ≠ actF i →
    orbV p q (i + 1) j = orbV p q i j := by
  intro i j hj
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hj

/-- At step `i`, every robot `j` is at one of the two occupied nodes, `ownT p q i` or `othT p q i`. -/
theorem h1T (p q : ℤ × ℤ) (i : Fin 6) (j : Fin 3) :
    orbV p q i j = ownT p q i ∨ orbV p q i j = othT p q i := by
  fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- At step `i`, some robot is at the other occupied node `othT p q i`. -/
theorem hyT (p q : ℤ × ℤ) (i : Fin 6) : ∃ j, orbV p q i j = othT p q i := by
  fin_cases i <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

theorem pT (p q : ℤ × ℤ) (i : Fin 6) : ∃ j, orbV p q i j = p := by
  fin_cases i <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

theorem qT (p q : ℤ × ℤ) (i : Fin 6) : ∃ j, orbV p q i j = q := by
  fin_cases i <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

theorem unitT {p q : ℤ × ℤ} (he : IsUnitV (q - p)) (hn : IsUnitV (p - q)) (i : Fin 6) :
    IsUnitV (othT p q i - ownT p q i) := by
  fin_cases i <;> first | exact he | exact hn

theorem actF_swap : ∀ i : Fin 6,
    actF i = Equiv.swap (1 : Fin 3) 2 ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩ := by
  intro i; fin_cases i <;> rfl

open MobilityMatters.Schedule in
theorem sched3_ok : infiniteGridRrAxes.scheduler.allows infiniteGridRrAxes.order
    (fun t => ({actF (it t)} : Set (Fin 3))) := by
  show IsSequential _ ∧ RoundRobin _
  refine ⟨⟨fun t => ⟨actF (it t), rfl⟩, fun a t => ?_⟩, ⟨Equiv.swap 1 2, fun t j hj => ?_⟩⟩
  · fin_cases a
    · refine ⟨6 * t, by omega, ?_⟩
      have h : it (6 * t) = 0 := Fin.ext (by show 6 * t % 6 = 0; omega)
      show _ ∈ ({actF (it (6 * t))} : Set (Fin 3))
      rw [h]
      exact Set.mem_singleton_iff.mpr rfl
    · refine ⟨6 * t + 2, by omega, ?_⟩
      have h : it (6 * t + 2) = 2 := Fin.ext (by show (6 * t + 2) % 6 = 2; omega)
      show _ ∈ ({actF (it (6 * t + 2))} : Set (Fin 3))
      rw [h]
      exact Set.mem_singleton_iff.mpr rfl
    · refine ⟨6 * t + 1, by omega, ?_⟩
      have h : it (6 * t + 1) = 1 := Fin.ext (by show (6 * t + 1) % 6 = 1; omega)
      show _ ∈ ({actF (it (6 * t + 1))} : Set (Fin 3))
      rw [h]
      exact Set.mem_singleton_iff.mpr rfl
  · show ({actF (it t)} : Set (Fin 3)) = {Equiv.swap (1 : Fin 3) 2 j}
    rw [actF_swap]
    exact congrArg (fun x => ({Equiv.swap (1 : Fin 3) 2 x} : Set (Fin 3)))
      (Fin.ext (by show t % 6 % 3 = j.val; omega))

/-- The hidden tower: robots `a, b` on `p`, robot `c` on `q`. -/
def w3 (p q : ℤ × ℤ) : GInstance := ⟨3, by norm_num, ![p, p, q]⟩

/-- **The execution of a rule answering `east` to `V0`, on `w3`**: it goes round `orbV`. -/
noncomputable def exec3 (u : GRule) (p q : ℤ × ℤ) (hu : u.move V0 = .east)
    (he : IsUnitV (q - p)) (hn : IsUnitV (p - q)) : GExecution infiniteGridRrAxes (w3 p q) u where
  pos t := orbV p q (it t)
  active t := {actF (it t)}
  frame t _ := fr (othT p q (it t) - ownT p q (it t))
  start := rfl
  step_active t j hj := by
    have hj' : j = actF (it t) := hj
    subst hj'
    show orbV p q (it (t + 1)) (actF (it t)) = gdest infiniteGridRrAxes.multiplicity u
      (orbV p q (it t)) (orbV p q (it t) (actF (it t))) (fr (othT p q (it t) - ownT p q (it t)))
    rw [it_succ]
    generalize it t = i
    rw [T2, T1]
    exact (move_onto u hu (h1T p q i) ⟨actF i, T1 p q i⟩ (hyT p q i) (unitT he hn i)).symm
  step_idle t j hj := by
    have hj' : j ≠ actF (it t) := hj
    show orbV p q (it (t + 1)) j = orbV p q (it t) j
    rw [it_succ]
    exact T3 p q _ _ hj'
  sched := sched3_ok

/-! ### The class -/

theorem w2_occ (p q : ℤ × ℤ) : occupied (![p, q] : Fin 2 → ℤ × ℤ) = {p, q} := by
  ext x
  simp only [occupied, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem w3_occ (p q : ℤ × ℤ) : occupied (![p, p, q] : Fin 3 → ℤ × ℤ) = {p, q} := by
  ext x
  simp only [occupied, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

theorem w2_class {p q : ℤ × ℤ} (hpq : gridGraph.Adj p q) :
    Models.occClass_infinite_grid_rr (some {p, q}) (w2 p q) :=
  ⟨w2_occ p q, p, q, hpq, rfl⟩

theorem w3_class {p q : ℤ × ℤ} (hpq : gridGraph.Adj p q) :
    Models.occClass_infinite_grid_rr (some {p, q}) (w3 p q) :=
  ⟨w3_occ p q, p, q, hpq, rfl⟩

/-- **[Cicerone2025Gathering] Theorem 1 on the grid**: for an occupancy `S` of two adjacent nodes,
no rule gathers every placement of `S` (any team, towers allowed) under round robin without
multiplicity detection.  An `S` that is not a `P2` gives an empty class (inhabitation guard of
`MeetsOn`). -/
theorem grid_P2_question (S : Finset (ℤ × ℤ)) :
    QuestionOnT Models.model_infinite_grid_rr (Models.occClass_infinite_grid_rr (some S))
      Bound.finite Bound.finite Bound.finite Bound.finite := by
  rintro ⟨u, C, ⟨w0, -, hw0⟩, -, -, -, hall⟩
  obtain ⟨-, p, q, hpq, rfl⟩ := hw0
  have hpq' : manhattan p q = 1 := hpq
  have hqp : manhattan q p = 1 := by
    simp only [manhattan] at hpq' ⊢
    omega
  have hne : p ≠ q := by
    intro h
    rw [h] at hpq'
    simp [manhattan] at hpq'
  by_cases hu : u.move V0 = .east
  · have hs := hall (w3 p q) ⟨⟨trivial, trivial⟩, w3_class hpq⟩
    refine not_gathers_of_forall (fun t hg => ?_)
      (hs.2 (exec3 u p q hu (unit_of_man hpq') (unit_of_man hqp)))
    obtain ⟨a, ha⟩ := pT p q (it t)
    obtain ⟨b, hb⟩ := qT p q (it t)
    exact hne (ha.symm.trans ((hg a b).trans hb))
  · have hs := hall (w2 p q) ⟨⟨trivial, trivial⟩, w2_class hpq⟩
    exact not_gathers_of_forall (fun t hg => pos2_apart u hu hne t (hg 0 1)) (hs.2 (exec2 u p q))

end MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridP2
