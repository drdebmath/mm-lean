module

public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InftriFsyncVisit
public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InftriFsyncVisitPhi2
public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InftriObliviousFsyncVisitPhi2
public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InfhexFsyncVisit
public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InfhexFsyncVisitPhi2
public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InfhexObliviousFsyncVisitPhi3
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Four robots do not explore the infinite triangular or hexagonal grid

Rows of [Babicky2026Infinite], Theorem 1 (p. 7; Appendix A, pp. 14-15, after [Bramas2021Infinite],
Theorem 3), in the model `Assemble/LuminousInfGrid.lean`: FSYNC, luminous opaque robots, no compass
and no chirality.  One theorem, `four_robots_fail`, holds for both grids, every visibility radius
and every number of colours; the six rows are instances.

| Source | Lean name | Status |
|---|---|---|
| [Babicky2026Infinite] Thm 1, p. 7, any visibility, any colours | `four_robots_fail` | PROVED |
| the same, triangular grid, visibility 1 | `lb_inftri_fsync_visit` | PROVED |
| the same, triangular grid, visibility 2 | `lb_inftri_fsync_visit_phi2` | PROVED |
| the same, triangular grid, visibility 2, one colour | `lb_inftri_oblivious_fsync_visit_phi2` | PROVED |
| the same, hexagonal grid, visibility 1 | `lb_infhex_fsync_visit` | PROVED |
| the same, hexagonal grid, visibility 2 | `lb_infhex_fsync_visit_phi2` | PROVED |
| the same, hexagonal grid, visibility 3, one colour | `lb_infhex_oblivious_fsync_visit_phi3` | PROVED |
| [Babicky2026Infinite] Thm 1, infinite square grid | - | NOT STATED (not in the model) |

## The proof

* **Adversary** (`frame`).  A robot that sees nobody is sent back and forth along one edge.  The
  edge depends only on the class of its node modulo 6 (`cellOf`), so that the adversary needs no
  memory; the paper anchors the robot to the first edge it uses.  Every other robot gets some
  admissible frame, chosen from its node class and its view.
* **Local periodic systems** (`Sys`).  Against this adversary the robots form a deterministic system
  that commutes with the translations by multiples of 6, in which a robot depends only on the robots
  within distance `Φ`.  The rest of the proof is about such systems.
* **Confinement** (`Conf`, `conf_le_four`).  At most four robots visit only nodes of a half-plane.
  If the diameter does not tend to infinity, the run is periodic up to a translation (`recur`).
  Three robots alone are periodic, or one stays and a pair travels away (`three_dich`).  With
  four robots a pair travels between two far robots; each journey (`Leg`) ends in the same way when
  the distance is changed by a multiple of the travel vector (`Leg.det_int`), all travel vectors are
  parallel (`parallel`), so two journeys start alike and the ends move by two fixed vectors
  (`conf_of_legs`).

## Declared deviations

* The paper concludes that the visited nodes lie in a strip.  The two ends may move in different
  directions, and then the pair sweeps a wedge.  The proof here uses a half-plane instead.
* The model's readings are those of `Assemble/LuminousInfGrid.lean`: on the hexagonal grid a frame is
  admissible if it maps the neighbours of the node to the neighbours of the origin, and the variants
  without a `phi` in their name have visibility 1.
* The absence of dangerous configurations is used only to keep the robots on distinct nodes.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Rows.InfiniteGridLower

open MobilityMatters.Assemble.LuminousInfGrid

/-! ## Vectors of the lattice -/

/-- The sup norm of a lattice vector. -/
def nm (p : Node) : ℤ := max |p.1| |p.2|

theorem nm_le {p : Node} {c : ℤ} :
    nm p ≤ c ↔ -c ≤ p.1 ∧ p.1 ≤ c ∧ -c ≤ p.2 ∧ p.2 ≤ c := by
  simp only [nm, max_le_iff, abs_le, and_assoc]

theorem nm_nonneg (p : Node) : 0 ≤ nm p := le_max_of_le_left (abs_nonneg _)

theorem nm_sub_comm (p q : Node) : nm (p - q) = nm (q - p) := by
  simp only [nm, Prod.fst_sub, Prod.snd_sub, abs_sub_comm]

theorem nm_self (p : Node) : nm (p - p) = 0 := by simp [nm]

theorem nm_smul (c : ℤ) (p : Node) : nm (c • p) = |c| * nm p := by
  simp only [nm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
  exact (mul_max_of_nonneg _ _ (abs_nonneg c)).symm

theorem one_le_nm {p : Node} (h : p ≠ 0) : 1 ≤ nm p := by
  by_contra hc
  have h0 : nm p ≤ 0 := by omega
  rw [nm_le] at h0
  exact h (Prod.ext (by simp; omega) (by simp; omega))

/-- The translations by multiples of six in both coordinates. -/
def InL (w : Node) : Prop := 6 ∣ w.1 ∧ 6 ∣ w.2

theorem InL.zero : InL 0 := ⟨dvd_zero _, dvd_zero _⟩
theorem InL.add {v w : Node} (h : InL v) (h' : InL w) : InL (v + w) :=
  ⟨dvd_add h.1 h'.1, dvd_add h.2 h'.2⟩
theorem InL.neg {v : Node} (h : InL v) : InL (-v) := ⟨(dvd_neg).2 h.1, (dvd_neg).2 h.2⟩
theorem InL.sub {v w : Node} (h : InL v) (h' : InL w) : InL (v - w) :=
  ⟨dvd_sub h.1 h'.1, dvd_sub h.2 h'.2⟩
theorem InL.smul {v : Node} (h : InL v) (c : ℤ) : InL (c • v) :=
  ⟨Dvd.dvd.mul_left h.1 c, Dvd.dvd.mul_left h.2 c⟩

/-- The translation of a robot's state (node and colour). -/
def sh {K : Type} (w : Node) (s : Node × K) : Node × K := (s.1 + w, s.2)

@[simp] theorem sh_fst {K : Type} (w : Node) (s : Node × K) : (sh w s).1 = s.1 + w := rfl
@[simp] theorem sh_snd {K : Type} (w : Node) (s : Node × K) : (sh w s).2 = s.2 := rfl
theorem sh_sh {K : Type} (v w : Node) (s : Node × K) : sh v (sh w s) = sh (w + v) s := by
  simp [sh, add_assoc]
theorem sh_zero {K : Type} (s : Node × K) : sh 0 s = s := by simp [sh]

/-- The linear functional with coefficients `α`, `β`. -/
def dt (α β : ℤ) (p : Node) : ℤ := α * p.1 + β * p.2

theorem dt_add (α β : ℤ) (p q : Node) : dt α β (p + q) = dt α β p + dt α β q := by
  simp only [dt, Prod.fst_add, Prod.snd_add]; ring
theorem dt_smul (α β c : ℤ) (p : Node) : dt α β (c • p) = c * dt α β p := by
  simp only [dt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem dt_bound (α β : ℤ) {p : Node} {c : ℤ} (h : nm p ≤ c) :
    -(c * (|α| + |β|)) ≤ dt α β p := by
  have h1 : |p.1| ≤ c := (le_max_left _ _).trans h
  have h2 : |p.2| ≤ c := (le_max_right _ _).trans h
  have h3 := neg_abs_le (α * p.1)
  have h4 := neg_abs_le (β * p.2)
  rw [abs_mul] at h3 h4
  have h5 := mul_le_mul_of_nonneg_left h1 (abs_nonneg α)
  have h6 := mul_le_mul_of_nonneg_left h2 (abs_nonneg β)
  unfold dt; nlinarith

/-- Two vectors lie in one closed half-plane. -/
theorem two_dir (v w : Node) : ∃ α β : ℤ, (α ≠ 0 ∨ β ≠ 0) ∧ 0 ≤ dt α β v ∧ 0 ≤ dt α β w := by
  by_cases hv : v = 0
  · by_cases hw : w = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hv, dt], by simp [hw, dt]⟩
    · refine ⟨-w.2, w.1, ?_, by simp [hv, dt], by simp only [dt]; linarith [mul_comm w.1 w.2]⟩
      by_contra hc
      push Not at hc
      exact hw (Prod.ext (by simpa using hc.2) (by simpa using hc.1))
  · have hne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv (Prod.ext hc.1 hc.2)
    rcases le_total 0 (-v.2 * w.1 + v.1 * w.2) with h | h
    · exact ⟨-v.2, v.1, by rcases hne with h | h <;> simp [h],
        by simp only [dt]; linarith [mul_comm v.1 v.2], h⟩
    · exact ⟨v.2, -v.1, by rcases hne with h | h <;> simp [h],
        by simp only [dt]; linarith [mul_comm v.1 v.2], by simp only [dt]; linarith⟩

/-- The cross product. -/
def cr (v w : Node) : ℤ := v.1 * w.2 - v.2 * w.1

theorem cr_bound {v w : Node} {a b : ℤ} (hv : nm v ≤ a) (hw : nm w ≤ b) :
    |cr v w| ≤ 2 * a * b := by
  have h1 : |v.1| ≤ a := (le_max_left _ _).trans hv
  have h2 : |v.2| ≤ a := (le_max_right _ _).trans hv
  have h3 : |w.1| ≤ b := (le_max_left _ _).trans hw
  have h4 : |w.2| ≤ b := (le_max_right _ _).trans hw
  have ha : 0 ≤ a := (abs_nonneg _).trans h1
  have e1 : |v.1 * w.2| ≤ a * b := by rw [abs_mul]; exact mul_le_mul h1 h4 (abs_nonneg _) ha
  have e2 : |v.2 * w.1| ≤ a * b := by rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) ha
  have := abs_sub (v.1 * w.2) (v.2 * w.1)
  unfold cr; linarith

theorem ne_zero_coord {v : Node} (hv : v ≠ 0) : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hv (Prod.ext hc.1 hc.2)

theorem cr_trans {u v w : Node} (hv : v ≠ 0) (h1 : cr u v = 0) (h2 : cr v w = 0) :
    cr u w = 0 := by
  unfold cr at *
  rcases ne_zero_coord hv with h | h
  · apply mul_left_cancel₀ h; linear_combination w.1 * h1 + u.1 * h2
  · apply mul_left_cancel₀ h; linear_combination w.2 * h1 + u.2 * h2

/-- A common multiple of finitely many parallel vectors. -/
theorem common_multiple (v₀ : Node) (h₀ : v₀ ≠ 0) (s : Set Node) (hs : s.Finite)
    (hp : ∀ v ∈ s, v ≠ 0 ∧ cr v₀ v = 0) :
    ∃ τ : Node, τ ≠ 0 ∧ InL τ ∧ cr τ v₀ = 0 ∧ ∀ v ∈ s, ∃ c : ℤ, τ = c • v := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨(6 : ℤ) • v₀, ?_, ⟨?_, ?_⟩, ?_, by simp⟩
    · exact smul_ne_zero (by norm_num) h₀
    · simp
    · simp
    · simp only [cr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  | @insert v s _ _ ih =>
    obtain ⟨τ, h1, h2, h3, h4⟩ := ih (fun x hx => hp x (Set.mem_insert_of_mem _ hx))
    obtain ⟨hv, hv'⟩ := hp v (Set.mem_insert _ _)
    have hc : cr τ v = 0 := cr_trans h₀ h3 hv'
    have key : ∃ a b : ℤ, b ≠ 0 ∧ b • τ = a • v := by
      unfold cr at hc
      rcases ne_zero_coord hv with h | h
      · refine ⟨τ.1, v.1, h, Prod.ext ?_ ?_⟩ <;>
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith [mul_comm v.1 τ.1, mul_comm v.1 τ.2]
      · refine ⟨τ.2, v.2, h, Prod.ext ?_ ?_⟩ <;>
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith [mul_comm v.2 τ.1, mul_comm v.2 τ.2]
    obtain ⟨a, b, hb, hab⟩ := key
    refine ⟨b • τ, smul_ne_zero hb h1, h2.smul b, ?_, ?_⟩
    · unfold cr at *; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination b * h3
    · rintro x (rfl | hx)
      · exact ⟨a, hab⟩
      · obtain ⟨c, hc⟩ := h4 x hx
        exact ⟨b * c, by rw [hc, mul_smul]⟩

/-! ## Local periodic systems -/

/-- A deterministic system of robots on the lattice: robot `i` of the group `G` in the configuration
`C` goes to `step G C i`, seeing only the robots of `G` within distance `R`.  The system commutes
with the translations `InL`, a robot moves by at most one, and a robot that sees nobody stays in its
cell. -/
structure Sys (ι K : Type) where
  R : ℤ
  R0 : 0 ≤ R
  step : Finset ι → (ι → Node × K) → ι → Node × K
  cell : Node → Node
  loc : ∀ G G' C C' i, C i = C' i →
    (∀ j ∈ G, nm ((C j).1 - (C i).1) ≤ R → j ∈ G' ∧ C j = C' j) →
    (∀ j ∈ G', nm ((C' j).1 - (C' i).1) ≤ R → j ∈ G ∧ C' j = C j) → step G C i = step G' C' i
  equi : ∀ G C w i, InL w → step G (fun j => sh w (C j)) i = sh w (step G C i)
  speed : ∀ G C i, nm ((step G C i).1 - (C i).1) ≤ 1
  cell_near : ∀ v, nm (cell v - v) ≤ 1
  lone : ∀ G C i, (∀ j ∈ G, j ≠ i → R < nm ((C j).1 - (C i).1)) →
    cell (step G C i).1 = cell (C i).1

section Systems

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Finite K]

/-- The run of the group `G` alone. -/
def Sys.run (S : Sys ι K) (G : Finset ι) (C : ι → Node × K) : ℕ → ι → Node × K
  | 0 => C
  | n + 1 => S.step G (S.run G C n)

/-- The robots of `G` are pairwise within distance `D`. -/
def Bdd (G : Finset ι) (D : ℤ) (C : ι → Node × K) : Prop :=
  ∀ i ∈ G, ∀ j ∈ G, nm ((C i).1 - (C j).1) ≤ D

/-- From time `n` on the group `G` repeats itself every `p` rounds, translated by `v`. -/
def Per (S : Sys ι K) (G : Finset ι) (C : ι → Node × K) (n p : ℕ) (v : Node) : Prop :=
  0 < p ∧ InL v ∧ ∀ m, n ≤ m → ∀ i ∈ G, S.run G C (m + p) i = sh v (S.run G C m i)

variable (S : Sys ι K)

theorem run_add (G : Finset ι) (C : ι → Node × K) (m n : ℕ) :
    S.run G C (m + n) = S.run G (S.run G C m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc]; simp only [Sys.run, ih]

theorem run_sh {G : Finset ι} {C C' : ι → Node × K} {w : Node} (hw : InL w)
    (h : ∀ i ∈ G, C' i = sh w (C i)) (n : ℕ) :
    ∀ i ∈ G, S.run G C' n i = sh w (S.run G C n i) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i hi
    simp only [Sys.run]
    rw [← S.equi _ _ _ _ hw]
    exact S.loc _ _ _ _ _ (ih i hi) (fun j hj _ => ⟨hj, ih j hj⟩) (fun j hj _ => ⟨hj, (ih j hj).symm⟩)

/-- One step of a separated group does not depend on the others. -/
theorem step_sub {G H : Finset ι} (hGH : G ⊆ H) {Z Z' : ι → Node × K}
    (h : ∀ i ∈ G, Z i = Z' i)
    (hs : ∀ i ∈ G, ∀ j ∈ H, j ∉ G → S.R < nm ((Z j).1 - (Z i).1)) :
    ∀ i ∈ G, S.step H Z i = S.step G Z' i := by
  intro i hi
  refine S.loc _ _ _ _ _ (h i hi) (fun j hj hn => ?_) (fun j hj _ => ⟨hGH hj, (h j hj).symm⟩)
  have hj' : j ∈ G := by
    by_contra hc
    exact absurd (hs i hi j hj hc) (not_lt.2 hn)
  exact ⟨hj', h j hj'⟩

theorem auto {G H : Finset ι} (hGH : G ⊆ H) {C : ι → Node × K} {h : ℕ}
    (hs : ∀ m < h, ∀ i ∈ G, ∀ j ∈ H, j ∉ G → S.R < nm ((S.run H C m j).1 - (S.run H C m i).1)) :
    ∀ m ≤ h, ∀ i ∈ G, S.run H C m i = S.run G C m i := by
  intro m
  induction m with
  | zero => intro _ i _; rfl
  | succ m ih =>
    intro hm
    exact step_sub S hGH (ih (by omega)) (hs m (by omega))

theorem speed_run (G : Finset ι) (C : ι → Node × K) (i : ι) (m n : ℕ) :
    nm ((S.run G C (m + n) i).1 - (S.run G C m i).1) ≤ n := by
  induction n with
  | zero => simp [nm]
  | succ n ih =>
    have h := S.speed G (S.run G C (m + n)) i
    rw [← add_assoc]
    simp only [Sys.run]
    simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
    push_cast
    omega

theorem per_of {G : Finset ι} {C : ι → Node × K} {n p : ℕ} {v : Node} (hp : 0 < p) (hv : InL v)
    (h : ∀ i ∈ G, S.run G C (n + p) i = sh v (S.run G C n i)) : Per S G C n p v := by
  refine ⟨hp, hv, fun m hm i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have e1 := run_add S G C (n + p) k
  have e2 := run_add S G C n k
  rw [show n + k + p = n + p + k by omega, e1, e2]
  exact run_sh S hv h k i hi

theorem per_iter {f : ℕ → Node × K} {n p : ℕ} {v : Node}
    (h : ∀ m, n ≤ m → f (m + p) = sh v (f m)) (m : ℕ) (hm : n ≤ m) (r : ℕ) :
    f (m + r * p) = sh ((r : ℤ) • v) (f m) := by
  induction r with
  | zero => simp [sh_zero]
  | succ r ih =>
    rw [show m + (r + 1) * p = m + r * p + p by ring, h _ (by omega), ih, sh_sh]
    congr 1; push_cast; rw [add_smul, one_smul]

theorem Per.transport {G : Finset ι} {C C' : ι → Node × K} {n p : ℕ} {v w : Node} (hw : InL w)
    (h : ∀ i ∈ G, C' i = sh w (C i)) (hP : Per S G C n p v) : Per S G C' n p v := by
  refine ⟨hP.1, hP.2.1, fun m hm i hi => ?_⟩
  rw [run_sh S hw h _ i hi, run_sh S hw h _ i hi, hP.2.2 m hm i hi, sh_sh, sh_sh, add_comm]

theorem Per.mul {G : Finset ι} {C : ι → Node × K} {n p : ℕ} {v : Node}
    (hP : Per S G C n p v) {n' : ℕ} (hn : n ≤ n') {k : ℕ} (hk : 0 < k) :
    Per S G C n' (k * p) ((k : ℤ) • v) :=
  ⟨Nat.mul_pos hk hP.1, hP.2.1.smul _, fun m hm i hi =>
    per_iter (f := fun m => S.run G C m i) (fun m hm => hP.2.2 m hm i hi) m (by omega) k⟩

/-- Normal form of a bounded group. -/
theorem nf_exists {G : Finset ι} {D : ℤ} (hD : 0 ≤ D) {C : ι → Node × K} (h : Bdd G D C) :
    ∃ w, InL w ∧ ∃ X : ι → Node × K, (∀ i, nm (X i).1 ≤ D + 6) ∧ ∀ i ∈ G, C i = sh w (X i) := by
  have key : ∃ w, InL w ∧ ∀ i ∈ G, nm ((C i).1 - w) ≤ D + 6 := by
    rcases G.eq_empty_or_nonempty with rfl | ⟨i₀, h₀⟩
    · exact ⟨0, InL.zero, by simp⟩
    · refine ⟨(6 * ((C i₀).1.1 / 6), 6 * ((C i₀).1.2 / 6)), ⟨by simp, by simp⟩, fun i hi => ?_⟩
      have := h i hi i₀ h₀
      simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
      omega
  obtain ⟨w, hw, hb⟩ := key
  refine ⟨w, hw, fun i => if i ∈ G then sh (-w) (C i) else (0, (C i).2), fun i => ?_, fun i hi => ?_⟩
  · by_cases hi : i ∈ G
    · simpa [hi, sub_eq_add_neg] using hb i hi
    · simp only [hi, ite_false]; rw [nm_le]; simp; omega
  · simp [hi, sh_sh, sh_zero]

theorem box_finite (E : ℤ) : {X : ι → Node × K | ∀ i, nm (X i).1 ≤ E}.Finite := by
  have h1 : ({p : Node | nm p ≤ E} ×ˢ (Set.univ : Set K)).Finite := by
    refine Set.Finite.prod ?_ Set.finite_univ
    refine ((Set.finite_Icc (-E) E).prod (Set.finite_Icc (-E) E)).subset ?_
    intro p hp
    have := nm_le.1 (show nm p ≤ E from hp)
    exact ⟨⟨this.1, this.2.1⟩, this.2.2.1, this.2.2.2⟩
  refine (Set.Finite.pi' (fun _ : ι => h1)).subset ?_
  intro X hX i
  exact ⟨hX i, Set.mem_univ _⟩

/-- A group that is infinitely often bounded repeats itself up to a translation. -/
theorem recur {G : Finset ι} {C : ι → Node × K} {D : ℤ} (hD : 0 ≤ D)
    (h : ∀ n₀, ∃ n, n₀ ≤ n ∧ Bdd G D (S.run G C n)) : ∃ n p v, Per S G C n p v := by
  have hinf : {n | Bdd G D (S.run G C n)}.Infinite := by
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨b, hb⟩
    obtain ⟨n, h1, h2⟩ := h (b + 1)
    have := hb h2
    omega
  have : Infinite {n | Bdd G D (S.run G C n)} := hinf.to_subtype
  choose w hw X hX hC using fun n : {n | Bdd G D (S.run G C n)} => nf_exists hD n.2
  have hfin : Finite {X : ι → Node × K | ∀ i, nm (X i).1 ≤ D + 6} := (box_finite _).to_subtype
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : {n | Bdd G D (S.run G C n)} =>
      (⟨X n, hX n⟩ : {X : ι → Node × K | ∀ i, nm (X i).1 ≤ D + 6}))
  have he : X a = X b := congrArg Subtype.val he
  have main : ∀ a b : {n | Bdd G D (S.run G C n)}, a.1 < b.1 → X a = X b →
      ∃ n p v, Per S G C n p v := by
    intro a b hlt he
    refine ⟨a.1, b.1 - a.1, w b - w a, per_of S (by omega) ((hw b).sub (hw a)) fun i hi => ?_⟩
    rw [show a.1 + (b.1 - a.1) = b.1 by omega, hC b i hi, hC a i hi, he, sh_sh]
    congr 1; abel
  rcases lt_or_gt_of_ne (fun h => hab (Subtype.ext h) : a.1 ≠ b.1) with h | h
  · exact main a b h he
  · exact main b a h he.symm

/-- Two robots: the distance of the cells stays bounded. -/
theorem pair_inv {G : Finset ι} (hG : G.card ≤ 2) {E : ℤ} (hE : S.R + 4 ≤ E) {C : ι → Node × K}
    (h : ∀ i ∈ G, ∀ j ∈ G, nm (S.cell (C i).1 - S.cell (C j).1) ≤ E) (n : ℕ) :
    ∀ i ∈ G, ∀ j ∈ G, nm (S.cell (S.run G C n i).1 - S.cell (S.run G C n j).1) ≤ E := by
  have hR := S.R0
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i hi j hj
    by_cases hij : i = j
    · subst hij; rw [nm_self]; omega
    by_cases hd : nm ((S.run G C n i).1 - (S.run G C n j).1) ≤ S.R
    · have h1 := S.speed G (S.run G C n) i
      have h2 := S.speed G (S.run G C n) j
      have h3 := S.cell_near (S.step G (S.run G C n) i).1
      have h4 := S.cell_near (S.step G (S.run G C n) j).1
      simp only [Sys.run]
      simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
      omega
    · push Not at hd
      have hthree : ∀ k ∈ G, k = i ∨ k = j := by
        intro k hk
        by_contra hc
        push Not at hc
        have : ({k, i, j} : Finset ι).card = 3 := Finset.card_eq_three.2 ⟨k, i, j, hc.1, hc.2, hij, rfl⟩
        have h2 : ({k, i, j} : Finset ι) ⊆ G := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have := Finset.card_le_card h2
        omega
      have e1 : S.cell (S.step G (S.run G C n) i).1 = S.cell (S.run G C n i).1 :=
        S.lone _ _ _ fun k hk hki => by
          rcases hthree k hk with rfl | rfl
          · exact absurd rfl hki
          · rwa [nm_sub_comm]
      have e2 : S.cell (S.step G (S.run G C n) j).1 = S.cell (S.run G C n j).1 :=
        S.lone _ _ _ fun k hk hki => by
          rcases hthree k hk with rfl | rfl
          · exact hd
          · exact absurd rfl hki
      simp only [Sys.run]
      rw [e1, e2]; exact ih i hi j hj

theorem pair_bdd {G : Finset ι} (hG : G.card ≤ 2) {E : ℤ} (hE : S.R + 4 ≤ E) {C : ι → Node × K}
    (h : ∀ i ∈ G, ∀ j ∈ G, nm (S.cell (C i).1 - S.cell (C j).1) ≤ E) (n : ℕ) :
    Bdd G (E + 2) (S.run G C n) := by
  intro i hi j hj
  have h1 := pair_inv S hG hE h n i hi j hj
  have h2 := S.cell_near (S.run G C n i).1
  have h3 := S.cell_near (S.run G C n j).1
  simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
  omega

theorem tight_bdd {G : Finset ι} (hG : G.card ≤ 2) {C : ι → Node × K}
    (h : Bdd G (S.R + 4) C) (n : ℕ) : Bdd G (S.R + 8) (S.run G C n) := by
  have := pair_bdd S hG (E := S.R + 6) (by omega) (C := C) (fun i hi j hj => by
    have h1 := h i hi j hj
    have h2 := S.cell_near (C i).1
    have h3 := S.cell_near (C j).1
    simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
    omega) n
  rwa [show S.R + 6 + 2 = S.R + 8 by ring] at this

theorem per_two {G : Finset ι} (hG : G.card ≤ 2) (C : ι → Node × K) : ∃ n p v, Per S G C n p v := by
  have hR := S.R0
  obtain ⟨E, hE⟩ := (Set.finite_range
    (fun x : ι × ι => nm (S.cell (C x.1).1 - S.cell (C x.2).1))).bddAbove
  have hb := pair_bdd S hG (E := max E (S.R + 4)) (le_max_right _ _) (C := C)
    (fun i _ j _ => (hE ⟨(i, j), rfl⟩).trans (le_max_left _ _))
  have : S.R + 4 ≤ max E (S.R + 4) := le_max_right _ _
  exact recur S (by omega) fun n₀ => ⟨n₀, le_rfl, hb n₀⟩

theorem lone_cell (C : ι → Node × K) (y : ι) (n : ℕ) :
    S.cell (S.run {y} C n y).1 = S.cell (C y).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    exact S.lone _ _ _ fun j hj hjy => absurd (Finset.mem_singleton.1 hj) hjy

theorem lone_near (C : ι → Node × K) (y : ι) (n : ℕ) :
    nm ((S.run {y} C n y).1 - (C y).1) ≤ 2 := by
  have h1 := S.cell_near (S.run {y} C n y).1
  have h2 := S.cell_near (C y).1
  rw [lone_cell] at h1
  simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
  omega

theorem lone_per (C : ι → Node × K) (y : ι) : ∃ P, 0 < P ∧ Per S {y} C P P 0 := by
  obtain ⟨n, p, v, h⟩ := per_two S (G := {y}) (by simp) C
  have h0 : v = 0 := by
    have h1 := per_iter (f := fun m => S.run {y} C m y)
      (fun m hm => h.2.2 m hm y (by simp)) n le_rfl 5
    have h2 := lone_near S C y (n + 5 * p)
    have h3 := lone_near S C y n
    have h4 := congrArg Prod.fst h1
    simp only [sh_fst] at h4
    rw [h4] at h2
    simp only [nm_le, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at *
    push_cast at *
    exact Prod.ext (by simp; omega) (by simp; omega)
  subst h0
  refine ⟨(n + 1) * p, Nat.mul_pos (by omega) h.1, ?_⟩
  have := h.mul S (n' := (n + 1) * p) (by nlinarith [h.1]) (k := n + 1) (by omega)
  simpa using this

/-- Uniform choice over a finite set. -/
theorem uniform {α : Type} {s : Set α} (hs : s.Finite) (φ : α → ℕ → Prop)
    (h : ∀ x ∈ s, ∃ P, 0 < P ∧ φ x P) (hm : ∀ x P k, 0 < k → φ x P → φ x (k * P)) :
    ∃ P, 0 < P ∧ ∀ x ∈ s, φ x P := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨P, hP, h1⟩ := ih fun x hx => h x (Set.mem_insert_of_mem _ hx)
    obtain ⟨Q, hQ, h2⟩ := h a (Set.mem_insert _ _)
    refine ⟨P * Q, Nat.mul_pos hP hQ, ?_⟩
    rintro x (rfl | hx)
    · exact hm _ _ _ hP h2
    · rw [mul_comm]; exact hm _ _ _ hQ (h1 x hx)

/-- One period for all single robots. -/
theorem lone_uniform : ∃ P, 0 < P ∧ ∀ (C : ι → Node × K) (y : ι), Per S {y} C P P 0 := by
  obtain ⟨P, hP, h⟩ := uniform
    ((box_finite (ι := ι) (K := K) (0 + 6)).prod (Set.finite_univ (α := ι)))
    (fun x P => 0 < P ∧ Per S {x.2} x.1 P P 0)
    (fun x _ => by obtain ⟨P, h, h'⟩ := lone_per S x.1 x.2; exact ⟨P, h, h, h'⟩)
    (fun x P k hk h => ⟨Nat.mul_pos hk h.1, by
      have := h.2.mul S (n' := k * P) (by nlinarith [h.1]) hk
      simpa using this⟩)
  refine ⟨P, hP, fun C y => ?_⟩
  obtain ⟨w, hw, X, hX, hC⟩ := nf_exists (G := {y}) le_rfl (C := C) (by
    intro i hi j hj
    rw [Finset.mem_singleton] at hi hj
    rw [hi, hj, nm_self])
  exact (h (X, y) ⟨hX, Set.mem_univ _⟩).2.transport S hw hC

/-- Robots far from each other never meet. -/
theorem static_per {G : Finset ι} {C : ι → Node × K}
    (h : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → S.R + 4 < nm ((C i).1 - (C j).1)) :
    ∃ n p v, Per S G C n p v := by
  have hR := S.R0
  have hc : ∀ n, ∀ i ∈ G, S.cell (S.run G C n i).1 = S.cell (C i).1 := by
    intro n
    induction n with
    | zero => intro i _; rfl
    | succ n ih =>
      intro i hi
      rw [← ih i hi]
      refine S.lone _ _ _ fun j hj hji => ?_
      have h1 := h j hj i hi hji
      have h2 := ih i hi
      have h3 := ih j hj
      have h4 := S.cell_near (S.run G C n i).1
      have h5 := S.cell_near (S.run G C n j).1
      have h6 := S.cell_near (C i).1
      have h7 := S.cell_near (C j).1
      rw [h2] at h4
      rw [h3] at h5
      by_contra hlt
      rw [not_lt] at hlt
      refine absurd h1 (not_lt.2 ?_)
      simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
      omega
  obtain ⟨E, hE⟩ := (Set.finite_range
    (fun x : ι × ι => nm (S.cell (C x.1).1 - S.cell (C x.2).1))).bddAbove
  refine recur S (D := max E 0 + 2) (by have := le_max_right E 0; omega) fun n₀ => ⟨n₀, le_rfl, ?_⟩
  intro i hi j hj
  have h1 : nm (S.cell (C i).1 - S.cell (C j).1) ≤ max E 0 :=
    (hE ⟨(i, j), rfl⟩).trans (le_max_left _ _)
  have h4 := S.cell_near (S.run G C n₀ i).1
  have h5 := S.cell_near (S.run G C n₀ j).1
  rw [hc n₀ i hi] at h4
  rw [hc n₀ j hj] at h5
  simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
  omega

/-- A tight pair is joined by a third robot, or it stays separated from the others for ever. -/
theorem split_or {P H : Finset ι} (hPH : P ⊆ H) (hP : P.card ≤ 2) {C : ι → Node × K}
    (ht : Bdd P (S.R + 4) C) :
    (∃ n, ∃ z ∈ H, z ∉ P ∧ Bdd (insert z P) (2 * S.R + 8) (S.run H C n)) ∨
      ∀ n, ∀ i ∈ P, ∀ j ∈ H, j ∉ P → S.R < nm ((S.run H C n j).1 - (S.run H C n i).1) := by
  have hR := S.R0
  by_cases h : ∀ n, ∀ i ∈ P, ∀ j ∈ H, j ∉ P →
      S.R < nm ((S.run H C n j).1 - (S.run H C n i).1)
  · exact Or.inr h
  · left
    classical
    have h' : ∃ n, ¬ ∀ i ∈ P, ∀ j ∈ H, j ∉ P →
      S.R < nm ((S.run H C n j).1 - (S.run H C n i).1) := by push Not at h ⊢; exact h
    have h1 := Nat.find_spec h'
    have h2 := fun m hm => not_not.1 (Nat.find_min h' (m := m) hm)
    set n := Nat.find h'
    push Not at h1
    obtain ⟨i, hi, z, hz, hzP, hle⟩ := h1
    have ha := auto S hPH h2 n le_rfl
    have hb := tight_bdd S hP ht n
    refine ⟨n, z, hz, hzP, ?_⟩
    have hbb : ∀ a ∈ P, ∀ b ∈ P, nm ((S.run H C n a).1 - (S.run H C n b).1) ≤ S.R + 8 := by
      intro a haP b hbP
      rw [ha a haP, ha b hbP]; exact hb a haP b hbP
    have hz1 : ∀ a ∈ P, nm ((S.run H C n z).1 - (S.run H C n a).1) ≤ 2 * S.R + 8 := by
      intro a haP
      have := hbb i hi a haP
      simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *; omega
    intro a haP b hbP
    rcases Finset.mem_insert.1 haP with ha' | ha' <;>
      rcases Finset.mem_insert.1 hbP with hb' | hb'
    · rw [ha', hb', nm_self]; omega
    · rw [ha']; exact hz1 b hb'
    · rw [hb', nm_sub_comm]; exact hz1 a ha'
    · have := hbb a ha' b hb'; omega

/-- A group of three splits for ever: robot `b` stays, the two others travel by `v` every `p`
rounds. -/
structure Esc (P₀ : ℕ) (G : Finset ι) (C : ι → Node × K) (b : ι) (n p : ℕ) (v : Node) : Prop where
  hb : b ∈ G
  hp : 0 < p
  hv : InL v
  hv0 : v ≠ 0
  dvd : P₀ ∣ p
  le : P₀ ≤ n
  perM : ∀ i ∈ G, i ≠ b → ∀ m, n ≤ m → S.run G C (m + p) i = sh v (S.run G C m i)
  perb : ∀ m, n ≤ m → S.run G C (m + p) b = S.run G C m b
  tight : ∀ m, n ≤ m → ∀ i ∈ G, i ≠ b → ∀ j ∈ G, j ≠ b →
    nm ((S.run G C m i).1 - (S.run G C m j).1) ≤ S.R + 8

theorem Per.later {G : Finset ι} {C : ι → Node × K} {s n p : ℕ} {v : Node}
    (h : Per S G (S.run G C s) n p v) : Per S G C (s + n) p v := by
  refine ⟨h.1, h.2.1, fun m hm i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show s + n + k + p = s + (n + k + p) by omega, show s + n + k = s + (n + k) by omega,
    run_add S G C s, run_add S G C s]
  exact h.2.2 _ (by omega) i hi

theorem three_dich {P₀ : ℕ} (hP₀ : 0 < P₀) (hP : ∀ (C : ι → Node × K) (y : ι), Per S {y} C P₀ P₀ 0)
    {G : Finset ι} (hG : G.card ≤ 3) (C : ι → Node × K) :
    (∃ n p v, Per S G C n p v) ∨ ∃ b n p v, Esc S P₀ G C b n p v := by
  have hR := S.R0
  by_cases hrec : ∀ n₀, ∃ n, n₀ ≤ n ∧ Bdd G (2 * S.R + 8) (S.run G C n)
  · exact Or.inl (recur S (by omega) hrec)
  push Not at hrec
  obtain ⟨s, hs⟩ := hrec
  set C₀ := S.run G C s with hC₀
  by_cases hst : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → S.R + 4 < nm ((C₀ i).1 - (C₀ j).1)
  · obtain ⟨n, p, v, h⟩ := static_per S hst
    exact Or.inl ⟨_, _, _, h.later S⟩
  push Not at hst
  obtain ⟨i, hi, j, hj, hij, hd⟩ := hst
  have hPG : ({i, j} : Finset ι) ⊆ G := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({i, j} : Finset ι).card = 2 := Finset.card_pair hij
  have ht : Bdd ({i, j} : Finset ι) (S.R + 4) C₀ := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [nm_self]; omega
    · exact hd
    · rw [nm_sub_comm]; exact hd
    · rw [nm_self]; omega
  rcases split_or S hPG hcard.le ht with ⟨n, z, hz, hzP, hb⟩ | hsep
  · exfalso
    have : insert z ({i, j} : Finset ι) = G := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hz hPG
      · rw [Finset.card_insert_of_notMem hzP, hcard]; exact hG
    rw [this, hC₀, ← run_add] at hb
    exact hs _ (by omega) hb
  have haP := fun m => auto S hPG (h := m) (fun k _ => hsep k) m le_rfl
  obtain ⟨n, p, v, hper⟩ := per_two S hcard.le C₀
  have hper' := hper.mul S (n' := n + P₀) (by omega) hP₀
  by_cases hQ : ∃ b ∈ G, b ∉ ({i, j} : Finset ι)
  swap
  · push Not at hQ
    have : ({i, j} : Finset ι) = G := Finset.Subset.antisymm hPG hQ
    rw [this] at hper
    exact Or.inl ⟨_, _, _, hper.later S⟩
  obtain ⟨b, hbG, hbP⟩ := hQ
  have huniq : ∀ x ∈ G, x ≠ b → x ∈ ({i, j} : Finset ι) := by
    have : insert b ({i, j} : Finset ι) = G := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hbG hPG
      · rw [Finset.card_insert_of_notMem hbP, hcard]; exact hG
    intro x hx hxb
    rw [← this] at hx
    exact (Finset.mem_insert.1 hx).resolve_left hxb
  have hab := fun m => auto S (Finset.singleton_subset_iff.2 hbG) (C := C₀) (h := m)
    (fun k _ a ha x hx hxb => by
      rw [Finset.mem_singleton] at ha hxb
      subst ha
      rw [nm_sub_comm]
      exact hsep k x (huniq x hx hxb) _ hbG hbP) m le_rfl b (by simp)
  have hbper : ∀ m, n + P₀ ≤ m → S.run G C₀ (m + P₀ * p) b = S.run G C₀ m b := by
    intro m hm
    rw [hab, hab]
    have := ((hP C₀ b).mul S (n' := n + P₀) (by omega) hper.1).2.2 m hm b (by simp)
    rw [mul_comm P₀ p, this, smul_zero, sh_zero]
  have hMper : ∀ x ∈ G, x ≠ b → ∀ m, n + P₀ ≤ m →
      S.run G C₀ (m + P₀ * p) x = sh ((P₀ : ℤ) • v) (S.run G C₀ m x) := by
    intro x hx hxb m hm
    rw [haP _ x (huniq x hx hxb), haP _ x (huniq x hx hxb)]
    exact hper'.2.2 m hm x (huniq x hx hxb)
  by_cases hv : v = 0
  · left
    refine ⟨s + (n + P₀), P₀ * p, 0, Per.later S ⟨hper'.1, InL.zero, fun m hm x hx => ?_⟩⟩
    by_cases hxb : x = b
    · subst hxb; rw [← hC₀, hbper m hm, sh_zero]
    · rw [← hC₀, hMper x hx hxb m hm, hv, smul_zero]
  · right
    refine ⟨b, s + (n + P₀), P₀ * p, (P₀ : ℤ) • v, hbG, hper'.1, hper'.2.1,
      smul_ne_zero (by exact_mod_cast hP₀.ne') hv, Dvd.intro _ rfl, by omega, ?_, ?_, ?_⟩
    · intro x hx hxb m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show s + (n + P₀) + k + P₀ * p = s + (n + P₀ + k + P₀ * p) by omega,
        show s + (n + P₀) + k = s + (n + P₀ + k) by omega, run_add S G C s, run_add S G C s]
      exact hMper x hx hxb _ (by omega)
    · intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show s + (n + P₀) + k + P₀ * p = s + (n + P₀ + k + P₀ * p) by omega,
        show s + (n + P₀) + k = s + (n + P₀ + k) by omega, run_add S G C s, run_add S G C s]
      exact hbper _ (by omega)
    · intro m hm x hx hxb x' hx' hxb'
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show s + (n + P₀) + k = s + (n + P₀ + k) by omega, run_add S G C s, ← hC₀,
        haP _ x (huniq x hx hxb), haP _ x' (huniq x' hx' hxb')]
      exact tight_bdd S hcard.le ht _ x (huniq x hx hxb) x' (huniq x' hx' hxb')

theorem Esc.transport {P₀ : ℕ} {G : Finset ι} {C C' : ι → Node × K} {b : ι} {n p : ℕ} {v w : Node}
    (hw : InL w) (h : ∀ i ∈ G, C' i = sh w (C i)) (hE : Esc S P₀ G C b n p v) :
    Esc S P₀ G C' b n p v := by
  have hr := run_sh S hw h
  refine ⟨hE.hb, hE.hp, hE.hv, hE.hv0, hE.dvd, hE.le, ?_, ?_, ?_⟩
  · intro i hi hib m hm
    rw [hr _ i hi, hr _ i hi, hE.perM i hi hib m hm, sh_sh, sh_sh, add_comm]
  · intro m hm
    rw [hr _ b hE.hb, hr _ b hE.hb, hE.perb m hm]
  · intro m hm i hi hib j hj hjb
    rw [hr _ i hi, hr _ j hj]
    simpa using hE.tight m hm i hi hib j hj hjb

/-! ## Confinement -/

/-- All visited nodes lie in a half-plane. -/
def Conf (C : ι → Node × K) : Prop :=
  ∃ α β : ℤ, (α ≠ 0 ∨ β ≠ 0) ∧ ∃ c, ∀ n i, c ≤ dt α β (S.run Finset.univ C n i).1

theorem low_prefix (f : ℕ → ι → ℤ) (n₀ : ℕ) : ∃ c, ∀ n < n₀, ∀ i, c ≤ f n i := by
  obtain ⟨c, hc⟩ := (Set.finite_range (fun x : Fin n₀ × ι => f x.1 x.2)).bddBelow
  exact ⟨c, fun n hn i => hc ⟨(⟨n, hn⟩, i), rfl⟩⟩

theorem mono_low (f : ℕ → ℤ) (n p : ℕ) (hp : 0 < p) (h : ∀ m, n ≤ m → f m ≤ f (m + p)) :
    ∃ c, ∀ m, c ≤ f m := by
  obtain ⟨c, hc⟩ := low_prefix (ι := Unit) (fun n _ => f n) (n + p)
  refine ⟨c, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < n + p
    · exact hc m hm ()
    · have := h (m - p) (by omega)
      rw [show m - p + p = m by omega] at this
      exact (ih (m - p) (by omega)).trans this

theorem conf_later {C : ι → Node × K} (s : ℕ) (h : Conf S (S.run Finset.univ C s)) : Conf S C := by
  obtain ⟨α, β, h0, c, hc⟩ := h
  obtain ⟨c', hc'⟩ := low_prefix (fun n i => dt α β (S.run Finset.univ C n i).1) s
  refine ⟨α, β, h0, min c c', fun n i => ?_⟩
  by_cases hn : n < s
  · exact (min_le_right _ _).trans (hc' n hn i)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
    rw [run_add]
    exact (min_le_left _ _).trans (hc k i)

/-- Robots with at most two directions of travel are confined. -/
theorem conf_dirs {C : ι → Node × K} (v w : Node)
    (h : ∀ i, ∃ n p, 0 < p ∧ ∃ e, (e = v ∨ e = w) ∧
      ∀ m, n ≤ m → S.run Finset.univ C (m + p) i = sh e (S.run Finset.univ C m i)) : Conf S C := by
  obtain ⟨α, β, h0, hv, hw⟩ := two_dir v w
  have h1 : ∀ i, ∃ c, ∀ m, c ≤ dt α β (S.run Finset.univ C m i).1 := by
    intro i
    obtain ⟨n, p, hp, e, he, hm⟩ := h i
    refine mono_low _ n p hp fun m hnm => ?_
    rw [hm m hnm, sh_fst, dt_add]
    rcases he with rfl | rfl <;> omega
  choose c hc using h1
  obtain ⟨c', hc'⟩ := (Set.finite_range c).bddBelow
  exact ⟨α, β, h0, c', fun n i => (hc' ⟨i, rfl⟩).trans (hc i n)⟩

/-! ## One journey of the pair -/

/-- The number of whole periods before time `m`. -/
def rho (n p m : ℕ) : ℕ := (m - n) / p

theorem split_time (n p m : ℕ) (hp : 0 < p) :
    ∃ m₀, m = m₀ + rho n p m * p ∧ m₀ < n + p ∧ (rho n p m = 0 ∨ n ≤ m₀) := by
  unfold rho
  have h1 := Nat.div_add_mod (m - n) p
  have h2 := Nat.mod_lt (m - n) hp
  rw [mul_comm] at h1
  by_cases hm : m < n
  · refine ⟨m, ?_, by omega, Or.inl ?_⟩ <;> simp [Nat.sub_eq_zero_of_le hm.le]
  · exact ⟨n + (m - n) % p, by omega, by omega, Or.inr (by omega)⟩

theorem rho_mono (n p : ℕ) {m m' : ℕ} (h : m ≤ m') : rho n p m ≤ rho n p m' :=
  Nat.div_le_div_right (by omega)

theorem track {G : Finset ι} {C : ι → Node × K} {n p N : ℕ} {v : Node} (hn : n ≤ N) (hpN : p ≤ N)
    (hp : 0 < p) (i : ι) (h : ∀ m, n ≤ m → S.run G C (m + p) i = sh v (S.run G C m i)) (m : ℕ) :
    nm ((S.run G C m i).1 - (C i).1 - (rho n p m : ℤ) • v) ≤ 2 * N := by
  obtain ⟨m₀, h1, h2, h3⟩ := split_time n p m hp
  have h4 : S.run G C m i = sh ((rho n p m : ℤ) • v) (S.run G C m₀ i) := by
    rcases h3 with h3 | h3
    · rw [h3] at h1 ⊢
      simp only [zero_mul, add_zero] at h1
      simp [h1, sh_zero]
    · have := per_iter (f := fun m => S.run G C m i) h m₀ h3 (rho n p m)
      simp only [← h1] at this
      exact this
  have h5 := speed_run S G C i 0 m₀
  rw [zero_add] at h5
  rw [h4, sh_fst, show ∀ a b c : Node, a + c - b - c = a - b from fun a b c => by abel]
  exact h5.trans (by omega)

theorem glue {C : ι → Node × K} {y : ι} {h : ℕ}
    (hs : ∀ m < h, ∀ i, i ≠ y →
      S.R < nm ((S.run (Finset.univ.erase y) C m i).1 - (S.run {y} C m y).1)) :
    ∀ m ≤ h, (∀ i, i ≠ y → S.run Finset.univ C m i = S.run (Finset.univ.erase y) C m i) ∧
      S.run Finset.univ C m y = S.run {y} C m y := by
  intro m
  induction m with
  | zero => intro _; exact ⟨fun _ _ => rfl, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨h1, h2⟩ := ih (by omega)
    constructor
    · intro i hi
      refine step_sub S (Finset.erase_subset y _) (fun a ha => h1 a (Finset.ne_of_mem_erase ha))
        (fun a ha j _ hj => ?_) i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
      have hjy : j = y := by
        by_contra hc; exact hj (Finset.mem_erase.2 ⟨hc, Finset.mem_univ _⟩)
      rw [hjy, h2, h1 a (Finset.ne_of_mem_erase ha), nm_sub_comm]
      exact hs m (by omega) a (Finset.ne_of_mem_erase ha)
    · refine step_sub S (Finset.subset_univ {y}) (fun a ha => ?_) (fun a ha j _ hj => ?_) y
        (Finset.mem_singleton_self y)
      · rw [Finset.mem_singleton.1 ha, h2]
      · have hjy : j ≠ y := fun hc => hj (Finset.mem_singleton.2 hc)
        rw [Finset.mem_singleton.1 ha, h2, h1 j hjy]
        exact hs m (by omega) j hjy

/-- One journey: robot `y` is far from the three others, these split into the robot `b`, which
stays, and a pair, which reaches `y` for the first time after `h` rounds. -/
structure Leg (P₀ N : ℕ) (F : ℤ) (C : ι → Node × K) (y b : ι) (n p : ℕ) (v : Node) (h : ℕ) :
    Prop where
  esc : Esc S P₀ (Finset.univ.erase y) C b n p v
  hn : n ≤ N
  hpN : p ≤ N
  hvN : nm v ≤ N
  far : ∀ i, i ≠ y → F < nm ((C i).1 - (C y).1)
  bdd : Bdd (Finset.univ.erase y) (2 * S.R + 8) C
  nohit : ∀ m < h, ∀ i, i ≠ y →
    S.R < nm ((S.run (Finset.univ.erase y) C m i).1 - (S.run {y} C m y).1)
  hit : ∃ i, i ≠ y ∧ nm ((S.run (Finset.univ.erase y) C h i).1 - (S.run {y} C h y).1) ≤ S.R

theorem me {y i : ι} (h : i ≠ y) : i ∈ Finset.univ.erase y :=
  Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩

namespace Leg

variable {S} {P₀ N : ℕ} {F : ℤ} {C : ι → Node × K} {y b : ι} {n p : ℕ} {v : Node} {h : ℕ}

theorem b_ne (L : Leg S P₀ N F C y b n p v h) : b ≠ y := Finset.ne_of_mem_erase L.esc.hb

theorem h_ge (L : Leg S P₀ N F C y b n p v h) (hF : 3 * (2 * N + 3 * S.R + 10) ≤ F) : n ≤ h := by
  have hR := S.R0
  by_contra hc
  obtain ⟨i, hi, hd⟩ := L.hit
  have h1 := L.far i hi
  have h2 := speed_run S (Finset.univ.erase y) C i 0 h
  have h3 := lone_near S C y h
  have h4 := L.hn
  refine absurd h1 (not_lt.2 ?_)
  rw [zero_add] at h2
  simp only [Sys.run] at h2
  simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
  omega

theorem b_near (L : Leg S P₀ N F C y b n p v h) (m : ℕ) :
    nm ((S.run (Finset.univ.erase y) C m b).1 - (C b).1) ≤ 2 * N := by
  have := track S (v := 0) L.hn L.hpN L.esc.hp b
    (fun m hm => by rw [L.esc.perb m hm, sh_zero]) m
  simpa using this

theorem pos (L : Leg S P₀ N F C y b n p v h) {i : ι} (hi : i ≠ y) (hib : i ≠ b) (m : ℕ) :
    nm ((S.run (Finset.univ.erase y) C m i).1 - (C i).1 - (rho n p m : ℤ) • v) ≤ 2 * N :=
  track S L.hn L.hpN L.esc.hp i (L.esc.perM i (me hi) hib) m

theorem near (L : Leg S P₀ N F C y b n p v h) (hF : 3 * (2 * N + 3 * S.R + 10) ≤ F) :
    ∃ i, i ≠ y ∧ i ≠ b ∧
      nm ((S.run (Finset.univ.erase y) C h i).1 - (S.run {y} C h y).1) ≤ S.R := by
  have hR := S.R0
  obtain ⟨i, hi, hd⟩ := L.hit
  refine ⟨i, hi, ?_, hd⟩
  rintro rfl
  have h1 := L.far i hi
  have h2 := L.b_near h
  have h3 := lone_near S C y h
  refine absurd h1 (not_lt.2 ?_)
  simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
  omega

theorem along (L : Leg S P₀ N F C y b n p v h) (hF : 3 * (2 * N + 3 * S.R + 10) ≤ F) {i : ι}
    (hi : i ≠ y) : nm ((C y).1 - (C i).1 - (rho n p h : ℤ) • v) ≤ 2 * N + 3 * S.R + 10 := by
  have hR := S.R0
  obtain ⟨j, hj, hjb, hd⟩ := L.near hF
  have h1 := L.pos hj hjb h
  have h2 := lone_near S C y h
  have h3 := L.bdd i (me hi) j (me hj)
  simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
  omega

theorem full (L : Leg S P₀ N F C y b n p v h) {m : ℕ} (hm : m ≤ h) :
    (∀ i, i ≠ y → S.run Finset.univ C m i = S.run (Finset.univ.erase y) C m i) ∧
      S.run Finset.univ C m y = S.run {y} C m y :=
  glue S L.nohit m hm

/-- After the journey the pair and `y` are together. -/
theorem arrive (L : Leg S P₀ N F C y b n p v h) (hF : 3 * (2 * N + 3 * S.R + 10) ≤ F) :
    (∀ i, i ≠ b → nm ((S.run Finset.univ C h i).1 - (C y).1) ≤ 2 * N + 3 * S.R + 10) ∧
      Bdd (Finset.univ.erase b) (2 * S.R + 8) (S.run Finset.univ C h) := by
  have hR := S.R0
  obtain ⟨j, hj, hjb, hd⟩ := L.near hF
  obtain ⟨g1, g2⟩ := L.full le_rfl
  have h2 := lone_near S C y h
  have ht := L.esc.tight h (L.h_ge hF)
  have key : ∀ i, i ≠ b → i ≠ y →
      nm ((S.run Finset.univ C h i).1 - (S.run {y} C h y).1) ≤ 2 * S.R + 8 := by
    intro i hib hi
    have := ht i (me hi) hib j (me hj) hjb
    rw [g1 i hi]
    simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
    omega
  constructor
  · intro i hib
    by_cases hi : i = y
    · rw [hi, g2]; omega
    · have := key i hib hi
      simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
      omega
  · intro i hi k hk
    have hib := Finset.ne_of_mem_erase hi
    have hkb := Finset.ne_of_mem_erase hk
    by_cases hiy : i = y <;> by_cases hky : k = y
    · rw [hiy, hky, nm_self]; omega
    · rw [hiy, g2, nm_sub_comm]; exact key k hkb hky
    · rw [hky, g2]; exact key i hib hiy
    · rw [g1 i hiy, g1 k hky]
      have := ht i (me hiy) hib k (me hky) hkb
      omega

theorem transport {C' : ι → Node × K} {b' : ι} {n' p' : ℕ} {v' : Node} {h' : ℕ} {w : Node}
    (hw : InL w) (hC : ∀ i, i ≠ y → C' i = sh w (C i)) (L : Leg S P₀ N F C y b n p v h)
    (L' : Leg S P₀ N F C' y b' n' p' v' h') : Leg S P₀ N F C' y b n p v h' :=
  ⟨L.esc.transport S hw fun i hi => hC i (Finset.ne_of_mem_erase hi), L.hn, L.hpN, L.hvN, L'.far,
    L'.bdd, L'.nohit, L'.hit⟩

/-- A longer journey ends in the same way. -/
theorem det_nat (hP : ∀ (C : ι → Node × K) (y : ι), Per S {y} C P₀ P₀ 0)
    {C' : ι → Node × K} {h' : ℕ} {w : Node} {c : ℕ} (hF : 3 * (2 * N + 3 * S.R + 10) ≤ F)
    (hw : InL w) (L : Leg S P₀ N F C y b n p v h) (L' : Leg S P₀ N F C' y b n p v h')
    (hC : ∀ i, i ≠ y → C' i = sh w (C i)) (hCy : C' y = sh (w + (c : ℤ) • v) (C y)) :
    (∀ i, i ≠ b → S.run Finset.univ C' h' i
        = sh (w + (c : ℤ) • v) (S.run Finset.univ C h i)) ∧
      S.run Finset.univ C' h' b = sh w (S.run Finset.univ C h b) := by
  have hR := S.R0
  have hu : InL (w + (c : ℤ) • v) := hw.add (L.esc.hv.smul _)
  have hA := run_sh S (G := Finset.univ.erase y) hw fun i hi => hC i (Finset.ne_of_mem_erase hi)
  have hY := fun m => run_sh S (G := {y}) hu (C := C) (C' := C')
    (fun i hi => by rw [Finset.mem_singleton.1 hi, hCy]) m y (Finset.mem_singleton_self y)
  have hnh := L.h_ge hF
  have hAp : ∀ m, n ≤ m → ∀ i, i ≠ y → i ≠ b → S.run (Finset.univ.erase y) C' (m + c * p) i
      = sh (w + (c : ℤ) • v) (S.run (Finset.univ.erase y) C m i) := by
    intro m hm i hi hib
    rw [hA _ i (me hi), per_iter (f := fun m => S.run (Finset.univ.erase y) C m i)
      (L.esc.perM i (me hi) hib) m hm c, sh_sh, add_comm]
  have hBp : ∀ m, n ≤ m → S.run (Finset.univ.erase y) C' (m + c * p) b
      = sh w (S.run (Finset.univ.erase y) C m b) := by
    intro m hm
    rw [hA _ b L.esc.hb, per_iter (f := fun m => S.run (Finset.univ.erase y) C m b) (v := 0)
      (fun m hm => by simp only [L.esc.perb m hm, sh_zero]) m hm c, smul_zero, sh_zero]
  have hYp : ∀ m, n ≤ m → S.run {y} C' (m + c * p) y
      = sh (w + (c : ℤ) • v) (S.run {y} C m y) := by
    intro m hm
    obtain ⟨q, hq⟩ := L.esc.dvd
    rw [hY, show m + c * p = m + (c * q) * P₀ by rw [hq]; ring,
      per_iter (f := fun m => S.run {y} C m y) (v := 0)
      (fun m hm => (hP C y).2.2 m hm y (Finset.mem_singleton_self y)) m (L.esc.le.trans hm) (c * q),
      smul_zero, sh_zero]
  have hle : h' ≤ h + c * p := by
    by_contra hlt
    obtain ⟨i, hi, hib, hd⟩ := L.near hF
    have := L'.nohit (h + c * p) (not_le.1 hlt) i hi
    rw [hAp h hnh i hi hib, hYp h hnh, sh_fst, sh_fst, add_sub_add_right_eq_sub] at this
    omega
  have hge : h + c * p ≤ h' := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨i, hi, hib, hd⟩ := L'.near hF
    by_cases hm : n + c * p ≤ h'
    · obtain ⟨m, rfl⟩ : ∃ m, h' = m + c * p := ⟨h' - c * p, by omega⟩
      rw [hAp m (by omega) i hi hib, hYp m (by omega), sh_fst, sh_fst,
        add_sub_add_right_eq_sub] at hd
      have := L.nohit m (by omega) i hi
      omega
    · have hr : rho n p h' ≤ c := by
        unfold rho
        have := Nat.div_le_div_right (c := p) (show h' - n ≤ c * p by omega)
        rwa [Nat.mul_div_cancel _ L.esc.hp] at this
      have h1 := L.pos hi hib h'
      have h2 := lone_near S C y h'
      rw [hA _ i (me hi), hY, sh_fst, sh_fst] at hd
      have h3 := L.along hF hi
      have h4 := L.far i hi
      have h5 : nm (((rho n p h : ℤ) + c - rho n p h') • v) ≤ 2 * (2 * N + 3 * S.R + 10) := by
        simp only [nm_le, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, sub_mul, add_mul] at *
        omega
      have h6 : nm ((rho n p h : ℤ) • v) ≤ 2 * (2 * N + 3 * S.R + 10) := by
        refine le_trans ?_ h5
        rw [nm_smul, nm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (nm_nonneg v)
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        omega
      refine absurd h4 (not_lt.2 ?_)
      simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
      omega
  have he : h' = h + c * p := le_antisymm hle hge
  obtain ⟨g1, g2⟩ := L.full le_rfl
  obtain ⟨g1', g2'⟩ := L'.full le_rfl
  constructor
  · intro i hib
    by_cases hi : i = y
    · rw [hi, g2, g2', he, hYp h hnh]
    · rw [g1 i hi, g1' i hi, he, hAp h hnh i hi hib]
  · rw [g1 b L.b_ne, g1' b L.b_ne, he, hBp h hnh]

theorem det_int (hP : ∀ (C : ι → Node × K) (y : ι), Per S {y} C P₀ P₀ 0)
    {C' : ι → Node × K} {b' : ι} {n' p' : ℕ} {v' : Node} {h' : ℕ} {w : Node} (c : ℤ)
    (hF : 3 * (2 * N + 3 * S.R + 10) ≤ F)
    (hw : InL w) (L : Leg S P₀ N F C y b n p v h) (L' : Leg S P₀ N F C' y b' n' p' v' h')
    (hC : ∀ i, i ≠ y → C' i = sh w (C i)) (hCy : C' y = sh (w + c • v) (C y)) :
    (∀ i, i ≠ b → S.run Finset.univ C' h' i = sh (w + c • v) (S.run Finset.univ C h i)) ∧
      S.run Finset.univ C' h' b = sh w (S.run Finset.univ C h b) := by
  have L2 := L.transport hw hC L'
  rcases Int.eq_nat_or_neg c with ⟨k, rfl | rfl⟩
  · exact det_nat hP hF hw L L2 hC hCy
  · have hback : ∀ (w : Node) (a a' : Node × K), a' = sh w a → a = sh (-w) a' := by
      rintro w a a' rfl; rw [sh_sh, add_neg_cancel, sh_zero]
    have hneg : -w + (k : ℤ) • v = -(w + (-(k : ℤ)) • v) := by rw [neg_smul]; abel
    obtain ⟨h1, h2⟩ := det_nat (c := k) hP hF hw.neg L2 L
      (fun i hi => hback _ _ _ (hC i hi)) (by rw [hneg]; exact hback _ _ _ hCy)
    constructor
    · intro i hi
      have := hback _ _ _ (h1 i hi)
      rwa [hneg, neg_neg] at this
    · have := hback _ _ _ h2
      rwa [neg_neg] at this

/-- During a journey the robots stay between its two ends. -/
theorem between (L : Leg S P₀ N F C y b n p v h) (hF : 3 * (2 * N + 3 * S.R + 10) ≤ F)
    {α β c₀ : ℤ} (hc : ∀ i, c₀ ≤ dt α β (C i).1) {m : ℕ} (hm : m ≤ h) (i : ι) :
    c₀ - (4 * N + 3 * S.R + 12) * (|α| + |β|) ≤ dt α β (S.run Finset.univ C m i).1 := by
  have hR := S.R0
  have habs : 0 ≤ |α| + |β| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hN : (0 : ℤ) ≤ N := by positivity
  have wk : ∀ x : ℤ, x ≤ 4 * N + 3 * S.R + 12 →
      x * (|α| + |β|) ≤ (4 * N + 3 * S.R + 12) * (|α| + |β|) :=
    fun x hx => mul_le_mul_of_nonneg_right hx habs
  have mv : ∀ (a a' : Node) (x : ℤ), nm (a - a') ≤ x → x ≤ 4 * N + 3 * S.R + 12 →
      dt α β a' - (4 * N + 3 * S.R + 12) * (|α| + |β|) ≤ dt α β a := by
    intro a a' x h1 h2
    have h3 := dt_bound α β h1
    have h4 := dt_add α β (a - a') a'
    rw [sub_add_cancel] at h4
    have := wk x h2
    linarith
  obtain ⟨g1, g2⟩ := L.full hm
  by_cases hi : i = y
  · rw [hi, g2]
    have := mv _ _ _ (lone_near S C y m) (by omega)
    have := hc y
    omega
  rw [g1 i hi]
  by_cases hib : i = b
  · rw [hib]
    have := mv _ _ _ (L.b_near m) (by omega)
    have := hc b
    omega
  have h1 := L.pos hi hib m
  rw [sub_sub] at h1
  have hr : (rho n p m : ℤ) ≤ rho n p h := by exact_mod_cast rho_mono n p hm
  have hr0 : (0 : ℤ) ≤ rho n p m := by positivity
  by_cases hs : 0 ≤ dt α β v
  · have h2 := mv _ _ _ h1 (by omega)
    rw [dt_add, dt_smul] at h2
    have := mul_nonneg hr0 hs
    have := hc i
    linarith
  · have h3 := L.along hF hi
    rw [sub_sub] at h3
    have h4 : nm ((S.run (Finset.univ.erase y) C m i).1 -
        ((C y).1 + ((rho n p m : ℤ) - rho n p h) • v)) ≤ 4 * N + 3 * S.R + 12 := by
      simp only [nm_le, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, sub_mul] at *
      omega
    have h2 := mv _ _ _ h4 le_rfl
    rw [dt_add, dt_smul] at h2
    have := mul_nonneg_of_nonpos_of_nonpos (show (rho n p m : ℤ) - rho n p h ≤ 0 by omega)
      (not_le.1 hs).le
    have := hc y
    linarith

end Leg

/-! ## Infinitely many journeys -/

section Journeys

variable {S} {P₀ N : ℕ} {F : ℤ} {c : ℕ → ι → Node × K} {y : ℕ → ι} {n p h : ℕ → ℕ} {v : ℕ → Node}

theorem parallel (hF : 3 * (2 * N + 3 * S.R + 10) ≤ F)
    (hF2 : (2 * N + 3 * S.R + 10) + 2 * (2 * (2 * N + 3 * S.R + 10) + 2 * N + 2) * N * N ≤ F)
    (hL : ∀ j, Leg S P₀ N F (c j) (y j) (y (j + 1)) (n j) (p j) (v j) (h j))
    (hc : ∀ j, c (j + 1) = S.run Finset.univ (c j) (h j)) (j : ℕ) : cr (v j) (v (j + 1)) = 0 := by
  have hR := S.R0
  by_contra hne
  have L := hL j
  have L' := hL (j + 1)
  have hb : y (j + 1) ≠ y j := L.b_ne
  have h1 := L.along hF hb
  have h2 := L'.along hF hb.symm
  obtain ⟨g1, g2⟩ := L.full le_rfl
  have h3 := L.b_near (h j)
  rw [← g1 _ hb, ← hc] at h3
  have h4 := lone_near S (c j) (y j) (h j)
  rw [← g2, ← hc] at h4
  set r := rho (n j) (p j) (h j)
  set r' := rho (n (j + 1)) (p (j + 1)) (h (j + 1))
  have h5 : nm ((r : ℤ) • v j + (r' : ℤ) • v (j + 1))
      ≤ 2 * (2 * N + 3 * S.R + 10) + 2 * N + 2 := by
    simp only [nm_le, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *
    omega
  have h6 := cr_bound h5 L'.hvN
  have h7 : cr ((r : ℤ) • v j + (r' : ℤ) • v (j + 1)) (v (j + 1)) = r * cr (v j) (v (j + 1)) := by
    simp only [cr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [h7, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ r)] at h6
  have h8 : (r : ℤ) ≤ 2 * (2 * (2 * N + 3 * S.R + 10) + 2 * N + 2) * N :=
    (le_mul_of_one_le_right (by positivity) (Int.one_le_abs hne)).trans h6
  have h9 : nm ((r : ℤ) • v j) ≤ 2 * (2 * (2 * N + 3 * S.R + 10) + 2 * N + 2) * N * N := by
    rw [nm_smul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ r)]
    exact mul_le_mul h8 L.hvN (nm_nonneg _) (by positivity)
  have h10 := L.far _ hb
  generalize 2 * (2 * (2 * (N : ℤ) + 3 * S.R + 10) + 2 * N + 2) * N * N = Q at *
  refine absurd h10 (not_lt.2 ?_)
  simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
  omega

/-- Two journeys that start alike up to the distance to be covered. -/
def Rel (c : ℕ → ι → Node × K) (y : ℕ → ι) (τ : Node) (j j' : ℕ) (w : Node) (k : ℤ) : Prop :=
  y j = y j' ∧ InL w ∧ (∀ i, i ≠ y j → c j' i = sh w (c j i)) ∧
    c j' (y j) = sh (w + k • τ) (c j (y j))

theorem rel_step (hcard : 2 < Fintype.card ι)
    (hP : ∀ (C : ι → Node × K) (y : ι), Per S {y} C P₀ P₀ 0)
    (hF : 3 * (2 * N + 3 * S.R + 10) ≤ F)
    (hL : ∀ j, Leg S P₀ N F (c j) (y j) (y (j + 1)) (n j) (p j) (v j) (h j))
    (hc : ∀ j, c (j + 1) = S.run Finset.univ (c j) (h j)) {τ : Node} (hτ : InL τ)
    (hm : ∀ j, ∃ a : ℤ, τ = a • v j) {j j' : ℕ} {w : Node} {k : ℤ} (hr : Rel c y τ j j' w k) :
    Rel c y τ (j + 1) (j' + 1) (w + k • τ) (-k) := by
  have hR := S.R0
  obtain ⟨h1, h2, h3, h4⟩ := hr
  obtain ⟨a, ha⟩ := hm j
  have L' := hL j'
  rw [← h1] at L'
  have e : k • τ = (k * a) • v j := by rw [ha, mul_smul]
  rw [e] at h4
  obtain ⟨d1, d2⟩ := Leg.det_int hP (k * a) hF h2 (hL j) L' h3 h4
  rw [← hc, ← hc, ← e] at d1
  rw [← hc, ← hc] at d2
  have hy : y (j + 1) = y (j' + 1) := by
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, i ∉ ({y (j + 1), y (j' + 1)} : Finset ι) := by
      by_contra hcon
      push Not at hcon
      have h5 := Finset.card_le_card (fun i _ => hcon i : (Finset.univ : Finset ι) ⊆ _)
      rw [Finset.card_univ] at h5
      have := Finset.card_le_two (a := y (j + 1)) (b := y (j' + 1))
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h5 := (hL (j' + 1)).far i hi.2
    rw [d1 i hi.1, d1 _ (Ne.symm hne), sh_fst, sh_fst, add_sub_add_right_eq_sub] at h5
    have h6 := (hL (j + 1)).bdd i (me hi.1) _ (me (Ne.symm hne))
    omega
  refine ⟨hy, h2.add (hτ.smul k), d1, ?_⟩
  rw [d2, neg_smul, add_neg_cancel_right]

theorem conf_of_legs (hcard : 2 < Fintype.card ι) (hP₀ : 0 < P₀)
    (hP : ∀ (C : ι → Node × K) (y : ι), Per S {y} C P₀ P₀ 0)
    (hF : 3 * (2 * N + 3 * S.R + 10) ≤ F)
    (hF2 : (2 * N + 3 * S.R + 10) + 2 * (2 * (2 * N + 3 * S.R + 10) + 2 * N + 2) * N * N ≤ F)
    (hL : ∀ j, Leg S P₀ N F (c j) (y j) (y (j + 1)) (n j) (p j) (v j) (h j))
    (hc : ∀ j, c (j + 1) = S.run Finset.univ (c j) (h j)) : Conf S (c 0) := by
  have hR := S.R0
  -- all the travel vectors are parallel, with a common multiple
  have hpar : ∀ j, cr (v 0) (v j) = 0 := by
    intro j
    induction j with
    | zero => unfold cr; ring
    | succ j ih => exact cr_trans (hL j).esc.hv0 ih (parallel hF hF2 hL hc j)
  have hfin : (Set.range v).Finite := by
    refine ((Set.finite_Icc (-(N : ℤ)) N).prod (Set.finite_Icc (-(N : ℤ)) N)).subset ?_
    rintro _ ⟨j, rfl⟩
    have := nm_le.1 (hL j).hvN
    exact ⟨⟨this.1, this.2.1⟩, this.2.2.1, this.2.2.2⟩
  obtain ⟨τ, hτ0, hτ, -, hmul⟩ := common_multiple (v 0) (hL 0).esc.hv0 _ hfin (by
    rintro _ ⟨j, rfl⟩; exact ⟨(hL j).esc.hv0, hpar j⟩)
  have hm : ∀ j, ∃ a : ℤ, τ = a • v j := fun j => hmul _ ⟨j, rfl⟩
  -- finitely many starts up to the distance
  have hnf : ∀ j, ∃ (w : Node) (q : ℤ) (X : ι → Node × K), InL w ∧
      (∀ i, nm (X i).1 ≤ (2 * S.R + 8 + 6) + (2 * N + 3 * S.R + 10) + nm τ * N) ∧
      (∀ i, i ≠ y j → c j i = sh w (X i)) ∧ c j (y j) = sh (w + q • τ) (X (y j)) := by
    intro j
    have L := hL j
    obtain ⟨w, hw, X, hX, hCX⟩ := nf_exists (by omega) L.bdd
    obtain ⟨a, ha⟩ := hm j
    have ha0 : a ≠ 0 := by rintro rfl; exact hτ0 (by rw [ha, zero_smul])
    set r : ℤ := (rho (n j) (p j) (h j) : ℤ)
    have hQ : 0 ≤ nm τ * N := mul_nonneg (nm_nonneg _) (by positivity)
    refine ⟨w, r / a, Function.update X (y j) (sh (-(w + (r / a) • τ)) (c j (y j))), hw,
      fun i => ?_, fun i hi => ?_, ?_⟩
    · by_cases hi : i = y j
      · rw [hi, Function.update_self]
        have h1 := L.along hF L.b_ne
        have h2 := hX (y (j + 1))
        rw [hCX _ (me L.b_ne), sh_fst] at h1
        have h3 : nm ((r % a) • v j) ≤ nm τ * N := by
          rw [nm_smul]
          refine mul_le_mul ?_ L.hvN (nm_nonneg _) (nm_nonneg _)
          rw [abs_of_nonneg (Int.emod_nonneg _ ha0), ha, nm_smul]
          have h4 := Int.emod_lt_abs r ha0
          have h5 := one_le_nm L.esc.hv0
          nlinarith [abs_nonneg a]
        have h4 : (r / a) • τ + (r % a) • v j = r • v j := by
          rw [ha, ← mul_smul, ← add_smul, Int.ediv_mul_add_emod]
        change nm (_ - _ - r • v j) ≤ _ at h1
        rw [← h4] at h1
        generalize nm τ * (N : ℤ) = Q at *
        simp only [sh_fst, nm_le, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.fst_neg, Prod.snd_neg] at *
        omega
      · rw [Function.update_of_ne hi]
        have := hX i
        omega
    · rw [Function.update_of_ne hi]; exact hCX i (me hi)
    · rw [Function.update_self, sh_sh, neg_add_cancel, sh_zero]
  choose w q X hw hX hC hCy using hnf
  set E := (2 * S.R + 8 + 6) + (2 * N + 3 * S.R + 10) + nm τ * N
  have hfin2 : Finite {X : ι → Node × K | ∀ i, nm (X i).1 ≤ E} := (box_finite E).to_subtype
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => ((⟨X j, hX j⟩ : {X : ι → Node × K | ∀ i, nm (X i).1 ≤ E}), y j))
  have main : ∀ a b, a < b → X a = X b → y a = y b → Conf S (c 0) := by
    clear he hab a b
    intro a b hab hXab hyab
    have base : Rel c y τ a b (w b - w a) (q b - q a) := by
      refine ⟨hyab, (hw b).sub (hw a), fun i hi => ?_, ?_⟩
      · rw [hC b i (hyab ▸ hi), hC a i hi, hXab, sh_sh]; congr 1; abel
      · have := hCy b
        rw [← hyab] at this
        rw [this, hCy a, hXab, sh_sh]; congr 1; rw [sub_smul]; abel
    set w₀ := w b - w a
    set k := q b - q a
    have hrel : ∀ i, Rel c y τ (a + i) (b + i) w₀ k ∨
        Rel c y τ (a + i) (b + i) (w₀ + k • τ) (-k) := by
      intro i
      induction i with
      | zero => exact Or.inl base
      | succ i ih =>
        rcases ih with ih | ih
        · exact Or.inr (rel_step hcard hP hF hL hc hτ hm ih)
        · left
          have := rel_step hcard hP hF hL hc hτ hm ih
          rwa [neg_smul, add_neg_cancel_right, neg_neg] at this
    obtain ⟨α, β, h0, hv, hw'⟩ := two_dir w₀ (w₀ + k • τ)
    have hshift : ∀ j, a ≤ j → ∀ i, dt α β (c j i).1 ≤ dt α β (c (j + (b - a)) i).1 := by
      intro j hj i
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [show a + s + (b - a) = b + s by omega]
      rcases hrel s with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ <;> by_cases hi : i = y (a + s)
      · rw [hi, h4, sh_fst, dt_add]; omega
      · rw [h3 i hi, sh_fst, dt_add]; omega
      · rw [hi, h4, sh_fst, dt_add, neg_smul, add_neg_cancel_right]; omega
      · rw [h3 i hi, sh_fst, dt_add]; omega
    have hlow : ∀ i, ∃ d, ∀ j, d ≤ dt α β (c j i).1 := fun i =>
      mono_low (fun j => dt α β (c j i).1) a (b - a) (by omega) fun j hj => hshift j hj i
    choose d hd using hlow
    obtain ⟨d', hd'⟩ := (Set.finite_range d).bddBelow
    have hcover : ∀ t, ∃ j m, m ≤ h j ∧
        S.run Finset.univ (c 0) t = S.run Finset.univ (c j) m := by
      intro t
      induction t with
      | zero => exact ⟨0, 0, Nat.zero_le _, rfl⟩
      | succ t ih =>
        obtain ⟨j, m, hmj, e⟩ := ih
        by_cases hlt : m < h j
        · exact ⟨j, m + 1, hlt, by simp only [Sys.run]; rw [e]⟩
        · have hmh : m = h j := by omega
          refine ⟨j + 1, 1, ?_, ?_⟩
          · have := (hL (j + 1)).h_ge hF
            have := (hL (j + 1)).esc.le
            omega
          · rw [hmh, ← hc] at e
            simp only [Sys.run]; rw [e]
    refine ⟨α, β, h0, d' - (4 * N + 3 * S.R + 12) * (|α| + |β|), fun t i => ?_⟩
    obtain ⟨j, m, hmj, e⟩ := hcover t
    rw [e]
    exact (hL j).between hF (fun i => (hd' ⟨i, rfl⟩).trans (hd i j)) hmj i
  have he1 : X a = X b := congrArg (fun z => z.1.1) he
  have he2 : y a = y b := congrArg Prod.snd he
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact main a b hlt he1 he2
  · exact main b a hlt he1.symm he2.symm

end Journeys

/-! ## At most four robots are confined -/

theorem conf_three (hcard : Fintype.card ι ≤ 3) (C : ι → Node × K) : Conf S C := by
  obtain ⟨P₀, hP₀, hP⟩ := lone_uniform S
  rcases three_dich S hP₀ hP (G := Finset.univ) (by rwa [Finset.card_univ]) C with
    ⟨n, p, v, h⟩ | ⟨b, n, p, v, h⟩
  · exact conf_dirs S v 0 fun i => ⟨n, p, h.1, v, Or.inl rfl, fun m hm => h.2.2 m hm i
      (Finset.mem_univ _)⟩
  · refine conf_dirs S v 0 fun i => ⟨n, p, h.hp, ?_⟩
    by_cases hi : i = b
    · exact ⟨0, Or.inr rfl, fun m hm => by rw [hi, h.perb m hm, sh_zero]⟩
    · exact ⟨v, Or.inl rfl, h.perM i (Finset.mem_univ _) hi⟩

/-- Uniform bounds for the group of three robots. -/
theorem three_uniform (hcard : Fintype.card ι = 4) {P₀ : ℕ} (hP₀ : 0 < P₀)
    (hP : ∀ (C : ι → Node × K) (y : ι), Per S {y} C P₀ P₀ 0) :
    ∃ N : ℕ, ∀ (C : ι → Node × K) (y : ι), Bdd (Finset.univ.erase y) (2 * S.R + 8) C →
      (∃ n p v, n ≤ N ∧ p ≤ N ∧ Per S (Finset.univ.erase y) C n p v) ∨
        ∃ b n p v, n ≤ N ∧ p ≤ N ∧ nm v ≤ N ∧ Esc S P₀ (Finset.univ.erase y) C b n p v := by
  have hR := S.R0
  obtain ⟨N, -, h⟩ := uniform
    ((box_finite (ι := ι) (K := K) (2 * S.R + 8 + 6)).prod (Set.finite_univ (α := ι)))
    (fun x N => (∃ n p v, n ≤ N ∧ p ≤ N ∧ Per S (Finset.univ.erase x.2) x.1 n p v) ∨
        ∃ b n p v, n ≤ N ∧ p ≤ N ∧ nm v ≤ N ∧ Esc S P₀ (Finset.univ.erase x.2) x.1 b n p v)
    (fun x _ => by
      have h3 : (Finset.univ.erase x.2).card ≤ 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      rcases three_dich S hP₀ hP h3 x.1 with ⟨n, p, v, h⟩ | ⟨b, n, p, v, h⟩
      · exact ⟨n + p, by have := h.1; omega, Or.inl ⟨n, p, v, by omega, by omega, h⟩⟩
      · refine ⟨n + p + (nm v).toNat, by have := h.hp; omega,
          Or.inr ⟨b, n, p, v, by omega, by omega, ?_, h⟩⟩
        have := nm_nonneg v
        push_cast; omega)
    (fun x P k hk h => by
      have hle : P ≤ k * P := Nat.le_mul_of_pos_left P hk
      rcases h with ⟨n, p, v, h1, h2, h⟩ | ⟨b, n, p, v, h1, h2, h3, h⟩
      · exact Or.inl ⟨n, p, v, h1.trans hle, h2.trans hle, h⟩
      · exact Or.inr ⟨b, n, p, v, h1.trans hle, h2.trans hle,
          h3.trans (by exact_mod_cast hle), h⟩)
  refine ⟨N, fun C y hb => ?_⟩
  obtain ⟨w, hw, X, hX, hC⟩ := nf_exists (by omega) hb
  rcases h (X, y) ⟨hX, Set.mem_univ _⟩ with ⟨n, p, v, h1, h2, h⟩ | ⟨b, n, p, v, h1, h2, h3, h⟩
  · exact Or.inl ⟨n, p, v, h1, h2, h.transport S hw hC⟩
  · exact Or.inr ⟨b, n, p, v, h1, h2, h3, h.transport S hw hC⟩

/-- From a configuration with a far robot, unless confined, a journey takes place. -/
theorem leg_exists {P₀ : ℕ} (hP : ∀ (C : ι → Node × K) (y : ι), Per S {y} C P₀ P₀ 0) {N : ℕ}
    (hN : ∀ (C : ι → Node × K) (y : ι), Bdd (Finset.univ.erase y) (2 * S.R + 8) C →
      (∃ n p v, n ≤ N ∧ p ≤ N ∧ Per S (Finset.univ.erase y) C n p v) ∨
        ∃ b n p v, n ≤ N ∧ p ≤ N ∧ nm v ≤ N ∧ Esc S P₀ (Finset.univ.erase y) C b n p v)
    {F : ℤ} (hF : 3 * (2 * N + 3 * S.R + 10) ≤ F) {C : ι → Node × K} {y : ι}
    (hb : Bdd (Finset.univ.erase y) (2 * S.R + 8) C)
    (hB : ∀ t, ¬ Bdd Finset.univ (F + (2 * S.R + 8)) (S.run Finset.univ C t)) (hc : ¬ Conf S C) :
    ∃ b n p v h, Leg S P₀ N F C y b n p v h := by
  classical
  have hR := S.R0
  have hfar : ∀ i, i ≠ y → F < nm ((C i).1 - (C y).1) := by
    intro i hi
    by_contra hlt
    rw [not_lt] at hlt
    refine hB 0 fun a _ b _ => ?_
    simp only [Sys.run]
    have key : ∀ a, a ≠ y → nm ((C a).1 - (C y).1) ≤ F + (2 * S.R + 8) := by
      intro a ha
      have := hb a (me ha) i (me hi)
      simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *; omega
    by_cases ha : a = y <;> by_cases hb' : b = y
    · rw [ha, hb', nm_self]; omega
    · rw [ha, nm_sub_comm]; exact key b hb'
    · rw [hb']; exact key a ha
    · have := hb a (me ha) b (me hb'); omega
  by_cases hit : ∃ m, ∃ i, i ≠ y ∧
      nm ((S.run (Finset.univ.erase y) C m i).1 - (S.run {y} C m y).1) ≤ S.R
  swap
  · exfalso
    apply hc
    push Not at hit
    have hg := fun m => glue S (h := m) (fun k _ => hit k) m le_rfl
    have hy : ∀ m, P₀ ≤ m → S.run Finset.univ C (m + P₀) y = sh 0 (S.run Finset.univ C m y) := by
      intro m hm
      rw [(hg _).2, (hg _).2]; exact (hP C y).2.2 m hm y (Finset.mem_singleton_self y)
    rcases hN C y hb with ⟨n, p, v, -, -, h⟩ | ⟨b, n, p, v, -, -, -, h⟩
    · refine conf_dirs S v 0 fun i => ?_
      by_cases hi : i = y
      · exact ⟨P₀, P₀, (hP C y).1, 0, Or.inr rfl, by rw [hi]; exact hy⟩
      · exact ⟨n, p, h.1, v, Or.inl rfl, fun m hm => by
          rw [(hg _).1 i hi, (hg _).1 i hi]; exact h.2.2 m hm i (me hi)⟩
    · refine conf_dirs S v 0 fun i => ?_
      by_cases hi : i = y
      · exact ⟨P₀, P₀, (hP C y).1, 0, Or.inr rfl, by rw [hi]; exact hy⟩
      · by_cases hib : i = b
        · exact ⟨n, p, h.hp, 0, Or.inr rfl, fun m hm => by
            rw [(hg _).1 i hi, (hg _).1 i hi, hib, h.perb m hm, sh_zero]⟩
        · exact ⟨n, p, h.hp, v, Or.inl rfl, fun m hm => by
            rw [(hg _).1 i hi, (hg _).1 i hi]; exact h.perM i (me hi) hib m hm⟩
  have h1 := Nat.find_spec hit
  have h2 : ∀ m < Nat.find hit, ∀ i, i ≠ y →
      S.R < nm ((S.run (Finset.univ.erase y) C m i).1 - (S.run {y} C m y).1) := by
    intro m hm i hi
    have := Nat.find_min hit hm
    push Not at this
    exact this i hi
  set h := Nat.find hit
  rcases hN C y hb with ⟨n, p, v, hn, hp, hper⟩ | ⟨b, n, p, v, hn, hp, hv, hesc⟩
  · exfalso
    obtain ⟨j, hj, hd⟩ := h1
    obtain ⟨g1, g2⟩ := glue S h2 h le_rfl
    have hpos := fun i (hi : i ≠ y) => track S hn hp hper.1 i
      (fun m hm => hper.2.2 m hm i (me hi)) h
    have hin : ∀ a, a ≠ y → ∀ b, b ≠ y → nm ((S.run (Finset.univ.erase y) C h a).1 -
        (S.run (Finset.univ.erase y) C h b).1) ≤ 2 * S.R + 8 + 4 * N := by
      intro a ha b hb'
      have e1 := hpos a ha
      have e2 := hpos b hb'
      have e3 := hb a (me ha) b (me hb')
      simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *; omega
    have hiy : ∀ a, a ≠ y → nm ((S.run (Finset.univ.erase y) C h a).1 -
        (S.run {y} C h y).1) ≤ F + (2 * S.R + 8) := by
      intro a ha
      have := hin a ha j hj
      simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *; omega
    refine hB h fun a _ b _ => ?_
    by_cases ha : a = y <;> by_cases hb' : b = y
    · rw [ha, hb', nm_self]; omega
    · rw [ha, g2, g1 b hb', nm_sub_comm]; exact hiy b hb'
    · rw [hb', g2, g1 a ha]; exact hiy a ha
    · rw [g1 a ha, g1 b hb']; have := hin a ha b hb'; omega
  · exact ⟨b, n, p, v, h, hesc, hn, hp, hv, hfar, hb, h2, h1⟩

theorem conf_four (hcard : Fintype.card ι = 4) (C : ι → Node × K) : Conf S C := by
  have hR := S.R0
  by_contra hconf
  obtain ⟨P₀, hP₀, hP⟩ := lone_uniform S
  obtain ⟨N, hN⟩ := three_uniform S hcard hP₀ hP
  obtain ⟨F, hF, hF2⟩ : ∃ F : ℤ, 3 * (2 * N + 3 * S.R + 10) ≤ F ∧
    (2 * N + 3 * S.R + 10) + 2 * (2 * (2 * N + 3 * S.R + 10) + 2 * N + 2) * N * N ≤ F :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hper : ∀ s, (∃ n p v, Per S Finset.univ (S.run Finset.univ C s) n p v) → False := by
    rintro s ⟨n, p, v, h⟩
    exact hconf (conf_later S s (conf_dirs S v 0 fun i => ⟨n, p, h.1, v, Or.inl rfl,
      fun m hm => h.2.2 m hm i (Finset.mem_univ _)⟩))
  -- the diameter tends to infinity
  obtain ⟨T, hT⟩ : ∃ T, ∀ t, T ≤ t → ¬ Bdd Finset.univ (F + (2 * S.R + 8))
      (S.run Finset.univ C t) := by
    by_contra hcon
    push Not at hcon
    exact hper 0 (recur S (D := F + (2 * S.R + 8)) (by omega) hcon)
  set C₀ := S.run Finset.univ C T with hC₀
  -- the first configuration with one robot far from the others
  obtain ⟨s, y₀, hy₀⟩ : ∃ s y, Bdd (Finset.univ.erase y) (2 * S.R + 8)
      (S.run Finset.univ C₀ s) := by
    by_cases hst : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j →
        S.R + 4 < nm ((C₀ i).1 - (C₀ j).1)
    · exact (hper T (static_per S hst)).elim
    push Not at hst
    obtain ⟨i, -, j, -, hij, hd⟩ := hst
    have hc2 : ({i, j} : Finset ι).card = 2 := Finset.card_pair hij
    have ht : Bdd ({i, j} : Finset ι) (S.R + 4) C₀ := by
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rw [nm_self]; omega
      · exact hd
      · rw [nm_sub_comm]; exact hd
      · rw [nm_self]; omega
    rcases split_or S (Finset.subset_univ _) hc2.le ht with ⟨n, z, -, hz, hb⟩ | hsep
    · have h3 : (insert z ({i, j} : Finset ι)).card = 3 := by
        rw [Finset.card_insert_of_notMem hz, hc2]
      obtain ⟨y, hy⟩ : ∃ y, y ∉ insert z ({i, j} : Finset ι) := by
        by_contra hcon
        push Not at hcon
        have h5 := Finset.card_le_card (fun i _ => hcon i : (Finset.univ : Finset ι) ⊆ _)
        rw [Finset.card_univ] at h5
        omega
      have he : insert z ({i, j} : Finset ι) = Finset.univ.erase y := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; exact me (fun hxy => hy (hxy ▸ hx))
        · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h3, hcard]
      exact ⟨n, y, he ▸ hb⟩
    · exfalso
      have hQ : (Finset.univ \ ({i, j} : Finset ι)).card ≤ 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hc2, hcard]
      obtain ⟨n, p, v, h1⟩ := per_two S hc2.le C₀
      obtain ⟨n', p', v', h2⟩ := per_two S hQ C₀
      have a1 := fun m => auto S (Finset.subset_univ ({i, j} : Finset ι)) (h := m)
        (fun k _ => hsep k) m le_rfl
      have a2 := fun m => auto S (Finset.subset_univ (Finset.univ \ ({i, j} : Finset ι)))
        (C := C₀) (h := m) (fun k _ a ha b _ hb => by
          have hb' : b ∈ ({i, j} : Finset ι) := by
            by_contra hcon; exact hb (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hcon⟩)
          rw [nm_sub_comm]
          exact hsep k b hb' a (Finset.mem_univ _) (Finset.mem_sdiff.1 ha).2) m le_rfl
      refine hconf (conf_later S T (conf_dirs S v v' fun x => ?_))
      by_cases hx : x ∈ ({i, j} : Finset ι)
      · exact ⟨n, p, h1.1, v, Or.inl rfl, fun m hm => by
          rw [← hC₀, a1 _ x hx, a1 _ x hx]; exact h1.2.2 m hm x hx⟩
      · have hx' := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩
        exact ⟨n', p', h2.1, v', Or.inr rfl, fun m hm => by
          rw [← hC₀, a2 _ x hx', a2 _ x hx']; exact h2.2.2 m hm x hx'⟩
  -- the sequence of journeys
  let Snap := {x : (ι → Node × K) × ι // Bdd (Finset.univ.erase x.2) (2 * S.R + 8) x.1 ∧
    (∀ t, ¬ Bdd Finset.univ (F + (2 * S.R + 8)) (S.run Finset.univ x.1 t)) ∧ ¬ Conf S x.1}
  have hnext : ∀ x : Snap, ∃ x' : Snap, ∃ n p v h, Leg S P₀ N F x.1.1 x.1.2 x'.1.2 n p v h ∧
      x'.1.1 = S.run Finset.univ x.1.1 h := by
    rintro ⟨⟨C, y⟩, hb, hB, hc⟩
    obtain ⟨b, n, p, v, h, L⟩ := leg_exists S hP hN hF hb hB hc
    exact ⟨⟨(S.run Finset.univ C h, b), (L.arrive hF).2,
      fun t => by rw [← run_add]; exact hB _, fun hcon => hc (conf_later S h hcon)⟩,
      n, p, v, h, L, rfl⟩
  choose nx n p v h hleg hrun using hnext
  let x₀ : Snap := ⟨(S.run Finset.univ C₀ s, y₀), hy₀, fun t => by
    rw [← run_add, hC₀, ← run_add]; exact hT _ (by omega), fun hcon =>
      hconf (conf_later S T (conf_later S s hcon))⟩
  let x : ℕ → Snap := fun j => Nat.rec x₀ (fun _ z => nx z) j
  have := conf_of_legs (S := S) (c := fun j => (x j).1.1) (y := fun j => (x j).1.2)
    (n := fun j => n (x j)) (p := fun j => p (x j)) (v := fun j => v (x j)) (h := fun j => h (x j))
    (by omega) hP₀ hP hF hF2 (fun j => hleg (x j)) (fun j => hrun (x j))
  exact x₀.2.2.2 this

/-- **At most four robots visit only nodes of a half-plane.** -/
theorem conf_le_four (hcard : Fintype.card ι ≤ 4) (C : ι → Node × K) : Conf S C := by
  by_cases h : Fintype.card ι = 4
  · exact conf_four S h C
  · exact conf_three S (by omega) C

end Systems

/-! ## The adversary of the engine -/

section Engine

variable {ι : Type} {k : ℕ}

/-- What a robot can see of the group `G`: relative nodes within distance `Φ`, with colours. -/
def rel (Φ : ℕ) (G : Finset ι) (C : ι → Node × Fin k) (i : ι) : Set (Node × Fin k) :=
  {x | nm x.1 ≤ Φ ∧ ∃ j ∈ G, (C j).1 - (C i).1 = x.1 ∧ (C j).2 = x.2}

open Classical in
/-- A chosen witness of a property, if there is one. -/
noncomputable def pick {α : Type} (P : α → Prop) : Option α :=
  if h : ∃ a, P a then some (Classical.choose h) else none

theorem pick_spec {α : Type} {P : α → Prop} (h : ∃ a, P a) : ∃ a, pick P = some a ∧ P a :=
  ⟨Classical.choose h, by unfold pick; rw [dite_eq_left h], Classical.choose_spec h⟩

theorem pick_none {α : Type} {P : α → Prop} (h : ¬ ∃ a, P a) : pick P = none := by
  unfold pick; rw [dite_eq_right h]

/-- The engine's view, read off the relative set. -/
noncomputable def viewS (g : GridKind) (Φ : ℕ) (v : Node) (s : Set (Node × Fin k)) (u : Node) :
    Option (Fin k) :=
  pick fun c => (u, c) ∈ s ∧ Reach g Φ v (v + u) ∧ ¬ ∃ x ∈ s, Between x.1 u

/-- The step along which a robot that sees nobody is sent. -/
def bdir : GridKind → Node → Node
  | .tri, v => if v.1 % 2 = 0 then (1, 0) else (-1, 0)
  | .hex, v => if (v.1 + v.2) % 3 = 0 then (1, 1) else (-1, -1)

/-- The cell of a node: the first node of its edge. -/
def cellOf : GridKind → Node → Node
  | .tri, v => if v.1 % 2 = 0 then v else v - (1, 0)
  | .hex, v => if (v.1 + v.2) % 3 = 2 then v - (1, 1) else v

/-- The output of the rule under the frame `f`. -/
noncomputable def outS (g : GridKind) (Φ : ℕ) (T : (Node → Option (Fin k)) → Node × Fin k)
    (v : Node) (s : Set (Node × Fin k)) (f : IT) : Node × Fin k :=
  T (fun u => viewS g Φ v s (act (inv f) u))

/-- The frames the adversary may choose. -/
def Good (g : GridKind) (Φ : ℕ) (T : (Node → Option (Fin k)) → Node × Fin k)
    (v : Node) (s : Set (Node × Fin k)) (f : IT) : Prop :=
  Adm g v f ∧ ((∀ x ∈ s, x.1 = 0) → N0 g (outS g Φ T v s f).1 →
    act (inv f) (outS g Φ T v s f).1 = bdir g v)

/-- The adversary's frame. -/
noncomputable def frame (g : GridKind) (Φ : ℕ) (T : (Node → Option (Fin k)) → Node × Fin k)
    (v : Node) (s : Set (Node × Fin k)) : IT :=
  (pick (Good g Φ T v s)).getD (0, false)

open Classical in
/-- The displacement of a robot against the adversary. -/
noncomputable def disp (g : GridKind) (Φ : ℕ) (T : (Node → Option (Fin k)) → Node × Fin k)
    (v : Node) (s : Set (Node × Fin k)) : Node :=
  if IsNode g v ∧ N0 g (outS g Φ T v s (frame g Φ T v s)).1 then
    act (inv (frame g Φ T v s)) (outS g Φ T v s (frame g Φ T v s)).1 else 0

theorem isNode_add {g : GridKind} {w : Node} (hw : InL w) (v : Node) :
    IsNode g (v + w) ↔ IsNode g v := by
  obtain ⟨h1, h2⟩ := hw
  cases g <;> simp only [IsNode, Prod.fst_add, Prod.snd_add]
  omega

theorem nbrOff_add {g : GridKind} {w : Node} (hw : InL w) (v d : Node) :
    NbrOff g (v + w) d ↔ NbrOff g v d := by
  unfold NbrOff
  rw [isNode_add hw, show v + w + d = v + d + w by abel, isNode_add hw]

theorem adm_add {g : GridKind} {w : Node} (hw : InL w) (v : Node) : Adm g (v + w) = Adm g v := by
  funext f
  simp only [Adm, nbrOff_add hw]

theorem reach_add {g : GridKind} {w : Node} (hw : InL w) {n : ℕ} {v u : Node}
    (h : Reach g n v u) : Reach g n (v + w) (u + w) := by
  induction h with
  | here => exact .here
  | @step n v x u ha _ ih =>
    refine .step ?_ ih
    unfold Adj at *
    rw [show x + w - (v + w) = x - v by abel, nbrOff_add hw]
    exact ha

theorem reach_add_iff {g : GridKind} {w : Node} (hw : InL w) {n : ℕ} {v u : Node} :
    Reach g n (v + w) (v + w + u) ↔ Reach g n v (v + u) := by
  constructor
  · intro h
    have := reach_add hw.neg h
    rwa [show v + w + -w = v by abel, show v + w + u + -w = v + u by abel] at this
  · intro h
    have := reach_add hw h
    rwa [show v + u + w = v + w + u by abel] at this

theorem viewS_add {g : GridKind} {Φ : ℕ} {w : Node} (hw : InL w) (v : Node)
    (s : Set (Node × Fin k)) : viewS g Φ (v + w) s = viewS g Φ v s := by
  funext u
  simp only [viewS, reach_add_iff hw]

theorem bdir_add {g : GridKind} {w : Node} (hw : InL w) (v : Node) : bdir g (v + w) = bdir g v := by
  obtain ⟨h1, h2⟩ := hw
  cases g <;> simp only [bdir, Prod.fst_add, Prod.snd_add] <;>
    exact if_congr (by omega) rfl rfl

variable (g : GridKind) (Φ : ℕ) (T : (Node → Option (Fin k)) → Node × Fin k)

theorem outS_add {w : Node} (hw : InL w) (v : Node) (s : Set (Node × Fin k)) :
    outS g Φ T (v + w) s = outS g Φ T v s := by
  funext f; simp only [outS, viewS_add hw]

theorem good_add {w : Node} (hw : InL w) (v : Node) (s : Set (Node × Fin k)) :
    Good g Φ T (v + w) s = Good g Φ T v s := by
  funext f; simp only [Good, outS_add g Φ T hw, adm_add hw, bdir_add hw]

theorem frame_add {w : Node} (hw : InL w) (v : Node) (s : Set (Node × Fin k)) :
    frame g Φ T (v + w) s = frame g Φ T v s := by
  simp only [frame, good_add g Φ T hw]

theorem disp_add {w : Node} (hw : InL w) (v : Node) (s : Set (Node × Fin k)) :
    disp g Φ T (v + w) s = disp g Φ T v s := by
  unfold disp
  rw [frame_add g Φ T hw, outS_add g Φ T hw]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨(isNode_add hw v).1 h1.1, h1.2⟩ h2
  · exact absurd ⟨(isNode_add hw v).2 h2.1, h2.2⟩ h1
  · rfl

theorem act_eq_zero (f : IT) (u : Node) : act f u = 0 ↔ u = 0 := by
  have h0 : ∀ f, act f 0 = 0 := by
    rintro ⟨a, b⟩
    fin_cases a <;> cases b <;> simp [act, rotPow, rot, MobilityMatters.Assemble.LuminousInfGrid.refl]
  constructor
  · intro h
    have := act_inv_act f u
    rw [h, h0] at this
    exact this.symm
  · rintro rfl; exact h0 f

/-- A robot that sees nobody has the same view in every frame. -/
theorem outS_lone {v : Node} {s : Set (Node × Fin k)} (h : ∀ x ∈ s, x.1 = 0) (f f' : IT) :
    outS g Φ T v s f = outS g Φ T v s f' := by
  unfold outS
  congr 1
  funext u
  have hne : ∀ u, u ≠ 0 → viewS g Φ v s u = none := by
    intro u hu
    refine pick_none ?_
    rintro ⟨c, hc, -⟩
    exact hu (h _ hc)
  by_cases hu : u = 0
  · rw [(act_eq_zero _ u).2 hu, (act_eq_zero _ u).2 hu]
  · rw [hne _ (mt (act_eq_zero _ u).1 hu), hne _ (mt (act_eq_zero _ u).1 hu)]

/-- Every local move can be turned into the chosen step of the node. -/
theorem steer (v : Node) (hv : IsNode g v) (m : Node) (hm : N0 g m) :
    ∃ f, Adm g v f ∧ act (inv f) m = bdir g v := by
  obtain ⟨a, b⟩ := m
  cases g with
  | tri =>
    have : ∃ f : IT, act (inv f) (a, b) = bdir .tri v := by
      simp only [N0, triDir] at hm
      simp only [bdir]
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        split_ifs <;> decide
    obtain ⟨f, hf⟩ := this
    exact ⟨f, tri_adm_all v f, hf⟩
  | hex =>
    obtain ⟨x, y⟩ := v
    simp only [IsNode] at hv
    have adm0 : ∀ f : IT, (∀ d : Node, triDir d → ((d.1 + d.2) % 3 = 2 ↔ N0 .hex (act f d))) →
        (∀ d : Node, N0 .hex (act f d) → triDir d) → (x + y) % 3 = 0 → Adm .hex (x, y) f := by
      intro f h1 h2 h0 d
      constructor
      · rintro ⟨-, h, hd⟩
        refine (h1 d hd).1 ?_
        simp only [IsNode, Prod.fst_add, Prod.snd_add, triDir] at h hd ⊢
        omega
      · intro h
        have hd := h2 d h
        have := (h1 d hd).2 h
        refine ⟨by simp only [IsNode]; omega, ?_, hd⟩
        simp only [IsNode, Prod.fst_add, Prod.snd_add]
        omega
    have adm2 : ∀ f : IT, (∀ d : Node, triDir d → ((d.1 + d.2) % 3 = 1 ↔ N0 .hex (act f d))) →
        (∀ d : Node, N0 .hex (act f d) → triDir d) → (x + y) % 3 = 2 → Adm .hex (x, y) f := by
      intro f h1 h2 h0 d
      constructor
      · rintro ⟨-, h, hd⟩
        refine (h1 d hd).1 ?_
        simp only [IsNode, Prod.fst_add, Prod.snd_add, triDir] at h hd ⊢
        omega
      · intro h
        have hd := h2 d h
        have := (h1 d hd).2 h
        refine ⟨by simp only [IsNode]; omega, ?_, hd⟩
        simp only [IsNode, Prod.fst_add, Prod.snd_add]
        omega
    have hN : ∀ d : Node, N0 .hex d → triDir d := by
      intro d hd; simp only [N0, triDir] at *; omega
    have back : ∀ (f : IT) (d : Node), N0 .hex (act f d) → triDir d := by
      intro f d h
      have := triDir_act (inv f) _ (hN _ h)
      rwa [act_inv_act] at this
    have chk0 : ∀ f : IT, (∀ d ∈ ([(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] : List Node),
        ((d.1 + d.2) % 3 = 2 ↔ act f d ∈ ([(1,1),(-1,0),(0,-1)] : List Node))) →
        ∀ d : Node, triDir d → ((d.1 + d.2) % 3 = 2 ↔ N0 .hex (act f d)) := by
      rintro f h ⟨p, q⟩ hd
      have := h (p, q) (by simp only [triDir] at hd; simp; omega)
      rw [this]; simp [N0, Prod.ext_iff]
    have chk2 : ∀ f : IT, (∀ d ∈ ([(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] : List Node),
        ((d.1 + d.2) % 3 = 1 ↔ act f d ∈ ([(1,1),(-1,0),(0,-1)] : List Node))) →
        ∀ d : Node, triDir d → ((d.1 + d.2) % 3 = 1 ↔ N0 .hex (act f d)) := by
      rintro f h ⟨p, q⟩ hd
      have := h (p, q) (by simp only [triDir] at hd; simp; omega)
      rw [this]; simp [N0, Prod.ext_iff]
    by_cases h0 : (x + y) % 3 = 0
    · have : ∃ f : IT, (∀ d ∈ ([(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] : List Node),
        ((d.1 + d.2) % 3 = 2 ↔ act f d ∈ ([(1,1),(-1,0),(0,-1)] : List Node))) ∧
          act (inv f) (a, b) = (1, 1) := by
        simp only [N0] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      obtain ⟨f, h1, h2⟩ := this
      exact ⟨f, adm0 f (chk0 f h1) (back f) h0, by simp only [bdir, h0, ite_true, h2]⟩
    · have : ∃ f : IT, (∀ d ∈ ([(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)] : List Node),
        ((d.1 + d.2) % 3 = 1 ↔ act f d ∈ ([(1,1),(-1,0),(0,-1)] : List Node))) ∧
          act (inv f) (a, b) = (-1, -1) := by
        simp only [N0] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      obtain ⟨f, h1, h2⟩ := this
      exact ⟨f, adm2 f (chk2 f h1) (back f) (by omega), by simp only [bdir, h0, ite_false, h2]⟩

theorem frame_good (v : Node) (hv : IsNode g v) (s : Set (Node × Fin k)) :
    Good g Φ T v s (frame g Φ T v s) := by
  have h : ∃ f, Good g Φ T v s f := by
    by_cases hl : ∀ x ∈ s, x.1 = 0
    · by_cases hm : N0 g (outS g Φ T v s (0, false)).1
      · obtain ⟨f, h1, h2⟩ := steer g v hv _ hm
        exact ⟨f, h1, fun _ _ => by rw [outS_lone g Φ T hl f (0, false)]; exact h2⟩
      · obtain ⟨f, h1⟩ := adm_nonempty g v hv
        exact ⟨f, h1, fun _ h => absurd (by rwa [outS_lone g Φ T hl f (0, false)] at h) hm⟩
    · obtain ⟨f, h1⟩ := adm_nonempty g v hv
      exact ⟨f, h1, fun h => absurd h hl⟩
  obtain ⟨f, h1, h2⟩ := pick_spec h
  unfold frame
  rw [h1]; exact h2

theorem N0_triDir {d : Node} (h : N0 g d) : triDir d := by
  cases g
  · exact h
  · simp only [N0, triDir] at *; omega

theorem nm_triDir {d : Node} (h : triDir d) : nm d ≤ 1 := by
  rw [nm_le]; simp only [triDir] at h; omega

theorem disp_near (v : Node) (s : Set (Node × Fin k)) : nm (disp g Φ T v s) ≤ 1 := by
  unfold disp
  split_ifs with h
  · exact nm_triDir (triDir_act _ _ (N0_triDir g h.2))
  · simp [nm]

theorem cellOf_near (v : Node) : nm (cellOf g v - v) ≤ 1 := by
  rw [nm_le]
  cases g <;> simp only [cellOf] <;> split_ifs <;> simp

theorem cellOf_disp (v : Node) (s : Set (Node × Fin k)) (h : ∀ x ∈ s, x.1 = 0) :
    cellOf g (v + disp g Φ T v s) = cellOf g v := by
  unfold disp
  split_ifs with hn
  · rw [(frame_good g Φ T v hn.1 s).2 h hn.2]
    obtain ⟨x, y⟩ := v
    cases g with
    | tri =>
      simp only [bdir, cellOf]
      by_cases hx : x % 2 = 0
      · have : (x + 1) % 2 ≠ 0 := by omega
        simp [hx, this]
      · have : (x + -1) % 2 = 0 := by omega
        simp [hx, this, sub_eq_add_neg]
    | hex =>
      have hv := hn.1
      simp only [IsNode] at hv
      simp only [bdir, cellOf]
      by_cases hx : (x + y) % 3 = 0
      · have : (x + 1 + (y + 1)) % 3 = 2 := by omega
        simp [hx, this]
      · have h2 : (x + y) % 3 = 2 := by omega
        have : ¬ (x + -1 + (y + -1)) % 3 = 2 := by omega
        simp [h2, this, sub_eq_add_neg]
  · rw [add_zero]

/-- The engine against the adversary, as a local periodic system. -/
noncomputable def sys (ι : Type) : Sys ι (Fin k) where
  R := Φ
  R0 := by positivity
  step G C i := ((C i).1 + disp g Φ T (C i).1 (rel Φ G C i),
    (outS g Φ T (C i).1 (rel Φ G C i) (frame g Φ T (C i).1 (rel Φ G C i))).2)
  cell := cellOf g
  loc := by
    intro G G' C C' i hi h1 h2
    have : rel Φ G C i = rel Φ G' C' i := by
      ext x
      constructor
      · rintro ⟨hx, j, hj, e1, e2⟩
        obtain ⟨h3, h4⟩ := h1 j hj (by rw [e1]; exact hx)
        exact ⟨hx, j, h3, by rw [← h4, ← hi]; exact e1, by rw [← h4]; exact e2⟩
      · rintro ⟨hx, j, hj, e1, e2⟩
        obtain ⟨h3, h4⟩ := h2 j hj (by rw [e1]; exact hx)
        exact ⟨hx, j, h3, by rw [← h4, hi]; exact e1, by rw [← h4]; exact e2⟩
    rw [this, hi]
  equi := by
    intro G C w i hw
    have : rel Φ G (fun j => sh w (C j)) i = rel Φ G C i := by
      simp only [rel, sh_fst, sh_snd, add_sub_add_right_eq_sub]
    simp only [this, sh_fst, disp_add g Φ T hw, outS_add g Φ T hw, frame_add g Φ T hw]
    simp only [sh]
    rw [add_right_comm]
  speed := by
    intro G C i
    simpa using disp_near g Φ T (C i).1 (rel Φ G C i)
  cell_near := cellOf_near g
  lone := by
    intro G C i h
    refine cellOf_disp g Φ T _ _ ?_
    rintro x ⟨hx, j, hj, e1, -⟩
    by_cases hji : j = i
    · rw [← e1, hji, sub_self]
    · have := h j hj hji
      rw [e1] at this
      omega

theorem reach_nm {n : ℕ} {v u : Node} (h : Reach g n v u) : nm (u - v) ≤ n := by
  induction h with
  | here => rw [nm_self]; positivity
  | step ha _ ih =>
    have := nm_triDir ha.2.2
    simp only [nm_le, Prod.fst_sub, Prod.snd_sub] at *
    push_cast
    omega

theorem between_nm {w u : Node} {c : ℤ} (h : Between w u) (hu : nm u ≤ c) : nm w ≤ c := by
  obtain ⟨-, -, -, -, -, h1, h2⟩ := h
  exact max_le (h1.trans ((le_max_left _ _).trans hu)) (h2.trans ((le_max_right _ _).trans hu))

/-- On distinct nodes the engine's view is the view of the relative set. -/
theorem view_eq {r : ℕ} {C : Fin r → Node × Fin k} (hC : Function.Injective fun i => (C i).1)
    (i : Fin r) : view g Φ C (C i).1 = viewS g Φ (C i).1 (rel Φ Finset.univ C i) := by
  funext u
  have hiff : (∃ j, (C j).1 = (C i).1 + u ∧ Reach g Φ (C i).1 ((C i).1 + u) ∧
      ¬ ∃ j', Between ((C j').1 - (C i).1) u) ↔
      ∃ c, (u, c) ∈ rel Φ Finset.univ C i ∧ Reach g Φ (C i).1 ((C i).1 + u) ∧
        ¬ ∃ x ∈ rel Φ Finset.univ C i, Between x.1 u := by
    constructor
    · rintro ⟨j, h1, h2, h3⟩
      have hu : nm u ≤ Φ := by simpa using reach_nm g h2
      refine ⟨(C j).2, ⟨hu, j, Finset.mem_univ _, by rw [h1]; simp, rfl⟩, h2, ?_⟩
      rintro ⟨x, ⟨-, j', -, e, -⟩, hb⟩
      exact h3 ⟨j', by rw [e]; exact hb⟩
    · rintro ⟨c, ⟨-, j, -, h1, -⟩, h2, h3⟩
      have hu : nm u ≤ Φ := by simpa using reach_nm g h2
      have h1 : (C j).1 - (C i).1 = u := h1
      refine ⟨j, by rw [← h1]; simp, h2, ?_⟩
      rintro ⟨j', hb⟩
      exact h3 ⟨((C j').1 - (C i).1, (C j').2),
        ⟨between_nm hb hu, j', Finset.mem_univ _, rfl, rfl⟩, hb⟩
  by_cases h : ∃ j, (C j).1 = (C i).1 + u ∧ Reach g Φ (C i).1 ((C i).1 + u) ∧
      ¬ ∃ j', Between ((C j').1 - (C i).1) u
  · obtain ⟨c, h1, ⟨⟨-, j, -, e2, e3⟩, -⟩⟩ := pick_spec (hiff.1 h)
    unfold view viewS
    rw [dite_eq_left h, h1]
    congr 1
    have e1 := (Classical.choose_spec h).1
    have : Classical.choose h = j := hC (by
      show (C (Classical.choose h)).1 = (C j).1
      have e2 : (C j).1 - (C i).1 = u := e2
      rw [e1, ← e2]; simp)
    rw [this]; exact e3
  · unfold view viewS
    rw [dite_eq_right h, pick_none (mt hiff.2 h)]

end Engine

section Bridge

variable {g : GridKind}

/-- The run of the engine against the adversary. -/
noncomputable def advRun (Φ : ℕ) (alg : InfGridAlgo g) :
    ℕ → Fin alg.robots → Node × Fin alg.colours
  | 0 => alg.start
  | t + 1 => fun i => move Φ alg (advRun Φ alg t) i
      (frame g Φ alg.rule (advRun Φ alg t i).1 (rel Φ Finset.univ (advRun Φ alg t) i))

/-- The schedule of the adversary. -/
noncomputable def advSched (Φ : ℕ) (alg : InfGridAlgo g) (t : ℕ) (i : Fin alg.robots) : IT :=
  frame g Φ alg.rule (advRun Φ alg t i).1 (rel Φ Finset.univ (advRun Φ alg t) i)

theorem run_adv (Φ : ℕ) (alg : InfGridAlgo g) (t : ℕ) :
    run Φ alg (advSched Φ alg) t = advRun Φ alg t := by
  induction t with
  | zero => rfl
  | succ t ih => funext i; simp only [run, advRun, ih]; rfl

theorem advRun_node (Φ : ℕ) (alg : InfGridAlgo g) (t : ℕ) (i : Fin alg.robots) :
    IsNode g (advRun Φ alg t i).1 := by
  induction t generalizing i with
  | zero => exact alg.start_node i
  | succ t ih => exact move_isNode Φ alg _ i _ (ih i) (frame_good g Φ alg.rule _ (ih i) _).1

theorem advSched_adm (Φ : ℕ) (alg : InfGridAlgo g) : SchedAdm Φ alg (advSched Φ alg) := by
  intro t i
  rw [run_adv]
  exact (frame_good g Φ alg.rule _ (advRun_node Φ alg t i) _).1

theorem advRun_inj {Φ : ℕ} {alg : InfGridAlgo g} (h : Solves Φ alg) (t : ℕ) :
    Function.Injective fun i => (advRun Φ alg t i).1 := by
  cases t with
  | zero => exact alg.start_inj
  | succ t =>
    intro i j hij
    by_contra hne
    have := h.2 _ (advSched_adm Φ alg) t
    rw [run_adv] at this
    exact this ⟨i, j, hne, _, _, (frame_good g Φ alg.rule _ (advRun_node Φ alg t i) _).1,
      (frame_good g Φ alg.rule _ (advRun_node Φ alg t j) _).1, Or.inl hij⟩

theorem advRun_eq {Φ : ℕ} {alg : InfGridAlgo g} (h : Solves Φ alg) (t : ℕ) :
    advRun Φ alg t = (sys g Φ alg.rule (Fin alg.robots)).run Finset.univ alg.start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    have hv := view_eq g Φ (advRun_inj h t) i
    have hn := advRun_node Φ alg t i
    have ho : ∀ f, out Φ alg (advRun Φ alg t) i f = outS g Φ alg.rule (advRun Φ alg t i).1
        (rel Φ Finset.univ (advRun Φ alg t) i) f := by
      intro f; unfold out outS; rw [hv]
    simp only [Sys.run]
    rw [← ih]
    simp only [advRun, move, sys, disp]
    by_cases hN : N0 g (outS g Φ alg.rule (advRun Φ alg t i).1
        (rel Φ Finset.univ (advRun Φ alg t) i) (frame g Φ alg.rule (advRun Φ alg t i).1
          (rel Φ Finset.univ (advRun Φ alg t) i))).1
    · have hN' := hN
      rw [← ho] at hN'
      simp only [hN, hn, and_self, ite_true, ho]
    · have hN' := hN
      rw [← ho] at hN'
      simp only [hN, and_false, ite_false, ho]

end Bridge

/-! ## The theorem and the rows -/

/-- **[Babicky2026Infinite], Theorem 1 (p. 7)** on the triangular and hexagonal grids: at most four
robots do not explore the infinite grid, for every visibility radius and number of colours. -/
theorem four_robots_fail (g : GridKind) (Φ : ℕ) (alg : InfGridAlgo g) (hr : alg.robots < 5) :
    ¬ Solves Φ alg := by
  intro h
  obtain ⟨α, β, h0, c, hc⟩ := conf_le_four (sys g Φ alg.rule (Fin alg.robots))
    (by rw [Fintype.card_fin]; omega) alg.start
  have hpos : 1 ≤ α * α + β * β := by
    rcases h0 with h0 | h0
    · nlinarith [mul_self_pos.2 h0, mul_self_nonneg β]
    · nlinarith [mul_self_pos.2 h0, mul_self_nonneg α]
  obtain ⟨t, i, ht⟩ := h.1 _ (advSched_adm Φ alg)
    (6 * (-(|c| + 1) * α), 6 * (-(|c| + 1) * β)) (by cases g <;> simp only [IsNode]; omega)
  rw [run_adv, advRun_eq h] at ht
  have h1 := hc t i
  rw [ht] at h1
  have h2 : dt α β (6 * (-(|c| + 1) * α), 6 * (-(|c| + 1) * β))
      = -(6 * (|c| + 1) * (α * α + β * β)) := by simp only [dt]; ring
  rw [h2] at h1
  have h3 := neg_abs_le c
  have h4 := abs_nonneg c
  nlinarith [mul_le_mul_of_nonneg_left hpos (by positivity : 0 ≤ 6 * (|c| + 1))]

open MobilityMatters.Formalization

/-- The bound in every model of the engine. -/
theorem needs_five (asm : Assumptions) (g : GridKind) (Φ : ℕ) (obl : Bool) :
    Needs (paperModel asm g Φ obl) (fun alg _ => (paperModel asm g Φ obl).agents alg) 5 :=
  fun alg _ _ hr => four_robots_fail g Φ (toAlgo g obl alg) hr

/-- [Babicky2026Infinite], Theorem 1 (p. 7), for the variant `inftri_fsync_visit`. -/
theorem lb_inftri_fsync_visit :
    Claims.exploration_luminous.obligation_lb_Babicky2026Infinite_inftri_fsync_visit_0_at_model :=
  needs_five _ _ _ _

/-- [Babicky2026Infinite], Theorem 1 (p. 7), for the variant `inftri_fsync_visit_phi2`. -/
theorem lb_inftri_fsync_visit_phi2 :
    Claims.exploration_luminous.obligation_lb_Babicky2026Infinite_inftri_fsync_visit_phi2_0_at_model :=
  needs_five _ _ _ _

/-- [Babicky2026Infinite], Theorem 1 (p. 7), for the variant `inftri_oblivious_fsync_visit_phi2`. -/
theorem lb_inftri_oblivious_fsync_visit_phi2 :
    Claims.exploration_luminous.obligation_lb_Babicky2026Infinite_inftri_oblivious_fsync_visit_phi2_0_at_model :=
  needs_five _ _ _ _

/-- [Babicky2026Infinite], Theorem 1 (p. 7), for the variant `infhex_fsync_visit`. -/
theorem lb_infhex_fsync_visit :
    Claims.exploration_luminous.obligation_lb_Babicky2026Infinite_infhex_fsync_visit_0_at_model :=
  needs_five _ _ _ _

/-- [Babicky2026Infinite], Theorem 1 (p. 7), for the variant `infhex_fsync_visit_phi2`. -/
theorem lb_infhex_fsync_visit_phi2 :
    Claims.exploration_luminous.obligation_lb_Babicky2026Infinite_infhex_fsync_visit_phi2_0_at_model :=
  needs_five _ _ _ _

/-- [Babicky2026Infinite], Theorem 1 (p. 7), for the variant `infhex_oblivious_fsync_visit_phi3`. -/
theorem lb_infhex_oblivious_fsync_visit_phi3 :
    Claims.exploration_luminous.obligation_lb_Babicky2026Infinite_infhex_oblivious_fsync_visit_phi3_0_at_model :=
  needs_five _ _ _ _

end MobilityMatters.Survey.ExplorationLuminous.Rows.InfiniteGridLower
