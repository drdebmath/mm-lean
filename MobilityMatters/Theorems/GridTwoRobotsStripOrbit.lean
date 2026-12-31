module

public import MobilityMatters.Theorems.GridTwoRobotsStripNF

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-!
# The strip lemma, part 4: the orbit of the normal forms (Lemmas 5 and 6)

**Linkage to the survey (artifact audit, hub task 329).**  Class: a supporting lemma file of the
chain to `GridTwoRobotsTheorem` (row `open_grid_fsync_stop_exploration_luminous_0`); imported by
`GridTwoRobotsStrip`.  Proves no row itself.  Reachable (root import).

The adversary of the strip, on normal forms (`GridTwoRobotsStripNF.lean`).

* **The frames on a normal form** (`π0`): the frames `Fr` of the depth invariant for a pair
  off the boundary (`GridTwoRobotsStripDepth.lean`), the canonical frames otherwise.
* **The dynamics of the normal forms** (`Φ`): one round, then the normal form; a **terminal**
  configuration (`Term`: distance at least 6, or rows off the boundary and distance at least
  2, where the freezes of Lemmas 2 and 3 apply) is a fixed point.  `eF` is the move of the first
  robot's column, `flF` the reflection of the normal form, `symF` the symmetric normal forms
  (terminal, or both robots in one column).
* **Lemma 5 on the orbit** (`orbit_inv`, `asym_band`): along the orbit of a start near a wall,
  the depth invariant holds, so every asymmetric normal form of the orbit is in the band of
  depth `Hm`.
* **The finite set** (`Bset`, `mem_Bset`): the normal forms in the band, at distance at most 5;
  their number `card (Param ..)` does not depend on the grid.
* **Lemma 6 on the orbit** (`window_orbit`): with the mirror bits of `GridTwoRobotsWindow`,
  every symmetric normal form of the run is within `card (Param ..) + 1` columns of the start.
-/

namespace MobilityMatters.Theorems.GridTwoRobotsStripOrbit

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir syms nbrPos Move)
open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsGlobal
open MobilityMatters.Theorems.GridTwoRobotsCentre (dist_stepG St kap)
open MobilityMatters.Theorems.GridTwoRobotsSym
open MobilityMatters.Theorems.GridTwoRobotsIso
open MobilityMatters.Theorems.GridTwoRobotsWindow
open MobilityMatters.Theorems.GridTwoRobotsStripDepth
open MobilityMatters.Theorems.GridTwoRobotsStripNF

local notation "gdist" => GridTwoRobotsGlobal.dist

section Orbit
variable (alg : GridAlgo) (i0 i1 : Fin alg.robots) (N : ℕ) (K : ℤ)

/-- Both rows off the boundary. -/
def RowsIn (c : GConfig alg.colours alg.robots) : Prop :=
  (1 ≤ (c i0).pos.1 ∧ (c i0).pos.1 + 2 ≤ N) ∧ (1 ≤ (c i1).pos.1 ∧ (c i1).pos.1 + 2 ≤ N)

/-- **A terminal configuration**: the freezes apply. -/
def Term (c : GConfig alg.colours alg.robots) : Prop :=
  6 ≤ gdist (c i0).pos (c i1).pos ∨ (RowsIn alg i0 i1 N c ∧ 2 ≤ gdist (c i0).pos (c i1).pos)

open Classical in
/-- **The frames on a normal form.** -/
noncomputable def π0 (z : GConfig alg.colours alg.robots) : Fin alg.robots → Dir → Dir :=
  if FreeR alg i0 i1 N z then Fr alg i0 i1 N K z else fun i => canonFrameG (nbhdG N N z (z i).pos)

/-- One round from a normal form. -/
noncomputable def stepZ (z : GConfig alg.colours alg.robots) : GConfig alg.colours alg.robots :=
  stepG alg N N (π0 alg i0 i1 N K z) z

open Classical in
/-- **The dynamics of the normal forms.** -/
noncomputable def Φ (z : GConfig alg.colours alg.robots) : GConfig alg.colours alg.robots :=
  if Term alg i0 i1 N z then z else nf i0 i1 (stepZ alg i0 i1 N K z)

open Classical in
/-- The move of the first robot's column. -/
noncomputable def eF (z : GConfig alg.colours alg.robots) : ℤ :=
  if Term alg i0 i1 N z then 0 else ((stepZ alg i0 i1 N K z i0).pos.2 : ℤ) - (z i0).pos.2

open Classical in
/-- The reflection of the next normal form. -/
noncomputable def flF (z : GConfig alg.colours alg.robots) : Bool :=
  if Term alg i0 i1 N z then false else flipOf i0 i1 (stepZ alg i0 i1 N K z)

/-- The symmetric normal forms (terminal, or both robots in one column). -/
def symF (z : GConfig alg.colours alg.robots) : Prop :=
  Term alg i0 i1 N z ∨ (z i0).pos.2 = (z i1).pos.2

/-- For every configuration `z`, the first robot's column move `eF alg i0 i1 N K z` is at most one column: it is `0` when `Term alg i0 i1 N z` holds, and otherwise the difference of the `i0` column after `stepZ alg i0 i1 N K z` and the `i0` column of `z`. -/
lemma eF_bound (z : GConfig alg.colours alg.robots) : |eF alg i0 i1 N K z| ≤ 1 := by
  unfold eF
  split
  · simp
  · have := dist_stepG alg N N (π0 alg i0 i1 N K z) z i0
    unfold GridTwoRobotsGlobal.dist at this
    unfold stepZ
    rw [abs_le]; constructor <;> omega

/-- If `h : Term alg i0 i1 N z`, then `Φ alg i0 i1 N K z = z`: a terminal configuration is a fixed point of `Φ`. -/
lemma Φ_term (z : GConfig alg.colours alg.robots) (h : Term alg i0 i1 N z) :
    Φ alg i0 i1 N K z = z := by unfold Φ; rw [if_pos h]

/-- If `h : ¬ Term alg i0 i1 N z`, then `Φ alg i0 i1 N K z = nf i0 i1 (stepZ alg i0 i1 N K z)`: a non-terminal configuration moves by one round with `stepZ` and is then put in normal form with `nf`. -/
lemma Φ_nonterm (z : GConfig alg.colours alg.robots) (h : ¬ Term alg i0 i1 N z) :
    Φ alg i0 i1 N K z = nf i0 i1 (stepZ alg i0 i1 N K z) := by unfold Φ; rw [if_neg h]

variable (h01 : i0 ≠ i1) (hall : ∀ x, x = i0 ∨ x = i1)
include h01 hall

/-- A normal form: the first robot in column 3, the second to its east. -/
def Normal (z : GConfig alg.colours alg.robots) : Prop :=
  (z i0).pos.2 = 3 ∧ 3 ≤ (z i1).pos.2

omit h01 hall in
/-- If `h : Normal alg i0 i1 z`, that is, the `i0` column is `3` and the `i1` column is at least `3`, then `Φ alg i0 i1 N K z` is again `Normal`: a terminal `z` is unchanged, and a non-terminal `z` is replaced by its normal form. -/
lemma normal_Φ (z : GConfig alg.colours alg.robots) (h : Normal alg i0 i1 z) :
    Normal alg i0 i1 (Φ alg i0 i1 N K z) := by
  unfold Φ; split
  · exact h
  · exact ⟨nf_col0 i0 i1 _, nf_col1 i0 i1 _⟩

omit h01 hall in
/-- If `h : Normal alg i0 i1 z`, then every iterate `(Φ alg i0 i1 N K)^[t] z`, for every `t`, is `Normal`. This follows by induction on `t` from `normal_Φ`. -/
lemma normal_iter (z : GConfig alg.colours alg.robots) (h : Normal alg i0 i1 z) :
    ∀ t, Normal alg i0 i1 ((Φ alg i0 i1 N K)^[t] z) := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact normal_Φ alg i0 i1 N K _ ih

omit h01 hall in
/-- `FreeR alg i0 i1 N z` holds exactly when both robots are off the boundary, `RowsIn alg i0 i1 N z`, and their grid distance satisfies `gdist (z i0).pos (z i1).pos ≤ 1`. -/
lemma freeR_rowsIn (z : GConfig alg.colours alg.robots) :
    FreeR alg i0 i1 N z ↔ RowsIn alg i0 i1 N z ∧ gdist (z i0).pos (z i1).pos ≤ 1 := by
  unfold FreeR RowsIn; tauto

omit h01 hall in
/-- A configuration that is neither terminal nor a pair off the boundary has a robot on the
north or south row. -/
lemma nonterm_wall (z : GConfig alg.colours alg.robots) (ht : ¬ Term alg i0 i1 N z)
    (hf : ¬ FreeR alg i0 i1 N z) : ¬ RowsIn alg i0 i1 N z ∧ gdist (z i0).pos (z i1).pos ≤ 5 := by
  unfold Term at ht; rw [freeR_rowsIn] at hf
  push Not at ht hf
  refine ⟨fun h => ?_, by omega⟩
  have := hf h; have := ht.2 h; omega

omit h01 hall in
/-- If `hr : ¬ RowsIn alg i0 i1 N z`, so some robot is on the boundary rows, and `hd : gdist (z i0).pos (z i1).pos ≤ 5`, then for every `h` with `hh : 5 ≤ h`, both row coordinates lie in the band: `Band N h ((z i0).pos.1 : ℤ)` and `Band N h ((z i1).pos.1 : ℤ)`. -/
lemma wall_rows (z : GConfig alg.colours alg.robots) (hr : ¬ RowsIn alg i0 i1 N z)
    (hd : gdist (z i0).pos (z i1).pos ≤ 5) (h : ℤ) (hh : 5 ≤ h) :
    Band N h ((z i0).pos.1 : ℤ) ∧ Band N h ((z i1).pos.1 : ℤ) := by
  unfold RowsIn at hr; unfold GridTwoRobotsGlobal.dist at hd; unfold Band
  constructor <;> omega

omit h01 hall in
/-- If `hR : Rel i0 c z o`, terminality is the same for `c` and `z`: `Term alg i0 i1 N c ↔ Term alg i0 i1 N z`. The relation preserves the grid distance and the row coordinates of `i0` and `i1`, hence both disjuncts defining `Term`. -/
lemma term_rel {c z : GConfig alg.colours alg.robots} {o : Bool} (hR : Rel i0 c z o) :
    Term alg i0 i1 N c ↔ Term alg i0 i1 N z := by
  unfold Term RowsIn
  rw [rel_dist alg i0 i1 hR, (hR i0).1, (hR i1).1]

/-! ## Lemma 5 on the orbit -/

variable (Hm : ℤ) (hK : K = (Fintype.card (St alg.colours) : ℤ) + 1)
  (hN : 2 * Hm + 2 < (N : ℤ)) (hH6 : 6 + K ≤ Hm)
include hK hN hH6

/-- **One step of the orbit keeps the depth invariant.** -/
lemma inv_Φ (z : GConfig alg.colours alg.robots) (hz : Normal alg i0 i1 z)
    (hI : GridTwoRobotsStripDepth.Inv alg i0 i1 N Hm z) :
    GridTwoRobotsStripDepth.Inv alg i0 i1 N Hm (Φ alg i0 i1 N K z) := by
  by_cases ht : Term alg i0 i1 N z
  · rw [Φ_term alg i0 i1 N K z ht]; exact hI
  rw [Φ_nonterm alg i0 i1 N K z ht]
  set y := stepZ alg i0 i1 N K z with hy
  rw [← rel_inv alg i0 i1 N Hm (rel_nf i0 i1 hall y)]
  by_cases hf : FreeR alg i0 i1 N z
  · have hy' : y = stepG alg N N (Fr alg i0 i1 N K z) z := by
      rw [hy]; unfold stepZ π0; rw [if_pos hf]
    rw [hy']
    have hd := hf.2.2
    have hc : ColOK alg N z := by
      intro i
      unfold GridTwoRobotsGlobal.dist at hd
      have := hz.1; have := hz.2
      rcases hall i with rfl | rfl <;> constructor <;> omega
    exact inv_step alg i0 i1 N K h01 hall Hm hK hN z hf hc hI
  · obtain ⟨hr, hd⟩ := nonterm_wall alg i0 i1 N z ht hf
    have hb := (wall_rows alg i0 i1 N z hr hd 5 le_rfl).1
    have hm := dist_stepG alg N N (π0 alg i0 i1 N K z) z i0
    apply inv_entry alg i0 i1 N K h01 hall Hm 6 hK (by omega)
    unfold Band at hb ⊢
    unfold GridTwoRobotsGlobal.dist at hm
    rw [hy]; unfold stepZ
    omega

/-- **Lemma 5 on the orbit.** -/
theorem orbit_inv (d0 : ℤ) (hd0 : d0 + K ≤ Hm) (z0 : GConfig alg.colours alg.robots)
    (hz0 : Normal alg i0 i1 z0) (hb : Band N d0 ((z0 i0).pos.1 : ℤ)) :
    ∀ t, GridTwoRobotsStripDepth.Inv alg i0 i1 N Hm ((Φ alg i0 i1 N K)^[t] z0) := by
  intro t
  induction t with
  | zero => exact inv_entry alg i0 i1 N K h01 hall Hm d0 hK hd0 z0 hb
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact inv_Φ alg i0 i1 N K h01 hall Hm hK hN hH6 _ (normal_iter alg i0 i1 N K z0 hz0 t) ih

/-- **An asymmetric normal form is in the band.** -/
lemma asym_band (z : GConfig alg.colours alg.robots)
    (hI : GridTwoRobotsStripDepth.Inv alg i0 i1 N Hm z) (hs : ¬ symF alg i0 i1 N z) :
    Band N Hm ((z i0).pos.1 : ℤ) ∧ Band N Hm ((z i1).pos.1 : ℤ) := by
  unfold symF at hs
  push Not at hs
  obtain ⟨ht, hc⟩ := hs
  by_cases hf : FreeR alg i0 i1 N z
  · have hd := hf.2.2
    unfold GridTwoRobotsGlobal.dist at hd
    have hH : Horiz alg i0 i1 z := ⟨by omega, hc⟩
    have := (hI hf).1 hH
    exact ⟨this, by rw [← hH.1]; exact this⟩
  · obtain ⟨hr, hd⟩ := nonterm_wall alg i0 i1 N z ht hf
    exact wall_rows alg i0 i1 N z hr hd Hm (by omega)

end Orbit

/-! ## The finite set of the asymmetric normal forms -/

section Fin
variable (alg : GridAlgo) (i0 i1 : Fin alg.robots) (N H : ℕ)

/-- The parameters of a normal form in the band: for each robot, the wall and the depth; the
column of the second robot; the colours. -/
abbrev Param (k H : ℕ) := Bool × Fin H × Bool × Fin H × Fin 6 × Fin k × Fin k

/-- The row at depth `j` from the wall selected by `b`: `rowOf N false j = j`, measured from the low wall, and `rowOf N true j = N - 1 - j`, measured from the high wall. -/
def rowOf (b : Bool) (j : ℕ) : ℕ := if b then N - 1 - j else j

open Classical in
/-- The normal form of the parameters. -/
noncomputable def mkZ (p : Param alg.colours H) : GConfig alg.colours alg.robots := fun i =>
  if i = i0 then ⟨(rowOf N p.1 p.2.1, 3), p.2.2.2.2.2.1⟩
  else ⟨(rowOf N p.2.2.1 p.2.2.2.1, 3 + p.2.2.2.2.1), p.2.2.2.2.2.2⟩

open Classical in
/-- **The normal forms in the band.** -/
noncomputable def Bset : Finset (GConfig alg.colours alg.robots) :=
  (Finset.univ : Finset (Param alg.colours H)).image (mkZ alg i0 N H)

/-- The finite set `Bset alg i0 N H` has at most `Fintype.card (Param alg.colours H)` elements. `Bset` is the image of the finite type of parameters `Param alg.colours H` under `mkZ`, so the bound comes from the number of parameters and does not count the grid itself. -/
lemma card_Bset : (Bset alg i0 N H).card ≤ Fintype.card (Param alg.colours H) := by
  classical
  unfold Bset
  exact (Finset.card_image_le).trans (by simp)

variable (hall : ∀ x, x = i0 ∨ x = i1) (h01 : i0 ≠ i1)

/-- If `q < N`, `Hm < H`, and `hb : Band N Hm (q : ℤ)`, then the row `q` is represented by some wall choice `b : Bool` and depth `j : Fin H` with `rowOf N b j = q`: the low wall when `(q : ℤ) ≤ Hm`, and the high wall otherwise. -/
lemma row_param (q : ℕ) (hq : q < N) (Hm : ℤ) (hH : Hm < H) (hb : Band N Hm (q : ℤ)) :
    ∃ (b : Bool) (j : Fin H), rowOf N b j = q := by
  unfold Band at hb
  by_cases h : (q : ℤ) ≤ Hm
  · exact ⟨false, ⟨q, by omega⟩, rfl⟩
  · exact ⟨true, ⟨N - 1 - q, by omega⟩, by simp only [rowOf, ↓reduceIte]; omega⟩

include hall h01 in
/-- If `hH : Hm < H`, `hz : Normal alg i0 i1 z`, `hd : gdist (z i0).pos (z i1).pos ≤ 5`, both row coordinates satisfy `hq0 : (z i0).pos.1 < N` and `hq1 : (z i1).pos.1 < N`, and both lie in the band, `hb0 : Band N Hm ((z i0).pos.1 : ℤ)` and `hb1 : Band N Hm ((z i1).pos.1 : ℤ)`, then `z ∈ Bset alg i0 N H`. The parameters are obtained from `row_param` for the two rows, together with the second robot's column offset and the two colours. -/
lemma mem_Bset (z : GConfig alg.colours alg.robots) (Hm : ℤ) (hH : Hm < H)
    (hz : Normal alg i0 i1 z) (hd : gdist (z i0).pos (z i1).pos ≤ 5)
    (hq0 : (z i0).pos.1 < N) (hq1 : (z i1).pos.1 < N)
    (hb0 : Band N Hm ((z i0).pos.1 : ℤ)) (hb1 : Band N Hm ((z i1).pos.1 : ℤ)) :
    z ∈ Bset alg i0 N H := by
  classical
  obtain ⟨b0, j0, e0⟩ := row_param N H _ hq0 Hm hH hb0
  obtain ⟨b1, j1, e1⟩ := row_param N H _ hq1 Hm hH hb1
  unfold Bset
  rw [Finset.mem_image]
  have hδ : (z i1).pos.2 - 3 < 6 := by unfold GridTwoRobotsGlobal.dist at hd; have := hz.1; omega
  refine ⟨(b0, j0, b1, j1, ⟨(z i1).pos.2 - 3, hδ⟩, (z i0).col, (z i1).col), Finset.mem_univ _, ?_⟩
  funext i
  rcases hall i with h | h <;> rw [h]
  · simp only [mkZ, ↓reduceIte]
    rw [e0, ← hz.1]
  · simp only [mkZ, Ne.symm h01, ↓reduceIte]
    rw [e1, show 3 + ((z i1).pos.2 - 3) = (z i1).pos.2 by have := hz.2; omega]

end Fin

/-! ## Lemma 6 on the orbit -/

section Window
variable (alg : GridAlgo) (i0 i1 : Fin alg.robots) (N : ℕ) (K : ℤ)
  (h01 : i0 ≠ i1) (hall : ∀ x, x = i0 ∨ x = i1)

include h01 hall in
open Classical in
/-- **The window**: every symmetric normal form of the greedy run is within
`card (Param ..) + 1` columns of the start. -/
theorem window_orbit (Hm : ℤ) (H : ℕ) (hHm : Hm < H)
    (hK : K = (Fintype.card (St alg.colours) : ℤ) + 1)
    (hN : 2 * Hm + 2 < (N : ℤ)) (hH6 : 6 + K ≤ Hm) (d0 : ℤ) (hd0 : d0 + K ≤ Hm)
    (z0 : GConfig alg.colours alg.robots) (hz0 : Normal alg i0 i1 z0)
    (hb : Band N d0 ((z0 i0).pos.1 : ℤ))
    (hgrid : ∀ t, ((Φ alg i0 i1 N K)^[t] z0 i0).pos.1 < N ∧ ((Φ alg i0 i1 N K)^[t] z0 i1).pos.1 < N)
    (r : ℤ) :
    ∀ t, symF alg i0 i1 N ((Φ alg i0 i1 N K)^[t] z0) →
      |(traj (Φ alg i0 i1 N K) (symF alg i0 i1 N) (eF alg i0 i1 N K) (flF alg i0 i1 N K)
        z0 r t).1 - r| ≤ Fintype.card (Param alg.colours H) + 1 := by
  intro t ht
  have hw := window (Φ alg i0 i1 N K) (symF alg i0 i1 N) (eF alg i0 i1 N K) (flF alg i0 i1 N K)
    (eF_bound alg i0 i1 N K) (Bset alg i0 N H) z0 r (fun s hs => by
      have hI := orbit_inv alg i0 i1 N K h01 hall Hm hK hN hH6 d0 hd0 z0 hz0 hb s
      obtain ⟨b0, b1⟩ := asym_band alg i0 i1 N K h01 hall Hm hK hN hH6 _ hI hs
      have hnt : ¬ Term alg i0 i1 N ((Φ alg i0 i1 N K)^[s] z0) := fun h => hs (Or.inl h)
      have hd : gdist (((Φ alg i0 i1 N K)^[s] z0) i0).pos (((Φ alg i0 i1 N K)^[s] z0) i1).pos ≤ 5 := by
        unfold Term at hnt; push Not at hnt; omega
      exact mem_Bset alg i0 i1 N H hall h01 _ Hm hHm (normal_iter alg i0 i1 N K z0 hz0 s) hd
        (hgrid s).1 (hgrid s).2 b0 b1) t ht
  have hc := card_Bset alg i0 N H
  have : ((Bset alg i0 N H).card : ℤ) ≤ Fintype.card (Param alg.colours H) := by exact_mod_cast hc
  linarith

end Window

end MobilityMatters.Theorems.GridTwoRobotsStripOrbit

#print axioms MobilityMatters.Theorems.GridTwoRobotsStripOrbit.orbit_inv
#print axioms MobilityMatters.Theorems.GridTwoRobotsStripOrbit.window_orbit
