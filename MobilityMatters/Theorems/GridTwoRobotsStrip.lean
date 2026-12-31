module

public import MobilityMatters.Theorems.GridTwoRobotsStripOrbit
public import MobilityMatters.Theorems.GridTwoRobotsFail

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-!
# The strip lemma `StripNS` (Lemmas 5 and 6 of the two-robot grid impossibility)

**Linkage to the survey (artifact audit, hub task 329).**  Class: a supporting file of a row proof:
`stripNS` is the hypothesis that `GridTwoRobotsTheorem` discharges, with `GridTwoRobotsFinal`, to
prove `open_grid_fsync_stop_exploration_luminous_0`.  Reachable (root import).

`stripNS : alg.robots = 2 → StripNS alg`, the hypothesis of
`GridTwoRobotsFail.fails_of_strip`, hence (with `GridTwoRobotsFinal.twoRobotsFail_of_strip`)
`TwoRobotsFail`: two robots cannot explore every grid and terminate (FSYNC, `φ = 1`, no
chirality, any number of colours).

## The adversary of the strip (`σS`)

The normal forms (`GridTwoRobotsStripNF.lean`) follow the deterministic dynamics `Φ` of
`GridTwoRobotsStripOrbit.lean`; the configuration of the grid is the image of the normal form
by a translation or a reflection of the columns, whose orientation is the run `traj` of
`GridTwoRobotsWindow.lean`: at a symmetric normal form the mirror bit is the greedy choice
towards the start column.  The frames are `hOf o ∘ π0 z`, admissible by `step_rel`.

* While the configuration is not terminal and in the NS-mode, it is the image of its normal
  form (`real`), so it is in the band of depth `Hm` (an asymmetric normal form, Lemma 5) or
  within `card (Param ..) + 1` columns of the start (a symmetric one, Lemma 6): it avoids the
  target (`safe`).
* At the first terminal configuration the robots are frozen (Lemmas 2 and 3,
  `freeze_from`), near a safe configuration.
* At the first configuration out of the NS-mode, the columns changed, so the configuration
  before was in the band (`band_end`, from `cols_or_band`).

The constants: `K = card (St k) + 1`, `Hm = d0 + K + 6`, `D = Hm + 4`, `W = card (Param ..) + 10`;
none depends on the grid.
-/

namespace MobilityMatters.Theorems.GridTwoRobotsStrip

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir syms nbrPos Move)
open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsGlobal
open MobilityMatters.Theorems.GridTwoRobotsCentre (dist_stepG St kap stepG_col)
open MobilityMatters.Theorems.GridTwoRobotsSym
open MobilityMatters.Theorems.GridTwoRobotsPhases
open MobilityMatters.Theorems.GridTwoRobotsIso
open MobilityMatters.Theorems.GridTwoRobotsWindow
open MobilityMatters.Theorems.GridTwoRobotsStripDepth
open MobilityMatters.Theorems.GridTwoRobotsStripNF
open MobilityMatters.Theorems.GridTwoRobotsStripOrbit
open MobilityMatters.Theorems.GridTwoRobotsFail

local notation "gdist" => GridTwoRobotsGlobal.dist

/-! ## Generalities -/

section Gen
variable {alg : GridAlgo}

/-- If every robot of `c` is in a row strictly below `N` (hypothesis `h`), then one step `stepG alg N N σ c` under any scheduler `σ` keeps every robot `i` in a row strictly below `N`: a stay, or a move whose neighbour is absent (`nbrPos ... = none`), leaves the row unchanged, and a present neighbour has row below `N`. -/
lemma rows_step (N : ℕ) (σ : Fin alg.robots → Dir → Dir) (c : GConfig alg.colours alg.robots)
    (h : ∀ i, (c i).pos.1 < N) : ∀ i, (stepG alg N N σ c i).pos.1 < N := by
  intro i
  rw [stepG_pos]
  generalize (alg.rule (viewG N N c i)).2 = mv
  cases mv with
  | stay => exact h i
  | step d =>
    simp only [newPos]
    cases hq : nbrPos N N (c i).pos (σ i d) with
    | none => exact h i
    | some q => exact (nbrPos_lt hq).1

/-- Given `2 ≤ h` and that each `q` is at `gdist` at most `1` from the corresponding `p` (`m0`, `m1`) and the two `p`s are at `gdist` at most `1` from each other (`hd`), and that the `q`s are not both strictly inside the grid in their first coordinate (`hri`: it is not the case that both satisfy `1 ≤ q.1 ∧ q.1 + 2 ≤ N`), both `p0.1` and `p1.1` lie in `Band N h`, i.e. within `h` of the lower or the upper row bound. -/
lemma rows_band_aux (N : ℕ) (h : ℤ) (h2 : 2 ≤ h) (p0 p1 q0 q1 : ℕ × ℕ) (m0 : gdist p0 q0 ≤ 1)
    (m1 : gdist p1 q1 ≤ 1) (hd : gdist p0 p1 ≤ 1)
    (hri : ¬ ((1 ≤ q0.1 ∧ q0.1 + 2 ≤ N) ∧ (1 ≤ q1.1 ∧ q1.1 + 2 ≤ N))) :
    Band N h (p0.1 : ℤ) ∧ Band N h (p1.1 : ℤ) := by
  unfold GridTwoRobotsGlobal.dist at m0 m1 hd
  have a0 : p0.1 ≤ q0.1 + 1 ∧ q0.1 ≤ p0.1 + 1 := by clear m1 hd hri; omega
  have a1 : p1.1 ≤ q1.1 + 1 ∧ q1.1 ≤ p1.1 + 1 := by clear m0 hd hri; omega
  have a2 : p0.1 ≤ p1.1 + 1 ∧ p1.1 ≤ p0.1 + 1 := by clear m0 m1 hri; omega
  clear m0 m1 hd
  unfold Band
  by_cases h0 : 1 ≤ q0.1 ∧ q0.1 + 2 ≤ N
  · have h1 : ¬ (1 ≤ q1.1 ∧ q1.1 + 2 ≤ N) := fun h1 => hri ⟨h0, h1⟩
    omega
  · omega

/-- Gluing, with the first scheduler admissible only before the gluing time. -/
lemma admF_glue' (N : ℕ) (c : GConfig alg.colours alg.robots)
    (σ1 σ2 : ℕ → Fin alg.robots → Dir → Dir) (t1 : ℕ)
    (h1 : ∀ t < t1, ∀ i, σ1 t i ∈ syms ∧ ∀ j,
      nbhdG N N (runF alg N N c σ1 t) (runF alg N N c σ1 t i).pos (σ1 t i j) =
        canonG (nbhdG N N (runF alg N N c σ1 t) (runF alg N N c σ1 t i).pos) j)
    (h2 : AdmF alg N N (runF alg N N c σ1 t1) σ2) : AdmF alg N N c (glue alg σ1 σ2 t1) := by
  intro t i
  by_cases ht : t < t1
  · rw [runF_glue_pre N N c σ1 σ2 t1 t (by omega)]
    simp only [glue, ht, ↓reduceIte]
    exact h1 t ht i
  · obtain ⟨u, rfl⟩ : ∃ u, t = t1 + u := ⟨t - t1, by omega⟩
    rw [runF_glue_post]
    simp only [glue, ht, ↓reduceIte, Nat.add_sub_cancel_left]
    exact h2 u i

end Gen

/-! ## The scheduler -/

section Sched
variable (alg : GridAlgo) (i0 i1 : Fin alg.robots) (N : ℕ) (K : ℤ)
  (c : GConfig alg.colours alg.robots)

/-- The orbit of the normal forms from the start. -/
noncomputable def zt (t : ℕ) : GConfig alg.colours alg.robots :=
  (Φ alg i0 i1 N K)^[t] (nf i0 i1 c)

open Classical in
/-- The run of the window: the column and the orientation. -/
noncomputable def trajS (t : ℕ) : ℤ × Bool :=
  traj (Φ alg i0 i1 N K) (symF alg i0 i1 N) (eF alg i0 i1 N K) (flF alg i0 i1 N K)
    (nf i0 i1 c) ((c i0).pos.2 : ℤ) t

open Classical in
/-- The orientation used in round `t`. -/
noncomputable def oeS (t : ℕ) : Bool :=
  oe (Φ alg i0 i1 N K) (symF alg i0 i1 N) (eF alg i0 i1 N K) (flF alg i0 i1 N K)
    (nf i0 i1 c) ((c i0).pos.2 : ℤ) t

/-- **The scheduler of the strip.** -/
noncomputable def σS : ℕ → Fin alg.robots → Dir → Dir := fun t i d =>
  hOf (xor (oeS alg i0 i1 N K c t) (flipOf i0 i1 c)) (π0 alg i0 i1 N K (zt alg i0 i1 N K c t) i d)

/-- The window run advances by one round: the first component of `trajS` at `t + 1` is the first component at `t` plus `sg (oeS alg i0 i1 N K c t) * eF alg i0 i1 N K (zt alg i0 i1 N K c t)`, and the second component is `xor (oeS alg i0 i1 N K c t) (flF alg i0 i1 N K (zt alg i0 i1 N K c t))`. This is definitional (`rfl`). -/
lemma trajS_succ (t : ℕ) : trajS alg i0 i1 N K c (t + 1) =
    ((trajS alg i0 i1 N K c t).1 + sg (oeS alg i0 i1 N K c t) * eF alg i0 i1 N K (zt alg i0 i1 N K c t),
      xor (oeS alg i0 i1 N K c t) (flF alg i0 i1 N K (zt alg i0 i1 N K c t))) := rfl

/-- When the normal form `zt alg i0 i1 N K c t` at round `t` is not symmetric (`h : ¬ symF alg i0 i1 N (zt alg i0 i1 N K c t)`, where `symF` means terminal or both robots in one column), the orientation used in round `t`, `oeS alg i0 i1 N K c t`, is the second component of `trajS alg i0 i1 N K c t`: the orientation is carried over unchanged, with no greedy choice. -/
lemma oeS_asym (t : ℕ) (h : ¬ symF alg i0 i1 N (zt alg i0 i1 N K c t)) :
    oeS alg i0 i1 N K c t = (trajS alg i0 i1 N K c t).2 := by
  classical
  unfold oeS trajS oe
  simp only [zt] at h
  rw [if_neg h]

/-- One more iterate of the normal-form dynamics: `zt alg i0 i1 N K c (t + 1)` is `Φ alg i0 i1 N K` applied to `zt alg i0 i1 N K c t`, by the definition of `zt` as the `t`-fold iterate of `Φ` starting from `nf i0 i1 c`. -/
lemma zt_succ (t : ℕ) : zt alg i0 i1 N K c (t + 1) = Φ alg i0 i1 N K (zt alg i0 i1 N K c t) := by
  unfold zt; rw [Function.iterate_succ_apply']

variable (h01 : i0 ≠ i1) (hall : ∀ x, x = i0 ∨ x = i1)
include h01 hall

/-- Every iterate `zt alg i0 i1 N K c t` is in normal form: `Normal alg i0 i1 (zt alg i0 i1 N K c t)`, meaning the `i0` robot is in column `3` and the `i1` robot is in a column at least `3`. This starts from the normal form `nf i0 i1 c` and is preserved by `Φ` at every round. -/
lemma normal_zt (t : ℕ) : Normal alg i0 i1 (zt alg i0 i1 N K c t) :=
  normal_iter alg i0 i1 N K _ ⟨nf_col0 i0 i1 c, nf_col1 i0 i1 c⟩ t

/-- If the starting configuration is on the grid (`hon : OnGrid N c`, i.e. every robot row and column is below `N`), then at every round `t` both distinguished robots `i0` and `i1` still have row strictly below `N` in `zt alg i0 i1 N K c t`. Proved by induction on `t`, using `rows_step` for each step of `Φ`. -/
lemma rows_zt (hon : OnGrid N c) (t : ℕ) :
    (zt alg i0 i1 N K c t i0).pos.1 < N ∧ (zt alg i0 i1 N K c t i1).pos.1 < N := by
  have key : ∀ t, ∀ i, (zt alg i0 i1 N K c t i).pos.1 < N := by
    intro t
    induction t with
    | zero => intro i; exact (hon i).1
    | succ t ih =>
      rw [zt_succ]
      unfold Φ
      split
      · exact ih
      · intro i; exact rows_step N _ _ ih i
  exact ⟨key t i0, key t i1⟩

/-- Non-terminal normal forms: columns `3` and at most `8`. -/
lemma cols_zt (t : ℕ) (ht : ¬ Term alg i0 i1 N (zt alg i0 i1 N K c t)) :
    ∀ i, 3 ≤ (zt alg i0 i1 N K c t i).pos.2 ∧ (zt alg i0 i1 N K c t i).pos.2 ≤ 8 := by
  have hz := normal_zt alg i0 i1 N K c h01 hall t
  unfold GridTwoRobotsStripOrbit.Normal at hz
  unfold Term at ht; push Not at ht
  have hd := ht.1
  unfold GridTwoRobotsGlobal.dist at hd
  intro i
  rcases hall i with h | h <;> rw [h] <;> constructor <;> omega

/-- The orientation of the round, for the configuration. -/
lemma rel_round (t : ℕ) (ht : ¬ Term alg i0 i1 N (zt alg i0 i1 N K c t))
    (hR : Rel i0 (runF alg N N c (σS alg i0 i1 N K c) t) (zt alg i0 i1 N K c t)
      (xor (trajS alg i0 i1 N K c t).2 (flipOf i0 i1 c))) :
    Rel i0 (runF alg N N c (σS alg i0 i1 N K c) t) (zt alg i0 i1 N K c t)
      (xor (oeS alg i0 i1 N K c t) (flipOf i0 i1 c)) := by
  by_cases hs : symF alg i0 i1 N (zt alg i0 i1 N K c t)
  · apply rel_sym i0 _ hR
    have h2 : (zt alg i0 i1 N K c t i0).pos.2 = (zt alg i0 i1 N K c t i1).pos.2 := by
      rcases hs with h | h
      · exact absurd h ht
      · exact h
    intro i; rcases hall i with h | h <;> rw [h]; exact h2.symm
  · rw [oeS_asym alg i0 i1 N K c t hs]; exact hR

/-- Provided `12 ≤ N` (`hN`) and the normal form at round `t` is not terminal (`ht : ¬ Term alg i0 i1 N (zt alg i0 i1 N K c t)`), the frame `π0 alg i0 i1 N K (zt alg i0 i1 N K c t) i` is admissible for every robot `i`: it belongs to `syms`, and applying it to the neighbourhood `nbhdG N N (zt alg i0 i1 N K c t) (zt alg i0 i1 N K c t i).pos` gives the canonical neighbourhood `canonG`. Here `π0` is `Fr alg i0 i1 N K` when the normal form is free (`FreeR`) and the canonical frame otherwise. -/
lemma π0_adm (hN : 12 ≤ N) (t : ℕ) (ht : ¬ Term alg i0 i1 N (zt alg i0 i1 N K c t)) :
    ∀ i, π0 alg i0 i1 N K (zt alg i0 i1 N K c t) i ∈ syms ∧ ∀ j,
      nbhdG N N (zt alg i0 i1 N K c t) (zt alg i0 i1 N K c t i).pos
        (π0 alg i0 i1 N K (zt alg i0 i1 N K c t) i j) =
      canonG (nbhdG N N (zt alg i0 i1 N K c t) (zt alg i0 i1 N K c t i).pos) j := by
  intro i
  by_cases hf : FreeR alg i0 i1 N (zt alg i0 i1 N K c t)
  · have e : π0 alg i0 i1 N K (zt alg i0 i1 N K c t) = Fr alg i0 i1 N K (zt alg i0 i1 N K c t) := by
      unfold π0; rw [if_pos hf]
    rw [e]
    have hcz := cols_zt alg i0 i1 N K c h01 hall t ht
    have hd := hf.2.2
    exact fr_adm alg i0 i1 N K h01 hall _ hf (fun i' => by
      have := hcz i'; have h1 := hcz i0; have h2 := hcz i1
      have hz := normal_zt alg i0 i1 N K c h01 hall t
      unfold GridTwoRobotsGlobal.dist at hd
      rcases hall i' with h | h <;> rw [h] <;> constructor <;> omega) i
  · have e : π0 alg i0 i1 N K (zt alg i0 i1 N K c t) =
        fun i => canonFrameG (nbhdG N N (zt alg i0 i1 N K c t) (zt alg i0 i1 N K c t i).pos) := by
      unfold π0; rw [if_neg hf]
    rw [e]; exact canonFrameG_spec _

/-- **The configuration is the image of the normal form**, while it is not terminal and in the
NS-mode. -/
theorem real (hN : 12 ≤ N) : ∀ t, (∀ s < t, ¬ Term alg i0 i1 N (runF alg N N c (σS alg i0 i1 N K c) s) ∧
      NSc N (runF alg N N c (σS alg i0 i1 N K c) s)) →
    Rel i0 (runF alg N N c (σS alg i0 i1 N K c) t) (zt alg i0 i1 N K c t)
      (xor (trajS alg i0 i1 N K c t).2 (flipOf i0 i1 c)) ∧
    ((runF alg N N c (σS alg i0 i1 N K c) t i0).pos.2 : ℤ) =
      (c i0).pos.2 + sg (flipOf i0 i1 c) * ((trajS alg i0 i1 N K c t).1 - (c i0).pos.2) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · show Rel i0 c (nf i0 i1 c) (xor false (flipOf i0 i1 c))
      rw [Bool.false_xor]; exact rel_nf i0 i1 hall c
    · show ((c i0).pos.2 : ℤ) = (c i0).pos.2 + sg (flipOf i0 i1 c) * ((c i0).pos.2 - (c i0).pos.2)
      ring
  | succ t ih =>
    intro hpre
    obtain ⟨hR, hcol⟩ := ih (fun s hs => hpre s (by omega))
    obtain ⟨hTc, hNS⟩ := hpre t (by omega)
    have hT : ¬ Term alg i0 i1 N (zt alg i0 i1 N K c t) := fun h =>
      hTc ((term_rel alg i0 i1 N hR).mpr h)
    have hRa := rel_round alg i0 i1 N K c h01 hall t hT hR
    have hcz := cols_zt alg i0 i1 N K c h01 hall t hT
    have hz := normal_zt alg i0 i1 N K c h01 hall t
    obtain ⟨-, hR', hcol'⟩ := step_rel alg N (π0 alg i0 i1 N K (zt alg i0 i1 N K c t)) _ _ _ hRa
      hz.1 (fun i => ⟨(hcz i).1, by have := (hcz i).2; omega⟩) hNS
    set y := stepZ alg i0 i1 N K (zt alg i0 i1 N K c t) with hy
    have hstep : runF alg N N c (σS alg i0 i1 N K c) (t + 1) =
        stepG alg N N (fun i d => hOf (xor (oeS alg i0 i1 N K c t) (flipOf i0 i1 c))
          (π0 alg i0 i1 N K (zt alg i0 i1 N K c t) i d)) (runF alg N N c (σS alg i0 i1 N K c) t) := rfl
    have hz1 : zt alg i0 i1 N K c (t + 1) = nf i0 i1 y := by
      rw [zt_succ, Φ_nonterm alg i0 i1 N K _ hT]
    have hfl : flF alg i0 i1 N K (zt alg i0 i1 N K c t) = flipOf i0 i1 y := by
      unfold flF; rw [if_neg hT]
    have heF : eF alg i0 i1 N K (zt alg i0 i1 N K c t) =
        ((stepG alg N N (π0 alg i0 i1 N K (zt alg i0 i1 N K c t)) (zt alg i0 i1 N K c t) i0).pos.2 : ℤ)
          - 3 := by
      unfold eF; rw [if_neg hT, hz.1]; rfl
    rw [hstep, hz1, trajS_succ]
    refine ⟨?_, ?_⟩
    · have := rel_comp i0 hR' (rel_nf i0 i1 hall y)
      have e : xor ((trajS alg i0 i1 N K c t).1 + sg (oeS alg i0 i1 N K c t) *
          eF alg i0 i1 N K (zt alg i0 i1 N K c t),
          xor (oeS alg i0 i1 N K c t) (flF alg i0 i1 N K (zt alg i0 i1 N K c t))).2 (flipOf i0 i1 c) =
          xor (xor (oeS alg i0 i1 N K c t) (flipOf i0 i1 c)) (flipOf i0 i1 y) := by
        simp only; rw [hfl]
        cases oeS alg i0 i1 N K c t <;> cases flipOf i0 i1 c <;> cases flipOf i0 i1 y <;> rfl
      rw [e]; exact this
    · rw [hcol', hcol, heF, sg_xor]
      simp only
      ring

/-- The frames of the scheduler are admissible, while the configuration is the image of the
normal form. -/
lemma adm_round (hN : 12 ≤ N) (t : ℕ)
    (hpre : ∀ s ≤ t, ¬ Term alg i0 i1 N (runF alg N N c (σS alg i0 i1 N K c) s) ∧
      NSc N (runF alg N N c (σS alg i0 i1 N K c) s)) :
    ∀ i, σS alg i0 i1 N K c t i ∈ syms ∧ ∀ j,
      nbhdG N N (runF alg N N c (σS alg i0 i1 N K c) t)
        (runF alg N N c (σS alg i0 i1 N K c) t i).pos (σS alg i0 i1 N K c t i j) =
      canonG (nbhdG N N (runF alg N N c (σS alg i0 i1 N K c) t)
        (runF alg N N c (σS alg i0 i1 N K c) t i).pos) j := by
  obtain ⟨hR, -⟩ := real alg i0 i1 N K c h01 hall hN t (fun s hs => hpre s (by omega))
  obtain ⟨hTc, hNS⟩ := hpre t le_rfl
  have hT : ¬ Term alg i0 i1 N (zt alg i0 i1 N K c t) := fun h =>
    hTc ((term_rel alg i0 i1 N hR).mpr h)
  have hRa := rel_round alg i0 i1 N K c h01 hall t hT hR
  have hcz := cols_zt alg i0 i1 N K c h01 hall t hT
  have hz := normal_zt alg i0 i1 N K c h01 hall t
  obtain ⟨hadm, -, -⟩ := step_rel alg N (π0 alg i0 i1 N K (zt alg i0 i1 N K c t)) _ _ _ hRa
    hz.1 (fun i => ⟨(hcz i).1, by have := (hcz i).2; omega⟩) hNS
  intro i
  exact hadm i (π0_adm alg i0 i1 N K c h01 hall hN t hT i)


/-- **Safe configurations** (Lemmas 5 and 6): while the configuration is the image of the
normal form and not terminal, it is in the band of depth `Hm`, or both robots are within
`card (Param ..) + 1` columns of the start. -/
theorem safe (hN : 12 ≤ N) (Hm : ℤ) (H : ℕ) (hHm : Hm < H)
    (hK : K = (Fintype.card (St alg.colours) : ℤ) + 1) (hN2 : 2 * Hm + 2 < (N : ℤ))
    (hH6 : 6 + K ≤ Hm) (d0 : ℤ) (hd0 : d0 + K ≤ Hm) (hb : Band N d0 ((c i0).pos.1 : ℤ))
    (hon : OnGrid N c) (t : ℕ)
    (hpre : ∀ s < t, ¬ Term alg i0 i1 N (runF alg N N c (σS alg i0 i1 N K c) s) ∧
      NSc N (runF alg N N c (σS alg i0 i1 N K c) s))
    (ht : ¬ Term alg i0 i1 N (runF alg N N c (σS alg i0 i1 N K c) t)) :
    (∀ i, Band N Hm ((runF alg N N c (σS alg i0 i1 N K c) t i).pos.1 : ℤ)) ∨
    (∀ i, |((runF alg N N c (σS alg i0 i1 N K c) t i).pos.2 : ℤ) - (c i0).pos.2| ≤
      Fintype.card (Param alg.colours H) + 1) := by
  obtain ⟨hR, hcol⟩ := real alg i0 i1 N K c h01 hall hN t hpre
  have hT : ¬ Term alg i0 i1 N (zt alg i0 i1 N K c t) := fun h =>
    ht ((term_rel alg i0 i1 N hR).mpr h)
  have hz0 : GridTwoRobotsStripOrbit.Normal alg i0 i1 (nf i0 i1 c) :=
    ⟨nf_col0 i0 i1 c, nf_col1 i0 i1 c⟩
  by_cases hs : symF alg i0 i1 N (zt alg i0 i1 N K c t)
  · right
    have hw := window_orbit alg i0 i1 N K h01 hall Hm H hHm hK hN2 hH6 d0 hd0 (nf i0 i1 c) hz0 hb
      (fun s => rows_zt alg i0 i1 N K c h01 hall hon s) ((c i0).pos.2 : ℤ) t hs
    change |(trajS alg i0 i1 N K c t).1 - (c i0).pos.2| ≤ _ at hw
    have h2 : (zt alg i0 i1 N K c t i0).pos.2 = (zt alg i0 i1 N K c t i1).pos.2 := by
      rcases hs with h | h
      · exact absurd h hT
      · exact h
    have hc0 : |((runF alg N N c (σS alg i0 i1 N K c) t i0).pos.2 : ℤ) - (c i0).pos.2| ≤
        Fintype.card (Param alg.colours H) + 1 := by
      rw [hcol, add_sub_cancel_left, abs_mul]
      rcases sg_cases (flipOf i0 i1 c) with e | e <;> rw [e] <;> simpa using hw
    intro i
    rcases hall i with h | h <;> rw [h]
    · exact hc0
    · obtain ⟨-, -, e⟩ := hR i1
      rw [h2, sub_self, mul_zero, sub_eq_zero] at e
      rw [e]; exact hc0
  · left
    have hI := orbit_inv alg i0 i1 N K h01 hall Hm hK hN2 hH6 d0 hd0 (nf i0 i1 c) hz0 hb t
    obtain ⟨b0, b1⟩ := asym_band alg i0 i1 N K h01 hall Hm hK hN2 hH6 _ hI hs
    intro i
    rcases hall i with h | h <;> rw [h, (hR _).1]
    · exact b0
    · exact b1

/-- **The end of the phase is in the band**: the columns changed in the last round. -/
theorem band_end (hN : 12 ≤ N) (Hm : ℤ)
    (hK : K = (Fintype.card (St alg.colours) : ℤ) + 1) (hN2 : 2 * Hm + 2 < (N : ℤ))
    (hH6 : 6 + K ≤ Hm) (d0 : ℤ) (hd0 : d0 + K ≤ Hm) (hb : Band N d0 ((c i0).pos.1 : ℤ)) (s : ℕ)
    (hpre : ∀ s' ≤ s, ¬ Term alg i0 i1 N (runF alg N N c (σS alg i0 i1 N K c) s') ∧
      NSc N (runF alg N N c (σS alg i0 i1 N K c) s'))
    (hT1 : ¬ Term alg i0 i1 N (runF alg N N c (σS alg i0 i1 N K c) (s + 1)))
    (hN1 : ¬ NSc N (runF alg N N c (σS alg i0 i1 N K c) (s + 1))) :
    ∀ i, Band N (Hm + 1) ((runF alg N N c (σS alg i0 i1 N K c) s i).pos.1 : ℤ) := by
  obtain ⟨hR, -⟩ := real alg i0 i1 N K c h01 hall hN s (fun s' hs' => hpre s' (by omega))
  obtain ⟨hTc, hNS⟩ := hpre s le_rfl
  set z := zt alg i0 i1 N K c s with hzdef
  have hT : ¬ Term alg i0 i1 N z := fun h => hTc ((term_rel alg i0 i1 N hR).mpr h)
  have hRa : Rel i0 (runF alg N N c (σS alg i0 i1 N K c) s) z
      (xor (oeS alg i0 i1 N K c s) (flipOf i0 i1 c)) := rel_round alg i0 i1 N K c h01 hall s hT hR
  have hcz : ∀ i, 3 ≤ (z i).pos.2 ∧ (z i).pos.2 ≤ 8 := cols_zt alg i0 i1 N K c h01 hall s hT
  have hz : GridTwoRobotsStripOrbit.Normal alg i0 i1 z := normal_zt alg i0 i1 N K c h01 hall s
  have hz0 : GridTwoRobotsStripOrbit.Normal alg i0 i1 (nf i0 i1 c) :=
    ⟨nf_col0 i0 i1 c, nf_col1 i0 i1 c⟩
  have hrows : ∀ i, (runF alg N N c (σS alg i0 i1 N K c) s i).pos.1 = (z i).pos.1 :=
    fun i => (hR i).1
  suffices hzb : ∀ i, Band N (Hm + 1) ((z i).pos.1 : ℤ) by
    intro i; rw [hrows]; exact hzb i
  by_cases hf : FreeR alg i0 i1 N z
  · have hI := orbit_inv alg i0 i1 N K h01 hall Hm hK hN2 hH6 d0 hd0 (nf i0 i1 c) hz0 hb s
    have hd := hf.2.2
    have hc : ColOK alg N z := by
      intro i
      have := hcz i
      show 1 ≤ (z i).pos.2 ∧ (z i).pos.2 + 2 ≤ N
      constructor <;> omega
    have hπ : π0 alg i0 i1 N K z = Fr alg i0 i1 N K z := by unfold π0; rw [if_pos hf]
    obtain ⟨-, hR', hcol'⟩ := step_rel alg N (π0 alg i0 i1 N K z) _ _ _ hRa
      hz.1 (fun i => ⟨(hcz i).1, by have := (hcz i).2; omega⟩) hNS
    rw [hπ] at hR' hcol'
    have hstep : runF alg N N c (σS alg i0 i1 N K c) (s + 1) =
        stepG alg N N (fun i d => hOf (xor (oeS alg i0 i1 N K c s) (flipOf i0 i1 c))
          (Fr alg i0 i1 N K z i d)) (runF alg N N c (σS alg i0 i1 N K c) s) := by
      show stepG alg N N (σS alg i0 i1 N K c s) _ = _
      unfold σS; rw [← hzdef, hπ]
    rcases cols_or_band alg i0 i1 N K h01 hall Hm z hf hc hI with hcols | hband | hsep
    · -- the columns stay: still in the NS-mode
      exfalso; apply hN1
      rw [hstep]
      have h0 : ((stepG alg N N (fun i d => hOf (xor (oeS alg i0 i1 N K c s) (flipOf i0 i1 c))
          (Fr alg i0 i1 N K z i d)) (runF alg N N c (σS alg i0 i1 N K c) s) i0).pos.2 : ℤ) =
          (runF alg N N c (σS alg i0 i1 N K c) s i0).pos.2 := by
        rw [hcol', hcols i0, hz.1]; simp
      intro i
      obtain ⟨-, -, e1⟩ := hR' i
      obtain ⟨-, -, e2⟩ := hRa i
      rw [hcols i, hcols i0] at e1
      rw [h0, ← e2] at e1
      have := hNS i
      constructor <;> omega
    · exact hband
    · by_cases hri : RowsIn alg i0 i1 N (stepG alg N N (Fr alg i0 i1 N K z) z)
      · exfalso
        obtain ⟨hR1, -⟩ := real alg i0 i1 N K c h01 hall hN (s + 1) (fun s' hs' => hpre s' (by omega))
        apply hT1
        rw [term_rel alg i0 i1 N hR1, zt_succ, ← hzdef, Φ_nonterm alg i0 i1 N K _ hT]
        rw [← term_rel alg i0 i1 N (rel_nf i0 i1 hall _)]
        unfold stepZ; rw [hπ]
        exact Or.inr ⟨hri, hsep⟩
      · have m0 := dist_stepG alg N N (Fr alg i0 i1 N K z) z i0
        have m1 := dist_stepG alg N N (Fr alg i0 i1 N K z) z i1
        unfold RowsIn at hri
        suffices hb2 : Band N (Hm + 1) ((z i0).pos.1 : ℤ) ∧ Band N (Hm + 1) ((z i1).pos.1 : ℤ) by
          intro i; rcases hall i with h | h <;> rw [h]
          · exact hb2.1
          · exact hb2.2
        exact rows_band_aux N (Hm + 1) (by omega) _ _ _ _ m0 m1 hd hri
  · obtain ⟨hr, hd⟩ := nonterm_wall alg i0 i1 N z hT hf
    obtain ⟨b0, b1⟩ := wall_rows alg i0 i1 N z hr hd 5 le_rfl
    intro i
    unfold Band at b0 b1 ⊢
    rcases hall i with h | h <;> rw [h] <;> omega

end Sched

/-! ## The freezes -/

section Freeze
variable {alg : GridAlgo} (h2 : alg.robots = 2) (i0 i1 : Fin alg.robots) (h01 : i0 ≠ i1)
  (hall : ∀ x, x = i0 ∨ x = i1)
include h2 h01 hall

/-- **The freezes** (Lemmas 2 and 3) from a terminal configuration away from the east and
west walls: the robots stay within 2 of their nodes, so they avoid a node at distance at least
3. -/
theorem freeze_from (N : ℕ) (hN : 6 ≤ N) (C : GConfig alg.colours alg.robots) (hon : OnGrid N C)
    (hT : Term alg i0 i1 N C) (hcols : ∀ i, 2 ≤ (C i).pos.2 ∧ (C i).pos.2 + 3 ≤ N)
    (T : ℕ × ℕ) (hfar : ∀ i, 3 ≤ gdist (C i).pos T) :
    ∃ σ, AdmF alg N N C σ ∧ ∀ u, Avoid T (runF alg N N C σ u) := by
  obtain ⟨σ0, -⟩ := admF_exists alg N N C
  have hst : runG (withStart alg C) N N σ0 0 = C := rfl
  have key : ∀ σ : ℕ → Fin alg.robots → Dir → Dir, AdmissibleG (withStart alg C) N N σ →
      (∀ t, 0 ≤ t → ∀ i, gdist (runG (withStart alg C) N N σ0 0 i).pos
        (runG (withStart alg C) N N σ t i).pos ≤ 2) →
      ∃ σ, AdmF alg N N C σ ∧ ∀ u, Avoid T (runF alg N N C σ u) := by
    intro σ hσ hfrz
    refine ⟨σ, (adm_withStart alg N N C σ).mp hσ, fun u i e => ?_⟩
    have h1 := hfrz u (Nat.zero_le u) i
    rw [hst, runG_withStart, e] at h1
    have := hfar i; omega
  rcases hT with h6 | ⟨hrows, hd2⟩
  · obtain ⟨σ, hσ, -, hfrz⟩ := separated_freeze (withStart alg C) N N (by omega) (by omega) σ0 0
      (fun t ht => absurd ht (Nat.not_lt_zero t)) (fun i => hon i) (fun i j hij => by
        rw [hst]
        rcases hall i with h | h <;> rcases hall j with h' | h' <;> rw [h, h'] at hij ⊢
        · exact absurd rfl hij
        · exact h6
        · rw [GridTwoRobotsGlobal.dist_comm]; exact h6
        · exact absurd rfl hij)
    exact key σ hσ hfrz
  · have o0 : OffB N N (C i0).pos := ⟨hrows.1.1, hrows.1.2, by have := hcols i0; omega,
      by have := hcols i0; omega⟩
    have o1 : OffB N N (C i1).pos := ⟨hrows.2.1, hrows.2.2, by have := hcols i1; omega,
      by have := hcols i1; omega⟩
    have hexc : ¬ InnerCornerException N N (C i0).pos (C i1).pos := by
      have c0 := hcols i0; have c1 := hcols i1
      rintro ⟨-, hb | hb⟩ <;> unfold Blocked at hb <;> omega
    obtain ⟨σ, hσ, -, hfrz⟩ := pair_freeze (withStart alg C) h2 N N hN hN σ0 0
      (fun t ht => absurd ht (Nat.not_lt_zero t)) i0 i1 h01 o0 o1 hd2 hexc
    exact key σ hσ (fun t ht i => le_trans (hfrz t ht i) (by norm_num))

end Freeze

/-! ## The strip lemma -/

/-- **The strip lemma** (Lemmas 5 and 6 of `proof/grid-two-robots.md`), for every algorithm of
two robots. -/
theorem stripNS (alg : GridAlgo) (h2 : alg.robots = 2) : StripNS alg := by
  intro d0
  obtain ⟨i0, i1, h01, hall⟩ := two_robots h2
  set K : ℤ := (Fintype.card (St alg.colours) : ℤ) + 1 with hK
  have hK0 : 1 ≤ K := by
    have : (0 : ℤ) ≤ Fintype.card (St alg.colours) := by positivity
    omega
  set Hn : ℕ := d0 + 6 + K.toNat with hHn
  have hKn : (K.toNat : ℤ) = K := Int.toNat_of_nonneg (by omega)
  set Hm : ℤ := (Hn : ℤ) with hHm
  have hHmK : Hm = d0 + 6 + K := by rw [hHm, hHn]; push_cast; rw [hKn]
  set H : ℕ := Hn + 1 with hH
  set cardP : ℕ := Fintype.card (Param alg.colours H) with hcardP
  refine ⟨Hn + 4, cardP + 10, 2 * Hn + 20, ?_⟩
  intro N hN c x y hon hns hcl hrb hcf hx hx'
  have hN12 : 12 ≤ N := by omega
  have hN2 : 2 * Hm + 2 < (N : ℤ) := by rw [hHm]; omega
  have hH6 : 6 + K ≤ Hm := by rw [hHmK]; omega
  have hd0 : (d0 : ℤ) + K ≤ Hm := by rw [hHmK]; omega
  have hHlt : Hm < H := by rw [hHm, hH]; push_cast; omega
  have hb : Band N (d0 : ℤ) ((c i0).pos.1 : ℤ) := by
    unfold Band; rcases hrb i0 with h | h <;> [left; right] <;> omega
  set σ := σS alg i0 i1 N K c with hσ
  set cS := runF alg N N c σ with hcS
  -- safe configurations avoid the target
  have hfarY : (c i0).pos.2 + (cardP + 10) ≤ y ∨ y + (cardP + 10) ≤ (c i0).pos.2 := hcf i0
  have hsafe : ∀ t, (∀ s < t, ¬ Term alg i0 i1 N (cS s) ∧ NSc N (cS s)) →
      ¬ Term alg i0 i1 N (cS t) →
      (∀ i, Band N Hm ((cS t i).pos.1 : ℤ)) ∨
      (∀ i, |((cS t i).pos.2 : ℤ) - (c i0).pos.2| ≤ cardP + 1) :=
    fun t hpre ht => safe alg i0 i1 N K c h01 hall hN12 Hm H hHlt hK hN2 hH6 d0 hd0 hb hon t hpre ht
  have havoid : ∀ t, (∀ s < t, ¬ Term alg i0 i1 N (cS s) ∧ NSc N (cS s)) →
      ¬ Term alg i0 i1 N (cS t) → Avoid (x, y) (cS t) := by
    intro t hpre ht i e
    rcases hsafe t hpre ht with hr | hc
    · have := hr i; rw [e] at this; unfold Band at this; simp only at this; rw [hHm] at this
      omega
    · have := hc i; rw [e] at this; simp only at this; rw [abs_le] at this; omega
  classical
  by_cases hex : ∃ t, Term alg i0 i1 N (cS t) ∨ ¬ NSc N (cS t)
  · set ts := Nat.find hex with hts
    have hmin : ∀ s < ts, ¬ Term alg i0 i1 N (cS s) ∧ NSc N (cS s) := by
      intro s hs
      have := Nat.find_min hex hs
      push Not at this
      exact this
    have hspec := Nat.find_spec hex
    rw [← hts] at hspec
    have hadm : ∀ t < ts, ∀ i, σ t i ∈ syms ∧ ∀ j,
        nbhdG N N (runF alg N N c σ t) (runF alg N N c σ t i).pos (σ t i j) =
          canonG (nbhdG N N (runF alg N N c σ t) (runF alg N N c σ t i).pos) j :=
      fun t ht i => adm_round alg i0 i1 N K c h01 hall hN12 t (fun s hs => hmin s (by omega)) i
    by_cases hTts : Term alg i0 i1 N (cS ts)
    · -- a terminal configuration: freeze
      have hmove : ∀ s i, gdist (cS s i).pos (cS (s + 1) i).pos ≤ 1 :=
        fun s i => move_runF N c σ s i
      have hfar : ∀ i, 3 ≤ gdist (cS ts i).pos (x, y) := by
        rcases Nat.eq_zero_or_pos ts with h0 | hpos
        · intro i
          have h1 : cS ts = c := by rw [h0]; rfl
          rw [h1]
          have := hrb i
          unfold GridTwoRobotsGlobal.dist; simp only; omega
        · obtain ⟨s, hs⟩ : ∃ s, ts = s + 1 := ⟨ts - 1, by omega⟩
          have hsf := hsafe s (fun s' hs' => hmin s' (by omega)) (hmin s (by omega)).1
          intro i
          have hm := hmove s i
          rw [← hs] at hm
          rcases hsf with hr | hc
          · have h1 := hr i
            generalize (cS s i).pos = p at hm h1
            generalize (cS ts i).pos = q at hm ⊢
            unfold Band at h1; rw [hHm] at h1
            unfold GridTwoRobotsGlobal.dist at hm ⊢
            omega
          · have h1 := hc i
            generalize (cS s i).pos = p at hm h1
            generalize (cS ts i).pos = q at hm ⊢
            rw [abs_le] at h1
            unfold GridTwoRobotsGlobal.dist at hm ⊢
            omega
      have hcols : ∀ i, 2 ≤ (cS ts i).pos.2 ∧ (cS ts i).pos.2 + 3 ≤ N := by
        rcases Nat.eq_zero_or_pos ts with h0 | hpos
        · intro i
          have h1 : cS ts = c := by rw [h0]; rfl
          rw [h1]; have := hns i; omega
        · obtain ⟨s, hs⟩ : ∃ s, ts = s + 1 := ⟨ts - 1, by omega⟩
          intro i
          have hm := hmove s i
          rw [← hs] at hm
          have := (hmin s (by omega)).2 i
          unfold GridTwoRobotsGlobal.dist at hm
          omega
      obtain ⟨σF, hσF, hav⟩ := freeze_from h2 i0 i1 h01 hall N (by omega) (cS ts)
        (onGrid_runF N c σ hon ts) hTts hcols (x, y) hfar
      refine ⟨glue alg σ σF ts, admF_glue' N c σ σF ts hadm hσF, Or.inl fun t => ?_⟩
      by_cases ht : t < ts
      · rw [runF_glue_pre N N c σ σF ts t (by omega)]
        exact havoid t (fun s hs => hmin s (by omega)) (hmin t ht).1
      · obtain ⟨u, rfl⟩ : ∃ u, t = ts + u := ⟨t - ts, by omega⟩
        rw [runF_glue_post]
        exact hav u
    · -- the end of the NS-phase
      have hNts : ¬ NSc N (cS ts) := hspec.resolve_left hTts
      have hpos : 0 < ts := by
        rcases Nat.eq_zero_or_pos ts with h0 | h0
        · exfalso; apply hNts; rw [h0]; exact hns
        · exact h0
      obtain ⟨s, hs⟩ : ∃ s, ts = s + 1 := ⟨ts - 1, by omega⟩
      obtain ⟨σC, hσC⟩ := admF_exists alg N N (cS ts)
      have hpre_s : ∀ s' ≤ s, ¬ Term alg i0 i1 N (cS s') ∧ NSc N (cS s') :=
        fun s' hs' => hmin s' (by omega)
      have hend := band_end alg i0 i1 N K c h01 hall hN12 Hm hK hN2 hH6 d0 hd0 hb s hpre_s
        (by rw [← hs]; exact hTts) (by rw [← hs]; exact hNts)
      have hmove : ∀ i, gdist (cS s i).pos (cS ts i).pos ≤ 1 := by
        intro i; rw [hs]; exact move_runF N c σ s i
      refine ⟨glue alg σ σC ts, admF_glue' N c σ σC ts hadm hσC, Or.inr ⟨ts, hpos, fun t ht => ?_,
        ?_, ?_, ?_⟩⟩
      · rw [runF_glue_pre N N c σ σC ts t (by omega)]
        exact havoid t (fun s' hs' => hmin s' (by omega)) (hmin t ht).1
      · rw [runF_glue_pre N N c σ σC ts ts le_rfl]; exact hNts
      · rw [runF_glue_pre N N c σ σC ts ts le_rfl]
        show RowBand N (Hn + 4) (cS ts)
        intro i
        have h1 : Band N (Hm + 1) ((cS s i).pos.1 : ℤ) := hend i
        have h2' := hmove i
        generalize (cS s i).pos = p at h1 h2'
        generalize (cS ts i).pos = q at h2' ⊢
        unfold Band at h1; rw [hHm] at h1
        unfold GridTwoRobotsGlobal.dist at h2'
        omega
      · rw [runF_glue_pre N N c σ σC ts ts le_rfl]
        have hd : gdist (cS s i0).pos (cS s i1).pos ≤ 5 := by
          have := (hpre_s s le_rfl).1
          unfold Term at this; push Not at this; omega
        have h5 : Close 5 (cS s) := by
          intro i j
          rcases hall i with h | h <;> rcases hall j with h' | h' <;> rw [h, h']
          · rw [GridTwoRobotsGlobal.dist_self]; omega
          · exact hd
          · rw [GridTwoRobotsGlobal.dist_comm]; exact hd
          · rw [GridTwoRobotsGlobal.dist_self]; omega
        exact close_step h5 hmove
  · push Not at hex
    refine ⟨σ, fun t i => adm_round alg i0 i1 N K c h01 hall hN12 t (fun s _ => hex s) i,
      Or.inl fun t => havoid t (fun s _ => hex s) (hex t).1⟩

end MobilityMatters.Theorems.GridTwoRobotsStrip

#print axioms MobilityMatters.Theorems.GridTwoRobotsStrip.real
#print axioms MobilityMatters.Theorems.GridTwoRobotsStrip.adm_round
#print axioms MobilityMatters.Theorems.GridTwoRobotsStrip.safe
#print axioms MobilityMatters.Theorems.GridTwoRobotsStrip.band_end
#print axioms MobilityMatters.Theorems.GridTwoRobotsStrip.freeze_from
#print axioms MobilityMatters.Theorems.GridTwoRobotsStrip.stripNS
