module

public import MobilityMatters.Theorems.GridTwoRobotsSym

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# Phases of the adversary (two-robot grid impossibility)

**Linkage to the survey (artifact audit, hub task 329).**  Class: a supporting lemma file of the
chain to `GridTwoRobotsTheorem` (row `open_grid_fsync_stop_exploration_luminous_0`); imported by
`GridTwoRobotsFail` and `GridTwoRobotsIso`.  Proves no row itself.  Reachable (root import).

Executions from any configuration (`runF`, `AdmF`), gluing of schedulers (`glue`), and the
iteration of phases (`iterate_phases`): if from every *good* configuration the adversary has
a scheduler that is safe for ever or safe until a later good configuration, then it has a
scheduler that is safe for ever.  Transposition of executions from a configuration
(`runF_tr`, `admF_tr`).
-/

namespace MobilityMatters.Theorems.GridTwoRobotsPhases

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir syms nbrPos Move)
open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsGlobal
open MobilityMatters.Theorems.GridTwoRobotsSym

section Run
variable (alg : GridAlgo)

/-- The execution of `alg` from the configuration `c` under the scheduler `σ`. -/
def runF (m n : ℕ) (c : GConfig alg.colours alg.robots)
    (σ : ℕ → Fin alg.robots → Dir → Dir) : ℕ → GConfig alg.colours alg.robots
  | 0 => c
  | t + 1 => stepG alg m n (σ t) (runF m n c σ t)

/-- The scheduler is admissible for the execution from `c`. -/
def AdmF (m n : ℕ) (c : GConfig alg.colours alg.robots)
    (σ : ℕ → Fin alg.robots → Dir → Dir) : Prop :=
  ∀ t i, σ t i ∈ syms ∧ ∀ j,
    nbhdG m n (runF alg m n c σ t) (runF alg m n c σ t i).pos (σ t i j) =
      canonG (nbhdG m n (runF alg m n c σ t) (runF alg m n c σ t i).pos) j

lemma runG_eq (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) :
    ∀ t, runG alg m n σ t = runF alg m n (alg.start m n) σ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => show stepG alg m n (σ t) _ = stepG alg m n (σ t) _; rw [ih]

lemma adm_iff (m n : ℕ) (σ : ℕ → Fin alg.robots → Dir → Dir) :
    AdmissibleG alg m n σ ↔ AdmF alg m n (alg.start m n) σ := by
  unfold AdmissibleG AdmF
  simp only [runG_eq]

lemma runG_withStart (m n : ℕ) (c : GConfig alg.colours alg.robots)
    (σ : ℕ → Fin alg.robots → Dir → Dir) :
    ∀ t, runG (withStart alg c) m n σ t = runF alg m n c σ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepG (withStart alg c) m n (σ t) (runG (withStart alg c) m n σ t) =
      stepG alg m n (σ t) (runF alg m n c σ t)
    rw [ih]; rfl

lemma adm_withStart (m n : ℕ) (c : GConfig alg.colours alg.robots)
    (σ : ℕ → Fin alg.robots → Dir → Dir) :
    AdmissibleG (withStart alg c) m n σ ↔ AdmF alg m n c σ := by
  unfold AdmissibleG AdmF
  constructor
  · intro h t i
    have := h t i
    rw [runG_withStart] at this
    exact this
  · intro h t i
    rw [runG_withStart]
    exact h t i

/-- Every configuration has an admissible scheduler (the canonical frames). -/
lemma admF_exists (m n : ℕ) (c : GConfig alg.colours alg.robots) :
    ∃ σ, AdmF alg m n c σ :=
  ⟨_, (adm_withStart alg m n c _).mp (canonSched_admissible (withStart alg c) m n)⟩

/-! ## Gluing -/

/-- The scheduler `σ1` before `t1`, then `σ2`, shifted. -/
def glue (σ1 σ2 : ℕ → Fin alg.robots → Dir → Dir) (t1 : ℕ) : ℕ → Fin alg.robots → Dir → Dir :=
  fun t => if t < t1 then σ1 t else σ2 (t - t1)

variable {alg}

lemma runF_glue_pre (m n : ℕ) (c : GConfig alg.colours alg.robots)
    (σ1 σ2 : ℕ → Fin alg.robots → Dir → Dir) (t1 : ℕ) :
    ∀ t, t ≤ t1 → runF alg m n c (glue alg σ1 σ2 t1) t = runF alg m n c σ1 t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    show stepG alg m n _ _ = stepG alg m n _ _
    rw [ih (by omega)]
    simp only [glue, show t < t1 by omega, ↓reduceIte]

lemma runF_glue_post (m n : ℕ) (c : GConfig alg.colours alg.robots)
    (σ1 σ2 : ℕ → Fin alg.robots → Dir → Dir) (t1 : ℕ) :
    ∀ u, runF alg m n c (glue alg σ1 σ2 t1) (t1 + u) =
      runF alg m n (runF alg m n c σ1 t1) σ2 u := by
  intro u
  induction u with
  | zero => exact runF_glue_pre m n c σ1 σ2 t1 t1 le_rfl
  | succ u ih =>
    rw [← Nat.add_assoc]
    show stepG alg m n _ _ = stepG alg m n _ _
    rw [ih]
    simp only [glue, show ¬ (t1 + u < t1) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

lemma admF_glue (m n : ℕ) (c : GConfig alg.colours alg.robots)
    (σ1 σ2 : ℕ → Fin alg.robots → Dir → Dir) (t1 : ℕ) (h1 : AdmF alg m n c σ1)
    (h2 : AdmF alg m n (runF alg m n c σ1 t1) σ2) : AdmF alg m n c (glue alg σ1 σ2 t1) := by
  intro t i
  by_cases ht : t < t1
  · rw [runF_glue_pre m n c σ1 σ2 t1 t (by omega)]
    simp only [glue, ht, ↓reduceIte]
    exact h1 t i
  · obtain ⟨u, rfl⟩ : ∃ u, t = t1 + u := ⟨t - t1, by omega⟩
    rw [runF_glue_post]
    simp only [glue, ht, ↓reduceIte, Nat.add_sub_cancel_left]
    exact h2 u i

/-! ## Iterating phases -/

section Iterate
variable (m n : ℕ) (Good Safe : GConfig alg.colours alg.robots → Prop)

/-- What one phase gives: a scheduler that is safe for ever, or safe until a later round where
the configuration is good again. -/
def PhaseOK (c : GConfig alg.colours alg.robots) (σ : ℕ → Fin alg.robots → Dir → Dir)
    (e : Option ℕ) : Prop :=
  AdmF alg m n c σ ∧ match e with
    | none => ∀ t, Safe (runF alg m n c σ t)
    | some t1 => 0 < t1 ∧ (∀ t < t1, Safe (runF alg m n c σ t)) ∧ Good (runF alg m n c σ t1)

variable (hphase : ∀ c, Good c → ∃ σ e, PhaseOK m n Good Safe c σ e)

open Classical in
noncomputable def phSched (c : GConfig alg.colours alg.robots) : ℕ → Fin alg.robots → Dir → Dir :=
  if h : Good c then Classical.choose (hphase c h) else fun _ _ => id

open Classical in
noncomputable def phEnd (c : GConfig alg.colours alg.robots) : Option ℕ :=
  if h : Good c then Classical.choose (Classical.choose_spec (hphase c h)) else none

lemma ph_spec (c : GConfig alg.colours alg.robots) (h : Good c) :
    PhaseOK m n Good Safe c (phSched m n Good Safe hphase c) (phEnd m n Good Safe hphase c) := by
  unfold phSched phEnd
  rw [dif_pos h, dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec (hphase c h))

/-- The state of the iteration: the configuration at the start of the current phase and the
number of rounds since. -/
noncomputable def phState (c0 : GConfig alg.colours alg.robots) :
    ℕ → GConfig alg.colours alg.robots × ℕ
  | 0 => (c0, 0)
  | t + 1 =>
    let s := phState c0 t
    if phEnd m n Good Safe hphase s.1 = some (s.2 + 1) then
      (runF alg m n s.1 (phSched m n Good Safe hphase s.1) (s.2 + 1), 0)
    else (s.1, s.2 + 1)

/-- The scheduler of the iteration. -/
noncomputable def itSched (c0 : GConfig alg.colours alg.robots) : ℕ → Fin alg.robots → Dir → Dir :=
  fun t => phSched m n Good Safe hphase (phState m n Good Safe hphase c0 t).1
    (phState m n Good Safe hphase c0 t).2

lemma it_run (c0 : GConfig alg.colours alg.robots) :
    ∀ t, runF alg m n c0 (itSched m n Good Safe hphase c0) t =
      runF alg m n (phState m n Good Safe hphase c0 t).1
        (phSched m n Good Safe hphase (phState m n Good Safe hphase c0 t).1)
        (phState m n Good Safe hphase c0 t).2 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepG alg m n _ (runF alg m n c0 (itSched m n Good Safe hphase c0) t) = _
    rw [ih]
    simp only [phState]
    split
    · rfl
    · rfl

lemma it_inv (c0 : GConfig alg.colours alg.robots) (h0 : Good c0) :
    ∀ t, Good (phState m n Good Safe hphase c0 t).1 ∧
      ∀ t1, phEnd m n Good Safe hphase (phState m n Good Safe hphase c0 t).1 = some t1 →
        (phState m n Good Safe hphase c0 t).2 < t1 := by
  intro t
  induction t with
  | zero =>
    refine ⟨h0, fun t1 ht1 => ?_⟩
    have := (ph_spec m n Good Safe hphase c0 h0).2
    simp only [phState] at ht1 ⊢
    rw [ht1] at this
    exact this.1
  | succ t ih =>
    obtain ⟨hg, hlt⟩ := ih
    set s := phState m n Good Safe hphase c0 t with hs
    have hspec := ph_spec m n Good Safe hphase s.1 hg
    simp only [phState]
    rw [← hs]
    split
    · rename_i he
      have h2 := hspec.2
      rw [he] at h2
      have hg' := h2.2.2
      refine ⟨hg', fun t1 ht1 => ?_⟩
      have := (ph_spec m n Good Safe hphase _ hg').2
      rw [ht1] at this
      exact this.1
    · rename_i he
      refine ⟨hg, fun t1 ht1 => ?_⟩
      have := hlt t1 ht1
      have hne : t1 ≠ s.2 + 1 := fun h => he (by rw [ht1, h])
      show s.2 + 1 < t1
      omega

include hphase in
/-- **Iterating phases.**  If from every good configuration one phase of the adversary is safe
for ever or until a later good configuration, the adversary has a scheduler that is safe for
ever from every good configuration. -/
theorem iterate_phases (c0 : GConfig alg.colours alg.robots) (h0 : Good c0) :
    ∃ σ, AdmF alg m n c0 σ ∧ ∀ t, Safe (runF alg m n c0 σ t) := by
  refine ⟨itSched m n Good Safe hphase c0, fun t i => ?_, fun t => ?_⟩
  · obtain ⟨hg, -⟩ := it_inv m n Good Safe hphase c0 h0 t
    rw [it_run]
    exact (ph_spec m n Good Safe hphase _ hg).1 _ i
  · obtain ⟨hg, hlt⟩ := it_inv m n Good Safe hphase c0 h0 t
    rw [it_run]
    have h := (ph_spec m n Good Safe hphase _ hg).2
    revert hlt h
    cases phEnd m n Good Safe hphase (phState m n Good Safe hphase c0 t).1 with
    | none => intro _ h; exact h _
    | some t1 => intro hlt h; exact h.2.1 _ (hlt t1 rfl)

end Iterate

/-! ## Transposition of executions -/

lemma runF_tr (N : ℕ) (c : GConfig alg.colours alg.robots) (σ : ℕ → Fin alg.robots → Dir → Dir) :
    ∀ t, runF alg N N (trC c) (trS σ) t = trC (runF alg N N c σ t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepG alg N N (trS σ t) (runF alg N N (trC c) (trS σ) t) =
      trC (stepG alg N N (σ t) (runF alg N N c σ t))
    rw [ih]
    exact stepG_tr alg N (σ t) _

lemma admF_tr (N : ℕ) (c : GConfig alg.colours alg.robots) (σ : ℕ → Fin alg.robots → Dir → Dir)
    (h : AdmF alg N N c σ) : AdmF alg N N (trC c) (trS σ) := by
  intro t i
  obtain ⟨h1, h2⟩ := h t i
  rw [runF_tr]
  exact frame_tr N (runF alg N N c σ t) _ (σ t i) h1 h2

end Run

end MobilityMatters.Theorems.GridTwoRobotsPhases

#print axioms MobilityMatters.Theorems.GridTwoRobotsPhases.iterate_phases
#print axioms MobilityMatters.Theorems.GridTwoRobotsPhases.admF_glue
#print axioms MobilityMatters.Theorems.GridTwoRobotsPhases.admF_tr
