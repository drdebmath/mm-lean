module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# Result-specific claim scopes

Source labels record provenance. A `ClaimScope` records the instance and program
restrictions of an individual result in a model whose operational capabilities
already match it. A different observation or execution model requires a different
`Model`; it cannot be supplied as a predicate on worlds here.

Unlike the legacy `Claim`, these shapes apply bounds only to admitted instances
of the result's class and require that the chosen program has such an instance.
This file preserves the legacy declarations for explicit, incremental migration.
-/

namespace MobilityMatters.Formalization

/-- A numerical bound restricted to the instances where the result applies.
`finite` means no constraint, not a uniform finite completion deadline. -/
def Bound.holdsOn {W : Type*} : Bound W → (W → Prop) → (W → ℕ) → Prop
  | .atMost f, P, g => ∀ w, P w → g w ≤ f w
  | .atLeast f, P, g => ∀ w, P w → f w ≤ g w
  | .bigO f, P, g => ∃ C, ∀ w, P w → g w ≤ C * f w + C
  | .exact n, P, g => ∀ w, P w → g w = n
  | .finite, _, _ => True
  | .impossible, _, _ => False

theorem Bound.holdsOn_true {W : Type*} (b : Bound W) (g : W → ℕ) :
    b.holdsOn (fun _ => True) g ↔ b.holds g := by
  cases b <;> simp [Bound.holdsOn, Bound.holds]

theorem Bound.holds.holdsOn {W : Type*} {b : Bound W} {g : W → ℕ}
    (h : b.holds g) (P : W → Prop) : b.holdsOn P g := by
  cases b with
  | atMost f => exact fun w _ => h w
  | atLeast f => exact fun w _ => h w
  | bigO f => obtain ⟨C, hC⟩ := h; exact ⟨C, fun w _ => hC w⟩
  | exact n => exact fun w _ => h w
  | finite => trivial
  | impossible => exact h

theorem Bound.holdsOn.mono {W : Type*} {b : Bound W} {g : W → ℕ}
    {P Q : W → Prop} (h : b.holdsOn P g) (hQP : ∀ w, Q w → P w) :
    b.holdsOn Q g := by
  cases b with
  | atMost f => exact fun w hw => h w (hQP w hw)
  | atLeast f => exact fun w hw => h w (hQP w hw)
  | bigO f => obtain ⟨C, hC⟩ := h; exact ⟨C, fun w hw => hC w (hQP w hw)⟩
  | exact n => exact fun w hw => h w (hQP w hw)
  | finite => trivial
  | impossible => exact h

/-- Restrictions of a result after choosing a model with its actual capabilities. -/
structure ClaimScope (M : Model) where
  worlds : M.World → Prop := fun _ => True
  programs : M.Algo → Prop := fun _ => True

/-- Admission is inherited from the model, then intersected with the source class.
It is not a set of inputs chosen by the candidate program. -/
def ClaimScope.admitted {M : Model} (C : ClaimScope M) (a : M.Algo)
    (w : M.World) : Prop := M.admits a w ∧ C.worlds w

def ClaimScope.inhabitedFor {M : Model} (C : ClaimScope M) (a : M.Algo) : Prop :=
  ∃ w, C.admitted a w

def ClaimScope.solves {M : Model} (C : ClaimScope M) (a : M.Algo) : Prop :=
  ∀ w, C.admitted a w → M.Solves a w

/-- One permitted program meets its bounds and solves every admitted input of
the result's nonempty class. Correctness on executions remains `Model.Solves`. -/
def ScopedClaim (M : Model) (C : ClaimScope M) (a c b t : Bound M.World) : Prop :=
  ∃ alg : M.Algo, C.programs alg ∧
    a.holdsOn (C.admitted alg) (fun _ => M.agents alg) ∧
    c.holdsOn (C.admitted alg) (fun _ => M.colours alg) ∧
    b.holdsOn (C.admitted alg) (M.bits alg) ∧
    t.holdsOn (C.admitted alg) (M.time alg) ∧
    C.inhabitedFor alg ∧ C.solves alg

/-- Uniform impossibility in exactly the result's class. -/
def ScopedQuestion (M : Model) (C : ClaimScope M) (a c b t : Bound M.World) : Prop :=
  ¬ ScopedClaim M C a c b t

/-- A native counterexample for each permitted candidate proves uniform
impossibility; failure on every input is not required. -/
theorem ScopedQuestion.of_counterexamples {M : Model} {C : ClaimScope M}
    {a c b t : Bound M.World}
    (h : ∀ alg : M.Algo, C.programs alg →
      a.holdsOn (C.admitted alg) (fun _ => M.agents alg) →
      c.holdsOn (C.admitted alg) (fun _ => M.colours alg) →
      b.holdsOn (C.admitted alg) (M.bits alg) →
      t.holdsOn (C.admitted alg) (M.time alg) → C.inhabitedFor alg →
      ∃ w, C.admitted alg w ∧ ¬ M.Solves alg w) :
    ScopedQuestion M C a c b t := by
  rintro ⟨alg, hp, ha, hc, hb, ht, hi, hs⟩
  obtain ⟨w, hw, hn⟩ := h alg hp ha hc hb ht hi
  exact hn (hs w hw)

/-- With no numerical restrictions and all programs permitted, the scoped
negative shape is the existing uniform `QuestionOn`. -/
theorem scopedQuestion_finite_iff_questionOn (M : Model) (P : M.World → Prop) :
    ScopedQuestion M ⟨P, fun _ => True⟩ .finite .finite .finite .finite ↔
      QuestionOn M P .finite .finite .finite .finite := by
  constructor
  · intro h
    rintro ⟨alg, _, _, _, _, hi, hs⟩
    apply h
    exact ⟨alg, trivial, trivial, trivial, trivial, trivial, hi,
      fun w hw => hs w hw.1 hw.2⟩
  · intro h
    rintro ⟨alg, _, _, _, _, _, hi, hs⟩
    apply h
    exact ⟨alg, trivial, trivial, trivial, trivial, hi,
      fun w ha hp => hs w ⟨ha, hp⟩⟩

/-- An empty source class cannot certify an upper bound. -/
theorem not_scopedClaim_of_empty {M : Model} {C : ClaimScope M}
    (h : ∀ w, ¬ C.worlds w) (a c b t : Bound M.World) :
    ¬ ScopedClaim M C a c b t := by
  rintro ⟨alg, _, _, _, _, _, ⟨w, _, hw⟩, _⟩
  exact h w hw

/-- A worst-case asymptotic lower bound whose hard instances belong to the
same admitted class as the solver premise. -/
def ScopedNeedsOmega (M : Model) (C : ClaimScope M)
    (μ : M.Algo → M.World → ℕ) (f : M.World → ℕ) : Prop :=
  ∀ alg, C.programs alg → C.inhabitedFor alg → C.solves alg →
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w,
      C.admitted alg w ∧ N ≤ M.size w ∧ f w ≤ c * μ alg w

/-- A supremum lower bound with an admitted witness for every epsilon. -/
def ScopedRNeeds (M : Model) (C : ClaimScope M) (r : ℝ) : Prop :=
  ∀ alg, C.programs alg → C.inhabitedFor alg → C.solves alg →
    ∀ ε > 0, ∃ w, C.admitted alg w ∧ r - ε ≤ M.cost alg w

def ScopedColourComplexityIs (M : Model) (C : ClaimScope M) (c : ℕ) : Prop :=
  (∃ alg, C.programs alg ∧ C.inhabitedFor alg ∧
    M.colours alg ≤ c ∧ C.solves alg) ∧
  ∀ alg, C.programs alg → C.inhabitedFor alg → C.solves alg → c ≤ M.colours alg

/-- Once a zero-colour native solver is proved, its matching tightness needs
no separate lower-bound argument. The solver premise is not supplied by this lemma. -/
theorem scopedColourComplexity_zero_of_solver {M : Model} {C : ClaimScope M}
    (h : ∃ alg, C.programs alg ∧ C.inhabitedFor alg ∧
      M.colours alg = 0 ∧ C.solves alg) : ScopedColourComplexityIs M C 0 := by
  obtain ⟨alg, hp, hi, hc, hs⟩ := h
  exact ⟨⟨alg, hp, hi, by omega, hs⟩, fun a _ _ _ => Nat.zero_le (M.colours a)⟩

end MobilityMatters.Formalization
