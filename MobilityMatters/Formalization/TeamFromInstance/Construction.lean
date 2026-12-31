module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The team from the instance: Construction

Split from `Formalization/TeamFromInstance.lean` on 12 Nov 2026; `TeamFromInstance.lean`
imports every part.  A new shape goes into a new small file, never into the core.
-/

namespace MobilityMatters.Formalization

/-! ## The team from the instance, as a construction -/

/-- **What the robots are told before they start** (the knowledge axis). -/
structure Knowledge (W : Type) where
  K : Type
  told : W → K

/-- The robots are told nothing. -/
def Knowledge.nothing (W : Type) : Knowledge W := ⟨Unit, fun _ => ()⟩

/-- The robots are told the team `k`. -/
def Knowledge.team (M : Model) : Knowledge M.World := ⟨ℕ, M.team⟩

/-- The robots are told the size `n`. -/
def Knowledge.size (M : Model) : Knowledge M.World := ⟨ℕ, M.size⟩

/-- The robots are told both. -/
def Knowledge.both (M : Model) : Knowledge M.World := ⟨ℕ × ℕ, fun w => (M.size w, M.team w)⟩

/-- **The model with the team in the instance**, from a model whose algorithms are written for
one team.  `U` is the type of team-free programs; `run u x k` is `u` run by `k` robots told `x`.
The soundness obligation of an assembler is that `run` does not let `u` see `k` except through
`x`.  The declared team `agents` and colours `colours` are junk (`0`); the `…T` shapes read
`teamAt` and `coloursAt`. -/
def Model.teamFromInstance (M : Model) (U : Type) (κ : Knowledge M.World)
    (run : U → κ.K → ℕ → M.Algo) : Model where
  assumptions := M.assumptions
  World := M.World
  Algo := U
  goal u w := M.goal (run u (κ.told w) (M.team w)) w
  Solves u w := M.Solves (run u (κ.told w) (M.team w)) w
  team := M.team
  size := M.size
  edges := M.edges
  degree := M.degree
  agents _ := 0
  colours _ := 0
  bits u w := M.bits (run u (κ.told w) (M.team w)) w
  time u w := M.time (run u (κ.told w) (M.team w)) w
  cost u w := M.cost (run u (κ.told w) (M.team w)) w
  admits u w := M.admits (run u (κ.told w) (M.team w)) w
  timeBounded u w := M.timeBounded (run u (κ.told w) (M.team w)) w
  teamAt _ w := M.team w
  coloursAt u w := M.colours (run u (κ.told w) (M.team w))
  diameter := M.diameter
  minLabel := M.minLabel
  labelSpace := M.labelSpace
  realParam := M.realParam
  moves u w := M.moves (run u (κ.told w) (M.team w)) w
  movesBounded u w := M.movesBounded (run u (κ.told w) (M.team w)) w

section TeamFromInstance

variable (M : Model) (U : Type) (κ : Knowledge M.World) (run : U → κ.K → ℕ → M.Algo)

@[simp] theorem teamFromInstance_assumptions :
    (M.teamFromInstance U κ run).assumptions = M.assumptions := rfl

/-- **The shape fact the generator checks per model**: the team of the run is the team of the
instance. -/
theorem teamFromInstance_teamAt (u : U) (w : M.World) :
    (M.teamFromInstance U κ run).teamAt u w = (M.teamFromInstance U κ run).team w := rfl

theorem teamFromInstance_admits (u : U) (w : M.World) :
    (M.teamFromInstance U κ run).admits u w ↔ M.admits (run u (κ.told w) (M.team w)) w :=
  Iff.rfl

theorem teamFromInstance_solves (u : U) (w : M.World) :
    (M.teamFromInstance U κ run).Solves u w ↔ M.Solves (run u (κ.told w) (M.team w)) w :=
  Iff.rfl

end TeamFromInstance

/-- **Upper bounds lift**: a per-team family `prog` that *is* the run of one program `u` gives
the claim of the lifted model on the team class `a`. -/
theorem teamFromInstance_claimT_of_family {M : Model} {U : Type} {κ : Knowledge M.World}
    {run : U → κ.K → ℕ → M.Algo} {a : Bound M.World} (u : U) (C : ℕ) (prog : ℕ → M.Algo)
    (hrun : ∀ w, run u (κ.told w) (M.team w) = prog (M.team w))
    (hin : ∃ w, M.admits (prog (M.team w)) w ∧ a.teamIn C w (M.team w))
    (hsol : ∀ w, M.admits (prog (M.team w)) w → a.teamIn C w (M.team w) →
      M.Solves (prog (M.team w)) w) :
    ClaimT (M.teamFromInstance U κ run) a .finite .finite .finite := by
  obtain ⟨w₀, h₀, hT₀⟩ := hin
  have hadm : ∀ w : M.World, M.admits (run u (κ.told w) (M.team w)) w ↔
      M.admits (prog (M.team w)) w := fun w => by rw [hrun w]
  have hsv : ∀ w : M.World, M.Solves (run u (κ.told w) (M.team w)) w ↔
      M.Solves (prog (M.team w)) w := fun w => by rw [hrun w]
  refine ⟨u, C, ⟨w₀, (hadm w₀).2 h₀, hT₀⟩, trivial, trivial, trivial,
    fun (w : M.World) hw => (hsv w).2 (hsol w ((hadm w).1 hw.1) hw.2)⟩

/-- **Per-team impossibilities lift** (knowledge that depends on the team only, `nothing` or
`team`): if every algorithm of the base model written for the team `j` that admits an instance of
`P` fails on one, no program of the lifted model meets the goal on the team class `exact j`.
`hadm` says that the base model pins the team (`admits → team = agents`), `hrun` that `run`
writes the program for the team it is given, `hτ` that what the robots are told is a function
`τ` of the team. -/
theorem teamFromInstance_questionOnT_of_fixed {M : Model} {U : Type} {κ : Knowledge M.World}
    {run : U → κ.K → ℕ → M.Algo} {P : M.World → Prop} {j : ℕ} {c b t : Bound M.World}
    (τ : ℕ → κ.K) (hτ : ∀ w, κ.told w = τ (M.team w))
    (hadm : ∀ alg w, M.admits alg w → M.team w = M.agents alg)
    (hrun : ∀ u x k, M.agents (run u x k) = k)
    (h : ∀ alg : M.Algo, M.agents alg = j → (∃ w, M.admits alg w ∧ P w) →
      ∃ w, M.admits alg w ∧ P w ∧ ¬ M.Solves alg w) :
    QuestionOnT (M.teamFromInstance U κ run) P (Bound.exact j) c b t := by
  have hA : ∀ (u : U) (w : M.World), M.team w = j →
      (M.admits (run u (κ.told w) (M.team w)) w ↔ M.admits (run u (τ j) j) w) :=
    fun u w hT => by rw [hτ w, hT]
  have hS : ∀ (u : U) (w : M.World), M.team w = j →
      (M.Solves (run u (κ.told w) (M.team w)) w ↔ M.Solves (run u (τ j) j) w) :=
    fun u w hT => by rw [hτ w, hT]
  refine QuestionOnT.of_forall fun (u : U) C hin => ?_
  obtain ⟨w₀, ⟨h₀, hT₀⟩, hp₀⟩ := hin
  have hT₀' : M.team w₀ = j := hT₀
  have h₀' : M.admits (run u (τ j) j) w₀ := (hA u w₀ hT₀').1 h₀
  obtain ⟨w, hw, hp, hns⟩ := h (run u (τ j) j) (hrun u _ j) ⟨w₀, h₀', hp₀⟩
  have hTw : M.team w = j := (hadm _ w hw).trans (hrun u _ j)
  exact ⟨w, ⟨(hA u w hTw).2 hw, hTw⟩, hp, fun hs => hns ((hS u w hTw).1 hs)⟩

/-- **`Ω` bounds with a uniform constant lift** (`NeedsOmegaUniform` of the dispersion files,
with the precondition `P`, and with a growth hypothesis on `f` in the team): the constant is
fixed before the team, so the lifted program, run by a team large enough for `f ≥ N`, meets the
growth clause. -/
theorem teamFromInstance_needsOmegaT_of_uniform {M : Model} {U : Type} {κ : Knowledge M.World}
    {run : U → κ.K → ℕ → M.Algo} {μ : M.Algo → M.World → ℕ} {f : M.World → ℕ}
    {P : M.World → Prop}
    (τ : ℕ → κ.K) (hτ : ∀ w, κ.told w = τ (M.team w))
    (hadm : ∀ alg w, M.admits alg w → M.team w = M.agents alg)
    (hrun : ∀ u x k, M.agents (run u x k) = k)
    (hgrow : ∀ N, ∃ k, ∀ w, M.team w = k → N ≤ f w)
    (h : ∃ c : ℕ, 0 < c ∧ ∀ alg : M.Algo, (∀ w, M.admits alg w → P w → M.Solves alg w) →
      ∃ w, M.admits alg w ∧ P w ∧ f w ≤ c * μ alg w + c) :
    NeedsOmegaT (M.teamFromInstance U κ run)
      (fun u w => μ (run u (κ.told w) (M.team w)) w) f P := by
  have hR : ∀ (u : U) (w : M.World) (k : ℕ), M.team w = k →
      run u (κ.told w) (M.team w) = run u (τ k) k :=
    fun u w k hT => by rw [hτ w, hT]
  intro (u : U) hsol
  obtain ⟨c, hc, hall⟩ := h
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨k, hk⟩ := hgrow N
  have hsk : ∀ w, M.admits (run u (τ k) k) w → P w → M.Solves (run u (τ k) k) w := by
    intro w hw hp
    have hTw : M.team w = k := (hadm _ w hw).trans (hrun u _ k)
    have hw' : M.admits (run u (κ.told w) (M.team w)) w := by rw [hR u w k hTw]; exact hw
    have hs : M.Solves (run u (κ.told w) (M.team w)) w := hsol w hw' hp
    rwa [hR u w k hTw] at hs
  obtain ⟨w, hw, hp, hle⟩ := hall _ hsk
  have hTw : M.team w = k := (hadm _ w hw).trans (hrun u _ k)
  have hw' : M.admits (run u (κ.told w) (M.team w)) w := by rw [hR u w k hTw]; exact hw
  have hle' : f w ≤ c * μ (run u (κ.told w) (M.team w)) w + c := by rw [hR u w k hTw]; exact hle
  exact ⟨w, hw', hp, hk w hTw, hle'⟩

end MobilityMatters.Formalization
