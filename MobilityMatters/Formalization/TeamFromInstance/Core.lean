module

public import MobilityMatters.Formalization.Contracts

@[expose] public section

/-!
# The team from the instance (option A): the shapes `…T`

Step F0 of `proof/team-from-instance-plan.md` (decision 1b, option A, approved 5 Nov 2026).
Everything here is **additive**: the shapes of `Framework.lean` (`Claim`, `Question`,
`QuestionOn`, `AgentComplexityIs`, `ColourComplexityIs`, `NeedsOmega`, …) are unchanged, and the
two new fields of `Model` (`teamAt`, `coloursAt`) have defaults (`agents alg`, `colours alg`)
that keep every existing model as it is.

**The principle.** The team of a run is a property of the *instance*.  Whether the algorithm
chooses it (the resource reading) or the adversary does (the input reading) is said by
`admits`, not by the shapes:

* a **resource model** (luminous exploration, black-hole search) has
  `admits alg w → team w = agents alg`, and leaves `teamAt` at its default;
* an **input model** (dispersion, gathering, collision-free exploration) sets
  `teamAt alg w := team w`, and its `admits` mentions no team of the algorithm.

The agent slot `a` of a claim is read as a **team class** (`Bound.teamIn`): the claim speaks of
the instances whose team is in the class (`Covers`), and every other bound is relativised to
those instances (`Bound.holdsOn` of `Contracts.lean`, `TimeHoldsOn`).  With the inhabitation
guard on the *covered* instances (R7 of the plan), one reading serves both kinds of model:

* in an input model, `ClaimT M a …` says: *one program solves every admitted instance whose
  team is in the class*;
* in a resource model, `ClaimT M a …` is the old `Claim M a …` (`ClaimT_iff_Claim_of_fixed`,
  under the hypotheses that make the two readings comparable: a class and a colour bound that
  do not depend on the instance, and bounds on the memory and the time that read the same on the
  admitted instances as on all of them).

**Lower bounds on agents** are read team by team (`NeedsAgents`); in a resource model this is
the old uniform reading (`NeedsAgents_iff_atMost_of_fixed`).  **`Ω` bounds** carry a growth
clause (`NeedsOmegaT`): without it, an `Ω(g(team))` bound would be met by a witness with a team
of one (`teamTimeModel_needsOmega_degenerate`, `teamTimeModel_not_needsOmegaT`).

**The construction** `Model.teamFromInstance` turns a model whose algorithms are written for
one team into the model whose algorithm is one program, run by the team of the instance, told
what the knowledge axis says (`Knowledge`).  Its transfer lemmas lift the per-team
impossibilities (`teamFromInstance_questionOnT_of_fixed`), the `Ω` bounds with a uniform constant
(`teamFromInstance_needsOmegaT_of_uniform`), and the per-team upper bounds that are the run of
one program (`teamFromInstance_claimT_of_family`).

The toy models at the end check that the shapes are neither vacuous nor degenerate.

Since 12 Nov 2026 this is `TeamFromInstance/Core.lean`: the bounds on a class of instances and
the claims and questions read on the covered instances (`ClaimT`, `QuestionT`, `QuestionOnT`,
`ClaimTOn`).  The other shapes of the team-from-instance reading are in small files of their
own (`TeamFromInstance/*.lean`), and `TeamFromInstance.lean` imports them all.  A new shape goes
into a new small file, never into this one.
-/

namespace MobilityMatters.Formalization


/-! ## Bounds relative to a class of instances, and the team class -/

/-- **The team class** of the agent slot: the team `k` of the instance `w` is in the class the
bound describes.  `C` is the constant of an `O`, chosen once for the claim. -/
def Bound.teamIn {W : Type _} : Bound W → ℕ → W → ℕ → Prop
  | .atMost f, _, w, k => k ≤ f w
  | .atLeast f, _, w, k => f w ≤ k
  | .bigO f, C, w, k => k ≤ C * f w + C
  | .exact n, _, _, k => k = n
  | .finite, _, _, _ => True
  | .impossible, _, _, _ => False

/-- **A bound that does not depend on the instance**: its function is constant (`fun _ => 3`).
The agent slots and the colour slots the generator emits are of this kind, except the `O(·)` of
the size (R11 of the plan). -/
def Bound.InstanceFree {W : Type _} : Bound W → Prop
  | .atMost f => ∀ w w', f w = f w'
  | .atLeast f => ∀ w w', f w = f w'
  | .bigO f => ∀ w w', f w = f w'
  | _ => True

/-- A bound on a class depends on the class only through its instances. -/
theorem Bound.holdsOn_congr {W : Type _} {S T : W → Prop} {b : Bound W} {g : W → ℕ}
    (hST : ∀ w, S w ↔ T w) : b.holdsOn S g ↔ b.holdsOn T g :=
  ⟨fun h => h.mono (fun w hw => (hST w).2 hw), fun h => h.mono (fun w hw => (hST w).1 hw)⟩

/-- **A bound on an instance-free measure, on an inhabited class, is the old bound** when the
bound does not depend on the instance. -/
theorem Bound.holds_of_holdsOn_const {W : Type _} {S : W → Prop} {b : Bound W} {k : ℕ}
    (hb : b.InstanceFree) (hS : ∃ w, S w) (h : b.holdsOn S (fun _ => k)) :
    Bound.holds b (fun _ => k) := by
  obtain ⟨w₀, hw₀⟩ := hS
  cases b with
  | atMost f => exact fun w => (hb w₀ w) ▸ h w₀ hw₀
  | atLeast f => exact fun w => (hb w₀ w) ▸ h w₀ hw₀
  | bigO f => obtain ⟨C, hC⟩ := h; exact ⟨C, fun w => (hb w₀ w) ▸ hC w₀ hw₀⟩
  | exact n => exact fun _ => h w₀ hw₀
  | finite => trivial
  | impossible => exact h

/-- **A constant team that meets a bound is in its class on every instance** (one constant
`C` for the `O`). -/
theorem Bound.holds_const_teamIn {W : Type _} {a : Bound W} {k : ℕ}
    (h : Bound.holds a (fun _ => k)) : ∃ C, ∀ w, a.teamIn C w k := by
  cases a with
  | atMost f => exact ⟨0, fun w => h w⟩
  | atLeast f => exact ⟨0, fun w => h w⟩
  | bigO f => obtain ⟨C, hC⟩ := h; exact ⟨C, fun w => hC w⟩
  | exact n => exact ⟨0, fun w => h w⟩
  | finite => exact ⟨0, fun _ => trivial⟩
  | impossible => exact h.elim

/-- **A team in an instance-free class on one instance is in it on every instance**, and meets
the bound. -/
theorem Bound.teamIn_holds {W : Type _} {a : Bound W} {C k : ℕ} {w₀ : W}
    (ha : a.InstanceFree) (h : a.teamIn C w₀ k) :
    Bound.holds a (fun _ => k) ∧ ∀ w, a.teamIn C w k := by
  cases a with
  | atMost f =>
    exact ⟨fun w => (ha w₀ w) ▸ h, fun w => show k ≤ f w from (ha w₀ w) ▸ h⟩
  | atLeast f =>
    exact ⟨fun w => (ha w₀ w) ▸ h, fun w => show f w ≤ k from (ha w₀ w) ▸ h⟩
  | bigO f =>
    exact ⟨⟨C, fun w => (ha w₀ w) ▸ h⟩, fun w => show k ≤ C * f w + C from (ha w₀ w) ▸ h⟩
  | exact n => exact ⟨fun _ => h, fun _ => h⟩
  | finite => exact ⟨trivial, fun _ => trivial⟩
  | impossible => exact h.elim

/-- **A real bound on the instances of a class only.** -/
def RBound.holdsOn {W : Type _} (S : W → Prop) : RBound W → (W → ℝ) → Prop
  | .atMost r, g => ∀ w, S w → g w ≤ r
  | .atLeast r, g => ∀ w, S w → r ≤ g w
  | .exact r, g => ∀ w, S w → g w = r
  | .finite, _ => True

/-- Old real bounds transfer. -/
theorem RBound.holds.holdsOn {W : Type _} {S : W → Prop} {r : RBound W} {g : W → ℝ}
    (h : RBound.holds r g) : RBound.holdsOn S r g := by
  cases r with
  | atMost r => exact fun w _ => h w
  | atLeast r => exact fun w _ => h w
  | exact r => exact fun w _ => h w
  | finite => trivial

/-! ## The covered instances, and the time on a class -/

/-- **The instances a claim with the team class `a` (constant `C`) covers for `alg`**: admitted,
and with the team of the run in the class. -/
def Covers (M : Model) (a : Bound M.World) (C : ℕ) (alg : M.Algo) (w : M.World) : Prop :=
  M.admits alg w ∧ a.teamIn C w (M.teamAt alg w)

/-- With the class `finite`, the covered instances are the admitted ones. -/
theorem Covers_finite (M : Model) (C : ℕ) (alg : M.Algo) (w : M.World) :
    Covers M .finite C alg w ↔ M.admits alg w :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- **The time bound of a claim on a class `S`**: as `TimeHolds`, relativised. -/
def TimeHoldsOn (M : Model) (S : M.World → Prop) (t : Bound M.World) (alg : M.Algo) : Prop :=
  match t with
  | .finite => True
  | t => t.holdsOn S (fun w => M.time alg w) ∧ ∀ w : M.World, S w → M.timeBounded alg w

theorem TimeHoldsOn.mono {M : Model} {S T : M.World → Prop} {t : Bound M.World} {alg : M.Algo}
    (hST : ∀ w, S w → T w) (h : TimeHoldsOn M T t alg) : TimeHoldsOn M S t alg := by
  cases t <;>
    first
    | trivial
    | exact ⟨h.1.mono hST, fun w hw => h.2 w (hST w hw)⟩

theorem TimeHoldsOn_congr {M : Model} {S T : M.World → Prop} {t : Bound M.World}
    {alg : M.Algo} (hST : ∀ w, S w ↔ T w) : TimeHoldsOn M S t alg ↔ TimeHoldsOn M T t alg :=
  ⟨TimeHoldsOn.mono (fun w hw => (hST w).2 hw), TimeHoldsOn.mono (fun w hw => (hST w).1 hw)⟩

/-- **Old time bounds transfer** to every class of admitted instances. -/
theorem TimeHolds.timeHoldsOn {M : Model} {S : M.World → Prop} {t : Bound M.World}
    {alg : M.Algo} (h : TimeHolds M t alg) (hS : ∀ w, S w → M.admits alg w) :
    TimeHoldsOn M S t alg := by
  cases t <;>
    first
    | trivial
    | exact ⟨h.1.holdsOn _, fun w hw => h.2 w (hS w hw)⟩

/-! ## Claims and questions, read on the covered instances -/

/-- **The algorithm meets the goal on the class `S`, within the bounds**: the class is
inhabited (the guard), the colours, the memory and the time meet their bounds on it, and the goal
is met on each of its instances. -/
def MeetsOn (M : Model) (S : M.World → Prop) (c b t : Bound M.World) (alg : M.Algo) : Prop :=
  (∃ w, S w) ∧ c.holdsOn S (fun w => M.coloursAt alg w) ∧
    b.holdsOn S (fun w => M.bits alg w) ∧ TimeHoldsOn M S t alg ∧
    ∀ w, S w → M.Solves alg w

theorem MeetsOn.congr {M : Model} {S T : M.World → Prop} {c b t : Bound M.World} {alg : M.Algo}
    (hST : ∀ w, S w ↔ T w) (h : MeetsOn M S c b t alg) : MeetsOn M T c b t alg := by
  obtain ⟨⟨w, hw⟩, hc, hb, ht, hs⟩ := h
  exact ⟨⟨w, (hST w).1 hw⟩, (Bound.holdsOn_congr hST).1 hc, (Bound.holdsOn_congr hST).1 hb,
    (TimeHoldsOn_congr hST).1 ht, fun w hw => hs w ((hST w).2 hw)⟩

/-- Dropping the bounds on the colours, the memory and the time. -/
theorem MeetsOn.finite {M : Model} {S : M.World → Prop} {c b t : Bound M.World} {alg : M.Algo}
    (h : MeetsOn M S c b t alg) : MeetsOn M S .finite .finite .finite alg :=
  ⟨h.1, trivial, trivial, trivial, h.2.2.2.2⟩

/-- **A claim** (option A): one algorithm and one `O`-constant for the team class; the covered
instances exist (the inhabitation guard, on `Covers` and not only on `admits`: R7 of the plan);
on every covered instance the measures meet their bounds and the goal is met. -/
def ClaimT (M : Model) (a c b t : Bound M.World) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (Covers M a C alg) c b t alg

/-- **A claim on a real measure** (option A). -/
def RClaimT (M : Model) (a c b : Bound M.World) (r : RBound M.World) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ,
    (∃ w, Covers M a C alg w) ∧
    c.holdsOn (Covers M a C alg) (fun w => M.coloursAt alg w) ∧
    b.holdsOn (Covers M a C alg) (fun w => M.bits alg w) ∧
    RBound.holdsOn (Covers M a C alg) r (fun w => M.cost alg w) ∧
    ∀ w, Covers M a C alg w → M.Solves alg w

/-- **An open question** (option A): the negation of a claim. -/
def QuestionT (M : Model) (a c b t : Bound M.World) : Prop := ¬ ClaimT M a c b t

/-- **An impossibility on a class `P` of instances** (option A): the team class is the slot `a`,
and `P` carries the other preconditions (the size, the start, `k < n`, `k = n`). -/
def QuestionOnT (M : Model) (P : M.World → Prop) (a c b t : Bound M.World) : Prop :=
  ¬ ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M a C alg w ∧ P w) c b t alg

/-- **A claim on a class `P` of instances** (12 Nov 2026): one algorithm and one `O`-constant
meet the goal and the bounds on every covered instance of the class, and the class has a
covered instance.  It is the claim a source makes for the instances of its result (the starts
its algorithm is claimed on) when they are not every instance of the variant; `QuestionOnT` is
its negation. -/
def ClaimTOn (M : Model) (P : M.World → Prop) (a c b t : Bound M.World) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M a C alg w ∧ P w) c b t alg

theorem questionOnT_iff_not_claimTOn {M : Model} {P : M.World → Prop} {a c b t : Bound M.World} :
    QuestionOnT M P a c b t ↔ ¬ ClaimTOn M P a c b t := Iff.rfl

/-- **The class of a `QuestionOnT` is inhabited**: some algorithm covers an instance of it. -/
def QuestionOnT.Inhabited (M : Model) (P : M.World → Prop) (a : Bound M.World) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, ∃ w : M.World, Covers M a C alg w ∧ P w

/-- **The class of a `QuestionOnT` is met** (the strong non-vacuity witness): some algorithm
meets the goal on a covered instance of the class. -/
def QuestionOnT.Met (M : Model) (P : M.World → Prop) (a : Bound M.World) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, ∃ w : M.World, Covers M a C alg w ∧ P w ∧ M.Solves alg w

theorem QuestionOnT.Met.inhabited {M : Model} {P : M.World → Prop} {a : Bound M.World}
    (h : QuestionOnT.Met M P a) : QuestionOnT.Inhabited M P a := by
  obtain ⟨alg, C, w, hw, hp, -⟩ := h
  exact ⟨alg, C, w, hw, hp⟩

/-- **How a `QuestionOnT` is proved**: every algorithm (with every constant) that covers an
instance of the class fails on some covered instance of the class. -/
theorem QuestionOnT.of_forall {M : Model} {P : M.World → Prop} {a c b t : Bound M.World}
    (h : ∀ (alg : M.Algo) (C : ℕ), (∃ w, Covers M a C alg w ∧ P w) →
      ∃ w, Covers M a C alg w ∧ P w ∧ ¬ M.Solves alg w) :
    QuestionOnT M P a c b t := by
  rintro ⟨alg, C, hin, -, -, -, hall⟩
  obtain ⟨w, hw, hp, hns⟩ := h alg C hin
  exact hns (hall w ⟨hw, hp⟩)

/-- **The degenerate case**: a class no algorithm covers makes the shape true for no reason. -/
theorem QuestionOnT.of_not_inhabited {M : Model} {P : M.World → Prop} {a c b t : Bound M.World}
    (h : ¬ QuestionOnT.Inhabited M P a) : QuestionOnT M P a c b t := by
  rintro ⟨alg, C, ⟨w, hw, hp⟩, -⟩
  exact h ⟨alg, C, w, hw, hp⟩

/-- An impossibility with no bound on the colours, the memory and the time holds with any
bounds. -/
theorem QuestionOnT.of_finite {M : Model} {P : M.World → Prop} {a c b t : Bound M.World}
    (h : QuestionOnT M P a .finite .finite .finite) : QuestionOnT M P a c b t :=
  fun ⟨alg, C, hm⟩ => h ⟨alg, C, hm.finite⟩

/-- **The impossibility on the class of all instances is the open question.** -/
theorem QuestionOnT_true_iff {M : Model} {a c b t : Bound M.World} :
    QuestionOnT M (fun _ => True) a c b t ↔ QuestionT M a c b t := by
  unfold QuestionOnT QuestionT ClaimT
  refine not_congr ⟨fun ⟨alg, C, h⟩ => ⟨alg, C, h.congr (fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩)⟩,
    fun ⟨alg, C, h⟩ => ⟨alg, C, h.congr (fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩)⟩⟩

/-- `QuestionT` is `QuestionOnT` on all instances: the form to prove it in. -/
theorem QuestionT.of_forall {M : Model} {a c b t : Bound M.World}
    (h : ∀ (alg : M.Algo) (C : ℕ), (∃ w, Covers M a C alg w) →
      ∃ w, Covers M a C alg w ∧ ¬ M.Solves alg w) :
    QuestionT M a c b t :=
  QuestionOnT_true_iff.1 (QuestionOnT.of_forall fun alg C ⟨w, hw, _⟩ =>
    let ⟨w', hw', hns⟩ := h alg C ⟨w, hw⟩
    ⟨w', hw', trivial, hns⟩)

/-- **Two team classes that cover the same admitted instances give the same claims** (with the
same constant). -/
theorem ClaimT_iff_of_class {M : Model} {a a' c b t : Bound M.World}
    (h : ∀ alg C w, M.admits alg w →
      (a.teamIn C w (M.teamAt alg w) ↔ a'.teamIn C w (M.teamAt alg w))) :
    ClaimT M a c b t ↔ ClaimT M a' c b t :=
  ⟨fun ⟨alg, C, hm⟩ => ⟨alg, C, hm.congr fun w =>
      ⟨fun hw => ⟨hw.1, (h alg C w hw.1).1 hw.2⟩, fun hw => ⟨hw.1, (h alg C w hw.1).2 hw.2⟩⟩⟩,
    fun ⟨alg, C, hm⟩ => ⟨alg, C, hm.congr fun w =>
      ⟨fun hw => ⟨hw.1, (h alg C w hw.1).2 hw.2⟩, fun hw => ⟨hw.1, (h alg C w hw.1).1 hw.2⟩⟩⟩⟩

theorem QuestionOnT_iff_of_class {M : Model} {P : M.World → Prop} {a a' c b t : Bound M.World}
    (h : ∀ alg C w, M.admits alg w →
      (a.teamIn C w (M.teamAt alg w) ↔ a'.teamIn C w (M.teamAt alg w))) :
    QuestionOnT M P a c b t ↔ QuestionOnT M P a' c b t :=
  not_congr ⟨fun ⟨alg, C, hm⟩ => ⟨alg, C, hm.congr fun w =>
      ⟨fun hw => ⟨⟨hw.1.1, (h alg C w hw.1.1).1 hw.1.2⟩, hw.2⟩,
       fun hw => ⟨⟨hw.1.1, (h alg C w hw.1.1).2 hw.1.2⟩, hw.2⟩⟩⟩,
    fun ⟨alg, C, hm⟩ => ⟨alg, C, hm.congr fun w =>
      ⟨fun hw => ⟨⟨hw.1.1, (h alg C w hw.1.1).2 hw.1.2⟩, hw.2⟩,
       fun hw => ⟨⟨hw.1.1, (h alg C w hw.1.1).1 hw.1.2⟩, hw.2⟩⟩⟩⟩

end MobilityMatters.Formalization
