module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Formalization.Framework.Omega
public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The team from the instance: Bridges

Split from `Formalization/TeamFromInstance.lean` on 12 Nov 2026; `TeamFromInstance.lean`
imports every part.  A new shape goes into a new small file, never into the core.
-/

namespace MobilityMatters.Formalization

/-! ## The old shapes and the new ones

The two readings are compared through four hypotheses.  `hfix`: the team of the run is the
team the algorithm declares (the resource reading, the default of `teamAt`); `hcol`: the colours
do not depend on the instance (the default of `coloursAt`); `InstanceFree`: the agent and colour
bounds are constants; `MeasuresAgree`: the old shape's bounds on the memory and the time, which
`Claim` asks on **every** instance and `ClaimT` on the covered ones, read the same on the
admitted instances. -/

/-- **The bounds on the memory and the time read the same on the admitted instances as on all of
them**, for every algorithm. -/
def Model.MeasuresAgree (M : Model) (b t : Bound M.World) : Prop :=
  ∀ alg : M.Algo,
    (b.holdsOn (M.admits alg) (fun w => M.bits alg w) →
      Bound.holds b (fun w => M.bits alg w)) ∧
    (TimeHoldsOn M (M.admits alg) t alg → TimeHolds M t alg)

theorem Model.measuresAgree_finite (M : Model) : M.MeasuresAgree .finite .finite :=
  fun _ => ⟨fun _ => trivial, fun _ => trivial⟩

/-- In a model in which every algorithm admits every instance, the bounds read the same. -/
theorem Model.measuresAgree_of_admits (M : Model) (b t : Bound M.World)
    (h : ∀ alg w, M.admits alg w) : M.MeasuresAgree b t := by
  intro alg
  have hS : ∀ w, M.admits alg w ↔ True := fun w => iff_true_intro (h alg w)
  refine ⟨fun hb => (Bound.holdsOn_true _ _).1 ((Bound.holdsOn_congr hS).1 hb), fun ht => ?_⟩
  cases t <;>
    first
    | trivial
    | exact ⟨(Bound.holdsOn_true _ _).1 ((Bound.holdsOn_congr hS).1 ht.1), ht.2⟩

/-- **An old claim is a new claim in a resource model** (any bounds). -/
theorem Claim.claimT_of_fixed {M : Model} {a c b t : Bound M.World}
    (hfix : ∀ alg w, M.teamAt alg w = M.agents alg)
    (hcol : ∀ alg w, M.coloursAt alg w = M.colours alg)
    (h : Claim M a c b t) : ClaimT M a c b t := by
  obtain ⟨alg, ha, hc, hb, ht, ⟨w₀, hw₀⟩, hs⟩ := h
  obtain ⟨C, hC⟩ := Bound.holds_const_teamIn ha
  refine ⟨alg, C, ⟨w₀, hw₀, (hfix alg w₀).symm ▸ hC w₀⟩, ?_, hb.holdsOn _,
    ht.timeHoldsOn (fun w hw => hw.1), fun w hw => hs w hw.1⟩
  have : (fun w => M.coloursAt alg w) = fun _ => M.colours alg := funext (hcol alg)
  rw [this]
  exact hc.holdsOn _

/-- **A new claim is an old one in a resource model**, for an instance-free class and colour
bound, and for bounds on the memory and the time that read the same on the admitted instances. -/
theorem ClaimT.claim_of_fixed {M : Model} {a c b t : Bound M.World}
    (hfix : ∀ alg w, M.teamAt alg w = M.agents alg)
    (hcol : ∀ alg w, M.coloursAt alg w = M.colours alg)
    (ha : a.InstanceFree) (hc : c.InstanceFree) (hm : M.MeasuresAgree b t)
    (h : ClaimT M a c b t) : Claim M a c b t := by
  obtain ⟨alg, C, ⟨w₀, hw₀, hT₀⟩, hcol', hb, ht, hs⟩ := h
  rw [hfix] at hT₀
  obtain ⟨ha', hall⟩ := Bound.teamIn_holds ha hT₀
  have hcov : ∀ w, Covers M a C alg w ↔ M.admits alg w :=
    fun w => ⟨fun h => h.1, fun h => ⟨h, (hfix alg w).symm ▸ hall w⟩⟩
  have hcf : (fun w => M.coloursAt alg w) = fun _ => M.colours alg := funext (hcol alg)
  rw [hcf] at hcol'
  refine ⟨alg, ha', Bound.holds_of_holdsOn_const hc ⟨w₀, hw₀, ?_⟩ hcol',
    (hm alg).1 ((Bound.holdsOn_congr hcov).1 hb), (hm alg).2 ((TimeHoldsOn_congr hcov).1 ht),
    ⟨w₀, hw₀⟩, fun w hw => hs w ((hcov w).2 hw)⟩
  rw [hfix]; exact hT₀

/-- **`ClaimT_iff_Claim_of_fixed`**: in a resource model the new claim is the old one (with the
inhabitation guard), under the hypotheses that make the two readings comparable.  This is the
lemma through which the resource families need no migration. -/
theorem ClaimT_iff_Claim_of_fixed {M : Model} {a c b t : Bound M.World}
    (hfix : ∀ alg w, M.teamAt alg w = M.agents alg)
    (hcol : ∀ alg w, M.coloursAt alg w = M.colours alg)
    (ha : a.InstanceFree) (hc : c.InstanceFree) (hm : M.MeasuresAgree b t) :
    ClaimT M a c b t ↔ Claim M a c b t :=
  ⟨ClaimT.claim_of_fixed hfix hcol ha hc hm, Claim.claimT_of_fixed hfix hcol⟩

theorem QuestionT_iff_Question_of_fixed {M : Model} {a c b t : Bound M.World}
    (hfix : ∀ alg w, M.teamAt alg w = M.agents alg)
    (hcol : ∀ alg w, M.coloursAt alg w = M.colours alg)
    (ha : a.InstanceFree) (hc : c.InstanceFree) (hm : M.MeasuresAgree b t) :
    QuestionT M a c b t ↔ Question M a c b t :=
  not_congr (ClaimT_iff_Claim_of_fixed hfix hcol ha hc hm)

/-- **With the class `finite`, the old claim is a new claim in every model** -- input models
included: the team is not read. -/
theorem Claim.claimT_finite {M : Model} {c b t : Bound M.World}
    (hcol : ∀ alg w, M.coloursAt alg w = M.colours alg)
    (h : Claim M .finite c b t) : ClaimT M .finite c b t := by
  obtain ⟨alg, -, hc, hb, ht, ⟨w₀, hw₀⟩, hs⟩ := h
  refine ⟨alg, 0, ⟨w₀, hw₀, trivial⟩, ?_, hb.holdsOn _,
    ht.timeHoldsOn (fun w hw => hw.1), fun w hw => hs w hw.1⟩
  have : (fun w => M.coloursAt alg w) = fun _ => M.colours alg := funext (hcol alg)
  rw [this]
  exact hc.holdsOn _

/-- **An old claim is a new claim** (defect queue item 30, 12 Nov 2026) whenever, on the
admitted instances, the team of the run is the algorithm's and the colours do not depend on the
instance: the new claim reads the memory and the time on the admitted instances only, the old
one on every instance. -/
theorem Claim.claimT_of_admitted {M : Model} {a c b t : Bound M.World}
    (hfix : ∀ alg w, M.admits alg w → M.teamAt alg w = M.agents alg)
    (hcol : ∀ alg w, M.admits alg w → M.coloursAt alg w = M.colours alg)
    (h : Claim M a c b t) : ClaimT M a c b t := by
  obtain ⟨alg, ha, hc, hb, ht, ⟨w₀, hw₀⟩, hs⟩ := h
  obtain ⟨C, hC⟩ := Bound.holds_const_teamIn ha
  have key : ∀ w, Covers M a C alg w → M.coloursAt alg w = M.colours alg :=
    fun w hw => hcol alg w hw.1
  refine ⟨alg, C, ⟨w₀, hw₀, (hfix alg w₀ hw₀).symm ▸ hC w₀⟩, ?_, hb.holdsOn _,
    ht.timeHoldsOn (fun w hw => hw.1), fun w hw => hs w hw.1⟩
  cases c with
  | atMost f => exact fun w hw => by beta_reduce; rw [key w hw]; exact hc w
  | atLeast f => exact fun w hw => by beta_reduce; rw [key w hw]; exact hc w
  | bigO f => obtain ⟨C', hC'⟩ := hc; exact ⟨C', fun w hw => by beta_reduce; rw [key w hw]; exact hC' w⟩
  | exact n => exact fun w hw => by beta_reduce; rw [key w hw]; exact hc w
  | finite => trivial
  | impossible => exact hc.elim

/-- **The same, in a model with the default team and colours** (`teamAt`, `coloursAt` not
overridden). -/
theorem Claim.claimT_default {M : Model} {a c b t : Bound M.World}
    (hfix : ∀ alg w, M.teamAt alg w = M.agents alg)
    (hcol : ∀ alg w, M.coloursAt alg w = M.colours alg)
    (h : Claim M a c b t) : ClaimT M a c b t :=
  Claim.claimT_of_admitted (fun alg w _ => hfix alg w) (fun alg w _ => hcol alg w) h


theorem ClaimT.claim_finite {M : Model} {c b t : Bound M.World}
    (hcol : ∀ alg w, M.coloursAt alg w = M.colours alg)
    (hc : c.InstanceFree) (hm : M.MeasuresAgree b t)
    (h : ClaimT M .finite c b t) : Claim M .finite c b t := by
  obtain ⟨alg, C, ⟨w₀, hw₀, -⟩, hcol', hb, ht, hs⟩ := h
  have hcov : ∀ w, Covers M .finite C alg w ↔ M.admits alg w := Covers_finite M C alg
  have hcf : (fun w => M.coloursAt alg w) = fun _ => M.colours alg := funext (hcol alg)
  rw [hcf] at hcol'
  exact ⟨alg, trivial, Bound.holds_of_holdsOn_const hc ⟨w₀, hw₀, trivial⟩ hcol',
    (hm alg).1 ((Bound.holdsOn_congr hcov).1 hb), (hm alg).2 ((TimeHoldsOn_congr hcov).1 ht),
    ⟨w₀, hw₀⟩, fun w hw => hs w ((hcov w).2 hw)⟩

/-- **With the class `finite`, the two claims agree in every model** (the colour bound
instance-free, the memory and time bounds read the same on the admitted instances). -/
theorem ClaimT_finite_iff_Claim {M : Model} {c b t : Bound M.World}
    (hcol : ∀ alg w, M.coloursAt alg w = M.colours alg)
    (hc : c.InstanceFree) (hm : M.MeasuresAgree b t) :
    ClaimT M .finite c b t ↔ Claim M .finite c b t :=
  ⟨ClaimT.claim_finite hcol hc hm, Claim.claimT_finite hcol⟩

/-- **The plain impossibility, in both readings**: `Question M finite finite finite finite` and
`QuestionT M finite finite finite finite` are the same statement in every model.  This is the
lemma through which the old impossibility proofs of an input family transfer. -/
theorem QuestionT_finite_iff_Question (M : Model) :
    QuestionT M .finite .finite .finite .finite ↔ Question M .finite .finite .finite .finite := by
  refine not_congr ⟨fun ⟨alg, _, ⟨w₀, hw₀, _⟩, _, _, _, hs⟩ =>
    ⟨alg, trivial, trivial, trivial, trivial, ⟨w₀, hw₀⟩, fun w hw => hs w ⟨hw, trivial⟩⟩,
    fun ⟨alg, _, _, _, _, ⟨w₀, hw₀⟩, hs⟩ =>
    ⟨alg, 0, ⟨w₀, hw₀, trivial⟩, trivial, trivial, trivial, fun w hw => hs w hw.1⟩⟩

/-- An old claim on a real measure is a new one in a resource model. -/
theorem RClaim.rclaimT_of_fixed {M : Model} {a c b : Bound M.World} {r : RBound M.World}
    (hfix : ∀ alg w, M.teamAt alg w = M.agents alg)
    (hcol : ∀ alg w, M.coloursAt alg w = M.colours alg)
    (h : RClaim M a c b r) : RClaimT M a c b r := by
  obtain ⟨alg, ha, hc, hb, hr, ⟨w₀, hw₀⟩, hs⟩ := h
  obtain ⟨C, hC⟩ := Bound.holds_const_teamIn ha
  refine ⟨alg, C, ⟨w₀, hw₀, (hfix alg w₀).symm ▸ hC w₀⟩, ?_, hb.holdsOn _, hr.holdsOn,
    fun w hw => hs w hw.1⟩
  have : (fun w => M.coloursAt alg w) = fun _ => M.colours alg := funext (hcol alg)
  rw [this]
  exact hc.holdsOn _

end MobilityMatters.Formalization
