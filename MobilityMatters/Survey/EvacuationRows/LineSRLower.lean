module

public import MobilityMatters.Techniques.LineSearch.SenderReceiver
public import MobilityMatters.Survey.EvacuationRows.LineF2FLower
public import MobilityMatters.Survey.EvacuationRows.LineRows

@[expose] public section

/-!
# Sender/receiver evacuation on the line: the lower bound `3 + 2√2`

[Czyzowicz2021GroupEvacuation] Theorem 14: one sender and one receiver (the sender transmits
instantly at any distance to the receiver; the receiver tells only face to face) need the
competitive ratio `3 + 2√2`.  The rows `obligation_lb_Czyzowicz2021GroupEvacuation_line_sr_0` and
`obligation_optimal_time_line_sr` over the generated `model_line_sr`.

**The argument** (a two-type finite iteration replacing the `lim sup` rates of the source).
A robot is *F* when it learns only face to face (a sender, or a robot of a strategy without a
sender), *N* otherwise (the receiver; its partner is then *F*).  In the run of a far exit, a robot
at distance `d` at time `s` forces the exit `m = (s+d)/(c−1)` on the other side to have been
reached by a robot at a time `≤ s − d − m` (the robot itself, or for an *F* robot any robot,
through the cone of the discovery), or — for an *N* robot only — by its *F* partner at a time
`≤ s`.  The potential `P(F, a) = a`, `P(N, b) = (1+b)/(c−1) − κ` of the ratio distance/time grows
by a fixed amount at every step exactly when `c < 3 + 2√2`: the fixed points of
`θ ↦ (1 + φ θ)/(c−1)`, `φ θ = (1+θ)/(c−2−cθ)`, solve `cθ² − (c−1)θ + 1 = 0`, whose discriminant
`c² − 6c + 1` is negative (`psiphi_gain`).
-/

namespace MobilityMatters.Survey.EvacuationRows.LineSRLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.LineF2FLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## 3. The generated model -/

/-- Stated over the parts of the composed engine since task 90 (16 Nov 2026); the reference text,
over `Models.axes_line_sr`, is checked equal by `rfl` in `Assemble/Search/RestateCheckCleanup.lean`. -/
theorem lineInst_wf_sr (k : ℕ) (hk : k = 2) (x : ℝ) (hx : 1 ≤ |x|) :
    Compose.WellFormed Models.parts_line_sr (lineInst k x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, fun h => nomatch h⟩
  · exact hk
  · change ({!₂[x, 0]} : Finset E).card = 1
    simp
  · change (!₂[x, 0] : E) 1 = 0 ∧ LineExit ((!₂[x, 0] : E) 0) ∧ lineAxis = lineAxis ∧
      (0 : E) = 0 ∧ (!₂[x, 0] : E) ∈ ({!₂[x, 0]} : Finset E)
    exact ⟨by simp, by simpa [LineExit] using hx, rfl, rfl, Finset.mem_singleton_self _⟩
  · change 0 < k
    omega
  · change 0 < k
    omega
  · change (∅ : Finset ℕ).card ≤ 0
    simp

/-- The runs of an algorithm of `model_line_sr` that solves every instance it admits.  A robot is
*F* when it is a sender or there is no sender: no sender can transmit to it. -/
noncomputable def runsOfSR (A : Models.model_line_sr.Algo)
    (hsol : ∀ w : Models.model_line_sr.World, Models.model_line_sr.admits A w →
      Models.model_line_sr.Solves A w) : SRRuns A.val.k where
  γ x := A.val.γ (lineInst A.val.k x) A.val.coins
  T := A.val.T
  F i := ∀ j, j ∈ A.val.senders → i ∈ A.val.senders
  pos := by have : A.val.k = 2 := A.property.1; omega
  start x hx i :=
    A.property.2.1 _ (lineInst_wf_sr _ A.property.1 x hx) A.val.coins i
  speed x hx := A.property.2.2.1 _ (lineInst_wf_sr _ A.property.1 x hx)
  line x hx i t ht := A.property.2.2.2.1 _ (lineInst_wf_sr _ A.property.1 x hx) A.val.coins i t ht
  solve x hx i := by
    have h : ∀ i : Fin A.val.k, i.val ∉ (lineInst A.val.k x).faulty →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.val.T * dist (lineInst A.val.k x).start (lineInst A.val.k x).hidden ∧
          ∃ e ∈ (lineInst A.val.k x).exits, A.val.γ (lineInst A.val.k x) A.val.coins i t = e :=
      hsol ⟨lineInst A.val.k x, lineInst_wf_sr _ A.property.1 x hx⟩ rfl
    obtain ⟨t, ht0, htT, e, he, het⟩ := h i (by simp [lineInst, Compose.instanceOf])
    have he' : e = !₂[x, 0] := Finset.mem_singleton.mp he
    have hdist : dist (lineInst A.val.k x).start (lineInst A.val.k x).hidden = |x| := by
      change dist (0 : E) (!₂[x, 0] : E) = |x|
      rw [dist_on_line (by simp) (by simp)]
      simp
    rw [hdist] at htT
    exact ⟨t, ht0, htT, het.trans he'⟩
  weak x y hx hy i s _ hne := by
    have hcomm : Assemble.Search.CommOk .sr A.val (lineInst A.val.k x) (lineInst A.val.k y) :=
      A.property.2.2.2.2.1 _ _ (lineInst_wf_sr _ A.property.1 x hx)
        (lineInst_wf_sr _ A.property.1 y hy)
    obtain ⟨j, u, -, hus, hf | hf⟩ :=
      CommOk.found hcomm (lineInst_shape _ x y) A.val.coins i s hne
    · obtain ⟨h, hh0, hhu, hv⟩ := hf
      exact ⟨j, h, hh0, hhu.trans hus, Or.inl hv⟩
    · obtain ⟨h, hh0, hhu, hv⟩ := hf
      exact ⟨j, h, hh0, hhu.trans hus, Or.inr hv⟩
  fcausal x y hx hy i hF s _ hne := by
    have hcomm : Assemble.Search.CommOk .sr A.val (lineInst A.val.k x) (lineInst A.val.k y) :=
      A.property.2.2.2.2.1 _ _ (lineInst_wf_sr _ A.property.1 x hx)
        (lineInst_wf_sr _ A.property.1 y hy)
    obtain ⟨j, u, hu0, hus, ⟨hL, hf⟩ | ⟨hL, hf⟩⟩ :=
      hcomm (lineInst_shape _ x y) A.val.coins i s hne
    · obtain ⟨h, hh0, hhu, hv⟩ := hf
      refine ⟨j, h, hh0, hhu.trans hus, Or.inl ⟨hv, ?_⟩⟩
      rcases hL with hL | ⟨hj, hi, -⟩
      · rcases hL with hji | ⟨v, huv, hvs, hm⟩
        · exact Or.inl hji
        · exact Or.inr ⟨v, hhu.trans huv, hvs, hm⟩
      · exact absurd (hF j hj) hi
    · obtain ⟨h, hh0, hhu, hv⟩ := hf
      refine ⟨j, h, hh0, hhu.trans hus, Or.inr ⟨hv, ?_⟩⟩
      rcases hL with hL | ⟨hj, hi, -⟩
      · rcases hL with hji | ⟨v, huv, hvs, hm⟩
        · exact Or.inl hji
        · exact Or.inr ⟨v, hhu.trans huv, hvs, hm⟩
      · exact absurd (hF j hj) hi
  partner i j' hNi hne := by
    have hk : A.val.k = 2 := A.property.1
    push Not at hNi
    obtain ⟨j, hj, hi⟩ := hNi
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    have : j' = j := by
      apply Fin.ext
      have h1 := j.isLt; have h2 := j'.isLt; have h3 := i.isLt
      have h4 : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have h5 : j'.val ≠ i.val := fun h => hne (Fin.ext h)
      omega
    intro _ _
    rw [this]; exact hj

/-- **Every solver of `model_line_sr` claims a ratio of at least `3 + 2√2`.** -/
theorem ratio_T (A : Models.model_line_sr.Algo)
    (hsol : ∀ w : Models.model_line_sr.World, Models.model_line_sr.admits A w →
      Models.model_line_sr.Solves A w) : 3 + 2 * Real.sqrt 2 ≤ A.val.T :=
  (runsOfSR A hsol).ratio_ge

/-- In `model_line_sr` the cost of any algorithm `A` on any world is its declared ratio `A.val.T`: the expectation over the search distribution of the constant `T` is `T`. -/
theorem cost_eq_sr (A : Models.model_line_sr.Algo) (w : Models.model_line_sr.World) :
    Models.model_line_sr.cost A w = A.val.T := by
  change A.val.dist.expect (fun _ => A.val.T) = A.val.T
  exact SearchDistribution.expect_const _ _

/-- **`RNeeds (3 + 2√2)`, attained.** -/
theorem lower_sr : RNeeds Models.model_line_sr (3 + 2 * Real.sqrt 2) := by
  apply RNeeds.of_attained
  intro A hsol
  refine ⟨⟨lineInst A.val.k 2, lineInst_wf_sr _ A.property.1 2 (by norm_num)⟩, ?_⟩
  exact le_of_le_of_eq (ratio_T A hsol) (cost_eq_sr A _).symm

/-- **[Czyzowicz2021GroupEvacuation] Theorem 14, the generated row** — PROVED.  Non-vacuity: the
sender/receiver strategy of `LineRows` (ratio `3 + 2√2`) in the same model. -/
theorem lb_Czyzowicz2021GroupEvacuation_line_sr_0 :
    Claims.evacuation.obligation_lb_Czyzowicz2021GroupEvacuation_line_sr_0
      Models.model_line_sr Models.model_line_sr_assumptions :=
  lower_sr

/-- **Optimality of `3 + 2√2`** — PROVED: the strategy of `LineRows` declares exactly `3 + 2√2`. -/
theorem optimal_time_line_sr :
    Claims.evacuation.obligation_optimal_time_line_sr
      Models.model_line_sr Models.model_line_sr_assumptions := by
  refine ⟨⟨LineRows.senderReceiverAlgo, trivial, trivial, trivial, ?_,
    Compose.admits_line_instance _ _ LineRows.senderReceiverAlgo (show (2 : ℕ) = 2 from rfl)
      (show 1 ≤ 2 by norm_num) rfl rfl trivial (fun h => nomatch h),
    fun w _ => LineRows.senderReceiver_solves w⟩, lower_sr⟩
  intro w
  change LineRows.senderReceiver.dist.expect (fun _ => LineRows.senderReceiver.T) = _
  rw [SearchDistribution.expect_const]
  rfl

end MobilityMatters.Survey.EvacuationRows.LineSRLower

#print axioms MobilityMatters.Survey.EvacuationRows.LineSRLower.lb_Czyzowicz2021GroupEvacuation_line_sr_0
#print axioms MobilityMatters.Survey.EvacuationRows.LineSRLower.optimal_time_line_sr
