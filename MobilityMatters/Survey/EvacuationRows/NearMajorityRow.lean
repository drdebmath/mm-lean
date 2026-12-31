module

public import MobilityMatters.Survey.EvacuationRows.NearMajorityCerts
public import MobilityMatters.Survey.Evacuation.Models.LineCrash
public import MobilityMatters.Formalization.Claims.Evacuation.LineCrash
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LineCrash

@[expose] public section

/-!
# Evacuation on the line, three robots, one crash fault: the strategy and the row (12 Nov 2026)

Groups D and E of `proof/near-majority-line-crash.md`.  Each robot follows its schedule
(`way`) until the **news time** — the first time a robot the adversary has not made faulty is at
the exit (`newsTime`, attained: `news_mem`) — and then walks to the exit (`LinePlan.follow`).
Wireless communication carries the news at once; a crashed robot is silent.  The arrival time
`S + |x − p(S)|` does not decrease with `S` (the schedule is 1-Lipschitz), so the good witness of
`good_all` bounds it (`nm_solves`).  The row `obligation_Czyzowicz2021NearMajority_line_crash_0`
follows, exactly as generated.
-/

namespace MobilityMatters.Survey.EvacuationRows.NearMajority

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationRows.LinePlan
open MobilityMatters.Survey.Evacuation

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## D. The strategy -/

/-- The schedule of robot `i`. -/
noncomputable def pp (i : Fin 3) (t : ℝ) : ℝ := (way i).wpos t

/-- The schedule of robot `i` is at `0` at every non-positive time: if `t ≤ 0`, then `pp i t = 0`. Here `pp i t` is `(way i).wpos t`. -/
theorem pp_neg (i : Fin 3) {t : ℝ} (ht : t ≤ 0) : pp i t = 0 := by
  unfold pp Waypoints.wpos; rw [if_pos ht]; rfl

/-- The schedule of robot `i` is at `0` at time `0`: `pp i 0 = 0`. -/
theorem pp_zero (i : Fin 3) : pp i 0 = 0 := pp_neg i le_rfl

/-- The schedule `pp i` of robot `i` is `1`-Lipschitz: `Lip1 (pp i)`, so its values at two times differ by at most the difference of those times. -/
theorem pp_lip (i : Fin 3) : Lip1 (pp i) := (way i).wpos_lip

/-- If `s ≤ t`, then the schedule of robot `i` moves at most `t - s` between `s` and `t`: `|pp i t - pp i s| ≤ t - s`. -/
theorem pp_le (i : Fin 3) {s t : ℝ} (h : s ≤ t) : |pp i t - pp i s| ≤ t - s := by
  by_cases hs : 0 ≤ s
  · exact pp_lip i s t hs h
  · push Not at hs
    rw [pp_neg i hs.le]
    by_cases ht : t ≤ 0
    · rw [pp_neg i ht]; simp; linarith
    · push Not at ht
      have := pp_lip i 0 t le_rfl ht.le
      rw [pp_zero] at this; simp at this ⊢; linarith

/-- The schedule `pp i` of robot `i` is continuous, as a consequence of its `1`-Lipschitz bound `pp_le`. -/
theorem pp_continuous (i : Fin 3) : Continuous (pp i) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) _).continuous
  intro s t
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_of_nonpos (by linarith : s - t ≤ 0)]; linarith [pp_le i h]
  · rw [abs_of_nonneg (by linarith : 0 ≤ s - t)]; exact pp_le i h

/-- The times at which a robot that is not faulty is at the exit. -/
def newsSet (w : SearchInstance) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ j : Fin 3, j.val ∉ w.faulty ∧ pp j t = w.hidden 0}

/-- **The news time.** -/
noncomputable def newsTime (w : SearchInstance) : ℝ := sInf (newsSet w)

/-- For an instance `w`, the set `newsSet w` of times `t ≥ 0` at which some non-faulty robot `j : Fin 3` satisfies `pp j t = w.hidden 0` is closed. It is a finite union, over `j : Fin 3`, of closed sets. -/
theorem newsSet_closed (w : SearchInstance) : IsClosed (newsSet w) := by
  have : newsSet w = ⋃ j : Fin 3, {t | 0 ≤ t ∧ j.val ∉ w.faulty ∧ pp j t = w.hidden 0} := by
    ext t; simp [newsSet]
  rw [this]
  apply isClosed_iUnion_of_finite
  intro j
  by_cases hj : j.val ∈ w.faulty
  · simp [hj]
  · simp only [hj, not_false_eq_true, true_and]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (pp_continuous j) continuous_const)

/-- The news time `newsTime w = sInf (newsSet w)` of instance `w` is non-negative: `0 ≤ newsTime w`, since every element of `newsSet w` is `≥ 0`. -/
theorem newsTime_nonneg (w : SearchInstance) : 0 ≤ newsTime w :=
  Real.sInf_nonneg (fun _ h => h.1)

/-- If `newsSet w` is nonempty, then the news time `newsTime w` is itself a member of `newsSet w`: the infimum is attained, because `newsSet w` is closed and bounded below by `0`. -/
theorem news_mem (w : SearchInstance) (h : (newsSet w).Nonempty) : newsTime w ∈ newsSet w :=
  (newsSet_closed w).csInf_mem h ⟨0, fun _ h => h.1⟩

/-- The news time is a lower bound for `newsSet w`: if `t ∈ newsSet w`, then `newsTime w ≤ t`. -/
theorem news_le (w : SearchInstance) {t : ℝ} (h : t ∈ newsSet w) : newsTime w ≤ t :=
  csInf_le ⟨0, fun _ h => h.1⟩ h

/-- **The strategy of Theorem 3.2**, with the bound `7.438`. -/
noncomputable def nmStrategy : SearchStrategy where
  k := 3
  speed := fun _ => 1
  senders := Set.univ
  coins := fun _ => 0
  γ := fun w _ i t => !₂[follow (pp i) (newsTime w) (w.hidden 0) t, 0]
  T := Rb
  reports := fun w i t =>
    if (!₂[follow (pp i) (newsTime w) (w.hidden 0) t, 0] : E) = w.hidden then some w.hidden
    else none

/-- At most one of the three robots is faulty. -/
theorem fault_option (w : SearchInstance) (hc : w.faulty.card ≤ 1) :
    ∃ f : Option (Fin 3), ∀ k : Fin 3, k.val ∈ w.faulty ↔ f = some k := by
  by_cases h : ∃ k : Fin 3, k.val ∈ w.faulty
  · obtain ⟨k, hk⟩ := h
    refine ⟨some k, fun k' => ⟨fun hk' => ?_, fun he => ?_⟩⟩
    · have := Finset.card_le_one.1 hc _ hk' _ hk
      rw [Fin.ext this]
    · rw [Option.some.injEq] at he; rw [← he]; exact hk
  · push Not at h
    exact ⟨none, fun k => ⟨fun hk => absurd hk (h k), fun he => by simp at he⟩⟩

/-- **The news exists and every robot that is not faulty is at the exit by `Rb |x|`.** -/
theorem nm_arrive (w : SearchInstance) (hx : 1 ≤ |w.hidden 0|) (hc : w.faulty.card ≤ 1) :
    (newsSet w).Nonempty ∧ ∀ i : Fin 3, i.val ∉ w.faulty →
      newsTime w + |w.hidden 0 - pp i (newsTime w)| ≤ Rb * |w.hidden 0| := by
  obtain ⟨f, hf⟩ := fault_option w hc
  obtain ⟨j, hj, τ, hτ, hjx, hall⟩ := good_all (w.hidden 0) hx f
  have hjr : j.val ∉ w.faulty := fun h => hj ((hf j).1 h)
  have hmem : τ ∈ newsSet w := ⟨hτ, j, hjr, hjx⟩
  refine ⟨⟨τ, hmem⟩, fun i hi => ?_⟩
  have hS := news_le w hmem
  have hS0 := newsTime_nonneg w
  have hb := hall i (fun h => hi ((hf i).2 h))
  have hl := pp_le i hS
  have hb' : τ + |pp i τ - w.hidden 0| ≤ Rb * |w.hidden 0| := hb
  have : |w.hidden 0 - pp i (newsTime w)| ≤ |pp i τ - w.hidden 0| + (τ - newsTime w) := by
    calc |w.hidden 0 - pp i (newsTime w)|
        = |(w.hidden 0 - pp i τ) + (pp i τ - pp i (newsTime w))| := by ring_nf
      _ ≤ |w.hidden 0 - pp i τ| + |pp i τ - pp i (newsTime w)| := abs_add_le _ _
      _ ≤ |pp i τ - w.hidden 0| + (τ - newsTime w) := by rw [abs_sub_comm]; linarith
  linarith

/-- **The strategy is admissible** for the variant (over the parts of the composed engine since
task 90; the reference text, over `Models.axes_line_crash`, is checked equal by `rfl` in
`Assemble/Search/RestateCheckCleanup.lean`). -/
theorem nm_admissible : Admissible Models.parts_line_crash nmStrategy := by
  have hline : Models.parts_line_crash.domain = Family.Domain.Line.meaning := rfl
  refine ⟨by show Problems.RobotsAny 3; norm_num [Problems.RobotsAny], ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  · intro w hw r i
    have hd := domainOk_line hline hw
    rw [hd.2.2.2.1]
    change (!₂[follow (pp i) (newsTime w) (w.hidden 0) 0, 0] : E) = 0
    rw [follow_le (newsTime_nonneg w)]
    change (!₂[pp (show Fin 3 from i) 0, 0] : E) = 0
    rw [pp_zero]
    exact zero_eq_linePoint.symm
  · intro w _
    change EqualSpeeds (fun i t => (!₂[follow (pp i) (newsTime w) (w.hidden 0) t, 0] : E))
    intro i s t hs hst
    rw [dist_line, abs_sub_comm]
    have := follow_lip (pp_lip i) (newsTime w) (w.hidden 0) s t hs hst
    linarith
  · intro w hw r i t _
    have hd := domainOk_line hline hw
    rw [hd.2.2.1]
    change (!₂[follow (pp i) (newsTime w) (w.hidden 0) t, 0] : E) 1 = 0
    rfl
  · -- the communication condition with crash faults
    intro w w' hw hw' hshape r i s hne
    have news : ∀ v, WellFormed Models.parts_line_crash v → s > newsTime v →
        ∃ (j : Fin nmStrategy.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
          Learns .wireless nmStrategy.senders (nmStrategy.γ v r) j i u s ∧
          j.val ∉ v.faulty ∧ Found nmStrategy v j u := by
      intro v hv hs
      obtain ⟨hx, -, hlp, -⟩ := line_facts hline hv
      have hc : v.faulty.card ≤ 1 := hv.card_faulty
      obtain ⟨hne', -⟩ := nm_arrive v hx hc
      obtain ⟨h0, j, hj, hjx⟩ := news_mem v hne'
      refine ⟨j, newsTime v, h0, hs.le, hs.le, hj, newsTime v, h0, le_rfl, ?_⟩
      change (!₂[follow (pp j) (newsTime v) (v.hidden 0) (newsTime v), 0] : E) = v.hidden
      rw [follow_le le_rfl, hjx, hlp]
    by_cases h1 : s ≤ newsTime w
    · by_cases h2 : s ≤ newsTime w'
      · exfalso
        apply hne
        change (!₂[follow (pp i) (newsTime w) (w.hidden 0) s, 0] : E) =
          !₂[follow (pp i) (newsTime w') (w'.hidden 0) s, 0]
        rw [follow_le h1, follow_le h2]
      · obtain ⟨j, u, a1, a2, a3, a4, a5⟩ := news w' hw' (not_le.1 h2)
        exact ⟨j, u, a1, a2, Or.inr ⟨a3, a4, a5⟩⟩
    · obtain ⟨j, u, a1, a2, a3, a4, a5⟩ := news w hw (not_le.1 h1)
      exact ⟨j, u, a1, a2, Or.inl ⟨a3, a4, a5⟩⟩
  · intro w _
    refine ⟨fun i _ => reports_reliable
      (γ := fun i t => (!₂[follow (pp i) (newsTime w) (w.hidden 0) t, 0] : E)) (fun _ _ => rfl) i,
      fun i _ t y hy => ?_⟩
    change (if (!₂[follow (pp i) (newsTime w) (w.hidden 0) t, 0] : E) = w.hidden then
      some w.hidden else none) = some y at hy
    split_ifs at hy
    exact (Option.some.inj hy).symm

/-- The algorithm of the model. -/
noncomputable def nmAlg : Models.model_line_crash.Algo := ⟨nmStrategy, nm_admissible⟩

/-- **The strategy evacuates every instance by `7.438 |x|`.** -/
theorem nm_solves (w : Models.model_line_crash.World) : Models.model_line_crash.Solves nmAlg w := by
  have hw : WellFormed Models.parts_line_crash w.1 := w.2
  have hline : Models.parts_line_crash.domain = Family.Domain.Line.meaning := rfl
  obtain ⟨hx, hdist, hlp, hex⟩ := line_facts hline hw
  have hc : w.1.faulty.card ≤ 1 := hw.card_faulty
  obtain ⟨-, harr⟩ := nm_arrive w.1 hx hc
  show Family.Evacuation.Goal.All.meaning.within Model.Algorithm.Deterministic.meaning
    { nmStrategy with T := Rb * dist w.1.start w.1.hidden } w.1
  intro i hi
  have hS0 := newsTime_nonneg w.1
  refine ⟨newsTime w.1 + |w.1.hidden 0 - pp i (newsTime w.1)|, by positivity, ?_, w.1.hidden, hex, ?_⟩
  · rw [hdist]; exact harr i hi
  · change (!₂[follow (pp i) (newsTime w.1) (w.1.hidden 0)
      (newsTime w.1 + |w.1.hidden 0 - pp i (newsTime w.1)|), 0] : E) = w.1.hidden
    rw [follow_arrive (by linarith [abs_nonneg (w.1.hidden 0 - pp i (newsTime w.1))]) (by linarith), hlp]

/-! ## E. The row -/

/-- **[Czyzowicz2021NearMajority] Theorem 3.2**, exactly as generated: three robots, one crash
fault, wireless, evacuation on the line with ratio at most `7.438`. -/
theorem obligation_Czyzowicz2021NearMajority_line_crash_0 :
    Claims.evacuation.obligation_Czyzowicz2021NearMajority_line_crash_0
      Models.model_line_crash Models.model_line_crash_assumptions := by
  intro k hk
  subst hk
  refine ⟨nmAlg, fun _ => rfl, trivial, trivial, fun w => ?_, ?_, fun w _ => nm_solves w⟩
  · show nmAlg.1.dist.expect (fun _ => Rb) ≤ 7438 / 1000
    rw [SearchDistribution.expect_const]; unfold Rb; norm_num
  · exact admits_line_instance _ _ nmAlg
      (by show Problems.RobotsAny 3; norm_num [Problems.RobotsAny]) (by show 1 ≤ 3; norm_num)
      rfl rfl trivial (fun h => nomatch h)

end MobilityMatters.Survey.EvacuationRows.NearMajority
