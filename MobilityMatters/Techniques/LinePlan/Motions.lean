module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Sr
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# Line plans: scalar unit-speed motions over the generated line models

(Moved verbatim to `Techniques/LinePlan` by hub task 4647 so that `LinearSearch` and `EvacuationRows` import each other one way only; the namespace is unchanged.)

Tools for the upper bounds of the line variants of `evacuation` whose strategies are
piecewise linear: every robot follows a fixed **reference** motion (the motion when no exit
has been found) until the news of the exit reaches it, and then walks to a target point at
unit speed and stays there (`chase`, `follow`, `leg2`).

* `linePlan pos T S`: the strategy whose robot `i` is at `(pos W q x i t, 0)` at the time
  `t`, in the instance of weight `W`, queen `q` and exit `(x, 0)` (the weight and the queen
  are part of the shape, `SameShape`, so the strategy may read them).
* `linePlan_admissible`: the eight admissibility clauses on a line variant without faults,
  from the scalar facts (origin, unit speed) and the communication condition.
* `linePlan_commOk`: the generated communication condition `CommOk`, from one scalar fact
  per robot: a robot that is not on its reference motion at the time `s` has been told, in
  its own run, by a robot that was at the exit at a time `F ≤ s` (`Learns`).

**Over the composed engine (task 90, 16 Nov 2026).**  The lemmas are stated over the parts of the
composed engine (`Compose.Parts`): the domain, speeds and faults are meanings, and
`linePlan_admissible` also takes the common start and the coin-free condition, which the reference
engine fixed; `linePlan_commOk` concludes the fault-free condition `CommOk c` of a communication
value `c`, the condition the composed engine reads at that value.  The reference statements, for
every axes record, are checked equivalent at the parts of the axes in
`Assemble/Search/RestateCheckCleanup.lean`.
-/

namespace MobilityMatters.Survey.EvacuationRows.LinePlan

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## Unit-speed scalar motions -/

/-- A scalar motion of speed at most `1` on `[0, ∞)`. -/
def Lip1 (f : ℝ → ℝ) : Prop := ∀ s t, 0 ≤ s → s ≤ t → |f t - f s| ≤ t - s

/-- The linear motion at the velocity `v`, `|v| ≤ 1`. -/
theorem lip1_linear {v : ℝ} (hv : |v| ≤ 1) : Lip1 (fun t => v * t) := by
  intro s t _ hst
  show |v * t - v * s| ≤ t - s
  rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - s)]
  nlinarith [abs_nonneg v]

/-- **Walking from `p` towards `g` at unit speed, and stopping at `g`**, after the time `τ`. -/
noncomputable def chase (p g τ : ℝ) : ℝ := if p ≤ g then min (p + τ) g else max (p - τ) g

/-- At elapsed time `0`, `chase p g 0` has not moved from its starting point `p`, regardless of the target `g`. -/
theorem chase_zero (p g : ℝ) : chase p g 0 = p := by
  unfold chase
  split_ifs with h
  · rw [add_zero, min_eq_left h]
  · rw [sub_zero, max_eq_left (le_of_lt (not_le.mp h))]

/-- `chase p g` is `1`-Lipschitz in its elapsed-time argument: changing the elapsed time from `τ'` to `τ` moves the position by at most `|τ - τ'|`, since the motion walks at unit speed towards `g` and then stays there. -/
theorem chase_lip (p g τ τ' : ℝ) : |chase p g τ - chase p g τ'| ≤ |τ - τ'| := by
  unfold chase
  split_ifs with h
  · have := abs_min_sub_min_le_max (p + τ) g (p + τ') g
    rw [sub_self, abs_zero, show p + τ - (p + τ') = τ - τ' by ring,
      max_eq_left (abs_nonneg _)] at this
    exact this
  · have := abs_max_sub_max_le_abs (p - τ) (p - τ') g
    rw [show p - τ - (p - τ') = τ' - τ by ring, abs_sub_comm τ' τ] at this
    exact this

/-- `chase` has arrived once the time covers the distance. -/
theorem chase_arrive {p g τ : ℝ} (h : |g - p| ≤ τ) : chase p g τ = g := by
  unfold chase
  split_ifs with hpg
  · rw [abs_of_nonneg (by linarith)] at h
    exact min_eq_right (by linarith)
  · rw [abs_of_neg (by linarith [not_le.mp hpg])] at h
    exact max_eq_right (by linarith)

/-- **Gluing two unit-speed motions at the time `a`.** -/
theorem lip1_glue {f g : ℝ → ℝ} {a : ℝ} (hf : Lip1 f)
    (hg : ∀ s t, a ≤ s → s ≤ t → |g t - g s| ≤ t - s) (ha : g a = f a) :
    Lip1 (fun t => if t ≤ a then f t else g t) := by
  intro s t hs hst
  show |(if t ≤ a then f t else g t) - (if s ≤ a then f s else g s)| ≤ t - s
  rcases le_or_gt t a with h1 | h1
  · rw [if_pos h1, if_pos (hst.trans h1)]
    exact hf s t hs hst
  · rw [if_neg (not_le.mpr h1)]
    rcases le_or_gt s a with h2 | h2
    · rw [if_pos h2]
      have e1 := hg a t le_rfl h1.le
      have e2 := hf s a hs h2
      calc |g t - f s| ≤ |g t - g a| + |g a - f s| := abs_sub_le _ _ _
        _ = |g t - g a| + |f a - f s| := by rw [ha]
        _ ≤ (t - a) + (a - s) := add_le_add e1 e2
        _ = t - s := by ring
    · rw [if_neg (not_le.mpr h2)]
      exact hg s t h2.le hst

/-- **Follow `f` until the time `F`, then walk to `g` and stay.** -/
noncomputable def follow (f : ℝ → ℝ) (F g t : ℝ) : ℝ :=
  if t ≤ F then f t else chase (f F) g (t - F)

/-- While `t ≤ F`, `follow f F g` is still in its reference phase, so it agrees with the reference motion `f` at `t`; the target `g` has not yet come into play. -/
theorem follow_le {f : ℝ → ℝ} {F g t : ℝ} (h : t ≤ F) : follow f F g t = f t := by
  unfold follow; rw [if_pos h]

/-- If the reference motion `f` is unit-speed (`Lip1 f`), then `follow f F g` is unit-speed as well: it follows `f` until `F` and then walks from `f F` to `g` with `chase`, glued at `F`, where the two pieces agree by `chase_zero`. -/
theorem follow_lip {f : ℝ → ℝ} (hf : Lip1 f) (F g : ℝ) : Lip1 (follow f F g) := by
  have := lip1_glue (f := f) (g := fun t => chase (f F) g (t - F)) (a := F) hf
    (fun s t _ hst => by
      have h := chase_lip (f F) g (t - F) (s - F)
      rw [show t - F - (s - F) = t - s by ring, abs_of_nonneg (show (0:ℝ) ≤ t - s by linarith)] at h
      exact h)
    (by show chase (f F) g (F - F) = f F; rw [sub_self, chase_zero])
  exact this

/-- `follow` has arrived at `g` once the time after `F` covers the distance. -/
theorem follow_arrive {f : ℝ → ℝ} {F g t : ℝ} (hF : F ≤ t) (h : |g - f F| ≤ t - F) :
    follow f F g t = g := by
  unfold follow
  split_ifs with ht
  · have hte : t = F := le_antisymm ht hF
    subst hte
    rw [sub_self] at h
    have := abs_nonpos_iff.mp h
    linarith
  · exact chase_arrive h

/-- A motion that is not on `f` at the time `s` has passed the time `F`. -/
theorem follow_ne {f : ℝ → ℝ} {F g s : ℝ} (h : follow f F g s ≠ f s) : F < s := by
  by_contra hs
  exact h (follow_le (not_lt.mp hs))

/-- **Follow `f` until `F`, walk to `P` (arriving by `M`), then walk to `g` and stay.** -/
noncomputable def leg2 (f : ℝ → ℝ) (F P M g t : ℝ) : ℝ :=
  if t ≤ M then follow f F P t else chase P g (t - M)

/-- If `f` is unit-speed, the first leg can reach `P` by time `M` (`F ≤ M` and `|P - f F| ≤ M - F`), and the second leg is a unit-speed `chase` from `P` to `g` after `M`, then `leg2 f F P M g` is unit-speed: the two pieces are glued at `M`, where they agree because the first leg has arrived at `P` by `M`. -/
theorem leg2_lip {f : ℝ → ℝ} (hf : Lip1 f) {F P M : ℝ} (g : ℝ) (hFM : F ≤ M)
    (hP : |P - f F| ≤ M - F) : Lip1 (leg2 f F P M g) := by
  have := lip1_glue (f := follow f F P) (g := fun t => chase P g (t - M)) (a := M)
    (follow_lip hf F P)
    (fun s t _ hst => by
      have h := chase_lip P g (t - M) (s - M)
      rw [show t - M - (s - M) = t - s by ring, abs_of_nonneg (show (0:ℝ) ≤ t - s by linarith)] at h
      exact h)
    (by show chase P g (M - M) = follow f F P M; rw [sub_self, chase_zero,
      follow_arrive hFM hP])
  exact this

/-- While `t ≤ M`, `leg2 f F P M g` is still in its first leg, so it agrees with `follow f F P` at `t`; the second target `g` has not yet come into play. -/
theorem leg2_le {f : ℝ → ℝ} {F P M g t : ℝ} (h : t ≤ M) : leg2 f F P M g t = follow f F P t := by
  unfold leg2; rw [if_pos h]

/-- If the first leg can reach `P` by time `M` (`F ≤ M` and `|P - f F| ≤ M - F`) and, by the later time `t ≥ M`, the second leg has had time to cover the remaining distance (`|g - P| ≤ t - M`), then `leg2 f F P M g` has arrived at `g` at `t`. -/
theorem leg2_arrive {f : ℝ → ℝ} {F P M g t : ℝ} (hFM : F ≤ M) (hP : |P - f F| ≤ M - F)
    (hM : M ≤ t) (h : |g - P| ≤ t - M) : leg2 f F P M g t = g := by
  unfold leg2
  split_ifs with ht
  · have hte : t = M := le_antisymm ht hM
    subst hte
    rw [sub_self] at h
    have := abs_nonpos_iff.mp h
    rw [follow_arrive hFM hP]
    linarith
  · exact chase_arrive h

/-! ## The strategy of a line plan -/

/-- The **strategy of a line plan**: robot `i` is at `(pos W q x i t, 0)` at the time `t`,
in the instance of weight `W`, queen `q` and exit `(x, 0)`; it reports the exit when it is
on it; `S` is the set of the senders. -/
noncomputable def linePlan {k : ℕ} (pos : ℝ → ℕ → ℝ → Fin k → ℝ → ℝ) (T : ℝ)
    (S : Set (Fin k)) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := S
  coins := fun _ => 0
  γ := fun w _ i t => !₂[pos w.weight w.queen (w.hidden 0) i t, 0]
  T := T
  reports := fun w i t =>
    if (!₂[pos w.weight w.queen (w.hidden 0) i t, 0] : E) = w.hidden
    then some w.hidden else none

/-- The domain condition of a line variant, read on a well-formed instance. -/
theorem domainOk_line {P : Parts} (hline : P.domain = Family.Domain.Line.meaning)
    {w : SearchInstance} (hw : WellFormed P w) : Family.Domain.Line.meaning.ok w :=
  hline ▸ hw.2.2.1

/-- **The generated communication condition of a line plan**, from the scalar witness of
every divergence from the reference motion. -/
theorem linePlan_commOk {k : ℕ} (pos : ℝ → ℕ → ℝ → Fin k → ℝ → ℝ) (T : ℝ) (S : Set (Fin k))
    (P : Parts) (c : Communication) (hline : P.domain = Family.Domain.Line.meaning)
    (ref : ℝ → ℕ → Fin k → ℝ → ℝ)
    (hdiv : ∀ w, WellFormed P w → ∀ i s,
      pos w.weight w.queen (w.hidden 0) i s ≠ ref w.weight w.queen i s →
      ∃ j F, 0 ≤ F ∧ F ≤ s ∧ pos w.weight w.queen (w.hidden 0) j F = w.hidden 0 ∧
        Learns c S
          (fun i t => (!₂[pos w.weight w.queen (w.hidden 0) i t, 0] : E)) j i F s)
    (w w' : SearchInstance) (hw : WellFormed P w) (hw' : WellFormed P w') :
    CommOk c (linePlan pos T S) w w' := by
  intro hshape r i s hne
  obtain ⟨-, -, -, -, -, -, hq, -, -, -, -, -, hW, -, -⟩ := hshape
  have found : ∀ v, WellFormed P v → ∀ j F, 0 ≤ F →
      pos v.weight v.queen (v.hidden 0) j F = v.hidden 0 →
      Found (linePlan pos T S) v j F := by
    intro v hv j F hF hp
    have hd := domainOk_line hline hv
    refine ⟨F, hF, le_rfl, ?_⟩
    change (!₂[pos v.weight v.queen (v.hidden 0) j F, 0] : E) = v.hidden
    rw [hp]
    exact (hidden_eq_linePoint hd.1).symm
  by_cases h1 : pos w.weight w.queen (w.hidden 0) i s = ref w.weight w.queen i s
  · by_cases h2 : pos w'.weight w'.queen (w'.hidden 0) i s = ref w'.weight w'.queen i s
    · exfalso
      apply hne
      change (!₂[pos w.weight w.queen (w.hidden 0) i s, 0] : E) =
        !₂[pos w'.weight w'.queen (w'.hidden 0) i s, 0]
      rw [h1, h2, hq, hW]
    · obtain ⟨j, F, hF0, hFs, hp, hl⟩ := hdiv w' hw' i s h2
      exact ⟨j, F, hF0, hFs, Or.inr ⟨hl, found w' hw' j F hF0 hp⟩⟩
  · obtain ⟨j, F, hF0, hFs, hp, hl⟩ := hdiv w hw i s h1
    exact ⟨j, F, hF0, hFs, Or.inl ⟨hl, found w hw j F hF0 hp⟩⟩

/-- **A line plan is admissible** in a fault-free line variant with equal speeds, from the
scalar facts on the well-formed instances. -/
theorem linePlan_admissible {k : ℕ} (pos : ℝ → ℕ → ℝ → Fin k → ℝ → ℝ) (T : ℝ)
    (S : Set (Fin k)) (P : Parts) (hline : P.domain = Family.Domain.Line.meaning)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning) (hfaults : P.faults = Model.Faults.None.meaning)
    (hrobots : P.robots.ok k)
    (horigin : ∀ w, WellFormed P w → ∀ i, pos w.weight w.queen (w.hidden 0) i 0 = 0)
    (hlip : ∀ w, WellFormed P w → ∀ i, Lip1 (pos w.weight w.queen (w.hidden 0) i))
    (hcomm : ∀ w w', WellFormed P w → WellFormed P w' →
      Compose.CommOk P (linePlan pos T S) w w')
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (linePlan pos T S) := by
  refine ⟨hrobots, ?_, ?_, ?_, hcomm, ?_, hcoins _ (fun _ _ _ _ _ => rfl), ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    have hd := domainOk_line hline hw
    rw [hd.2.2.2.1]
    change (!₂[pos w.weight w.queen (w.hidden 0) i 0, 0] : E) = 0
    rw [horigin w hw i]
    exact zero_eq_linePoint.symm
  · intro w hw
    rw [hspeeds]
    change EqualSpeeds (fun i t => (!₂[pos w.weight w.queen (w.hidden 0) i t, 0] : E))
    intro i s t hs hst
    rw [dist_line, abs_sub_comm]
    have := hlip w hw i s t hs hst
    linarith
  · intro w hw r i t _
    have hd := domainOk_line hline hw
    rw [hd.2.2.1]
    change (!₂[pos w.weight w.queen (w.hidden 0) i t, 0] : E) 1 = 0
    rfl
  · intro w _
    rw [hfaults]
    change NoFaults (fun i t => (!₂[pos w.weight w.queen (w.hidden 0) i t, 0] : E))
      w.hidden ((linePlan pos T S).reports w)
    intro i
    exact reports_reliable
      (γ := fun i t => (!₂[pos w.weight w.queen (w.hidden 0) i t, 0] : E)) (fun _ _ => rfl) i
  · rw [hspeeds]
    intro _ i
    rfl

/-- **The fault-free condition `CommOk c` of a communication value is the communication condition
of the parts** whose faults are `none` and whose communication is the meaning of that value (the
reference engine read `CommOk c` at fault-free axes, `commOkF_of_none`). -/
theorem commOk_parts {P : Parts} (hf : P.faults = Model.Faults.None.meaning) {c : Communication}
    (hc : (c = .f2f ∧ P.communication = Model.Communication.F2f.meaning) ∨
      (c = .sr ∧ P.communication = Model.Communication.Sr.meaning) ∨
      (c = .wireless ∧ P.communication = Model.Communication.Wireless.meaning))
    {alg : SearchStrategy} {w w' : SearchInstance} (h : CommOk c alg w w') :
    Compose.CommOk P alg w w' := by
  unfold Compose.CommOk
  rw [hf]
  rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> rw [hc] <;> exact h

/-- A robot that has found the exit itself has learnt it, in every communication model. -/
theorem learns_self {k : ℕ} (c : Communication) (S : Set (Fin k)) (γ : Fin k → ℝ → E)
    (i : Fin k) {F s : ℝ} (h : F ≤ s) : Learns c S γ i i F s := by
  cases c with
  | f2f => exact Or.inl rfl
  | sr => exact Or.inl (Or.inl rfl)
  | wireless => exact h

/-- The exit of a well-formed line instance, its distance and its membership. -/
theorem line_facts {P : Parts} (hline : P.domain = Family.Domain.Line.meaning)
    {w : SearchInstance} (hw : WellFormed P w) :
    1 ≤ |w.hidden 0| ∧ dist w.start w.hidden = |w.hidden 0| ∧
      (!₂[w.hidden 0, 0] : E) = w.hidden ∧ w.hidden ∈ w.exits := by
  have hd := domainOk_line hline hw
  exact ⟨hd.2.1, dist_start_hidden w hd.2.2.2.1 hd.1, (hidden_eq_linePoint hd.1).symm,
    hd.2.2.2.2⟩

end MobilityMatters.Survey.EvacuationRows.LinePlan
