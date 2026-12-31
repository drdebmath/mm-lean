module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Byzantine
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Search: adaptive Byzantine messages (engine finding SE-byz-adaptive)

Hub task #794, design contract approved by the coordinator on 8 Dec 2026.  An **engine-level**
component: it is wired into no generated model, and `Compose.lean`, the Byzantine fault file
(`Assumptions/Model/Faults/Byzantine.lean`) and every generated model are untouched.

## The finding

On the Search engine the claims of the Byzantine robots are a **fixed schedule** `w.lies` of the
instance (`Byzantine.message`), and the communication condition `Compose.CommOk` asks only that a
change of movement be preceded by a change of message.  A source adversary whose lies are a
**rule read from the run** ("claim `p` while you are at `p`") is realised by a fixed schedule only
when the rule has a fixed point on the run of that schedule, and the engine does not provide one.

## Source

[Czyzowicz2017Faulty] (SIROCCO 2017, LNCS pagination), p. 171:

> Lemma 5. If property P(T) holds then we can achieve a lower bound of T + √3 on evacuation in the
> presence of a Byzantine robot.

Proof, case 2 (p. 171): "If, say, r2 visited point B, then have r1 claim that the exit is located
at point B, and r2 claim that the exit is located at point A (which will happen as soon as the
robots reach those points)."  Quantifiers: for every algorithm there is an adversary (faulty robot,
exit, and lies) whose lies are chosen *during* the run, as a function of the trajectories.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Czyzowicz2017Faulty] Lemma 5, p. 171 (lower bound T + √3, adaptive Byzantine claims) | `Claims.evacuation.disk_three_byzantine.obligation_lb_Czyzowicz2017Faulty_disk_three_byzantine_0` | WITHHELD: NOT FORMALISED on this engine (SE-byz-adaptive) |
| engine fact: the older (fixed-schedule) reading is recovered for trajectory-free rules | `realises_of_trajectoryFree`, `message_eq_ruleMessage_of_trajectoryFree`, `silent_realised` | PROVED (engine fact, no survey row) |
| engine fact: a unit-speed, strictly causal trajectory family that no fixed schedule realises under "claims `p` while at `p`" | `no_realising_schedule`, `no_schedule_realises_claimsWhileAt` (with `traj_dist_le`, `traj_strictCausal`, `traj_news`) | PROVED (engine fact on an abstract trajectory family, not a model instance) |

Affected builders: the Search fault value `byzantine`, used by the variants
`evacuation/disk_three_byzantine`, `disk_search_byzantine`, `disk_byzantine_f2f`,
`disk_byzantine_wireless` and `linear_search/line_byzantine`.  Only Lemma 5 of
[Czyzowicz2017Faulty] is in the scope of this task; the lower rows of the other variants are not
re-examined here.

Remark (no row change): the **upper** bound rows are unaffected.  An algorithm correct against
every fixed lie schedule is correct against every adaptive adversary whose execution exists, since
the lies of that execution are, in hindsight, a fixed schedule.

## What the separating execution shows

`no_realising_schedule` is stated on an **abstract trajectory family** `traj p e : (ℝ → Option E²)
→ ℝ → E²` (one robot, which is also the liar), not on a `SearchInstance` of a generated model.  The
family moves at unit speed (`traj_dist_le`) and is strictly causal (`traj_strictCausal`: its
position up to time `s` depends only on the schedule on `[0, s)`; `traj_news` is the `CommOk`
news condition with `u < s`).  Yet no schedule is a fixed point of the rule "claim `p` exactly
while at `p`".  Hence **strict causality alone does not repair SE-byz-adaptive**: an adaptive
engine must define the execution from the rule (for instance with a discrete or event-time
semantics), not as a fixed point of schedules.
-/

namespace MobilityMatters.Assemble.Search.AdaptiveMessages

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MeasureTheory
open Classical

/-! ## Lie rules and their realisation by a fixed schedule -/

/-- A **lie rule** for a team of `k` robots: the claim of robot `j` at time `u`, read from the
trajectories of the run. -/
abbrev LieRule (k : ℕ) : Type :=
  (Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) → Fin k → ℝ → Option (EuclideanSpace ℝ (Fin 2))

/-- The rule of [Czyzowicz2017Faulty], Lemma 5, case 2 (p. 171): a robot claims the point `p`
exactly while it is at `p`. -/
noncomputable def claimsWhileAt {k : ℕ} (p : EuclideanSpace ℝ (Fin 2)) : LieRule k :=
  fun γ j u => if γ j u = p then some p else none

/-- The **message under a rule**: the analogue of `Byzantine.message` with the claims of the
faulty robots given by the rule `ρ` applied to the run. -/
noncomputable def ruleMessage (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ)
    (ρ : LieRule alg.k) (j : Fin alg.k) (u : ℝ) : Option (EuclideanSpace ℝ (Fin 2)) :=
  if j.val ∈ w.faulty then ρ (alg.γ w r) j u
  else if alg.γ w r j u = w.hidden then some w.hidden else none

/-- The fixed schedule `w.lies` **realises** the rule `ρ` in the run of `alg` with the random
choices `r`: it is a fixed point of `ρ` on its own run. -/
def Realises (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ)
    (ρ : LieRule alg.k) : Prop :=
  ∀ j : Fin alg.k, j.val ∈ w.faulty → ∀ u : ℝ, 0 ≤ u → w.lies j.val u = ρ (alg.γ w r) j u

/-- **Strict causality** of a strategy: two lie schedules that agree on `[0, s)` give runs that
agree on `[0, s]`. -/
def StrictCausal (alg : SearchStrategy) : Prop :=
  ∀ (w : SearchInstance) (L L' : ℕ → ℝ → Option (EuclideanSpace ℝ (Fin 2))) (s : ℝ),
    (∀ (n : ℕ) (u : ℝ), 0 ≤ u → u < s → L n u = L' n u) →
    ∀ (r : Fin alg.k → ℝ) (i : Fin alg.k) (t : ℝ), 0 ≤ t → t ≤ s →
      alg.γ { w with lies := L } r i t = alg.γ { w with lies := L' } r i t

/-- On a realising schedule the engine's message is the message under the rule. -/
theorem message_eq_ruleMessage {alg : SearchStrategy} {w : SearchInstance}
    {r : Fin alg.k → ℝ} {ρ : LieRule alg.k} (h : Realises alg w r ρ) (j : Fin alg.k) {u : ℝ}
    (hu : 0 ≤ u) :
    Assumptions.Model.Faults.Byzantine.message alg w r j u = ruleMessage alg w r ρ j u := by
  unfold Assumptions.Model.Faults.Byzantine.message ruleMessage
  by_cases hj : j.val ∈ w.faulty
  · rw [ite_eq_left hj, ite_eq_left hj]
    exact h j hj u hu
  · rw [ite_eq_right hj, ite_eq_right hj]

/-! ## Recovery of the older reading on its subcase -/

/-- A rule is **trajectory-free** when it does not read the run. -/
def TrajectoryFree {k : ℕ} (ρ : LieRule k) : Prop := ∀ γ γ', ρ γ = ρ γ'

/-- The fixed schedule of a rule, read on any run (the constant one). -/
noncomputable def scheduleOf {k : ℕ} (ρ : LieRule k) :
    ℕ → ℝ → Option (EuclideanSpace ℝ (Fin 2)) :=
  fun n u => if h : n < k then ρ (fun _ _ => 0) ⟨n, h⟩ u else none

/-- **Recovery**: a trajectory-free rule is realised by its fixed schedule, for every strategy,
instance and random choices. -/
theorem realises_of_trajectoryFree (alg : SearchStrategy) (w : SearchInstance)
    (r : Fin alg.k → ℝ) (ρ : LieRule alg.k) (hρ : TrajectoryFree ρ) :
    Realises alg { w with lies := scheduleOf ρ } r ρ := by
  intro j _ u _
  show (if h : j.val < alg.k then ρ (fun _ _ => 0) ⟨j.val, h⟩ u else none) = _
  rw [dite_eq_left j.isLt]
  exact congrFun (congrFun (hρ _ _) j) u

/-- For a trajectory-free rule the engine's message on the instance with the rule's schedule is
the message under the rule. -/
theorem message_eq_ruleMessage_of_trajectoryFree (alg : SearchStrategy) (w : SearchInstance)
    (r : Fin alg.k → ℝ) (ρ : LieRule alg.k) (hρ : TrajectoryFree ρ) (j : Fin alg.k) {u : ℝ}
    (hu : 0 ≤ u) :
    Assumptions.Model.Faults.Byzantine.message alg { w with lies := scheduleOf ρ } r j u =
      ruleMessage alg { w with lies := scheduleOf ρ } r ρ j u :=
  message_eq_ruleMessage (realises_of_trajectoryFree alg w r ρ hρ) j hu

/-- **Silent faults** (SE-fault-motion): the silent rule is realised by the silent schedule. -/
theorem silent_realised (alg : SearchStrategy) (w : SearchInstance) (r : Fin alg.k → ℝ)
    (hw : w.lies = fun _ _ => none) : Realises alg w r (fun _ _ _ => none) := by
  intro j _ u _
  rw [hw]

/-! ## The separating execution (an abstract trajectory family) -/

/-- The times in `[1, s)` at which the schedule `L` claims `p`. -/
def claimTimes (p : EuclideanSpace ℝ (Fin 2)) (L : ℝ → Option (EuclideanSpace ℝ (Fin 2)))
    (s : ℝ) : Set ℝ :=
  Set.Ico 1 s ∩ {u | L u = some p}

/-- `f_L(s)`: the (outer Lebesgue) measure of the claim times in `[1, s)`. -/
noncomputable def claimedTime (p : EuclideanSpace ℝ (Fin 2))
    (L : ℝ → Option (EuclideanSpace ℝ (Fin 2))) (s : ℝ) : ℝ :=
  (volume (claimTimes p L s)).toReal

/-- The trajectory for the schedule `L`: from `0` straight to `p` on `[0, 1]`, then at
`p + f_L(s) e`. -/
noncomputable def traj (p e : EuclideanSpace ℝ (Fin 2))
    (L : ℝ → Option (EuclideanSpace ℝ (Fin 2))) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if s ≤ 1 then s • p else p + claimedTime p L s • e

/-- Strict causality of a trajectory family indexed by lie schedules. -/
def StrictCausalFamily
    (γ : (ℝ → Option (EuclideanSpace ℝ (Fin 2))) → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ (L L' : ℝ → Option (EuclideanSpace ℝ (Fin 2))) (s : ℝ),
    (∀ u, 0 ≤ u → u < s → L u = L' u) → ∀ t, t ≤ s → γ L t = γ L' t

section Family

variable {p e : EuclideanSpace ℝ (Fin 2)} {L : ℝ → Option (EuclideanSpace ℝ (Fin 2))}

theorem claimTimes_ne_top (p : EuclideanSpace ℝ (Fin 2))
    (L : ℝ → Option (EuclideanSpace ℝ (Fin 2))) (s : ℝ) : volume (claimTimes p L s) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.inter_subset_left)

theorem claimedTime_nonneg {s : ℝ} : 0 ≤ claimedTime p L s := ENNReal.toReal_nonneg

theorem claimedTime_one : claimedTime p L 1 = 0 := by
  simp [claimedTime, claimTimes]

/-- `f_L` is monotone. -/
theorem claimedTime_mono {s s' : ℝ} (h : s ≤ s') : claimedTime p L s ≤ claimedTime p L s' :=
  ENNReal.toReal_mono (claimTimes_ne_top p L s')
    (measure_mono (Set.inter_subset_inter_left _ (Set.Ico_subset_Ico_right h)))

/-- `f_L` grows at most at unit rate (outer-measure subadditivity). -/
theorem claimedTime_le_add {s s' : ℝ} (h : s ≤ s') :
    claimedTime p L s' ≤ claimedTime p L s + (s' - s) := by
  have hsub : claimTimes p L s' ⊆ claimTimes p L s ∪ Set.Ico s s' := by
    rintro u ⟨⟨h1, h2⟩, h3⟩
    by_cases hu : u < s
    · exact Or.inl ⟨⟨h1, hu⟩, h3⟩
    · exact Or.inr ⟨not_lt.mp hu, h2⟩
  have h1 : volume (claimTimes p L s') ≤
      volume (claimTimes p L s) + ENNReal.ofReal (s' - s) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Ico]
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨claimTimes_ne_top p L s, ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add (claimTimes_ne_top p L s) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h)] at h2
  exact h2

/-- `f_L` is 1-Lipschitz. -/
theorem claimedTime_lipschitz (s s' : ℝ) :
    |claimedTime p L s - claimedTime p L s'| ≤ |s - s'| := by
  rcases le_total s s' with h | h
  · have a := claimedTime_mono (p := p) (L := L) h
    have b := claimedTime_le_add (p := p) (L := L) h
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le]
    constructor <;> linarith
  · have a := claimedTime_mono (p := p) (L := L) h
    have b := claimedTime_le_add (p := p) (L := L) h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le]
    constructor <;> linarith

theorem traj_dist_le_of_le (hp : ‖p‖ ≤ 1) (he : ‖e‖ = 1) {t t' : ℝ} (h : t ≤ t') :
    dist (traj p e L t) (traj p e L t') ≤ t' - t := by
  have key : ∀ a b : ℝ, dist (p + a • e) (p + b • e) = |a - b| := by
    intro a b
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one,
      Real.norm_eq_abs]
  by_cases h1 : t' ≤ 1
  · have ht : t ≤ 1 := h.trans h1
    unfold traj
    rw [ite_eq_left ht, ite_eq_left h1, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp)]
  · by_cases h2 : t ≤ 1
    · unfold traj
      rw [ite_eq_left h2, ite_eq_right h1]
      have hpt : dist (t • p) p ≤ 1 - t := by
        have hsm : t • p - p = (t - 1) • p := by rw [sub_smul, one_smul]
        rw [dist_eq_norm, hsm, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hp)]
      have hpe : dist p (p + claimedTime p L t' • e) ≤ t' - 1 := by
        have hk := key 0 (claimedTime p L t')
        rw [zero_smul, add_zero] at hk
        rw [hk, zero_sub, abs_neg, abs_of_nonneg claimedTime_nonneg]
        have hb := claimedTime_le_add (p := p) (L := L) (le_of_lt (not_le.mp h1))
        rw [claimedTime_one] at hb
        linarith
      linarith [dist_triangle (t • p) p (p + claimedTime p L t' • e)]
    · unfold traj
      rw [ite_eq_right h2, ite_eq_right h1, key]
      have a := claimedTime_mono (p := p) (L := L) h
      have b := claimedTime_le_add (p := p) (L := L) h
      rw [abs_of_nonpos (by linarith)]
      linarith

/-- **Unit speed**: for `‖p‖ ≤ 1` (a point of the unit circle) and a unit vector `e` the
trajectory is 1-Lipschitz, hence continuous. -/
theorem traj_dist_le (hp : ‖p‖ ≤ 1) (he : ‖e‖ = 1) (t t' : ℝ) :
    dist (traj p e L t) (traj p e L t') ≤ |t - t'| := by
  rcases le_total t t' with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [traj_dist_le_of_le (L := L) hp he h]
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact traj_dist_le_of_le hp he h

/-- `f_L(s)` depends only on the schedule on `[1, s)`. -/
theorem claimedTime_congr {L L' : ℝ → Option (EuclideanSpace ℝ (Fin 2))} {s : ℝ}
    (h : ∀ u, 1 ≤ u → u < s → L u = L' u) : claimedTime p L s = claimedTime p L' s := by
  have hset : claimTimes p L s = claimTimes p L' s := by
    ext u
    constructor
    · rintro ⟨hu, hL⟩
      refine ⟨hu, ?_⟩
      show L' u = some p
      rw [← h u hu.1 hu.2]
      exact hL
    · rintro ⟨hu, hL⟩
      refine ⟨hu, ?_⟩
      show L u = some p
      rw [h u hu.1 hu.2]
      exact hL
  unfold claimedTime
  rw [hset]

/-- **Strict causality** of the family. -/
theorem traj_strictCausal (p e : EuclideanSpace ℝ (Fin 2)) : StrictCausalFamily (traj p e) := by
  intro L L' s h t ht
  unfold traj
  split_ifs with h1
  · rfl
  · rw [claimedTime_congr (p := p) (fun u hu1 hu2 => h u (by linarith) (by linarith))]

/-- The **news condition** of `CommOk`, with a strictly earlier message change. -/
theorem traj_news (p e : EuclideanSpace ℝ (Fin 2)) {L L' : ℝ → Option (EuclideanSpace ℝ (Fin 2))}
    {t : ℝ} (h : traj p e L t ≠ traj p e L' t) : ∃ u, 0 ≤ u ∧ u < t ∧ L u ≠ L' u := by
  by_contra hne
  push Not at hne
  exact h (traj_strictCausal p e L L' t hne t le_rfl)

theorem traj_eq_p_iff (he : e ≠ 0) {u : ℝ} (hu : 1 ≤ u) :
    traj p e L u = p ↔ claimedTime p L u = 0 := by
  unfold traj
  split_ifs with h1
  · have hu1 : u = 1 := le_antisymm h1 hu
    subst hu1
    simp [claimedTime_one]
  · constructor
    · intro h
      have h' : p + claimedTime p L u • e = p + 0 := by rw [h, add_zero]
      exact (smul_eq_zero.mp (add_left_cancel h')).resolve_right he
    · intro h
      rw [h, zero_smul, add_zero]

/-- **No realising schedule** (engine fact, abstract trajectory family): for `e ≠ 0` no schedule
`L` claims `p` at exactly the times `u ≥ 1` at which `traj p e L` is at `p`. -/
theorem no_realising_schedule (he : e ≠ 0) :
    ¬ ∃ L : ℝ → Option (EuclideanSpace ℝ (Fin 2)),
      ∀ u, 1 ≤ u → (L u = some p ↔ traj p e L u = p) := by
  rintro ⟨L, hL⟩
  have key : ∀ u, 1 < u → claimedTime p L u ≠ 0 := by
    intro u hu h0
    have hsub : Set.Ico (1 : ℝ) u ⊆ claimTimes p L u := by
      intro v hv
      refine ⟨hv, ?_⟩
      show L v = some p
      rw [hL v hv.1, traj_eq_p_iff he hv.1]
      have hm := claimedTime_mono (p := p) (L := L) hv.2.le
      rw [h0] at hm
      exact le_antisymm hm claimedTime_nonneg
    have heq : claimTimes p L u = Set.Ico 1 u :=
      Set.Subset.antisymm Set.inter_subset_left hsub
    have hval : claimedTime p L u = u - 1 := by
      unfold claimedTime
      rw [heq, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
    linarith
  have hsub : claimTimes p L 2 ⊆ {1} := by
    rintro v ⟨⟨hv1, _⟩, hv⟩
    rcases eq_or_lt_of_le hv1 with h | hlt
    · exact Set.mem_singleton_iff.mpr h.symm
    · exact (key v hlt ((traj_eq_p_iff he hv1).mp ((hL v hv1).mp hv))).elim
  have h0 : claimedTime p L 2 = 0 := by
    unfold claimedTime
    rw [measure_mono_null hsub (measure_singleton 1), ENNReal.toReal_zero]
  exact key 2 (by norm_num) h0

/-- **No fixed schedule realises "claims `p` while at `p`"** on the family (one robot, the liar
being robot `0`): the paper's rule of Lemma 5, case 2, has no fixed point here. -/
theorem no_schedule_realises_claimsWhileAt (he : e ≠ 0) :
    ¬ ∃ L : ℝ → Option (EuclideanSpace ℝ (Fin 2)),
      ∀ u, 1 ≤ u → L u = claimsWhileAt (k := 1) p (fun _ => traj p e L) 0 u := by
  rintro ⟨L, hL⟩
  refine no_realising_schedule (p := p) he ⟨L, fun u hu => ?_⟩
  rw [hL u hu]
  unfold claimsWhileAt
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩

end Family

end MobilityMatters.Assemble.Search.AdaptiveMessages
