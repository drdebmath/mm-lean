module

public import MobilityMatters.Formalization.Bound.EnergyDelivery.PathUniform
public import MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformChart
public import MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformUpper
public import MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPushSchedule

@[expose] public section

/-!
# Energy delivery, paths with equal budgets: Lemma 1 and Remark 1 of [Anaya2014Convergecast]

Hub task 903. Source: [Anaya2014Convergecast], Section 2.1, Lemma 1 and Remark 1 (PDF p. 4-5):
on a line with agents at `Pos[1] ≤ … ≤ Pos[n]`, power `P` each, source `s < t` target: if some
carry strategy moves the information from `s` to `t`, the **push** strategy
(`b₁ = min(Pos[1], s)`, `bᵢ = min(fᵢ₋₁, Pos[i])`, `fᵢ = P + 2bᵢ - Pos[i]`) does, and its `fₙ` is
the farthest reachable point, so delivery is decided by `fₙ ≥ t`.

Here (coordinator ruling on #903, option C, 8 Dec 2026) this is proved over the model's own
`Feasible` (`Assemble/EnergyDelivery.lean`) for every well-formed instance of the variant
(`InstanceOk axes_path_uniform`): the path graph is a segment of the line through a chart
(`LineChart`, which exists: `exists_lineChart`), agents are listed by position (`σ`), and the
push frontier is `pushReach` (`pushStep` is the paper's update; the `max` with the previous
frontier only matters for the agents the paper excludes by `|s - Pos[1]| < P`,
`|t - Pos[n]| < P`). The source-to-target orientation `s ≤ t` is the paper's `s < t` (with
`s = t` trivial); the reflected chart covers the other orientation (`LineChart.neg`). The
linear running time is not a statement of the model (see below).

The two rows of the variant are generated as `ClaimT M finite finite finite (bigO (fun w =>
M.team w))`; the assembled model sets `time _ _ := 0`, `timeBounded _ _ := False`, so both
bound statements are false at the model (coordinator rulings 28 Nov and 8 Dec 2026: they stay
STATED ONLY (TIME NOT MODELLED); the negations below record the model artefact, not a refutation
of the paper).

| Source | Lean name | Status |
|---|---|---|
| Lemma 1 + Remark 1 (p. 4-5): with agents sorted by position, a schedule exists iff `t ≤ fₙ` of the push | `anaya2014_lemma1_push` | PROVED (from the split pieces #3113-#3116, all sorry-free); non-row theorem |
| Remark 1: delivery is decided by the push frontier, on every instance of the variant | `anaya2014_remark1_decides` | PROVED; non-row theorem |
| Reflection of a line chart | `LineChart.neg` | PROVED |
| [Anaya2014Convergecast] linear-time planner (row `obligation_Anaya2014Convergecast_path_uniform_0`) | `not_obligation_Anaya2014Convergecast_path_uniform_0_at_model` | STATED ONLY (TIME NOT MODELLED); the negation records the model artefact |
| Survey optimality, time linear, upper half (row `obligation_optimal_time_path_uniform_upper`) | `not_obligation_optimal_time_path_uniform_upper_at_model` | STATED ONLY (TIME NOT MODELLED); same |
| No `ClaimT` with a time bound `O(f)` holds in an assembled energy-delivery model | `no_time_claimT` | PROVED (a fact about the model) |

NOT FORMALISED: the `O(n)` running time (no unit-cost arithmetic model; option B of note 17559 is
held for the user) and the pull strategy of Lemma 1.
-/

namespace MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.EnergyDelivery
open MobilityMatters.Survey.EnergyDelivery.Models
open MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPush
open MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformChart
open MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformUpper
open MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPushSchedule

/-- **The planner's time is not modelled**: no claim (option A, `ClaimT`) with a time bound
`O(f)` holds in an assembled energy-delivery model, whatever the team class, the colour bound
and the memory bound. The claim's guard gives a covered instance, and the time bound asks for
`timeBounded` there, which is `False` in the assembled model. -/
theorem no_time_claimT (ax : EDAxes) (g : EDGoal) (a c b : Bound EInstance)
    (f : EInstance → ℕ) :
    ¬ ClaimT (assemble ax g) a c b (.bigO f) := by
  rintro ⟨alg, C, ⟨w, hw⟩, -, -, ⟨-, hb⟩, -⟩
  exact hb w hw

/-- **Row `obligation_Anaya2014Convergecast_path_uniform_0` is false at the variant's model**:
its `O(k)` time bound cannot hold, since the model does not model the planner's time. -/
theorem not_obligation_Anaya2014Convergecast_path_uniform_0_at_model :
    ¬ Claims.energy_delivery.obligation_Anaya2014Convergecast_path_uniform_0_at_model :=
  no_time_claimT axes_path_uniform familyGoal _ _ _ _

/-- **Row `obligation_optimal_time_path_uniform_upper` is false at the variant's model**, for
the same reason. -/
theorem not_obligation_optimal_time_path_uniform_upper_at_model :
    ¬ Claims.energy_delivery.obligation_optimal_time_path_uniform_upper_at_model :=
  no_time_claimT axes_path_uniform familyGoal _ _ _ _

/-- The **reflected chart** `x ↦ -C x` is a line chart of `[-hi, -lo]`. -/
theorem _root_.MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPush.LineChart.neg
    {w : EInstance} {C : Pt w.n → ℝ} {pt : ℝ → Pt w.n} {lo hi : ℝ}
    (hC : LineChart w C pt lo hi) :
    LineChart w (fun x => -C x) (fun r => pt (-r)) (-hi) (-lo) := by
  obtain ⟨h1, h2, h3, h4⟩ := hC
  refine ⟨fun x y hx hy => ?_, fun v => ?_, fun r hr => ?_, fun r hr r' hr' => ?_⟩
  · rw [show -C x - -C y = -(C x - C y) by ring, abs_neg]; exact h1 x y hx hy
  · obtain ⟨⟨a, b⟩, e⟩ := h2 v
    exact ⟨⟨neg_le_neg b, neg_le_neg a⟩, by simpa using e⟩
  · have hr' : -r ∈ Set.Icc lo hi := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    obtain ⟨hv, e⟩ := h3 (-r) hr'
    exact ⟨hv, by simp [e]⟩
  · have a : -r ∈ Set.Icc lo hi := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have b : -r' ∈ Set.Icc lo hi := ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
    have := h4 _ a _ b
    rwa [show -r - -r' = -(r - r') by ring, abs_neg] at this

/-- **[Anaya2014Convergecast] Lemma 1 and Remark 1** (p. 5), over the model's `Feasible`: on a
well-formed instance of the variant, with a line chart, the agents listed by position (`σ`)
and `C src ≤ C tgt`, some schedule is feasible within the budgets iff the target is at most the
push frontier `fₙ`. -/
theorem anaya2014_lemma1_push (w : EInstance) (hw : InstanceOk axes_path_uniform w) (P : ℝ)
    (hP : ∀ i, w.budget i = P)
    {C : Pt w.n → ℝ} {pt : ℝ → Pt w.n} {lo hi : ℝ} (hC : LineChart w C pt lo hi)
    (σ : List (Fin w.k)) (hσ : σ.Perm (List.finRange w.k))
    (hst : C (.node w.src) ≤ C (.node w.tgt))
    (hsort : (σ.map fun i => C (.node (w.start i))).Pairwise (· ≤ ·)) :
    (∃ S, Feasible w 1 S) ↔
      C (.node w.tgt) ≤ pushReach P (C (.node w.src)) (σ.map fun i => C (.node (w.start i))) := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨l, hl, hle⟩ := feasible_tgt_le_pushReach w P hP hC S hS
    have hsub : l.Subperm σ :=
      List.subperm_of_subset hl (fun i _ => hσ.symm.subset (List.mem_finRange i))
    obtain ⟨l', hp, hs⟩ := hsub
    have hsub' : (l.map fun i => C (.node (w.start i))).Subperm
        (σ.map fun i => C (.node (w.start i))) := ⟨_, hp.map _, hs.map _⟩
    exact hle.trans (pushReach_le_of_subperm_sorted P _ hsub' hsort)
  · intro ht
    have hk : 0 < w.k := hw.2.2.2.1
    have hP0 : 0 ≤ P := by rw [← hP ⟨0, hk⟩]; exact (hw.2.2.1 _).le
    exact exists_feasible_of_le_pushReach w P hP0 hP hC σ
      (hσ.nodup_iff.mpr (List.nodup_finRange _)) hst ht

/-- **Remark 1: the push frontier decides delivery** on every well-formed instance of the
variant: a chart oriented from source to target and the agents sorted by position exist. -/
theorem anaya2014_remark1_decides (w : EInstance) (hw : InstanceOk axes_path_uniform w)
    (P : ℝ) (hP : ∀ i, w.budget i = P) :
    ∃ (C : Pt w.n → ℝ) (pt : ℝ → Pt w.n) (lo hi : ℝ) (σ : List (Fin w.k)),
      LineChart w C pt lo hi ∧ σ.Perm (List.finRange w.k) ∧
      (σ.map fun i => C (.node (w.start i))).Pairwise (· ≤ ·) ∧
      C (.node w.src) ≤ C (.node w.tgt) ∧
      ((∃ S, Feasible w 1 S) ↔
        C (.node w.tgt) ≤ pushReach P (C (.node w.src)) (σ.map fun i => C (.node (w.start i)))) := by
  obtain ⟨C₀, pt₀, lo₀, hi₀, hC₀⟩ :=
    exists_lineChart w hw.1 hw.2.1
      (by simpa [InstanceOk, axes_path_uniform, GraphClass.holds] using hw.2.2.2.2.2)
  have key : ∀ (C : Pt w.n → ℝ) (pt : ℝ → Pt w.n) (lo hi : ℝ), LineChart w C pt lo hi →
      C (.node w.src) ≤ C (.node w.tgt) →
      ∃ (C : Pt w.n → ℝ) (pt : ℝ → Pt w.n) (lo hi : ℝ) (σ : List (Fin w.k)),
      LineChart w C pt lo hi ∧ σ.Perm (List.finRange w.k) ∧
      (σ.map fun i => C (.node (w.start i))).Pairwise (· ≤ ·) ∧
      C (.node w.src) ≤ C (.node w.tgt) ∧
      ((∃ S, Feasible w 1 S) ↔
        C (.node w.tgt) ≤ pushReach P (C (.node w.src)) (σ.map fun i => C (.node (w.start i)))) := by
    intro C pt lo hi hC hst
    let r : Fin w.k → Fin w.k → Prop := fun i j => C (.node (w.start i)) ≤ C (.node (w.start j))
    have : Std.Total r := ⟨fun i j => le_total _ _⟩
    have : IsTrans (Fin w.k) r := ⟨fun i j l h1 h2 => le_trans h1 h2⟩
    classical
    let σ := (List.finRange w.k).insertionSort r
    have hσ : σ.Perm (List.finRange w.k) := List.perm_insertionSort r _
    have hs : (σ.map fun i => C (.node (w.start i))).Pairwise (· ≤ ·) :=
      List.pairwise_map.mpr (List.pairwise_insertionSort r _)
    exact ⟨C, pt, lo, hi, σ, hC, hσ, hs, hst, anaya2014_lemma1_push w hw P hP hC σ hσ hst hs⟩
  rcases le_total (C₀ (.node w.src)) (C₀ (.node w.tgt)) with h | h
  · exact key C₀ pt₀ lo₀ hi₀ hC₀ h
  · exact key _ _ _ _ hC₀.neg (neg_le_neg h)

end MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformRemaining
