module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressVisibleNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.BridgeNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemmas 5.1, 5.4-5.7): termination, mutual visibility, epoch bound for `poudelProgNC`

Hub task #1728, restubbed by #1722 (coordinator ruling 27 Nov 2026) over `ProgramNC`: the former
statement `Program.ProgressStmt` is refuted (`Counter1766.progress_false`,
`Lean/ownscratch/lane2/Refute1728.lean`).  Status: PROVED (28 Nov 2026).

| source | Lean name | status |
|---|---|---|
| [Poudel2021FaultTolerant] Lemmas 5.1, 5.4-5.7 (f = 0): still and mutually visible after `10 k + 10` epochs | `progress` | PROVED (pieces ProgressCoreNC, ProgressVisibleNC, BridgeNC, SafetyNC) |

Route.  Reuse the dest-independent arguments of the old pieces (potential = sum of colours + number
terminated, `ProgressFacts`, `ProgressWindow`, `ProgressOrder`; `VisibleGapL.vpa_gapL`): copy and
adapt them to `poudelProgNC` (`ruleNC_colour_mono`, `ruleNC_stays`, `ruleNC_final`,
`GeometryNC.ruleNC_eq_gruleNC`, `BridgeNC.compute_gruleNC`).  The point the old program missed
(Lemma 5.1): while a robot of the lowest non-`Final` line `L` is not `Final`, every robot of the
next line up that looks sees a non-`Final` robot South.  Sketch: nothing lies strictly between
`Hor(L)` and `Hor(L+1)`, so an upper robot sees every robot left on `Hor(L)`; a `Transit` mover `p`
is seen because (i) a robot still at the *Look* of `p` (seen by `p`, or hidden behind a seen one)
never gets between (`GeometryNC.destNCσ_sees_all`), (ii) a robot of `L` that moves after that
*Look* is on the far side of the nearest seen line robot `r_j` of `p` (it moves outward, and the
segment from an upper robot to any point of the move of `p` crosses `Hor(L)` strictly on the side
of `p` of `r_j`: `destNCσ_sees_all` with `a` the upper robot, `b = r_j`), (iii) the inner
neighbour waits while it sees `p` `Transit` (by (i)).  Split wide (invariant, window, final
visibility).  If the statement is false for `poudelProgNC`, prove the counterexample and give up
blocked.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Progress

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC

open Classical in
/-- The potential: the sum of the colours plus the number of robots terminated before `t`. -/
noncomputable def pg_pot {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (t : ℕ) : ℕ :=
  (∑ i, (ProgressCoreNC.colAt r t i).val) +
    (Finset.univ.filter (fun i => ∃ t' < t, r.HaltsAt t' i)).card

/-- If `m` epochs on `C` run from `s` to `t`, then `s ≤ t` (induction on `m`). -/
theorem pg_epochs_le {k : ℕ} {inst : PlaneInstance k} {r : RunNC k inst} {C : Set (Fin k)} :
    ∀ {m s t : ℕ}, r.EpochsOn C m s t → s ≤ t
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨_, hu, hrest⟩ => hu.1.trans (pg_epochs_le hrest)

open Classical in
/-- The potential never decreases along an admitted run obeying the step rule: `t ≤ t'` gives `pg_pot r t ≤ pg_pot r t'`, since colours are monotone and the set of terminated robots only grows. -/
theorem pg_pot_mono {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : ProgressCoreNC.StepRule r) {t t' : ℕ} (h : t ≤ t') :
    pg_pot r t ≤ pg_pot r t' := by
  unfold pg_pot
  refine add_le_add (Finset.sum_le_sum fun i _ =>
    ProgressCoreNC.colour_mono inst r d hadm hstep h i) (Finset.card_le_card ?_)
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  obtain ⟨-, t0, ht0, hh⟩ := hi
  exact ⟨Finset.mem_univ _, t0, by omega, hh⟩

open Classical in
/-- The potential is bounded by `3 * k`: each colour value is below `3` and at most `k` robots can be terminated. -/
theorem pg_pot_le {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (t : ℕ) :
    pg_pot r t ≤ 3 * k := by
  unfold pg_pot
  have h1 : (∑ i, (ProgressCoreNC.colAt r t i).val) ≤ ∑ _i : Fin k, 2 :=
    Finset.sum_le_sum fun i _ => by have := (ProgressCoreNC.colAt r t i).isLt; omega
  have h2 := Finset.card_filter_le (Finset.univ : Finset (Fin k))
    (fun i => ∃ t' < t, r.HaltsAt t' i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

open Classical in
/-- The potential strictly increases from `t` to `t + 1` when some robot `i` changes colour at that step, or halts at `t` for the first time (hypothesis `hi` negates: colour unchanged and, if halting at `t`, already halted earlier). -/
theorem pg_pot_succ {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : ProgressCoreNC.StepRule r) (t : ℕ) (i : Fin k)
    (hi : ¬ (ProgressCoreNC.colAt r (t + 1) i = ProgressCoreNC.colAt r t i ∧
      (r.HaltsAt t i → ∃ t' < t, r.HaltsAt t' i))) :
    pg_pot r t < pg_pot r (t + 1) := by
  have hsub : (Finset.univ.filter (fun i => ∃ t' < t, r.HaltsAt t' i)) ⊆
      (Finset.univ.filter (fun i => ∃ t' < t + 1, r.HaltsAt t' i)) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    obtain ⟨-, t0, ht0, hh⟩ := hj
    exact ⟨Finset.mem_univ _, t0, by omega, hh⟩
  have hsum : (∑ j, (ProgressCoreNC.colAt r t j).val) ≤ ∑ j, (ProgressCoreNC.colAt r (t + 1) j).val :=
    Finset.sum_le_sum fun j _ => ProgressCoreNC.colour_mono inst r d hadm hstep (Nat.le_succ t) j
  unfold pg_pot
  by_cases hc : ProgressCoreNC.colAt r (t + 1) i = ProgressCoreNC.colAt r t i
  · have hh : r.HaltsAt t i ∧ ¬ ∃ t' < t, r.HaltsAt t' i := by
      by_contra hn
      exact hi ⟨hc, fun h => by by_contra h'; exact hn ⟨h, h'⟩⟩
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
      ⟨i, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, t, by omega, hh.1⟩,
        by rw [Finset.mem_filter]; exact fun h => hh.2 h.2⟩)
    omega
  · have hle := ProgressCoreNC.colour_mono inst r d hadm hstep (Nat.le_succ t) i
    have hlt : (ProgressCoreNC.colAt r t i).val < (ProgressCoreNC.colAt r (t + 1) i).val :=
      lt_of_le_of_ne hle (fun h => hc (Fin.ext h).symm)
    have hs : (∑ j, (ProgressCoreNC.colAt r t j).val) < ∑ j, (ProgressCoreNC.colAt r (t + 1) j).val :=
      Finset.sum_lt_sum (fun j _ => ProgressCoreNC.colour_mono inst r d hadm hstep (Nat.le_succ t) j)
        ⟨i, Finset.mem_univ _, hlt⟩
    have := Finset.card_le_card hsub
    omega

/-- If the window `[s, u)` is not quiet (some robot changes colour or halts for the first time in it), the potential strictly increases: `pg_pot r s < pg_pot r u`. -/
theorem pg_pot_step {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : ProgressCoreNC.StepRule r) {s u : ℕ}
    (hq : ¬ ProgressCoreNC.Quiet r s u) : pg_pot r s < pg_pot r u := by
  unfold ProgressCoreNC.Quiet at hq
  push Not at hq
  obtain ⟨t, hst, htu, i, hi⟩ := hq
  have h := pg_pot_succ inst r d hadm hstep t i (by
    rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := hi h1
    obtain ⟨t', ht', h5⟩ := h2 h3
    exact h4 t' ht' h5)
  have h1 := pg_pot_mono inst r d hadm hstep hst
  have h2 := pg_pot_mono inst r d hadm hstep (show t + 1 ≤ u by omega)
  omega

/-- Counting lemma: after `2 * m` epochs on the non-crashed robots from `s` to `T`, either every robot has halted before `T`, or the potential has grown by at least `m`: `pg_pot r s + m ≤ pg_pot r T`. Each pair of epochs is either quiet (forcing all robots to have halted) or raises the potential by at least one. -/
theorem pg_count {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d)
    (hstep : ProgressCoreNC.StepRule r) :
    ∀ m s T, r.EpochsOn d.crashedᶜ (2 * m) s T →
      (∀ i, ∃ t < T, r.HaltsAt t i) ∨ pg_pot r s + m ≤ pg_pot r T := by
  intro m
  induction m with
  | zero =>
    intro s T h
    exact Or.inr (by simpa using pg_pot_mono inst r d hadm hstep (pg_epochs_le h))
  | succ m ih =>
    intro s T h
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring] at h
    obtain ⟨u1, h1, u2, h2, hrest⟩ := h
    have hep : r.EpochsOn d.crashedᶜ 2 s u2 := ⟨u1, h1, u2, h2, le_rfl⟩
    have hsT : s ≤ T := h1.1.trans (h2.1.trans (pg_epochs_le hrest))
    by_cases hq : ProgressCoreNC.Quiet r s u2
    · left
      intro i
      obtain ⟨t, ht, hh⟩ := ProgressCoreNC.quiet_halted inst hinj r d hadm hstep hep hq i
      exact ⟨t, by omega, hh⟩
    · have hlt := pg_pot_step inst r d hadm hstep hq
      rcases ih u2 T hrest with h | h
      · exact Or.inl h
      · right; omega

/-- **Termination, stillness and mutual visibility within `10 k + 10` epochs** for `poudelProgNC`. -/
theorem progress : ProgressStmtNC := by
  intro k inst hk hinj r d hadm T hT
  have hstep : ProgressCoreNC.StepRule r := BridgeNC.compute_gruleNC inst r d hadm
  have hsafe := SafetyNC.safety k inst hk hinj r d hadm
  have hall : ∀ i, ∃ t < T, r.HaltsAt t i := by
    have h6 : r.EpochsOn d.crashedᶜ (2 * (3 * k + 1)) 0 T :=
      PlaneEventRun.EpochsOn.mono (by omega) hT
    rcases pg_count inst hinj r d hadm hstep (3 * k + 1) 0 T h6 with h | h
    · exact h
    · exfalso
      have := pg_pot_le r T
      omega
  refine ⟨fun i => ?_, fun t ht => ?_⟩
  · obtain ⟨t0, ht0, hh⟩ := hall i
    have hf := ProgressCoreNC.halts_final inst r d hadm hstep hh
    intro t' ht'
    rw [ProgressCoreNC.final_stays inst r d hadm hstep (show t0 ≤ t' by omega) i hf,
      ProgressCoreNC.final_stays inst r d hadm hstep (show t0 ≤ T by omega) i hf]
  · exact ProgressVisibleNC.visible_of_halted inst hk hinj r d hadm hstep hsafe t fun i => by
      obtain ⟨t0, ht0, hh⟩ := hall i
      exact ⟨t0, by omega, hh⟩

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Progress
