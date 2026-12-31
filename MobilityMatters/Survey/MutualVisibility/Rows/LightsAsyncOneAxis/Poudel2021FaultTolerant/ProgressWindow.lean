module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressOrder

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemmas 5.4-5.6): two quiet epochs end the run

Stub of hub task #1728 (split), proved in hub task #1761.  Status: PROVED.

| source | Lean name | status |
| --- | --- | --- |
| [Poudel2021FaultTolerant] Lemmas 5.4-5.6: two epochs without a colour change or a first termination end the run | `quiet_halted` | PROVED |

`Quiet r s u`: at the times `s, …, u - 1` no robot changes colour and no robot terminates for the
first time.  **Two quiet epochs mean every robot has terminated before them.**  Proof: no robot
crashes (`crashed_empty`); in the first epoch every robot not yet terminated looks (so its earlier
move is over) and from then on its *Compute*s keep its colour, hence (`grule_moves`) its target is
its own position: the configuration is static from the end of the first epoch on, and every
*Compute* of the second epoch applies `grule` to the static configuration.  A `Final` robot not
yet terminated would terminate there.  Otherwise some robot is `Off` or `Transit`; by
`ProgressOrder.settled_below` every `Off` robot is above every other robot; the lowest `Transit`
robot sees only `Final` robots South (not `blocked`) and turns `Final`; if there is none, the
leftmost robot of the lowest line holding an `Off` robot is an endpoint, not `blocked`, and turns
`Transit` or `Final`.  Either is a colour change, a contradiction.

Lean helpers, stated in `ProgressShared`: `pw_look_at` (a *Look* stores the current configuration), `pw_keep` (a held
snapshot is kept until the robot's *Compute*), `pw_look_compute` (between a *Look* and the next
completed cycle there is a *Compute* on that snapshot), `pw_rule_transit` / `pw_rule_off` (the
branches of `rule` that keep the colour), and `pw_comb` (the combinatorial contradiction on a
static configuration whose robots all keep their colour).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressWindow

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts

/-- No robot changes colour or terminates for the first time at the times `s, …, u - 1`. -/
def Quiet {k : ℕ} {inst : PlaneInstance k} (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (s u : ℕ) : Prop :=
  ∀ t, s ≤ t → t < u → ∀ i, colAt r (t + 1) i = colAt r t i ∧
    (r.HaltsAt t i → ∃ t' < t, r.HaltsAt t' i)

/-! ## Events -/

/-! ## The rule on a static configuration -/

/-! ## Two quiet epochs -/

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
  MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight in
/-- The proof of `quiet_halted`. -/
theorem pw_quiet_halted {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r)
    {s u : ℕ} (hep : r.EpochsOn d.crashedᶜ 2 s u) (hq : Quiet r s u) :
    ∀ i, ∃ t < s, r.HaltsAt t i := by
  classical
  have hcr := crashed_empty inst r d hadm
  have hmem : ∀ j, j ∈ d.crashedᶜ := by
    intro j
    rw [hcr]
    simp
  obtain ⟨u1, ⟨hsu1, he1⟩, u2, ⟨hu12, he2⟩, hu2u0⟩ := hep
  have hu2u : u2 ≤ u := hu2u0
  -- a termination inside the window had an earlier one before it
  have hHd : ∀ i t, t < u → r.HaltsAt t i → ∃ t' < s, r.HaltsAt t' i := by
    intro i t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht hh
      by_cases hts : t < s
      · exact ⟨t, hts, hh⟩
      · obtain ⟨t', ht', hh'⟩ := (hq t (by omega) ht i).2 hh
        exact ih t' ht' (by omega) hh'
  by_contra hnot
  have hex : ∃ i, ¬ ∃ t < s, r.HaltsAt t i := by
    by_contra h
    exact hnot (fun i => by
      by_contra hi
      exact h ⟨i, hi⟩)
  obtain ⟨i0, hi0⟩ := hex
  -- colours are constant on the window
  have hcolc : ∀ t, s ≤ t → t ≤ u → ∀ j, colAt r t j = colAt r s j := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _ j; rfl
    | succ t ht ih =>
      intro htu j
      exact (hq t ht (by omega) j).1.trans (ih (by omega) j)
  -- the robots not yet terminated look and complete a cycle in each epoch
  have hep1 : ∀ j, ¬ (∃ t < s, r.HaltsAt t j) →
      ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u1 ∧ r.Looks a j ∧ r.Completes b j := by
    intro j hj
    rcases he1 j (hmem j) with ⟨t, ht, hh⟩ | h
    · exact (hj (hHd j t (by omega) hh)).elim
    · exact h
  have hep2 : ∀ j, ¬ (∃ t < s, r.HaltsAt t j) →
      ∃ a b, u1 ≤ a ∧ a ≤ b ∧ b < u2 ∧ r.Looks a j ∧ r.Completes b j := by
    intro j hj
    rcases he2 j (hmem j) with ⟨t, ht, hh⟩ | h
    · exact (hj (hHd j t (by omega) hh)).elim
    · exact h
  -- every robot is still from `u1` to `u`, and settled at `u1`
  have hstat : ∀ j, (∀ t, u1 ≤ t → t ≤ u → r.posAt t j = r.posAt u1 j) ∧
      (∀ y : P, (r.state u1).phase j = .moving y → y = r.posAt u1 j) := by
    intro j
    by_cases hj : ∃ t < s, r.HaltsAt t j
    · obtain ⟨th, hth, hh⟩ := hj
      have hF : colAt r u1 j = cFinal := by
        have h1 := halts_final inst r d hadm hstep hh
        have h2 := colour_mono inst r d hadm hstep (show th ≤ u1 by omega) j
        rw [h1] at h2
        exact pf_final_max h2
      exact ⟨fun t ht _ => final_stays inst r d hadm hstep ht j hF,
        fun y hy => pf_finv r hstep u1 j y hF hy⟩
    · obtain ⟨a1, b1, ha1, hab1, hb1, hl1, -⟩ := hep1 j hj
      have TI : ∀ t, a1 + 1 ≤ t → t ≤ u →
          ∀ y : P, (r.state t).phase j = .moving y → y = r.posAt t j := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          intro _ y hy
          rw [pw_look_at r hl1] at hy
          cases hy
        | succ t ht ih =>
          intro htu y hy
          have IH := ih (by omega)
          rcases pf_moving_step r t j y hy with h1 | ⟨hev, a, cf, hph⟩
          · rw [pf_pos_keep r t j IH]
            exact IH y h1
          · obtain ⟨hp, σ, τ, -, -, hc, hm⟩ := hstep t j a cf hev hph
            have hcol := pf_snap r hstep t j a cf hph
            have hq1 := (hq t (by omega) (by omega) j).1
            have hg1 : (grule σ (cf j).1 (cf j).2 (gview cf j)).1 = (cf j).2 :=
              hc.symm.trans (hq1.trans hcol.symm)
            have hg : (grule σ (cf j).1 (cf j).2 (gview cf j)).2 = (cf j).1 := by
              by_contra hne
              obtain ⟨hoff, htr, -⟩ := grule_moves σ _ _ _ hne
              rw [hg1, hoff] at htr
              exact absurd htr (by decide)
            rw [hm] at hy
            injection hy with hy'
            have hkeep : r.posAt (t + 1) j = r.posAt t j :=
              pf_pos_keep r t j (fun y' h' => by rw [hph] at h'; cases h')
            rw [← hy', hg, pf_stop_self, hp, hkeep]
      refine ⟨?_, TI u1 (by omega) (by omega)⟩
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; rfl
      | succ t ht ih =>
        intro htu
        rw [pf_pos_keep r t j (TI t (by omega) (by omega))]
        exact ih (by omega)
  -- the static configuration
  obtain ⟨C, hC⟩ : ∃ C : Fin k → P × Fin 3, (r.state u1).seen = C := ⟨_, rfl⟩
  have hseen : ∀ t, u1 ≤ t → t ≤ u → (r.state t).seen = C := by
    intro t ht htu
    rw [← hC]
    funext j
    exact Prod.ext ((hstat j).1 t ht htu)
      ((hcolc t (by omega) htu j).trans (hcolc u1 (by omega) (by omega) j).symm)
  have hCpos : ∀ j, (C j).1 = r.posAt u1 j := fun j => by rw [← hC]; rfl
  have hCcol : ∀ j, (C j).2 = colAt r u1 j := fun j => by rw [← hC]; rfl
  have hord : ∀ i j, (C i).2 ≠ cOff → (C j).2 = cOff → (C i).1 1 < (C j).1 1 := by
    intro i j hi hj
    rw [hCpos, hCpos]
    rw [hCcol] at hi hj
    exact ProgressOrder.settled_below inst hinj r d hadm hstep u1 i j hi hj (hstat i).2
  -- the *Compute* of the second epoch, on the static configuration
  have hcomp2 : ∀ j, ¬ (∃ t < s, r.HaltsAt t j) →
      (C j).2 ≠ cFinal ∧ (rule (C j).1 (C j).2 (gview C j)).1 = (C j).2 := by
    intro j hj
    obtain ⟨a2, b2, ha2, hab2, hb2, hl2, hc2⟩ := hep2 j hj
    obtain ⟨c, hac, hcb, hev, hph⟩ := pw_look_compute r hl2 hab2 hc2
    rw [hseen a2 (by omega) (by omega)] at hph
    refine ⟨fun hF => hj (hHd j c (by omega) ⟨rfl, hev, r.adv a2, C, hph, ?_⟩), ?_⟩
    · exact decide_eq_true (show (some (C j).2 : Option (Fin 3)) = some cFinal by rw [hF])
    · obtain ⟨-, σ, τ, -, -, hc, -⟩ := hstep c j (r.adv a2) C hev hph
      have h1 : colAt r (c + 1) j = colAt r u1 j :=
        (hcolc (c + 1) (by omega) (by omega) j).trans (hcolc u1 (by omega) (by omega) j).symm
      exact (grule_fst σ _ _ _).symm.trans (hc.symm.trans (h1.trans (hCcol j).symm))
  have hrule : ∀ j, (C j).2 ≠ cFinal → (rule (C j).1 (C j).2 (gview C j)).1 = (C j).2 := by
    intro j hj
    by_cases hh : ∃ t < s, r.HaltsAt t j
    · exfalso
      apply hj
      rw [hCcol]
      obtain ⟨th, hth, hh'⟩ := hh
      have h1 := halts_final inst r d hadm hstep hh'
      have h2 := colour_mono inst r d hadm hstep (show th ≤ u1 by omega) j
      rw [h1] at h2
      exact pf_final_max h2
    · exact (hcomp2 j hh).2
  exact pw_comb C hord hrule ⟨i0, (hcomp2 i0 hi0).1⟩

/-- **Two quiet epochs: every robot has terminated before them.** -/
theorem quiet_halted {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r)
    {s u : ℕ} (hep : r.EpochsOn d.crashedᶜ 2 s u) (hq : Quiet r s u) :
    ∀ i, ∃ t < s, r.HaltsAt t i := by
  exact pw_quiet_halted inst hinj r d hadm hstep hep hq

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressWindow
