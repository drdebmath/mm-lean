module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseLook

@[expose] public section

/-!
# Uniform circle formation in ASYNC: collision freedom over the event runs

Source: [Flocchini2017Uniform] (arXiv version), §5.1 (Lemma 5.1.1, Theorem 5.1.2), §5.3
Lemmas 5.3.1-5.3.10 (the "without ever colliding" parts), including the trajectory argument of
Lemma 5.3.4 p. 59. Subtask of #751 (part of #732, shared with #731).

Route (the brief's): the pending trajectories (`trajAt`, `AsyncCirclePhaseLook`: position to the
end of the current *Move*) stay pairwise disjoint over every event prefix.  They are points at
time `0` (all robots wait at distinct positions); *Compute*, progress and arrival only shrink the
trajectory of the robot concerned and leave the others unchanged (`run_sub`, `run_other`); the
*Look* of a waiting robot is `look_safe` (subtask stub `AsyncCirclePhaseLook`, which carries the
geometric content of Lemma 5.1.1, Theorem 5.1.2 and Lemmas 5.3.1-5.3.10).  A robot stands on its
own trajectory, so disjoint trajectories give distinct positions.

| Source | Lean name | Status |
| --- | --- | --- |
| event bookkeeping: non-*Look* events shrink trajectories | `run_other`, `run_sub` | PROVED |
| §5.1/§5.3 collision freedom over every event run | `phases_injective` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The pending trajectory of robot `k` in a state. -/
def trS {n : ℕ} {tg : View .none → P} (s : UState n tg) (k : Fin n) : Set P := segment ℝ (s.conf k).1.1 (pendDestS s k)

/-- The pending trajectory `trajAt r t k` of robot `k` in an event run is `trS` of the run's state
after `t` events (true by `rfl`). `phases_injective` uses it to pass from `trajAt` to `trS` when
applying `run_sub`. -/
theorem trajAt_eq {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) (k : Fin n) :
    trajAt r t k = trS (r.state t) k := rfl

/-- The pending trajectory `trS` of robot `k` depends only on its entry of the configuration and
its phase: if two states agree on `conf k` and `phase k`, the trajectories are equal. `run_sub`
uses it when an event of another robot leaves `k` unchanged (`run_other`). -/
theorem trS_congr {n : ℕ} {tg : View .none → P} {s s' : UState n tg} {k : Fin n} (h1 : s'.conf k = s.conf k)
    (h2 : s'.phase k = s.phase k) : trS s' k = trS s k := by
  simp only [trS, pendDestS, h1, h2]

/-- An event of another robot leaves robot `k` unchanged. -/
theorem run_other {n : ℕ} {tg : View .none → P} (s : UState n tg) (adv) (e) (k : Fin n) (he : e.robot ≠ some k) :
    (s.run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg)) adv e).conf k
        = s.conf k ∧
    (s.run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg)) adv e).phase k
        = s.phase k := by
  cases e with
  | idle => exact ⟨rfl, rfl⟩
  | look i =>
    have hik : k ≠ i := fun h => he (by subst h; rfl)
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split <;> (constructor <;> first | exact Function.update_of_ne hik _ _ | simp)
  | compute i =>
    have hik : k ≠ i := fun h => he (by subst h; rfl)
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split <;> (constructor <;> first | exact Function.update_of_ne hik _ _ | simp)
  | progress i q =>
    have hik : k ≠ i := fun h => he (by subst h; rfl)
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · split <;> (constructor <;> first | exact Function.update_of_ne hik _ _ | simp)
    · simp
  | arrive i =>
    have hik : k ≠ i := fun h => he (by subst h; rfl)
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split <;> (constructor <;> first | exact Function.update_of_ne hik _ _ | simp)

/-- Every event other than the *Look* of a waiting robot `k` shrinks the trajectory of `k`. -/
theorem run_sub {n : ℕ} {tg : View .none → P} (s : UState n tg) (adv) (e) (k : Fin n)
    (hk : ¬ (e = .look k ∧ s.phase k = .idle)) :
    trS (s.run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg)) adv e) k
        ⊆ trS s k := by
  by_cases he : e.robot = some k
  · cases e with
    | idle => simp [MobilityMatters.Assemble.PlaneEvents.Ev.robot] at he
    | look i =>
      simp [MobilityMatters.Assemble.PlaneEvents.Ev.robot] at he
      subst he
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · rename_i h; exact absurd ⟨rfl, h⟩ hk
      · exact subset_rfl
    | compute i =>
      simp [MobilityMatters.Assemble.PlaneEvents.Ev.robot] at he
      subst he
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · rename_i a cf h
        have hu : ∀ v, Function.update s.conf i v i = v := fun v => Function.update_self _ _ _
        have hp : ∀ v, Function.update s.phase i v i = v := fun v => Function.update_self _ _ _
        simp only [trS, pendDestS, h, hu, hp]
        exact subset_rfl
      · exact subset_rfl
    | progress i q =>
      simp [MobilityMatters.Assemble.PlaneEvents.Ev.robot] at he
      subst he
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · rename_i y h
        split
        · rename_i hq
          have hu : ∀ v, Function.update s.conf i v i = v := fun v => Function.update_self _ _ _
          simp only [trS, pendDestS, h, hu]
          exact (convex_segment _ _).segment_subset hq (right_mem_segment ℝ _ _)
        · exact subset_rfl
      · exact subset_rfl
    | arrive i =>
      simp [MobilityMatters.Assemble.PlaneEvents.Ev.robot] at he
      subst he
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · rename_i y h
        have hu : ∀ v, Function.update s.conf i v i = v := fun v => Function.update_self _ _ _
        have hp : ∀ v, Function.update s.phase i v i = v := fun v => Function.update_self _ _ _
        simp only [trS, pendDestS, h, hu, hp]
        exact (convex_segment _ _).segment_subset (right_mem_segment ℝ _ _)
          (right_mem_segment ℝ _ _)
      · exact subset_rfl
  · obtain ⟨h1, h2⟩ := run_other s adv e k he
    rw [trS_congr h1 h2]

/-- Collision freedom: every event run of a rule realizing Algorithm UCF from distinct positions
keeps the positions distinct after every finite prefix. -/
theorem phases_injective {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0)) :
    ∀ t, Function.Injective (r.posAt t) := by
  have hD : ∀ t, ∀ s ≤ t, TrajDisjoint r s := by
    intro t
    induction t with
    | zero =>
      intro s hs i j hij
      obtain rfl : s = 0 := by omega
      have hseg : ∀ k, trajAt r 0 k = {r.posAt 0 k} := by
        intro k
        show segment ℝ _ _ = _
        simp [pendDestS, PlaneEventRun.posAt, MobilityMatters.Assemble.PlaneEvents.ERun.state,
          MobilityMatters.Assemble.PlaneEvents.ERun.pos]
        exact segment_same ℝ _
      rw [hseg, hseg, Set.disjoint_singleton]
      exact fun h => hij (h0 h)
    | succ t ih =>
      intro s hs
      rcases Nat.lt_or_ge s (t + 1) with hlt | hge
      · exact ih s (by omega)
      obtain rfl : s = t + 1 := by omega
      have hstep : ∀ k, trajAt r (t + 1) k = trS ((r.state t).run
          (PlaneAlgo.algorithm axes_async (localAlgo n target))
          (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n target))
          (r.adv t) (r.ev t)) k := fun k => rfl
      have hsub : ∀ k, ¬ (r.ev t = .look k ∧ (r.state t).phase k = .idle) →
          trajAt r (t + 1) k ⊆ trajAt r t k := fun k hk => by
        rw [hstep, trajAt_eq]; exact run_sub _ _ _ k hk
      have hDt := ih t le_rfl
      intro i j hij
      by_cases hi : r.ev t = .look i ∧ (r.state t).phase i = .idle
      · have hj : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
          rintro ⟨h, -⟩; rw [hi.1] at h; cases h; exact hij rfl
        exact (look_safe hn hR hC hT r t ih i hi.2 hi.1 j (Ne.symm hij)).mono_right (hsub j hj)
      · by_cases hj : r.ev t = .look j ∧ (r.state t).phase j = .idle
        · exact (look_safe hn hR hC hT r t ih j hj.2 hj.1 i hij).symm.mono_left (hsub i hi)
        · exact (hDt i j hij).mono (hsub i hi) (hsub j hj)
  intro t i j hij
  by_contra hne
  have hi : r.posAt t i ∈ trajAt r t i := left_mem_segment ℝ _ _
  have hj : r.posAt t i ∈ trajAt r t j := hij ▸ left_mem_segment ℝ _ _
  exact Set.disjoint_left.1 (hD t t le_rfl i j hne) hi hj

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
