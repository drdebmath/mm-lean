module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases

@[expose] public section

/-!
# residual segments in the event engine

| Source | Lean name | Status |
| --- | --- | --- |
| engine helper | `coRadial_path_eq_of_state` | PROVED |
| Lemma 5.3.5, engine support | `coRadial_look_update` | PROVED |
| Lemma 5.3.5, engine support | `coRadial_event_residual` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A robot whose configuration entry and phase agree at two times has the same path. -/
theorem coRadial_path_eq_of_state {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i})
    (moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d)
    (looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
      path u i = segment ℝ (r.posAt u i)
        ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2))
    {u v : ℕ} {i : Fin n} (hc : (r.state v).conf i = (r.state u).conf i)
    (hp : (r.state v).phase i = (r.state u).phase i) :
    r.posAt v i = r.posAt u i ∧ path v i = path u i := by
  have hpe : r.posAt v i = r.posAt u i := by
    unfold PlaneEventRun.posAt MobilityMatters.Assemble.PlaneEvents.ERun.pos
    rw [hc]
  refine ⟨hpe, ?_⟩
  cases hq : (r.state u).phase i with
  | idle => rw [idle u i hq, idle v i (hp.trans hq), hpe]
  | looked a cf => rw [looked u i a cf hq, looked v i a cf (hp.trans hq), hpe, hc]
  | moving d => rw [moving u i d hq, moving v i d (hp.trans hq), hpe]

/-- A successful Look keeps every position and every other robot's path fixed. -/
theorem coRadial_look_update {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i})
    (moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d)
    (looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
      path u i = segment ℝ (r.posAt u i)
        ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2))
    {u : ℕ} {i : Fin n} (he : r.ev u = .look i) (hi : (r.state u).phase i = .idle) :
    r.posAt (u + 1) = r.posAt u ∧
      path (u + 1) = Function.update (path u) i (path (u + 1) i) := by
  have hs : r.state (u + 1) = (r.state u).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv u) (r.ev u) := rfl
  have hconf : (r.state (u + 1)).conf = (r.state u).conf := by
    rw [hs, he]; simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hi]
  have hph : ∀ j, j ≠ i → (r.state (u + 1)).phase j = (r.state u).phase j := by
    intro j hj; rw [hs, he]; simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hi, Function.update_of_ne hj]
  have hj : ∀ j, j ≠ i → r.posAt (u + 1) j = r.posAt u j ∧ path (u + 1) j = path u j :=
    fun j hj => coRadial_path_eq_of_state r path idle moving looked
      (congrFun hconf j) (hph j hj)
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · by_cases hji : j = i
    · subst hji
      unfold PlaneEventRun.posAt MobilityMatters.Assemble.PlaneEvents.ERun.pos
      rw [hconf]
    · exact (hj j hji).1
  · by_cases hji : j = i
    · subst hji; rw [Function.update_self]
    · rw [Function.update_of_ne hji]; exact (hj j hji).2

/-- With the concrete phase laws, a path that stays nontrivial after an event
other than its own fresh Look keeps its old destination. -/
theorem coRadial_event_residual {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i})
    (moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d)
    (looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
      path u i = segment ℝ (r.posAt u i)
        ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2))
    {u : ℕ} {i : Fin n}
    (he : ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle)) :
    path (u + 1) i = {r.posAt (u + 1) i} ∨
      ∃ d, path u i = segment ℝ (r.posAt u i) d ∧
        path (u + 1) i = segment ℝ (r.posAt (u + 1) i) d := by
  have hs : r.state (u + 1) = (r.state u).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv u) (r.ev u) := rfl
  have K : (r.state (u + 1)).phase i = .idle ∨
      (∃ d, path u i = segment ℝ (r.posAt u i) d ∧ (r.state (u + 1)).phase i = .moving d) ∨
      ((r.state (u + 1)).conf i = (r.state u).conf i ∧
        (r.state (u + 1)).phase i = (r.state u).phase i) := by
    rw [hs]
    cases hev : r.ev u with
    | idle => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | look j =>
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · rename_i hj
        by_cases hij : i = j
        · subst hij; exact (he ⟨hev, hj⟩).elim
        · exact Or.inr (Or.inr ⟨rfl, Function.update_of_ne hij _ _⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | compute j =>
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · rename_i a cf hj
        by_cases hij : i = j
        · subst hij
          refine Or.inr (Or.inl ⟨_, looked u i a cf hj, ?_⟩)
          exact Function.update_self _ _ _
        · exact Or.inr (Or.inr ⟨Function.update_of_ne hij _ _,
            Function.update_of_ne hij _ _⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | progress j q =>
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · rename_i y hj
        split
        · by_cases hij : i = j
          · subst hij
            exact Or.inr (Or.inl ⟨y, moving u i y hj, hj⟩)
          · exact Or.inr (Or.inr ⟨Function.update_of_ne hij _ _, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | arrive j =>
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · rename_i y hj
        by_cases hij : i = j
        · subst hij
          exact Or.inl (Function.update_self _ _ _)
        · exact Or.inr (Or.inr ⟨Function.update_of_ne hij _ _,
            Function.update_of_ne hij _ _⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  rcases K with h | ⟨d, hd, h⟩ | ⟨hc, hp⟩
  · exact Or.inl (idle _ _ h)
  · exact Or.inr ⟨d, hd, moving _ _ _ h⟩
  · obtain ⟨hpe, hpa⟩ := coRadial_path_eq_of_state r path idle moving looked hc hp
    cases hq : (r.state u).phase i with
    | idle => exact Or.inl (idle _ _ (hp.trans hq))
    | looked a cf =>
      refine Or.inr ⟨_, looked u i a cf hq, ?_⟩
      rw [hpa, looked u i a cf hq, hpe]
    | moving d => exact Or.inr ⟨d, moving u i d hq, by rw [hpa, moving u i d hq, hpe]⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
