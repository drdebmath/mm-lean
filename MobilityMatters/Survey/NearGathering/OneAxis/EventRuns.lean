module

public import MobilityMatters.Assemble.Plane.EventCore
public import MobilityMatters.Assemble.Plane.EventCycles

/-!
# Event runs of the plane engine: pending destinations and terminated robots

Hub task 6836.  Facts about every plane event run (`PlaneEventRun`), for any program and any axes:
what one event does to the positions and to the **pending destinations** `pend`, and how the halting
of a robot shows in its Looks.  Nothing here depends on a paper's algorithm.

| source | Lean name | status |
|---|---|---|
| `DP(r, t)`, [Pagli2015Near] Definition 6, p. 12 | `pend` | DEFINED |
| one event moves one robot on its pending move, or is its Look | `event_step` | PROVED |
| single events | `ev_look`, `ev_compute`, `ev_arrive` | PROVED |
| a robot halts exactly if a computed Look says "terminate" | `ends_of_halts`, `halts_of_ends` | PROVED |
| a fair robot halts or looks again and again | `halts_or_looks` | PROVED |
| if every Look ends in "stay", nobody moves | `posAt_const` | PROVED |
-/

@[expose] public section

namespace MobilityMatters.Survey.NearGathering.OneAxis

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.PlaneEvents

noncomputable section

variable {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}

/-- What robot `i` computes from the snapshot `cf` taken with the adversary's choice `a`: the point
at which its next move ends. -/
def goal (alg : PlaneAlgo axes k) (a : (PlaneAlgo.system axes alg).Adv)
    (cf : Fin k → (PlaneAlgo.system axes alg).Pos × (PlaneAlgo.system axes alg).Light)
    (i : Fin k) : P :=
  (PlaneAlgo.system axes alg).move a cf i
    (alg.compute (planeSnapshot.view axes.memory.access ((PlaneAlgo.system axes alg).look a cf i))).2.2

/-- The program answers the snapshot `cf` of robot `i` with "terminate". -/
def Ends (alg : PlaneAlgo axes k) (a : (PlaneAlgo.system axes alg).Adv)
    (cf : Fin k → (PlaneAlgo.system axes alg).Pos × (PlaneAlgo.system axes alg).Light)
    (i : Fin k) : Prop :=
  alg.halt (planeSnapshot.view axes.memory.access ((PlaneAlgo.system axes alg).look a cf i)) = true

/-- The **pending destination** of robot `i` at time `t`, `DP(r, t)` of [Pagli2015Near] Definition 6
(p. 12), cut short as the scheduler chose at the Look: the position of a waiting robot. -/
def pend (r : PlaneEventRun axes alg) (t : ℕ) (i : Fin k) : P :=
  match (r.state t).phase i with
  | .idle => r.posAt t i
  | .looked a cf => goal alg a cf i
  | .moving y => y

theorem posAt_same (r : PlaneEventRun axes alg) {t : ℕ}
    (h : (r.state (t + 1)).conf = (r.state t).conf) (j : Fin k) :
    r.posAt (t + 1) j = r.posAt t j := congrArg (fun c => ((c j).1.1 : P)) h

theorem posAt_update (r : PlaneEventRun axes alg) {t : ℕ} {i : Fin k}
    {v : ((PlaneAlgo.system axes alg).Pos × (PlaneAlgo.system axes alg).Light) ×
      planeState axes.memory}
    (h : (r.state (t + 1)).conf = Function.update (r.state t).conf i v) :
    r.posAt (t + 1) i = v.1.1 ∧ ∀ j, j ≠ i → r.posAt (t + 1) j = r.posAt t j := by
  refine ⟨(congrArg (fun c => ((c i).1.1 : P)) h).trans ?_, fun j hj =>
    (congrArg (fun c => ((c j).1.1 : P)) h).trans ?_⟩
  · exact congrArg (fun c => (c.1.1 : P)) (Function.update_self i v (r.state t).conf)
  · exact congrArg (fun c => (c.1.1 : P)) (Function.update_of_ne hj v (r.state t).conf)

/-- What a Look changes. -/
theorem look_facts (r : PlaneEventRun axes alg) {t : ℕ} {i : Fin k} (h : r.Looks t i) :
    (∀ j, r.posAt (t + 1) j = r.posAt t j) ∧ pend r t i = r.posAt t i ∧
      (∀ j, j ≠ i → pend r (t + 1) j = pend r t j) ∧
      pend r (t + 1) i = goal alg (r.adv t) (r.state t).seen i := by
  obtain ⟨hev, hph⟩ := h
  have hst' : r.state (t + 1) = { (r.state t) with
      phase := Function.update (r.state t).phase i (.looked (r.adv t) (r.state t).seen) } := by
    change (r.state t).run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) (r.adv t)
      (r.ev t) = _
    rw [hev]; simp only [EState.run, hph]
  have hp := posAt_same r (t := t) (by rw [hst'])
  refine ⟨hp, by simp only [pend, hph], fun j hj => ?_, ?_⟩
  · simp only [pend, hp j]
    simp only [hst', Function.update_of_ne hj]
  · simp only [pend, hst', Function.update_self]

/-- **Every event is an advance of one robot on its pending move, or a Look of one robot.** -/
theorem event_step (r : PlaneEventRun axes alg) (hk : 0 < k) (t : ℕ) : ∃ i,
    ((∀ j, pend r (t + 1) j = pend r t j) ∧ (∀ j, j ≠ i → r.posAt (t + 1) j = r.posAt t j) ∧
      r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (pend r t i)) ∨
    (r.Looks t i ∧ (∀ j, r.posAt (t + 1) j = r.posAt t j) ∧ pend r t i = r.posAt t i ∧
      (∀ j, j ≠ i → pend r (t + 1) j = pend r t j) ∧
      pend r (t + 1) i = goal alg (r.adv t) (r.state t).seen i) := by
  have triv : r.state (t + 1) = r.state t → ∃ i,
      ((∀ j, pend r (t + 1) j = pend r t j) ∧ (∀ j, j ≠ i → r.posAt (t + 1) j = r.posAt t j) ∧
        r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (pend r t i)) ∨
      (r.Looks t i ∧ (∀ j, r.posAt (t + 1) j = r.posAt t j) ∧ pend r t i = r.posAt t i ∧
        (∀ j, j ≠ i → pend r (t + 1) j = pend r t j) ∧
        pend r (t + 1) i = goal alg (r.adv t) (r.state t).seen i) := by
    intro h
    have hp : r.posAt (t + 1) = r.posAt t := funext (posAt_same r (by rw [h]))
    have hd : pend r (t + 1) = pend r t := by
      funext j; simp only [pend, h, hp]
    refine ⟨⟨0, hk⟩, Or.inl ⟨fun j => by rw [hd], fun j _ => by rw [hp], ?_⟩⟩
    rw [hp]; exact left_mem_segment ℝ _ _
  have hst : r.state (t + 1) = (r.state t).run (PlaneAlgo.algorithm axes alg)
    (planePaths axes alg) (r.adv t) (r.ev t) := rfl
  cases hev : r.ev t with
  | idle => exact triv (by rw [hst, hev]; rfl)
  | look i =>
    cases hph : (r.state t).phase i with
    | idle =>
      exact ⟨i, Or.inr ⟨⟨hev, hph⟩, look_facts r ⟨hev, hph⟩⟩⟩
    | looked a cf => exact triv (by rw [hst, hev]; simp only [EState.run, hph])
    | moving y => exact triv (by rw [hst, hev]; simp only [EState.run, hph])
  | compute i =>
    cases hph : (r.state t).phase i with
    | idle => exact triv (by rw [hst, hev]; simp only [EState.run, hph])
    | moving y => exact triv (by rw [hst, hev]; simp only [EState.run, hph])
    | looked a cf =>
      have hph' : (r.state (t + 1)).phase =
          Function.update (r.state t).phase i (.moving (goal alg a cf i)) := by
        rw [hst, hev]; simp only [EState.run, hph]; rfl
      obtain ⟨v, hv, hc⟩ : ∃ v : ((PlaneAlgo.system axes alg).Pos ×
          (PlaneAlgo.system axes alg).Light) × planeState axes.memory,
          (v.1.1 : P) = r.posAt t i ∧
            (r.state (t + 1)).conf = Function.update (r.state t).conf i v := by
        rw [hst, hev]; simp only [EState.run, hph]; refine ⟨_, ?_, rfl⟩; rfl
      have hp : ∀ j, r.posAt (t + 1) j = r.posAt t j := fun j => by
        by_cases hj : j = i
        · rw [hj]; exact (posAt_update r hc).1.trans hv
        · exact (posAt_update r hc).2 j hj
      refine ⟨i, Or.inl ⟨fun j => ?_, fun j _ => hp j, by rw [hp]; exact left_mem_segment ℝ _ _⟩⟩
      by_cases hj : j = i
      · subst hj; simp only [pend, hph', Function.update_self, hph]
      · simp only [pend, hp j, hph', Function.update_of_ne hj]
  | progress i q =>
    cases hph : (r.state t).phase i with
    | idle => exact triv (by rw [hst, hev]; simp only [EState.run, hph])
    | looked a cf => exact triv (by rw [hst, hev]; simp only [EState.run, hph])
    | moving y =>
      by_cases hon : (planePaths axes alg).on ((r.state t).conf i).1.1 y q
      · have hst' : r.state (t + 1) = { (r.state t) with
            conf := Function.update (r.state t).conf i
              ((q, ((r.state t).conf i).1.2), ((r.state t).conf i).2) } := by
          rw [hst, hev]; simp only [EState.run, hph]; exact ite_eq_left hon
        obtain ⟨hi, hne⟩ := posAt_update r (t := t) (i := i) (by rw [hst'])
        refine ⟨i, Or.inl ⟨fun j => ?_, hne, ?_⟩⟩
        · by_cases hj : j = i
          · subst hj; simp only [pend, hst', hph]; rfl
          · simp only [pend, hne j hj]; simp only [hst']
        · rw [hi]; simp only [pend, hph]; exact hon
      · exact triv (by rw [hst, hev]; simp only [EState.run, hph]; exact ite_eq_right hon)
  | arrive i =>
    cases hph : (r.state t).phase i with
    | idle => exact triv (by rw [hst, hev]; simp only [EState.run, hph])
    | looked a cf => exact triv (by rw [hst, hev]; simp only [EState.run, hph])
    | moving y =>
      have hst' : r.state (t + 1) =
          ⟨Function.update (r.state t).conf i ((y, ((r.state t).conf i).1.2), ((r.state t).conf i).2),
            Function.update (r.state t).phase i .idle⟩ := by
        rw [hst, hev]; simp only [EState.run, hph]
      obtain ⟨hi, hne⟩ := posAt_update r (t := t) (i := i) (by rw [hst'])
      refine ⟨i, Or.inl ⟨fun j => ?_, hne, ?_⟩⟩
      · by_cases hj : j = i
        · subst hj
          simp only [pend, hi, hph]
          simp only [hst', Function.update_self]; rfl
        · simp only [pend, hne j hj]; simp only [hst', Function.update_of_ne hj]
      · rw [hi]; simp only [pend, hph]; exact right_mem_segment ℝ _ _

/-- The effect of a Look on the phases and the positions. -/
theorem ev_look (r : PlaneEventRun axes alg) {t : ℕ} {i : Fin k} (hev : r.ev t = .look i)
    (hph : (r.state t).phase i = .idle) :
    (r.state (t + 1)).phase = Function.update (r.state t).phase i
      (.looked (r.adv t) (r.state t).seen) ∧ r.posAt (t + 1) = r.posAt t := by
  have hst' : r.state (t + 1) = { (r.state t) with
      phase := Function.update (r.state t).phase i (.looked (r.adv t) (r.state t).seen) } := by
    change (r.state t).run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) (r.adv t)
      (r.ev t) = _
    rw [hev]; simp only [EState.run, hph]
  exact ⟨by rw [hst'], funext (posAt_same r (by rw [hst']))⟩

/-- The effect of a Compute on the phases and the positions. -/
theorem ev_compute (r : PlaneEventRun axes alg) {t : ℕ} {i : Fin k} {a cf}
    (hev : r.ev t = .compute i) (hph : (r.state t).phase i = .looked a cf) :
    (r.state (t + 1)).phase = Function.update (r.state t).phase i (.moving (goal alg a cf i)) ∧
      r.posAt (t + 1) = r.posAt t := by
  have hst : r.state (t + 1) = (r.state t).run (PlaneAlgo.algorithm axes alg)
    (planePaths axes alg) (r.adv t) (r.ev t) := rfl
  obtain ⟨v, hv, hc⟩ : ∃ v : ((PlaneAlgo.system axes alg).Pos ×
      (PlaneAlgo.system axes alg).Light) × planeState axes.memory,
      (v.1.1 : P) = r.posAt t i ∧
        (r.state (t + 1)).conf = Function.update (r.state t).conf i v := by
    rw [hst, hev]; simp only [EState.run, hph]; refine ⟨_, ?_, rfl⟩; rfl
  refine ⟨by rw [hst, hev]; simp only [EState.run, hph]; rfl, funext fun j => ?_⟩
  by_cases hj : j = i
  · rw [hj]; exact (posAt_update r hc).1.trans hv
  · exact (posAt_update r hc).2 j hj

/-- The effect of the end of a move on the phases and the positions. -/
theorem ev_arrive (r : PlaneEventRun axes alg) {t : ℕ} {i : Fin k} {y}
    (hev : r.ev t = .arrive i) (hph : (r.state t).phase i = .moving y) :
    (r.state (t + 1)).phase = Function.update (r.state t).phase i .idle ∧
      r.posAt (t + 1) = Function.update (r.posAt t) i y := by
  have hst : r.state (t + 1) = (r.state t).run (PlaneAlgo.algorithm axes alg)
    (planePaths axes alg) (r.adv t) (r.ev t) := rfl
  have hc : (r.state (t + 1)).conf = Function.update (r.state t).conf i
      ((y, ((r.state t).conf i).1.2), ((r.state t).conf i).2) := by
    rw [hst, hev]; simp only [EState.run, hph]; rfl
  refine ⟨by rw [hst, hev]; simp only [EState.run, hph], funext fun j => ?_⟩
  by_cases hj : j = i
  · rw [hj]; exact (posAt_update r hc).1.trans (Function.update_self i y (r.posAt t)).symm
  · exact ((posAt_update r hc).2 j hj).trans (Function.update_of_ne hj y (r.posAt t)).symm

/-- One event and the phase of a robot that holds a snapshot: it keeps the snapshot, or the event is
its Compute. -/
theorem looked_succ (r : PlaneEventRun axes alg) {t : ℕ} {i : Fin k} {a cf}
    (h : (r.state t).phase i = .looked a cf) (hev : r.ev t ≠ .compute i) :
    (r.state (t + 1)).phase i = .looked a cf := by
  change ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = _
  generalize r.state t = s at h
  generalize r.ev t = e at hev
  cases e with
  | idle => exact h
  | look j =>
    simp only [EState.run]
    split
    · next hj =>
      have hji : i ≠ j := fun e => by rw [e, hj] at h; cases h
      simp only [Function.update_of_ne hji, h]
    · exact h
  | compute j =>
    have hji : i ≠ j := fun e => hev (by rw [e])
    simp only [EState.run]
    split
    · simp only [Function.update_of_ne hji, h]
    · exact h
  | progress j q =>
    simp only [EState.run]
    split
    · split <;> exact h
    · exact h
  | arrive j =>
    simp only [EState.run]
    split
    · next hj =>
      have hji : i ≠ j := fun e => by rw [e, hj] at h; cases h
      simp only [Function.update_of_ne hji, h]
    · exact h

/-- After a Look the robot holds the snapshot of that time. -/
theorem looks_phase (r : PlaneEventRun axes alg) {t : ℕ} {i : Fin k} (h : r.Looks t i) :
    (r.state (t + 1)).phase i = .looked (r.adv t) (r.state t).seen := by
  change ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = _
  rw [h.1]
  simp only [EState.run, h.2, Function.update_self]

/-- A snapshot that a robot holds was taken at an earlier Look. -/
theorem looked_from (r : PlaneEventRun axes alg) {i : Fin k} {a cf} (t : ℕ)
    (h : (r.state t).phase i = .looked a cf) :
    ∃ s < t, r.Looks s i ∧ a = r.adv s ∧ cf = (r.state s).seen := by
  induction t with
  | zero => cases h
  | succ t ih =>
    by_cases hl : r.Looks t i
    · rw [looks_phase r hl] at h
      cases h
      exact ⟨t, Nat.lt_succ_self t, hl, rfl, rfl⟩
    · cases hph : (r.state t).phase i with
      | idle =>
        rw [r.phase_idle_succ hph (fun e => hl ⟨e, hph⟩)] at h
        cases h
      | looked a' cf' =>
        by_cases hev : r.ev t = .compute i
        · change ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = _ at h
          rw [hev] at h
          simp only [EState.run, hph, Function.update_self] at h
          cases h
        · rw [looked_succ r hph hev] at h
          rw [h] at hph
          obtain ⟨s, hs, h'⟩ := ih hph
          exact ⟨s, by omega, h'⟩
      | moving y =>
        exfalso
        change ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = _ at h
        generalize r.state t = s at h hph
        generalize r.ev t = e at h
        cases e with
        | idle => rw [show (s.run _ _ _ Ev.idle) = s from rfl, hph] at h; cases h
        | look j =>
          simp only [EState.run] at h
          split at h
          · next hj =>
            have hji : i ≠ j := fun e => by rw [e, hj] at hph; cases hph
            simp only [Function.update_of_ne hji, hph] at h; cases h
          · rw [hph] at h; cases h
        | compute j =>
          simp only [EState.run] at h
          split at h
          · next hj =>
            have hji : i ≠ j := fun e => by rw [e, hj] at hph; cases hph
            simp only [Function.update_of_ne hji, hph] at h; cases h
          · rw [hph] at h; cases h
        | progress j q =>
          simp only [EState.run] at h
          split at h
          · split at h <;> (rw [hph] at h; cases h)
          · rw [hph] at h; cases h
        | arrive j =>
          simp only [EState.run] at h
          split at h
          · by_cases hji : i = j
            · subst hji; simp only [Function.update_self] at h; cases h
            · simp only [Function.update_of_ne hji, hph] at h; cases h
          · rw [hph] at h; cases h

/-- A robot that terminates took its last snapshot at a Look that the program answers with
"terminate". -/
theorem ends_of_halts (r : PlaneEventRun axes alg) {i : Fin k} (h : r.Halts i) :
    ∃ s, r.Looks s i ∧ Ends alg (r.adv s) (r.state s).seen i := by
  obtain ⟨t, -, -, a, cf, hph, hh⟩ := h
  obtain ⟨s, -, hs, rfl, rfl⟩ := looked_from r t hph
  exact ⟨s, hs, hh⟩

/-- A robot that completes cycles for ever unless it terminates, terminates after every Look that the
program answers with "terminate". -/
theorem halts_of_ends (hax : axes.terminate = true) (r : PlaneEventRun axes alg) {i : Fin k}
    (hf : ¬ r.Halts i → ∀ T, ∃ t ≥ T, r.Completes t i) {s : ℕ} (hs : r.Looks s i)
    (he : Ends alg (r.adv s) (r.state s).seen i) : r.Halts i := by
  by_contra hn
  have hstay : ∀ t ≥ s + 1, (r.state t).phase i = .looked (r.adv s) (r.state s).seen := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact looks_phase r hs
    | succ t _ ih =>
      exact looked_succ r ih fun hev => hn ⟨t, hax, hev, _, _, ih, he⟩
  obtain ⟨t, ht, -, y, hy⟩ := hf hn (s + 1)
  rw [hstay t ht] at hy
  cases hy

/-- Every robot terminates or looks after every time. -/
theorem halts_or_looks (r : PlaneEventRun axes alg) {i : Fin k}
    (hf : ¬ r.Halts i → ∀ T, ∃ t ≥ T, r.Completes t i) (T : ℕ) :
    r.Halts i ∨ ∃ t ≥ T, r.Looks t i := by
  by_cases h : r.Halts i
  · exact Or.inl h
  · obtain ⟨a, -, ha, -, hl, -⟩ := r.cycle_of_completes (hf h) T
    exact Or.inr ⟨a, ha, hl⟩

/-- A program whose computed point is always the robot's own position moves nobody. -/
theorem posAt_const (r : PlaneEventRun axes alg) (hk : 0 < k)
    (h : ∀ t i, goal alg (r.adv t) (r.state t).seen i = r.posAt t i) (t : ℕ) :
    r.posAt t = r.posAt 0 ∧ ∀ i, pend r t i = r.posAt 0 i := by
  induction t with
  | zero => exact ⟨rfl, fun i => rfl⟩
  | succ t ih =>
    obtain ⟨i, ⟨h1, h2, h3⟩ | ⟨-, h2, h3, h4, h5⟩⟩ := event_step r hk t
    · have hi : r.posAt (t + 1) i = r.posAt 0 i := by
        rw [ih.1, ih.2, segment_same, Set.mem_singleton_iff] at h3; exact h3
      refine ⟨funext fun j => ?_, fun j => by rw [h1, ih.2]⟩
      by_cases hj : j = i
      · rw [hj]; exact hi
      · rw [h2 j hj, ih.1]
    · refine ⟨funext fun j => by rw [h2, ih.1], fun j => ?_⟩
      by_cases hj : j = i
      · rw [hj, h5, h, ih.1]
      · rw [h4 j hj, ih.2]

end

end MobilityMatters.Survey.NearGathering.OneAxis
