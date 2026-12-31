module

public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import MobilityMatters.Theorems.CentreOfGravity.Hull

@[expose] public section

/-!
# Event runs of the plane read as locations and destinations

Shared by the rows of `convergence/async` (`GravitationalAsync.lean`, hub task 136) and of
`k-grouping/equal-groups` (`KGrouping/EqualGroupsPart.lean`, hub task 6837).  Moved from
`GravitationalAsync.lean` with the same names and proofs; the only change is that the section
`Bridge` is stated for every axes record `axes` in place of `axes_async`.

An event run is read through the position `posS` and the destination `destS` of every robot, as in
[Cohen2005Gravitational] p. 1519 ("the final point of the movement made by `i` following the last
Look performed by `i`").

| source | Lean name | status |
|---|---|---|
| a frame maps means to means; the view under unlimited visibility | `toLocal_avg`, `visiblePositions_unlimited` | PROVED |
| [Cohen2005Gravitational] p. 1519, location and destination | `posS`, `destS` | DEFINITION |
| a *Look* of a waiting robot changes only its own destination | `run_look` | PROVED |
| every other event keeps the destinations and moves robots towards them | `run_nonlook` | PROVED |
-/

namespace MobilityMatters.Survey.Convergence.GravitationalAsync

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Survey.Convergence.Gravitational

noncomputable section

/-- A frame maps the mean of points to the mean of their images. -/
theorem toLocal_avg (F : Frame) {N : ℕ} (hN : 0 < N) (p : Fin N → P) :
    (N : ℝ)⁻¹ • ∑ j, F.toLocal (p j) = F.toLocal ((N : ℝ)⁻¹ • ∑ j, p j) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  apply WithLp.ofLp_injective
  simp only [Frame.toLocal, WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_toLp, WithLp.ofLp_sub]
  rw [← Finset.smul_sum, ← Matrix.mulVec_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [smul_comm (N : ℝ)⁻¹ F.scale, ← Matrix.mulVec_smul]
  congr 2
  rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hNr, one_smul]

/-- The multiset a robot sees under unlimited visibility: every robot, its own position first. -/
theorem visiblePositions_unlimited {N : ℕ} (F : Frame) (c : Config N) (i : Fin N) :
    visiblePositions .unlimited F c i = Finset.univ.val.map (fun j => F.toLocal (c j)) := by
  have hfilt : (Finset.univ.filter fun j => j ≠ i ∧ Visibility.Sees .unlimited c i j) =
      Finset.univ.erase i := by
    ext j; simp [Visibility.Sees, SeesUnlimited]
  unfold visiblePositions visibleRobots
  rw [hfilt]
  conv_rhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
  rw [Finset.insert_val_of_notMem (Finset.notMem_erase i _), Multiset.map_cons]

section Bridge

variable {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}

/-- The state type of the event runs. -/
abbrev St (alg : PlaneAlgo axes k) :=
  EState (PlaneAlgo.system axes alg) (planeState axes.memory)

/-- The **destination** of robot `i` in a state: its position when it waits, the point where its
*Move* will end when it holds a snapshot, and its target while it moves. -/
def destS (s : St alg) (i : Fin k) : P :=
  match s.phase i with
  | .idle => (s.conf i).1.1
  | .looked a cf => (PlaneAlgo.system axes alg).move a cf i
      ((PlaneAlgo.algorithm axes alg).compute (s.conf i).2
        ((PlaneAlgo.system axes alg).look a cf i)).2.2
  | .moving y => y

/-- The position of robot `i` in a state. -/
def posS (s : St alg) (i : Fin k) : P := (s.conf i).1.1

/-- The destination of a robot depends on its phase and its own configuration only. -/
theorem destS_congr {s s' : St alg} {i : Fin k} (h1 : s.phase i = s'.phase i)
    (h2 : s.conf i = s'.conf i) : destS s i = destS s' i := by
  unfold destS; rw [h1, h2]

/-- The robot that looks at time `t` (a *Look* of a waiting robot). -/
def lookerOf (r : PlaneEventRun axes alg) (t : ℕ) : Option (Fin k) :=
  match r.ev t with
  | .look i => match (r.state t).phase i with
    | .idle => some i
    | _ => none
  | _ => none

/-- A *Look* of a robot that does not wait changes nothing. -/
theorem run_look_ne (s : St alg) (adv : (PlaneAlgo.system axes alg).Adv) {j : Fin k}
    (hj : s.phase j ≠ .idle) :
    s.run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) adv (.look j) = s := by
  simp only [EState.run]

/-- **An event other than the *Look* of a waiting robot** keeps every destination and moves every
robot along the segment to its destination. -/
theorem run_nonlook (s : St alg) (adv : (PlaneAlgo.system axes alg).Adv) (e : Ev k P)
    (he : ∀ i, e = .look i → s.phase i ≠ .idle) :
    (∀ i, destS (s.run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) adv e) i =
        destS s i) ∧
      ∀ i, posS (s.run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) adv e) i ∈
        segment ℝ (posS s i) (destS s i) := by
  have hstay : ∀ s' : St alg, s' = s →
      (∀ i, destS s' i = destS s i) ∧ ∀ i, posS s' i ∈ segment ℝ (posS s i) (destS s i) := by
    rintro s' rfl
    exact ⟨fun _ => rfl, fun i => left_mem_segment ℝ _ _⟩
  cases e with
  | idle => exact hstay _ rfl
  | look j => exact hstay _ (run_look_ne s adv (he j rfl))
  | compute j =>
    cases hph : s.phase j with
    | idle => exact hstay _ (by simp only [EState.run, hph])
    | moving y => exact hstay _ (by simp only [EState.run, hph])
    | looked a cf =>
      simp only [EState.run, hph]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · by_cases hij : i = j
        · subst hij
          unfold destS
          simp only [Function.update_self, hph]
          try rfl
        · exact destS_congr (Function.update_of_ne hij _ _) (Function.update_of_ne hij _ _)
      · unfold posS
        dsimp only
        by_cases hij : i = j
        · subst hij
          erw [Function.update_self]
          exact left_mem_segment ℝ _ _
        · erw [Function.update_of_ne hij]
          exact left_mem_segment ℝ _ _
  | progress j q =>
    cases hph : s.phase j with
    | idle => exact hstay _ (by simp only [EState.run, hph])
    | looked a cf => exact hstay _ (by simp only [EState.run, hph])
    | moving y =>
      by_cases hon : (planePaths axes alg).on (s.conf j).1.1 y q
      · simp only [EState.run, hph, hon, ite_true]
        refine ⟨fun i => ?_, fun i => ?_⟩
        · by_cases hij : i = j
          · subst hij
            unfold destS
            simp only [hph]
            try rfl
          · exact destS_congr rfl (Function.update_of_ne hij _ _)
        · unfold posS
          dsimp only
          by_cases hij : i = j
          · subst hij
            erw [Function.update_self]
            have hd : destS s i = y := by unfold destS; simp only [hph]; try rfl
            rw [hd]
            exact hon
          · erw [Function.update_of_ne hij]
            exact left_mem_segment ℝ _ _
      · exact hstay _ (by simp only [EState.run, hph, hon, ite_false])
  | arrive j =>
    cases hph : s.phase j with
    | idle => exact hstay _ (by simp only [EState.run, hph])
    | looked a cf => exact hstay _ (by simp only [EState.run, hph])
    | moving y =>
      simp only [EState.run, hph]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · by_cases hij : i = j
        · subst hij
          unfold destS
          simp only [Function.update_self, hph]
          erw [Function.update_self]
        · exact destS_congr (Function.update_of_ne hij _ _) (Function.update_of_ne hij _ _)
      · unfold posS
        dsimp only
        by_cases hij : i = j
        · subst hij
          erw [Function.update_self]
          have hd : destS s i = y := by unfold destS; simp only [hph]; try rfl
          rw [hd]
          exact right_mem_segment ℝ _ _
        · erw [Function.update_of_ne hij]
          exact left_mem_segment ℝ _ _

/-- The robot that looks at a `looker` step looks and waits. -/
theorem lookerOf_some {r : PlaneEventRun axes alg} {t : ℕ} {i : Fin k}
    (h : lookerOf r t = some i) : r.ev t = .look i ∧ (r.state t).phase i = .idle := by
  unfold lookerOf at h
  split at h
  · next j hev =>
    split at h
    · next hph =>
      cases h
      exact ⟨hev, hph⟩
    · cases h
  · cases h

/-- Without a `looker`, no waiting robot looks. -/
theorem lookerOf_none {r : PlaneEventRun axes alg} {t : ℕ}
    (h : lookerOf r t = none) : ∀ i, r.ev t = .look i → (r.state t).phase i ≠ .idle := by
  intro i hev hph
  unfold lookerOf at h
  rw [hev] at h
  simp only [hph] at h
  cases h

/-- A *Look* of a waiting robot is a `looker` step. -/
theorem lookerOf_of_looks {r : PlaneEventRun axes alg} {t : ℕ} {i : Fin k}
    (h : r.Looks t i) : lookerOf r t = some i := by
  unfold lookerOf
  rw [h.1]
  simp only [h.2]

/-- The *Look* of a waiting robot `i`: positions stay, the other destinations stay, robot `i`
waited, and its destination is the end of the *Move* computed from the snapshot. -/
theorem run_look (s : St alg) (adv : (PlaneAlgo.system axes alg).Adv) {i : Fin k}
    (hi : s.phase i = .idle) :
    let s' := s.run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) adv (.look i)
    (∀ j, posS s' j = posS s j) ∧ destS s i = posS s i ∧ (∀ j, j ≠ i → destS s' j = destS s j) ∧
      destS s' i = (PlaneAlgo.system axes alg).move adv s.seen i
        ((PlaneAlgo.algorithm axes alg).compute (s.conf i).2
          ((PlaneAlgo.system axes alg).look adv s.seen i)).2.2 := by
  intro s'
  have hs' : s' = { s with phase := Function.update s.phase i (.looked adv s.seen) } := by
    show s.run _ _ adv (.look i) = _
    simp only [EState.run, hi]
  refine ⟨fun j => by rw [hs']; rfl, by unfold destS; simp only [hi]; try rfl, fun j hj => ?_, ?_⟩
  · rw [hs']; exact destS_congr (Function.update_of_ne hj _ _) rfl
  · rw [hs']; unfold destS; simp only [Function.update_self]; try rfl

end Bridge

end

end MobilityMatters.Survey.Convergence.GravitationalAsync
