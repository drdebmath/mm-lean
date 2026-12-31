module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopNoCollision

@[expose] public section

/-!
# The seven-colour program with hop rule T: a robot found at its start is faulty and never moves

Hub task 6987.  It proves `HopCertifyStmtT` of `RepairedHop.lean` (design, task 6971), for every
mantissa: a robot that has ended hop 0 (colour `done 0`) and stands at its start is faulty, has never
moved and will never move.  Source of the row: [Pramanick2026Mutual], publisher PDF, pp. 470-486;
Theorem 1, p. 486.  **The program is our own, not the printed algorithm of [Pramanick2026Mutual].**
No survey row is booked.

**The argument.**  An OFF robot stands at its start, since it only ever gets its own point as a target.
Hop 0 has a target different from the start (`hop_ne`).  On the way the robot either has not moved, or
is strictly nearer to the target than the start is, so it never comes back to the start.  A hop ends at
its target, unless the robot is immobile, that is, its fault has happened (`arrive_or_immobile`).  So
after hop 0 the robot is not at its start, or it has never moved and is immobile.  An immobile robot
stays where it is (`pos_of_immobile`).  A robot that waits in `done 0` gets its own point as a target.
The length and the direction of the hop, the mantissa and the other robots play no role; that no two
robots meet (`HopNoCollision.hInv_run`) is used only to have another robot in every snapshot.

| source | Lean name | status |
|---|---|---|
| own, the target of a hop is another point | `hop_ne` | PROVED |
| own, an immobile robot stays | `pos_of_immobile` | PROVED (hypothesis: the robot is faulty and its fault has happened) |
| own, a move ends at its target or the robot is immobile | `arrive_or_immobile` | PROVED (hypothesis: the event ends a move of the robot) |
| own, the history of hop 0 | `CInv`, `cInv_run` | DEFINED; PROVED (hypotheses: `AgreesT`, distinct start, two or more robots) |
| own, a robot at its start after hop 0 is faulty; every mantissa | `hopCertify_stmtT` : `HopCertifyStmtT` | PROVED (no hypothesis; `MarginStmt` is not used) |
| p. 486 Theorem 1, the survey row | none | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopCertify

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedProgram
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopNoCollision

noncomputable section

open Classical

variable {k : ℕ}

/-- **The target of a hop is another point.** -/
theorem hop_ne {μ : Mantissa} {p y : P} {c : HopColour} {O : HView} (h : IsHopT μ p c O y) :
    y ≠ p := by
  obtain ⟨δ, v, ⟨ρ, ⟨⟨x, -, hxp, hx⟩, -⟩, n, hδ, -, -⟩, hv, rfl⟩ := h
  have h1 : (0 : ℝ) < μ.val p c O := by linarith [(μ.mem p c O).1]
  have h2 : 0 < ρ := hx ▸ dist_pos.2 (Ne.symm hxp)
  have h0 : 0 < δ := by rw [hδ]; positivity
  intro e
  have h3 : ‖δ • v‖ = 0 := by rw [add_eq_left.1 e, norm_zero]
  rw [norm_smul, hv.1, mul_one, Real.norm_of_nonneg h0.le] at h3
  exact h0.ne' h3

/-- On the way to the target a robot stays where it is or comes strictly nearer. -/
theorem segment_nearer {p y q : P} (h : q ∈ segment ℝ p y) : q = p ∨ y = p ∨ dist q y < dist p y := by
  rw [segment_eq_image'] at h
  obtain ⟨a, ⟨a0, a1⟩, rfl⟩ := h
  rcases a0.eq_or_lt with rfl | a0
  · left; simp
  · by_cases hy : y = p
    · exact .inr (.inl hy)
    · refine .inr (.inr ?_)
      have e : p + a • (y - p) - y = (1 - a) • (p - y) := by module
      have hd : 0 < dist p y := dist_pos.2 (Ne.symm hy)
      change dist (p + a • (y - p)) y < _
      rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
      nlinarith

section Run

variable {μ : Mantissa} {alg : PlaneAlgo axes_mobility_async k} {ι : HopColour ≃ Fin alg.c}

/-- An immobile robot does not move in the next event. -/
theorem pos_succ_of_immobile (r : PlaneMobilityRun axes_mobility_async alg) {t : ℕ} {i : Fin k}
    (h : r.data.Immobile t i) : (toState r (t + 1)).pos i = (toState r t).pos i :=
  EState.mrun_pos_of_immobile h (r.ev t)

/-- **An immobile robot stays where it is.** -/
theorem pos_of_immobile (r : PlaneMobilityRun axes_mobility_async alg) {t : ℕ} {i : Fin k}
    (h : r.data.Immobile t i) {t' : ℕ} (ht : t ≤ t') :
    (toState r t').pos i = (toState r t).pos i := by
  induction t', ht using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [pos_succ_of_immobile r ⟨h.1, h.2.trans hn⟩, ih]

/-- **A move ends at its target, or the robot is immobile.** -/
theorem arrive_or_immobile (r : PlaneMobilityRun axes_mobility_async alg) {t : ℕ} {i : Fin k} {y : P}
    (h : (toState r t).ph i = .moving y) (h' : (toState r (t + 1)).ph i = .idle) :
    r.data.Immobile t i ∨ (toState r (t + 1)).pos i = y := by
  by_cases hI : r.data.Immobile t i
  · exact .inl hI
  right
  have hs : r.state (t + 1) = (r.state t).mrun _ _ r.data (r.adv t) t (r.ev t) := rfl
  obtain ⟨z, hz, rfl⟩ : ∃ z, (r.state t).phase i = .moving z ∧ z = y := by
    change toPhase alg ((r.state t).phase i) = _ at h
    cases hp : (r.state t).phase i with
    | idle => rw [hp] at h; cases h
    | looked a cf => rw [hp] at h; cases h
    | moving z => rw [hp] at h; exact ⟨z, rfl, LPhase.moving.inj h⟩
  -- the phase of robot `i` changes, so the event is its arrival
  have stay : (r.state (t + 1)).phase i ≠ (r.state t).phase i := by
    intro e
    change toPhase alg ((r.state (t + 1)).phase i) = _ at h'
    rw [e, hz] at h'; cases h'
  cases he : r.ev t with
  | idle => exact absurd (by rw [hs, he]; rfl) stay
  | look j =>
    refine absurd ?_ stay
    rw [hs, he]
    by_cases hj : i = j
    · subst hj; simp only [EState.mrun, EState.run, hz]
    · simp only [EState.mrun, EState.run]
      split
      · exact Function.update_of_ne hj _ _
      · rfl
  | compute j =>
    refine absurd ?_ stay
    rw [hs, he]
    by_cases hj : i = j
    · subst hj; simp only [EState.mrun, EState.run, hz]
    · simp only [EState.mrun, EState.run]
      split
      · exact Function.update_of_ne hj _ _
      · rfl
  | progress j q =>
    refine absurd ?_ stay
    rw [hs, he]
    simp only [EState.mrun, EState.run]
    split
    · rfl
    · split
      · split <;> rfl
      · rfl
  | arrive j =>
    by_cases hj : i = j
    · subst hj
      have h1 : r.state (t + 1) =
          ⟨Function.update (r.state t).conf i
              ((z, ((r.state t).conf i).1.2), ((r.state t).conf i).2),
            Function.update (r.state t).phase i .idle⟩ := by
        rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hz]
      change ((r.state (t + 1)).conf i).1.1 = _
      rw [h1]
      exact congrArg (fun v : (P × Fin alg.c) × planeState axes_mobility_async.memory => v.1.1)
        (conf_update_self (r.state t).conf i _)
    · refine absurd ?_ stay
      rw [hs, he]
      simp only [EState.mrun, EState.run]
      split
      · split
        · exact Function.update_of_ne hj _ _
        · rfl
      · split
        · exact Function.update_of_ne hj _ _
        · rfl

/-! ## The invariant -/

/-- Robot `i` has stood at the point `s` up to time `t`. -/
def Still (r : PlaneMobilityRun axes_mobility_async alg) (s : P) (t : ℕ) (i : Fin k) : Prop :=
  ∀ t' ≤ t, (toState r t').pos i = s

theorem Still.succ {r : PlaneMobilityRun axes_mobility_async alg} {s : P} {t : ℕ} {i : Fin k}
    (h : Still r s t i) (h' : (toState r (t + 1)).pos i = s) : Still r s (t + 1) i := by
  intro t' ht
  rcases Nat.le_succ_iff.1 ht with ht | rfl
  · exact h t' ht
  · exact h'

/-- Robot `i` is not at `s`, or has always stood there and is immobile. -/
def LeftOrStuck (r : PlaneMobilityRun axes_mobility_async alg) (s : P) (t : ℕ) (i : Fin k) : Prop :=
  (toState r t).pos i ≠ s ∨ Still r s t i ∧ r.data.Immobile t i

theorem LeftOrStuck.succ {r : PlaneMobilityRun axes_mobility_async alg} {s : P} {t : ℕ} {i : Fin k}
    (h : LeftOrStuck r s t i) (h' : (toState r (t + 1)).pos i = (toState r t).pos i) :
    LeftOrStuck r s (t + 1) i := by
  rcases h with h | ⟨h, hI⟩
  · exact .inl (h' ▸ h)
  · exact .inr ⟨h.succ (h'.trans (h t le_rfl)), hI.1, hI.2.trans (Nat.le_succ t)⟩

/-- **The history of hop 0** of robot `i` with start `s`, by colour and phase. -/
def CInv (r : PlaneMobilityRun axes_mobility_async alg) (s : P) (t : ℕ) (i : Fin k) :
    HopColour → LPhase k (Fin alg.c) → Prop
  | .off, h => Still r s t i ∧ ∀ y, h = .moving y → y = s
  | .move 0, .moving y => y ≠ s ∧ (Still r s t i ∨ dist ((toState r t).pos i) y < dist s y)
  | .move 0, _ => LeftOrStuck r s t i
  | .done 0, h => LeftOrStuck r s t i ∧ ∀ y, h = .moving y → y = (toState r t).pos i
  | _, _ => True

/-- If the robot is not touched by the event, the invariant stays. -/
theorem CInv.keep {r : PlaneMobilityRun axes_mobility_async alg} {s : P} {t : ℕ} {i : Fin k}
    {c : HopColour} {h : LPhase k (Fin alg.c)} (H : CInv r s t i c h)
    (h' : (toState r (t + 1)).pos i = (toState r t).pos i) : CInv r s (t + 1) i c h := by
  cases c with
  | off => exact ⟨H.1.succ (h'.trans (H.1 t le_rfl)), H.2⟩
  | move n =>
    match n, h, H with
    | 0, .idle, H => exact LeftOrStuck.succ H h'
    | 0, .looked _, H => exact LeftOrStuck.succ H h'
    | 0, .moving y, H =>
      refine ⟨H.1, H.2.imp (fun h => h.succ (h'.trans (h t le_rfl))) fun h => ?_⟩
      rw [h']; exact h
    | 1, _, _ => trivial
    | 2, _, _ => trivial
  | done n =>
    match n, H with
    | 0, H => exact ⟨LeftOrStuck.succ H.1 h', fun y e => (H.2 y e).trans h'.symm⟩
    | 1, _ => trivial
    | 2, _ => trivial

/-- **The invariant holds at all times.** -/
theorem cInv_run (hk : 2 ≤ k) (hA : AgreesT μ alg ι) {w : PlaneInstance k}
    (hw : Function.Injective w.start) (r : PlaneMobilityRun axes_mobility_async alg)
    (h0 : r.c₀ = PlaneInstance.initialConf axes_mobility_async alg rfl w) (t : ℕ) (i : Fin k) :
    CInv r (w.start i) t i (ι.symm ((toState r t).col i)) ((toState r t).ph i) := by
  induction t with
  | zero =>
    have hp : (toState r 0).pos i = w.start i := by
      change (r.c₀ i).1.1 = _; rw [h0]; rfl
    have hc : (toState r 0).col i = ι .off := by
      change (r.c₀ i).1.2 = _; rw [h0]; exact hA.init
    rw [hc, ι.symm_apply_apply]
    refine ⟨fun t' ht => ?_, fun y e => by cases e⟩
    rw [Nat.le_zero.1 ht]; exact hp
  | succ t ih =>
    have hI := hInv_run hA hw r h0 t i
    have harr := fun y => arrive_or_immobile r (t := t) (i := i) (y := y)
    cases hopStep_of_run hA r t with
    | rest h =>
      have := ih.keep (by rw [h])
      rwa [h]
    | look j h hp hc hh =>
      have K := ih.keep (by rw [hp])
      rw [hc, hh]
      by_cases hj : i = j
      · subst hj
        rw [Function.update_self]
        rw [h] at K
        generalize ι.symm ((toState r t).col i) = c at K ⊢
        cases c with
        | off => exact ⟨K.1, fun y e => by cases e⟩
        | move n =>
          match n, K with
          | 0, K => exact K
          | 1, _ => trivial
          | 2, _ => trivial
        | done n =>
          match n, K with
          | 0, K => exact ⟨K.1, fun y e => by cases e⟩
          | 1, _ => trivial
          | 2, _ => trivial
      · rw [Function.update_of_ne hj]; exact K
    | compute j cf c' y h hp hc hh hT =>
      have K := ih.keep (by rw [hp])
      rw [hc, hh]
      by_cases hj : i = j
      · subst hj
        rw [Function.update_self, Function.update_self]
        obtain ⟨e, hcf⟩ := hI.look cf h
        have hne : ∃ j, (cf i).1 ≠ (cf j).1 := by
          have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
          obtain ⟨j, hj⟩ := exists_ne i
          refine ⟨j, dist_pos.1 ?_⟩
          have := (Near.pair hj (hcf i) (hcf j)).1
          have : 0 < dist (w.start i) (w.start j) := dist_pos.2 fun e => hj (hw e).symm
          linarith
        have T := hT hne
        have hpi : (toState r (t + 1)).pos i = (toState r t).pos i := by rw [hp]
        rw [e] at T
        dsimp only at T
        rw [h] at K
        generalize ι.symm ((toState r t).col i) = c at K T
        cases c with
        | off =>
          have hs : (toState r t).pos i = w.start i := hpi ▸ K.1 (t + 1) le_rfl
          by_cases hb : HopBlocked ((toState r t).pos i) (recol ι (viewOf cf i))
          · obtain ⟨e1, e2⟩ := Prod.mk.inj (T.1 hb)
            rw [e1, e2]
            exact ⟨K.1, fun z e => by cases e; exact hs⟩
          · obtain ⟨e1, e2⟩ := T.2 hb
            dsimp only at e1 e2
            rw [e1]
            exact ⟨hs ▸ hop_ne e2, .inl K.1⟩
        | move n =>
          obtain ⟨e1, e2⟩ := Prod.mk.inj (show (ι.symm c', y) = (.done n, _) from T)
          rw [e1, e2]
          match n, K with
          | 0, K => exact ⟨K, fun z e => by cases e; exact hpi.symm⟩
          | 1, _ => trivial
          | 2, _ => trivial
        | done n =>
          match n, K, T with
          | 0, K, T =>
            by_cases hb : SeesEarlier (.done 0) (recol ι (viewOf cf i))
            · obtain ⟨e1, e2⟩ := Prod.mk.inj (T.1 hb)
              rw [e1, e2]
              exact ⟨K.1, fun z e => by cases e; exact hpi.symm⟩
            · have e1 := (T.2 hb).1
              dsimp only at e1
              rw [e1]; trivial
          | 1, _, T =>
            by_cases hb : SeesEarlier (.done 1) (recol ι (viewOf cf i))
            · rw [(Prod.mk.inj (T.1 hb)).1]; trivial
            · have e1 := (T.2 hb).1
              dsimp only at e1
              rw [e1]; trivial
          | 2, _, T =>
            rw [(Prod.mk.inj (show (ι.symm c', y) = (.done 2, _) from T)).1]; trivial
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact K
    | advance j y q h hq hp hc hh =>
      by_cases hj : i = j
      · subst hj
        have hpi : (toState r (t + 1)).pos i = q := by rw [hp, Function.update_self]
        rcases segment_nearer hq with e | e | hlt
        · rw [hc, hh]; exact ih.keep (hpi.trans e)
        · rw [hc, hh]
          refine ih.keep (hpi.trans ?_)
          rw [e, segment_same] at hq; exact hq
        · rw [hc, hh]
          rw [h] at ih ⊢
          generalize ι.symm ((toState r t).col i) = c at ih ⊢
          have hne : y ≠ (toState r t).pos i := by
            rintro rfl; rw [dist_self] at hlt; exact absurd hlt (not_lt.2 dist_nonneg)
          cases c with
          | off => exact absurd ((ih.2 y rfl).trans (ih.1 t le_rfl).symm) hne
          | move n =>
            match n, ih with
            | 0, ih =>
              refine ⟨ih.1, .inr ?_⟩
              rw [hpi]
              rcases ih.2 with h | h
              · rwa [h t le_rfl] at hlt
              · exact hlt.trans h
            | 1, _ => trivial
            | 2, _ => trivial
          | done n =>
            match n, ih with
            | 0, ih => exact absurd (ih.2 y rfl) hne
            | 1, _ => trivial
            | 2, _ => trivial
      · rw [hc, hh]; exact ih.keep (by rw [hp, Function.update_of_ne hj])
    | arrive j y q h hq hp hc hh =>
      by_cases hj : i = j
      · subst hj
        have hph : (toState r (t + 1)).ph i = .idle := by rw [hh, Function.update_self]
        have hpi : (toState r (t + 1)).pos i = q := by rw [hp, Function.update_self]
        have hor := harr y h hph
        rw [hph, hc]
        rw [h] at ih
        have hst : y = (toState r t).pos i → (toState r (t + 1)).pos i = (toState r t).pos i := by
          intro e
          rcases hq with rfl | ⟨rfl, -⟩
          · exact hpi.trans e
          · exact hpi
        generalize ι.symm ((toState r t).col i) = c at ih ⊢
        cases c with
        | off =>
          have K := ih.keep (hst ((ih.2 y rfl).trans (ih.1 t le_rfl).symm))
          exact ⟨K.1, fun z e => by cases e⟩
        | move n =>
          match n, ih with
          | 0, ih =>
            rcases hor with him | e
            · have hs := pos_succ_of_immobile r him
              rcases ih.2 with h | h
              · exact LeftOrStuck.succ (.inr ⟨h, him⟩) hs
              · refine .inl fun e => ?_
                rw [← hs, e] at h
                exact lt_irrefl _ h
            · exact .inl (e ▸ ih.1)
          | 1, _ => trivial
          | 2, _ => trivial
        | done n =>
          match n, ih with
          | 0, ih => exact ⟨LeftOrStuck.succ ih.1 (hst (ih.2 y rfl)), fun z e => by cases e⟩
          | 1, _ => trivial
          | 2, _ => trivial
      · rw [hc, hh, Function.update_of_ne hj]
        exact ih.keep (by rw [hp, Function.update_of_ne hj])

end Run

/-- **Certify** for hop rule T, for every mantissa: a robot that has ended hop 0 and stands at its start
is faulty and never moves. -/
theorem hopCertify_stmtT : HopCertifyStmtT := by
  intro μ k alg ι hk hA w hw r hr t i hc hp
  have H := cInv_run hk hA hw r hr.1 t i
  have hs : (toState r 0).pos i = w.start i := by
    change (r.c₀ i).1.1 = _; rw [hr.1]; rfl
  have hc' : ι.symm ((toState r t).col i) = .done 0 := hc
  have hp' : (toState r t).pos i = (toState r 0).pos i := hp
  rw [hc'] at H
  rcases H.1 with h | ⟨h, hI⟩
  · exact absurd (hp'.trans hs) h
  · refine ⟨hI.1, fun t' => ?_⟩
    change (toState r t').pos i = (toState r 0).pos i
    rcases le_total t' t with ht | ht
    · rw [h t' ht, hs]
    · rw [pos_of_immobile r hI ht, hp']

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopCertify
