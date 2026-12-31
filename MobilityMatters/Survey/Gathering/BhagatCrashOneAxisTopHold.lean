module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture

@[expose] public section

/-!
# `GatheringObstructed`: an extreme top point, once occupied, stays occupied

Hub task #1222 piece ([Bhagat2016Faulttolerant] §4.3, Lemma 6 and Theorem 3): if from `T` on no robot at height `h` is strictly West (or, alternatively, strictly East) of the point `a` at height `h`, then from some time on, once `a` is occupied it stays occupied.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.3, step of Lemma 6 / Theorem 3 | `extreme_hold` | PROVED (over the abstract plane event runs whose *Compute* follows `bdestB`) |
| with nothing seen North, the destination is the robot's point, strictly South (both sides occupied) or strictly North | `hold_dest` | PROVED |
| one *Compute* at the top line, from a snapshot taken from `T` on | `hold_rule` | PROVED |
| a correct robot never holds a target above `h` after `T₀` | `hold_target_le` | PROVED |
| a correct robot at `a`, after one completed cycle after `T`, stays at `a` | `hold_correct` | PROVED |

Proof: a crashed robot has no event after its crash time (`hold_frozen`).  For a correct robot,
from its first completed cycle after `T` on, every held snapshot was taken at a time `≥ T` at the
robot's current point, and a held target `y` at a robot at height `h` is the robot's point, or is
strictly below `h` while the robot is not at `a` (invariant `hold_inv`): a *Compute* at height `h`
sees nothing North (`hh`); rule (b) needs a point strictly West and one strictly East of `a`
(excluded by `hext`), rule (c) would hold a target above `h` (excluded by `hold_target_le`), rule
(d) stays.  A move along a segment with both ends at height `≤ h` passes height `h` only at an end.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHold

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- With nothing seen strictly North, the destination is the robot's point, or strictly South of it
(with seen points of its line on both sides), or strictly North of it. -/
theorem hold_dest (b : Bool) (p : P) (S : Finset P) (hU : ¬ (upPts p S).Nonempty) :
    bdestB b p S = p ∨ ((bdestB b p S) 1 < p 1 ∧
      ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty ∧
      ((linePts p S).filter (fun x => p 0 < x 0)).Nonempty) ∨ p 1 < (bdestB b p S) 1 := by
  unfold bdestB
  rw [dite_eq_right hU]
  by_cases hl : (linePts p S).Nonempty
  · rw [dite_eq_left hl]
    have hd : 0 < (linePts p S).inf' hl (fun x => |x 0 - p 0|) := by
      rw [Finset.lt_inf'_iff]
      intro x hx
      simp only [linePts, Finset.mem_filter] at hx
      exact abs_pos.2 (sub_ne_zero.2 (fun h => hx.2.2 (bc_ext h hx.2.1)))
    dsimp only
    by_cases hLR : ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty ∧
        ((linePts p S).filter (fun x => p 0 < x 0)).Nonempty
    · rw [ite_eq_left hLR]
      right; left
      refine ⟨?_, hLR⟩
      by_cases hD : (downPts p S).Nonempty
      · rw [dite_eq_left hD, bc_vec1]
        have hs : (downPts p S).sup' hD (fun x => x 1) < p 1 := by
          rw [Finset.sup'_lt_iff]
          intro x hx
          simp only [downPts, Finset.mem_filter] at hx
          exact hx.2
        linarith
      · rw [dite_eq_right hD, bc_vec1]
        linarith
    · rw [ite_eq_right hLR]
      right; right
      by_cases hLf : ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty
      · rw [ite_eq_left hLf, bc_vec1]
        linarith
      · rw [ite_eq_right hLf, bc_vec1]
        linarith
  · rw [dite_eq_right hl]
    left
    rfl

/-- **One *Compute* at the top line**: a robot at height `h`, with every seen point at height
`≤ h` and no seen point of height `h` strictly on one side of `a`, whose stop point is not above
`h`, stays, or stops strictly below `h` and is not at `a`. -/
theorem hold_rule (b : Bool) (p : P) (S : Finset P) (τ h : ℝ) (a : P) (hp : p 1 = h)
    (hS : ∀ x ∈ S, x 1 ≤ h)
    (hext : (∀ x ∈ S, x 1 = h → a 0 ≤ x 0) ∨ (∀ x ∈ S, x 1 = h → x 0 ≤ a 0))
    (hyle : (stopPoint p (bdestB b p S) τ 1) 1 ≤ h) :
    stopPoint p (bdestB b p S) τ 1 = p ∨
      ((stopPoint p (bdestB b p S) τ 1) 1 < h ∧ p ≠ a) := by
  have hU : ¬ (upPts p S).Nonempty := by
    rintro ⟨x, hx⟩
    simp only [upPts, Finset.mem_filter] at hx
    linarith [hS x hx.1]
  have hseg := stopPoint_mem_segment p (bdestB b p S) τ 1
  by_cases hyp : stopPoint p (bdestB b p S) τ 1 = p
  · exact Or.inl hyp
  right
  obtain ⟨α, β, hα, hβ, hαβ, hz⟩ := hseg
  have hβ0 : β ≠ 0 := by
    intro h0
    apply hyp
    rw [← hz, h0, zero_smul, add_zero, show α = 1 by linarith, one_smul]
  have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
  have e1 : (stopPoint p (bdestB b p S) τ 1) 1 = α * p 1 + β * (bdestB b p S) 1 := by
    rw [← hz]
    simp
  rcases hold_dest b p S hU with hd | ⟨hdlt, hL, hR⟩ | hdgt
  · exfalso
    apply hyp
    rw [← hz, hd, ← add_smul, hαβ, one_smul]
  · have hα1 : α = 1 - β := by linarith
    refine ⟨by rw [e1, hα1]; nlinarith [mul_pos hβp (sub_pos.2 hdlt)], ?_⟩
    intro hpa
    rcases hext with hw | he
    · obtain ⟨x, hx⟩ := hL
      simp only [linePts, Finset.mem_filter] at hx
      have := hw x hx.1.1 (by rw [hx.1.2.1, hp])
      rw [hpa] at hx
      linarith [hx.2]
    · obtain ⟨x, hx⟩ := hR
      simp only [linePts, Finset.mem_filter] at hx
      have := he x hx.1.1 (by rw [hx.1.2.1, hp])
      rw [hpa] at hx
      linarith [hx.2]
  · exfalso
    have hα1 : α = 1 - β := by linarith
    rw [e1, hα1] at hyle
    nlinarith [mul_pos hβp (sub_pos.2 hdgt)]

open MobilityMatters.Assemble.PlaneEvents in
/-- A robot with no event at time `t` does not move. -/
theorem hold_frozen {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (j : Fin k) (hne : (r.ev t).robot ≠ some j) :
    r.posAt (t + 1) j = r.posAt t j := by
  show (((r.state t).run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) (r.adv t)
    (r.ev t)).conf j).1.1 = ((r.state t).conf j).1.1
  generalize r.state t = s
  generalize r.adv t = adv
  generalize r.ev t = e at hne ⊢
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · rfl
  · simp only [EState.run]
    split <;> rfl
  · have hij : j ≠ i := fun h => hne (by subst h; rfl)
    simp only [EState.run]
    split
    · dsimp only
      exact congrArg (fun c : ((PlaneAlgo.system axes alg).Pos ×
        (PlaneAlgo.system axes alg).Light) × planeState axes.memory => c.1.1)
        (Function.update_of_ne hij _ _)
    · rfl
  · have hij : j ≠ i := fun h => hne (by subst h; rfl)
    simp only [EState.run]
    split
    · split
      · dsimp only
        exact congrArg (fun c : ((PlaneAlgo.system axes alg).Pos ×
          (PlaneAlgo.system axes alg).Light) × planeState axes.memory => c.1.1)
          (Function.update_of_ne hij _ _)
      · rfl
    · rfl
  · have hij : j ≠ i := fun h => hne (by subst h; rfl)
    simp only [EState.run]
    split
    · dsimp only
      exact congrArg (fun c : ((PlaneAlgo.system axes alg).Pos ×
        (PlaneAlgo.system axes alg).Light) × planeState axes.memory => c.1.1)
        (Function.update_of_ne hij _ _)
    · rfl

open MobilityMatters.Assemble.PlaneEvents in
/-- A moving robot keeps its target until its *Move* ends. -/
theorem hold_moving_keep {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (j : Fin k) (y : P)
    (h : (r.state t).phase j = .moving y) (hne : r.ev t ≠ .arrive j) :
    (r.state (t + 1)).phase j = .moving y := by
  show ((r.state t).run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) (r.adv t)
    (r.ev t)).phase j = .moving y
  generalize r.state t = s at h ⊢
  generalize r.adv t = adv
  generalize r.ev t = e at hne ⊢
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact h
  · simp only [EState.run]
    split
    · next hph =>
      dsimp only
      by_cases hji : j = i
      · subst hji
        rw [h] at hph
        cases hph
      · rw [Function.update_of_ne hji]
        exact h
    · exact h
  · simp only [EState.run]
    split
    · next a cf hph =>
      dsimp only
      by_cases hji : j = i
      · subst hji
        rw [h] at hph
        cases hph
      · rw [Function.update_of_ne hji]
        exact h
    · exact h
  · simp only [EState.run]
    split
    · split
      · exact h
      · exact h
    · exact h
  · have hji : j ≠ i := fun h' => hne (by subst h'; rfl)
    simp only [EState.run]
    split
    · dsimp only
      rw [Function.update_of_ne hji]
      exact h
    · exact h

open MobilityMatters.Assemble.PlaneEvents in
/-- A robot holding a snapshot after an event was not moving before it. -/
theorem hold_looked_prev {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (j : Fin k) {a cf}
    (h : (r.state (t + 1)).phase j = .looked a cf) (y : P) :
    (r.state t).phase j ≠ .moving y := by
  intro hm
  by_cases hev : r.ev t = .arrive j
  · have := BhagatCrashOneAxisCapture.idle_after_complete r t j ⟨hev, y, hm⟩
    rw [this] at h
    cases h
  · rw [hold_moving_keep r t j y hm hev] at h
    cases h

open MobilityMatters.Assemble.PlaneEvents in
/-- A robot that is not moving does not move. -/
theorem hold_still {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (j : Fin k)
    (hnm : ∀ y : P, (r.state t).phase j ≠ .moving y) :
    r.posAt (t + 1) j = r.posAt t j := by
  rcases EState.pos_run (alg := PlaneAlgo.algorithm axes alg) (paths := planePaths axes alg)
      (r.state t) (r.adv t) (r.ev t) j with hp | ⟨y, hy, -⟩
  · exact hp
  · exact absurd hy (hnm y)

open MobilityMatters.Assemble.PlaneEvents in
/-- **A correct robot never holds a target above `h` after `T₀`**: it would arrive above `h`. -/
theorem hold_target_le {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (j : Fin k) (hfj : ∀ T, ∃ t ≥ T, r.Completes t j)
    (T₀ : ℕ) (h : ℝ) (hh : ∀ t ≥ T₀, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h)
    (t : ℕ) (ht : T₀ ≤ t) (y : P) (hy : (r.state t).phase j = .moving y) : y 1 ≤ h := by
  have hper : ∀ u ≥ t, (r.state u).phase j = .moving y ∨
      ∃ s, t ≤ s ∧ s < u ∧ r.posAt (s + 1) j = y := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact Or.inl hy
    | succ u hu ih =>
      rcases ih with hm | ⟨s, hs1, hs2, hs3⟩
      · by_cases hev : r.ev u = .arrive j
        · right
          refine ⟨u, hu, by omega, ?_⟩
          have h' := EState.pos_arrive (alg := PlaneAlgo.algorithm axes alg)
            (paths := planePaths axes alg) (r.state u) (r.adv u) j hm
          rw [← hev] at h'
          exact h'
        · exact Or.inl (hold_moving_keep r u j y hm hev)
      · exact Or.inr ⟨s, hs1, by omega, hs3⟩
  obtain ⟨t₂, ht₂, hev₂, y₂, hy₂⟩ := hfj t
  rcases hper t₂ ht₂ with hm | ⟨s, hs1, -, hs3⟩
  · rw [hm] at hy₂
    have hyy : y = y₂ := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy₂
    have h' := EState.pos_arrive (alg := PlaneAlgo.algorithm axes alg)
      (paths := planePaths axes alg) (r.state t₂) (r.adv t₂) j hm
    rw [← hev₂] at h'
    have h'' : r.posAt (t₂ + 1) j = y := h'
    rw [← h'']
    exact (hh (t₂ + 1) (by omega)).2 j
  · rw [← hs3]
    exact (hh (s + 1) (by omega)).2 j

open MobilityMatters.Assemble.PlaneEvents in
/-- **The invariant of a correct robot** from its first completed cycle after `T` on: a held
snapshot was taken at a time `≥ T` at the robot's current point; a held target of a robot at
height `h` is the robot's point, or is strictly below `h` while the robot is not at `a`. -/
theorem hold_inv {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (j : Fin k) (hfj : ∀ T, ∃ t ≥ T, r.Completes t j)
    (T₀ : ℕ) (h : ℝ)
    (hh : ∀ t ≥ T₀, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h)
    (T : ℕ) (hT : T₀ ≤ T) (a : P)
    (hext : (∀ t ≥ T, ∀ j, r.posAt t j 1 = h → a 0 ≤ r.posAt t j 0) ∨
      (∀ t ≥ T, ∀ j, r.posAt t j 1 = h → r.posAt t j 0 ≤ a 0))
    (t₁ : ℕ) (ht₁ : T ≤ t₁) (hidle : (r.state (t₁ + 1)).phase j = .idle) :
    ∀ t ≥ t₁ + 1,
      (∀ a' cf, (r.state t).phase j = .looked a' cf →
        ∃ s, T ≤ s ∧ s ≤ t ∧ cf = (r.state s).seen ∧ r.posAt s j = r.posAt t j) ∧
      (∀ y : P, (r.state t).phase j = .moving y → r.posAt t j 1 = h →
        y = r.posAt t j ∨ (y 1 < h ∧ r.posAt t j ≠ a)) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨fun a' cf hph => ?_, fun y hy => ?_⟩
    · rw [hidle] at hph; cases hph
    · rw [hidle] at hy; cases hy
  | succ t ht ih =>
    obtain ⟨hF, hL⟩ := ih
    have hT0t : T₀ ≤ t := by omega
    refine ⟨fun a' cf hph => ?_, fun y hy hp1 => ?_⟩
    · have hnm := hold_looked_prev r t j hph
      have hpos := hold_still r t j hnm
      have hph' : ((r.state t).run (PlaneAlgo.algorithm axes alg) (planePaths axes alg)
          (r.adv t) (r.ev t)).phase j = .looked a' cf := hph
      rcases EState.phase_run (alg := PlaneAlgo.algorithm axes alg) (paths := planePaths axes alg)
          (r.state t) (r.adv t) (r.ev t) j with h1 | h1 | h1 | ⟨a₀, cf₀, -, h1⟩
      · rw [h1] at hph'
        obtain ⟨s, hs1, hs2, hs3, hs4⟩ := hF a' cf hph'
        exact ⟨s, hs1, by omega, hs3, by rw [hpos]; exact hs4⟩
      · rw [h1] at hph'; cases hph'
      · rw [h1] at hph'
        cases hph'
        exact ⟨t, by omega, by omega, rfl, hpos.symm⟩
      · rw [h1] at hph'; cases hph'
    · rcases BhagatCrashOneAxisCapture.phase_moving_step r t j y hy with hm | ⟨hev, a', cf, hl⟩
      · have hyle : y 1 ≤ h := hold_target_le r j hfj T₀ h hh t hT0t y hm
        have hple : r.posAt t j 1 ≤ h := (hh t hT0t).2 j
        rcases EState.pos_run (alg := PlaneAlgo.algorithm axes alg)
            (paths := planePaths axes alg) (r.state t) (r.adv t) (r.ev t) j with
          hpos | ⟨y₀, hy₀, hseg | hend⟩
        · have hpos' : r.posAt (t + 1) j = r.posAt t j := hpos
          rw [hpos'] at hp1 ⊢
          exact hL y hm hp1
        · rw [hm] at hy₀
          have hyy : y = y₀ := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy₀
          subst hyy
          have hs : r.posAt (t + 1) j ∈ segment ℝ (r.posAt t j) y := hseg
          obtain ⟨α, β, hα, hβ, hαβ, hz⟩ := hs
          have e1 : r.posAt (t + 1) j 1 = α * r.posAt t j 1 + β * y 1 := by
            rw [← hz]
            simp
          by_cases hb : β = 0
          · have hq : r.posAt (t + 1) j = r.posAt t j := by
              rw [← hz, hb, zero_smul, add_zero, show α = 1 by linarith, one_smul]
            rw [hq] at hp1 ⊢
            exact hL y hm hp1
          by_cases ha0 : α = 0
          · left
            rw [← hz, ha0, zero_smul, zero_add, show β = 1 by linarith, one_smul]
          have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm ha0)
          have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hb)
          have hsum : α * (h - r.posAt t j 1) + β * (h - y 1) = 0 := by
            linear_combination h * hαβ + e1 - hp1
          have hpt : r.posAt t j 1 = h := by
            have hm1 : α * (h - r.posAt t j 1) = 0 := by
              linarith [mul_nonneg hα (sub_nonneg.2 hple), mul_nonneg hβ (sub_nonneg.2 hyle)]
            rcases mul_eq_zero.1 hm1 with h0 | h0
            · exact absurd h0 ha0
            · linarith
          rcases hL y hm hpt with hyp | ⟨hylt, -⟩
          · left
            rw [← hz, hyp, ← add_smul, hαβ, one_smul]
          · exfalso
            linarith [mul_pos hβp (sub_pos.2 hylt), mul_nonneg hα (sub_nonneg.2 hple)]
        · rw [hm] at hy₀
          have hyy : y = y₀ := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy₀
          left
          rw [hyy]
          exact hend.symm
      · have hnm : ∀ y : P, (r.state t).phase j ≠ .moving y := by
          intro y' h'
          rw [hl] at h'
          cases h'
        have hpos := hold_still r t j hnm
        obtain ⟨s, hs1, hs2, hs3, hs4⟩ := hF a' cf hl
        obtain ⟨b, τ, hmv⟩ := hrule t j a' cf hev hl
        rw [hmv] at hy
        have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy
        rw [hpos] at hp1 ⊢
        rw [← hyy]
        subst hs3
        have hT0s : T₀ ≤ s := by omega
        apply hold_rule b (r.posAt t j) _ τ h a hp1
        · intro x hx
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
          exact (hh s hT0s).2 i
        · rcases hext with hw | he
          · left
            intro x hx hx1
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
            exact hw s hs1 i hx1
          · right
            intro x hx hx1
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
            exact he s hs1 i hx1
        · have := hold_target_le r j hfj T₀ h hh (t + 1) (by omega) _ hmv
          exact this

open MobilityMatters.Assemble.PlaneEvents in
/-- **A correct robot at `a` stays at `a`**, from its first completed cycle after `T` on. -/
theorem hold_correct {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (j : Fin k) (hfj : ∀ T, ∃ t ≥ T, r.Completes t j)
    (T₀ : ℕ) (h : ℝ)
    (hh : ∀ t ≥ T₀, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h)
    (T : ℕ) (hT : T₀ ≤ T) (a : P) (ha : a 1 = h)
    (hext : (∀ t ≥ T, ∀ j, r.posAt t j 1 = h → a 0 ≤ r.posAt t j 0) ∨
      (∀ t ≥ T, ∀ j, r.posAt t j 1 = h → r.posAt t j 0 ≤ a 0)) :
    ∃ Tj ≥ T, ∀ t ≥ Tj, r.posAt t j = a → r.posAt (t + 1) j = a := by
  obtain ⟨t₁, ht₁, hc₁⟩ := hfj T
  have hidle := BhagatCrashOneAxisCapture.idle_after_complete r t₁ j hc₁
  have hinv := hold_inv r hrule j hfj T₀ h hh T hT a hext t₁ ht₁ hidle
  refine ⟨t₁ + 1, by omega, fun t ht hpa => ?_⟩
  rcases EState.pos_run (alg := PlaneAlgo.algorithm axes alg) (paths := planePaths axes alg)
      (r.state t) (r.adv t) (r.ev t) j with hp | ⟨y, hy, hseg | hend⟩
  · have hp' : r.posAt (t + 1) j = r.posAt t j := hp
    rw [hp', hpa]
  · have hya : y = a := by
      rcases (hinv t ht).2 y hy (by rw [hpa, ha]) with h1 | ⟨-, h1⟩
      · rw [h1, hpa]
      · exact absurd hpa h1
    have hs : r.posAt (t + 1) j ∈ segment ℝ (r.posAt t j) y := hseg
    rw [hpa, hya, segment_same] at hs
    exact hs
  · have hya : y = a := by
      rcases (hinv t ht).2 y hy (by rw [hpa, ha]) with h1 | ⟨-, h1⟩
      · rw [h1, hpa]
      · exact absurd hpa h1
    have he : r.posAt (t + 1) j = y := hend
    rw [he, hya]

theorem extreme_hold {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T₀ : ℕ) (h : ℝ)
    (hh : ∀ t ≥ T₀, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h)
    (T : ℕ) (hT : T₀ ≤ T) (a : P) (ha : a 1 = h)
    (hext : (∀ t ≥ T, ∀ j, r.posAt t j 1 = h → a 0 ≤ r.posAt t j 0) ∨
      (∀ t ≥ T, ∀ j, r.posAt t j 1 = h → r.posAt t j 0 ≤ a 0)) :
    ∃ T' ≥ T, ∀ t ≥ T', (∃ j, r.posAt t j = a) → ∀ t' ≥ t, ∃ j, r.posAt t' j = a := by
  have key : ∀ j, ∃ Tj ≥ T, ∀ t ≥ Tj, r.posAt t j = a → r.posAt (t + 1) j = a := by
    intro j
    by_cases hj : j ∈ d.crashed
    · refine ⟨max T (d.crashAt j), le_max_left _ _, fun t ht hpa => ?_⟩
      rw [hold_frozen r t j (d.frozen j hj t (le_of_max_le_right ht))]
      exact hpa
    · exact hold_correct r hrule j (hfair j hj) T₀ h hh T hT a ha hext
  choose Tj _ hstep using key
  refine ⟨T + Finset.univ.sup Tj, by omega, ?_⟩
  rintro t ht ⟨j, hj⟩ t' ht'
  refine ⟨j, ?_⟩
  have hle : Tj j ≤ Finset.univ.sup Tj := Finset.le_sup (Finset.mem_univ j)
  induction t', ht' using Nat.le_induction with
  | base => exact hj
  | succ u hu ih => exact hstep j u (by omega) ih

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHold
