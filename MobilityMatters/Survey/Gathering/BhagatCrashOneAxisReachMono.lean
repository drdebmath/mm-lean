module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopFlush

@[expose] public section

/-!
# `GatheringObstructed`: below an all-crashed top line, heights of correct robots never decrease

Hub task #1237 piece ([Bhagat2016Faulttolerant] §4.3, Lemma 6 / Theorem 3, p.60-61).

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.3, correct robots below the top only climb | `reach_mono` | PROVED (over the abstract plane event runs whose *Compute* follows `bdestB`) |
| with a seen point strictly North, the destination is not lower (rule (a)) | `rm_dest_up` | PROVED |

Proof (as `BhagatCrashOneAxisClimbMono.climb_mono`): `T₁` is the latest first completion after `T`
of the correct robots.  From a completion on, a held snapshot was taken by a *Look* after it
(`TopFlush.looked_seen`), at a time `≥ T₀`, so it contains a point at height `h` (`hh`), strictly
North of the computing robot (`hlow`); the destination is then not lower (`rm_dest_up`) and so is
the stop on the segment to it.  The positions move along segments towards such targets
(`EState.pos_run`, `rm_seg_height`).  Imports: `TopFlush` (already in the closure of `#1195`).
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisReachMono

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- Heights along a segment whose end is not lower than its start lie between them. -/
theorem rm_seg_height {x y z : P} (h : z ∈ segment ℝ x y) (hxy : x 1 ≤ y 1) :
    x 1 ≤ z 1 ∧ z 1 ≤ y 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have : a = 1 - b := by linarith
  subst this
  constructor <;> nlinarith

/-- **Rule (a)**: with a seen point strictly North, the destination is not lower than the robot. -/
theorem rm_dest_up (b : Bool) (p : P) (S : Finset P) (hup : (upPts p S).Nonempty) :
    p 1 ≤ (bdestB b p S) 1 := by
  unfold bdestB
  simp only [hup, ↓reduceDIte]
  split
  · rw [bc_vec1]
    exact le_of_lt ((Finset.lt_inf'_iff _).2 fun x hx => (Finset.mem_filter.1 hx).2)
  · exact le_rfl

theorem reach_mono {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T₀ : ℕ) (h : ℝ)
    (hh : ∀ t ≥ T₀, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h)
    (T : ℕ) (hT : T₀ ≤ T)
    (hlow : ∀ t ≥ T, ∀ c, c ∉ d.crashed → r.posAt t c 1 < h) :
    ∃ T₁ ≥ T, ∀ t ≥ T₁, ∀ i, i ∉ d.crashed →
      r.posAt t i 1 ≤ r.posAt (t + 1) i 1 ∧
      ∀ y : P, (r.state t).phase i = .moving y → r.posAt t i 1 ≤ y 1 := by
  have hpos : ∀ t i, r.posAt (t + 1) i = r.posAt t i ∨ ∃ y : P, (r.state t).phase i = .moving y ∧
      (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y ∨ r.posAt (t + 1) i = y) := fun t i =>
    MobilityMatters.Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm axes alg)
      (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
      (r.state t) (r.adv t) (r.ev t) i
  have hstep : ∀ i, i ∉ d.crashed → ∀ c ≥ T, (r.state (c + 1)).phase i = .idle →
      ∀ t ≥ c + 1, (∀ y : P, (r.state t).phase i = .moving y → r.posAt t i 1 ≤ y 1) →
      ∀ y : P, (r.state (t + 1)).phase i = .moving y → r.posAt (t + 1) i 1 ≤ y 1 := by
    intro i hi c hcT hidle t ht hinv y hy
    rcases BhagatCrashOneAxisCapture.phase_moving_step r t i y hy with hm | ⟨hev, a, cf, hl⟩
    · have h0 := hinv y hm
      rcases hpos t i with he | ⟨y', hy', he | he⟩
      · rw [he]; exact h0
      · rw [hm] at hy'
        have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy'
        rw [← hyy] at he
        exact (rm_seg_height he h0).2
      · rw [hm] at hy'
        have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy'
        rw [he, ← hyy]
    · obtain ⟨bb, τ, hτ⟩ := hrule t i a cf hev hl
      rw [hτ] at hy
      have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy
      have hfix : r.posAt (t + 1) i = r.posAt t i := by
        rcases hpos t i with he | ⟨y', hy', -⟩
        · exact he
        · rw [hl] at hy'; cases hy'
      rw [← hyy, hfix]
      obtain ⟨s, hs1, -, hcf⟩ := BhagatCrashOneAxisTopFlush.looked_seen r i c hidle t ht a cf hl
      obtain ⟨j, hj⟩ := (hh s (by omega)).1
      have hup : (upPts (r.posAt t i) (Finset.univ.image fun l => ((cf l).1 : P))).Nonempty := by
        refine ⟨r.posAt s j, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
        · subst hcf
          exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
        · show r.posAt t i 1 < r.posAt s j 1
          rw [hj]
          exact hlow t (by omega) i hi
      exact (rm_seg_height (stopPoint_mem_segment _ _ _ _) (rm_dest_up bb _ _ hup)).1
  have hstart : ∀ i, ∃ c ≥ T, i ∉ d.crashed → ∀ t ≥ c, ∀ y : P,
      (r.state t).phase i = .moving y → r.posAt t i 1 ≤ y 1 := by
    intro i
    by_cases hi : i ∉ d.crashed
    · obtain ⟨t₁, ht₁, hc⟩ := hfair i hi T
      have hidle := BhagatCrashOneAxisCapture.idle_after_complete r t₁ i hc
      refine ⟨t₁ + 1, by omega, fun _ t ht => ?_⟩
      induction t, ht using Nat.le_induction with
      | base =>
        intro y hy
        rw [hidle] at hy
        cases hy
      | succ t ht ih => exact hstep i hi t₁ ht₁ hidle t ht ih
    · exact ⟨T, le_rfl, fun hn => absurd hn hi⟩
  choose c _hcT hc using hstart
  refine ⟨T ⊔ Finset.univ.sup c, le_sup_left, fun t ht i hi => ?_⟩
  have hct : c i ≤ t := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_trans le_sup_right ht)
  have hinv := hc i hi t hct
  refine ⟨?_, hinv⟩
  rcases hpos t i with he | ⟨y, hy, he | he⟩
  · rw [he]
  · exact (rm_seg_height he (hinv y hy)).1
  · rw [he]; exact hinv y hy

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisReachMono
