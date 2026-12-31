module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture

@[expose] public section

/-!
# `GatheringObstructed`: under a fixed single top point, heights of correct robots never decrease

Hub task #1169 (part of #1164, #772), piece of the climb (#1196): [Bhagat2016Faulttolerant] §4.3,
Theorem 3 p.60-61 ("If a robot reaches T, it finds itself on the topmost position and it stops
moving further"; the other robots move to points of the lowest occupied line above them).
Hypotheses as in `BhagatCrashOneAxisClimb.climb`.

Conclusion `climb_mono`: from some time `T₁ ≥ T` on (once every correct robot has computed after
`T`), for every correct robot: its height never decreases, a robot at `g` stays at `g`, and the
target of a move in progress is not lower than the robot (and is `g` when the robot is at `g`).

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] Algorithm GatheringObstructed p.58-59: the destination of a robot below the single top point is a seen point of the lowest line above it; the top robot stays | `cm_dest` | PROVED |
| [Bhagat2016Faulttolerant] Theorem 3 p.60-61 (monotone climb, the top point is absorbing), task #1218 | `climb_mono` | PROVED (over the ASYNC event runs, under the hypotheses `hrule`/`hfair`/`htop` of `BhagatCrashOneAxisClimb.climb`) |

Proof: `T₁` is the latest first completion after `T` of the correct robots (`Finset.sup`); from
its completion on, the invariant "a target in progress is not lower than the robot" holds
(`cm_dest`, `stopPoint_mem_segment`, `cm_seg_height`); the three conclusions follow from
`EState.pos_run` and the second part of `htop`.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbMono

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- Heights along a segment whose end is not lower than its start lie between them. -/
theorem cm_seg_height {x y z : P} (h : z ∈ segment ℝ x y) (hxy : x 1 ≤ y 1) :
    x 1 ≤ z 1 ∧ z 1 ≤ y 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have : a = 1 - b := by linarith
  subst this
  constructor <;> nlinarith

/-- **The destination under a single top point** `g` of the snapshot: it is not lower than the
robot, and it is `g` when the robot is at `g`. -/
theorem cm_dest (b : Bool) (p g : P) (S : Finset P) (hgS : g ∈ S)
    (hS : ∀ x ∈ S, x 1 ≤ g 1 ∧ (x 1 = g 1 → x = g)) (hp : p 1 ≤ g 1 ∧ (p 1 = g 1 → p = g)) :
    p 1 ≤ (bdestB b p S) 1 ∧ (p = g → bdestB b p S = g) := by
  by_cases hpg : p = g
  · subst hpg
    have hup : ¬ (upPts p S).Nonempty := by
      rintro ⟨x, hx⟩
      rw [upPts, Finset.mem_filter] at hx
      linarith [(hS x hx.1).1, hx.2]
    have hline : ¬ (linePts p S).Nonempty := by
      rintro ⟨x, hx⟩
      rw [linePts, Finset.mem_filter] at hx
      exact hx.2.2 ((hS x hx.1).2 hx.2.1)
    have h : bdestB b p S = p := by
      unfold bdestB
      simp only [hup, hline, ↓reduceDIte]
    exact ⟨by rw [h], fun _ => h⟩
  · have hlt : p 1 < g 1 := lt_of_le_of_ne hp.1 (fun h => hpg (hp.2 h))
    have hup : (upPts p S).Nonempty := ⟨g, Finset.mem_filter.2 ⟨hgS, hlt⟩⟩
    refine ⟨?_, fun h => absurd h hpg⟩
    unfold bdestB
    simp only [hup, ↓reduceDIte]
    split
    · rw [bc_vec1]
      exact le_of_lt ((Finset.lt_inf'_iff _).2 fun x hx => (Finset.mem_filter.1 hx).2)
    · exact le_rfl

theorem climb_mono {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T : ℕ) (g : P)
    (htop : ∀ t ≥ T,
      ((∃ j, r.posAt t j = g) ∧
        ∀ j, r.posAt t j 1 ≤ g 1 ∧ (r.posAt t j 1 = g 1 → r.posAt t j = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ y : P, (r.state t).phase j = .moving y →
        y 1 ≤ g 1 ∧ (y 1 = g 1 → y = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ a cf, (r.state t).phase j = .looked a cf →
        (∃ l, (show P from (cf l).1) = g) ∧
          ∀ l, (show P from (cf l).1) 1 ≤ g 1 ∧ ((show P from (cf l).1) 1 = g 1 → (show P from (cf l).1) = g))) :
    ∃ T₁ ≥ T, ∀ t ≥ T₁, ∀ i, i ∉ d.crashed →
      r.posAt t i 1 ≤ r.posAt (t + 1) i 1 ∧
      (r.posAt t i = g → r.posAt (t + 1) i = g) ∧
      (∀ y : P, (r.state t).phase i = .moving y →
        r.posAt t i 1 ≤ y 1 ∧ (r.posAt t i = g → y = g)) := by
  have hpos : ∀ t i, r.posAt (t + 1) i = r.posAt t i ∨ ∃ y : P, (r.state t).phase i = .moving y ∧
      (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y ∨ r.posAt (t + 1) i = y) := fun t i =>
    MobilityMatters.Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm axes alg)
      (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
      (r.state t) (r.adv t) (r.ev t) i
  have hstep : ∀ i, i ∉ d.crashed → ∀ t ≥ T,
      (∀ y : P, (r.state t).phase i = .moving y → r.posAt t i 1 ≤ y 1) →
      ∀ y : P, (r.state (t + 1)).phase i = .moving y → r.posAt (t + 1) i 1 ≤ y 1 := by
    intro i hi t ht hinv y hy
    rcases BhagatCrashOneAxisCapture.phase_moving_step r t i y hy with hm | ⟨hev, a, cf, hl⟩
    · have h0 := hinv y hm
      rcases hpos t i with h | ⟨y', hy', h | h⟩
      · rw [h]; exact h0
      · rw [hm] at hy'
        have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy'
        rw [← hyy] at h
        exact (cm_seg_height h h0).2
      · rw [hm] at hy'
        have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy'
        rw [h, ← hyy]
    · obtain ⟨bb, τ, hτ⟩ := hrule t i a cf hev hl
      rw [hτ] at hy
      have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy
      have hfix : r.posAt (t + 1) i = r.posAt t i := by
        rcases hpos t i with h | ⟨y', hy', -⟩
        · exact h
        · rw [hl] at hy'; cases hy'
      rw [← hyy, hfix]
      obtain ⟨hg, hS⟩ := (htop t ht).2.2 i hi a cf hl
      have hD := (cm_dest bb (r.posAt t i) g (Finset.univ.image fun j => ((cf j).1 : P))
        (by
          obtain ⟨l, hl'⟩ := hg
          exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl'⟩)
        (by
          intro x hx
          obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
          exact hS l)
        ((htop t ht).1.2 i)).1
      exact (cm_seg_height (stopPoint_mem_segment _ _ _ _) hD).1
  have hstart : ∀ i, ∃ c ≥ T, i ∉ d.crashed → ∀ t ≥ c, ∀ y : P,
      (r.state t).phase i = .moving y → r.posAt t i 1 ≤ y 1 := by
    intro i
    by_cases hi : i ∉ d.crashed
    · obtain ⟨t₁, ht₁, hc⟩ := hfair i hi T
      refine ⟨t₁ + 1, by omega, fun _ t ht => ?_⟩
      induction t, ht using Nat.le_induction with
      | base =>
        intro y hy
        rw [BhagatCrashOneAxisCapture.idle_after_complete r t₁ i hc] at hy
        cases hy
      | succ t ht ih => exact hstep i hi t (by omega) ih
    · exact ⟨T, le_rfl, fun h => absurd h hi⟩
  choose c _hcT hc using hstart
  refine ⟨T ⊔ Finset.univ.sup c, le_sup_left, fun t ht i hi => ?_⟩
  have hct : c i ≤ t := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_trans le_sup_right ht)
  have htT : T ≤ t := le_trans le_sup_left ht
  have hinv := hc i hi t hct
  have hmove : ∀ y : P, (r.state t).phase i = .moving y → r.posAt t i = g → y = g := by
    intro y hy hpg
    have h1 := hinv y hy
    obtain ⟨h2, h3⟩ := (htop t htT).2.1 i hi y hy
    rw [hpg] at h1
    exact h3 (le_antisymm h2 h1)
  refine ⟨?_, ?_, fun y hy => ⟨hinv y hy, hmove y hy⟩⟩
  · rcases hpos t i with h | ⟨y, hy, h | h⟩
    · rw [h]
    · exact (cm_seg_height h (hinv y hy)).1
    · rw [h]; exact hinv y hy
  · intro hpg
    rcases hpos t i with h | ⟨y, hy, h | h⟩
    · rw [h, hpg]
    · have hyg := hmove y hy hpg
      rw [hpg, hyg, segment_same] at h
      exact Set.mem_singleton_iff.1 h
    · rw [h]; exact hmove y hy hpg

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbMono
