module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture

@[expose] public section

/-!
# `GatheringObstructed`: stale snapshots and moves of the correct robots are flushed

Hub task #1195 piece ([Bhagat2016Faulttolerant] §4.3, Theorem 3): once the positions have a single top
point `g` from `T` on, after every correct robot has completed a further cycle (twice), every held
snapshot of a correct robot and every target of a moving correct robot respect `g`.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.3, Theorem 3 (p. 60-61): after the top point `g` is fixed, the snapshots and moves of the correct robots taken before are flushed | `flush` | PROVED (over the abstract plane event runs whose *Compute* follows `bdestB`) |
| the destination of `GatheringObstructed` stays below `g` or is `g` | `bdest_good` | PROVED |
| the region `{y ∣ y 1 < g 1} ∪ {g}` is convex along segments | `good_seg` | PROVED |

Proof: a snapshot held after a completed cycle was taken by a *Look* after it (`looked_seen`); a
target held after a completed cycle was set by a *Compute* after it (`compute_before`), from such
a snapshot.  Two rounds of completions (fairness of the correct robots, finitely many robots) give
`T'`.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopFlush

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- A point **respects** the top point `g`: it is strictly below `g`'s line, or it is `g`. -/
def Good (g x : P) : Prop := x 1 ≤ g 1 ∧ (x 1 = g 1 → x = g)

/-- A point of a segment between two points that respect `g` respects `g`. -/
theorem good_seg {g p y z : P} (hp : Good g p) (hy : Good g y) (hz : z ∈ segment ℝ p y) :
    Good g z := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have h1 : (a • p + b • y) 1 = a * p 1 + b * y 1 := by
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum : a * g 1 + b * g 1 = g 1 := by rw [← add_mul, hab, one_mul]
  have hpa' := mul_le_mul_of_nonneg_left hp.1 ha
  have hyb' := mul_le_mul_of_nonneg_left hy.1 hb
  refine ⟨by rw [h1]; linarith, fun heq => ?_⟩
  rw [h1] at heq
  have hpa : a * (g 1 - p 1) = 0 := by
    nlinarith [mul_nonneg ha (sub_nonneg.2 hp.1), mul_nonneg hb (sub_nonneg.2 hy.1)]
  have hyb : b * (g 1 - y 1) = 0 := by
    nlinarith [mul_nonneg ha (sub_nonneg.2 hp.1), mul_nonneg hb (sub_nonneg.2 hy.1)]
  rcases mul_eq_zero.1 hpa with ha0 | hp0
  · have hb1 : b = 1 := by linarith
    have hz : a • p + b • y = y := by rw [ha0, hb1, zero_smul, one_smul, zero_add]
    rw [hz]
    exact hy.2 (by rw [ha0, hb1] at heq; linarith)
  rcases mul_eq_zero.1 hyb with hb0 | hy0
  · have ha1 : a = 1 := by linarith
    have hz : a • p + b • y = p := by rw [hb0, ha1, zero_smul, one_smul, add_zero]
    rw [hz]
    exact hp.2 (by rw [hb0, ha1] at heq; linarith)
  have hpg : p = g := hp.2 (by linarith)
  have hyg : y = g := hy.2 (by linarith)
  rw [hpg, hyg, ← add_smul, hab, one_smul]

/-- With a seen point strictly North, the destination is a seen point (or the own point). -/
theorem bdest_up_mem (b : Bool) (p : P) (S : Finset P) (h : (upPts p S).Nonempty) :
    bdestB b p S = p ∨ bdestB b p S ∈ S := by
  generalize hq : bdestB b p S = q
  rw [bdestB, dite_eq_left h] at hq
  try dsimp only at hq
  split at hq
  · next hL' =>
    right
    subst hq
    obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_inf' hL' (fun x : P => x 0)
    obtain ⟨y, hy, hye⟩ := Finset.exists_mem_eq_sup' hL' (fun x : P => x 0)
    rw [hxe, hye]
    have hxF := Finset.mem_filter.1 hx
    have hyF := Finset.mem_filter.1 hy
    have hxU : x ∈ upPts p S := hxF.1
    have hyU : y ∈ upPts p S := hyF.1
    rw [upPts, Finset.mem_filter] at hxU hyU
    split_ifs
    · convert hxU.1 using 1
      exact bc_ext (bc_vec0 _ _) (by rw [bc_vec1]; exact Eq.symm hxF.2)
    · convert hyU.1 using 1
      exact bc_ext (bc_vec0 _ _) (by rw [bc_vec1]; exact Eq.symm hyF.2)
  · left; exact hq.symm

/-- **The destination respects `g`** when the own point and every seen point do, and `g` is
seen. -/
theorem bdest_good (b : Bool) (g p : P) (S : Finset P) (hp : Good g p)
    (hS : ∀ x ∈ S, Good g x) (hg : g ∈ S) : Good g (bdestB b p S) := by
  by_cases h : (upPts p S).Nonempty
  · rcases bdest_up_mem b p S h with hm | hm
    · rw [hm]; exact hp
    · exact hS _ hm
  · have hgp : ¬ p 1 < g 1 := by
      intro hlt
      exact h ⟨g, by rw [upPts, Finset.mem_filter]; exact ⟨hg, hlt⟩⟩
    have hpg : p = g := hp.2 (le_antisymm hp.1 (not_lt.1 hgp))
    have hl : ¬ (linePts p S).Nonempty := by
      rintro ⟨x, hx⟩
      rw [linePts, Finset.mem_filter] at hx
      obtain ⟨hxS, hx1, hxp⟩ := hx
      apply hxp
      rw [(hS x hxS).2 (by rw [hx1, hpg]), hpg]
    rw [bdestB, dite_eq_right h, dite_eq_right hl]
    exact hp

open MobilityMatters.Assemble.PlaneEvents in
/-- A robot that holds a snapshot after an event held it before, or the event was its *Look*,
which stored the positions at that time. -/
theorem phase_looked_step {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (j : Fin k) (a : (PlaneAlgo.system axes alg).Adv)
    (cf : Fin k → (PlaneAlgo.system axes alg).Pos × (PlaneAlgo.system axes alg).Light)
    (h : (r.state (t + 1)).phase j = .looked a cf) :
    (r.state t).phase j = .looked a cf ∨
      (r.ev t = .look j ∧ (r.state t).phase j = .idle ∧ cf = (r.state t).seen) := by
  have h' : ((r.state t).run (PlaneAlgo.algorithm axes alg)
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg) (r.adv t) (r.ev t)).phase j
        = .looked a cf := h
  generalize r.state t = s at h' ⊢
  generalize r.ev t = e at h' ⊢
  generalize r.adv t = adv at h'
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl h'
  · simp only [EState.run] at h'
    split at h'
    · next hph =>
      dsimp only at h'
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at h'
        obtain ⟨-, hcf⟩ := MobilityMatters.Assemble.PlaneEvents.Phase.looked.inj h'
        exact Or.inr ⟨rfl, hph, hcf.symm⟩
      · rw [Function.update_of_ne hji] at h'
        exact Or.inl h'
    · exact Or.inl h'
  · simp only [EState.run] at h'
    split at h'
    · dsimp only at h'
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at h'
        cases h'
      · rw [Function.update_of_ne hji] at h'
        exact Or.inl h'
    · exact Or.inl h'
  · simp only [EState.run] at h'
    split at h'
    · split at h' <;> (try dsimp only at h') <;> exact Or.inl h'
    · exact Or.inl h'
  · simp only [EState.run] at h'
    split at h'
    · dsimp only at h'
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at h'
        cases h'
      · rw [Function.update_of_ne hji] at h'
        exact Or.inl h'
    · exact Or.inl h'

/-- A snapshot held at time `t`, after the robot waited at time `c + 1`, was taken at some time
`s` in between. -/
theorem looked_seen {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (j : Fin k) (c : ℕ)
    (hidle : (r.state (c + 1)).phase j = .idle) :
    ∀ t ≥ c + 1, ∀ a cf, (r.state t).phase j = .looked a cf →
      ∃ s, c + 1 ≤ s ∧ s < t ∧ cf = (r.state s).seen := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro a cf h
    rw [hidle] at h
    cases h
  | succ t ht ih =>
    intro a cf h
    rcases phase_looked_step r t j a cf h with hl | ⟨-, -, hcf⟩
    · obtain ⟨s, h1, h2, h3⟩ := ih a cf hl
      exact ⟨s, h1, by omega, h3⟩
    · exact ⟨t, ht, by omega, hcf⟩

theorem flush {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T : ℕ) (g : P)
    (hpos : ∀ t ≥ T, (∃ j, r.posAt t j = g) ∧
        ∀ j, r.posAt t j 1 ≤ g 1 ∧ (r.posAt t j 1 = g 1 → r.posAt t j = g)) :
    ∃ T' ≥ T, ∀ t ≥ T',
      (∀ j, j ∉ d.crashed → ∀ y : P, (r.state t).phase j = .moving y →
        y 1 ≤ g 1 ∧ (y 1 = g 1 → y = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ a cf, (r.state t).phase j = .looked a cf →
        (∃ l, (show P from (cf l).1) = g) ∧
          ∀ l, (show P from (cf l).1) 1 ≤ g 1 ∧ ((show P from (cf l).1) 1 = g 1 → (show P from (cf l).1) = g)) := by
  have hf : ∀ i, ∃ c, T ≤ c ∧ (i ∉ d.crashed → r.Completes c i) := by
    intro i
    by_cases hi : i ∉ d.crashed
    · obtain ⟨c, hc, hC⟩ := hfair i hi T
      exact ⟨c, hc, fun _ => hC⟩
    · exact ⟨T, le_rfl, fun h => absurd h hi⟩
  choose f hfT hfC using hf
  have hfT1 : ∀ i, f i < Finset.univ.sup f + 1 + T := fun i => by
    have := Finset.le_sup (f := f) (Finset.mem_univ i)
    omega
  set T1 := Finset.univ.sup f + 1 + T with hT1
  have hA : ∀ j, j ∉ d.crashed → ∀ t ≥ T1, ∀ a cf, (r.state t).phase j = .looked a cf →
      ∃ s ≥ T, cf = (r.state s).seen := by
    intro j hj t ht a cf hph
    have hidle := BhagatCrashOneAxisCapture.idle_after_complete r (f j) j (hfC j hj)
    obtain ⟨s, hs1, -, hs3⟩ := looked_seen r j (f j) hidle t (by have := hfT1 j; omega) a cf hph
    exact ⟨s, by have := hfT j; omega, hs3⟩
  have hf2 : ∀ i, ∃ c, T1 ≤ c ∧ (i ∉ d.crashed → r.Completes c i) := by
    intro i
    by_cases hi : i ∉ d.crashed
    · obtain ⟨c, hc, hC⟩ := hfair i hi T1
      exact ⟨c, hc, fun _ => hC⟩
    · exact ⟨T1, le_rfl, fun h => absurd h hi⟩
  choose f2 hf2T hf2C using hf2
  have hf2T' : ∀ i, f2 i < Finset.univ.sup f2 + 1 + T1 := fun i => by
    have := Finset.le_sup (f := f2) (Finset.mem_univ i)
    omega
  refine ⟨Finset.univ.sup f2 + 1 + T1, by omega, ?_⟩
  intro t ht
  refine ⟨?_, ?_⟩
  · intro j hj y hy
    obtain ⟨s, hs1, -, hev, ⟨a, cf, hl⟩, hmv⟩ :=
      BhagatCrashOneAxisCapture.compute_before r j (f2 j)
        (BhagatCrashOneAxisCapture.idle_after_complete r (f2 j) j (hf2C j hj)) t
        (by have := hf2T' j; omega) y hy
    have hsT1 : T1 ≤ s := by have := hf2T j; omega
    obtain ⟨b, τ, hτ⟩ := hrule s j a cf hev hl
    rw [hτ] at hmv
    have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hmv
    obtain ⟨s', hs', hcf⟩ := hA j hj s hsT1 a cf hl
    have hp : Good g (r.posAt s j) := (hpos s (by omega)).2 j
    show Good g y
    rw [← hyy]
    refine good_seg hp (bdest_good b g _ _ hp ?_ ?_) (stopPoint_mem_segment _ _ τ 1)
    · intro x hx
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      subst hcf
      exact (hpos s' hs').2 l
    · obtain ⟨l0, hl0⟩ := (hpos s' hs').1
      subst hcf
      exact Finset.mem_image.2 ⟨l0, Finset.mem_univ _, hl0⟩
  · intro j hj a cf hph
    obtain ⟨s, hs, hcf⟩ := hA j hj t (by omega) a cf hph
    subst hcf
    exact ⟨(hpos s hs).1, (hpos s hs).2⟩

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopFlush
