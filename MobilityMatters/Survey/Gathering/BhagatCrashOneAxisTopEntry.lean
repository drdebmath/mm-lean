module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHold

@[expose] public section

/-!
# `GatheringObstructed`: a correct robot enters the top line at a corner of an earlier top line

Hub task #1222 piece ([Bhagat2016Faulttolerant] §4.3, Lemma 6 and Theorem 3): from some time on, a correct robot that rises to height `h` arrives at a point that was occupied, and was a corner (least or greatest `x`) of the robots at height `h`, at some time `s ≥ T`.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.3, step of Lemma 6 / Theorem 3 | `entry_corner` | PROVED |

Proof: take `T'` after every correct robot has completed a cycle after `T`.  A correct robot `c`
that rises to height `h` at time `t ≥ T'` moves along the segment from its *Compute* position `q`
to its target `y`, set from a snapshot taken at a *Look* time `s ≥ T` (`entry_move_seg`,
`entry_look_before`).  Its rise forces `y` at height `≥ h` and `q` strictly below `h`, so some seen
point is strictly North: rule (a) sends it to a corner `m` of the lowest line above, a position at
`s` of height `≤ h`.  The target lies on `[q, m]`, so `m` is at height `h`, the target is `m` and
the new position is `m` (`entry_seg_top`).
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopEntry

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- The coordinates of a point of a segment. -/
theorem entry_seg_coord {u v a : P} (h : a ∈ segment ℝ u v) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ i, a i = u i + θ * (v i - u i) := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := h
  refine ⟨β, hβ, by linarith, fun i => ?_⟩
  have hα' : α = 1 - β := by linarith
  subst hα'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A point of a rising segment at the height of its upper end is that end. -/
theorem entry_seg_top {u v a : P} (h : a ∈ segment ℝ u v) (huv : u 1 < v 1) (ha : v 1 ≤ a 1) :
    a = v := by
  obtain ⟨θ, h0, h1, hc⟩ := entry_seg_coord h
  have hθ : θ = 1 := by
    have := hc 1
    nlinarith
  subst hθ
  exact bc_ext (by rw [hc 0]; ring) (by rw [hc 1]; ring)

/-- **Rule (a)**: with a seen point strictly North, the destination is a seen point `m` strictly
North, on the lowest line above, and a corner (least or greatest `x`) of the seen points of its
line. -/
theorem entry_bdest_up (b : Bool) (p : P) (S : Finset P) (hU : (upPts p S).Nonempty) :
    ∃ m ∈ S, p 1 < m 1 ∧ bdestB b p S = m ∧ (∀ x ∈ S, p 1 < x 1 → m 1 ≤ x 1) ∧
      ((∀ x ∈ S, x 1 = m 1 → m 0 ≤ x 0) ∨ (∀ x ∈ S, x 1 = m 1 → x 0 ≤ m 0)) := by
  classical
  have hLn : ((upPts p S).filter
      (fun x => x 1 = (upPts p S).inf' hU (fun x => x 1))).Nonempty := by
    obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hU (fun x => x 1)
    exact Finset.filter_nonempty_iff.2 ⟨i, hi, hfi.symm⟩
  obtain ⟨m, hm, hmx⟩ := Finset.exists_mem_eq_inf' hLn (fun x => x 0)
  obtain ⟨M, hM, hMx⟩ := Finset.exists_mem_eq_sup' hLn (fun x => x 0)
  have hmem : ∀ x, x ∈ (upPts p S).filter
      (fun x => x 1 = (upPts p S).inf' hU (fun x => x 1)) ↔
      (x ∈ S ∧ p 1 < x 1) ∧ x 1 = (upPts p S).inf' hU (fun x => x 1) := by
    intro x
    simp only [upPts, Finset.mem_filter]
  have hlow : ∀ x ∈ S, p 1 < x 1 → (upPts p S).inf' hU (fun x => x 1) ≤ x 1 := by
    intro x hx hpx
    exact Finset.inf'_le (fun x : P => x 1) (by simp only [upPts, Finset.mem_filter]; exact ⟨hx, hpx⟩)
  have hinL : ∀ x ∈ S, x 1 = (upPts p S).inf' hU (fun x => x 1) →
      x ∈ (upPts p S).filter (fun x => x 1 = (upPts p S).inf' hU (fun x => x 1)) := by
    intro x hx hx1
    rw [hmem]
    refine ⟨⟨hx, ?_⟩, hx1⟩
    obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hU (fun x => x 1)
    rw [hx1, hfi]
    simp only [upPts, Finset.mem_filter] at hi
    exact hi.2
  rw [hmem] at hm hM
  unfold bdestB
  rw [dite_eq_left hU]
  dsimp only
  rw [dite_eq_left hLn]
  split_ifs
  · refine ⟨m, hm.1.1, hm.1.2, ?_, fun x hx hpx => hm.2 ▸ hlow x hx hpx, Or.inl ?_⟩
    · exact bc_ext (by rw [bc_vec0, hmx]) (by rw [bc_vec1, hm.2])
    · intro x hx hx1
      rw [hm.2] at hx1
      rw [← hmx]
      exact Finset.inf'_le (fun x : P => x 0) (hinL x hx hx1)
  · refine ⟨M, hM.1.1, hM.1.2, ?_, fun x hx hpx => hM.2 ▸ hlow x hx hpx, Or.inr ?_⟩
    · exact bc_ext (by rw [bc_vec0, hMx]) (by rw [bc_vec1, hM.2])
    · intro x hx hx1
      rw [hM.2] at hx1
      rw [← hMx]
      exact Finset.le_sup' (fun x : P => x 0) (hinL x hx hx1)

open MobilityMatters.Assemble.PlaneEvents in
/-- A snapshot held after the robot waited at time `t₁ + 1` was taken at some time `s` in
between: it is the configuration at `s`. -/
theorem entry_look_before {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (c : Fin k) (t₁ : ℕ)
    (hidle : (r.state (t₁ + 1)).phase c = .idle) :
    ∀ u ≥ t₁ + 1, ∀ a cf, (r.state u).phase c = .looked a cf →
      ∃ s, t₁ + 1 ≤ s ∧ s < u ∧ cf = (r.state s).seen := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    intro a cf h
    rw [hidle] at h
    cases h
  | succ u hu ih =>
    intro a cf h
    have h' : ((r.state u).run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) (r.adv u)
        (r.ev u)).phase c = .looked a cf := h
    rcases EState.phase_run (alg := PlaneAlgo.algorithm axes alg) (paths := planePaths axes alg)
        (r.state u) (r.adv u) (r.ev u) c with h1 | h1 | h1 | ⟨a', cf', -, h1⟩
    · rw [h1] at h'
      obtain ⟨s, hs1, hs2, hs3⟩ := ih a cf h'
      exact ⟨s, hs1, by omega, hs3⟩
    · rw [h1] at h'
      cases h'
    · rw [h1] at h'
      simp only [Phase.looked.injEq] at h'
      exact ⟨u, hu, by omega, h'.2.symm⟩
    · rw [h1] at h'
      cases h'

open MobilityMatters.Assemble.PlaneEvents in
/-- A target held after the robot waited at time `t₁ + 1` was set by a *Compute* at some time
`tc` in between, and the robot is on the segment from its position at `tc` to the target. -/
theorem entry_move_seg {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (c : Fin k) (t₁ : ℕ)
    (hidle : (r.state (t₁ + 1)).phase c = .idle) :
    ∀ t ≥ t₁ + 1, ∀ y : P, (r.state t).phase c = .moving y →
      ∃ tc, t₁ + 1 ≤ tc ∧ tc < t ∧ r.ev tc = .compute c ∧
        (∃ a cf, (r.state tc).phase c = .looked a cf) ∧
        (r.state (tc + 1)).phase c = .moving y ∧
        r.posAt t c ∈ segment ℝ (r.posAt tc c) y := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro y hy
    rw [hidle] at hy
    cases hy
  | succ t ht ih =>
    intro y hy
    rcases BhagatCrashOneAxisCapture.phase_moving_step r t c y hy with hm | ⟨hev, a, cf, hl⟩
    · obtain ⟨tc, h1, h2, h3, h4, h5, hseg⟩ := ih y hm
      refine ⟨tc, h1, by omega, h3, h4, h5, ?_⟩
      rcases EState.pos_run (alg := PlaneAlgo.algorithm axes alg) (paths := planePaths axes alg)
          (r.state t) (r.adv t) (r.ev t) c with hp | ⟨y', hy', hon | heq⟩
      · have hp' : r.posAt (t + 1) c = r.posAt t c := hp
        rw [hp']
        exact hseg
      · rw [hm] at hy'
        have hyy : y = y' := Phase.moving.inj hy'
        subst hyy
        have hon' : r.posAt (t + 1) c ∈ segment ℝ (r.posAt t c) y := hon
        exact (convex_segment (r.posAt tc c) y).segment_subset hseg
          (right_mem_segment ℝ _ y) hon'
      · rw [hm] at hy'
        have hyy : y = y' := Phase.moving.inj hy'
        subst hyy
        have heq' : r.posAt (t + 1) c = y := heq
        rw [heq']
        exact right_mem_segment ℝ _ y
    · refine ⟨t, ht, by omega, hev, ⟨a, cf, hl⟩, hy, ?_⟩
      have hp : r.posAt (t + 1) c = r.posAt t c :=
        BhagatCrashOneAxisTopHold.hold_still r t c (fun y' hy' => by rw [hl] at hy'; cases hy')
      rw [hp]
      exact left_mem_segment ℝ _ y

theorem entry_corner {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T₀ : ℕ) (h : ℝ)
    (hh : ∀ t ≥ T₀, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h)
    (T : ℕ) (hT : T₀ ≤ T) :
    ∃ T' ≥ T, ∀ t ≥ T', ∀ c, c ∉ d.crashed → r.posAt t c 1 < h → r.posAt (t + 1) c 1 = h →
      ∃ s, T ≤ s ∧ s ≤ t ∧ (∃ j, r.posAt s j = r.posAt (t + 1) c) ∧
        ((∀ j, r.posAt s j 1 = h → r.posAt (t + 1) c 0 ≤ r.posAt s j 0) ∨
          (∀ j, r.posAt s j 1 = h → r.posAt s j 0 ≤ r.posAt (t + 1) c 0)) := by
  have hch : ∀ c : Fin k, ∃ t₁ : ℕ, c ∉ d.crashed → T ≤ t₁ ∧ r.Completes t₁ c := by
    intro c
    by_cases hc : c ∈ d.crashed
    · exact ⟨0, fun h' => absurd hc h'⟩
    · obtain ⟨t₁, h1, h2⟩ := hfair c hc T
      exact ⟨t₁, fun _ => ⟨h1, h2⟩⟩
  choose f hf using hch
  refine ⟨T + Finset.univ.sup (fun c => f c + 1), by omega, ?_⟩
  intro t ht c hc hlt hz
  obtain ⟨hT1, hcomp⟩ := hf c hc
  have hle : f c + 1 ≤ t :=
    le_trans (Finset.le_sup (f := fun c => f c + 1) (Finset.mem_univ c)) (by omega)
  have hidle := BhagatCrashOneAxisCapture.idle_after_complete r (f c) c hcomp
  rcases MobilityMatters.Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm axes alg)
      (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
      (r.state t) (r.adv t) (r.ev t) c with hp | ⟨y, hy, hzy⟩
  · have hp' : r.posAt (t + 1) c = r.posAt t c := hp
    rw [hp'] at hz
    linarith
  change P at y
  have hzy' : r.posAt (t + 1) c ∈ segment ℝ (r.posAt t c) y ∨ r.posAt (t + 1) c = y := hzy
  obtain ⟨tc, h1, h2, h3, ⟨a, cf, hl⟩, h5, hwseg⟩ := entry_move_seg r c (f c) hidle t hle y hy
  obtain ⟨s, hs1, hs2, hcf⟩ := entry_look_before r c (f c) hidle tc h1 a cf hl
  obtain ⟨b, τ, hb⟩ := hrule tc c a cf h3 hl
  rw [h5] at hb
  have hy' := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hb
  have hcfj : ∀ j, ((cf j).1 : P) = r.posAt s j := by
    intro j
    subst hcf
    rfl
  have hyD : y ∈ segment ℝ (r.posAt tc c)
      (bdestB b (r.posAt tc c) (Finset.univ.image fun j => ((cf j).1 : P))) := by
    rw [hy']
    exact stopPoint_mem_segment _ _ _ _
  -- the target is at height at least `h`
  have hy1 : h ≤ y 1 := by
    rcases hzy' with hzs | hzs
    · obtain ⟨θ, h0, h1', hc'⟩ := entry_seg_coord hzs
      have := hc' 1
      by_contra hcon
      push Not at hcon
      rcases le_total (y 1) (r.posAt t c 1) with hyw | hyw
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 hyw)]
      · nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 hyw)]
    · rw [← hzs, hz]
  -- the robot computed strictly below `h`
  have hq1 : r.posAt tc c 1 < h := by
    obtain ⟨θ, h0, h1', hc'⟩ := entry_seg_coord hwseg
    have := hc' 1
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hy1), mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 hcon)]
  have hsT : T₀ ≤ s := by omega
  obtain ⟨⟨j₀, hj₀⟩, hle_h⟩ := hh s hsT
  have hmemS : ∀ j, r.posAt s j ∈ ((Finset.univ.image fun j => ((cf j).1 : P)) : Finset P) :=
    fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ j, hcfj j⟩
  have hU : (upPts (r.posAt tc c) (Finset.univ.image fun j => ((cf j).1 : P))).Nonempty :=
    ⟨r.posAt s j₀, by
      simp only [upPts, Finset.mem_filter]
      exact ⟨hmemS j₀, by rw [hj₀]; exact hq1⟩⟩
  obtain ⟨m, hmS, hm1, hDm, -, hcorner⟩ := entry_bdest_up b _ _ hU
  rw [hDm] at hyD
  obtain ⟨jm, -, hjm⟩ := Finset.mem_image.1 hmS
  rw [hcfj] at hjm
  have hmh : m 1 ≤ h := by rw [← hjm]; exact hle_h jm
  have hym : y = m := entry_seg_top hyD hm1 (by linarith)
  have hmh' : m 1 = h := by
    obtain ⟨θ, h0, h1', hc'⟩ := entry_seg_coord hyD
    have := hc' 1
    rw [hym] at hy1
    linarith
  have hzm : r.posAt (t + 1) c = m := by
    rcases hzy' with hzs | hzs
    · rw [← hym]
      exact entry_seg_top hzs (by rw [hym, hmh']; exact hlt) (by rw [hz, hym, hmh'])
    · rw [hzs, hym]
  refine ⟨s, by omega, by omega, ⟨jm, by rw [hjm, hzm]⟩, ?_⟩
  rw [hzm]
  rcases hcorner with hc' | hc'
  · left
    intro j hj
    exact hc' _ (hmemS j) (by rw [hj, hmh'])
  · right
    intro j hj
    exact hc' _ (hmemS j) (by rw [hj, hmh'])

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopEntry
