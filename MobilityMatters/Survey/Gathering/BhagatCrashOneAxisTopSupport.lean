module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopEntry
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopRevisit

@[expose] public section

/-!
# `GatheringObstructed`: the points at maximal height lie in a finite set

Hub task #1222 piece ([Bhagat2016Faulttolerant] §4.3, Lemma 6 and Theorem 3): from some time on, every robot at height `h` stands at a point of one finite set `A`.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.3, step of Lemma 6 / Theorem 3 | `top_support` | PROVED |

Proof: take `T` after the crash times, after a completed cycle of every correct robot after `T₀`,
and after the time `T'` of `BhagatCrashOneAxisTopEntry.entry_corner` (from `T₀`); `A` is the set
of all positions at the times `≤ T`.  By strong induction on `t`, a robot at height `h` at `t + 1 > T`
stands at a point of height `h` at an earlier time: a crashed robot is frozen; a correct robot
rising from below arrives at a position of some robot at a time `s ≤ t` (`entry_corner`); a
correct robot already at height `h` does not move, since its target `y` (at height `≤ h`,
`hold_target_le`) was computed at `q`: below `h`, the point at height `h` of `[q, y]` is `y`
(`tr_seg_top`); at height `h`, nothing is seen North (the snapshot is from a time `≥ T₀`) and the
destination is `q` or off the line of `q` (`tr_bdest_flat`, `tr_seg_flat`).
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopSupport

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

theorem top_support {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T₀ : ℕ) (h : ℝ)
    (hh : ∀ t ≥ T₀, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h) :
    ∃ (A : Finset P) (T : ℕ), ∀ t ≥ T, ∀ j, r.posAt t j 1 = h → r.posAt t j ∈ A := by
  classical
  obtain ⟨T', hT'0, hent⟩ :=
    BhagatCrashOneAxisTopEntry.entry_corner r d hrule hfair T₀ h hh T₀ le_rfl
  have hch : ∀ c : Fin k, ∃ t₁ : ℕ, (c ∉ d.crashed → T₀ ≤ t₁ ∧ r.Completes t₁ c) ∧
      (c ∈ d.crashed → d.crashAt c ≤ t₁) := by
    intro c
    by_cases hc : c ∈ d.crashed
    · exact ⟨d.crashAt c, fun h' => absurd hc h', fun _ => le_rfl⟩
    · obtain ⟨t₁, h1, h2⟩ := hfair c hc T₀
      exact ⟨t₁, fun _ => ⟨h1, h2⟩, fun h' => absurd h' hc⟩
  choose f hf using hch
  let TT := T' + Finset.univ.sup (fun c => f c + 1)
  let A : Finset P := (Finset.range (TT + 1)).biUnion (fun s => Finset.univ.image (r.posAt s))
  have hA : ∀ s ≤ TT, ∀ j, r.posAt s j ∈ A := by
    intro s hs j
    exact Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 (by omega),
      Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩⟩
  have key : ∀ n, ∀ j, r.posAt n j 1 = h → r.posAt n j ∈ A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro j hj
    by_cases hnT : n ≤ TT
    · exact hA n hnT j
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    have hfle : f j + 1 ≤ t :=
      le_trans (Finset.le_sup (f := fun c => f c + 1) (Finset.mem_univ j)) (by omega)
    have hT0t : T₀ ≤ t := by omega
    by_cases hc : j ∈ d.crashed
    · have hcr := (hf j).2 hc
      rw [BhagatCrashOneAxisTopHold.hold_frozen r t j (d.frozen j hc t (by omega))] at hj ⊢
      exact ih t (by omega) j hj
    obtain ⟨hT1, hcomp⟩ := (hf j).1 hc
    have hidle := BhagatCrashOneAxisCapture.idle_after_complete r (f j) j hcomp
    rcases lt_or_eq_of_le ((hh t hT0t).2 j) with hlt | heq
    · obtain ⟨s, hs1, hs2, ⟨i, hi⟩, -⟩ := hent t (by omega) j hc hlt hj
      rw [← hi]
      exact ih s (by omega) i (by rw [hi]; exact hj)
    · suffices hstay : r.posAt (t + 1) j = r.posAt t j by
        rw [hstay] at hj ⊢
        exact ih t (by omega) j hj
      rcases MobilityMatters.Assemble.PlaneEvents.EState.pos_run
          (alg := PlaneAlgo.algorithm axes alg)
          (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
          (r.state t) (r.adv t) (r.ev t) j with hp | ⟨y, hy, hzy⟩
      · exact hp
      change P at y
      have hzy' : r.posAt (t + 1) j ∈ segment ℝ (r.posAt t j) y ∨ r.posAt (t + 1) j = y := hzy
      obtain ⟨u, hu1, hu2, hu3, ⟨a, cf, hl⟩, hu5, hseg⟩ :=
        BhagatCrashOneAxisTopRevisit.tr_moving_origin r j (f j + 1) hidle t hfle y hy
      have hz : r.posAt (t + 1) j ∈ segment ℝ (r.posAt u j) y := by
        rcases hzy' with hzs | hzs
        · exact (convex_segment _ _).segment_subset hseg (right_mem_segment ℝ _ y) hzs
        · rw [hzs]
          exact right_mem_segment ℝ _ y
      have hy1 : y 1 ≤ h :=
        BhagatCrashOneAxisTopHold.hold_target_le r j (hfair j hc) T₀ h hh t hT0t y hy
      have hq1 : r.posAt u j 1 ≤ h := (hh u (by omega)).2 j
      rcases lt_or_eq_of_le hq1 with hqlt | hqeq
      · rw [BhagatCrashOneAxisTopRevisit.tr_seg_top hz hj hqlt hy1,
          BhagatCrashOneAxisTopRevisit.tr_seg_top hseg heq hqlt hy1]
      · obtain ⟨s, hs1, hs2, hcf⟩ :=
          BhagatCrashOneAxisTopEntry.entry_look_before r j (f j) hidle u hu1 a cf hl
        obtain ⟨b, τ, hb⟩ := hrule u j a cf hu3 hl
        rw [hu5] at hb
        have hy' := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hb
        have hcfj : ∀ i, ((cf i).1 : P) = r.posAt s i := by
          intro i
          subst hcf
          rfl
        have hn : ¬ (upPts (r.posAt u j)
            (Finset.univ.image fun i => ((cf i).1 : P))).Nonempty := by
          rintro ⟨x, hx⟩
          obtain ⟨hxS, hxlt⟩ := Finset.mem_filter.1 hx
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxS
          rw [hcfj i, hqeq] at hxlt
          linarith [(hh s (by omega)).2 i]
        have hyD : y ∈ segment ℝ (r.posAt u j)
            (bdestB b (r.posAt u j) (Finset.univ.image fun i => ((cf i).1 : P))) := by
          rw [hy']
          exact stopPoint_mem_segment _ _ _ _
        have hflat : ∀ x ∈ segment ℝ (r.posAt u j) y, x 1 = h → x = r.posAt u j := by
          intro x hx hx1
          have hxD := (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hyD hx
          rcases BhagatCrashOneAxisTopRevisit.tr_bdest_flat b (r.posAt u j) _ hn with hD | hD
          · rw [hD, segment_same] at hxD
            exact hxD
          · exact BhagatCrashOneAxisTopRevisit.tr_seg_flat hxD (by rw [hx1, hqeq]) hD
        rw [hflat _ hz hj, hflat _ hseg heq]
  exact ⟨A, TT, fun t _ j hj => key t j hj⟩

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopSupport
