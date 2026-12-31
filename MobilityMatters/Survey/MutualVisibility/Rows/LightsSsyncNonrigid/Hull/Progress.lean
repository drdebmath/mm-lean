module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Step
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Invariant
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.ViewExt
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Eligible

@[expose] public section

/-!
# hullProg (hub task #1844, stage 2, piece of #1931): a frozen configuration has every robot extreme

Status: PROVED (hub task #1934) from the proved pieces `Step.step_stmt`, `Invariant.round_inv`,
`ViewExt.view_ext` and `Eligible.eligible`. New program (#1844), no paper attribution and no row
credit (coordinator ruling 28 Nov 2026).

**Proof.** From round `T` on the points are frozen at `c := pos e T`. A robot activated at a round
`t ≥ T` stays, so its permitted output `(l, D)` has `D = c i` (`θ > 0`); hence its view has no
boundary witness (`allowed_bdry_ne`), its new colour is `Ext` iff it is extreme in its view
(`allowed_stay`), i.e. in the hull (`view_ext`), and it has no target when it is not extreme (a
target is a foot `≠ c i`). By SSYNC fairness every robot is activated at some round `≥ T`, so no
robot has a boundary witness, and after a round `T1` by which every robot was activated, the colours
are fixed: `Ext` exactly on the extreme robots (an `Ext` robot is extreme by the invariant; an
extreme `Ext` robot stays `Ext`). If some robot were not extreme, `Eligible.eligible` gives a robot
`i`, not extreme, with a target in its view at `T1`; at its next activation the view is the same,
and `i` would have no target: contradiction.

| source | Lean name | status |
|---|---|---|
| a frozen configuration has every robot extreme (new program, #1844) | `progress` | PROVED |
| a staying output of the rules | `allowed_stay` | PROVED |
| the seen points do not depend on the colours | `pts_gview_eq` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Progress

open MobilityMatters MobilityMatters.Plane MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- Two colours of `Fin 2` that are `Ext` together are equal. -/
theorem fin2_eq_of_iff : ∀ a b : Fin 2, (a = cExt ↔ b = cExt) → a = b := by
  unfold cExt
  decide

/-- **A staying output of the rules**: no boundary witness, the colour is `Ext` iff the robot is
extreme in its view, and a robot that is not extreme has no target. -/
theorem allowed_stay {p : P} {O : Finset (P × Fin 2)} {l : Fin 2} (h : Allowed p O (l, p)) :
    (¬ ∃ a b n, Bdry p (pts O) a b n) ∧ (l = cExt ↔ IsExt p (pts O)) ∧
      (¬ IsExt p (pts O) → ¬ ∃ f, Target p O f) := by
  have hb : ¬ ∃ a b n, Bdry p (pts O) a b n := fun hb => allowed_bdry_ne h hb rfl
  have hne : cOff ≠ cExt := by decide
  rcases h with h1 | h1 | h1 | h1
  · exact ⟨hb, ⟨fun _ => h1.1, fun _ => (Prod.mk.inj h1.2).1⟩, fun hn => absurd h1.1 hn⟩
  · obtain ⟨-, a, b, n, hB, -⟩ := h1
    exact absurd ⟨a, b, n, hB⟩ hb
  · exfalso
    obtain ⟨c, d, hC, hf, -⟩ := h1.2.2.1
    exact hC.2.2.2.2.1 hf.symm
  · refine ⟨hb, ⟨fun hl => ?_, fun hE => absurd hE h1.1⟩, fun _ => h1.2.2.1⟩
    have h2 : l = cOff := (Prod.mk.inj h1.2.2.2).1
    exact absurd (h2.symm.trans hl) hne

/-- **The seen points do not depend on the colours.** -/
theorem pts_gview_eq {k : ℕ} (c : Config k) (l l' : Fin k → Fin 2) (i : Fin k) :
    pts (gview c l i) = pts (gview c l' i) := by
  unfold pts gview
  rw [Finset.image_image, Finset.image_image]
  rfl

/-- **Progress (fairness + eligible)**: if no robot moves from round `T` on, every robot is at an
extreme point of the hull at round `T`. -/
theorem progress {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (hinj : Function.Injective inst.start) (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst) (he : RunAdmitted inst e) (T : ℕ)
    (hq : ∀ t, T ≤ t → ∀ i, pos e (t + 1) i = pos e t i) : ∀ i, ExtIn (pos e T) i := by
  classical
  have hS := Step.step_stmt
  have hinv := inv_of_stmts Invariant.round_inv hS hk hinj e he
  have hss : MobilityMatters.Schedule.IsSSync e.sched := he.2.1
  have hfair : ∀ i t, ∃ t' ≥ t, i ∈ e.sched t' := hss.2
  set c := pos e T with hc
  have hfrz : ∀ t, T ≤ t → pos e t = c := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      funext i
      rw [hq t ht i]
      exact congrFun ih i
  have hcinj : Function.Injective c := (hinv T).1
  -- an activated robot after `T` stays
  have hact : ∀ t, T ≤ t → ∀ i, i ∈ e.sched t →
      Allowed (c i) (gview c (col e t) i) (col e (t + 1) i, c i) := by
    intro t ht i hi
    obtain ⟨D, θ, hA, hθ, -, hpos, -⟩ := ((hS k inst hk e he).2 t (hinv t).1 i).2 hi
    rw [hfrz t ht] at hA hpos
    rw [hfrz (t + 1) (Nat.le_succ_of_le ht)] at hpos
    have h0 : θ • (D - c i) = 0 := by
      have h1 := congrArg (fun z => z - c i) hpos
      simp only [add_sub_cancel_left, sub_self] at h1
      exact h1.symm
    have hD : D = c i := by
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact absurd h1 hθ.ne'
      · exact sub_eq_zero.1 h1
    rw [hD] at hA
    exact hA
  -- no robot has a boundary witness
  have hnb : ∀ (l : Fin k → Fin 2) i, ¬ ∃ a b n, Bdry (c i) (pts (gview c l i)) a b n := by
    intro l i
    obtain ⟨t, ht, hi⟩ := hfair i T
    have h1 := (allowed_stay (hact t ht i hi)).1
    rwa [pts_gview_eq c (col e t) l i] at h1
  have hcolE : ∀ t, T ≤ t → ∀ i, i ∈ e.sched t → (col e (t + 1) i = cExt ↔ ExtIn c i) := by
    intro t ht i hi
    rw [(allowed_stay (hact t ht i hi)).2.1, ViewExt.view_ext k c hcinj (col e t) i]
  have hkeep : ∀ t, ∀ i, i ∉ e.sched t → col e (t + 1) i = col e t i := fun t i hi =>
    (((hS k inst hk e he).2 t (hinv t).1 i).1 hi).2
  have hpers : ∀ i, ExtIn c i → ∀ t0, T ≤ t0 → col e t0 i = cExt →
      ∀ t, t0 ≤ t → col e t i = cExt := by
    intro i hE t0 ht0 h0 t ht
    induction t, ht using Nat.le_induction with
    | base => exact h0
    | succ t ht ih =>
      by_cases hs : i ∈ e.sched t
      · exact (hcolE t (le_trans ht0 ht) i hs).2 hE
      · rw [hkeep t i hs]
        exact ih
  -- one activation of every robot after `T`
  choose s hs1 hs2 using fun i => hfair i T
  let T1 := max T (Finset.univ.sup fun i => s i + 1)
  have hT1 : T ≤ T1 := le_max_left _ _
  have hcol : ∀ t, T1 ≤ t → ∀ j, (col e t j = cExt ↔ ExtIn c j) := by
    intro t ht j
    have hTt : T ≤ t := le_trans hT1 ht
    constructor
    · intro h
      have h1 := (hinv t).2 j h
      rwa [hfrz t hTt] at h1
    · intro hE
      have hsj : s j + 1 ≤ t := le_trans (le_trans
        (Finset.le_sup (f := fun i => s i + 1) (Finset.mem_univ j)) (le_max_right _ _)) ht
      have hsT : T ≤ s j := hs1 j
      exact hpers j hE (s j + 1) (by omega) ((hcolE (s j) hsT j (hs2 j)).2 hE) t hsj
  by_contra hall
  simp only [not_forall] at hall
  obtain ⟨j0, hj0⟩ := hall
  have hI1 : Inv c (col e T1) := by
    have h1 := hinv T1
    rwa [hfrz T1 hT1] at h1
  obtain ⟨i, hi, f, hf⟩ := Eligible.eligible k c (col e T1) hI1
    (fun j hj => (hcol T1 le_rfl j).2 hj) (fun j => hnb (col e T1) j) ⟨j0, hj0⟩
  obtain ⟨t, ht, his⟩ := hfair i T1
  have hTt : T ≤ t := le_trans hT1 ht
  have hceq : col e t = col e T1 := funext fun j =>
    fin2_eq_of_iff _ _ ((hcol t ht j).trans (hcol T1 le_rfl j).symm)
  have hA := hact t hTt i his
  rw [hceq] at hA
  exact (allowed_stay hA).2.2 (fun hE => hi ((ViewExt.view_ext k c hcinj (col e T1) i).1 hE))
    ⟨f, hf⟩

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Progress
