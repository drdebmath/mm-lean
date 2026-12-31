module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LWalk

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], selection phase: no meeting, decision after the tour (hub task #3436 split)

If the `k` agents are never all on one node up to round `3n`, every agent has toured the ring
(`KnowsKT5LWalk.walk_dichotomy`), knows `n` (`tok_known`), decides in round `3n` with
`decideOf n` on its recorded offsets and stays done.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] proof of Theorem 5 (p. 15), case (a) | `sep_final` | PROVED (walk invariant at round `3n`, `abs_at` absorbs the last clockwise move, `lStepS_wSt_decide` decides, `lStepS_done` keeps a done agent) |
| helper: absorbing the move of round `t` in the walk state | `abs_at` | PROVED |
| helper: the decision step / a done agent stays | `lStepS_wSt_decide`, `lStepS_done` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LSep

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSelection
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol

/-- A done agent stays and keeps its state. -/
theorem lStepS_done (G : GProto) (C k : ℕ) (s : LSt) (v : View) (h : s.ph = 2) :
    lStepS G C k s v = (s, .stay) := by
  simp only [lStepS, h]

/-- The decision step from a walk state that has learned `n` by round `t ≥ 3n`. -/
theorem lStepS_wSt_decide (G : GProto) (C n k : ℕ) (H : Finset (ZMod n)) (h : ZMod n)
    (t p p' : ℕ) (v : View)
    (habs : wAbs k (wSt n k H h t p) v = { wSt n k H h t p' with pend := 0 })
    (hag : v.agents ≠ k) (hkn : knownN k ((tokOffs n H h p').take k) = n) (hn : n ≠ 0)
    (ht : 3 * n ≤ t) :
    lStepS G C k (wSt n k H h t p) v = (decideOf n ((tokOffs n H h p').take k) p', .stay) := by
  have hL : (wAbs k (wSt n k H h t p) v).L = (tokOffs n H h p').take k := by rw [habs]; rfl
  have hm : (wAbs k (wSt n k H h t p) v).m = p' := by rw [habs]; rfl
  have hph : (wSt n k H h t p).ph = 0 := rfl
  simp only [lStepS, hph]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hag), hL, hm, hkn,
    ite_eq_left_of_eq_true _ _ (eq_true (show n ≠ 0 ∧ 3 * n ≤ (wSt n k H h t p).τ from ⟨hn, ht⟩))]

/-- Absorbing the move of round `s` in the walk state of round `s + 1`. -/
theorem abs_at (G : GProto) (C : ℕ) (w : UInstance) (hw : InstanceOk w)
    (sch : USchedule w.k) (adv : KAdversary w.n w.k) (hsync : ∀ t i, sch t i = true)
    (s : ℕ) (hs : s + 1 ≤ 3 * w.n) (hG : ∀ t' ≤ s + 1, ¬ Gath (rN G C w sch adv t'))
    (i : Fin w.k) :
    wAbs w.k (wSt w.n w.k (HsN w) (w.start i) (s + 1)
        (progress (edN G C w sch adv) (w.start i) s)) (viewOf w.start (rN G C w sch adv (s + 1)) i) =
      { wSt w.n w.k (HsN w) (w.start i) (s + 1)
          (progress (edN G C w sch adv) (w.start i) (s + 1)) with pend := 0 } := by
  obtain ⟨-, hpos, hbl⟩ := KnowsKT5LWalk.walk_inv_aux G C w hw sch adv hsync (s + 1) hs
    (fun t' h' => hG t' (by omega)) i
  simp only [Nat.add_sub_cancel] at hbl
  set E := edN G C w sch adv with hE
  have hps : progress E (w.start i) (s + 1) = progress E (w.start i) s +
      if E s = some (walk E (w.start i) s) then 0 else 1 := rfl
  by_cases hb : E s = some (walk E (w.start i) s)
  · rw [hps, ite_eq_left_of_eq_true _ _ (eq_true hb), add_zero]
    refine KnowsKT5LWalk.wAbs_still _ _ _ _ _ _ _ (Or.inr ?_)
    show (rN G C w sch adv (s + 1)).blocked i = true
    rw [hbl]
    simp [hb]
  · have e : progress E (w.start i) (s + 1) = progress E (w.start i) s + 1 := by
      rw [hps, ite_eq_right_of_eq_false _ _ (eq_false hb)]
    rw [e]
    refine KnowsKT5LWalk.wAbs_move _ _ _ _ _ _ _ (by omega) ?_ ?_
    · show (rN G C w sch adv (s + 1)).blocked i = false
      rw [hbl]
      simp [hb]
    · show decide (∃ j, w.start j = (rN G C w sch adv (s + 1)).pos i) = true ↔ _
      rw [hpos, DynamicSolver.walk_eq_add, decide_eq_true_iff, e]
      simp only [HsN, Finset.mem_image, Finset.mem_univ, true_and]

/-- **No gathering up to round `3n`**: in round `3n` every agent decides from its tour
(`decideOf` with the recorded offsets) and stays; from round `3n + 1` on it is done, on its
node of round `3n`. -/
theorem sep_final (G : GProto) (C : ℕ) (w : UInstance) (hw : InstanceOk w) (hk : 4 ≤ w.k)
    (sch : USchedule w.k) (adv : KAdversary w.n w.k) (hsync : ∀ t i, sch t i = true)
    (hsep : ∀ t ≤ 3 * w.n, ¬ Gath (rN G C w sch adv t)) :
    ∀ t, 3 * w.n + 1 ≤ t → ∀ i,
      (rN G C w sch adv t).st i =
        (decideOf w.n
          ((tokOffs w.n (HsN w) (w.start i)
            (progress (edN G C w sch adv) (w.start i) (3 * w.n))).take w.k)
          (progress (edN G C w sch adv) (w.start i) (3 * w.n))).enc ∧
      (rN G C w sch adv t).pos i = walk (edN G C w sch adv) (w.start i) (3 * w.n) := by
  have hn3 : 3 ≤ w.n := hw.1
  have hprog : ∀ i, w.n ≤ progress (edN G C w sch adv) (w.start i) (3 * w.n) := by
    rcases KnowsKT5LWalk.walk_dichotomy G C w hw hk sch adv hsync with
      ⟨g, hg, hGg, -⟩ | ⟨-, h⟩
    · exact absurd hGg (hsep g hg)
    · exact h
  obtain ⟨s, hs⟩ : ∃ s, 3 * w.n = s + 1 := ⟨3 * w.n - 1, by omega⟩
  have hG : ∀ t' ≤ s + 1, ¬ Gath (rN G C w sch adv t') := fun t' h' => hsep t' (by omega)
  rw [hs] at hprog
  rw [hs]
  intro t ht i
  induction t, ht using Nat.le_induction with
  | base =>
    obtain ⟨hst, hpos⟩ := KnowsKT5LWalk.walk_inv G C w hw hk sch adv hsync (s + 1) (by omega)
      (fun t' h' => hG t' (by omega)) i
    simp only [Nat.add_sub_cancel] at hst
    obtain ⟨e1, e2, -⟩ := KnowsKT5LWalk.rN_succ G C w sch adv (s + 1) i (hsync _ i)
    have hag : (viewOf w.start (rN G C w sch adv (s + 1)) i).agents ≠ w.k := fun h =>
      hG (s + 1) le_rfl (KnowsKT5LWalk.gath_of_agents w.start _ i h)
    have habs := abs_at G C w hw sch adv hsync s (by omega) hG i
    have hkn := tok_known (HsN w) (w.start i) hn3 (KnowsKT5LWalk.HsN_card w hw)
      (KnowsKT5LWalk.start_mem w i) _ (hprog i)
    have hstep := lStepS_wSt_decide G C w.n w.k (HsN w) (w.start i) (s + 1) _ _ _ habs hag
      hkn.1 (by omega) (by omega)
    rw [hst, dec_enc, hstep] at e1 e2
    refine ⟨e1, ?_⟩
    rw [e2, hpos]
    rfl
  | succ t ht ih =>
    obtain ⟨e1, e2, -⟩ := KnowsKT5LWalk.rN_succ G C w sch adv t i (hsync _ i)
    rw [ih.1, dec_enc, lStepS_done G C w.k _ _ rfl] at e1 e2
    refine ⟨e1, ?_⟩
    rw [e2, ih.2]
    rfl

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LSep
