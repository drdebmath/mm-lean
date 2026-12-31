module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LWalk

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], selection phase: the meeting and the run of `G` (hub task #3436 split)

If all `k` agents are on one node `x` in round `g ≤ 3n` (the first such round), they switch in
round `g` (stay), and from round `g + 1` the run is the run `runG` of `G` from
`gStart G n k x rk m (fun _ => false)` against the missing edges of the run from round `g + 1`
(compare `KnowsKStates.runN_embedTeam`; carry the blocked flags too), up to round `Tsw - 1`,
when every agent stops (`G.out` is sound and gives `n` from round `C n² + C` of `G`'s run, by
`GOk`). The ranks are distinct by `tok_rank_inj`. Track the displacement `m + zc - zcc`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Algorithm 3 and case (b) (pp. 13-15) | `gath_run` | PROVED (switch round `g` by `lStepS_switch`; embedding into `runG` by induction, `gath_inv`; stop at round `Tsw - 1` and done afterwards, `gath_done`; `GOk` gives soundness and liveness of `G.out`) |
| helpers: the move-code bound, one step of `runG`, the gathered/done steps, the position tracked by `zA`/`zB` | `mvCode_le`, `zA_le`, `zB_le`, `runG_succ`, `lStepS_gSt`, `lStepS_gSt_done`, `lStepS_doneSt`, `pos_step` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LGath

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSelection
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol

/-- The clockwise moves of `G` counted after absorbing the pending move. -/
def zA (pd zc : ℕ) (bl : Bool) : ℕ := if pd = 1 ∧ bl = false then zc + 1 else zc

/-- The counter-clockwise moves of `G` counted after absorbing the pending move. -/
def zB (pd zcc : ℕ) (bl : Bool) : ℕ := if pd = 2 ∧ bl = false then zcc + 1 else zcc

/-- The move code of any move is at most `2`: `mvCode` is `0` for `stay`, `1` for `cw` and `2`
for `ccw`. This is the bound on the tracked `pd` field in the invariant `gath_inv`. -/
theorem mvCode_le (m : Move) : mvCode m ≤ 2 := by cases m <;> decide

/-- `zA` adds at most one clockwise move to `zc`: if the clockwise count `zc` is at most `s`, the
absorbed count is at most `s + 1` (the `zc ≤ s` clause of the invariant `gath_inv`). -/
theorem zA_le (pd zc s : ℕ) (bl : Bool) (h : zc ≤ s) : zA pd zc bl ≤ s + 1 := by
  unfold zA; split_ifs <;> omega

/-- `zB` adds at most one counter-clockwise move to `zcc`: if `zcc ≤ s`, the absorbed count is at
most `s + 1` (the `zcc ≤ s` clause of the invariant `gath_inv`). -/
theorem zB_le (pd zcc s : ℕ) (bl : Bool) (h : zcc ≤ s) : zB pd zcc bl ≤ s + 1 := by
  unfold zB; split_ifs <;> omega

/-- The switch step of the walk: all `k` agents on the node. -/
theorem lStepS_switch (G : GProto) (C k : ℕ) (s : LSt) (v : View) (hph : s.ph = 0)
    (hag : v.agents = k) :
    lStepS G C k s v = (gSt (s.τ + 1) (wAbs k s v).m (wAbs k s v).cm
      (G.init k (wAbs k s v).cm (wAbs k s v).m) 0 0 0, .stay) := by
  simp only [lStepS, hph]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hag)]

/-- A gathered step that does not stop. -/
theorem lStepS_gSt (G : GProto) (C k τ m rk gs zc zcc pd : ℕ) (v : View)
    (hno : ∀ n', G.out k gs = some n' → ¬ Tsw C n' ≤ τ + 1) :
    lStepS G C k (gSt τ m rk gs zc zcc pd) v =
      (gSt (τ + 1) m rk (G.step k gs v).1 (zA pd zc v.blocked) (zB pd zcc v.blocked)
        (mvCode (G.step k gs v).2), (G.step k gs v).2) := by
  simp only [lStepS, gSt]
  split
  · next n' heq =>
    simp only [hno n' heq, ↓reduceIte]
    rfl
  · rfl

/-- The gathered step that stops. -/
theorem lStepS_gSt_done (G : GProto) (C k τ m rk gs zc zcc pd n' : ℕ) (v : View)
    (hout : G.out k gs = some n') (hT : Tsw C n' ≤ τ + 1) :
    lStepS G C k (gSt τ m rk gs zc zcc pd) v =
      (doneSt n' ((m + zA pd zc v.blocked + zB pd zcc v.blocked * (n' - 1)) % n') m rk,
        .stay) := by
  simp only [lStepS, gSt, hout, hT, ↓reduceIte]
  rfl

/-- A state in the done phase is fixed: `doneSt a b c d` (phase `2`, output fields `on = a`, `oδ = b`,
`oβ = c`, `oρ = d`; this file builds it as `doneSt n δ m rk`, the read-out `(n, δ, m, rk)` of
`gath_run`, so `c` is the move count and `d` the rank) is returned unchanged with the `stay` move, whatever the view. -/
theorem lStepS_doneSt (G : GProto) (C k a b c d : ℕ) (v : View) :
    lStepS G C k (doneSt a b c d) v = (doneSt a b c d, .stay) := rfl

/-- One step of `runG`. -/
theorem runG_succ (G : GProto) (n k : ℕ) (home : Fin k → ZMod n) (e : ℕ → Option (ZMod n))
    (c0 : Conf n k ℕ) (s : ℕ) (i : Fin k) :
    (runG G n k home e c0 (s + 1)).st i =
        (G.step k ((runG G n k home e c0 s).st i) (viewOf home (runG G n k home e c0 s) i)).1 ∧
      (runG G n k home e c0 (s + 1)).pos i = moveResult .undirected (e s)
        ((runG G n k home e c0 s).pos i)
        (G.step k ((runG G n k home e c0 s).st i) (viewOf home (runG G n k home e c0 s) i)).2 ∧
      (runG G n k home e c0 (s + 1)).blocked i = decide
        ((G.step k ((runG G n k home e c0 s).st i)
          (viewOf home (runG G n k home e c0 s) i)).2 ≠ .stay ∧
        moveResult .undirected (e s) ((runG G n k home e c0 s).pos i)
          (G.step k ((runG G n k home e c0 s).st i)
            (viewOf home (runG G n k home e c0 s) i)).2 = (runG G n k home e c0 s).pos i) :=
  ⟨rfl, rfl, rfl⟩

/-- The position after one move, tracked by the absorbed counters. -/
theorem pos_step {n : ℕ} (h1 : (1 : ZMod n) ≠ 0) (e : Option (ZMod n)) (p a : ZMod n)
    (mv : Move) (zc zcc : ℕ) (hp : p = a + (zc : ZMod n) - (zcc : ZMod n)) :
    moveResult .undirected e p mv = a +
      ((zA (mvCode mv) zc (decide (mv ≠ .stay ∧ moveResult .undirected e p mv = p)) : ℕ) :
        ZMod n) -
      ((zB (mvCode mv) zcc (decide (mv ≠ .stay ∧ moveResult .undirected e p mv = p)) : ℕ) :
        ZMod n) := by
  have hne1 : p + 1 ≠ p := fun h => h1 (by simpa using congrArg (· - p) h)
  have hne2 : p - 1 ≠ p := fun h => h1 (by simpa using congrArg (p - ·) h)
  cases mv with
  | stay => simp [moveResult, mvCode, zA, zB, hp]
  | cw =>
    by_cases h : e = some p
    · have hm : moveResult .undirected e p .cw = p := by simp [moveResult, h]
      rw [hm]
      simp [mvCode, zA, zB, hp]
    · have hm : moveResult .undirected e p .cw = p + 1 := by simp [moveResult, h]
      have hd : decide (Move.cw ≠ .stay ∧ p + 1 = p) = false := by simp [hne1]
      rw [hm, hd]
      show p + 1 = a + ((if (1 : ℕ) = 1 ∧ false = false then zc + 1 else zc : ℕ) : ZMod n) -
        ((if (1 : ℕ) = 2 ∧ false = false then zcc + 1 else zcc : ℕ) : ZMod n)
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show (1 : ℕ) = 1 ∧ false = false by decide)),
        ite_eq_right_of_eq_false _ _ (eq_false (show ¬ ((1 : ℕ) = 2 ∧ false = false) by decide)), hp]
      push_cast
      ring
  | ccw =>
    by_cases h : e = some (p - 1)
    · have hm : moveResult .undirected e p .ccw = p := by simp [moveResult, h]
      rw [hm]
      simp [mvCode, zA, zB, hp]
    · have hm : moveResult .undirected e p .ccw = p - 1 := by simp [moveResult, h]
      have hd : decide (Move.ccw ≠ .stay ∧ p - 1 = p) = false := by simp [hne2]
      rw [hm, hd]
      show p - 1 = a + ((if (2 : ℕ) = 1 ∧ false = false then zc + 1 else zc : ℕ) : ZMod n) -
        ((if (2 : ℕ) = 2 ∧ false = false then zcc + 1 else zcc : ℕ) : ZMod n)
      rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ ((2 : ℕ) = 1 ∧ false = false) by decide)),
        ite_eq_left_of_eq_true _ _ (eq_true (show (2 : ℕ) = 2 ∧ false = false by decide)), hp]
      push_cast
      ring

/-- **The embedding invariant** of the gathered phase. -/
theorem gath_inv (G : GProto) (C : ℕ) (hG : GOk G C) (w : UInstance) (hw : InstanceOk w)
    (sch : USchedule w.k) (adv : KAdversary w.n w.k) (hsync : ∀ t i, sch t i = true) (g : ℕ)
    (x : ZMod w.n) (Rk Pm : Fin w.k → ℕ) (hst : GStartOk w.n w.k w.start x Rk Pm)
    (h0 : ∀ i, (rN G C w sch adv (g + 1)).st i =
        (gSt (g + 1) (Pm i) (Rk i) (G.init w.k (Rk i) (Pm i)) 0 0 0).enc ∧
      (rN G C w sch adv (g + 1)).pos i = x ∧ (rN G C w sch adv (g + 1)).blocked i = false)
    (hx : ∀ i, x = w.start i + (Pm i : ZMod w.n)) :
    ∀ s, g + 1 + s ≤ Tsw C w.n - 1 → ∀ i,
      (rN G C w sch adv (g + 1 + s)).pos i =
        (runG G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
          (gStart G w.n w.k x Rk Pm fun _ => false) s).pos i ∧
      (rN G C w sch adv (g + 1 + s)).blocked i =
        (runG G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
          (gStart G w.n w.k x Rk Pm fun _ => false) s).blocked i ∧
      ∃ zc zcc pd : ℕ, zc ≤ s ∧ zcc ≤ s ∧ pd ≤ 2 ∧
        (rN G C w sch adv (g + 1 + s)).st i =
          (gSt (g + 1 + s) (Pm i) (Rk i)
            ((runG G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
              (gStart G w.n w.k x Rk Pm fun _ => false) s).st i) zc zcc pd).enc ∧
        (rN G C w sch adv (g + 1 + s)).pos i = w.start i + (Pm i : ZMod w.n) +
          ((zA pd zc ((rN G C w sch adv (g + 1 + s)).blocked i) : ℕ) : ZMod w.n) -
          ((zB pd zcc ((rN G C w sch adv (g + 1 + s)).blocked i) : ℕ) : ZMod w.n) := by
  have hn3 : 3 ≤ w.n := hw.1
  have h1 : (1 : ZMod w.n) ≠ 0 := by
    have : Fact (1 < w.n) := ⟨by omega⟩
    exact one_ne_zero
  have hTsw : 2 ≤ Tsw C w.n := by unfold Tsw; omega
  intro s
  induction s with
  | zero =>
    intro _ i
    obtain ⟨a, b, c⟩ := h0 i
    refine ⟨b, c, 0, 0, 0, le_rfl, le_rfl, by norm_num, a, ?_⟩
    show (rN G C w sch adv (g + 1)).pos i = _
    rw [b, c]
    simp [zA, zB, hx i]
  | succ s ih =>
    intro hs i
    have ih' := ih (by omega)
    obtain ⟨hp, hb, zc, zcc, pd, hzc, hzcc, -, hst', hpos'⟩ := ih' i
    have hpall : ∀ j, (rN G C w sch adv (g + 1 + s)).pos j =
        (runG G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
          (gStart G w.n w.k x Rk Pm fun _ => false) s).pos j := fun j => (ih' j).1
    have hview : viewOf w.start (rN G C w sch adv (g + 1 + s)) i =
        viewOf w.start (runG G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
          (gStart G w.n w.k x Rk Pm fun _ => false) s) i := by
      simp only [viewOf, hpall, hb]
    obtain ⟨e1, e2, e3⟩ := KnowsKT5LWalk.rN_succ G C w sch adv (g + 1 + s) i (hsync _ i)
    have hno : ∀ n', G.out w.k ((runG G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
        (gStart G w.n w.k x Rk Pm fun _ => false) s).st i) = some n' →
        ¬ Tsw C n' ≤ g + 1 + s + 1 := by
      intro n' hn'
      rw [(hG.1 w.n w.k w.start x Rk Pm (fun _ => false) _ hst).1 s i n' hn']
      omega
    rw [hst', dec_enc, lStepS_gSt G C w.k _ _ _ _ _ _ _ _ hno] at e1 e2 e3
    simp only at e1 e2 e3
    obtain ⟨r1, r2, r3⟩ := runG_succ G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
      (gStart G w.n w.k x Rk Pm fun _ => false) s i
    rw [← hview] at r1 r2 r3
    have ht : g + 1 + (s + 1) = g + 1 + s + 1 := by omega
    rw [ht]
    have hbl' : (rN G C w sch adv (g + 1 + s + 1)).blocked i = decide
        ((G.step w.k ((runG G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
          (gStart G w.n w.k x Rk Pm fun _ => false) s).st i)
          (viewOf w.start (rN G C w sch adv (g + 1 + s)) i)).2 ≠ .stay ∧
        moveResult .undirected (edN G C w sch adv (g + 1 + s))
          ((rN G C w sch adv (g + 1 + s)).pos i)
          (G.step w.k ((runG G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
            (gStart G w.n w.k x Rk Pm fun _ => false) s).st i)
            (viewOf w.start (rN G C w sch adv (g + 1 + s)) i)).2 =
          (rN G C w sch adv (g + 1 + s)).pos i) :=
      Bool.eq_iff_iff.mpr (by rw [e3, decide_eq_true_iff])
    refine ⟨?_, ?_, zA pd zc ((rN G C w sch adv (g + 1 + s)).blocked i),
      zB pd zcc ((rN G C w sch adv (g + 1 + s)).blocked i),
      mvCode (G.step w.k ((runG G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
          (gStart G w.n w.k x Rk Pm fun _ => false) s).st i)
          (viewOf w.start (rN G C w sch adv (g + 1 + s)) i)).2,
      zA_le _ _ _ _ hzc, zB_le _ _ _ _ hzcc, mvCode_le _, ?_, ?_⟩
    · rw [e2, r2, hp]
    · rw [hbl', r3, hp]
    · rw [e1, r1]
      rfl
    · rw [hbl', e2]
      exact pos_step h1 _ _ _ _ _ _ hpos'

/-- **The stop and the done phase**. -/
theorem gath_done (G : GProto) (C : ℕ) (hG : GOk G C) (w : UInstance) (hw : InstanceOk w)
    (sch : USchedule w.k) (adv : KAdversary w.n w.k) (hsync : ∀ t i, sch t i = true) (g : ℕ)
    (hg : g ≤ 3 * w.n)
    (x : ZMod w.n) (Rk Pm : Fin w.k → ℕ) (hst : GStartOk w.n w.k w.start x Rk Pm)
    (h0 : ∀ i, (rN G C w sch adv (g + 1)).st i =
        (gSt (g + 1) (Pm i) (Rk i) (G.init w.k (Rk i) (Pm i)) 0 0 0).enc ∧
      (rN G C w sch adv (g + 1)).pos i = x ∧ (rN G C w sch adv (g + 1)).blocked i = false)
    (hx : ∀ i, x = w.start i + (Pm i : ZMod w.n)) (i : Fin w.k) :
    ∃ δ < w.n, ((δ : ℕ) : ZMod w.n) = (rN G C w sch adv (Tsw C w.n - 1)).pos i - w.start i ∧
      ∀ j, (rN G C w sch adv (Tsw C w.n + j)).st i = (doneSt w.n δ (Pm i) (Rk i)).enc ∧
        (rN G C w sch adv (Tsw C w.n + j)).pos i = (rN G C w sch adv (Tsw C w.n - 1)).pos i := by
  have hn3 : 3 ≤ w.n := hw.1
  obtain ⟨s₁, hs1⟩ : ∃ s₁, g + 1 + s₁ = Tsw C w.n - 1 := ⟨Tsw C w.n - 1 - (g + 1), by
    unfold Tsw; omega⟩
  have hQ : C * w.n ^ 2 + C ≤ s₁ := by
    unfold Tsw at hs1
    generalize C * w.n ^ 2 = Q at *
    omega
  have hT1 : Tsw C w.n = g + 1 + s₁ + 1 := by
    unfold Tsw at hs1 ⊢
    omega
  obtain ⟨hp, hb, zc, zcc, pd, -, -, -, hst', hpos'⟩ :=
    gath_inv G C hG w hw sch adv hsync g x Rk Pm hst h0 hx s₁ (by omega) i
  have hout := (hG.1 w.n w.k w.start x Rk Pm (fun _ => false)
    (fun u => edN G C w sch adv (g + 1 + u)) hst).2.1 s₁ hQ i
  obtain ⟨e1, e2, -⟩ := KnowsKT5LWalk.rN_succ G C w sch adv (g + 1 + s₁) i (hsync _ i)
  rw [hst', dec_enc, lStepS_gSt_done G C w.k _ _ _ _ _ _ _ _ _ hout (by omega)] at e1 e2
  simp only at e1 e2
  rw [hT1, show g + 1 + s₁ + 1 - 1 = g + 1 + s₁ by omega]
  have hn1 : ((w.n - 1 : ℕ) : ZMod w.n) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  refine ⟨(Pm i + zA pd zc ((rN G C w sch adv (g + 1 + s₁)).blocked i) +
    zB pd zcc ((rN G C w sch adv (g + 1 + s₁)).blocked i) * (w.n - 1)) % w.n,
    Nat.mod_lt _ (by omega), ?_, ?_⟩
  · rw [ZMod.natCast_mod, hpos', Nat.cast_add, Nat.cast_add, Nat.cast_mul, hn1]
    ring
  · intro j
    induction j with
    | zero => exact ⟨e1, e2⟩
    | succ j ih =>
      obtain ⟨f1, f2, -⟩ := KnowsKT5LWalk.rN_succ G C w sch adv (g + 1 + s₁ + 1 + j) i
        (hsync _ i)
      rw [ih.1, dec_enc, lStepS_doneSt] at f1 f2
      simp only at f1 f2
      exact ⟨f1, f2.trans ih.2⟩

/-- **All agents gather in round `g ≤ 3n`** (the first such round): they stay one round, then
run `G` from the gathered start on their node `x` (ranks `rkOf`, clockwise moves `progress` up
to round `g`, blocked flags `false`), against the missing edges of the run from round `g + 1`;
the run agrees with `runG` up to round `Tsw - 1`; in round `Tsw - 1` every agent stops, and from
round `Tsw` on it is done with the read-out `(n, δ, m, rk)`, `δ` its node minus its home. -/
theorem gath_run (G : GProto) (C : ℕ) (hG : GOk G C) (w : UInstance) (hw : InstanceOk w)
    (hk : 4 ≤ w.k) (sch : USchedule w.k) (adv : KAdversary w.n w.k)
    (hsync : ∀ t i, sch t i = true) (g : ℕ) (hg : g ≤ 3 * w.n)
    (hgg : Gath (rN G C w sch adv g)) (hfirst : ∀ t < g, ¬ Gath (rN G C w sch adv t)) :
    ∃ x : ZMod w.n,
      GStartOk w.n w.k w.start x (fun i => rkOf w i (progress (edN G C w sch adv) (w.start i) g))
        (fun i => progress (edN G C w sch adv) (w.start i) g) ∧
      (∀ i, (rN G C w sch adv g).pos i = x) ∧
      (∀ s, g + 1 + s ≤ Tsw C w.n - 1 → ∀ i,
        (rN G C w sch adv (g + 1 + s)).pos i =
          (runG G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
            (gStart G w.n w.k x (fun j => rkOf w j (progress (edN G C w sch adv) (w.start j) g))
              (fun j => progress (edN G C w sch adv) (w.start j) g) fun _ => false) s).pos i ∧
        ∃ zc zcc pd : ℕ, zc ≤ s ∧ zcc ≤ s ∧ pd ≤ 2 ∧
          (rN G C w sch adv (g + 1 + s)).st i =
            (gSt (g + 1 + s) (progress (edN G C w sch adv) (w.start i) g)
              (rkOf w i (progress (edN G C w sch adv) (w.start i) g))
              ((runG G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
                (gStart G w.n w.k x
                  (fun j => rkOf w j (progress (edN G C w sch adv) (w.start j) g))
                  (fun j => progress (edN G C w sch adv) (w.start j) g) fun _ => false) s).st i)
              zc zcc pd).enc) ∧
      (∀ t, Tsw C w.n - 1 ≤ t → ∀ i,
        (rN G C w sch adv t).pos i = (rN G C w sch adv (Tsw C w.n - 1)).pos i) ∧
      (∀ t, Tsw C w.n ≤ t → ∀ i, ∃ δ < w.n,
        ((δ : ℕ) : ZMod w.n) = (rN G C w sch adv t).pos i - w.start i ∧
        (rN G C w sch adv t).st i =
          (doneSt w.n δ (progress (edN G C w sch adv) (w.start i) g)
            (rkOf w i (progress (edN G C w sch adv) (w.start i) g))).enc) := by
  have hn3 : 3 ≤ w.n := hw.1
  have : NeZero w.n := ⟨by omega⟩
  have hkpos : 0 < w.k := by omega
  have hinv := KnowsKT5LWalk.walk_inv_aux G C w hw sch adv hsync g hg hfirst
  have hx : ∀ i, (rN G C w sch adv g).pos ⟨0, hkpos⟩ =
      w.start i + (progress (edN G C w sch adv) (w.start i) g : ZMod w.n) := by
    intro i
    rw [hgg ⟨0, hkpos⟩ i, (hinv i).2.1, DynamicSolver.walk_eq_add]
  have hstart : GStartOk w.n w.k w.start ((rN G C w sch adv g).pos ⟨0, hkpos⟩)
      (fun i => rkOf w i (progress (edN G C w sch adv) (w.start i) g))
      (fun i => progress (edN G C w sch adv) (w.start i) g) :=
    ⟨hn3, hk, hw.2.2.1, hw.2.2.2,
      tok_rank_inj hn3 w.start hw.2.2.2 _ (fun i => progress (edN G C w sch adv) (w.start i) g)
        (fun i => (hx i).symm),
      fun i => Nat.mod_lt _ hkpos, fun i => (hx i).symm,
      fun i => (DynamicSolver.progress_le _ _ g).trans hg⟩
  have h0 : ∀ i, (rN G C w sch adv (g + 1)).st i =
        (gSt (g + 1) (progress (edN G C w sch adv) (w.start i) g)
          (rkOf w i (progress (edN G C w sch adv) (w.start i) g))
          (G.init w.k (rkOf w i (progress (edN G C w sch adv) (w.start i) g))
            (progress (edN G C w sch adv) (w.start i) g)) 0 0 0).enc ∧
      (rN G C w sch adv (g + 1)).pos i = (rN G C w sch adv g).pos ⟨0, hkpos⟩ ∧
      (rN G C w sch adv (g + 1)).blocked i = false := by
    intro i
    obtain ⟨hs, hp, hb⟩ := hinv i
    obtain ⟨e1, e2, e3⟩ := KnowsKT5LWalk.rN_succ G C w sch adv g i (hsync g i)
    have hag : (viewOf w.start (rN G C w sch adv g) i).agents = w.k := by
      simp only [viewOf]
      rw [Finset.filter_true_of_mem (fun j _ => hgg j i), Finset.card_univ, Fintype.card_fin]
    have habs : wAbs w.k (wSt w.n w.k (HsN w) (w.start i) g
        (progress (edN G C w sch adv) (w.start i) (g - 1))) (viewOf w.start (rN G C w sch adv g) i) =
        { wSt w.n w.k (HsN w) (w.start i) g (progress (edN G C w sch adv) (w.start i) g) with
          pend := 0 } := by
      rcases Nat.eq_zero_or_pos g with hg0 | hgpos
      · subst hg0
        exact KnowsKT5LWalk.wAbs_still _ _ _ _ _ _ _ (Or.inl rfl)
      · obtain ⟨s, rfl⟩ : ∃ s, g = s + 1 := ⟨g - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hb ⊢
        have hps : progress (edN G C w sch adv) (w.start i) (s + 1) =
            progress (edN G C w sch adv) (w.start i) s +
              if edN G C w sch adv s = some (walk (edN G C w sch adv) (w.start i) s) then 0
              else 1 := rfl
        by_cases hbk : edN G C w sch adv s = some (walk (edN G C w sch adv) (w.start i) s)
        · rw [hps, ite_eq_left_of_eq_true _ _ (eq_true hbk), add_zero]
          refine KnowsKT5LWalk.wAbs_still _ _ _ _ _ _ _ (Or.inr ?_)
          show (rN G C w sch adv (s + 1)).blocked i = true
          rw [hb]
          simp [hbk]
        · rw [hps, ite_eq_right_of_eq_false _ _ (eq_false hbk)]
          refine KnowsKT5LWalk.wAbs_move _ _ _ _ _ _ _ (by omega) ?_ ?_
          · show (rN G C w sch adv (s + 1)).blocked i = false
            rw [hb]
            simp [hbk]
          · show decide (∃ j, w.start j = (rN G C w sch adv (s + 1)).pos i) = true ↔ _
            rw [hp, DynamicSolver.walk_eq_add, decide_eq_true_iff, hps, ite_eq_right_of_eq_false _ _ (eq_false hbk)]
            simp only [HsN, Finset.mem_image, Finset.mem_univ, true_and]
    rw [hs, dec_enc, lStepS_switch G C w.k _ _ (by simp [wSt]) hag, habs] at e1 e2 e3
    simp only at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]
      rfl
    · rw [e2]
      exact hgg i ⟨0, hkpos⟩
    · exact Bool.eq_false_iff.mpr (fun h => (e3.mp h).1 rfl)
  have hI := gath_inv G C hG w hw sch adv hsync g _ _ _ hstart h0 hx
  have hD := gath_done G C hG w hw sch adv hsync g hg _ _ _ hstart h0 hx
  refine ⟨(rN G C w sch adv g).pos ⟨0, hkpos⟩, hstart, fun i => hgg i ⟨0, hkpos⟩,
    fun s hs i => ?_, fun t ht i => ?_, fun t ht i => ?_⟩
  · obtain ⟨a, -, zc, zcc, pd, b1, b2, b3, b4, -⟩ := hI s hs i
    exact ⟨a, zc, zcc, pd, b1, b2, b3, b4⟩
  · obtain ⟨δ, -, -, hj⟩ := hD i
    rcases Nat.eq_or_lt_of_le ht with h | h
    · rw [← h]
    · have := (hj (t - Tsw C w.n)).2
      rwa [Nat.add_sub_cancel' (by omega)] at this
  · obtain ⟨δ, hδ, hδe, hj⟩ := hD i
    have := hj (t - Tsw C w.n)
    rw [Nat.add_sub_cancel' ht] at this
    refine ⟨δ, hδ, ?_, this.1⟩
    rw [this.2]
    exact hδe

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LGath
