module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], selection phase: the clockwise walk (hub task #3436 split)

The run of `KnowsKT5LProtocol.lAlg G C` (synchronous scheduler, any adversary) up to round
`3n` and before all agents meet on one node: every agent walks clockwise and its state is the
walk state `wSt` (`walk_inv`); and the dichotomy of the selection phase (`walk_dichotomy`, by
`DynamicSelection.coalesce_after_three_n`). Use `tok_known` / `tok_unknown` (no decision before
round `3n`) and `DynamicSelection.walk`, `progress`, `DynamicSolver.walk_eq_add`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Algorithm 3, proof of Theorem 5 (p. 15): the clockwise tour | `walk_inv` | PROVED (by induction on the round, `walk_inv_aux`, which also tracks the blocked bit) |
| [Shibata2022Almost] proof of Theorem 5: gathered by round `3n` or every agent toured | `walk_dichotomy` | PROVED (least meeting round by `Nat.find`; else `coalesce_after_three_n`) |
| helper: the token record, the walk state and the one-step bookkeeping of the tour | `take_snoc`, `wAbs_move`, `wAbs_still`, `lStepS_walk`, `lAlg_step`, `rN_succ`, `gath_of_agents`, `HsN_card`, `start_mem` | PROVED (the walk state `wSt`, the absorption `wAbs` and the step of the run `rN`) |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LWalk

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSelection
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol

/-- Appending one offset to the token list, then keeping the first `k`. -/
theorem take_snoc (A : List ℕ) (x k : ℕ) :
    (A ++ [x]).take k = if (A.take k).length < k then A.take k ++ [x] else A.take k := by
  rw [List.take_append, List.length_take]
  by_cases h : A.length < k
  · rw [if_pos (by omega), List.take_of_length_le (by omega),
      show k - A.length = (k - A.length - 1) + 1 by omega]
    simp
  · rw [if_neg (by omega), show k - A.length = 0 by omega, List.take_zero, List.append_nil]

/-- Absorbing a successful clockwise move in the walk state. -/
theorem wAbs_move (n k : ℕ) (H : Finset (ZMod n)) (h : ZMod n) (t p : ℕ) (v : View)
    (ht : t ≠ 0) (hb : v.blocked = false)
    (htok : v.token = true ↔ h + ((p + 1 : ℕ) : ZMod n) ∈ H) :
    wAbs k (wSt n k H h t p) v = { wSt n k H h t (p + 1) with pend := 0 } := by
  have hp : (wSt n k H h t p).pend = 1 := by simp [wSt, ht]
  unfold wAbs
  rw [if_pos ⟨hp, hb⟩]
  by_cases hm : h + ((p + 1 : ℕ) : ZMod n) ∈ H
  · have ht' : v.token = true := htok.mpr hm
    simp only [wSt, ht', tokOffs_succ, if_pos hm, true_and, List.length_append,
      List.length_singleton, Nat.mod_add_mod, take_snoc, ite_true]
  · have ht' : v.token = false := by
      cases hv : v.token
      · rfl
      · exact absurd (htok.mp hv) hm
    simp only [wSt, ht', tokOffs_succ, if_neg hm, List.append_nil, Bool.false_eq_true,
      false_and, if_false]

/-- Absorbing no move (round `0`, or a blocked move). -/
theorem wAbs_still (n k : ℕ) (H : Finset (ZMod n)) (h : ZMod n) (t p : ℕ) (v : View)
    (hc : t = 0 ∨ v.blocked = true) :
    wAbs k (wSt n k H h t p) v = { wSt n k H h t p with pend := 0 } := by
  unfold wAbs
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rcases hc with hc | hc
  · simp [wSt, hc] at h1
  · rw [hc] at h2
    exact Bool.noConfusion h2

/-- **A step in the walk phase**: in phase `0` (`hph`), with not all `k` agents on the node
(`hag`) and not in the decision branch (`hkn`: no ring size known, or fewer than `3n` rounds
have passed), the agent absorbs its last move (`wAbs`), adds one round, has a clockwise move
pending (`pend = 1`) and moves clockwise (`.cw`). Both `if`s of `lStepS` are false, so the
statement is `lStepS` by `simp`. `walk_inv_aux` applies it to every round of the tour, taking
`hag` from the fact that no round before `t` gathers all agents and `hkn` from the token record
(`tok_known` / `tok_unknown`). -/
theorem lStepS_walk (G : GProto) (C k : ℕ) (s : LSt) (v : View) (hph : s.ph = 0)
    (hag : v.agents ≠ k)
    (hkn : ¬ (knownN k (wAbs k s v).L ≠ 0 ∧ 3 * knownN k (wAbs k s v).L ≤ s.τ)) :
    lStepS G C k s v = ({ wAbs k s v with τ := s.τ + 1, pend := 1 }, .cw) := by
  simp only [lStepS, hph]
  rw [if_neg hag, if_neg hkn]

/-- **One step of the learner program** `lAlg G C`: the program decodes the encoded state
(`LSt.dec`), takes the state step `lStepS` and encodes the new state again, passing the move on.
This is how `lAlg` is defined, so the statement holds by `rfl`. `rN_succ` rewrites with it, which
is what turns the blocked bit returned by `nextN` into the test on the move of `lStepS`. -/
theorem lAlg_step (G : GProto) (C k s : ℕ) (v : View) :
    (lAlg G C).step k s v = ((lStepS G C k (LSt.dec s) v).1.enc, (lStepS G C k (LSt.dec s) v).2) :=
  rfl

/-- **One step of the synchronous run**, for an agent `i` that the schedule activates (`hs`): in
round `t + 1` its state, position and blocked bit are those of round `t` after one `lStepS`, the
move being taken along the missing edge `edN` of the round by `moveResult`; the blocked bit is
`true` exactly when the agent meant to move (move `≠ .stay`) and `moveResult` leaves it on its
node. `lAlg_step` supplies the state step and the move; `walk_inv_aux` combines the three
conjuncts with its induction hypothesis to get the walk state, the walk position and the blocked
bit of the next round. -/
theorem rN_succ (G : GProto) (C : ℕ) (w : UInstance) (sch : USchedule w.k)
    (adv : KAdversary w.n w.k) (t : ℕ) (i : Fin w.k) (hs : sch t i = true) :
    (rN G C w sch adv (t + 1)).st i =
        (lStepS G C w.k (LSt.dec ((rN G C w sch adv t).st i))
          (viewOf w.start (rN G C w sch adv t) i)).1.enc ∧
      (rN G C w sch adv (t + 1)).pos i = moveResult .undirected (edN G C w sch adv t)
        ((rN G C w sch adv t).pos i) (lStepS G C w.k (LSt.dec ((rN G C w sch adv t).st i))
          (viewOf w.start (rN G C w sch adv t) i)).2 ∧
      ((rN G C w sch adv (t + 1)).blocked i = true ↔
        ((lStepS G C w.k (LSt.dec ((rN G C w sch adv t).st i))
          (viewOf w.start (rN G C w sch adv t) i)).2 ≠ .stay ∧
          moveResult .undirected (edN G C w sch adv t) ((rN G C w sch adv t).pos i)
            (lStepS G C w.k (LSt.dec ((rN G C w sch adv t).st i))
              (viewOf w.start (rN G C w sch adv t) i)).2 = (rN G C w sch adv t).pos i)) := by
  have e : rN G C w sch adv (t + 1) = (rN G C w sch adv t).nextN (lAlg G C) .undirected w.n w.k
      w.start (sch t) (edN G C w sch adv t) := rfl
  rw [e]
  have hl : (sch t i && !(lAlg G C).halted w.k ((rN G C w sch adv t).st i)) = true := by
    simp [hs, lAlg]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Conf.nextN]
    rw [if_pos hl]
    simp only [lAlg]
  · dsimp only [Conf.nextN]
    rw [if_pos hl]
    simp only [lAlg]
  · dsimp only [Conf.nextN]
    rw [if_pos hl, decide_eq_true_iff, lAlg_step]

/-- `k` agents on the node of `i`: all agents on one node. -/
theorem gath_of_agents {n k : ℕ} (home : Fin k → ZMod n) (c : Conf n k ℕ) (i : Fin k)
    (h : (viewOf home c i).agents = k) : Gath c := by
  have hall : ∀ j, c.pos j = c.pos i := by
    intro j
    have hc : (Finset.univ.filter fun j => c.pos j = c.pos i).card = (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact h
    exact Finset.filter_card_eq hc j (Finset.mem_univ j)
  intro a b
  rw [hall a, hall b]

/-- **The token set has one token per agent** (`k` tokens): `HsN w` is the image of the `k`
homes, and a well-formed instance (`InstanceOk`) has distinct homes, so the image has `k`
elements. These are the hypotheses of `tok_known` and `tok_unknown`, with `start_mem` for the
home of the agent itself; `walk_inv_aux` uses them to see that the recorded offset list `L` is
shorter than `k` before the agent has made `n` clockwise moves. -/
theorem HsN_card (w : UInstance) (hw : InstanceOk w) : (HsN w).card = w.k := by
  unfold HsN
  rw [Finset.card_image_of_injective _ hw.2.2.2, Finset.card_univ, Fintype.card_fin]

/-- **Every agent carries a token at its home**: the home `w.start i` is one of the elements
of the token set `HsN w`. With `HsN_card` this gives the two hypotheses of `tok_known` and
`tok_unknown` for agent `i`: the ring has exactly `k` tokens and one of them is at the start of
its walk. -/
theorem start_mem (w : UInstance) (i : Fin w.k) : w.start i ∈ HsN w :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- **The walk invariant, with the blocked bit.** -/
theorem walk_inv_aux (G : GProto) (C : ℕ) (w : UInstance) (hw : InstanceOk w)
    (sch : USchedule w.k) (adv : KAdversary w.n w.k) (hsync : ∀ t i, sch t i = true) :
    ∀ t ≤ 3 * w.n, (∀ t' < t, ¬ Gath (rN G C w sch adv t')) → ∀ i,
      (rN G C w sch adv t).st i =
        (wSt w.n w.k (HsN w) (w.start i) t (progress (edN G C w sch adv) (w.start i) (t - 1))).enc ∧
      (rN G C w sch adv t).pos i = walk (edN G C w sch adv) (w.start i) t ∧
      (rN G C w sch adv t).blocked i = decide (t ≠ 0 ∧ edN G C w sch adv (t - 1) =
        some (walk (edN G C w sch adv) (w.start i) (t - 1))) := by
  have hn3 : 3 ≤ w.n := hw.1
  have : NeZero w.n := ⟨by omega⟩
  have hone : (1 : ZMod w.n) ≠ 0 := by
    have : Fact (1 < w.n) := ⟨by omega⟩
    exact one_ne_zero
  set E := edN G C w sch adv with hE
  intro t
  induction t with
  | zero =>
    intro _ _ i
    refine ⟨?_, rfl, ?_⟩
    · show (lAlg G C).init w.k = _
      simp only [Nat.zero_sub, progress, wSt_zero]
      rfl
    · simp only [ne_eq, not_true_eq_false, false_and, decide_false]
      rfl
  | succ t ih =>
    intro ht hG i
    obtain ⟨hst, hpos, hbl⟩ := ih (by omega) (fun t' h' => hG t' (by omega)) i
    obtain ⟨e1, e2, e3⟩ := rN_succ G C w sch adv t i (hsync t i)
    set v := viewOf w.start (rN G C w sch adv t) i with hv
    set p := progress E (w.start i) t with hp
    have hag : v.agents ≠ w.k := fun h =>
      hG t (by omega) (gath_of_agents w.start _ i h)
    have habs : wAbs w.k (wSt w.n w.k (HsN w) (w.start i) t
        (progress E (w.start i) (t - 1))) v = { wSt w.n w.k (HsN w) (w.start i) t p with pend := 0 } := by
      rcases Nat.eq_zero_or_pos t with h0 | hpos0
      · subst h0
        exact wAbs_still _ _ _ _ _ _ _ (Or.inl rfl)
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hbl ⊢
        have hps : p = progress E (w.start i) s +
            if E s = some (walk E (w.start i) s) then 0 else 1 := rfl
        by_cases hb : E s = some (walk E (w.start i) s)
        · rw [hps, if_pos hb, add_zero]
          refine wAbs_still _ _ _ _ _ _ _ (Or.inr ?_)
          show (rN G C w sch adv (s + 1)).blocked i = true
          rw [hbl]
          simp [hb]
        · rw [hps, if_neg hb]
          refine wAbs_move _ _ _ _ _ _ _ (by omega) ?_ ?_
          · show (rN G C w sch adv (s + 1)).blocked i = false
            rw [hbl]
            simp [hb]
          · show decide (∃ j, w.start j = (rN G C w sch adv (s + 1)).pos i) = true ↔ _
            rw [hpos, DynamicSolver.walk_eq_add, decide_eq_true_iff]
            have e : (progress E (w.start i) (s + 1) : ℕ) = progress E (w.start i) s + 1 := by
              rw [← hp, hps, if_neg hb]
            rw [e]
            simp only [HsN, Finset.mem_image, Finset.mem_univ, true_and]
    have hkn : ¬ (knownN w.k (wAbs w.k (wSt w.n w.k (HsN w) (w.start i) t
        (progress E (w.start i) (t - 1))) v).L ≠ 0 ∧
        3 * knownN w.k (wAbs w.k (wSt w.n w.k (HsN w) (w.start i) t
          (progress E (w.start i) (t - 1))) v).L ≤
          (wSt w.n w.k (HsN w) (w.start i) t (progress E (w.start i) (t - 1))).τ) := by
      rw [habs]
      rintro ⟨h1, h2⟩
      simp only [wSt] at h1 h2
      rcases Nat.lt_or_ge p w.n with hlt | hge
      · exact h1 (tok_unknown _ _ hn3 (HsN_card w hw) (start_mem w i) p hlt)
      · rw [(tok_known _ _ hn3 (HsN_card w hw) (start_mem w i) p hge).1] at h2
        omega
    have hstep := lStepS_walk G C w.k _ v (by simp [wSt]) hag hkn
    rw [hst, dec_enc] at e1 e2 e3
    rw [hstep, habs] at e1 e2 e3
    simp only at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]
      congr 1
    · rw [e2, hpos]
      rfl
    · have hne : walk E (w.start i) t + 1 ≠ walk E (w.start i) t := by
        intro h
        apply hone
        have := congrArg (· - walk E (w.start i) t) h
        simpa using this
      rw [Bool.eq_iff_iff, decide_eq_true_iff, e3, hpos, Nat.add_sub_cancel]
      unfold moveResult
      by_cases hb : E t = some (walk E (w.start i) t)
      · rw [if_pos hb]
        exact ⟨fun _ => ⟨by omega, hb⟩, fun _ => ⟨by decide, rfl⟩⟩
      · rw [if_neg hb]
        exact ⟨fun h => absurd h.2 hne, fun h => absurd h.2 hb⟩

/-- **The walk phase**: up to round `3n`, before the first round in which all agents are on one
node, every agent is in the walk state `wSt` (round `t`, `progress` up to round `t - 1`) and on
the node of its clockwise walk. -/
theorem walk_inv (G : GProto) (C : ℕ) (w : UInstance) (hw : InstanceOk w) (hk : 4 ≤ w.k)
    (sch : USchedule w.k) (adv : KAdversary w.n w.k) (hsync : ∀ t i, sch t i = true) :
    ∀ t ≤ 3 * w.n, (∀ t' < t, ¬ Gath (rN G C w sch adv t')) → ∀ i,
      (rN G C w sch adv t).st i =
        (wSt w.n w.k (HsN w) (w.start i) t (progress (edN G C w sch adv) (w.start i) (t - 1))).enc ∧
      (rN G C w sch adv t).pos i = walk (edN G C w sch adv) (w.start i) t := by
  intro t ht hG i
  obtain ⟨h1, h2, -⟩ := walk_inv_aux G C w hw sch adv hsync t ht hG i
  exact ⟨h1, h2⟩

/-- **The dichotomy** (`DynamicSelection.coalesce_after_three_n`): either all agents are on one
node in some round `g ≤ 3n` (take the first), or never up to round `3n`, and then every agent
has made at least `n` clockwise moves by round `3n`. -/
theorem walk_dichotomy (G : GProto) (C : ℕ) (w : UInstance) (hw : InstanceOk w) (hk : 4 ≤ w.k)
    (sch : USchedule w.k) (adv : KAdversary w.n w.k) (hsync : ∀ t i, sch t i = true) :
    (∃ g ≤ 3 * w.n, Gath (rN G C w sch adv g) ∧ ∀ t < g, ¬ Gath (rN G C w sch adv t)) ∨
    ((∀ t ≤ 3 * w.n, ¬ Gath (rN G C w sch adv t)) ∧
      ∀ i, w.n ≤ progress (edN G C w sch adv) (w.start i) (3 * w.n)) := by
  classical
  by_cases hex : ∃ g, g ≤ 3 * w.n ∧ Gath (rN G C w sch adv g)
  · left
    obtain ⟨hg1, hg2⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, hg1, hg2, fun t ht hGt => ?_⟩
    exact Nat.find_min hex ht ⟨by omega, hGt⟩
  · right
    have hno : ∀ t ≤ 3 * w.n, ¬ Gath (rN G C w sch adv t) := fun t ht hGt => hex ⟨t, ht, hGt⟩
    refine ⟨hno, fun i => ?_⟩
    by_contra hlt
    push_neg at hlt
    have hco := coalesce_after_three_n (by have := hw.1; omega) (edN G C w sch adv)
      (w.start i) (w.start i) hlt
    apply hno (3 * w.n) le_rfl
    have hinv := walk_inv G C w hw hk sch adv hsync (3 * w.n) le_rfl
      (fun t' h' => hno t' (by omega))
    intro a b
    rw [(hinv a).2, (hinv b).2]
    rw [← coalesce_after_three_n (by have := hw.1; omega) (edN G C w sch adv) (w.start i)
      (w.start a) hlt, ← coalesce_after_three_n (by have := hw.1; omega) (edN G C w sch adv)
      (w.start i) (w.start b) hlt]

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LWalk
