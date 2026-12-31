module

public import MobilityMatters.Theorems.GridTwoRobotsCentre

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false

/-!
# The strip lemma, part 1: facts on the line system of Lemma 4

**Linkage to the survey (artifact audit, hub task 329).**  Class: a supporting lemma file of the
chain to `GridTwoRobotsTheorem` (row `open_grid_fsync_stop_exploration_luminous_0`); imported by
`GridTwoRobotsStripDepth`.  Proves no row itself.  Reachable (root import).

Building block for `StripNS` (Lemmas 5 and 6 of `proof/grid-two-robots.md`).  The line system
of `GridTwoRobotsCentre.lean` (`ev`, `relStep`, `dsum`, `kap`) describes a pair of robots on an
oriented axis.  Here:

* **Orientation** (`negS`, `ev_negS`, `kap_negS`): reversing the axis negates the
  displacements and the position of the next pivot.
* **Towers** (`kap_tower`): a tower stays in place until its event, so its next pivot is its
  own node.
* **Linearity and rebasing** (`kap_lin`, `kap_relStep`): the next pivot is an affine function
  of the start position, and does not change along a deterministic stretch.
* **Events now** (`kap_now`): at an event the next pivot is the current pivot.
-/

namespace MobilityMatters.Theorems.GridTwoRobotsStripLine

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir syms nbrPos Move)
open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsCentre

section Line
variable {k : ℕ} (rule : GView k → Fin k × Move)

/-- The same pair on the reversed axis. -/
def negS (s : St k) : St k := (s.1, s.2.1, ⟨2 - s.2.2.val, by omega⟩)

lemma rz_negS (s : St k) : rz (negS s) = -rz s := by
  unfold negS rz; have := s.2.2.isLt; simp only; push_cast [Nat.cast_sub (by omega : s.2.2.val ≤ 2)]
  ring

lemma negS_negS (s : St k) : negS (negS s) = s := by
  obtain ⟨a, b, f⟩ := s
  simp only [negS, Prod.mk.injEq, true_and]
  ext; simp only; have := f.isLt; omega

lemma view0_negS (s : St k) : view0 (negS s) = view0 s := by
  simp only [view0, rz_negS, neg_eq_zero]; rfl

lemma view1_negS (s : St k) : view1 (negS s) = view1 s := by
  simp only [view1, rz_negS, neg_eq_zero]; rfl

lemma act0_negS (s : St k) : act0 rule (negS s) = act0 rule s := by
  unfold act0; rw [view0_negS]

lemma act1_negS (s : St k) : act1 rule (negS s) = act1 rule s := by
  unfold act1; rw [view1_negS]

lemma lm_neg (σ : ℤ) (mv : Move) : lm (-σ) mv = (lm σ mv).map (fun d => -d) := by
  cases mv with
  | stay => simp [lm]
  | step dd =>
    simp only [lm, neg_eq_zero]
    split_ifs <;> simp

lemma mv0_negS (s : St k) : mv0 rule (negS s) = (mv0 rule s).map (fun d => -d) := by
  unfold mv0; rw [act0_negS, rz_negS, lm_neg]

lemma mv1_negS (s : St k) : mv1 rule (negS s) = (mv1 rule s).map (fun d => -d) := by
  unfold mv1; rw [act1_negS, rz_negS, ← lm_neg]

lemma mkR_neg (x : ℤ) (h1 : -1 ≤ x) (h2 : x ≤ 1) : (mkR (-x)).val = 2 - (mkR x).val := by
  unfold mkR
  rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with rfl | rfl | rfl <;> simp

/-- The event of a state on the reversed axis. -/
def negEv : Ev k → Ev k
  | .det s' d => .det (negS s') (-d)
  | e => e

lemma ev_negS (s : St k) : ev rule (negS s) = negEv (ev rule s) := by
  unfold ev
  rw [mv0_negS, mv1_negS, act0_negS, act1_negS, rz_negS]
  have hr := rz_range s
  cases h0 : mv0 rule s with
  | none =>
    cases h1 : mv1 rule s with
    | none => rfl
    | some d1 =>
      simp only [Option.map_some, Option.map_none]
      by_cases hc : rz s + d1 = 0
      · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hc)]; rfl
      · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hc)]; rfl
  | some d0 =>
    have r0 := lm_range _ _ _ h0
    cases h1 : mv1 rule s with
    | none =>
      simp only [Option.map_some, Option.map_none]
      by_cases hc : d0 = rz s
      · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hc)]; rfl
      · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hc)]; rfl
    | some d1 =>
      have r1 := lm_range _ _ _ h1
      simp only [Option.map_some]
      by_cases hc : -1 ≤ rz s + d1 - d0 ∧ rz s + d1 - d0 ≤ 1
      · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hc)]
        simp only [negEv, negS, Ev.det.injEq, Prod.mk.injEq, true_and, and_true]
        ext
        simp only
        rw [show -rz s + -d1 - -d0 = -(rz s + d1 - d0) by ring, mkR_neg _ hc.1 hc.2]
      · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hc)]; rfl

lemma isDet_negS (s : St k) : isDet rule (negS s) = isDet rule s := by
  unfold isDet; rw [ev_negS]; cases ev rule s <;> rfl

lemma relStep_negS (s : St k) : relStep rule (negS s) = negS (relStep rule s) := by
  unfold relStep; rw [ev_negS]; cases ev rule s <;> rfl

lemma disp_negS (s : St k) : disp rule (negS s) = -disp rule s := by
  unfold disp; rw [ev_negS]; cases ev rule s <;> simp [negEv]

lemma relIter_negS (s : St k) : ∀ n, relIter rule n (negS s) = negS (relIter rule n s) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [relIter_succ, relIter_succ, ih, relStep_negS]

lemma dsum_negS (s : St k) : ∀ n, dsum rule (negS s) n = -dsum rule s n := by
  intro n
  induction n with
  | zero => simp [dsum]
  | succ n ih => simp only [dsum]; rw [ih, relIter_negS, disp_negS]; ring

lemma hasEv_negS (s : St k) : HasEv rule (negS s) ↔ HasEv rule s := by
  unfold HasEv
  simp only [relIter_negS, isDet_negS]

lemma pivotOf_negS (s : St k) (x : ℤ) : pivotOf rule (negS s) (-x) = -pivotOf rule s x := by
  unfold pivotOf; rw [ev_negS]
  cases h : ev rule s with
  | det s' d => rfl
  | turn b s' => cases b <;> simp [negEv, rz_negS] <;> ring
  | iso => rfl

/-- The first event of a state, when it has one. -/
lemma find_char (s : St k) (h : HasEv rule s) (n : ℕ) (hn : isDet rule (relIter rule n s) = false)
    (hmin : ∀ m < n, isDet rule (relIter rule m s) = true) : Nat.find h = n := by
  apply le_antisymm (Nat.find_min' h hn)
  by_contra hlt
  push Not at hlt
  have := hmin _ hlt
  rw [Nat.find_spec h] at this
  exact absurd this (by simp)

lemma find_spec' (s : St k) (h : HasEv rule s) :
    isDet rule (relIter rule (Nat.find h) s) = false ∧
      ∀ m < Nat.find h, isDet rule (relIter rule m s) = true := by
  refine ⟨Nat.find_spec h, fun m hm => ?_⟩
  have := Nat.find_min h hm
  simpa using this

lemma kap_eq (s : St k) (x : ℤ) (h : HasEv rule s) :
    kap rule s x = pivotOf rule (relIter rule (Nat.find h) s) (x + dsum rule s (Nat.find h)) := by
  unfold kap; rw [dif_pos h]

lemma kap_negS (s : St k) (x : ℤ) (h : HasEv rule s) :
    kap rule (negS s) (-x) = -kap rule s x := by
  have h' := (hasEv_negS rule s).mpr h
  rw [kap_eq rule _ _ h', kap_eq rule _ _ h]
  have hf : Nat.find h' = Nat.find h := by
    obtain ⟨e1, e2⟩ := find_spec' rule s h
    apply find_char rule _ h'
    · rw [relIter_negS, isDet_negS]; exact e1
    · intro m hm; rw [relIter_negS, isDet_negS]; exact e2 m hm
  rw [hf, relIter_negS, dsum_negS, show -x + -dsum rule s (Nat.find h) =
    -(x + dsum rule s (Nat.find h)) by ring, pivotOf_negS]

lemma pivotOf_lin (s : St k) (x : ℤ) : pivotOf rule s x = x + pivotOf rule s 0 := by
  unfold pivotOf; split <;> ring

/-- **The next pivot is affine in the start position.** -/
lemma kap_lin (s : St k) (x : ℤ) (h : HasEv rule s) : kap rule s x = x + kap rule s 0 := by
  rw [kap_eq rule _ _ h, kap_eq rule _ _ h, pivotOf_lin, pivotOf_lin rule _ (0 + _)]; ring

/-- A tower does not move until its event. -/
lemma tower_step (s : St k) (h : rz s = 0) : rz (relStep rule s) = 0 ∧ disp rule s = 0 := by
  unfold relStep disp
  cases he : ev rule s with
  | det s' d =>
    obtain ⟨d1, hm0, hm1, hr1, hr2, rfl⟩ := ev_det rule s he
    have r0 := lm_range _ _ _ hm0
    have r1 := lm_range _ _ _ hm1
    rw [h] at r0 r1
    have hd : d = 0 := by omega
    have hd1 : d1 = 0 := by omega
    subst hd hd1
    refine ⟨?_, rfl⟩
    rw [rz_mkR _ _ _ hr1 hr2, h]; ring
  | turn b s' => exact ⟨h, rfl⟩
  | iso => exact ⟨h, rfl⟩

lemma tower_iter (s : St k) (h : rz s = 0) :
    ∀ n, rz (relIter rule n s) = 0 ∧ dsum rule s n = 0 := by
  intro n
  induction n with
  | zero => exact ⟨h, rfl⟩
  | succ n ih =>
    have := tower_step rule _ ih.1
    refine ⟨by rw [relIter_succ]; exact this.1, ?_⟩
    simp only [dsum]; rw [ih.2, this.2]; ring

/-- **The next pivot of a tower is its own node.** -/
lemma kap_tower (s : St k) (h : rz s = 0) (hev : HasEv rule s) (x : ℤ) : kap rule s x = x := by
  rw [kap_eq rule _ _ hev]
  obtain ⟨h1, h2⟩ := tower_iter rule s h (Nat.find hev)
  rw [h2, add_zero]
  unfold pivotOf; split <;> simp [h1]

lemma relIter_succ' (n : ℕ) (s : St k) :
    relIter rule (n + 1) s = relIter rule n (relStep rule s) := by
  unfold relIter; rw [Function.iterate_succ_apply]

lemma dsum_succ' (s : St k) : ∀ n, dsum rule s (n + 1) = disp rule s + dsum rule (relStep rule s) n := by
  intro n
  induction n with
  | zero => simp [dsum, relIter]
  | succ n ih =>
    rw [dsum, ih, dsum, relIter_succ']; ring

/-- **The next pivot does not change along a deterministic stretch.** -/
lemma kap_relStep (s : St k) (hd : isDet rule s = true) :
    (HasEv rule (relStep rule s) ↔ HasEv rule s) ∧
      ∀ x, HasEv rule s → kap rule (relStep rule s) (x + disp rule s) = kap rule s x := by
  have hiff : HasEv rule (relStep rule s) ↔ HasEv rule s := by
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n + 1, by rw [relIter_succ']; exact hn⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero => simp [relIter] at hn; rw [hd] at hn; exact absurd hn (by simp)
      | succ n => exact ⟨n, by rw [← relIter_succ']; exact hn⟩
  refine ⟨hiff, fun x h => ?_⟩
  have h' := hiff.mpr h
  obtain ⟨e1, e2⟩ := find_spec' rule s h
  have hpos : Nat.find h ≠ 0 := by
    intro h0; rw [h0] at e1; simp [relIter] at e1; rw [hd] at e1; exact absurd e1 (by simp)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find h = n + 1 := ⟨Nat.find h - 1, by omega⟩
  have hf : Nat.find h' = n := by
    apply find_char rule _ h'
    · rw [← relIter_succ', ← hn]; exact e1
    · intro m hm; rw [← relIter_succ']; exact e2 _ (by omega)
  rw [kap_eq rule _ _ h', kap_eq rule _ _ h, hf, hn, relIter_succ', dsum_succ']
  congr 1; ring

/-- **At an event, the next pivot is the current pivot.** -/
lemma kap_now (s : St k) (hd : isDet rule s = false) (x : ℤ) :
    HasEv rule s ∧ kap rule s x = pivotOf rule s x := by
  have h : HasEv rule s := ⟨0, by simpa [relIter] using hd⟩
  refine ⟨h, ?_⟩
  have hf : Nat.find h = 0 := find_char rule s h 0 (by simpa [relIter] using hd)
    (fun m hm => absurd hm (Nat.not_lt_zero m))
  rw [kap_eq rule _ _ h, hf]; simp [relIter, dsum]

end Line

end MobilityMatters.Theorems.GridTwoRobotsStripLine

#print axioms MobilityMatters.Theorems.GridTwoRobotsStripLine.kap_negS
#print axioms MobilityMatters.Theorems.GridTwoRobotsStripLine.kap_relStep
#print axioms MobilityMatters.Theorems.GridTwoRobotsStripLine.kap_tower
