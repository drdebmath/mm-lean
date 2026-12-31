module

public import MobilityMatters.Survey.Gathering.NakaiLineLive

@[expose] public section

/-!
# Nakai et al., three robots: stage 1, stage 2 and the return to S end

`proof/gathering-lights-async.md` §8, step 3.  In a fair run of the one-dimensional model, the
modes `C1` (`C1_ends`), `C3a` (`C3a_ends`) and `C2` (`C2_ends`, with the hand-over to `GPa`) cannot
last forever.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

variable {s s' : S1} {i : Fin 3}

/-- A colour changes only by a *Compute* of its robot, to the held colour. -/
theorem c_step (hs : Step1 s s') (i : Fin 3) :
    s'.c i = s.c i ∨ ∃ w d, s.ph i = .pend w d ∧ s'.c i = w := by
  cases h : s.ph i with
  | idle => rcases step_idle hs h with ⟨-, -, e⟩ | ⟨-, -, -, e⟩ <;> exact Or.inl e
  | pend w d =>
    rcases step_pend hs h with ⟨-, -, e⟩ | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr ⟨w, d, rfl, e⟩
  | mv y => rcases step_mv hs h with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> exact Or.inl e

/-- A robot that does not move keeps its position across a step. -/
theorem x_step_stat (hs : Step1 s s') (hst : Stat s i) : s'.x i = s.x i := by
  cases h : s.ph i with
  | idle => rcases step_idle hs h with ⟨-, e, -⟩ | ⟨-, -, e, -⟩ <;> exact e
  | pend w d => rcases step_pend hs h with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> exact e
  | mv y =>
    have hy := hst y h
    rcases step_mv hs h with ⟨-, -, e⟩ | ⟨-, -, e⟩
    · rw [hy] at e; exact uIcc_self_eq e
    · rw [e, hy]

/-- If a property of each robot persists from `T` on and each robot gets it after `T`, then at
some time after `T` every robot has it. -/
theorem eventually_all (Pr : ℕ → Fin 3 → Prop) (T : ℕ) (hp : ∀ t ≥ T, ∀ i, Pr t i → Pr (t + 1) i)
    (he : ∀ i, ∃ t ≥ T, Pr t i) : ∃ T' ≥ T, ∀ i, Pr T' i := by
  choose t ht hP using he
  have hall : ∀ i, ∀ u ≥ t i, Pr u i := by
    intro i u hu
    induction u, hu using Nat.le_induction with
    | base => exact hP i
    | succ u hu ih => exact hp u (by have := ht i; omega) i ih
  refine ⟨max (t 0) (max (t 1) (t 2)), by have := ht 0; omega, fun i => hall i _ ?_⟩
  fin_cases i <;> simp

/-! ## The outcome of an M robot that stays M in stage 2 -/

/-- Suppose no robot shows S in `cf`, robot `i` shows M, and its outcome `lumi1 cf i b` keeps the
colour M. Then the robots that show E are all on one point `e`, and there is at least one of them.
Used in `C2_ends`. -/
theorem eval_C2_M {cf : Cf1} (hnS : ∀ j, (cf j).2 ≠ cS) (hi : (cf i).2 = cM) (b : Bool)
    (hw : (lumi1 cf i b).1 = cM) : ∃ e, ptsOf cf cE = {e} := by
  rcases colset1_cases cf with ⟨⟨j, hj⟩, -⟩ | ⟨-, -, -, hc⟩ | ⟨-, hM, -⟩ | ⟨⟨j, hj⟩, -⟩ |
    ⟨⟨j, hj⟩, -⟩ | ⟨-, -, -, hc⟩ | ⟨⟨j, hj⟩, -⟩
  · exact absurd hj (hnS j)
  · rw [lumi1_M hc] at hw; exact absurd hw cM_ne_cE'.symm
  · exact absurd ⟨i, hi⟩ hM
  · exact absurd hj (hnS j)
  · exact absurd hj (hnS j)
  · rw [lumi1_ME hc] at hw
    by_cases h1 : num1 cf cE = 1 ∧ 2 ≤ (occ1 cf).card
    · rw [num1_eq] at h1; exact Finset.card_eq_one.1 h1.1
    · rw [if_neg h1, if_pos hi] at hw; exact absurd hw cM_ne_cE'.symm
  · exact absurd hj (hnS j)

/-! ## Along a run -/

variable {s : ℕ → S1} (hR : IsRun1 s)
include hR

/-- The colour of a robot at the end of a cycle started at an idle time. -/
theorem cycle_colour (t : ℕ) (h : (s t).ph i = .idle) :
    ∃ l a b, t ≤ l ∧ l < a + 1 ∧ (s l).c i = (s t).c i ∧ (s l).x i = (s t).x i ∧
      (s (a + 1)).c i = (lumi1 (cur1 (s l)) i b).1 := by
  obtain ⟨l, c, a, b, y, hl, hlc, hca, hxc, -, -, -, -, -, ha2, -⟩ := cycle_from_idle hR t h
  obtain ⟨e1, e2⟩ := hxc l hl (by omega)
  exact ⟨l, a, b, hl, by omega, e2, e1, ha2⟩

/-- **Stage 1 ends.** -/
theorem C1_ends {P Q : ℝ} {d : Bool} {T : ℕ} (hI : ∀ t ≥ T, InvC1 P Q d (s t)) : False := by
  have hp : ∀ t ≥ T, ∀ i, (s t).c i ≠ cS → (s (t + 1)).c i ≠ cS := by
    intro t ht i hi
    rcases c_step (hR.step t) i with e | ⟨w, d', h0, e⟩
    · rw [e]; exact hi
    · have hM : (s t).c i = cM := by
        rcases col3 ((s t).c i) with h1 | h1 | h1
        · exact absurd h1 hi
        · exact h1
        · exact absurd h1 ((hI t ht).noE i)
      rw [e, ((hI t ht).mPend i hM w d' h0).1]; decide
  have he : ∀ i, ∃ t ≥ T, (s t).c i ≠ cS := by
    intro i
    obtain ⟨t₀, ht₀, hidle⟩ := to_idle hR i T
    by_cases h0 : (s t₀).c i = cS
    · obtain ⟨l, a, b, hl, hla, hcl, -, hca⟩ := cycle_colour hR t₀ hidle
      have h := hI l (by omega)
      have ev := eval_C1 (cf := cur1 (s l)) h.lt h.noE h.someS h.sPos h.inI h.allS i b
      refine ⟨a + 1, by omega, ?_⟩
      rw [hca]
      rcases ev.1 (by rw [cur1_snd, hcl, h0]) with e | ⟨e, -⟩ <;> rw [e]
      · exact cS_ne_cM'.symm
      · exact cS_ne_cE'.symm
    · exact ⟨t₀, ht₀, h0⟩
  obtain ⟨T', hT', hall⟩ := eventually_all _ T hp he
  obtain ⟨k, hk⟩ := (hI T' hT').someS
  exact hall k hk

/-- **The return to S ends.** -/
theorem C3a_ends {P Q : ℝ} {d : Bool} {T : ℕ} (hI : ∀ t ≥ T, InvC3a P Q d (s t)) : False := by
  have hp : ∀ t ≥ T, ∀ i, (s t).c i = cS → (s (t + 1)).c i = cS := by
    intro t ht i hi
    rcases c_step (hR.step t) i with e | ⟨w, d', h0, e⟩
    · rw [e]; exact hi
    · rw [e]; exact ((hI t ht).pend i w d' h0).2.2 hi
  have he : ∀ i, ∃ t ≥ T, (s t).c i = cS := by
    intro i
    obtain ⟨t₀, ht₀, hidle⟩ := to_idle hR i T
    obtain ⟨l, a, b, hl, hla, -, -, hca⟩ := cycle_colour hR t₀ hidle
    have h := hI l (by omega)
    refine ⟨a + 1, by omega, ?_⟩
    rw [hca, eval_C3a (cf := cur1 (s l)) h.noM h.someE h.two i b]
  obtain ⟨T', hT', hall⟩ := eventually_all _ T hp he
  obtain ⟨k, hk⟩ := (hI T' hT').someE
  rw [hall k] at hk; exact absurd hk (by decide)

/-- In stage 2, an E robot stays E where it is. -/
theorem C2_E_persist {P Q : ℝ} {d : Bool} {T : ℕ} (hI : ∀ t ≥ T, InvC2 P Q d (s t)) :
    ∀ t ≥ T, ∀ k, (s t).c k = cE → (s (t + 1)).c k = cE ∧ (s (t + 1)).x k = (s t).x k := by
  intro t ht k hk
  refine ⟨?_, x_step_stat (hR.step t) ((hI t ht).eStat k hk)⟩
  rcases c_step (hR.step t) k with e | ⟨w, d', h0, e⟩
  · rw [e]; exact hk
  · rw [e]; exact ((hI t ht).ePend k hk w d' h0).1

/-- If the stage 2 invariant `InvC2 P Q d` holds at every time from `T` on, then a robot `k` that
shows E at some time `t ≥ T` shows E and keeps its position at every later time `u ≥ t`. This is
`C2_E_persist` iterated; used in `C2_ends`. -/
theorem C2_E_persist' {P Q : ℝ} {d : Bool} {T : ℕ} (hI : ∀ t ≥ T, InvC2 P Q d (s t)) :
    ∀ t ≥ T, ∀ k, (s t).c k = cE → ∀ u ≥ t, (s u).c k = cE ∧ (s u).x k = (s t).x k := by
  intro t ht k hk u hu
  induction u, hu using Nat.le_induction with
  | base => exact ⟨hk, rfl⟩
  | succ u hu ih =>
    obtain ⟨e1, e2⟩ := C2_E_persist hR hI u (by omega) k ih.1
    exact ⟨e1, e2.trans ih.2⟩

/-- **Stage 2 ends** (or hands over to `GPa`): if it lasts forever, `GPaCond` holds at some time. -/
theorem C2_ends {P Q : ℝ} {d : Bool} {T : ℕ} (hI : ∀ t ≥ T, InvC2 P Q d (s t)) :
    ∃ t ≥ T, GPaCond (s t) := by
  -- an M robot stays M forever
  have hp : ∀ t ≥ T, ∀ i, (s t).c i ≠ cM → (s (t + 1)).c i ≠ cM := by
    intro t ht i hi
    have hE : (s t).c i = cE := by
      rcases col3 ((s t).c i) with h1 | h1 | h1
      · exact absurd h1 ((hI t ht).noS i)
      · exact absurd h1 hi
      · exact h1
    rw [(C2_E_persist hR hI t ht i hE).1]; decide
  obtain ⟨i, hiM⟩ : ∃ i, ∀ t ≥ T, (s t).c i = cM := by
    by_contra hno
    push_neg at hno
    obtain ⟨T', hT', hall⟩ := eventually_all _ T hp (fun i => by
      obtain ⟨t, ht, h⟩ := hno i; exact ⟨t, ht, h⟩)
    obtain ⟨k, hk⟩ := (hI T' hT').someM
    exact hall k hk
  -- at every look of `i` after `T`, the E points are one point
  have hlook : ∀ t ≥ T, ∃ l ≥ t, ∃ e, ptsOf (cur1 (s l)) cE = {e} := by
    intro t ht
    obtain ⟨t₀, ht₀, hidle⟩ := to_idle hR i t
    obtain ⟨l, a, b, hl, hla, hcl, -, hca⟩ := cycle_colour hR t₀ hidle
    refine ⟨l, by omega, eval_C2_M (fun j => (hI l (by omega)).noS j) (by rw [cur1_snd]; exact hiM l (by omega)) b ?_⟩
    rw [← hca]; exact hiM (a + 1) (by omega)
  obtain ⟨l₁, hl₁, g, hg⟩ := hlook T le_rfl
  obtain ⟨e₀, he₀, hxe₀⟩ := mem_ptsOf.1 (show g ∈ ptsOf (cur1 (s l₁)) cE by rw [hg]; simp)
  -- every E robot after `l₁` is on `g`
  have hA : ∀ t ≥ l₁, ∀ k, (s t).c k = cE → (s t).x k = g := by
    intro t ht k hk
    by_contra hne
    obtain ⟨l₂, hl₂, e, he⟩ := hlook t (by omega)
    have h1 := C2_E_persist' hR hI t (by omega) k hk l₂ hl₂
    have h2 := C2_E_persist' hR hI l₁ hl₁ e₀ he₀ l₂ (by omega)
    have m1 : (s t).x k ∈ ptsOf (cur1 (s l₂)) cE := mem_ptsOf.2 ⟨k, h1.1, h1.2⟩
    have m2 : g ∈ ptsOf (cur1 (s l₂)) cE := mem_ptsOf.2 ⟨e₀, h2.1, by rw [cur1_fst, h2.2]; exact hxe₀⟩
    rw [he, Finset.mem_singleton] at m1 m2
    exact hne (m1.trans m2.symm)
  -- no M robot off `g` will write E
  have hB : ∀ t ≥ l₁, ∀ k, (s t).c k = cM → PendIs (s t) k (fun w _ => w = cE → (s t).x k = g) := by
    intro t ht k hk w d' h0 hw
    obtain ⟨c, hc, -, hc1, hc2, -⟩ := pend_comp hR t h0
    rw [← hc2]; exact hA (c + 1) (by omega) k (by rw [hc1, hw])
  refine ⟨l₁, hl₁, ⟨e₀, he₀⟩, fun k hk => ?_, fun k hk => ?_⟩
  · rw [ePos_eq ⟨e₀, he₀⟩ (hA l₁ le_rfl)]; exact hA l₁ le_rfl k hk
  · rw [ePos_eq ⟨e₀, he₀⟩ (hA l₁ le_rfl)]; exact hB l₁ le_rfl k hk

end MobilityMatters.Survey.Gathering.Nakai
