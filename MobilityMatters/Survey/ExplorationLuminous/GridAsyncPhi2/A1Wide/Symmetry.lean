module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Defs

@[expose] public section

/-! Bramas2026AsyncGrid §4.1: A1 commutes with the quarter turn `rho` of the grid (common chirality, rules applied in all four rotations). -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

namespace A1W

open MobilityMatters.Assemble.GridEgo

theorem rho_injective (a : ℕ) : Function.Injective (rho a) := by
  intro p q h
  simp only [rho, Prod.mk.injEq] at h
  exact Prod.ext (by omega) h.1

theorem inG_rho (a b : ℕ) (q : ℤ × ℤ) : inG b a (rho a q) ↔ inG a b q := by
  obtain ⟨x, y⟩ := q
  simp only [inG, rho]
  omega

theorem rho_add_qRot (a : ℕ) (p d : ℤ × ℤ) : rho a p + d = rho a (p + qRot d) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := d
  refine Prod.ext ?_ ?_
  · simp [rho, qRot]
  · simp [rho, qRot]; ring

theorem win_rho (a b : ℕ) (C : Finset (ℤ × ℤ)) (p d : ℤ × ℤ) :
    win b a (C.image (rho a)) (rho a p) d = win a b C p (qRot d) := by
  unfold win
  simp only [rho_add_qRot, (rho_injective a).mem_finset_image, inG_rho]

theorem hits_rho (a b : ℕ) (C : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    hits b a (C.image (rho a)) (rho a p) =
      dirs4.filter fun u => ruleHit (win a b C p) (qRot u) := by
  have hw : win b a (C.image (rho a)) (rho a p) = fun d => win a b C p (qRot d) :=
    funext (win_rho a b C p)
  unfold hits
  rw [hw]
  apply List.filter_congr
  intro u _
  exact (ruleHit_qRot _ _).symm

theorem filter_rot_nil (f : ℤ × ℤ → Bool) :
    (dirs4.filter fun u => f (qRot u)) = [] ↔ dirs4.filter f = [] := by
  have e1 : qRot (1, 0) = (0, 1) := by simp [qRot]
  have e2 : qRot (0, 1) = (-1, 0) := by simp [qRot]
  have e3 : qRot (-1, 0) = (0, -1) := by simp [qRot]
  have e4 : qRot (0, -1) = (1, 0) := by simp [qRot]
  simp only [dirs4, List.filter_cons, List.filter_nil, e1, e2, e3, e4]
  cases f (1, 0) <;> cases f (0, 1) <;> cases f (-1, 0) <;> cases f (0, -1) <;> simp

theorem filter_rot_single (f : ℤ × ℤ → Bool) (u : ℤ × ℤ) :
    (dirs4.filter fun u => f (qRot u)) = [u] ↔ dirs4.filter f = [qRot u] := by
  have e1 : qRot (1, 0) = (0, 1) := by simp [qRot]
  have e2 : qRot (0, 1) = (-1, 0) := by simp [qRot]
  have e3 : qRot (-1, 0) = (0, -1) := by simp [qRot]
  have e4 : qRot (0, -1) = (1, 0) := by simp [qRot]
  obtain ⟨x, y⟩ := u
  simp only [dirs4, List.filter_cons, List.filter_nil, e1, e2, e3, e4]
  cases f (1, 0) <;> cases f (0, 1) <;> cases f (-1, 0) <;> cases f (0, -1) <;>
    simp [qRot] <;> omega

theorem hits_rho_nil (a b : ℕ) (C : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    hits b a (C.image (rho a)) (rho a p) = [] ↔ hits a b C p = [] := by
  rw [hits_rho, filter_rot_nil]; rfl

theorem hits_rho_single (a b : ℕ) (C : Finset (ℤ × ℤ)) (p u : ℤ × ℤ) :
    hits b a (C.image (rho a)) (rho a p) = [u] ↔ hits a b C p = [qRot u] := by
  rw [hits_rho, filter_rot_single]; rfl

theorem step1_rho (a b : ℕ) (C : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    step1 b a (C.image (rho a)) (rho a p) = rho a (step1 a b C p) := by
  unfold step1
  by_cases h : ∃ u, hits a b C p = [u]
  · obtain ⟨u, hu⟩ := h
    have h' : hits b a (C.image (rho a)) (rho a p) = [qRotInv u] := by
      rw [hits_rho_single, GFrame.qRot_qRotInv]; exact hu
    rw [hu, h']
    show rho a p + qRotInv u = rho a (p + u)
    rw [rho_add_qRot, GFrame.qRot_qRotInv]
  · have hn : ∀ u, hits a b C p ≠ [u] := fun u hu => h ⟨u, hu⟩
    have hn' : ∀ u, hits b a (C.image (rho a)) (rho a p) ≠ [u] := by
      intro u hu
      exact hn _ ((hits_rho_single a b C p u).1 hu)
    generalize hits b a (C.image (rho a)) (rho a p) = L' at hn' ⊢
    generalize hits a b C p = L at hn ⊢
    rcases L' with _ | ⟨u, _ | ⟨v, l⟩⟩ <;> rcases L with _ | ⟨w, _ | ⟨z, m⟩⟩ <;>
      first | rfl | exact absurd rfl (hn' _) | exact absurd rfl (hn _)

/-- The abstract step commutes with the quarter turn of the grid. -/
theorem nxt_rho (a b : ℕ) (C : Finset (ℤ × ℤ)) :
    nxt b a (C.image (rho a)) = (nxt a b C).image (rho a) := by
  unfold nxt
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro p _
  exact step1_rho a b C p

/-- A configuration with a unique enabled robot keeps this property after the quarter turn. -/
theorem good_rho (a b : ℕ) (C : Finset (ℤ × ℤ)) (h : Good a b C) :
    Good b a (C.image (rho a)) := by
  obtain ⟨hc, hin, p, hp, u, hu, hpu, hpC, hq⟩ := h
  refine ⟨by rw [Finset.card_image_of_injective _ (rho_injective a)]; exact hc, ?_,
    rho a p, Finset.mem_image_of_mem _ hp, qRotInv u, ?_, ?_, ?_, ?_⟩
  · intro q hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    exact (inG_rho a b q).2 (hin q hq)
  · rw [hits_rho_single, GFrame.qRot_qRotInv]; exact hu
  · rw [rho_add_qRot, GFrame.qRot_qRotInv, inG_rho]; exact hpu
  · rw [rho_add_qRot, GFrame.qRot_qRotInv, (rho_injective a).mem_finset_image]; exact hpC
  · intro q' hq' hne
    obtain ⟨q, hqC, rfl⟩ := Finset.mem_image.1 hq'
    rw [hits_rho_nil]
    exact hq q hqC (fun e => hne (by rw [e]))

theorem run_rho (a b : ℕ) (C : Finset (ℤ × ℤ)) (n : ℕ) :
    run b a (C.image (rho a)) n = (run a b C n).image (rho a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, nxt_rho]

/-- Sequential runs are carried by the quarter turn. -/
theorem reach_rho (a b : ℕ) (C : Finset (ℤ × ℤ)) (n : ℕ) (C' : Finset (ℤ × ℤ))
    (h : Reach a b C n C') : Reach b a (C.image (rho a)) n (C'.image (rho a)) := by
  obtain ⟨hg, hr⟩ := h
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [run_rho]; exact good_rho a b _ (hg m hm)
  · rw [run_rho, hr]

end A1W

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
