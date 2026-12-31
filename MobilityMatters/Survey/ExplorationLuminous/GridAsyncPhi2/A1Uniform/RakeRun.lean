module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Uniform.Wide

@[expose] public section

/-!
# The rake in global coordinates (hub task #3120, piece #3121)

`gRake a b P i` is the displacement that the rake rule `A1U.rakeRule` (A1Uniform/Narrow.lean)
gives the robot `i` of the configuration `P` (axial coordinates), with the robot's view read in
global directions: `0` for stay, a unit vector for a step.  `rake_run` is the abstract run of the
rake: under a fair schedule, from the rake start, every robot sees a tower in every configuration
and every node of the grid is occupied infinitely often.

| Source | Lean name | Status |
| --- | --- | --- |
| Grids with a side four, the hub's rake rule, global run | `A1U.rake_run` | PROVED (#3121) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

namespace A1U

open MobilityMatters.Assemble.GridEgo

/-- A robot of the configuration `P` is on the node `q`. -/
def gOcc (P : Fin 4 → ℤ × ℤ) (q : ℤ × ℤ) : Prop :=
  ∃ j, P j = q

/-- The node `p` is on the inner ring: its four neighbours are nodes. -/
def gInner (a b : ℕ) (p : ℤ × ℤ) : Prop :=
  ∀ d : ℤ × ℤ, mNorm d = 1 → A1W.inG a b (p + d)

open Classical in
/-- `d` is the ring direction at `p` (global form of `A1U.ringCand`). -/
def gRingCand (a b : ℕ) (p d : ℤ × ℤ) : Prop :=
  mNorm d = 1 ∧
    if gInner a b p then
      A1W.inG a b (p + (d + d)) ∧ ¬ A1W.inG a b (p + (qRotInv d + qRotInv d))
    else A1W.inG a b (p + d) ∧ ¬ A1W.inG a b (p + qRotInv d)

/-- The node `q` is on the outer ring: one of its neighbours is not a node. -/
def gOnOuter (a b : ℕ) (q : ℤ × ℤ) : Prop :=
  A1W.inG a b q ∧ ∃ e : ℤ × ℤ, mNorm e = 1 ∧ ¬ A1W.inG a b (q + e)

/-- The node `p` is a corner of the grid. -/
def gCorner (a b : ℕ) (p : ℤ × ℤ) : Prop :=
  ∃ d : ℤ × ℤ, mNorm d = 1 ∧ ¬ A1W.inG a b (p + d) ∧ ¬ A1W.inG a b (p + qRot d)

open Classical in
/-- **The rake rule in global coordinates**: the displacement of robot `i` (`0` = stay). -/
noncomputable def gRake (a b : ℕ) (P : Fin 4 → ℤ × ℤ) (i : Fin 4) : ℤ × ℤ :=
  if h : ∃ d, gRingCand a b (P i) d then
    if gInner a b (P i) then
      (if gOcc P (P i + (Classical.choose h + qRotInv (Classical.choose h))) ∧
          ¬ ∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc P (P i + u)
        then Classical.choose h else 0)
    else if gOcc P (P i + Classical.choose h) then Classical.choose h
    else if ∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc P (P i + u) ∧ gOnOuter a b (P i + u) then 0
    else if (∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc P (P i + u)) ∨ gCorner a b (P i) then
      Classical.choose h
    else 0
  else 0

/-- The robot `i` sees a tower: two robots share a node at distance at most two from it. -/
def gTowerAt (P : Fin 4 → ℤ × ℤ) (i : Fin 4) : Prop :=
  ∃ j k, j ≠ k ∧ P j = P k ∧ mNorm (P j - P i) ≤ 2


/-! ## Helpers: the two rings, indexed (hub task #3121) -/

/-- The four unit vectors. -/
theorem rr_units {d : ℤ × ℤ} (hd : mNorm d = 1) :
    d = (1, 0) ∨ d = (0, 1) ∨ d = (-1, 0) ∨ d = (0, -1) := by
  obtain ⟨x, y⟩ := d
  simp only [mNorm] at hd
  simp only [Prod.mk.injEq]
  omega

/-- The outer ring, index `K` (`-1` is the last node again), counterclockwise from `(0, 0)`. -/
def rrO (A B K : ℤ) : ℤ × ℤ :=
  if K < 0 then (0, 1)
  else if K < A - 1 then (K, 0)
  else if K < A + B - 2 then (A - 1, K - (A - 1))
  else if K < 2 * A + B - 3 then (2 * A + B - 3 - K, B - 1)
  else (0, 2 * A + 2 * B - 4 - K)

/-- The ring direction of the outer ring at index `K`. -/
def rrOD (A B K : ℤ) : ℤ × ℤ :=
  if K < 0 then (0, -1)
  else if K < A - 1 then (1, 0)
  else if K < A + B - 2 then (0, 1)
  else if K < 2 * A + B - 3 then (-1, 0)
  else (0, -1)

/-- The inner ring, index `j`, counterclockwise from `(1, 1)`. -/
def rrI (A B j : ℤ) : ℤ × ℤ :=
  if j < A - 3 then (1 + j, 1)
  else if j < A + B - 6 then (A - 2, j - A + 4)
  else if j < 2 * A + B - 9 then (2 * A + B - 8 - j, B - 2)
  else (1, 2 * A + 2 * B - 11 - j)

/-- The ring direction of the inner ring at index `j`. -/
def rrID (A B j : ℤ) : ℤ × ℤ :=
  if j < A - 3 then (1, 0)
  else if j < A + B - 6 then (0, 1)
  else if j < 2 * A + B - 9 then (-1, 0)
  else (0, -1)

/-- The outer index at which the robot of the inner ring on index `j` moves. -/
def rrM (A B j : ℤ) : ℤ :=
  if j < A - 3 then j + 2
  else if j < A + B - 6 then j + 4
  else if j < 2 * A + B - 9 then j + 6
  else j + 8

/-- The macro states of the run: the tower on outer index `K`, the inner robot on index `j`. -/
def rrValid (A B K j : ℤ) : Prop :=
  0 ≤ j ∧ j < 2 * A + 2 * B - 12 ∧ (j = 0 → -1 ≤ K) ∧ (0 < j → rrM A B (j - 1) ≤ K) ∧
    K ≤ rrM A B j

/-- The four corners of the grid. -/
def rrCornerC (A B : ℤ) (p : ℤ × ℤ) : Prop :=
  p = (0, 0) ∨ p = (A - 1, 0) ∨ p = (A - 1, B - 1) ∨ p = (0, B - 1)



theorem rr_O_bounds {A B : ℤ} {K : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (_h0 : -1 ≤ K)
    (h1 : K < 2 * A + 2 * B - 4) :
    0 ≤ (rrO A B K).1 ∧ (rrO A B K).1 < A ∧ 0 ≤ (rrO A B K).2 ∧ (rrO A B K).2 < B ∧
      ((rrO A B K).1 = 0 ∨ (rrO A B K).1 = A - 1 ∨ (rrO A B K).2 = 0 ∨
        (rrO A B K).2 = B - 1) := by
  unfold rrO; split_ifs <;> dsimp only <;> omega

theorem rr_I_bounds {A B : ℤ} {j : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (h0 : 0 ≤ j)
    (h1 : j < 2 * A + 2 * B - 12) :
    1 ≤ (rrI A B j).1 ∧ (rrI A B j).1 ≤ A - 2 ∧ 1 ≤ (rrI A B j).2 ∧ (rrI A B j).2 ≤ B - 2 := by
  unfold rrI; split_ifs <;> simp only <;> omega

theorem rr_O_next {A B : ℤ} {K : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (h0 : -1 ≤ K)
    (h1 : K < 2 * A + 2 * B - 5) : rrO A B K + rrOD A B K = rrO A B (K + 1) := by
  unfold rrO rrOD; split_ifs <;> simp only [Prod.mk_add_mk, Prod.mk.injEq, true_and] <;> omega

theorem rr_O_wrap {A B : ℤ} (_hA : 4 ≤ A) (hB : 4 ≤ B) : rrO A B (2 * A + 2 * B - 4 - 1) = rrO A B
    (-1) := by
  unfold rrO; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

theorem rr_I_next {A B : ℤ} {j : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (_h0 : 0 ≤ j)
    (h1 : j < 2 * A + 2 * B - 13) : rrI A B j + rrID A B j = rrI A B (j + 1) := by
  unfold rrI rrID; split_ifs <;> simp only [Prod.mk_add_mk, Prod.mk.injEq] <;> omega

theorem rr_I_wrap {A B : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) :
    rrI A B (2 * A + 2 * B - 12 - 1) + rrID A B (2 * A + 2 * B - 12 - 1) = rrI A B 0 := by
  unfold rrI rrID; split_ifs <;> simp only [Prod.mk_add_mk, Prod.mk.injEq, true_and] <;> omega

theorem rr_OD_unit {A B : ℤ} (K : ℤ) : mNorm (rrOD A B K) = 1 := by
  unfold rrOD; split_ifs <;> decide

theorem rr_ID_unit {A B : ℤ} (j : ℤ) : mNorm (rrID A B j) = 1 := by
  unfold rrID; split_ifs <;> decide

theorem rr_Onext_ne_I {A B : ℤ} {K j : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (_h4 : A = 4 ∨ B = 4)
    (_h0 : -1 ≤ K) (_h1 : K < 2 * A + 2 * B - 4) (hj0 : 0 ≤ j) (hj1 : j < 2 * A + 2 * B - 12) :
    rrO A B K + rrOD A B K ≠ rrI A B j := by
  unfold rrO rrOD rrI; split_ifs <;> simp only [Prod.mk_add_mk, ne_eq, Prod.mk.injEq] <;> omega

theorem rr_O_ne_succ {A B : ℤ} {K : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (h0 : -1 ≤ K)
    (h1 : K < 2 * A + 2 * B - 4) : rrO A B K ≠ rrO A B (K + 1) := by
  unfold rrO; split_ifs <;> simp only [ne_eq, Prod.mk.injEq, true_and, and_true] <;> omega

theorem rr_O_back {A B : ℤ} {K : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (h0 : -1 ≤ K)
    (h1 : K < 2 * A + 2 * B - 5) : rrO A B (K + 1) + rrOD A B (K + 1) ≠ rrO A B K := by
  unfold rrO rrOD; split_ifs <;> simp only [Prod.mk_add_mk, ne_eq, Prod.mk.injEq] <;> omega

theorem rr_M_last {A B : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (_h4 : A = 4 ∨ B = 4) :
    rrM A B (2 * A + 2 * B - 12 - 1) = 2 * A + 2 * B - 4 - 1 := by
  unfold rrM; split_ifs <;> omega

theorem rr_M_bounds {A B : ℤ} {j : ℤ} (_hA : 4 ≤ A) (_hB : 4 ≤ B) (_h4 : A = 4 ∨ B = 4) (h0 : 0 ≤ j)
    (h1 : j < 2 * A + 2 * B - 12) : 2 ≤ rrM A B j ∧ rrM A B j ≤ 2 * A + 2 * B - 5 := by
  unfold rrM; split_ifs <;> omega

theorem rr_M_mono {A B : ℤ} {j j' : ℤ} (h : j ≤ j') : rrM A B j ≤ rrM A B j' := by
  unfold rrM; split_ifs <;> omega

theorem rr_tower_dist {A B : ℤ} {K j : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (_h4 : A = 4 ∨ B = 4)
    (hv : rrValid A B K j) : mNorm (rrI A B j - rrO A B K) ≤ 2 := by
  obtain ⟨hj0, hj1, hz, hp, hm⟩ := hv
  unfold rrM at hp hm; unfold rrI rrO
  split_ifs at hp hm ⊢ <;> simp only [Prod.mk_sub_mk, mNorm] <;> omega

theorem rr_diag_ne {A B : ℤ} {K j : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (_h4 : A = 4 ∨ B = 4)
    (hv : rrValid A B K j) (hK : K < rrM A B j) :
    rrI A B j + (rrID A B j + qRotInv (rrID A B j)) ≠ rrO A B K := by
  obtain ⟨hj0, hj1, hz, hp, hm⟩ := hv
  unfold rrM at hp hm hK; unfold rrI rrID rrO
  split_ifs at hp hm hK ⊢ <;> simp only [qRotInv, Prod.mk_add_mk, ne_eq, Prod.mk.injEq] <;> omega

theorem rr_adj_or_corner {A B : ℤ} {K j : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (_h4 : A = 4 ∨ B = 4)
    (hv : rrValid A B K j) (hK : K < rrM A B j) :
    mNorm (rrO A B K - rrI A B j) = 1 ∨ rrCornerC A B (rrO A B K) := by
  obtain ⟨hj0, hj1, hz, hp, hm⟩ := hv
  unfold rrM at hp hm hK; unfold rrI rrO rrCornerC
  split_ifs at hp hm hK ⊢ <;>
    simp only [Prod.mk_sub_mk, mNorm, Prod.mk.injEq, true_and, and_true] <;> omega

theorem rr_adj_last {A B : ℤ} {K j : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (_h4 : A = 4 ∨ B = 4)
    (hv : rrValid A B K j) (hK : K + 1 = rrM A B j) : mNorm (rrO A B K - rrI A B j) = 1 := by
  obtain ⟨hj0, hj1, hz, hp, hm⟩ := hv
  unfold rrM at hp hm hK; unfold rrI rrO
  split_ifs at hp hm hK ⊢ <;> simp only [Prod.mk_sub_mk, mNorm] <;> omega

theorem rr_diag_eq {A B : ℤ} {j : ℤ} (_hA : 4 ≤ A) (_hB : 4 ≤ B) (_h4 : A = 4 ∨ B = 4) (h0 : 0 ≤ j)
    (_h1 : j < 2 * A + 2 * B - 12) :
    rrI A B j + (rrID A B j + qRotInv (rrID A B j)) = rrO A B (rrM A B j) := by
  unfold rrM rrI rrID rrO
  split_ifs <;> simp only [qRotInv, Prod.mk_add_mk, Prod.mk.injEq] <;> omega

theorem rr_M_not_adj {A B : ℤ} {j : ℤ} (_hA : 4 ≤ A) (_hB : 4 ≤ B) (_h4 : A = 4 ∨ B = 4)
    (h0 : 0 ≤ j)
    (_h1 : j < 2 * A + 2 * B - 12) : mNorm (rrO A B (rrM A B j) - rrI A B j) ≠ 1 := by
  unfold rrM rrI rrO
  split_ifs <;> simp only [Prod.mk_sub_mk, mNorm] <;> omega

theorem rr_M_not_corner {A B : ℤ} {j : ℤ} (hA : 4 ≤ A) (_hB : 4 ≤ B) (_h4 : A = 4 ∨ B = 4)
    (h0 : 0 ≤ j)
    (h1 : j < 2 * A + 2 * B - 12) : ¬ rrCornerC A B (rrO A B (rrM A B j)) := by
  unfold rrM rrO rrCornerC
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega


/-! ## Helpers: the nodes of the two rings and the rake read on them -/



theorem rr_mNorm_neg (v : ℤ × ℤ) : mNorm (-v) = mNorm v := by
  obtain ⟨x, y⟩ := v
  simp only [mNorm, Prod.neg_mk, Int.natAbs_neg]

theorem rr_mNorm_sub_comm (v w : ℤ × ℤ) : mNorm (v - w) = mNorm (w - v) := by
  rw [← neg_sub, rr_mNorm_neg]

theorem rr_unit_ne_zero {d : ℤ × ℤ} (hd : mNorm d = 1) : d ≠ 0 := by
  rintro rfl
  simp [mNorm] at hd

theorem rr_inner_of {a b : ℕ} {p : ℤ × ℤ}
    (h : 1 ≤ p.1 ∧ p.1 ≤ (a : ℤ) - 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ (b : ℤ) - 2) : gInner a b p := by
  obtain ⟨x, y⟩ := p
  intro d hd
  rcases rr_units hd with rfl | rfl | rfl | rfl <;>
    simp only [A1W.inG, Prod.mk_add_mk] at h ⊢ <;> omega

theorem rr_not_inner_of {a b : ℕ} {p : ℤ × ℤ}
    (h : p.1 = 0 ∨ p.1 = (a : ℤ) - 1 ∨ p.2 = 0 ∨ p.2 = (b : ℤ) - 1) : ¬ gInner a b p := by
  obtain ⟨x, y⟩ := p
  intro hi
  have h1 := hi (1, 0) (by decide)
  have h2 := hi (-1, 0) (by decide)
  have h3 := hi (0, 1) (by decide)
  have h4 := hi (0, -1) (by decide)
  simp only [A1W.inG, Prod.mk_add_mk] at h h1 h2 h3 h4
  omega

theorem rr_onOuter_of {a b : ℕ} {p : ℤ × ℤ} (hin : A1W.inG a b p)
    (h : p.1 = 0 ∨ p.1 = (a : ℤ) - 1 ∨ p.2 = 0 ∨ p.2 = (b : ℤ) - 1) : gOnOuter a b p := by
  refine ⟨hin, ?_⟩
  obtain ⟨x, y⟩ := p
  simp only [A1W.inG] at hin h
  rcases h with h | h | h | h
  · exact ⟨(-1, 0), by decide, by simp only [A1W.inG, Prod.mk_add_mk]; omega⟩
  · exact ⟨(1, 0), by decide, by simp only [A1W.inG, Prod.mk_add_mk]; omega⟩
  · exact ⟨(0, -1), by decide, by simp only [A1W.inG, Prod.mk_add_mk]; omega⟩
  · exact ⟨(0, 1), by decide, by simp only [A1W.inG, Prod.mk_add_mk]; omega⟩

theorem rr_not_onOuter_of {a b : ℕ} {p : ℤ × ℤ}
    (h : 1 ≤ p.1 ∧ p.1 ≤ (a : ℤ) - 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ (b : ℤ) - 2) : ¬ gOnOuter a b p := by
  rintro ⟨-, e, he, hne⟩
  exact hne (rr_inner_of h e he)

theorem rr_corner_of {a b : ℕ} {p : ℤ × ℤ} (_ha : 2 ≤ a) (_hb : 2 ≤ b) (h : rrCornerC a b p) :
    gCorner a b p := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨(-1, 0), by decide, by simp only [A1W.inG, Prod.mk_add_mk]; omega,
      by simp only [qRot, A1W.inG, Prod.mk_add_mk]; omega⟩
  · exact ⟨(0, -1), by decide, by simp only [A1W.inG, Prod.mk_add_mk]; omega,
      by simp only [qRot, A1W.inG, Prod.mk_add_mk]; omega⟩
  · exact ⟨(1, 0), by decide, by simp only [A1W.inG, Prod.mk_add_mk]; omega,
      by simp only [qRot, A1W.inG, Prod.mk_add_mk]; omega⟩
  · exact ⟨(0, 1), by decide, by simp only [A1W.inG, Prod.mk_add_mk]; omega,
      by simp only [qRot, A1W.inG, Prod.mk_add_mk]; omega⟩

theorem rr_corner_char {a b : ℕ} {p : ℤ × ℤ} (hin : A1W.inG a b p) (h : gCorner a b p) :
    rrCornerC a b p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨d, hd, h1, h2⟩ := h
  rcases rr_units hd with rfl | rfl | rfl | rfl <;>
    simp only [qRot, A1W.inG, Prod.mk_add_mk, rrCornerC, Prod.mk.injEq] at h1 h2 hin ⊢ <;> omega

theorem rr_O_cand {a b : ℕ} {K : ℤ} (ha : 4 ≤ a) (hb : 4 ≤ b) (h0 : -1 ≤ K)
    (h1 : K < 2 * (a : ℤ) + 2 * b - 4) : gRingCand a b (rrO a b K) (rrOD a b K) := by
  have hbd := rr_O_bounds (A := a) (B := b) (by exact_mod_cast ha) (by exact_mod_cast hb) h0 h1
  refine ⟨rr_OD_unit K, ?_⟩
  rw [ite_eq_right (rr_not_inner_of hbd.2.2.2.2)]
  unfold rrO rrOD
  split_ifs <;> simp only [qRotInv, A1W.inG, Prod.mk_add_mk] <;> omega

theorem rr_I_cand {a b : ℕ} {j : ℤ} (ha : 4 ≤ a) (hb : 4 ≤ b) (h0 : 0 ≤ j)
    (h1 : j < 2 * (a : ℤ) + 2 * b - 12) : gRingCand a b (rrI a b j) (rrID a b j) := by
  have hbd := rr_I_bounds (A := a) (B := b) (by exact_mod_cast ha) (by exact_mod_cast hb) h0 h1
  refine ⟨rr_ID_unit j, ?_⟩
  rw [ite_eq_left (rr_inner_of hbd)]
  unfold rrI rrID
  split_ifs <;> simp only [qRotInv, A1W.inG, Prod.mk_add_mk] <;> omega

/-- Uniqueness of the ring direction (copy of `rk_cand_unique`, A1Uniform/Narrow.lean). -/
theorem rr_cand_unique {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) {p d d' : ℤ × ℤ}
    (hp : A1W.inG a b p) (h : gRingCand a b p d) (h' : gRingCand a b p d') : d = d' := by
  obtain ⟨x, y⟩ := p
  have hu := rr_units h.1
  have hu' := rr_units h'.1
  unfold gRingCand at h h'
  by_cases hin : gInner a b (x, y)
  · have h1 := hin (1, 0) (by decide)
    have h2 := hin (-1, 0) (by decide)
    have h3 := hin (0, 1) (by decide)
    have h4 := hin (0, -1) (by decide)
    simp only [hin, ↓reduceIte] at h h'
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl | rfl <;>
      simp only [A1W.inG, qRotInv, Prod.mk_add_mk, Prod.mk.injEq] at h h' h1 h2 h3 h4 hp ⊢ <;>
      omega
  · simp only [hin, ↓reduceIte] at h h'
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl | rfl <;>
      simp only [A1W.inG, qRotInv, Prod.mk_add_mk, Prod.mk.injEq] at h h' hp ⊢ <;>
      omega

open Classical in
theorem rr_rake_outer {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) {P : Fin 4 → ℤ × ℤ} {i : Fin 4}
    {d : ℤ × ℤ}
    (hin : A1W.inG a b (P i)) (hni : ¬ gInner a b (P i)) (hc : gRingCand a b (P i) d) :
    gRake a b P i = if gOcc P (P i + d) then d
      else if ∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc P (P i + u) ∧ gOnOuter a b (P i + u) then 0
      else if (∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc P (P i + u)) ∨ gCorner a b (P i) then d
      else 0 := by
  have h : ∃ d, gRingCand a b (P i) d := ⟨d, hc⟩
  have hd : Classical.choose h = d := rr_cand_unique ha hb hin (Classical.choose_spec h) hc
  unfold gRake
  rw [dite_eq_left h, ite_eq_right hni, hd]

open Classical in
theorem rr_rake_inner {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) {P : Fin 4 → ℤ × ℤ} {i : Fin 4}
    {d : ℤ × ℤ}
    (hin : A1W.inG a b (P i)) (hi : gInner a b (P i)) (hc : gRingCand a b (P i) d) :
    gRake a b P i = if gOcc P (P i + (d + qRotInv d)) ∧
        ¬ ∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc P (P i + u) then d else 0 := by
  have h : ∃ d, gRingCand a b (P i) d := ⟨d, hc⟩
  have hd : Classical.choose h = d := rr_cand_unique ha hb hin (Classical.choose_spec h) hc
  unfold gRake
  rw [dite_eq_left h, ite_eq_left hi, hd]


/-! ## Helpers: the configurations of the run -/

/-- The configuration has the tower on outer index `K` (its front part, if any, on `K + 1`) and
the inner robot on inner index `j`. -/
def rrCfg (A B K j : ℤ) (P : Fin 4 → ℤ × ℤ) : Prop :=
  P 3 = rrI A B j ∧
    (∀ i : Fin 4, i ≠ 3 → P i = rrO A B K ∨ (K < rrM A B j ∧ P i = rrO A B (K + 1))) ∧
    ∃ i : Fin 4, i ≠ 3 ∧ P i = rrO A B K

/-- The number of tower robots on the node `q`. -/
def rrFront (P : Fin 4 → ℤ × ℤ) (q : ℤ × ℤ) : ℕ :=
  (if P 0 = q then 1 else 0) + (if P 1 = q then 1 else 0) + (if P 2 = q then 1 else 0)

/-- The invariant of the run with its progress measure `u` (three per macro step, laps `n`). -/
def rrInv (a b u : ℕ) (P : Fin 4 → ℤ × ℤ) : Prop :=
  ∃ (n : ℕ) (K j : ℤ), rrValid a b K j ∧ rrCfg a b K j P ∧
    (u : ℤ) = 3 * ((n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) + K + j + 1) +
      (rrFront P (rrO a b (K + 1)) : ℤ)

theorem rr_occ {A B K j : ℤ} {P : Fin 4 → ℤ × ℤ} (hc : rrCfg A B K j P) {q : ℤ × ℤ}
    (h : gOcc P q) : q = rrI A B j ∨ q = rrO A B K ∨ (K < rrM A B j ∧ q = rrO A B (K + 1)) := by
  obtain ⟨i, rfl⟩ := h
  by_cases h3 : i = 3
  · subst h3; exact Or.inl hc.1
  · rcases hc.2.1 i h3 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem rr_valid_range {A B K j : ℤ} (hA : 4 ≤ A) (hB : 4 ≤ B) (h4 : A = 4 ∨ B = 4)
    (hv : rrValid A B K j) : -1 ≤ K ∧ K ≤ 2 * A + 2 * B - 5 := by
  obtain ⟨hj0, hj1, hz, hp, hm⟩ := hv
  have h1 := rr_M_bounds hA hB h4 hj0 hj1
  rcases eq_or_lt_of_le hj0 with h | h
  · exact ⟨hz h.symm, by omega⟩
  · have h2 := rr_M_bounds hA hB h4 (j := j - 1) (by omega) (by omega)
    exact ⟨by have := hp h; omega, by omega⟩

theorem rr_valid_succ {A B K j : ℤ} (hv : rrValid A B K j) (hK : K < rrM A B j) :
    rrValid A B (K + 1) j := by
  obtain ⟨hj0, hj1, hz, hp, hm⟩ := hv
  exact ⟨hj0, hj1, fun h => by have := hz h; omega, fun h => by have := hp h; omega, by omega⟩

theorem rr_front_zero {P : Fin 4 → ℤ × ℤ} {q : ℤ × ℤ} (h : ∀ i : Fin 4, i ≠ 3 → P i ≠ q) :
    rrFront P q = 0 := by
  simp [rrFront, h 0 (by decide), h 1 (by decide), h 2 (by decide)]

theorem rr_front_le_two {P : Fin 4 → ℤ × ℤ} {q : ℤ × ℤ} (h : ∃ i : Fin 4, i ≠ 3 ∧ P i ≠ q) :
    rrFront P q ≤ 2 := by
  obtain ⟨i, hi3, hi⟩ := h
  unfold rrFront
  split_ifs with h0 h1 h2 <;> try omega
  fin_cases i
  exacts [absurd h0 hi, absurd h1 hi, absurd h2 hi, absurd rfl hi3]

theorem rr_front_mono {P Q : Fin 4 → ℤ × ℤ} {o o' : ℤ × ℤ} (hoo : o ≠ o') (h3 : Q 3 = P 3)
    (h : ∀ i : Fin 4, i ≠ 3 → Q i = P i ∨ (P i = o ∧ Q i = o')) (hne : Q ≠ P) :
    rrFront P o' < rrFront Q o' := by
  have key : ∀ i : Fin 4, i ≠ 3 →
      (if P i = o' then 1 else 0 : ℕ) ≤ (if Q i = o' then 1 else 0) ∧
        (Q i ≠ P i → (if P i = o' then 1 else 0 : ℕ) < (if Q i = o' then 1 else 0)) := by
    intro i hi
    rcases h i hi with h' | ⟨h1, h2⟩
    · rw [h']; exact ⟨le_rfl, fun h => absurd rfl h⟩
    · rw [h1, h2, ite_eq_right hoo, ite_eq_left rfl]; exact ⟨by norm_num, fun _ => by norm_num⟩
  have hex : Q 0 ≠ P 0 ∨ Q 1 ≠ P 1 ∨ Q 2 ≠ P 2 := by
    by_contra hcon
    push Not at hcon
    apply hne
    funext i
    fin_cases i
    exacts [hcon.1, hcon.2.1, hcon.2.2, h3]
  obtain ⟨k0, l0⟩ := key 0 (by decide)
  obtain ⟨k1, l1⟩ := key 1 (by decide)
  obtain ⟨k2, l2⟩ := key 2 (by decide)
  unfold rrFront
  rcases hex with e | e | e
  · have := l0 e; omega
  · have := l1 e; omega
  · have := l2 e; omega

/-! ## Helpers: the move of every robot in a configuration of the run -/



theorem rr_rake_rear {a b : ℕ} {K j : ℤ} {P : Fin 4 → ℤ × ℤ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (h4 : a = 4 ∨ b = 4) (hv : rrValid a b K j)
    (hc : rrCfg a b K j P) (hK : K < rrM a b j) {i : Fin 4} (hpi : P i = rrO a b K) :
    gRake a b P i = rrOD a b K := by
  have hA : (4 : ℤ) ≤ a := by exact_mod_cast ha
  have hB : (4 : ℤ) ≤ b := by exact_mod_cast hb
  have h4' : (a : ℤ) = 4 ∨ (b : ℤ) = 4 := by omega
  obtain ⟨hK0, hK1⟩ := rr_valid_range hA hB h4' hv
  have hMb := rr_M_bounds hA hB h4' hv.1 hv.2.1
  have hbd := rr_O_bounds hA hB hK0 (by omega)
  have hbI := rr_I_bounds hA hB hv.1 hv.2.1
  have hin : A1W.inG a b (P i) := by rw [hpi]; exact ⟨hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2.1⟩
  have hnext : rrO a b K + rrOD a b K = rrO a b (K + 1) := rr_O_next hA hB hK0 (by omega)
  rw [rr_rake_outer ha hb hin (by rw [hpi]; exact rr_not_inner_of hbd.2.2.2.2)
    (by rw [hpi]; exact rr_O_cand ha hb hK0 (by omega))]
  by_cases hocc : gOcc P (P i + rrOD a b K)
  · rw [ite_eq_left hocc]
  · have hno : ¬ ∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc P (P i + u) ∧ gOnOuter a b (P i + u) := by
      rintro ⟨u, hu, hou, hout⟩
      rcases rr_occ hc hou with h | h | ⟨-, h⟩
      · exact rr_not_onOuter_of hbI (h ▸ hout)
      · have : u = 0 := by rw [hpi] at h; simpa using h
        exact rr_unit_ne_zero hu this
      · exact hocc (by rw [hpi, hnext, ← h]; exact hou)
    have hyes : (∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc P (P i + u)) ∨ gCorner a b (P i) := by
      rcases rr_adj_or_corner hA hB h4' hv hK with h | h
      · exact Or.inl ⟨rrI a b j - rrO a b K, by rw [rr_mNorm_sub_comm]; exact h, 3,
          by rw [hc.1, hpi]; abel⟩
      · exact Or.inr (by rw [hpi]; exact rr_corner_of (by omega) (by omega) h)
    rw [ite_eq_right hocc, ite_eq_right hno, ite_eq_left hyes]

theorem rr_rake_front {a b : ℕ} {K j : ℤ} {P : Fin 4 → ℤ × ℤ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (h4 : a = 4 ∨ b = 4) (hv : rrValid a b K j)
    (hc : rrCfg a b K j P) (hK : K < rrM a b j) {i : Fin 4} (hpi : P i = rrO a b (K + 1)) :
    gRake a b P i = 0 := by
  have hA : (4 : ℤ) ≤ a := by exact_mod_cast ha
  have hB : (4 : ℤ) ≤ b := by exact_mod_cast hb
  have h4' : (a : ℤ) = 4 ∨ (b : ℤ) = 4 := by omega
  obtain ⟨hK0, hK1⟩ := rr_valid_range hA hB h4' hv
  have hMb := rr_M_bounds hA hB h4' hv.1 hv.2.1
  have hbd := rr_O_bounds hA hB hK0 (by omega)
  have hbd' := rr_O_bounds hA hB (K := K + 1) (by omega) (by omega)
  have hin : A1W.inG a b (P i) := by rw [hpi]; exact ⟨hbd'.1, hbd'.2.1, hbd'.2.2.1, hbd'.2.2.2.1⟩
  have hnext : rrO a b K + rrOD a b K = rrO a b (K + 1) := rr_O_next hA hB hK0 (by omega)
  rw [rr_rake_outer ha hb hin (by rw [hpi]; exact rr_not_inner_of hbd'.2.2.2.2)
    (by rw [hpi]; exact rr_O_cand ha hb (by omega) (by omega))]
  have hno : ¬ gOcc P (P i + rrOD a b (K + 1)) := by
    intro hocc
    rcases rr_occ hc hocc with h | h | ⟨-, h⟩
    · rw [hpi] at h
      exact rr_Onext_ne_I hA hB h4' (by omega) (by omega) hv.1 hv.2.1 h
    · rw [hpi] at h
      exact rr_O_back hA hB hK0 (by omega) h
    · rw [hpi] at h
      have : rrOD a b (K + 1) = 0 := by simpa using h
      exact rr_unit_ne_zero (rr_OD_unit (K + 1)) this
  have hyes : ∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc P (P i + u) ∧ gOnOuter a b (P i + u) := by
    obtain ⟨r, -, hr⟩ := hc.2.2
    refine ⟨rrO a b K - rrO a b (K + 1), ?_, ⟨r, by rw [hr, hpi]; abel⟩, ?_⟩
    · rw [← hnext, show rrO a b K - (rrO a b K + rrOD a b K) = -rrOD a b K by abel,
        rr_mNorm_neg, rr_OD_unit]
    · rw [hpi, show rrO a b (K + 1) + (rrO a b K - rrO a b (K + 1)) = rrO a b K by abel]
      exact rr_onOuter_of ⟨hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2.1⟩ hbd.2.2.2.2
  rw [ite_eq_right hno, ite_eq_left hyes]

theorem rr_rake_I_stay {a b : ℕ} {K j : ℤ} {P : Fin 4 → ℤ × ℤ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (h4 : a = 4 ∨ b = 4) (hv : rrValid a b K j)
    (hc : rrCfg a b K j P) (hK : K < rrM a b j) : gRake a b P 3 = 0 := by
  have hA : (4 : ℤ) ≤ a := by exact_mod_cast ha
  have hB : (4 : ℤ) ≤ b := by exact_mod_cast hb
  have h4' : (a : ℤ) = 4 ∨ (b : ℤ) = 4 := by omega
  have hbI := rr_I_bounds hA hB hv.1 hv.2.1
  have hin : A1W.inG a b (P 3) := by rw [hc.1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  rw [rr_rake_inner ha hb hin (by rw [hc.1]; exact rr_inner_of hbI)
    (by rw [hc.1]; exact rr_I_cand ha hb hv.1 hv.2.1)]
  refine ite_eq_right ?_
  rintro ⟨hocc, hno⟩
  rw [hc.1] at hocc hno
  rcases rr_occ hc hocc with h | h | ⟨-, h⟩
  · have h0 : rrID a b j + qRotInv (rrID a b j) = 0 := by simpa using h
    rcases rr_units (rr_ID_unit (A := a) (B := b) j) with he | he | he | he <;>
      rw [he] at h0 <;> simp [qRotInv, Prod.ext_iff] at h0
  · exact rr_diag_ne hA hB h4' hv hK h
  · by_cases hK1 : K + 1 < rrM a b j
    · exact rr_diag_ne hA hB h4' (rr_valid_succ hv hK) hK1 h
    · apply hno
      obtain ⟨r, -, hr⟩ := hc.2.2
      exact ⟨rrO a b K - rrI a b j, rr_adj_last hA hB h4' hv (by omega), r, by rw [hr]; abel⟩

theorem rr_rake_I_move {a b : ℕ} {K j : ℤ} {P : Fin 4 → ℤ × ℤ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (h4 : a = 4 ∨ b = 4) (hv : rrValid a b K j)
    (hc : rrCfg a b K j P) (hK : K = rrM a b j) : gRake a b P 3 = rrID a b j := by
  have hA : (4 : ℤ) ≤ a := by exact_mod_cast ha
  have hB : (4 : ℤ) ≤ b := by exact_mod_cast hb
  have h4' : (a : ℤ) = 4 ∨ (b : ℤ) = 4 := by omega
  have hbI := rr_I_bounds hA hB hv.1 hv.2.1
  have hin : A1W.inG a b (P 3) := by rw [hc.1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  rw [rr_rake_inner ha hb hin (by rw [hc.1]; exact rr_inner_of hbI)
    (by rw [hc.1]; exact rr_I_cand ha hb hv.1 hv.2.1)]
  refine ite_eq_left ⟨?_, ?_⟩
  · obtain ⟨r, -, hr⟩ := hc.2.2
    exact ⟨r, by rw [hr, hc.1, rr_diag_eq hA hB h4' hv.1 hv.2.1, hK]⟩
  · rintro ⟨u, hu, hocc⟩
    rw [hc.1] at hocc
    rcases rr_occ hc hocc with h | h | ⟨hK', -⟩
    · exact rr_unit_ne_zero hu (by simpa using h)
    · apply rr_M_not_adj hA hB h4' hv.1 hv.2.1
      rw [← hK, ← h, add_sub_cancel_left]; exact hu
    · omega

theorem rr_rake_O_stay {a b : ℕ} {K j : ℤ} {P : Fin 4 → ℤ × ℤ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (h4 : a = 4 ∨ b = 4) (hv : rrValid a b K j)
    (hc : rrCfg a b K j P) (hK : K = rrM a b j) {i : Fin 4} (hi3 : i ≠ 3) :
    gRake a b P i = 0 := by
  have hA : (4 : ℤ) ≤ a := by exact_mod_cast ha
  have hB : (4 : ℤ) ≤ b := by exact_mod_cast hb
  have h4' : (a : ℤ) = 4 ∨ (b : ℤ) = 4 := by omega
  obtain ⟨hK0, hK1⟩ := rr_valid_range hA hB h4' hv
  have hbd := rr_O_bounds hA hB hK0 (by omega)
  have hbI := rr_I_bounds hA hB hv.1 hv.2.1
  have hpi : P i = rrO a b K := (hc.2.1 i hi3).resolve_right (fun h => by omega)
  have hin : A1W.inG a b (P i) := by rw [hpi]; exact ⟨hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2.1⟩
  rw [rr_rake_outer ha hb hin (by rw [hpi]; exact rr_not_inner_of hbd.2.2.2.2)
    (by rw [hpi]; exact rr_O_cand ha hb hK0 (by omega))]
  have h1 : ¬ gOcc P (P i + rrOD a b K) := by
    intro hocc
    rcases rr_occ hc hocc with h | h | ⟨hK', -⟩
    · rw [hpi] at h
      exact rr_Onext_ne_I hA hB h4' hK0 (by omega) hv.1 hv.2.1 h
    · rw [hpi] at h
      exact rr_unit_ne_zero (rr_OD_unit K) (by simpa using h)
    · omega
  have h2 : ¬ ∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc P (P i + u) ∧ gOnOuter a b (P i + u) := by
    rintro ⟨u, hu, hou, hout⟩
    rcases rr_occ hc hou with h | h | ⟨hK', -⟩
    · exact rr_not_onOuter_of hbI (h ▸ hout)
    · rw [hpi] at h
      exact rr_unit_ne_zero hu (by simpa using h)
    · omega
  have h3 : ¬ ((∃ u : ℤ × ℤ, mNorm u = 1 ∧ gOcc P (P i + u)) ∨ gCorner a b (P i)) := by
    rintro (⟨u, hu, hou⟩ | hcor)
    · rcases rr_occ hc hou with h | h | ⟨hK', -⟩
      · apply rr_M_not_adj hA hB h4' hv.1 hv.2.1
        rw [← hK, ← h, hpi, show rrO a b K - (rrO a b K + u) = -u by abel, rr_mNorm_neg]
        exact hu
      · rw [hpi] at h
        exact rr_unit_ne_zero hu (by simpa using h)
      · omega
    · exact rr_M_not_corner hA hB h4' hv.1 hv.2.1
        (by rw [← hK, ← hpi]; exact rr_corner_char hin hcor)
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]


/-! ## Helpers: one round, the towers, the start and the coverage -/

open Classical in
theorem rr_step {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (h4 : a = 4 ∨ b = 4) {u : ℕ}
    {P : Fin 4 → ℤ × ℤ} (hI : rrInv a b u P) (S : Set (Fin 4)) :
    ((fun i => if i ∈ S then P i + gRake a b P i else P i) = P ∨
      ∃ u', u < u' ∧ u' ≤ 3 * (u / 3 + 1) ∧
        rrInv a b u' (fun i => if i ∈ S then P i + gRake a b P i else P i)) ∧
      ∃ e, gRake a b P e ≠ 0 := by
  obtain ⟨n, K, j, hv, hc, hu⟩ := hI
  have hA : (4 : ℤ) ≤ a := by exact_mod_cast ha
  have hB : (4 : ℤ) ≤ b := by exact_mod_cast hb
  have h4' : (a : ℤ) = 4 ∨ (b : ℤ) = 4 := by omega
  obtain ⟨hK0, hK1⟩ := rr_valid_range hA hB h4' hv
  have hj0 := hv.1
  have hj1 := hv.2.1
  have hMb := rr_M_bounds hA hB h4' hj0 hj1
  have hN : 0 ≤ (n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) := mul_nonneg (by positivity) (by omega)
  set Q : Fin 4 → ℤ × ℤ := fun i => if i ∈ S then P i + gRake a b P i else P i with hQ
  rcases lt_or_eq_of_le hv.2.2.2.2 with hK | hK
  · -- the tower moves
    obtain ⟨r, hr3, hr⟩ := hc.2.2
    have hne : rrO a b K ≠ rrO a b (K + 1) := rr_O_ne_succ hA hB hK0 (by omega)
    have hnext := rr_O_next hA hB hK0 (by omega)
    have h3 : gRake a b P 3 = 0 := rr_rake_I_stay ha hb h4 hv hc hK
    refine ⟨?_, r, by rw [rr_rake_rear ha hb h4 hv hc hK hr]; exact rr_unit_ne_zero (rr_OD_unit K)⟩
    have hQ3 : Q 3 = P 3 := by simp only [hQ, h3, add_zero, ite_self]
    have hQi : ∀ i, i ≠ 3 → (Q i = P i ∨ (P i = rrO a b K ∧ Q i = rrO a b (K + 1))) ∧
        (Q i = rrO a b K ∨ Q i = rrO a b (K + 1)) := by
      intro i hi
      rcases hc.2.1 i hi with h | ⟨-, h⟩
      · by_cases hS : i ∈ S
        · have : Q i = rrO a b (K + 1) := by
            simp only [hQ, ite_eq_left hS, rr_rake_rear ha hb h4 hv hc hK h, h, hnext]
          exact ⟨Or.inr ⟨h, this⟩, Or.inr this⟩
        · have : Q i = P i := by simp only [hQ, ite_eq_right hS]
          exact ⟨Or.inl this, Or.inl (this.trans h)⟩
      · have : Q i = P i := by simp only [hQ, rr_rake_front ha hb h4 hv hc hK h, add_zero, ite_self]
        exact ⟨Or.inl this, Or.inr (this.trans h)⟩
    have hfP : rrFront P (rrO a b (K + 1)) ≤ 2 := rr_front_le_two ⟨r, hr3, by rw [hr]; exact hne⟩
    by_cases hall : ∀ i, i ≠ 3 → Q i = rrO a b (K + 1)
    · right
      have hf0 : rrFront Q (rrO a b (K + 1 + 1)) = 0 := rr_front_zero fun i hi => by
        rw [hall i hi]; exact rr_O_ne_succ hA hB (by omega) (by omega)
      refine ⟨3 * (u / 3 + 1), by omega, le_rfl, n, K + 1, j, rr_valid_succ hv hK,
        ⟨by rw [hQ3, hc.1], fun i hi => Or.inl (hall i hi), 0, by decide, hall 0 (by decide)⟩, ?_⟩
      rw [hf0]
      generalize (n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) = N at hu hN ⊢
      omega
    · push Not at hall
      obtain ⟨i0, hi0, hQi0⟩ := hall
      have hQo : Q i0 = rrO a b K := ((hQi i0 hi0).2).resolve_right hQi0
      by_cases hQP : Q = P
      · exact Or.inl hQP
      · right
        have hlt := rr_front_mono hne hQ3 (fun i hi => (hQi i hi).1) hQP
        have hle := rr_front_le_two (P := Q) ⟨i0, hi0, by rw [hQo]; exact hne⟩
        refine ⟨u - rrFront P (rrO a b (K + 1)) + rrFront Q (rrO a b (K + 1)), ?_, ?_, n, K, j, hv,
          ⟨by rw [hQ3, hc.1], fun i hi => ?_, i0, hi0, hQo⟩, ?_⟩
        · generalize (n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) = N at hu hN ⊢
          omega
        · generalize (n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) = N at hu hN ⊢
          omega
        · rcases (hQi i hi).2 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hK, h⟩
        · generalize (n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) = N at hu hN ⊢
          omega
  · -- the inner robot moves
    have hO : ∀ i, i ≠ 3 → P i = rrO a b K := fun i hi =>
      (hc.2.1 i hi).resolve_right (fun h => by omega)
    have hstay : ∀ i, i ≠ 3 → gRake a b P i = 0 := fun i hi => rr_rake_O_stay ha hb h4 hv hc hK hi
    have hmove : gRake a b P 3 = rrID a b j := rr_rake_I_move ha hb h4 hv hc hK
    refine ⟨?_, 3, by rw [hmove]; exact rr_unit_ne_zero (rr_ID_unit j)⟩
    have hQi : ∀ i, i ≠ 3 → Q i = P i := fun i hi => by
      simp only [hQ, hstay i hi, add_zero, ite_self]
    have hf0 : rrFront P (rrO a b (K + 1)) = 0 := rr_front_zero fun i hi => by
      rw [hO i hi]; exact rr_O_ne_succ hA hB hK0 (by omega)
    rw [hf0] at hu
    by_cases h3S : (3 : Fin 4) ∈ S
    · right
      have hQ3 : Q 3 = rrI a b j + rrID a b j := by simp only [hQ, ite_eq_left h3S, hmove, hc.1]
      refine ⟨u + 3, by omega, by
        generalize (n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) = N at hu hN ⊢
        omega, ?_⟩
      by_cases hjl : j = 2 * (a : ℤ) + 2 * (b : ℤ) - 12 - 1
      · have hKv : K = 2 * (a : ℤ) + 2 * (b : ℤ) - 4 - 1 := by
          rw [hK, hjl, rr_M_last hA hB h4']
        have hM0 := rr_M_bounds hA hB h4' (j := 0) le_rfl (by omega)
        have hQo : ∀ i, i ≠ 3 → Q i = rrO a b (-1) := fun i hi => by
          rw [hQi i hi, hO i hi, hKv, rr_O_wrap hA hB]
        have hg0 : rrFront Q (rrO a b (-1 + 1)) = 0 := rr_front_zero fun i hi => by
          rw [hQo i hi]; exact rr_O_ne_succ hA hB le_rfl (by omega)
        refine ⟨n + 1, -1, 0, ⟨le_rfl, by omega, fun _ => le_rfl, fun h => absurd h (lt_irrefl 0),
          by omega⟩, ⟨by rw [hQ3, hjl, rr_I_wrap hA hB], fun i hi => Or.inl (hQo i hi), 0,
          by decide, hQo 0 (by decide)⟩, ?_⟩
        rw [hg0]
        push_cast
        linear_combination hu + 3 * hKv + 3 * hjl
      · have hg0 : rrFront Q (rrO a b (K + 1)) = 0 := rr_front_zero fun i hi => by
          rw [hQi i hi, hO i hi]; exact rr_O_ne_succ hA hB hK0 (by omega)
        refine ⟨n, K, j + 1, ⟨by omega, by omega, fun h => by omega,
          fun _ => by rw [add_sub_cancel_right, hK], by rw [hK]; exact rr_M_mono (by omega)⟩,
          ⟨by rw [hQ3, rr_I_next hA hB hj0 (by omega)],
          fun i hi => Or.inl (by rw [hQi i hi, hO i hi]),
          0, by decide, by rw [hQi 0 (by decide), hO 0 (by decide)]⟩, ?_⟩
        rw [hg0]
        push_cast
        linear_combination hu
    · left
      funext i
      by_cases hi : i = 3
      · subst hi; simp only [hQ, ite_eq_right h3S]
      · exact hQi i hi

theorem rr_tower {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (h4 : a = 4 ∨ b = 4) {u : ℕ}
    {P : Fin 4 → ℤ × ℤ} (hI : rrInv a b u P) (i : Fin 4) : gTowerAt P i := by
  obtain ⟨n, K, j, hv, hc, -⟩ := hI
  have hA : (4 : ℤ) ≤ a := by exact_mod_cast ha
  have hB : (4 : ℤ) ≤ b := by exact_mod_cast hb
  have h4' : (a : ℤ) = 4 ∨ (b : ℤ) = 4 := by omega
  obtain ⟨hK0, hK1⟩ := rr_valid_range hA hB h4' hv
  have hMb := rr_M_bounds hA hB h4' hv.1 hv.2.1
  have hdist : ∀ c, (c = rrO a b K ∨ (K < rrM a b j ∧ c = rrO a b (K + 1))) →
      mNorm (c - P i) ≤ 2 := by
    intro c hc'
    by_cases hi3 : i = 3
    · subst hi3
      rw [hc.1, rr_mNorm_sub_comm]
      rcases hc' with rfl | ⟨hK, rfl⟩
      · exact rr_tower_dist hA hB h4' hv
      · exact rr_tower_dist hA hB h4' (rr_valid_succ hv hK)
    · have hnorm : mNorm (rrOD a b K) = 1 := rr_OD_unit K
      rcases hc' with rfl | ⟨hK, rfl⟩ <;> rcases hc.2.1 i hi3 with h | ⟨hK', h⟩ <;> rw [h]
      · simp [mNorm]
      · rw [← rr_O_next hA hB hK0 (by omega),
          show rrO a b K - (rrO a b K + rrOD a b K) = -rrOD a b K by abel, rr_mNorm_neg, hnorm]
        norm_num
      · rw [← rr_O_next hA hB hK0 (by omega), add_sub_cancel_left, hnorm]
        norm_num
      · simp [mNorm]
  have e0 := hc.2.1 0 (by decide)
  have e1 := hc.2.1 1 (by decide)
  have e2 := hc.2.1 2 (by decide)
  rcases e0 with e0 | ⟨k0, e0⟩ <;> rcases e1 with e1 | ⟨k1, e1⟩ <;>
    rcases e2 with e2 | ⟨k2, e2⟩ <;>
    first
    | exact ⟨0, 1, by decide, e0.trans e1.symm, hdist _ (by rw [e0]; first
        | exact Or.inl rfl | exact Or.inr ⟨by assumption, rfl⟩)⟩
    | exact ⟨0, 2, by decide, e0.trans e2.symm, hdist _ (by rw [e0]; first
        | exact Or.inl rfl | exact Or.inr ⟨by assumption, rfl⟩)⟩
    | exact ⟨1, 2, by decide, e1.trans e2.symm, hdist _ (by rw [e1]; first
        | exact Or.inl rfl | exact Or.inr ⟨by assumption, rfl⟩)⟩

theorem rr_start {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (_h4 : a = 4 ∨ b = 4)
    {P : Fin 4 → ℤ × ℤ}
    (hP : P = fun i => if i = 3 then ((1 : ℤ), (1 : ℤ)) else ((1 : ℤ), (0 : ℤ))) :
    rrInv a b 6 P := by
  subst hP
  have hI0 : rrI a b 0 = (1, 1) := by
    unfold rrI; split_ifs <;> simp only [Prod.mk.injEq, and_true, true_and] <;> omega
  have hO1 : rrO a b 1 = (1, 0) := by
    unfold rrO; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  have hO2 : rrO a b (1 + 1) = (2, 0) := by
    unfold rrO; split_ifs <;> simp only [Prod.mk.injEq, and_true] <;> omega
  have hM0 : rrM a b 0 = 2 := by unfold rrM; split_ifs <;> omega
  refine ⟨0, 1, 0, ⟨le_rfl, by omega, fun _ => by norm_num, fun h => absurd h (lt_irrefl 0),
    by rw [hM0]; norm_num⟩, ⟨by simp [hI0], fun i hi => Or.inl (by simp [hi, hO1]), 0,
    by decide, by simp [hO1]⟩, ?_⟩
  rw [rr_front_zero fun i hi => by simp only [hi, ite_false, hO2]; decide]
  norm_num

theorem rr_valid_unique {A B K j K' j' : ℤ} (hv : rrValid A B K j) (hv' : rrValid A B K' j')
    (hs : K + j = K' + j') : K = K' ∧ j = j' := by
  have := hv.1
  have := hv'.1
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have := rr_M_mono (A := A) (B := B) (show j ≤ j' - 1 by omega)
    have := hv'.2.2.2.1 (by omega)
    have := hv.2.2.2.2
    omega
  · exact ⟨by omega, h⟩
  · exfalso
    have := rr_M_mono (A := A) (B := B) (show j' ≤ j - 1 by omega)
    have := hv.2.2.2.1 (by omega)
    have := hv'.2.2.2.2
    omega

theorem rr_decode {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (h4 : a = 4 ∨ b = 4) {K j : ℤ} {n r : ℕ}
    {P : Fin 4 → ℤ × ℤ} (hv : rrValid a b K j) (hI : rrInv a b (3 * r) P)
    (hr : (r : ℤ) = (n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) + K + j + 1) :
    P 3 = rrI a b j ∧ P 0 = rrO a b K := by
  obtain ⟨n', K', j', hv', hc', hu'⟩ := hI
  have hA : (4 : ℤ) ≤ a := by exact_mod_cast ha
  have hB : (4 : ℤ) ≤ b := by exact_mod_cast hb
  have h4' : (a : ℤ) = 4 ∨ (b : ℤ) = 4 := by omega
  obtain ⟨r0, hr03, hr0⟩ := hc'.2.2
  obtain ⟨hK0, hK1⟩ := rr_valid_range hA hB h4' hv
  obtain ⟨hK0', hK1'⟩ := rr_valid_range hA hB h4' hv'
  have hM := rr_M_bounds hA hB h4' hv.1 hv.2.1
  have hM' := rr_M_bounds hA hB h4' hv'.1 hv'.2.1
  have hm := hv.2.2.2.2
  have hm' := hv'.2.2.2.2
  have hj := hv.2.1
  have hj' := hv'.2.1
  have hf := rr_front_le_two (P := P) (q := rrO a b (K' + 1))
    ⟨r0, hr03, by rw [hr0]; exact rr_O_ne_succ hA hB hK0' (by omega)⟩
  have hL : (0 : ℤ) ≤ 4 * (a : ℤ) + 4 * (b : ℤ) - 16 := by omega
  have hj0 := hv.1
  have hj0' := hv'.1
  push_cast at hu'
  have hnn : (n : ℤ) = n' := by
    rcases lt_trichotomy (n : ℤ) n' with h | h | h
    · exfalso
      have h' : (n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) + (4 * (a : ℤ) + 4 * (b : ℤ) - 16) ≤
          (n' : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) :=
        calc _ = ((n : ℤ) + 1) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) hL
      generalize (n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) = N at hu' hr h'
      generalize (n' : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) = N' at hu' hr h'
      omega
    · exact h
    · exfalso
      have h' : (n' : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) + (4 * (a : ℤ) + 4 * (b : ℤ) - 16) ≤
          (n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) :=
        calc _ = ((n' : ℤ) + 1) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) hL
      generalize (n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) = N at hu' hr h'
      generalize (n' : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) = N' at hu' hr h'
      omega
  rw [← hnn] at hu'
  generalize (n : ℤ) * (4 * (a : ℤ) + 4 * (b : ℤ) - 16) = N at hu' hr
  have hf0 : rrFront P (rrO a b (K' + 1)) = 0 := by omega
  obtain ⟨rfl, rfl⟩ := rr_valid_unique hv hv' (by omega)
  refine ⟨hc'.1, ?_⟩
  rcases hc'.2.1 0 (by decide) with h | ⟨-, h⟩
  · exact h
  · unfold rrFront at hf0
    rw [ite_eq_left h] at hf0
    omega

theorem rr_cover {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (h4 : a = 4 ∨ b = 4) {p : ℤ × ℤ}
    (hp : A1W.inG a b p) : ∃ K j : ℤ, rrValid a b K j ∧ (rrO a b K = p ∨ rrI a b j = p) := by
  classical
  have hA : (4 : ℤ) ≤ a := by exact_mod_cast ha
  have hB : (4 : ℤ) ≤ b := by exact_mod_cast hb
  have h4' : (a : ℤ) = 4 ∨ (b : ℤ) = 4 := by omega
  obtain ⟨x, y⟩ := p
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hp
  by_cases hbd : x = 0 ∨ x = (a : ℤ) - 1 ∨ y = 0 ∨ y = (b : ℤ) - 1
  · obtain ⟨K, hK0, hK1, hK⟩ : ∃ K : ℤ, 0 ≤ K ∧ K < 2 * (a : ℤ) + 2 * b - 4 ∧
        rrO a b K = (x, y) := by
      rcases (by omega : y = 0 ∨ (0 < y ∧ x = (a : ℤ) - 1) ∨
          (0 < y ∧ x < (a : ℤ) - 1 ∧ y = (b : ℤ) - 1) ∨
          (0 < y ∧ y < (b : ℤ) - 1 ∧ x = 0)) with h | h | h | h
      · exact ⟨x, by omega, by omega, by
          unfold rrO; split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega⟩
      · exact ⟨(a : ℤ) - 1 + y, by omega, by omega, by
          unfold rrO; split_ifs <;> simp only [Prod.mk.injEq] <;> omega⟩
      · exact ⟨2 * (a : ℤ) + b - 3 - x, by omega, by omega, by
          unfold rrO; split_ifs <;> simp only [Prod.mk.injEq] <;> omega⟩
      · exact ⟨2 * (a : ℤ) + 2 * b - 4 - y, by omega, by omega, by
          unfold rrO; split_ifs <;> simp only [Prod.mk.injEq] <;> omega⟩
    have hlast := rr_M_last hA hB h4'
    have hex : ∃ m : ℕ, K ≤ rrM a b m :=
      ⟨2 * a + 2 * b - 13, by
        rw [show ((2 * a + 2 * b - 13 : ℕ) : ℤ) = 2 * (a : ℤ) + 2 * b - 12 - 1 by omega, hlast]
        omega⟩
    have hmin := Nat.find_min' hex (m := 2 * a + 2 * b - 13) (by
      rw [show ((2 * a + 2 * b - 13 : ℕ) : ℤ) = 2 * (a : ℤ) + 2 * b - 12 - 1 by omega, hlast]
      omega)
    refine ⟨K, Nat.find hex, ⟨by positivity, by omega, fun _ => by omega, fun h => ?_,
      Nat.find_spec hex⟩, Or.inl hK⟩
    have hlt := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [not_le, show ((Nat.find hex - 1 : ℕ) : ℤ) = (Nat.find hex : ℤ) - 1 by omega] at hlt
    exact hlt.le
  · obtain ⟨j, hj0, hj1, hj⟩ : ∃ j : ℤ, 0 ≤ j ∧ j < 2 * (a : ℤ) + 2 * b - 12 ∧
        rrI a b j = (x, y) := by
      rcases (by omega : y = 1 ∨ (1 < y ∧ x = (a : ℤ) - 2) ∨
          (1 < y ∧ x < (a : ℤ) - 2 ∧ y = (b : ℤ) - 2) ∨
          (1 < y ∧ y < (b : ℤ) - 2 ∧ x = 1)) with h | h | h | h
      · exact ⟨x - 1, by omega, by omega, by
          unfold rrI; split_ifs <;> simp only [Prod.mk.injEq] <;> omega⟩
      · exact ⟨y + (a : ℤ) - 4, by omega, by omega, by
          unfold rrI; split_ifs <;> simp only [Prod.mk.injEq] <;> omega⟩
      · exact ⟨2 * (a : ℤ) + b - 8 - x, by omega, by omega, by
          unfold rrI; split_ifs <;> simp only [Prod.mk.injEq] <;> omega⟩
      · exact ⟨2 * (a : ℤ) + 2 * b - 11 - y, by omega, by omega, by
          unfold rrI; split_ifs <;> simp only [Prod.mk.injEq] <;> omega⟩
    have hM := rr_M_bounds hA hB h4' hj0 hj1
    exact ⟨rrM a b j, j, ⟨hj0, hj1, fun _ => by omega, fun _ => rr_M_mono (by omega), le_rfl⟩,
      Or.inr hj⟩

open Classical in
/-- **The global rake run**: on a grid with a side four, from the rake start, under a fair
schedule, every robot sees a tower in every configuration and every node is occupied infinitely
often.  `hX`: one round moves each active robot by `gRake` when every robot sees a tower. -/
theorem rake_run (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (h4 : a = 4 ∨ b = 4)
    (X : ℕ → Fin 4 → ℤ × ℤ) (σ : ℕ → Set (Fin 4)) (hσ : ∀ r t, ∃ t' ≥ t, r ∈ σ t')
    (h0 : X 0 = fun i => if i = 3 then ((1 : ℤ), (1 : ℤ)) else ((1 : ℤ), (0 : ℤ)))
    (hX : ∀ t, (∀ i, gTowerAt (X t) i) →
      X (t + 1) = fun i => if i ∈ σ t then X t i + gRake a b (X t) i else X t i) :
    (∀ t i, gTowerAt (X t) i) ∧
      ∀ p, A1W.inG a b p → ∀ T, ∃ t ≥ T, ∃ i, X t i = p := by
  classical
  have hInit : rrInv a b 6 (X 0) := rr_start ha hb h4 h0
  have hInv : ∀ t, ∃ u, rrInv a b u (X t) := by
    intro t
    induction t with
    | zero => exact ⟨6, hInit⟩
    | succ t ih =>
      obtain ⟨u, hu⟩ := ih
      rw [hX t (rr_tower ha hb h4 hu)]
      rcases (rr_step ha hb h4 hu (σ t)).1 with h | ⟨u', -, -, h⟩
      · exact ⟨u, by rw [h]; exact hu⟩
      · exact ⟨u', h⟩
  refine ⟨fun t i => (hInv t).elim fun u hu => rr_tower ha hb h4 hu i, ?_⟩
  have hprog : ∀ T u, rrInv a b u (X T) →
      ∃ t ≥ T, ∃ u', u < u' ∧ u' ≤ 3 * (u / 3 + 1) ∧ rrInv a b u' (X t) := by
    intro T u hu
    obtain ⟨e, he⟩ := (rr_step ha hb h4 hu ∅).2
    obtain ⟨t1, ht1, he1⟩ := hσ e T
    have key : ∀ k, T + k ≤ t1 → X (T + k) = X T ∨
        ∃ t ≥ T, ∃ u', u < u' ∧ u' ≤ 3 * (u / 3 + 1) ∧ rrInv a b u' (X t) := by
      intro k
      induction k with
      | zero => intro _; exact Or.inl rfl
      | succ k ih =>
        intro hk
        rcases ih (by omega) with h | h
        · have hx := hX (T + k) (by rw [h]; exact rr_tower ha hb h4 hu)
          rw [h] at hx
          rcases (rr_step ha hb h4 hu (σ (T + k))).1 with h' | ⟨u', h1, h2, h3⟩
          · left
            rw [← Nat.add_assoc, hx, h']
          · exact Or.inr ⟨T + k + 1, by omega, u', h1, h2, by rw [hx]; exact h3⟩
        · exact Or.inr h
    rcases key (t1 - T) (by omega) with h | h
    · rw [show T + (t1 - T) = t1 by omega] at h
      have hx := hX t1 (by rw [h]; exact rr_tower ha hb h4 hu)
      rw [h] at hx
      rcases (rr_step ha hb h4 hu (σ t1)).1 with h' | ⟨u', h1, h2, h3⟩
      · exfalso
        have := congr_fun h' e
        simp only [ite_eq_left he1] at this
        exact he (by simpa using this)
      · exact ⟨t1 + 1, by omega, u', h1, h2, by rw [hx]; exact h3⟩
    · exact h
  have hreach : ∀ m T u r, rrInv a b u (X T) → u ≤ 3 * r → 3 * r - u ≤ m →
      ∃ t ≥ T, rrInv a b (3 * r) (X t) := by
    intro m
    induction m with
    | zero =>
      intro T u r hu h1 h2
      exact ⟨T, le_rfl, by rwa [show 3 * r = u by omega]⟩
    | succ m ih =>
      intro T u r hu h1 h2
      rcases eq_or_lt_of_le h1 with h | h
      · exact ⟨T, le_rfl, h ▸ hu⟩
      · obtain ⟨t, ht, u', hlt, hle, hu'⟩ := hprog T u hu
        obtain ⟨t', ht', h'⟩ := ih t u' r hu' (by omega) (by omega)
        exact ⟨t', by omega, h'⟩
  intro p hp T
  have hA : (4 : ℤ) ≤ a := by exact_mod_cast ha
  have hB : (4 : ℤ) ≤ b := by exact_mod_cast hb
  have h4' : (a : ℤ) = 4 ∨ (b : ℤ) = 4 := by omega
  obtain ⟨u0, hu0⟩ := hInv T
  obtain ⟨K, j, hv, hpos⟩ := rr_cover ha hb h4 hp
  have hρ : 0 ≤ K + j + 1 := by have := rr_valid_range hA hB h4' hv; have := hv.1; omega
  have hΛ : (((4 * a + 4 * b - 16 : ℕ)) : ℤ) = 4 * (a : ℤ) + 4 * (b : ℤ) - 16 := by omega
  have hmul : u0 ≤ u0 * (4 * a + 4 * b - 16) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨t, ht, hrt⟩ := hreach _ T u0 (u0 * (4 * a + 4 * b - 16) + (K + j + 1).toNat) hu0
    (by omega) le_rfl
  obtain ⟨h3, h0'⟩ := rr_decode ha hb h4 (n := u0) hv hrt
    (by push_cast [hΛ]; rw [Int.toNat_of_nonneg hρ]; ring)
  rcases hpos with hpo | hpi
  · exact ⟨t, ht, 0, by rw [h0', hpo]⟩
  · exact ⟨t, ht, 3, by rw [h3, hpi]⟩

end A1U

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
