module

public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Engine.Tree

@[expose] public section

/-!
# Injectivity: the miss vector and the lockstep run determine `x` (hub #3085 piece)

Proof of `millerInj`. Let `i0` be the least level where `x` and `y` differ. The nodes of `T x` that are
not `millerSafe` are the two children `c_x`, `c_y` of `v_(i0)` and everything deeper; a walk from the
root enters them first through the edge `v_(i0) → c_x` or `v_(i0) → c_y` (`boundary_safe`). Up to that
round the two walks coincide (`hlock`). If the step goes to `c_x = v^x_(i0+1)` it is the first forward
exit of `Wx` from `v_(i0)`, while in `T y` it is one more leaf exit before the (later, `walk_cut`)
first forward exit of `Wy`: `missCount x Wx i0 < missCount y Wy i0` (`miss_lt`). The other case is
symmetric, and both contradict `hg`.
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models

/-- The spine of `T x` starts at the root: `v_0 = 0`. -/
theorem inj_spine_zero {D k : ℕ} (x : Fin D → Fin k) : mSpine x 0 = 0 := by simp [mSpine]

/-- The spine node `v_(m+1)` (for `m < D`) sits at level `m` with slot `x_m`, so it is the child of `v_m` chosen by the digit `xAt x m`. Used to locate `c_x`, `c_y` and to identify levels of spine nodes. -/
theorem inj_spine_lvl {D k : ℕ} (x : Fin D → Fin k) {m : ℕ} (hm : m < D) :
    mLvl k (mSpine x (m + 1)) = m ∧ mPrt k (mSpine x (m + 1)) = xAt x m := by
  rw [spine_succ]; exact lvl_of (xAt_lt x hm)

/-- If `x` and `y` agree on all digits below `l`, their spines agree up to `v_l`: `mSpine x l = mSpine y l`. Gives the common node `v_(i0)` below the first disagreement. -/
theorem inj_spine_agree {D k : ℕ} (x y : Fin D → Fin k) {l : ℕ}
    (h : ∀ i < l, xAt x i = xAt y i) : mSpine x l = mSpine y l := by
  rcases l with _ | m
  · simp [mSpine]
  · rw [spine_succ, spine_succ, h m (Nat.lt_succ_self m)]

/-- An edge of `T x` joins a node to its parent. -/
theorem millerAdj_cases {D k : ℕ} (x : Fin D → Fin k) (u v : Fin (D * k + 1))
    (h : millerAdj x u v) :
    (u.val ≠ 0 ∧ v.val = mSpine x (mLvl k u.val)) ∨
      (v.val ≠ 0 ∧ u.val = mSpine x (mLvl k v.val)) := by
  obtain ⟨p, hp, rfl⟩ := h
  rw [mNbr_val x u p hp]
  by_cases hu0 : u.val = 0
  · right
    have hD : 0 < D := by
      by_contra hD; rw [hu0] at hp; simp [mDeg, hD] at hp
    have hpk : p.val < k := by rw [hu0] at hp; simpa [mDeg, hD] using hp
    have hn : mNbrN x u.val p.val = 0 * k + 1 + p.val := by
      rw [hu0]; simp [mNbrN, mDeg, hD, hpk]
    rw [hn, (lvl_of (l := 0) hpk).1, hu0, inj_spine_zero]
    exact ⟨by omega, rfl⟩
  · rcases nbrN_cases x hu0 hp with ⟨-, hn⟩ | ⟨hp0, hpk, hi, hn⟩
    · exact Or.inl ⟨hu0, hn⟩
    · right
      rw [internal_iff] at hi
      obtain ⟨-, hjx, -⟩ := hi
      obtain ⟨-, -, hud⟩ := decomp_node hu0 u.isLt
      have e : (mLvl k u.val + 1) * k + p.val =
          (mLvl k u.val + 1) * k + 1 + (p.val - 1) := by omega
      rw [hn, e, (lvl_of (l := mLvl k u.val + 1) (show p.val - 1 < k by omega)).1, spine_succ]
      exact ⟨by omega, by omega⟩

/-- Safety in terms of level and slot, below the first disagreement `i0`. -/
theorem inj_safe_iff {D k : ℕ} (x y : Fin D → Fin k) {i0 : ℕ}
    (hagree : ∀ i < i0, xAt x i = xAt y i) (hne : xAt x i0 ≠ xAt y i0) {c : ℕ} (hc : c ≠ 0) :
    millerSafe x y c ↔ (mLvl k c < i0 ∨
      (mLvl k c = i0 ∧ mPrt k c ≠ xAt x i0 ∧ mPrt k c ≠ xAt y i0)) := by
  unfold millerSafe
  constructor
  · rintro (h | ⟨hall, himp⟩)
    · exact absurd h hc
    · rcases lt_trichotomy (mLvl k c) i0 with hl | hl | hl
      · exact Or.inl hl
      · subst hl; exact Or.inr ⟨rfl, himp hne⟩
      · exact absurd (hall i0 hl) hne
  · rintro (hl | ⟨hl, h1, h2⟩)
    · exact Or.inr ⟨fun i hi => hagree i (by omega), fun h => absurd (hagree _ hl) h⟩
    · subst hl; exact Or.inr ⟨hagree, fun _ => ⟨h1, h2⟩⟩

/-- `millerSafe` is symmetric in the two advice vectors `x`, `y`; it lets `miss_lt` be applied with the roles of `x` and `y` swapped in the symmetric case of `millerInj`. -/
theorem inj_safe_symm {D k : ℕ} (x y : Fin D → Fin k) (c : ℕ) :
    millerSafe x y c ↔ millerSafe y x c := by
  unfold millerSafe
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨fun i hi => (h1 i hi).symm, fun h => (h2 (Ne.symm h)).symm⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨fun i hi => (h1 i hi).symm, fun h => (h2 (Ne.symm h)).symm⟩

/-- A step from a safe node to an unsafe one leaves `v_(i0)` for one of its children `c_x`, `c_y`. -/
theorem boundary_safe {D k : ℕ} (x y : Fin D → Fin k) {i0 : ℕ}
    (hagree : ∀ i < i0, xAt x i = xAt y i) (hne : xAt x i0 ≠ xAt y i0)
    (u v : Fin (D * k + 1)) (hadj : millerAdj x u v) (hu : millerSafe x y u.val)
    (hv : ¬ millerSafe x y v.val) :
    u.val = mSpine x i0 ∧ v.val ≠ 0 ∧ mLvl k v.val = i0 ∧
      (mPrt k v.val = xAt x i0 ∨ mPrt k v.val = xAt y i0) := by
  have hv0 : v.val ≠ 0 := fun h => hv (Or.inl h)
  rw [inj_safe_iff x y hagree hne hv0] at hv
  obtain ⟨hlv, -, -⟩ := decomp_node hv0 v.isLt
  rcases millerAdj_cases x u v hadj with ⟨hu0, hvp⟩ | ⟨-, hup⟩
  · exfalso
    rw [inj_safe_iff x y hagree hne hu0] at hu
    obtain ⟨hlu, -, -⟩ := decomp_node hu0 u.isLt
    rcases Nat.eq_zero_or_pos (mLvl k u.val) with h0 | hpos
    · rw [h0, inj_spine_zero] at hvp; exact hv0 hvp
    · obtain ⟨m, hm⟩ : ∃ m, mLvl k u.val = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hm] at hvp hu hlu
      obtain ⟨h1, -⟩ := inj_spine_lvl x (show m < D by omega)
      rw [← hvp] at h1
      apply hv; left; omega
  · rcases Nat.eq_zero_or_pos (mLvl k v.val) with h0 | hpos
    · rw [h0, inj_spine_zero] at hup
      have hi0 : i0 = 0 := by omega
      refine ⟨by rw [hup, hi0, inj_spine_zero], hv0, by omega, by omega⟩
    · obtain ⟨m, hm⟩ : ∃ m, mLvl k v.val = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hm] at hup
      obtain ⟨h1, h2⟩ := inj_spine_lvl x (show m < D by omega)
      have hsu : mSpine x (m + 1) ≠ 0 := by rw [spine_succ]; omega
      rw [hup, inj_safe_iff x y hagree hne hsu, h1, h2] at hu
      have hm' : m < i0 := by
        rcases hu with h | ⟨h, h', -⟩
        · exact h
        · exact absurd (by rw [h]) h'
      have e : m + 1 = i0 := by omega
      refine ⟨by rw [hup, e], hv0, by omega, by omega⟩

/-- The subtree of `v_(i+1)` in `T x`. -/
def inSub {D k : ℕ} (x : Fin D → Fin k) (i v : ℕ) : Prop :=
  v ≠ 0 ∧ (i < mLvl k v ∨ (mLvl k v = i ∧ mPrt k v = xAt x i))

/-- The only edge into the subtree of `v_(i+1)` comes from `v_i`. -/
theorem boundary_sub {D k : ℕ} (x : Fin D → Fin k) {i : ℕ}
    (u v : Fin (D * k + 1)) (hadj : millerAdj x u v) (hu : ¬ inSub x i u.val)
    (hv : inSub x i v.val) : u.val = mSpine x i ∧ v.val = mSpine x (i + 1) := by
  obtain ⟨hv0, hvs⟩ := hv
  rcases millerAdj_cases x u v hadj with ⟨hu0, hvp⟩ | ⟨-, hup⟩
  · exfalso
    rcases Nat.eq_zero_or_pos (mLvl k u.val) with h0 | hpos
    · rw [h0, inj_spine_zero] at hvp; exact hv0 hvp
    · obtain ⟨m, hm⟩ : ∃ m, mLvl k u.val = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      obtain ⟨hlu, -, -⟩ := decomp_node hu0 u.isLt
      rw [hm] at hvp hlu
      obtain ⟨h1, -⟩ := inj_spine_lvl x (show m < D by omega)
      rw [← hvp] at h1
      apply hu
      refine ⟨hu0, Or.inl ?_⟩
      rw [hm]; rw [h1] at hvs; omega
  · obtain ⟨hlv, hpv, hvd⟩ := decomp_node hv0 v.isLt
    rcases Nat.eq_zero_or_pos (mLvl k v.val) with h0 | hpos
    · rw [h0, inj_spine_zero] at hup
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨by rw [hup, inj_spine_zero], ?_⟩
      rw [spine_succ]; rw [h0] at hvd hvs; omega
    · obtain ⟨m, hm⟩ : ∃ m, mLvl k v.val = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hm] at hup hvs hvd hlv
      obtain ⟨h1, h2⟩ := inj_spine_lvl x (show m < D by omega)
      have hsu : mSpine x (m + 1) ≠ 0 := by rw [spine_succ]; omega
      have hmi : m < i := by
        by_contra hmi
        apply hu
        show u.val ≠ 0 ∧ _
        refine ⟨by rw [hup]; exact hsu, ?_⟩
        rw [hup, h1, h2]
        rcases Nat.lt_or_ge i m with h | h
        · exact Or.inl h
        · right
          have : m = i := by omega
          subst this; exact ⟨rfl, rfl⟩
      have hmi' : m + 1 = i := by omega
      subst hmi'
      refine ⟨hup, ?_⟩
      rw [spine_succ]; omega

/-- A walk from the root that reaches the subtree of `v_(i+1)` crosses the edge `v_i → v_(i+1)`. -/
theorem walk_cut {D k : ℕ} (x : Fin D → Fin k) {i : ℕ} (W : ℕ → Fin (D * k + 1))
    (hW : MillerTreeWalk x W) {r : ℕ} (hr : inSub x i (W r).val) :
    ∃ t, (W t).val = mSpine x i ∧ (W (t + 1)).val = mSpine x (i + 1) := by
  classical
  have h : ∃ r, inSub x i (W r).val := ⟨r, hr⟩
  have hF := Nat.find_spec h
  have h0 : Nat.find h ≠ 0 := by
    intro h0; rw [h0, hW.1] at hF; exact hF.1 (by simp)
  obtain ⟨t, ht⟩ : ∃ t, Nat.find h = t + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero h0).symm⟩
  have hnot : ¬ inSub x i (W t).val := Nat.find_min h (by omega)
  rw [ht] at hF
  refine ⟨t, ?_⟩
  rcases hW.2 t with he | hadj
  · rw [he] at hF; exact absurd hF hnot
  · exact boundary_sub x _ _ hadj hnot hF

/-- `missCount` from a first forward exit `F`. -/
theorem missCount_of {D k : ℕ} (x : Fin D → Fin k) (W : ℕ → Fin (D * k + 1)) (i : Fin D)
    (F : ℕ) (hF : (W F).val = mSpine x i.val ∧ (W (F + 1)).val = mSpine x (i.val + 1))
    (hmin : ∀ t < F, ¬ ((W t).val = mSpine x i.val ∧ (W (t + 1)).val = mSpine x (i.val + 1))) :
    missCount x W i = ((Finset.range F).filter (fun t => (W t).val = mSpine x i.val ∧
      (W (t + 1)).val ≠ 0 ∧ mLvl k (W (t + 1)).val = i.val ∧
      mPrt k (W (t + 1)).val ≠ xAt x i.val)).card := by
  have h : ∃ t, (W t).val = mSpine x i.val ∧ (W (t + 1)).val = mSpine x (i.val + 1) := ⟨F, hF⟩
  unfold missCount
  rw [dite_eq_left h]
  have hfind : Nat.find h = F := (Nat.find_eq_iff h).2 ⟨hF, hmin⟩
  convert rfl using 4
  exact hfind.symm

/-- If `Wx` leaves `v_(i0)` for `c_x = v^x_(i0+1)` at round `τ` (its first unsafe step), then `Wy`
makes one more leaf exit from `v_(i0)` before its first forward exit. -/
theorem miss_lt {D k : ℕ} (x y : Fin D → Fin k) (Wx Wy : ℕ → Fin (D * k + 1))
    (hWy : MillerTreeWalk y Wy) (ry : ℕ) (hry : (Wy ry).val = mSpine y D)
    {i0 : ℕ} (hi0 : i0 < D) (hagree : ∀ i < i0, xAt x i = xAt y i)
    (hne : xAt x i0 ≠ xAt y i0) (τ : ℕ)
    (hsafe : ∀ s ≤ τ, millerSafe x y (Wx s).val) (heq : ∀ s ≤ τ + 1, Wx s = Wy s)
    (hτ : (Wx τ).val = mSpine x i0) (hT : (Wx (τ + 1)).val = mSpine x (i0 + 1)) :
    missCount x Wx ⟨i0, hi0⟩ < missCount y Wy ⟨i0, hi0⟩ := by
  classical
  have hsp : mSpine x i0 = mSpine y i0 := inj_spine_agree x y hagree
  have hxa := xAt_lt x hi0
  have hyb := xAt_lt y hi0
  have hca := inj_spine_lvl x hi0
  have hcb := inj_spine_lvl y hi0
  have hca0 : mSpine x (i0 + 1) ≠ 0 := by rw [spine_succ]; omega
  have hcb0 : mSpine y (i0 + 1) ≠ 0 := by rw [spine_succ]; omega
  have hcane : mSpine x (i0 + 1) ≠ mSpine y (i0 + 1) := by
    rw [spine_succ, spine_succ]; omega
  have hunA : ¬ millerSafe x y (mSpine x (i0 + 1)) := by
    rw [inj_safe_iff x y hagree hne hca0, hca.1, hca.2]; omega
  have hunB : ¬ millerSafe x y (mSpine y (i0 + 1)) := by
    rw [inj_safe_iff x y hagree hne hcb0, hcb.1, hcb.2]; omega
  have hx : missCount x Wx ⟨i0, hi0⟩ = ((Finset.range τ).filter (fun t =>
      (Wx t).val = mSpine x i0 ∧ (Wx (t + 1)).val ≠ 0 ∧ mLvl k (Wx (t + 1)).val = i0 ∧
      mPrt k (Wx (t + 1)).val ≠ xAt x i0)).card := by
    apply missCount_of x Wx ⟨i0, hi0⟩ τ ⟨hτ, hT⟩
    intro t ht h
    apply hunA
    have h2 : (Wx (t + 1)).val = mSpine x (i0 + 1) := h.2
    rw [← h2]; exact hsafe (t + 1) (by omega)
  have hin : inSub y i0 (Wy ry).val := by
    rw [hry]
    obtain ⟨hl, hp⟩ := inj_spine_lvl y (show D - 1 < D by omega)
    have e : D - 1 + 1 = D := by omega
    have hs := spine_succ y (D - 1)
    rw [e] at hl hp hs
    refine ⟨by rw [hs]; omega, ?_⟩
    rw [hl, hp]
    rcases Nat.lt_or_ge i0 (D - 1) with h | h
    · exact Or.inl h
    · right
      have : D - 1 = i0 := by omega
      rw [this]; exact ⟨rfl, rfl⟩
  have hex := walk_cut y Wy hWy hin
  have hFs := Nat.find_spec hex
  have hy : missCount y Wy ⟨i0, hi0⟩ = ((Finset.range (Nat.find hex)).filter (fun t =>
      (Wy t).val = mSpine y i0 ∧ (Wy (t + 1)).val ≠ 0 ∧ mLvl k (Wy (t + 1)).val = i0 ∧
      mPrt k (Wy (t + 1)).val ≠ xAt y i0)).card :=
    missCount_of y Wy ⟨i0, hi0⟩ _ hFs (fun t ht => Nat.find_min hex ht)
  have hFgt : τ < Nat.find hex := by
    by_contra hle
    push Not at hle
    have h2 : (Wy (Nat.find hex + 1)).val = mSpine y (i0 + 1) := hFs.2
    rw [← heq _ (by omega)] at h2
    rcases Nat.lt_or_ge (Nat.find hex) τ with h | h
    · have := hsafe (Nat.find hex + 1) (by omega)
      rw [h2] at this; exact hunB this
    · have e : Nat.find hex = τ := by omega
      rw [e, hT] at h2; exact hcane h2
  rw [hx, hy]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨τ, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hFgt, ?_, ?_, ?_, ?_⟩
      · rw [← heq τ (by omega), hτ, hsp]
      · rw [← heq (τ + 1) le_rfl, hT]; exact hca0
      · rw [← heq (τ + 1) le_rfl, hT, hca.1]
      · rw [← heq (τ + 1) le_rfl, hT, hca.2]; exact hne
    · simp
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht ⊢
    obtain ⟨htτ, h1, h2, h3, h4⟩ := ht
    have hs := hsafe (t + 1) (by omega)
    rw [inj_safe_iff x y hagree hne h2] at hs
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [← heq t (by omega), h1, hsp]
    · rw [← heq (t + 1) (by omega)]; exact h2
    · rw [← heq (t + 1) (by omega)]; exact h3
    · rw [← heq (t + 1) (by omega)]; omega

/-- Injectivity: if the lockstep runs of two tree walks agree while both are safe and their miss vectors `missCount` coincide, then `x = y`. Take the first differing level `i0`; the first unsafe step of one walk forces a strictly smaller miss count at `i0` (`miss_lt`), contradicting equality. -/
theorem millerInj {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) (x y : Fin D → Fin k)
    (Wx Wy : ℕ → Fin (D * k + 1)) (hWx : MillerTreeWalk x Wx) (hWy : MillerTreeWalk y Wy)
    (rx ry : ℕ) (hrx : (Wx rx).val = mSpine x D) (hry : (Wy ry).val = mSpine y D)
    (hlock : ∀ t, (∀ s < t, millerSafe x y (Wx s).val) → Wx t = Wy t)
    (hg : missCount x Wx = missCount y Wy) : x = y := by
  classical
  by_contra hxy
  have hex : ∃ i, i < D ∧ xAt x i ≠ xAt y i := by
    by_contra h
    push Not at h
    apply hxy; funext j; apply Fin.ext
    have := h j.val j.isLt
    simpa [xAt, j.isLt] using this
  obtain ⟨i0, hi0D, hne, hagree⟩ : ∃ i0, i0 < D ∧ xAt x i0 ≠ xAt y i0 ∧
      ∀ i < i0, xAt x i = xAt y i := by
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi => ?_⟩
    have := Nat.find_min hex hi
    push Not at this
    exact this (lt_trans hi (Nat.find_spec hex).1)
  have hun : ¬ millerSafe x y (Wx rx).val := by
    rw [hrx]
    obtain ⟨hl, hp⟩ := inj_spine_lvl x (show D - 1 < D by omega)
    have e : D - 1 + 1 = D := by omega
    have hs := spine_succ x (D - 1)
    rw [e] at hl hp hs
    have h0 : mSpine x D ≠ 0 := by rw [hs]; omega
    rw [inj_safe_iff x y hagree hne h0, hl, hp]
    rintro (h | ⟨h, h1, -⟩)
    · omega
    · exact h1 (by rw [h])
  have hu : ∃ t, ¬ millerSafe x y (Wx t).val := ⟨rx, hun⟩
  have hT := Nat.find_spec hu
  have hT0 : Nat.find hu ≠ 0 := by
    intro h; rw [h, hWx.1] at hT; exact hT (Or.inl (by simp))
  obtain ⟨τ, hτ⟩ : ∃ τ, Nat.find hu = τ + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hT0).symm⟩
  have hsafe : ∀ s ≤ τ, millerSafe x y (Wx s).val := fun s hs =>
    not_not.mp (Nat.find_min hu (show s < Nat.find hu by omega))
  rw [hτ] at hT
  have heq : ∀ s ≤ τ + 1, Wx s = Wy s := fun s hs =>
    hlock s (fun s' hs' => hsafe s' (by omega))
  have hadj : millerAdj x (Wx τ) (Wx (τ + 1)) := by
    rcases hWx.2 τ with h | h
    · rw [h] at hT; exact absurd (hsafe τ le_rfl) hT
    · exact h
  obtain ⟨hu', hv0, hl, hp⟩ := boundary_safe x y hagree hne _ _ hadj (hsafe τ le_rfl) hT
  obtain ⟨-, -, hvd⟩ := decomp_node hv0 (Wx (τ + 1)).isLt
  rw [hl] at hvd
  have hg' := congrFun hg ⟨i0, hi0D⟩
  rcases hp with hp | hp
  · have hT' : (Wx (τ + 1)).val = mSpine x (i0 + 1) := by
      rw [spine_succ, ← hp]; exact hvd
    have := miss_lt x y Wx Wy hWy ry hry hi0D hagree hne τ hsafe heq hu' hT'
    omega
  · have hT' : (Wy (τ + 1)).val = mSpine y (i0 + 1) := by
      rw [← heq _ le_rfl, spine_succ, ← hp]; exact hvd
    have := miss_lt y x Wy Wx hWx rx hrx hi0D (fun i hi => (hagree i hi).symm) (Ne.symm hne) τ
      (fun s hs => by rw [← heq s (by omega)]; exact (inj_safe_symm x y _).1 (hsafe s hs))
      (fun s hs => (heq s hs).symm)
      (by rw [← heq τ (by omega), hu']; exact inj_spine_agree x y hagree) hT'
    omega

end MobilityMatters.Survey.TreasureHunt.AdviceLower
