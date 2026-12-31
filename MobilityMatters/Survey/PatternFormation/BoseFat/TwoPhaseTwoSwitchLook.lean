module

public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwoRule

@[expose] public section

/-!
# [Bose2020Fat] Phase 2 for the repaired program: the *Looks* once a `switchOff` robot exists

Hub task (piece of 6931).  The rule `phaseTwoRule` is our own (`BoseFat/TwoPhaseTwoRule`), not the printed Algorithm 3; no
survey row is booked here.

| Source | Lean declarations | Status |
| --- | --- | --- |
| obligation 3 of `TwoPhaseTwoRule` (ours; cf. Bose2020Fat Thm 6 pp.14-15) | `switchLook` | PROVED (for our own rule; the hypotheses are those of `SwitchLook`: `F.card = n`, `3 ≤ n`, a unit frame, `SwitchInv`) |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-! ### Sight -/

/-- Sight does not change when the two coordinates are swapped. -/
private theorem swL_swap {n : ℕ} {c : Config n} {i j : Fin n}
    (h : SeesFatBoundary (fun l => pt2 (c l 1) (c l 0)) i j) : SeesFatBoundary c i j := by
  let T : P ≃ₗᵢ[ℝ] P := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)
  have hT : ∀ z, T z = pt2 (z 1) (z 0) := fun z => by
    refine ext2 ?_ ?_ <;> simp [T, pt2, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply]
  have hTT : ∀ z, T (T z) = z := fun z => by
    rw [hT, hT]; exact ext2 rfl rfl
  have hd : ∀ p z, dist (T p) z = dist p (T z) := fun p z => by
    rw [← T.dist_map p (T z), hTT]
  obtain ⟨p, hp, q, hq, hs⟩ := h
  have hp : dist p (pt2 (c i 1) (c i 0)) = 1 := hp
  have hq : dist q (pt2 (c j 1) (c j 0)) = 1 := hq
  refine ⟨T p, ?_, T q, ?_, fun l hi hj => Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  · rw [Metric.mem_sphere, hd, hT]; exact hp
  · rw [Metric.mem_sphere, hd, hT]; exact hq
  · rintro x ⟨⟨a, b, ha, hb, hab, rfl⟩, hx⟩
    refine Set.eq_empty_iff_forall_notMem.mp (hs l hi hj) (a • p + b • q)
      ⟨⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    have e : a • T p + b • T q = T (a • p + b • q) := by simp [map_add, map_smul]
    rw [Metric.mem_closedBall, e, hd, hT] at hx
    exact Metric.mem_closedBall.2 hx

private theorem swL_fatSwap {n : ℕ} {c : Config n} (hc : FatConfig c) :
    FatConfig (fun l => pt2 (c l 1) (c l 0)) := fun i j hij => by
  have h := two_le_dist_iff.1 (hc i j hij)
  refine two_le_dist_iff.2 ?_
  show 4 ≤ (c i 1 - c j 1) ^ 2 + (c i 0 - c j 0) ^ 2
  linarith

/-- With nobody close on the left, a robot sees somebody of its column. -/
private theorem swL_seesOwn {n : ℕ} {c : Config n} (hc : FatConfig c) {i j : Fin n}
    (h : ∀ l, l ≠ i → c l 1 + 2 < c i 1 ∨ c i 1 ≤ c l 1) (hj : j ≠ i) (hij : c j 1 = c i 1) :
    ∃ m, m ≠ i ∧ c m 1 = c i 1 ∧ SeesFatBoundary c i m := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun l => l ≠ i ∧ c l 1 = c i 1) (fun l => |c l 0 - c i 0|)
    ⟨j, by simp [hj, hij]⟩
  obtain ⟨hm1, hm2⟩ : m ≠ i ∧ c m 1 = c i 1 := by simpa using hm
  have hne : ∀ a b, a ≠ b → c a 1 = c b 1 → c a 0 ≠ c b 0 := fun a b hab h1 h0 =>
    hab (hc.injective (ext2 h0 h1))
  have hmin : ∀ l, l ≠ i → c l 1 = c i 1 → |c m 0 - c i 0| ≤ |c l 0 - c i 0| :=
    fun l h1 h2 => hmin l (by simp [h1, h2])
  refine ⟨m, hm1, hm2, ?_⟩
  rcases lt_or_gt_of_ne (hne m i hm1 hm2) with hs | hs
  · refine sees_comm.1 (sees_neighbour hm2 hs fun l h1 h2 => ?_)
    rcases h l h2 with h' | h'
    · left; linarith
    · refine Or.inr ⟨by linarith, fun e => ?_⟩
      have h3 := hmin l h2 (e.trans hm2)
      have h4 := hne l m h1 e
      rw [abs_of_neg (sub_neg.2 hs)] at h3
      by_contra hcon
      push Not at hcon
      rw [abs_of_nonpos (by linarith [hcon.2])] at h3
      exact h4 (le_antisymm (by linarith) hcon.1)
  · refine sees_neighbour hm2.symm hs fun l h1 h2 => ?_
    rcases h l h1 with h' | h'
    · exact Or.inl h'
    · refine Or.inr ⟨h', fun e => ?_⟩
      have h3 := hmin l h1 e
      have h4 := hne l m h2 (e.trans hm2.symm)
      rw [abs_of_pos (sub_pos.2 hs)] at h3
      by_contra hcon
      push Not at hcon
      rw [abs_of_nonneg (by linarith [hcon.1])] at h3
      exact h4 (le_antisymm hcon.2 (by linarith))

/-- If somebody is less than `4` away on the side `d` in height, somebody such is in sight. -/
private theorem swL_seesLow {n : ℕ} {c : Config n} (hc : FatConfig c) {i l : Fin n} {d : ℝ}
    (hd : d = 1 ∨ d = -1) (hl : l ≠ i) (h : d * (c l 0 - c i 0) < 4) :
    ∃ m, m ≠ i ∧ d * (c m 0 - c i 0) < 4 ∧ SeesFatBoundary c i m := by
  have hc' := swL_fatSwap hc
  by_cases hA : ∃ l, l ≠ i ∧ 0 < d * (c l 0 - c i 0) ∧ d * (c l 0 - c i 0) < 4
  · obtain ⟨l, hl, h0, h4⟩ := hA
    obtain ⟨m, ⟨h1, h2⟩, h3⟩ := sees_first_blocker hc' (i := i) (j := l) (d := d)
      (X := d * (c l 0 - c i 0) / 2 + 1) hd (fun m => m ≠ i ∧ d * (c m 0 - c i 0) < 4)
      (by linarith) hl
      (by show |d * (c l 0 - c i 0) - (d * (c l 0 - c i 0) / 2 + 1)| < 1
          exact abs_lt.2 ⟨by linarith, by linarith⟩)
      (fun m hm hK => by
        right
        show d * (c l 0 - c i 0) / 2 + 1 + 1 < d * (c m 0 - c i 0)
        have : ¬ d * (c m 0 - c i 0) < 4 := fun h => hK ⟨hm, h⟩
        linarith)
    exact ⟨m, h1, h2, swL_swap h3⟩
  by_cases hB : ∃ l, l ≠ i ∧ d * (c l 0 - c i 0) < 0
  · obtain ⟨l, hl, h0⟩ := hB
    obtain ⟨Z, hZ1, hZ2⟩ := exists_between
      (show max 1 (-d * (c l 0 - c i 0) - 1) < -d * (c l 0 - c i 0) + 1 from
        max_lt (by linarith) (by linarith))
    obtain ⟨hZ3, hZ4⟩ := max_lt_iff.1 hZ1
    obtain ⟨m, ⟨h1, h2⟩, h3⟩ := sees_first_blocker hc' (i := i) (j := l) (d := -d) (X := Z)
      (by rcases hd with rfl | rfl <;> norm_num) (fun m => m ≠ i ∧ d * (c m 0 - c i 0) < 4)
      hZ3 hl
      (by show |-d * (c l 0 - c i 0) - Z| < 1
          exact abs_lt.2 ⟨by linarith, by linarith⟩)
      (fun m hm hK => by
        left
        show -d * (c m 0 - c i 0) ≤ 0
        have : ¬ d * (c m 0 - c i 0) < 4 := fun h => hK ⟨hm, h⟩
        linarith)
    exact ⟨m, h1, h2, swL_swap h3⟩
  push Not at hA hB
  have hz : ∀ m, m ≠ i → d * (c m 0 - c i 0) < 4 → c m 0 = c i 0 := fun m hm h4 => by
    have h1 := hB m hm
    have h2 : d * (c m 0 - c i 0) = 0 :=
      le_antisymm (not_lt.1 fun h0 => absurd h4 (not_lt.2 (hA m hm h0))) h1
    rcases hd with rfl | rfl <;> linarith
  obtain ⟨m, h1, h2, h3⟩ := swL_seesOwn hc' (i := i) (j := l) (fun m hm => by
    show c m 0 + 2 < c i 0 ∨ c i 0 ≤ c m 0
    by_cases h4 : d * (c m 0 - c i 0) < 4
    · exact Or.inr (hz m hm h4).ge
    · rcases hd with rfl | rfl
      · right; linarith
      · left; linarith) hl (hz l hl h)
  have h2 : c m 0 = c i 0 := h2
  exact ⟨m, h1, by rw [h2]; simp, swL_swap h3⟩

/-! ### A state of `SwitchInv` -/

private theorem swL_x {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n} {X : ℝ}
    {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g) {j : Fin n} (hj : j ≠ e)
    (k : Fin 2) : g.pos j k = h j k := by rw [(H.rest j hj).1]

private theorem swL_or {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n} {X : ℝ}
    {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g) {j : Fin n} (hj : j ≠ e) :
    h j 1 ≤ X ∨ (X + pairGap F + 3 < h j 1 ∧ g.lt j = off) := by
  rcases le_or_gt (h j 1) X with h' | h'
  · exact Or.inl h'
  · exact Or.inr (H.right j hj h')

private theorem swL_col {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n} {X : ℝ}
    {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g) {i j : Fin n} (hi : i ≠ e)
    (hj : j ≠ e) (hX : h i 1 ≤ X) (hij : h i 1 < h j 1) : h i 1 + pairGap F ≤ h j 1 := by
  rcases swL_or H hj with h' | h'
  · exact H.gaps i j hi hj hij h'
  · linarith [h'.1]

private theorem swL_exX {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n} {X : ℝ}
    {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g) :
    ∃ a, a ≠ e ∧ h a 1 = X := by
  have hf := H.fits
  cases o with
  | mate f => exact ⟨f, hf.1, hf.2.1⟩
  | axis a b L Y => exact ⟨a, hf.1, hf.2.2.1⟩

private theorem swL_colours {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n}
    {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g) (j : Fin n) :
    (g.lt j = off ∨ g.lt j = move ∨ g.lt j = ready ∨ g.lt j = symmetry ∨ g.lt j = switchOff) ∧
      (g.lt j = switchOff → j = e) := by
  by_cases hj : j = e
  · rw [hj, H.light]; simp
  · rcases H.lights j hj with h | h | ⟨h | h, -⟩ <;> simp only [h, or_true, true_or, true_and] <;>
      first | exact fun h => absurd h (by decide) | (rw [h.1]; decide)

private theorem swL_colL {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n}
    {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g) (j : Fin n) :
    g.lt j ≠ leader ∧ g.lt j ≠ done ∧ g.lt j ≠ interior ∧ g.lt j ≠ failed := by
  rcases (swL_colours H j).1 with h | h | h | h | h <;> rw [h] <;> decide

/-- The nearest column on the left is in sight of the `switchOff` robot. -/
private theorem swL_left {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n}
    {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g)
    (h2 : 2 < pairGap F) (hx : g.pos e 1 ≤ X + pairGap F) {l : Fin n} (hl : l ≠ e)
    (hlt : h l 1 < g.pos e 1) : ∃ m, m ≠ e ∧ SeesFatBoundary g.pos e m ∧ h m 1 < g.pos e 1 ∧
      ∀ l, l ≠ e → h l 1 < g.pos e 1 → h l 1 ≤ h m 1 := by
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun l => l ≠ e ∧ h l 1 < g.pos e 1) (fun l => h l 1) ⟨l, by simp [hl, hlt]⟩
  obtain ⟨hw1, hw2⟩ : w ≠ e ∧ h w 1 < g.pos e 1 := by simpa using hw
  have hmax : ∀ l, l ≠ e → h l 1 < g.pos e 1 → h l 1 ≤ h w 1 :=
    fun l h1 h2 => hmax l (by simp [h1, h2])
  have hwX : h w 1 ≤ X := (swL_or H hw1).resolve_right fun h' => by linarith [h'.1]
  obtain ⟨m, h1, h3, h4, h5⟩ := sees_near_group H.fat (i := e) (j := w) (d := -1)
    (o := g.pos e 1 - h w 1) (T := g.pos e 1 - h w 1 + pairGap F) (Or.inr rfl) (by linarith)
    (by linarith) (fun l hl h0 => by
      rw [swL_x H hl] at h0 ⊢
      have h3 := hmax l hl (by linarith)
      rcases h3.eq_or_lt with h3 | h3
      · left; linarith
      · right; linarith [swL_col H hl hw1 (by linarith) h3])
    (by rw [swL_x H hw1]; linarith) (by rw [swL_x H hw1]; linarith)
  rw [swL_x H h1] at h3 h4
  exact ⟨m, h1, h5, by linarith, fun l hl hlt => by linarith [hmax l hl hlt]⟩

/-- With nobody on its left, the `switchOff` robot sees somebody of the leftmost column. -/
private theorem swL_min {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n}
    {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g)
    (h2 : 2 < pairGap F) (hall : ∀ l, l ≠ e → g.pos e 1 ≤ h l 1) :
    ∃ m, m ≠ e ∧ SeesFatBoundary g.pos e m ∧ ∀ l, l ≠ e → h m 1 ≤ h l 1 := by
  obtain ⟨a, ha, haX⟩ := swL_exX H
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun l => l ≠ e) (fun l => h l 1) ⟨a, by simp [ha]⟩
  have hw1 : w ≠ e := by simpa using hw
  have hmin : ∀ l, l ≠ e → h w 1 ≤ h l 1 := fun l h1 => hmin l (by simp [h1])
  have hwX : h w 1 ≤ X := haX ▸ hmin a ha
  rcases (hall w hw1).eq_or_lt with h0 | h0
  · obtain ⟨m, h1, h3, h4⟩ := swL_seesOwn H.fat (i := e) (j := w)
      (fun l hl => Or.inr (by rw [swL_x H hl]; exact hall l hl)) hw1
      (by rw [swL_x H hw1]; exact h0.symm)
    rw [swL_x H h1] at h3
    exact ⟨m, h1, h4, fun l hl => by linarith [hall l hl]⟩
  · obtain ⟨m, h1, h3, h4, h5⟩ := sees_near_group H.fat (i := e) (j := w) (d := 1)
      (o := h w 1 - g.pos e 1) (T := h w 1 - g.pos e 1 + pairGap F) (Or.inl rfl) (by linarith)
      (by linarith) (fun l hl _ => by
        rw [swL_x H hl]
        rcases (hmin l hl).eq_or_lt with h3 | h3
        · left; linarith
        · right; linarith [swL_col H hw1 hl hwX h3])
      (by rw [swL_x H hw1]; linarith) (by rw [swL_x H hw1]; linarith)
    rw [swL_x H h1] at h4
    exact ⟨m, h1, h5, fun l hl => by linarith [hmin l hl]⟩

/-- A robot that has not reacted yet and the `switchOff` robot see each other. -/
private theorem swL_unaware {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n}
    {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g)
    (h2 : 2 < pairGap F) {i : Fin n} (hi : Unaware e g i) : SeesFatBoundary g.pos e i := by
  obtain ⟨hX, hs, -, -⟩ := H.unaware i hi
  have hf := H.fits
  have hie := hi.1
  cases o with
  | mate f =>
    have hs : g.pos e 1 = X := hs
    obtain ⟨m, h1, h3, h4⟩ := swL_seesOwn H.fat (i := e) (j := i) (fun l hl => by
      rw [swL_x H hl, hs]
      rcases lt_or_ge (h l 1) X with h' | h'
      · left; linarith [H.gaps l i hl hie (by rw [hX]; exact h') hX.le]
      · exact Or.inr h') hie (by rw [swL_x H hie, hs, hX])
    rw [swL_x H h1, hs] at h3
    rwa [hf.2.2 i hie hX, ← hf.2.2 m h1 h3]
  | axis a b L Y =>
    have hs : g.pos e 0 = L ∧ g.pos e 1 = Y := hs
    obtain ⟨-, -, -, -, -, -, -, h3, h4⟩ := hf
    refine sees_comm.1 (sees_facing H.fat (by rw [swL_x H hie, hs.2, hX]; linarith) fun l => ?_)
    rw [swL_x H hie, hX, hs.2]
    by_cases hl : l = e
    · right; rw [hl, hs.2]
    · rw [swL_x H hl]
      rcases le_or_gt (h l 1) X with h' | h'
      · exact Or.inl h'
      · exact Or.inr (h4 l hl h')

/-! ### The view -/

/-- What the view `v` of robot `i` contains, up to the sign `σ` of the height. -/
structure SwitchView {n : ℕ} (g : GS n (Fin 10)) (i : Fin n) (σ a b : ℝ) (T : Fin n → P)
    (v : FView 0) : Prop where
  sign : σ = 1 ∨ σ = -1
  own0 : v.own 0 = σ * (g.pos i 0 - a)
  own1 : v.own 1 = g.pos i 1 - b
  loc0 : ∀ j, T j 0 = σ * (g.pos j 0 - a)
  loc1 : ∀ j, T j 1 = g.pos j 1 - b
  mem : ∀ q, q ∈ lights v ↔ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ q = (T j, g.lt j)

private theorem swL_view {n : ℕ} {g : GS n (Fin 10)} {Fr : Frame} (hU : UnitFrame Fr)
    (hg : FatConfig g.pos) (i : Fin n) : ∃ σ : ℝ,
    SwitchView g i σ (Fr.origin 0) (Fr.origin 1) (fun j => Fr.toLocal (g.pos j)) (viewTwo Fr g i) ∧
      ∀ y x : ℝ, Fr.toGlobal (pt2 y x) 0 = Fr.origin 0 + σ * y ∧
        Fr.toGlobal (pt2 y x) 1 = Fr.origin 1 + x := by
  obtain ⟨σ, hσ, hl, hG⟩ := hU.coord
  have ho : (viewTwo Fr g i).own = Fr.toLocal (g.pos i) := viewTwo_own.1
  exact ⟨σ, ⟨hσ, by rw [ho]; exact (hl _).1, by rw [ho]; exact (hl _).2, fun j => (hl _).1,
    fun j => (hl _).2, fun q => mem_viewTwo hg⟩, hG⟩

private theorem SwitchView.left {n : ℕ} {g : GS n (Fin 10)} {i : Fin n} {σ a b : ℝ}
    {T : Fin n → P} {v : FView 0} (V : SwitchView g i σ a b T v) (q : P × Fin 10) :
    q ∈ leftOf v ↔ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ g.pos j 1 < g.pos i 1 ∧
      q = (T j, g.lt j) := by
  rw [leftOf, Finset.mem_filter, V.mem, V.own1]
  constructor
  · rintro ⟨⟨j, h1, h2, rfl⟩, h3⟩
    simp only [V.loc1] at h3
    exact ⟨j, h1, h2, by linarith, rfl⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩
    exact ⟨⟨j, h1, h2, rfl⟩, by simp only [V.loc1]; linarith⟩

private theorem SwitchView.right {n : ℕ} {g : GS n (Fin 10)} {i : Fin n} {σ a b : ℝ}
    {T : Fin n → P} {v : FView 0} (V : SwitchView g i σ a b T v) (q : P × Fin 10) :
    q ∈ rightOf v ↔ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ g.pos i 1 < g.pos j 1 ∧
      q = (T j, g.lt j) := by
  rw [rightOf, Finset.mem_filter, V.mem, V.own1]
  constructor
  · rintro ⟨⟨j, h1, h2, rfl⟩, h3⟩
    simp only [V.loc1] at h3
    exact ⟨j, h1, h2, by linarith, rfl⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩
    exact ⟨⟨j, h1, h2, rfl⟩, by simp only [V.loc1]; linarith⟩

private theorem SwitchView.own {n : ℕ} {g : GS n (Fin 10)} {i : Fin n} {σ a b : ℝ}
    {T : Fin n → P} {v : FView 0} (V : SwitchView g i σ a b T v) (q : P × Fin 10) :
    q ∈ ownCol v ↔ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ g.pos j 1 = g.pos i 1 ∧
      q = (T j, g.lt j) := by
  rw [ownCol, Finset.mem_filter, V.mem, V.own1]
  constructor
  · rintro ⟨⟨j, h1, h2, rfl⟩, h3⟩
    simp only [V.loc1] at h3
    exact ⟨j, h1, h2, by linarith, rfl⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩
    exact ⟨⟨j, h1, h2, rfl⟩, by simp only [V.loc1]; linarith⟩

/-- A robot of the nearest column in sight on the left. -/
private theorem SwitchView.leftCol {n : ℕ} {g : GS n (Fin 10)} {i : Fin n} {σ a b : ℝ}
    {T : Fin n → P} {v : FView 0} (V : SwitchView g i σ a b T v) (q : P × Fin 10) :
    q ∈ leftCol v ↔ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ g.pos j 1 < g.pos i 1 ∧
      q = (T j, g.lt j) ∧ ∀ l, l ≠ i → SeesFatBoundary g.pos i l → g.pos l 1 < g.pos i 1 →
        g.pos l 1 ≤ g.pos j 1 := by
  rw [Two.leftCol, Finset.mem_filter, V.left]
  constructor
  · rintro ⟨⟨j, h1, h2, h3, rfl⟩, h4⟩
    refine ⟨j, h1, h2, h3, rfl, fun l h5 h6 h7 => ?_⟩
    have := h4 _ ((V.left _).2 ⟨l, h5, h6, h7, rfl⟩)
    simp only [V.loc1] at this
    linarith
  · rintro ⟨j, h1, h2, h3, rfl, h4⟩
    refine ⟨⟨j, h1, h2, h3, rfl⟩, fun r hr => ?_⟩
    obtain ⟨l, h5, h6, h7, rfl⟩ := (V.left r).1 hr
    simp only [V.loc1]
    linarith [h4 l h5 h6 h7]

/-- The coordinate of the nearest column in sight on the left. -/
private theorem SwitchView.sup {n : ℕ} {g : GS n (Fin 10)} {i : Fin n} {σ a b : ℝ}
    {T : Fin n → P} {v : FView 0} (V : SwitchView g i σ a b T v) (hne : (leftOf v).Nonempty)
    {m : Fin n} (h1 : m ≠ i) (h2 : SeesFatBoundary g.pos i m) (h3 : g.pos m 1 < g.pos i 1)
    (h4 : ∀ l, l ≠ i → SeesFatBoundary g.pos i l → g.pos l 1 < g.pos i 1 → g.pos l 1 ≤ g.pos m 1) :
    (leftOf v).sup' hne (fun q => q.1 1) = g.pos m 1 - b := by
  refine le_antisymm (Finset.sup'_le _ _ fun q hq => ?_) ?_
  · obtain ⟨l, h5, h6, h7, rfl⟩ := (V.left q).1 hq
    simp only [V.loc1]
    linarith [h4 l h5 h6 h7]
  · have := Finset.le_sup' (fun q : P × Fin 10 => q.1 1) ((V.left _).2 ⟨m, h1, h2, h3, rfl⟩)
    simp only [V.loc1] at this
    exact this

private theorem SwitchView.minX {n : ℕ} {g : GS n (Fin 10)} {i : Fin n} {σ a b : ℝ}
    {T : Fin n → P} {v : FView 0} (V : SwitchView g i σ a b T v)
    {m : Fin n} (h1 : m ≠ i) (h2 : SeesFatBoundary g.pos i m)
    (h4 : ∀ l, l ≠ i → g.pos m 1 ≤ g.pos l 1) : minX v = g.pos m 1 - b := by
  have hm := (V.mem _).2 ⟨m, h1, h2, rfl⟩
  rw [BoseFat.minX, dif_pos ⟨_, hm⟩]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun q hq => ?_)
  · have := Finset.inf'_le (fun q : P × Fin 10 => q.1 1) hm
    simp only [V.loc1] at this
    exact this
  · obtain ⟨l, h5, h6, rfl⟩ := (V.mem q).1 hq
    simp only [V.loc1]
    linarith [h4 l h5]

/-- `leaderReady` over the robots in sight is `ClearOf` over all robots. -/
private theorem swL_ready {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n}
    {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g) {σ a b : ℝ}
    {T : Fin n → P} {v : FView 0} (V : SwitchView g e σ a b T v) :
    leaderReady v ↔ ClearOf h e (g.pos e 0) := by
  have key : ∀ d : ℝ, d = 1 ∨ d = -1 →
      (∀ j, j ≠ e → SeesFatBoundary g.pos e j → 4 ≤ d * (g.pos j 0 - g.pos e 0)) →
      ∀ j, j ≠ e → 4 ≤ d * (h j 0 - g.pos e 0) := fun d hd hall j hj => by
    by_contra hc
    rw [← swL_x H hj] at hc
    obtain ⟨m, h1, h2, h3⟩ := swL_seesLow H.fat hd hj (not_le.1 hc)
    linarith [hall m h1 h3]
  have hup : (∀ q ∈ lights v, v.own 0 + 4 ≤ q.1 0) ↔
      ∀ j, j ≠ e → 4 ≤ σ * (h j 0 - g.pos e 0) := by
    constructor
    · refine fun hq => key σ V.sign fun j h1 h2 => ?_
      have := hq _ ((V.mem _).2 ⟨j, h1, h2, rfl⟩)
      simp only [V.loc0, V.own0] at this
      linarith
    · intro hq q hq'
      obtain ⟨j, h1, -, rfl⟩ := (V.mem q).1 hq'
      have := hq j h1
      simp only [V.loc0, V.own0, swL_x H h1]
      linarith
  have hdn : (∀ q ∈ lights v, q.1 0 + 4 ≤ v.own 0) ↔
      ∀ j, j ≠ e → 4 ≤ -σ * (h j 0 - g.pos e 0) := by
    constructor
    · refine fun hq => key (-σ) (by rcases V.sign with h | h <;> rw [h] <;> norm_num)
        fun j h1 h2 => ?_
      have := hq _ ((V.mem _).2 ⟨j, h1, h2, rfl⟩)
      simp only [V.loc0, V.own0] at this
      linarith
    · intro hq q hq'
      obtain ⟨j, h1, -, rfl⟩ := (V.mem q).1 hq'
      have := hq j h1
      simp only [V.loc0, V.own0, swL_x H h1]
      linarith
  rw [leaderReady, hup, hdn, ClearOf]
  rcases V.sign with rfl | rfl
  · exact or_congr (forall₂_congr fun j _ => ⟨fun h => by linarith, fun h => by linarith⟩)
      (forall₂_congr fun j _ => ⟨fun h => by linarith, fun h => by linarith⟩)
  · rw [or_comm]
    exact or_congr (forall₂_congr fun j _ => ⟨fun h => by linarith, fun h => by linarith⟩)
      (forall₂_congr fun j _ => ⟨fun h => by linarith, fun h => by linarith⟩)

/-! ### The other robots -/

/-- A robot at mid-height of two `symmetry` robots has the `switchOff` robot between them and itself;
so its left column in sight is not these two. -/
private theorem swL_notMiddle {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n}
    {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g)
    (h2 : 2 < pairGap F) {i : Fin n} (hi : i ≠ e) {σ a b : ℝ}
    {T : Fin n → P} {v : FView 0} (V : SwitchView g i σ a b T v) :
    ¬ ((leftCol v).card = 2 ∧ (∀ q ∈ leftCol v, q.2 = symmetry) ∧
      (∀ q ∈ leftCol v, ∀ r ∈ leftCol v, q ≠ r → q.1 0 + r.1 0 = 2 * v.own 0)) := by
  rintro ⟨hc, hs, hm⟩
  obtain ⟨q, r, hqr, hset⟩ := Finset.card_eq_two.1 hc
  have hq : q ∈ leftCol v := by rw [hset]; simp
  have hr : r ∈ leftCol v := by rw [hset]; simp
  have hsum := hm q hq r hr hqr
  have sq := hs q hq
  have sr := hs r hr
  obtain ⟨j, hj1, hj2, hj3, rfl, hj4⟩ := (V.leftCol q).1 hq
  obtain ⟨k, hk1, hk2, hk3, rfl, hk4⟩ := (V.leftCol r).1 hr
  have hjk : j ≠ k := fun e => hqr (by rw [e])
  have sq : g.lt j = symmetry := sq
  have sr : g.lt k = symmetry := sr
  have ne : ∀ l, g.lt l = symmetry → l ≠ e := fun l hl he => by
    rw [he, H.light] at hl; exact absurd hl (by decide)
  have je := ne j sq
  have ke := ne k sr
  obtain ⟨jX, hstart, -, -⟩ := H.unaware j ⟨je, Or.inr sq⟩
  obtain ⟨kX, -, -, -⟩ := H.unaware k ⟨ke, Or.inr sr⟩
  have hf := H.fits
  cases o with
  | mate f => exact hjk ((hf.2.2 j je jX).trans (hf.2.2 k ke kX).symm)
  | axis c d L Y =>
    have hstart : g.pos e 0 = L ∧ g.pos e 1 = Y := hstart
    obtain ⟨-, -, -, -, -, hL, h3, h4, h5⟩ := hf
    have hsum' : h j 0 + h k 0 = 2 * L := by
      rcases h3 j je jX with rfl | rfl <;> rcases h3 k ke kX with rfl | rfl
      · exact absurd rfl hjk
      · exact hL
      · linarith
      · exact absurd rfl hjk
    have hi0 : h i 0 = L := by
      simp only [V.loc0, V.own0, swL_x H je, swL_x H ke, swL_x H hi] at hsum
      rcases V.sign with rfl | rfl <;> linarith
    rw [swL_x H je, swL_x H hi, jX] at hj3
    have hY := h5 i hi hj3
    have hfar := two_le_dist_iff.1 (H.fat i e hi)
    rw [swL_x H hi, swL_x H hi, hi0, hstart.1, hstart.2] at hfar
    have hfar : Y + 2 ≤ h i 1 := by nlinarith
    obtain ⟨m, ⟨h6, h7⟩, h8⟩ := sees_first_blocker H.fat (i := i) (j := e) (d := -1)
      (X := h i 1 - Y) (Or.inr rfl) (fun m => X < g.pos m 1 ∧ g.pos m 1 < h i 1) (by linarith)
      hi.symm (by rw [hstart.2, swL_x H hi]; exact abs_lt.2 ⟨by linarith, by linarith⟩)
      (fun l _ hK => by
        rw [swL_x H hi]
        rcases le_or_gt (h i 1) (g.pos l 1) with h' | h'
        · left; linarith
        · right
          have : ¬ X < g.pos l 1 := fun h'' => hK ⟨h'', h'⟩
          linarith)
    have := hj4 m (fun e => by rw [e, swL_x H hi] at h7; exact lt_irrefl _ h7) h8
      (by rw [swL_x H hi]; exact h7)
    rw [swL_x H je, jX] at this
    linarith

private theorem swL_offRule {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n}
    {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g)
    (h2 : 2 < pairGap F) {i : Fin n} (hi : i ≠ e) {σ a b : ℝ}
    {T : Fin n → P} {v : FView 0} (V : SwitchView g i σ a b T v) : offRule v = showing v off := by
  rw [offRule, if_neg, if_neg (swL_notMiddle H h2 hi V)]
  rintro ⟨hc, hs, -⟩
  obtain ⟨q, hq⟩ : (leftCol v).Nonempty := Finset.card_pos.1 (by omega)
  have := hs q hq
  obtain ⟨j, -, -, -, rfl, -⟩ := (V.leftCol q).1 hq
  exact (swL_colL H j).2.2.2 this

/-- What the robots other than `e` compute. -/
private theorem swL_others {n : ℕ} {F : Multiset P} {s2 : PatternRule} {h : Config n} {e : Fin n}
    {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} {Fr : Frame} (hU : UnitFrame Fr)
    (H : SwitchInv F (ruleTwo s2 F n) h e X o g) (h2 : 2 < pairGap F) {i : Fin n} (hi : i ≠ e) :
    ruleTwo s2 F n (oview .unlimited (fatSight n) Fr (cur g) i) = showing (viewTwo Fr g i)
      (if g.lt i = off then off else if g.lt i = move then
        if SeesFatBoundary g.pos i e ∧ g.pos e 1 < h i 1 then off else move else move) := by
  have hl : ∀ j, g.lt j ≠ leader ∧ g.lt j ≠ done :=
    fun j => ⟨(swL_colL H j).1, (swL_colL H j).2.1⟩
  obtain ⟨σ, V, -⟩ := swL_view hU H.fat i
  have hlight : light (viewTwo Fr g i) = g.lt i := viewTwo_own.2
  have hsee : sees (viewTwo Fr g i) switchOff ↔ SeesFatBoundary g.pos i e := by
    constructor
    · rintro ⟨q, hq, h'⟩
      obtain ⟨j, -, h3, rfl⟩ := (V.mem q).1 hq
      rwa [(swL_colours H j).2 h'] at h3
    · exact fun h' => ⟨_, (V.mem _).2 ⟨e, hi.symm, h', rfl⟩, H.light⟩
  by_cases h0 : g.lt i = off
  · rw [if_pos h0]
    have hleft : ∃ j, g.pos j 1 < g.pos i 1 := by
      by_cases hm : ∀ j, j ≠ e → h i 1 ≤ h j 1
      · exact ⟨e, by rw [swL_x H hi]; exact H.first i hi (Or.inl h0) hm⟩
      · push Not at hm
        obtain ⟨j, h1, h3⟩ := hm
        exact ⟨j, by rw [swL_x H hi, swL_x H h1]; exact h3⟩
    by_cases hq : ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ phaseTwoColour (g.lt j)
    · rw [look_phaseTwo H.fat s2 F hl (Or.inr hq)]
      generalize viewTwo Fr g i = v at V hlight hsee ⊢
      rw [h0] at hlight
      unfold phaseTwoRule
      rw [hlight, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      by_cases hs : sees v switchOff
      · rw [if_pos hs, if_neg (by decide), stay, hlight, showing]
      · rw [if_neg hs, if_pos rfl]; exact swL_offRule H h2 hi V
    · push Not at hq
      exact look_quiet hU H.fat s2 F hl h0 hq hleft fun j _ => (swL_colL H j).2.2.1
  rw [if_neg h0]
  have hc : phaseTwoColour (g.lt i) := by
    rcases (swL_colours H i).1 with h | h | h | h | h
    · exact absurd h h0
    all_goals rw [h]; unfold phaseTwoColour; decide
  rw [look_phaseTwo H.fat s2 F hl (Or.inl hc)]
  by_cases hm : g.lt i = move
  · rw [if_pos hm]
    generalize viewTwo Fr g i = v at V hlight hsee ⊢
    rw [hm] at hlight
    unfold phaseTwoRule
    rw [hlight, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    have : (∃ q ∈ lights v, q.2 = switchOff ∧ q.1 1 < v.own 1) ↔
        SeesFatBoundary g.pos i e ∧ g.pos e 1 < h i 1 := by
      constructor
      · rintro ⟨q, hq, h', h3⟩
        obtain ⟨j, -, h4, rfl⟩ := (V.mem q).1 hq
        obtain rfl := (swL_colours H j).2 h'
        simp only [V.loc1, V.own1, swL_x H hi] at h3
        exact ⟨h4, by linarith⟩
      · rintro ⟨h', h3⟩
        refine ⟨_, (V.mem _).2 ⟨e, hi.symm, h', rfl⟩, H.light, ?_⟩
        simp only [V.loc1, V.own1, swL_x H hi]
        linarith
    by_cases h' : SeesFatBoundary g.pos i e ∧ g.pos e 1 < h i 1
    · rw [if_pos h', if_pos (this.2 h')]
    · rw [if_neg h', if_neg (fun h'' => h' (this.1 h''))]
  · rw [if_neg hm]
    have hr : g.lt i = ready ∨ g.lt i = symmetry := by
      rcases (swL_colours H i).1 with h | h | h | h | h
      · exact absurd h h0
      · exact absurd h hm
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd ((swL_colours H i).2 h) hi
    have hs := hsee.2 (sees_comm.1 (swL_unaware H h2 ⟨hi, hr⟩))
    generalize viewTwo Fr g i = v at V hlight hs ⊢
    unfold phaseTwoRule
    rcases hr with hr | hr <;> rw [hr] at hlight <;>
      rw [hlight, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_pos hs, if_pos (by decide)]

/-! ### The `switchOff` robot -/

private theorem swL_notWaits {n : ℕ} {g : GS n (Fin 10)} {e : Fin n}
    (hu : ∀ i, ¬ Unaware e g i) {σ a b : ℝ} {T : Fin n → P} {v : FView 0}
    (V : SwitchView g e σ a b T v) : ¬ (sees v symmetry ∨ sees v ready) := by
  rintro (⟨q, hq, h'⟩ | ⟨q, hq, h'⟩) <;> obtain ⟨j, h1, -, rfl⟩ := (V.mem q).1 hq
  · exact hu j ⟨h1, Or.inr h'⟩
  · exact hu j ⟨h1, Or.inl h'⟩

/-- The robot is not clear: along the axis to the column at distance `pairGap`, or vertically. -/
private theorem swL_goes {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n}
    {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g)
    (h2 : 2 < pairGap F)
    (hL : o.Leaves F h X (g.pos e) (g.pos e)) (hu : ∀ i, ¬ Unaware e g i)
    (hc : ¬ ClearOf h e (g.pos e 0)) {σ a b : ℝ} {T : Fin n → P} {v : FView 0}
    (V : SwitchView g e σ a b T v) {G : P → P}
    (hG : ∀ y x : ℝ, G (pt2 y x) 0 = a + σ * y ∧ G (pt2 y x) 1 = b + x) :
    (switchRule F v).1 = switchOff ∧ o.Goes F h X (g.pos e) (G (switchRule F v).2) := by
  rw [switchRule, if_neg (swL_notWaits hu V), if_neg (fun h' => hc ((swL_ready H V).1 h'))]
  have hf := H.fits
  -- the two vertical moves
  have down : ∀ w, G (pt2 (min w (v.own 0 - 1)) (v.own 1)) 1 = g.pos e 1 ∧
      σ * G (pt2 (min w (v.own 0 - 1)) (v.own 1)) 0 + 1 ≤ σ * g.pos e 0 := fun w => by
    have h3 := min_le_right w (v.own 0 - 1)
    rw [(hG _ _).1, (hG _ _).2, V.own1]
    refine ⟨by ring, ?_⟩
    rw [V.own0] at h3 ⊢
    rcases V.sign with rfl | rfl <;> linarith
  have up : ∀ w, G (pt2 (max w (v.own 0 + 1)) (v.own 1)) 1 = g.pos e 1 ∧
      σ * g.pos e 0 + 1 ≤ σ * G (pt2 (max w (v.own 0 + 1)) (v.own 1)) 0 := fun w => by
    have h3 := le_max_right w (v.own 0 + 1)
    rw [(hG _ _).1, (hG _ _).2, V.own1]
    refine ⟨by ring, ?_⟩
    rw [V.own0] at h3 ⊢
    rcases V.sign with rfl | rfl <;> linarith
  cases o with
  | mate f =>
    obtain ⟨hx, -, hside⟩ := hL
    obtain ⟨hfe, hfX, hfu⟩ := hf
    have hside : h f 0 < g.pos e 0 ∨ g.pos e 0 < h f 0 := hside.imp (·.1) (·.1)
    rw [if_neg]
    swap
    · rintro ⟨q, hq, hlt⟩
      obtain ⟨j, h1, -, h3, rfl, h4⟩ := (V.leftCol q).1 hq
      simp only [V.loc1, V.own1] at hlt
      have hj : h j 1 < X := by rw [← hx, ← swL_x H h1]; exact h3
      rcases H.prev with hP | ⟨k, hk, hkX⟩
      · linarith [hP j h1]
      · obtain ⟨m, h5, h6, h7, h8⟩ := swL_left H h2 (by linarith) hk (by linarith)
        have h9 := h4 m h5 h6 (by rw [swL_x H h5]; exact h7)
        rw [swL_x H h5] at h9
        linarith [h8 k hk (by linarith)]
    have hown : (T f, g.lt f) ∈ ownCol v := by
      obtain ⟨m, h1, h3, h4⟩ := swL_seesOwn H.fat (i := e) (j := f) (fun l hl => by
        rw [swL_x H hl, hx]
        rcases lt_or_ge (h l 1) X with h' | h'
        · left; linarith [H.gaps l f hl hfe (by rw [hfX]; exact h') hfX.le]
        · exact Or.inr h') hfe (by rw [swL_x H hfe, hx, hfX])
      have := hfu m h1 (by rw [← swL_x H h1, h3, hx])
      rw [this] at h3 h4
      exact (V.own _).2 ⟨f, hfe, h4, h3, rfl⟩
    have hownf : ∀ q ∈ ownCol v, q = (T f, g.lt f) := fun q hq => by
      obtain ⟨m, h1, -, h3, rfl⟩ := (V.own q).1 hq
      rw [hfu m h1 (by rw [← swL_x H h1, h3, hx])]
    by_cases hd : GoesDown v
    · rw [if_pos hd]
      refine ⟨rfl, (down _).1, ?_⟩
      have h3 : v.own 0 < T f 0 := by
        rcases hd with ⟨-, h'⟩ | ⟨h', -⟩
        · exact h' _ hown
        · rw [h'] at hown; simp at hown
      have h4 := (down (bottomY v - 4)).2
      rw [V.own0, V.loc0, swL_x H hfe] at h3
      revert h3 h4
      generalize G _ 0 = y
      intro h3 h4
      rcases V.sign with rfl | rfl
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    · rw [if_neg hd]
      refine ⟨rfl, (up _).1, ?_⟩
      have h3 : ¬ v.own 0 < T f 0 := fun h' =>
        hd (Or.inl ⟨⟨_, hown⟩, fun q hq => by rw [hownf q hq]; exact h'⟩)
      have h4 := (up (topY v + 4)).2
      rw [V.own0, V.loc0, swL_x H hfe] at h3
      revert h3 h4
      generalize G _ 0 = y
      intro h3 h4
      rcases V.sign with rfl | rfl <;> rcases hside with hs | hs
      · exact Or.inl ⟨hs, by linarith⟩
      · exact absurd (by linarith) h3
      · exact absurd (by linarith) h3
      · exact Or.inr ⟨hs, by linarith⟩
  | axis c d L Y =>
    obtain ⟨hce, hde, hcX, hdX, hcL, hsum, honly, hY, hfar⟩ := hf
    have hx1 : X + pairGap F ≤ g.pos e 1 ∧ g.pos e 1 ≤ Y := by
      rcases hL with h' | h'
      · exact ⟨h'.2.2.1, h'.2.2.2.2⟩
      · rw [h'.1]; exact ⟨le_rfl, by linarith⟩
    have hsees : ∀ j, j ≠ e → h j 1 = X → SeesFatBoundary g.pos e j := fun j hj hjX => by
      refine sees_comm.1 (sees_facing H.fat (by rw [swL_x H hj, hjX]; linarith) fun l => ?_)
      rw [swL_x H hj, hjX]
      by_cases hl : l = e
      · right; rw [hl]
      · rw [swL_x H hl]
        rcases le_or_gt (h l 1) X with h' | h'
        · exact Or.inl h'
        · exact Or.inr (by linarith [hfar l hl h'])
    have hleft : ∀ l, l ≠ e → g.pos l 1 < g.pos e 1 → h l 1 ≤ X := fun l hl h' => by
      rw [swL_x H hl] at h'
      by_contra h''
      linarith [hfar l hl (not_le.1 h'')]
    have hcol : ∀ j, j ≠ e → h j 1 = X → (T j, g.lt j) ∈ leftCol v := fun j hj hjX =>
      (V.leftCol _).2 ⟨j, hj, hsees j hj hjX, by rw [swL_x H hj]; linarith, rfl,
        fun l h1 _ h3 => by rw [swL_x H h1, swL_x H hj, hjX]; exact hleft l h1 h3⟩
    rcases hx1.1.lt_or_eq with hlt | heq
    · have hx0 : g.pos e 0 = L := by
        rcases hL with h' | h'
        · exact h'.1
        · exact absurd h'.1 hlt.ne'
      rw [if_pos ⟨_, hcol c hce hcX, by simp only [V.loc1, V.own1, swL_x H hce]; linarith⟩]
      refine ⟨rfl, Or.inl ⟨hlt, ?_, ?_⟩⟩
      · rw [(hG _ _).1, V.own0]
        rcases V.sign with rfl | rfl <;> ring
      · have hcl : g.pos c 1 < g.pos e 1 := by rw [swL_x H hce]; linarith
        have hne : (leftOf v).Nonempty :=
          ⟨_, (V.left _).2 ⟨c, hce, hsees c hce hcX, hcl, rfl⟩⟩
        rw [(hG _ _).2, switchRule.gapLeft, dif_pos hne,
          V.sup hne hce (hsees c hce hcX) hcl fun l h1 _ h3 => by
            rw [swL_x H h1, swL_x H hce, hcX]; exact hleft l h1 h3, V.own1, swL_x H hce, hcX]
        ring
    · rw [if_neg]
      swap
      · rintro ⟨q, hq, hq'⟩
        obtain ⟨j, h1, -, -, rfl, h4⟩ := (V.leftCol q).1 hq
        have := h4 c hce (hsees c hce hcX) (by rw [swL_x H hce]; linarith)
        rw [swL_x H hce, hcX] at this
        simp only [V.loc1, V.own1] at hq'
        linarith
      have hown : ownCol v = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
        obtain ⟨j, h1, -, h3, rfl⟩ := (V.own q).1 hq
        rw [swL_x H h1] at h3
        linarith [hfar j h1 (by linarith)]
      by_cases hd : GoesDown v
      · rw [if_pos hd]
        refine ⟨rfl, Or.inr ⟨heq.symm, (down _).1, ?_⟩⟩
        have h3 : σ * g.pos e 0 ≤ σ * L := by
          rcases hd with ⟨⟨q, hq⟩, -⟩ | ⟨-, q, hq, r, hr, hqr, h'⟩
          · rw [hown] at hq; simp at hq
          have hX : ∀ q ∈ leftCol v, ∃ j, j ≠ e ∧ h j 1 = X ∧ q = (T j, g.lt j) := fun q hq => by
            obtain ⟨j, h1, -, h3, rfl, h4⟩ := (V.leftCol q).1 hq
            have := h4 c hce (hsees c hce hcX) (by rw [swL_x H hce]; linarith)
            rw [swL_x H hce, hcX, swL_x H h1] at this
            exact ⟨j, h1, le_antisymm (hleft j h1 h3) this, rfl⟩
          obtain ⟨j, j1, j2, rfl⟩ := hX q hq
          obtain ⟨k, k1, k2, rfl⟩ := hX r hr
          have hjk : j ≠ k := fun e => hqr (by rw [e])
          have hs : h j 0 + h k 0 = 2 * L := by
            rcases honly j j1 j2 with rfl | rfl <;> rcases honly k k1 k2 with rfl | rfl
            · exact absurd rfl hjk
            · exact hsum
            · linarith
            · exact absurd rfl hjk
          simp only [V.loc0, V.own0, swL_x H j1, swL_x H k1] at h'
          rcases V.sign with rfl | rfl <;> linarith
        have h4 := (down (bottomY v - 4)).2
        revert h4
        generalize G _ 0 = y
        intro h4
        rcases V.sign with rfl | rfl
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rw [if_neg hd]
        refine ⟨rfl, Or.inr ⟨heq.symm, (up _).1, ?_⟩⟩
        have h3 : σ * L ≤ σ * g.pos e 0 := by
          by_contra h'
          refine hd (Or.inr ⟨hown, _, hcol c hce hcX, _, hcol d hde hdX, fun he => ?_, ?_⟩)
          · have := congrArg (fun q : P × Fin 10 => q.1 0) he
            simp only [V.loc0, swL_x H hce, swL_x H hde] at this
            rcases V.sign with rfl | rfl <;> linarith
          · simp only [V.loc0, V.own0, swL_x H hce, swL_x H hde]
            rcases V.sign with rfl | rfl <;> linarith
        have h4 := (up (topY v + 4)).2
        revert h4
        generalize G _ 0 = y
        intro h4
        rcases V.sign with rfl | rfl
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩

/-- A clear robot is at most `pairGap` to the right of `X`. -/
private theorem swL_clearLe {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n}
    {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g)
    (h2 : 2 < pairGap F) (hc : ClearOf h e (g.pos e 0))
    (hL : g.pos e 1 ≤ X + pairGap F ∨ o.Leaves F h X (g.pos e) (g.pos e)) :
    g.pos e 1 ≤ X + pairGap F := by
  rcases hL with hL | hL
  · exact hL
  have hf := H.fits
  cases o with
  | mate f => linarith [show g.pos e 1 = X from hL.1]
  | axis c d L Y =>
    obtain ⟨hce, hde, -, -, hcL, hsum, -⟩ := hf
    rcases hL with h' | h'
    · have h0 : g.pos e 0 = L := h'.1
      rcases hc with hc | hc
      · linarith [hc c hce]
      · linarith [hc d hde]
    · exact h'.1.le

/-- The robot is clear. -/
private theorem swL_clear {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n} {e : Fin n}
    {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (H : SwitchInv F rule h e X o g)
    (h2 : 2 < pairGap F) (hidle : heldDest rule g e = g.pos e)
    (hx : g.pos e 1 ≤ X + pairGap F) (hu : ∀ i, ¬ Unaware e g i)
    (hc : ClearOf h e (g.pos e 0)) {σ a b : ℝ} {T : Fin n → P} {v : FView 0}
    (V : SwitchView g e σ a b T v) {G : P → P}
    (hG : ∀ y x : ℝ, G (pt2 y x) 0 = a + σ * y ∧ G (pt2 y x) 1 = b + x)
    (hown : G v.own = g.pos e) :
    ClearGoes h e g (switchRule F v).1 (G (switchRule F v).2) := by
  have hfront : ∀ i j, i ≠ e → j ≠ e → g.lt i ≠ off → g.pos e 1 < h j 1 → h i 1 ≤ h j 1 := by
    have := H.front; rwa [hidle] at this
  have h0 : ∀ x, G (pt2 (v.own 0) x) 0 = g.pos e 0 := fun x => by
    rw [(hG _ _).1, V.own0]
    rcases V.sign with rfl | rfl <;> ring
  rw [switchRule, if_neg (swL_notWaits hu V), if_pos ((swL_ready H V).2 hc)]
  by_cases hlit : ∃ q ∈ rightOf v, q.2 ≠ off
  · rw [if_pos hlit, showing]
    obtain ⟨q, hq, h'⟩ := hlit
    obtain ⟨j, h1, h3, h4, rfl⟩ := (V.right q).1 hq
    rw [swL_x H h1] at h4
    exact ⟨by rw [hown], Or.inl ⟨rfl, by rw [hown], j, h1, h4, h', sees_comm.1 h3⟩⟩
  rw [if_neg hlit]
  -- a lit robot more than `2` to the right would be in sight
  have hno : ∀ i, i ≠ e → g.lt i ≠ off → ¬ g.pos e 1 + 2 < h i 1 := fun i hi hl hfar => by
    refine hlit ⟨_, (V.right _).2 ⟨i, hi, sees_facing H.fat (by rw [swL_x H hi]; exact hfar)
      fun l => ?_, by rw [swL_x H hi]; linarith, rfl⟩, hl⟩
    rw [swL_x H hi]
    by_cases hle : l = e
    · left; rw [hle]
    · rw [swL_x H hle]
      rcases le_or_gt (h l 1) (g.pos e 1) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hfront i l hi hle hl h')
  have hfr : ∀ i j, i ≠ e → j ≠ e → g.lt i ≠ off → g.pos e 1 ≤ h j 1 → h i 1 ≤ h j 1 := by
    intro i j hi hj hl hle
    rcases hle.lt_or_eq with h' | h'
    · exact hfront i j hi hj hl h'
    · by_contra hcon
      have hiX : h i 1 ≤ X := (swL_or H hi).resolve_right fun h'' => hl h''.2
      have := H.gaps j i hj hi (not_le.1 hcon) hiX
      exact hno i hi hl (by linarith)
  by_cases hex : ∃ l, l ≠ e ∧ h l 1 < g.pos e 1
  · obtain ⟨l, hl, hlt⟩ := hex
    obtain ⟨m, h1, h3, h4, h5⟩ := swL_left H h2 hx hl hlt
    have h4' : g.pos m 1 < g.pos e 1 := by rw [swL_x H h1]; exact h4
    have hne : (leftOf v).Nonempty := ⟨_, (V.left _).2 ⟨m, h1, h3, h4', rfl⟩⟩
    rw [dif_pos hne, V.sup hne h1 h3 h4' fun l h6 _ h7 => by
      rw [swL_x H h6] at h7 ⊢; rw [swL_x H h1]; exact h5 l h6 h7]
    have hy : G (pt2 (v.own 0) (g.pos m 1 - b)) 1 = h m 1 := by
      rw [(hG _ _).2, swL_x H h1]; ring
    refine ⟨h0 _, Or.inr (Or.inl ⟨fun i j hi hj hl' h' => ?_, rfl, Or.inl ⟨m, h1, h4, hy, h5⟩⟩)⟩
    simp only [hy] at h'
    exact hfr i j hi hj hl' (not_lt.1 fun h'' => absurd (h5 j hj h'') (not_le.2 h'))
  · push Not at hex
    have hne : ¬ (leftOf v).Nonempty := by
      rintro ⟨q, hq⟩
      obtain ⟨j, h1, -, h3, -⟩ := (V.left q).1 hq
      rw [swL_x H h1] at h3
      linarith [hex j h1]
    rw [dif_neg hne]
    obtain ⟨m, h1, h3, h4⟩ := swL_min H h2 hex
    have hmin : minX v = h m 1 - b := by
      rw [V.minX h1 h3 fun l hl => by rw [swL_x H h1, swL_x H hl]; exact h4 l hl, swL_x H h1]
    rw [hmin, V.own1]
    by_cases hnear : h m 1 - b ≤ g.pos e 1 - b + 2
    · rw [if_pos hnear]
      have hy : G (pt2 (v.own 0) (h m 1 - b - 3)) 1 = h m 1 - 3 := by rw [(hG _ _).2]; ring
      exact ⟨h0 _, Or.inr (Or.inl ⟨fun i j hi hj hl _ => hfr i j hi hj hl (hex j hj), rfl,
        Or.inr ⟨m, h1, h4, hex m h1, hy, by linarith⟩⟩)⟩
    · rw [if_neg hnear, showing]
      refine ⟨by rw [hown], Or.inr (Or.inr ⟨rfl, by rw [hown], fun i hi => ?_⟩)⟩
      have := h4 i hi
      exact ⟨by_contra fun hl => hno i hi hl (by linarith), by linarith⟩

/-- **Obligation 3** of `TwoPhaseTwoRule`: what a *Look* gives in a state of `SwitchInv`. -/
theorem switchLook : SwitchLook := by
  intro s2 F n hn h3 h e X o g Fr hU H
  have h2 : 2 < pairGap F := two_lt_pairGap (by omega)
  have hl : ∀ j, g.lt j ≠ leader ∧ g.lt j ≠ done :=
    fun j => ⟨(swL_colL H j).1, (swL_colL H j).2.1⟩
  obtain ⟨σ, V, hG⟩ := swL_view hU H.fat e
  have hc : phaseTwoColour (g.lt e) := by rw [H.light]; unfold phaseTwoColour; decide
  have hlook : ruleTwo s2 F n (oview .unlimited (fatSight n) Fr (cur g) e) =
      switchRule F (viewTwo Fr g e) := by
    rw [look_phaseTwo H.fat s2 F hl (Or.inl hc)]
    have hlight : light (viewTwo Fr g e) = switchOff := viewTwo_own.2.trans H.light
    generalize viewTwo Fr g e = v at hlight ⊢
    unfold phaseTwoRule
    rw [hlight, if_neg (by decide), if_neg (by decide), if_pos rfl]
  have hidle : g.ph e = .idle → heldDest (ruleTwo s2 F n) g e = g.pos e ∧
      heldLight (ruleTwo s2 F n) g e = switchOff := fun hp => by
    rw [heldDest, heldLight, hp]; exact ⟨rfl, H.light⟩
  have hstage : g.ph e = .idle → g.pos e 1 ≤ X + pairGap F ∧ ClearOf h e (g.pos e 0) ∨
      o.Leaves F h X (g.pos e) (g.pos e) := fun hp => by
    obtain ⟨h4, h5⟩ := hidle hp
    rcases H.stage with h' | ⟨-, h' | h'⟩
    · rw [h5] at h'; exact absurd h'.1 (by decide)
    · exact Or.inl ⟨h'.2.1, h'.1⟩
    · rw [h4] at h'; exact Or.inr h'
  refine ⟨fun i hi => ?_, fun _ ⟨i, hi⟩ => ?_, fun hp hu hcl => ?_, fun hp hu hcl => ?_⟩
  · unfold lookDest lookLight
    rw [swL_others hU H h2 hi]
    refine ⟨toGlobal_own (Fr := Fr) (g := g) (i := i), fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
    · rw [if_pos h']; rfl
    · rw [if_neg (by rw [h']; decide), if_pos h']; rfl
    · rw [if_neg (by rcases h' with h' | h' <;> rw [h'] <;> decide),
        if_neg (by rcases h' with h' | h' <;> rw [h'] <;> decide)]; rfl
  · unfold lookDest lookLight
    have hs : sees (viewTwo Fr g e) symmetry ∨ sees (viewTwo Fr g e) ready := by
      have hm := (V.mem _).2 ⟨i, hi.1, swL_unaware H h2 hi, rfl⟩
      rcases hi.2 with h' | h'
      · exact Or.inr ⟨_, hm, h'⟩
      · exact Or.inl ⟨_, hm, h'⟩
    have he : switchRule F (viewTwo Fr g e) = showing (viewTwo Fr g e) switchOff := by
      rw [switchRule, if_pos hs]
    rw [hlook, he]
    exact ⟨rfl, toGlobal_own (Fr := Fr) (g := g) (i := e)⟩
  · unfold lookDest lookLight
    rw [hlook]
    exact swL_goes H h2 ((hstage hp).resolve_left fun h' => hcl h'.2) hu hcl V hG
  · unfold lookDest lookLight
    rw [hlook]
    exact swL_clear H h2 (hidle hp).1 (swL_clearLe H h2 hcl ((hstage hp).imp_left (·.1))) hu hcl V
      hG (toGlobal_own (Fr := Fr) (g := g) (i := e))

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two
