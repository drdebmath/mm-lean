module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules

@[expose] public section

/-!
# Five robots: one antipodal pair gives exactly one walker

Source: [Flocchini2017Uniform] (arXiv version), proof of Theorem 5.4.3 (pp. 73-75). Subtask of
#1257 (`fiveWalker_movable`, #731 part 5).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Clockwise angles between two points, measured through the angles from a reference `a`. -/
theorem wop_cw_val (c a p q : P) :
    (cw c a p ≤ cw c a q ∧ cw c p q = cw c a q - cw c a p) ∨
    (cw c a q < cw c a p ∧ cw c p q = cw c a q - cw c a p + 2 * Real.pi) := by
  rcases le_or_gt (cw c a p) (cw c a q) with h | h
  · exact Or.inl ⟨h, mht_cw_ge h⟩
  · exact Or.inr ⟨h, mht_cw_lt h⟩

/-- The clockwise successor is the least clockwise angle away. -/
theorem wop_next_le {S : Finset P} {p q w : P} (h : cwNext S p = q) (hw : w ∈ S)
    (hwp : w ≠ p) : cw (center S) p q ≤ cw (center S) p w := by
  have hm : w ∈ S.erase p := Finset.mem_erase.2 ⟨hwp, hw⟩
  have := (fc_next_spec ⟨w, hm⟩).2 w hm
  rwa [h] at this

/-- Exactly one antipodal pair: `antipodalPts S = {a, b}` with `b` the antipode of `a`. -/
theorem wop_pair {S : Finset P} (hS : IsValid S) (hon : ∀ x ∈ S, OnSEC S x)
    (hA : (antipodalPts S).card = 2) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ b = center S - (a - center S) ∧ antipodalPts S = {a, b} := by
  obtain ⟨a, b, hab, hAP⟩ := Finset.card_eq_two.1 hA
  have haA : a ∈ antipodalPts S := by rw [hAP]; exact Finset.mem_insert_self a {b}
  have hbA : b ∈ antipodalPts S := by
    rw [hAP]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  obtain ⟨haS, y, hy, hay⟩ := Finset.mem_filter.1 haA
  have hbS := (Finset.mem_filter.1 hbA).1
  have hyA : y ∈ antipodalPts S :=
    Finset.mem_filter.2 ⟨hy, a, haS, hay.2.1, hay.1, by rw [hay.2.2, neg_neg]⟩
  have hac : a ≠ center S := fc_sec_ne (ft_radius_pos hS) (hon a haS)
  have hya : y ≠ a := by
    intro h
    rw [h] at hay
    have h2 : (2 : ℝ) • (a - center S) = 0 := by
      rw [two_smul]
      calc (a - center S) + (a - center S) = (a - center S) + -(a - center S) := by
            rw [← hay.2.2]
        _ = 0 := add_neg_cancel _
    exact hac (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero))
  have hyb : y = b := by
    rw [hAP] at hyA
    rcases Finset.mem_insert.1 hyA with h | h
    · exact absurd h hya
    · exact Finset.mem_singleton.1 h
  rw [hyb] at hay
  refine ⟨a, haS, b, hbS, hab, ?_, hAP⟩
  have hb' : b - center S = -(a - center S) := by rw [hay.2.2, neg_neg]
  calc b = center S + (b - center S) := by abel
    _ = center S - (a - center S) := by rw [hb', ← sub_eq_add_neg]

/-- Not Half-disk: both open sides of the diameter through `a` hold a point of `S`. -/
theorem wop_sides {S : Finset P} (hS : IsValid S) (hon : ∀ x ∈ S, OnSEC S x) {a : P}
    (ha : a ∈ S) :
    (∃ z ∈ S, 0 < cw (center S) a z ∧ cw (center S) a z < Real.pi) ∧
    (∃ z ∈ S, Real.pi < cw (center S) a z) := by
  have hr := ft_radius_pos hS
  have hH := hS.2.2.1
  have hac : a ≠ center S := fc_sec_ne hr (hon a ha)
  constructor
  · by_contra hno
    push Not at hno
    apply hH
    refine ⟨-(a - center S), neg_ne_zero.2 (sub_ne_zero.2 hac), fun z hz => ?_⟩
    have hzc : z ≠ center S := fc_sec_ne hr (hon z hz)
    have hs := ft_sin_cw hac hzc
    have hlt := (fc_cw_mem (center S) a z).2
    have h0 := (fc_cw_mem (center S) a z).1
    have hsin : Real.sin (cw (center S) a z) ≤ 0 := by
      rcases h0.lt_or_eq with h0 | h0
      · have hge := hno z hz h0
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := cw (center S) a z - Real.pi)
          (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this
        linarith
      · rw [← h0, Real.sin_zero]
    have hneg : cross (-(a - center S)) (z - center S) = -cross (a - center S) (z - center S) := by
      simp only [cross, PiLp.neg_apply]; ring
    rw [hneg, ← hs]
    exact mul_nonpos_iff.2 (Or.inr ⟨hsin, mul_nonneg (norm_nonneg _) (norm_nonneg _)⟩)
  · by_contra hno
    push Not at hno
    apply hH
    refine ⟨a - center S, sub_ne_zero.2 hac, fun z hz => ?_⟩
    have hzc : z ≠ center S := fc_sec_ne hr (hon z hz)
    have hs := ft_sin_cw hac hzc
    have hle := hno z hz
    have h0 := (fc_cw_mem (center S) a z).1
    have hsin : 0 ≤ Real.sin (cw (center S) a z) := Real.sin_nonneg_of_nonneg_of_le_pi h0 hle
    have hm := mul_nonneg hsin (mul_nonneg (norm_nonneg
      (⟨(a - center S).ofLp 0, (a - center S).ofLp 1⟩ : ℂ)) (norm_nonneg
      (⟨(z - center S).ofLp 0, (z - center S).ofLp 1⟩ : ℂ)))
    rw [hs] at hm
    linarith

/-- The walker filter is `{x}` once `x` is the only point outside `{a, b}` consecutive to both. -/
theorem wop_finish {S : Finset P} {a b x : P} (hxS : x ∈ S) (hxa : x ≠ a) (hxb : x ≠ b)
    (hca : Consecutive S x a) (hcb : Consecutive S x b)
    (huniq : ∀ w ∈ S, w ≠ a → w ≠ b → Consecutive S w a → Consecutive S w b → w = x) :
    (S.filter fun x => x ∉ ({a, b} : Finset P) ∧ ∀ y ∈ ({a, b} : Finset P), Consecutive S x y) =
      {x} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  constructor
  · refine Finset.mem_filter.2 ⟨hxS, ?_, ?_⟩
    · simp [hxa, hxb]
    · intro y hy
      rcases Finset.mem_insert.1 hy with h | h
      · rw [h]; exact hca
      · rw [Finset.mem_singleton.1 h]; exact hcb
  · intro w hw
    obtain ⟨hwS, hwn, hwc⟩ := Finset.mem_filter.1 hw
    exact huniq w hwS (fun h => hwn (by simp [h])) (fun h => hwn (by simp [h]))
      (hwc a (by simp)) (hwc b (by simp))

/-- Uni-aperiodic, one antipodal pair (p. 73): exactly one point outside the pair is consecutive
to both points of the pair. -/
theorem fwm_uni_one_pair {S : Finset P} (hcard : S.card = 5) (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (hU : IsUniAperiodic S) (hA : (antipodalPts S).card = 2) :
    ∃ x, (S.filter fun x => x ∉ antipodalPts S ∧ ∀ y ∈ antipodalPts S, Consecutive S x y) =
      {x} := by
  obtain ⟨a, ha, b, hb, hab, hbe, hAP⟩ := wop_pair hS hsec hA
  have hC := hS.2.1
  have hac : a ≠ center S := fc_sec_ne (ft_radius_pos hS) (hsec a ha)
  have hpi := Real.pi_pos
  have hθ0 : cw (center S) a a = 0 := fc_cw_self _ _
  have hθπ : cw (center S) a b = Real.pi := by rw [hbe]; exact mht_cw_pi hac
  have hm : ∀ z, 0 ≤ cw (center S) a z ∧ cw (center S) a z < 2 * Real.pi :=
    fun z => fc_cw_mem _ _ _
  have hinj : ∀ p ∈ S, ∀ q ∈ S, cw (center S) a p = cw (center S) a q → p = q :=
    fun p hp q hq h => fc_theta_inj hC hp hq h
  have hcw := wop_cw_val (center S) a
  have hTcard : ((S.erase a).erase b).card = 3 := by
    have h1 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩)
    have h2 := Finset.card_erase_of_mem ha
    omega
  have hsum : (((S.erase a).erase b).filter (fun z => cw (center S) a z < Real.pi)).card +
      (((S.erase a).erase b).filter (fun z => ¬ cw (center S) a z < Real.pi)).card = 3 :=
    (Finset.card_filter_add_card_filter_not _).trans hTcard
  set Up := ((S.erase a).erase b).filter (fun z => cw (center S) a z < Real.pi) with hUp
  set Dn := ((S.erase a).erase b).filter (fun z => ¬ cw (center S) a z < Real.pi) with hDn
  have hclass : ∀ w ∈ S, (w = a ∧ cw (center S) a w = 0) ∨ (w = b ∧ cw (center S) a w = Real.pi) ∨
      (w ∈ Up ∧ 0 < cw (center S) a w ∧ cw (center S) a w < Real.pi) ∨
      (w ∈ Dn ∧ Real.pi < cw (center S) a w) := by
    intro w hw
    by_cases hwa : w = a
    · exact Or.inl ⟨hwa, by rw [hwa]; exact hθ0⟩
    by_cases hwb : w = b
    · exact Or.inr (Or.inl ⟨hwb, by rw [hwb]; exact hθπ⟩)
    have hwT : w ∈ (S.erase a).erase b := Finset.mem_erase.2 ⟨hwb, Finset.mem_erase.2 ⟨hwa, hw⟩⟩
    have h0 : 0 < cw (center S) a w := lt_of_le_of_ne (hm w).1
      (fun h => hwa (hinj w hw a ha (h.symm.trans hθ0.symm)))
    have hπ : cw (center S) a w ≠ Real.pi := fun h => hwb (hinj w hw b hb (h.trans hθπ.symm))
    by_cases hlt : cw (center S) a w < Real.pi
    · exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_filter.2 ⟨hwT, hlt⟩, h0, hlt⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Finset.mem_filter.2 ⟨hwT, hlt⟩,
        lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hπ)⟩))
  have hUmem : ∀ w ∈ Up, w ∈ S ∧ w ≠ a ∧ w ≠ b ∧ 0 < cw (center S) a w ∧
      cw (center S) a w < Real.pi := by
    intro w hw
    have hwT := (Finset.mem_filter.1 hw).1
    have hwS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwT)
    have hwb := Finset.ne_of_mem_erase hwT
    have hwa := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hwT)
    rcases hclass w hwS with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h hwa
    · exact absurd h hwb
    · exact ⟨hwS, hwa, hwb, h⟩
    · exact (lt_asymm h (Finset.mem_filter.1 hw).2).elim
  have hDmem : ∀ w ∈ Dn, w ∈ S ∧ w ≠ a ∧ w ≠ b ∧ Real.pi < cw (center S) a w := by
    intro w hw
    have hwT := (Finset.mem_filter.1 hw).1
    have hwS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwT)
    have hwb := Finset.ne_of_mem_erase hwT
    have hwa := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hwT)
    rcases hclass w hwS with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h hwa
    · exact absurd h hwb
    · exact ((Finset.mem_filter.1 hw).2 h.2).elim
    · exact ⟨hwS, hwa, hwb, h⟩
  obtain ⟨⟨z1, hz1, h1a, h1b⟩, ⟨z2, hz2, h2⟩⟩ := wop_sides hS hsec ha
  have hUpos : 0 < Up.card := Finset.card_pos.2 (by
    rcases hclass z1 hz1 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · linarith
    · exact ⟨z1, h⟩
    · linarith)
  have hDpos : 0 < Dn.card := Finset.card_pos.2 (by
    rcases hclass z2 hz2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
    · linarith
    · linarith
    · linarith
    · exact ⟨z2, h⟩)
  rw [hAP]
  rcases (show Up.card = 1 ∨ Dn.card = 1 by omega) with h1 | h1
  · -- one point `x` on the side `(0, π)`, two on the side `(π, 2π)`
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    have hD2 : 1 < Dn.card := by omega
    have hUx : ∀ w ∈ Up, w = x := by
      intro w hw; rw [hx] at hw; exact Finset.mem_singleton.1 hw
    obtain ⟨hxS, hxa, hxb, hx0, hxπ⟩ := hUmem x (by rw [hx]; exact Finset.mem_singleton_self x)
    have hax : cwNext S a = x := by
      refine fc_next_eq hC (Finset.mem_erase.2 ⟨hxa, hxS⟩) (fun w hw => ?_)
      have hwS := Finset.mem_of_mem_erase hw
      have hwa := Finset.ne_of_mem_erase hw
      rcases hclass w hwS with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hwa
      · linarith
      · exact (congrArg (cw (center S) a) (hUx w h)).ge
      · linarith
    have hxb' : cwNext S x = b := by
      refine fc_next_eq hC (Finset.mem_erase.2 ⟨fun h => hxb h.symm, hb⟩) (fun w hw => ?_)
      have hwS := Finset.mem_of_mem_erase hw
      have hwx := Finset.ne_of_mem_erase hw
      have := hm w
      rcases hclass w hwS with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · rcases hcw x b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hcw x w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
      · exact (congrArg (cw (center S) x) h).ge
      · exact absurd (hUx w h) hwx
      · rcases hcw x b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hcw x w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    refine ⟨x, wop_finish hxS hxa hxb ⟨hxa, Or.inr hax⟩ ⟨hxb, Or.inl hxb'⟩ ?_⟩
    intro w hwS hwa hwb hca hcb
    rcases hclass w hwS with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hwπ⟩
    · exact absurd h hwa
    · exact absurd h hwb
    · exact hUx w h
    · exfalso
      have hwn : cwNext S w = a := by
        rcases hca.2 with h | h
        · exact h
        · exfalso
          have := wop_next_le h hxS hxa
          linarith
      have hbn : cwNext S b = w := by
        rcases hcb.2 with h | h
        · exact absurd (hwn.symm.trans h) hab
        · exact h
      obtain ⟨w', hw'D, hw'w⟩ := Finset.exists_mem_ne hD2 w
      obtain ⟨hw'S, -, hw'b, hw'π⟩ := hDmem w' hw'D
      have e1 := wop_next_le hwn hw'S hw'w
      have e2 := wop_next_le hbn hw'S hw'b
      have hne : cw (center S) a w' ≠ cw (center S) a w := fun h => hw'w (hinj w' hw'S w hwS h)
      have := hm w
      have := hm w'
      rcases hne.lt_or_gt with h | h <;>
        rcases hcw w a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hcw w w' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rcases hcw b w with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases hcw b w' with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
        linarith
  · -- one point `x` on the side `(π, 2π)`, two on the side `(0, π)`
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    have hU2 : 1 < Up.card := by omega
    have hDx : ∀ w ∈ Dn, w = x := by
      intro w hw; rw [hx] at hw; exact Finset.mem_singleton.1 hw
    obtain ⟨hxS, hxa, hxb, hxπ⟩ := hDmem x (by rw [hx]; exact Finset.mem_singleton_self x)
    have hmx := hm x
    have hxa' : cwNext S x = a := by
      refine fc_next_eq hC (Finset.mem_erase.2 ⟨fun h => hxa h.symm, ha⟩) (fun w hw => ?_)
      have hwS := Finset.mem_of_mem_erase hw
      have hwx := Finset.ne_of_mem_erase hw
      have := hm w
      rcases hclass w hwS with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h0, h⟩ | ⟨h, -⟩
      · exact (congrArg (cw (center S) x) h).ge
      · rcases hcw x a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hcw x w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
      · rcases hcw x a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hcw x w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
      · exact absurd (hDx w h) hwx
    have hbx : cwNext S b = x := by
      refine fc_next_eq hC (Finset.mem_erase.2 ⟨hxb, hxS⟩) (fun w hw => ?_)
      have hwS := Finset.mem_of_mem_erase hw
      have hwb := Finset.ne_of_mem_erase hw
      have := hm w
      rcases hclass w hwS with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h0, h⟩ | ⟨h, -⟩
      · rcases hcw b x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hcw b w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
      · exact absurd h hwb
      · rcases hcw b x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hcw b w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
      · exact (congrArg (cw (center S) b) (hDx w h)).ge
    refine ⟨x, wop_finish hxS hxa hxb ⟨hxa, Or.inl hxa'⟩ ⟨hxb, Or.inr hbx⟩ ?_⟩
    intro w hwS hwa hwb hca hcb
    rcases hclass w hwS with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hw0, hwπ⟩ | ⟨h, -⟩
    · exact absurd h hwa
    · exact absurd h hwb
    · exfalso
      have hmw := hm w
      have hxw : x ≠ w := fun h => by rw [h] at hxπ; linarith
      have han : cwNext S a = w := by
        rcases hca.2 with h | h
        · exfalso
          have e := wop_next_le h hxS hxw
          rcases hcw w a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases hcw w x with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
        · exact h
      have hwn : cwNext S w = b := by
        rcases hcb.2 with h | h
        · exact h
        · exfalso
          have e := wop_next_le h hxS hxb
          rcases hcw b w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases hcw b x with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
      obtain ⟨w', hw'U, hw'w⟩ := Finset.exists_mem_ne hU2 w
      obtain ⟨hw'S, hw'a, -, hw'0, hw'π⟩ := hUmem w' hw'U
      have e1 := wop_next_le han hw'S hw'a
      have e2 := wop_next_le hwn hw'S hw'w
      have hne : cw (center S) a w' ≠ cw (center S) a w := fun h => hw'w (hinj w' hw'S w hwS h)
      rcases hne.lt_or_gt with h | h <;>
        rcases hcw w b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hcw w w' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    · exact hDx w h

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
