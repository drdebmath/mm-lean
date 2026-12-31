module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOnePair

@[expose] public section

/-!
# Five robots: reachability with one antipodal pair

Source: Flocchini2017Uniform, arXiv Theorem 5.4.3 (p. 75), asymmetric case.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, p. 75 (one antipodal pair: the point consecutive to both reaches a new antipode) | `five_asym_one_pair_reaches` | PROVED |

Proof: `antipodalPts A = {a, b}` with `b` the antipode of `a` (`wop_pair`); measure clockwise
angles `θ = cw c a ·` from `a`, so `θ a = 0`, `θ b = π`. If `θ w < π`, consecutiveness gives
`cwNext a = w` and `cwNext w = b`, so every other point `e` has `θ e > π`; if `θ w > π`, it gives
`cwNext b = w`, `cwNext w = a`, so every other point has `0 < θ e < π`. Take any other point `q`;
its antipode is at `θ q ∓ π`, in the arc between `a` and `b` that holds `w`, so it lies in the
sector of `w` in `A.erase w` (all comparisons through `wop_cw_val`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The point consecutive to both members of the sole pair can reach a new antipode. -/
theorem five_asym_one_pair_reaches {A : Finset P} {w : P} (hcard : A.card = 5)
    (hA : IsValid A) (hsec : ∀ x ∈ A, OnSEC A x) (hw : w ∈ A)
    (hcount : (antipodalPts A).card = 2) (hwn : w ∉ antipodalPts A)
    (hcon : ∀ y ∈ antipodalPts A, Consecutive A w y) :
    ∃ q ∈ A.erase w, Reachable A w (antipode A q) := by
  obtain ⟨a, ha, b, hb, hab, hbe, hAP⟩ := wop_pair hA hsec hcount
  have hr := ft_radius_pos hA
  have hC := hA.2.1
  have hpi := Real.pi_pos
  have hac : a ≠ center A := fc_sec_ne hr (hsec a ha)
  have hθ0 : cw (center A) a a = 0 := fc_cw_self _ _
  have hθπ : cw (center A) a b = Real.pi := by rw [hbe]; exact mht_cw_pi hac
  have hm : ∀ z, 0 ≤ cw (center A) a z ∧ cw (center A) a z < 2 * Real.pi :=
    fun z => fc_cw_mem _ _ _
  have hinj : ∀ x ∈ A, ∀ y ∈ A, cw (center A) a x = cw (center A) a y → x = y :=
    fun x hx y hy h => fc_theta_inj hC hx hy h
  have hcw := wop_cw_val (center A) a
  have haP : a ∈ antipodalPts A := by rw [hAP]; exact Finset.mem_insert_self a {b}
  have hbP : b ∈ antipodalPts A := by
    rw [hAP]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hwa : w ≠ a := fun h => hwn (by rw [h]; exact haP)
  have hwb : w ≠ b := fun h => hwn (by rw [h]; exact hbP)
  have hca := hcon a haP
  have hcb := hcon b hbP
  have hmw := hm w
  have hw0 : 0 < cw (center A) a w :=
    lt_of_le_of_ne hmw.1 (fun h => hwa (hinj w hw a ha (h.symm.trans hθ0.symm)))
  have hwπ : cw (center A) a w ≠ Real.pi := fun h => hwb (hinj w hw b hb (h.trans hθπ.symm))
  -- a point other than `a`, `b`, `w`
  obtain ⟨q, hqT⟩ : (((A.erase a).erase b).erase w).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem
      (Finset.mem_erase.2 ⟨hwb, Finset.mem_erase.2 ⟨hwa, hw⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha]
    omega
  have hqw := Finset.ne_of_mem_erase hqT
  have hq1 := Finset.mem_of_mem_erase hqT
  have hqb := Finset.ne_of_mem_erase hq1
  have hq2 := Finset.mem_of_mem_erase hq1
  have hqa := Finset.ne_of_mem_erase hq2
  have hqA := Finset.mem_of_mem_erase hq2
  have hqc : q ≠ center A := fc_sec_ne hr (hsec q hqA)
  obtain ⟨q', hq'⟩ : ∃ q', q' = antipode A q := ⟨_, rfl⟩
  have hqq' : cw (center A) q q' = Real.pi := by
    rw [hq']; unfold antipode; exact mht_cw_pi hqc
  have hmq := hm q
  have hmq' := hm q'
  refine ⟨q, Finset.mem_erase.2 ⟨hqw, hqA⟩, ?_⟩
  rw [← hq']
  unfold Reachable SameSector
  rcases lt_or_gt_of_ne hwπ with h1 | h1
  · -- `w` on the side `(0, π)`
    have han : cwNext A a = w := by
      rcases hca.2 with h | h
      · exfalso
        have e := wop_next_le h hb (Ne.symm hwb)
        rcases hcw w a with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcw w b with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
      · exact h
    have hwnb : cwNext A w = b := by
      rcases hcb.2 with h | h
      · exact h
      · exfalso
        have e := wop_next_le h ha hab
        rcases hcw b w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcw b a with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
    have hother : ∀ e ∈ A, e ≠ a → e ≠ b → e ≠ w → Real.pi < cw (center A) a e := by
      intro e he hea heb hew
      have e1 := wop_next_le han he hea
      have e2 := wop_next_le hwnb he hew
      have hme := hm e
      have hne : cw (center A) a w ≠ cw (center A) a e := fun h => hew (hinj e he w hw h.symm)
      have hneπ : cw (center A) a e ≠ Real.pi :=
        fun h => heb (hinj e he b hb (h.trans hθπ.symm))
      have hlt := lt_of_le_of_ne e1 hne
      rcases lt_or_gt_of_ne hneπ with h | h
      · exfalso
        rcases hcw w b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcw w e with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
      · exact h
    have hqπ := hother q hqA hqa hqb hqw
    have hθq' : cw (center A) a q' = cw (center A) a q - Real.pi := by
      rcases hcw q q' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    rcases le_or_gt (cw (center A) a w) (cw (center A) a q') with hle | hlt
    · left
      intro e he
      have heA := Finset.mem_of_mem_erase he
      have hew := Finset.ne_of_mem_erase he
      have hme := hm e
      by_cases hea : e = a
      · rw [hea]
        rcases hcw w q' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcw w a with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
      by_cases heb : e = b
      · rw [heb]
        rcases hcw w q' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcw w b with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
      have hoe := hother e heA hea heb hew
      rcases hcw w q' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rcases hcw w e with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
    · right
      intro e he
      have heA := Finset.mem_of_mem_erase he
      have hew := Finset.ne_of_mem_erase he
      have hme := hm e
      by_cases hea : e = a
      · rw [hea]
        rcases hcw q' w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcw q' a with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
      by_cases heb : e = b
      · rw [heb]
        rcases hcw q' w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcw q' b with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
      have hoe := hother e heA hea heb hew
      rcases hcw q' w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rcases hcw q' e with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
  · -- `w` on the side `(π, 2π)`
    have hbn : cwNext A b = w := by
      rcases hcb.2 with h | h
      · exfalso
        have e := wop_next_le h ha (Ne.symm hwa)
        rcases hcw w b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcw w a with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
      · exact h
    have hwna : cwNext A w = a := by
      rcases hca.2 with h | h
      · exact h
      · exfalso
        have e := wop_next_le h hb (Ne.symm hab)
        linarith
    have hother : ∀ e ∈ A, e ≠ a → e ≠ b → e ≠ w →
        0 < cw (center A) a e ∧ cw (center A) a e < Real.pi := by
      intro e he hea heb hew
      have e1 := wop_next_le hbn he heb
      have e2 := wop_next_le hwna he hew
      have hme := hm e
      have he0 : 0 < cw (center A) a e :=
        lt_of_le_of_ne hme.1 (fun h => hea (hinj e he a ha (h.symm.trans hθ0.symm)))
      have hne : cw (center A) a e ≠ cw (center A) a w := fun h => hew (hinj e he w hw h)
      have hneπ : cw (center A) a e ≠ Real.pi :=
        fun h => heb (hinj e he b hb (h.trans hθπ.symm))
      refine ⟨he0, ?_⟩
      rcases lt_or_gt_of_ne hneπ with h | h
      · exact h
      · exfalso
        rcases lt_or_gt_of_ne hne with h' | h'
        · rcases hcw b w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
            rcases hcw b e with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
        · rcases hcw w a with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
            rcases hcw w e with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
    obtain ⟨hq0, hqπ⟩ := hother q hqA hqa hqb hqw
    have hθq' : cw (center A) a q' = cw (center A) a q + Real.pi := by
      rcases hcw q q' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    rcases le_or_gt (cw (center A) a w) (cw (center A) a q') with hle | hlt
    · left
      intro e he
      have heA := Finset.mem_of_mem_erase he
      have hew := Finset.ne_of_mem_erase he
      have hme := hm e
      by_cases hea : e = a
      · rw [hea]
        rcases hcw w q' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcw w a with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
      by_cases heb : e = b
      · rw [heb]
        rcases hcw w q' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcw w b with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
      obtain ⟨hoe0, hoeπ⟩ := hother e heA hea heb hew
      rcases hcw w q' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rcases hcw w e with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
    · right
      intro e he
      have heA := Finset.mem_of_mem_erase he
      have hew := Finset.ne_of_mem_erase he
      have hme := hm e
      by_cases hea : e = a
      · rw [hea]
        rcases hcw q' w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcw q' a with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
      by_cases heb : e = b
      · rw [heb]
        rcases hcw q' w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcw q' b with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
      obtain ⟨hoe0, hoeπ⟩ := hother e heA hea heb hew
      rcases hcw q' w with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rcases hcw q' e with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
