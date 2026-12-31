module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLockedCore
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedOrbit

@[expose] public section

/-!
# Five robots: a locked set has an unlocking class

Source: [Flocchini2017Uniform] (arXiv version), proof of Theorem 5.4.3 (pp. 73-75). Subtask of
#1257 (`fiveWalker_movable`, #731 part 5).

| Source | Lean name | Status |
|---|---|---|
| Prop. 4.1.18 / Obs. 4.1.19 at `n = 5` (a locked Valid set of five points on `SEC` has an unlocking class) | `five_locked_unlocking` | PROVED |
| no clockwise cycle shorter than `|S|` (helper) | `five_lu_no_cycle`, `five_lu_next_ne` | PROVED |

Proof: locked implies Aperiodic (`locked_sec_aperiodic`). Uni case: classes are singletons
(`lcl_uni_class`); from a non-movable `{p}` walk clockwise `p → a → b`; if `{a}` or `{b}` is
movable it is unlocking, otherwise `p, b` are non-movable and consecutive
(`locked_uni_nonmovable`), giving a clockwise cycle of length 2 or 3 among five points, excluded
by `fc_seq_rank`. Bi case: the unique non-movable class is `{u, v}` with `cwNext u = v`
(`locked_bi_nonmovable`); `r = cwNext v` is outside it, so its class is movable and unlocking.
No theorem of the paper is assumed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- No clockwise cycle of length `k` with `0 < k < |S|`. -/
theorem five_lu_no_cycle {S : Finset P} (hS : IsValid S) {x : P} (hx : x ∈ S) {k : ℕ}
    (hk0 : 0 < k) (hk : k < S.card) : cwSeq S x k ≠ x := by
  intro hcyc
  have hrank := fc_seq_rank hS.2.1 hx k hk
  rw [hcyc, fc_cw_self] at hrank
  have hemp : (S.filter fun z => cw (center S) x z < 0) = ∅ :=
    Finset.filter_eq_empty_iff.2 (fun z _ => not_lt.2 (fc_cw_mem _ _ _).1)
  rw [hemp] at hrank
  simp at hrank
  omega

theorem five_lu_next_ne {S : Finset P} (hS : IsValid S) {x : P} (hx : x ∈ S) :
    cwNext S x ≠ x := by
  have h := five_lu_no_cycle hS hx (k := 1) (by omega) (by have := hS.1; omega)
  exact h

/-- Proposition 4.1.18 at `n = 5`: a locked Valid set of five points on `SEC` has an unlocking
analogy class. -/
theorem five_locked_unlocking {S : Finset P} (hcard : S.card = 5) (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (hl : IsLocked S) :
    ∃ x ∈ S, IsUnlocking S (analogyClass S x) := by
  have hA := locked_sec_aperiodic hS hsec hl
  by_cases hB : alphaMin S = betaMin S
  · obtain ⟨p, hp, q, hq, hcon, hcl, hpqn, huniq⟩ := locked_bi_nonmovable hS hsec hl hB
    have hmemcl : ∀ z, z = p ∨ z = q → z ∈ S ∧ analogyClass S z = {p, q} := by
      intro z hz
      have hzc : z ∈ analogyClass S p := by rw [hcl]; rcases hz with rfl | rfl <;> simp
      obtain ⟨hzS, hmu⟩ := Finset.mem_filter.1 hzc
      refine ⟨hzS, ?_⟩
      rw [← hcl]
      ext w
      simp only [analogyClass, Finset.mem_filter, hmu]
    obtain ⟨u, v, huv, hu, hv, hne⟩ : ∃ u v, cwNext S u = v ∧ (u = p ∨ u = q) ∧
        (v = p ∨ v = q) ∧ u ≠ v := by
      rcases hcon.2 with h | h
      · exact ⟨p, q, h, Or.inl rfl, Or.inr rfl, hcon.1⟩
      · exact ⟨q, p, h, Or.inr rfl, Or.inl rfl, fun e => hcon.1 e.symm⟩
    obtain ⟨hvS, hvcl⟩ := hmemcl v hv
    obtain ⟨huS, -⟩ := hmemcl u hu
    set r := cwNext S v with hr
    have hrS : r ∈ S := fc_next_mem hvS
    have hrv : r ≠ v := five_lu_next_ne hS hvS
    have hru : r ≠ u := by
      intro e
      apply five_lu_no_cycle hS huS (k := 2) (by omega) (by omega)
      show cwNext S (cwNext S u) = u
      rw [huv, ← hr, e]
    have hrpq : r ≠ p ∧ r ≠ q := by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨hru, hrv⟩
      · exact ⟨hrv, hru⟩
      · exact absurd rfl hne
    have hrm : IsMovable S (analogyClass S r) := by
      by_contra hn
      have h1 := huniq r hrS hn
      have hrr : r ∈ analogyClass S r := Finset.mem_filter.2 ⟨hrS, rfl⟩
      rw [h1] at hrr
      simp at hrr
      rcases hrr with e | e
      · exact hrpq.1 e
      · exact hrpq.2 e
    refine ⟨r, hrS, hl, hrm, r, Finset.mem_filter.2 ⟨hrS, rfl⟩, v, hvS, ⟨hrv, Or.inr hr.symm⟩, ?_⟩
    rw [hvcl]; exact hpqn
  · have hU : IsUniAperiodic S := ⟨hA, hB⟩
    have hcl : ∀ x ∈ S, analogyClass S x = {x} := fun x hx => lcl_uni_class hS hU hx
    obtain ⟨⟨p, hp, hpn⟩, hcons⟩ := locked_uni_nonmovable hS hsec hl hB
    set a := cwNext S p with ha
    have haS : a ∈ S := fc_next_mem hp
    have hap : a ≠ p := five_lu_next_ne hS hp
    by_cases hma : IsMovable S {a}
    · refine ⟨a, haS, hl, by rw [hcl a haS]; exact hma, a, by rw [hcl a haS]; simp, p, hp,
        ⟨hap, Or.inr ha.symm⟩, by rw [hcl p hp]; exact hpn⟩
    set b := cwNext S a with hb
    have hbS : b ∈ S := fc_next_mem haS
    have hba : b ≠ a := five_lu_next_ne hS haS
    by_cases hmb : IsMovable S {b}
    · refine ⟨b, hbS, hl, by rw [hcl b hbS]; exact hmb, b, by rw [hcl b hbS]; simp, a, haS,
        ⟨hba, Or.inr hb.symm⟩, by rw [hcl a haS]; exact hma⟩
    exfalso
    have hbp : b ≠ p := by
      intro e
      apply five_lu_no_cycle hS hp (k := 2) (by omega) (by omega)
      show cwNext S (cwNext S p) = p
      rw [← ha, ← hb, e]
    have hc := hcons p hp b hbS hpn hmb hbp.symm
    rcases hc.2 with h | h
    · exact hba (by rw [← h])
    · apply five_lu_no_cycle hS hp (k := 3) (by omega) (by omega)
      show cwNext S (cwNext S (cwNext S p)) = p
      rw [← ha, ← hb, h]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
