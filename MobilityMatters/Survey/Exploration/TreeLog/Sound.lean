module

public import MobilityMatters.Survey.Exploration.TreeLog.Walk

@[expose] public section

/-!
# Soundness of the certificate (any port graph)

If a pairing `μ` of the steps `1..q` of the walk from `(s, 0)` is non-crossing (`Pairing`), each pair
closes through the port its opening step entered by (`V2`), the openings directly inside a pair
never leave by that port (`V3`), the top-level openings other than the first never leave `s` by
port `0` and the walk is back at port `0` after `q` steps (`V4`), then every branch at `s` is finite,
their sizes add up to `q / 2`, and the walk visits every node of every branch at `s`
(`sound`).  Nothing about how `μ` was found is used.
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Survey.Exploration.TreePolylog

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- `k` is the innermost opening enclosing `c`. -/
def IsEncl (μ : ℕ → ℕ) (k c : ℕ) : Prop :=
  k < c ∧ c < μ k ∧ ∀ i, k < i → i < c → i < μ i → μ i < c

/-- No opening encloses `c`. -/
def NoEncl (μ : ℕ → ℕ) (c : ℕ) : Prop := ∀ k, 1 ≤ k → k < c → k < μ k → μ k < c

/-- **The checks of the certificate**, for the walk from `δ`. -/
structure Checks (G : PortGraph V D) (δ : Dart G) (q : ℕ) (μ : ℕ → ℕ) : Prop where
  pairing : Pairing q μ
  v2 : ∀ k, 1 ≤ k → k ≤ q → k < μ k → (pd G δ (μ k - 1)).val = (ar G δ k).val
  v3 : ∀ k c, 1 ≤ k → c ≤ q → IsEncl μ k c → c < μ c → (pd G δ (c - 1)).val ≠ (ar G δ k).val
  v4 : ∀ c, 1 < c → c ≤ q → c < μ c → NoEncl μ c → (pd G δ (c - 1)).val ≠ 0
  v5 : (pd G δ q).val = 0

section exc

variable (δ : Dart G) (q : ℕ) (μ : ℕ → ℕ) (hc : Checks G δ q μ)

include hc in
/-- **The excursion lemma.** -/
theorem excursion : ∀ a b, Bal μ a b → 1 ≤ a → b ≤ q + 1 →
    ∃ m,
      nd G δ (b - 1) = nd G δ (a - 1) ∧
      (pd G δ (b - 1)).val = ((pd G δ (a - 1)).val + m) % G.degree (nd G δ (a - 1)) ∧
      (((b - a) / 2 : ℕ) : ℕ∞) = ∑ t ∈ Finset.range m,
        szP G (nd G δ (a - 1)) (((pd G δ (a - 1)).val + t) % G.degree (nd G δ (a - 1))) ∧
      (∀ t < m, ∃ c, a ≤ c ∧ c < b ∧ c < μ c ∧ (0 < t → a < c) ∧
        (∀ i, a ≤ i → i < c → i < μ i → μ i < c) ∧
        (pd G δ (c - 1)).val = ((pd G δ (a - 1)).val + t) % G.degree (nd G δ (a - 1))) ∧
      (∀ t < m, ∀ v, InBrP G (nd G δ (a - 1))
          (((pd G δ (a - 1)).val + t) % G.degree (nd G δ (a - 1))) v →
        ∃ i, a - 1 ≤ i ∧ i ≤ b - 1 ∧ nd G δ i = v) := by
  intro a b hbal
  induction hbal with
  | nil a =>
    intro _ _
    refine ⟨0, rfl, ?_, by simp, fun t ht => absurd ht (by omega), fun t ht => absurd ht (by omega)⟩
    rw [Nat.add_zero, Nat.mod_eq_of_lt (pd_valid δ _)]
  | cons a b hac hin hrest ih1 ih2 =>
    intro ha hb
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hcb : μ (a' + 1) + 1 ≤ b := hrest.le
    obtain ⟨c', hc'⟩ : ∃ c', μ (a' + 1) = c' + 1 := ⟨μ (a' + 1) - 1, by omega⟩
    rw [hc'] at hin hrest ih1 ih2 hcb hac
    simp only [Nat.add_sub_cancel] at ih1 ih2 ⊢
    -- notation
    have hpv : (pd G δ a').val < G.degree (nd G δ a') := pd_valid δ a'
    have hz : nd G δ (a' + 1) = G.nbr (nd G δ a') (pd G δ a') := nd_succ δ a'
    have he : ar G δ (a' + 1) = G.rev (nd G δ a') (pd G δ a') := ar_succ δ a'
    have hev : (ar G δ (a' + 1)).val < G.degree (nd G δ (a' + 1)) := ar_valid δ a'
    have hpa : (pd G δ (a' + 1)).val = ((ar G δ (a' + 1)).val + 1) % G.degree (nd G δ (a' + 1)) :=
      pd_succ δ a'
    obtain ⟨m1, hn1, hp1, hs1, ht1, hc1⟩ := ih1 (by omega) (by omega)
    -- (V2) and (V3) force the sub-excursions to use every other port once
    have hv2 : (pd G δ c').val = (ar G δ (a' + 1)).val := by
      have := hc.v2 (a' + 1) (by omega) (by omega) (by rw [hc']; omega)
      rwa [hc', Nat.add_sub_cancel] at this
    have hclose : ((ar G δ (a' + 1)).val + 1 + m1) % G.degree (nd G δ (a' + 1)) =
        (ar G δ (a' + 1)).val := by
      have := hp1
      rw [hv2, hpa, Nat.mod_add_mod] at this
      exact this.symm
    have hnot : ∀ t < m1, ((ar G δ (a' + 1)).val + 1 + t) % G.degree (nd G δ (a' + 1)) ≠
        (ar G δ (a' + 1)).val := by
      intro t ht
      obtain ⟨c'', hc''1, hc''2, hc''3, -, hc''5, hc''6⟩ := ht1 t ht
      have hv3 := hc.v3 (a' + 1) c'' (by omega) (by omega) ⟨by omega, by rw [hc']; omega,
        fun i hi1 hi2 hi3 => hc''5 i (by omega) hi2 hi3⟩ hc''3
      rw [hc''6, hpa, Nat.mod_add_mod] at hv3
      exact hv3
    have hm1 : m1 = G.degree (nd G δ (a' + 1)) - 1 := by
      have hdz := deg_pos δ (a' + 1)
      by_contra hne
      rcases Nat.lt_or_ge m1 (G.degree (nd G δ (a' + 1)) - 1) with h | h
      · rw [mod_shift _ _ _ hev (by omega)] at hclose
        split_ifs at hclose <;> omega
      · have := hnot (G.degree (nd G δ (a' + 1)) - 1) (by omega)
        rw [mod_shift _ _ _ hev (by omega)] at this
        split_ifs at this <;> omega
    -- the size of the pair's branch
    have hsz : sz (G := G) (nd G δ a') (pd G δ a') =
        (((c' + 1 - (a' + 1) + 1) / 2 : ℕ) : ℕ∞) := by
      have hev' : (G.rev (nd G δ a') (pd G δ a')).val < G.degree (G.nbr (nd G δ a') (pd G δ a')) :=
        G.rev_valid _ _ hpv
      rw [sz_rec, sum_oports_shiftP _ _ hev', ← hz, ← he]
      have hev1 := hin.even
      have h2 : (((c' + 1 - (a' + 1) + 1) / 2 : ℕ) : ℕ∞) =
          1 + (((c' + 1 - (a' + 1 + 1)) / 2 : ℕ) : ℕ∞) := by
        obtain ⟨x, hx⟩ := hev1
        rw [show (c' + 1 - (a' + 1) + 1) / 2 = 1 + (c' + 1 - (a' + 1 + 1)) / 2 by omega]
        push_cast; ring
      rw [h2, hs1, hm1]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hpa, Nat.mod_add_mod]
    -- back at `nd a'` after the pair
    have hptc : pd G δ c' = ar G δ (a' + 1) := Fin.ext hv2
    have hnc : nd G δ (c' + 1) = nd G δ a' := by
      rw [nd_succ, hn1, hptc, hz, he, G.rev_spec _ _ hpv]
    have harc : ar G δ (c' + 1) = pd G δ a' := by
      rw [ar_succ, hn1, hptc, hz, he, ChooseNextTree.rev_rev G hpv]
    have hptc' : (pd G δ (c' + 1)).val = ((pd G δ a').val + 1) % G.degree (nd G δ a') := by
      rw [pd_succ, harc, hnc]
    -- the rest
    obtain ⟨m2, hn2, hp2, hs2, ht2, hc2⟩ := ih2 (by omega) hb
    rw [hnc] at hn2 hp2 hs2 ht2 hc2
    rw [hptc'] at hp2 hs2 ht2 hc2
    refine ⟨m2 + 1, hn2, ?_, ?_, ?_, ?_⟩
    · rw [hp2, Nat.mod_add_mod]; ring_nf
    · have hev1 := hin.even
      have hev2 := hrest.even
      have hsplit : (b - (a' + 1)) / 2 = (c' + 1 - (a' + 1) + 1) / 2 + (b - (c' + 1 + 1)) / 2 := by
        obtain ⟨x, hx⟩ := hev1; obtain ⟨w, hw⟩ := hev2; omega
      rw [hsplit, Nat.cast_add, ← hsz, hs2, Finset.sum_range_succ', add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.mod_add_mod]; ring_nf
      · rw [Nat.add_zero, Nat.mod_eq_of_lt hpv, szP_fin _ _ hpv]
    · intro t ht
      rcases t with _ | t
      · refine ⟨a' + 1, le_rfl, by omega, by rw [hc']; omega, fun h => absurd h (by omega),
          fun i h1 h2 _ => absurd h2 (by omega), ?_⟩
        rw [Nat.add_sub_cancel, Nat.add_zero, Nat.mod_eq_of_lt hpv]
      · obtain ⟨c'', h1, h2, h3, -, h5, h6⟩ := ht2 t (by omega)
        refine ⟨c'', by omega, h2, h3, fun _ => by omega, ?_, ?_⟩
        · intro i hi1 hi2 hi3
          by_cases hic : i ≤ c' + 1
          · rcases Nat.eq_or_lt_of_le hic with rfl | hic'
            · have := hc.pairing.invol (a' + 1) (by omega) (by omega)
              rw [hc'] at this; omega
            · by_cases hia : i = a' + 1
              · subst hia; rw [hc']; omega
              · have hcl := hin.closed (fun _ => Or.inr trivial)
                  (fun k hk1 hk2 => hc.pairing.invol k (by omega) (by omega)) i (by omega) hic'
                omega
          · exact h5 i (by omega) hi2 hi3
        · rw [h6, Nat.mod_add_mod]; ring_nf
    · intro t ht v hv
      rcases t with _ | t
      · rw [Nat.add_zero, Nat.mod_eq_of_lt hpv, inBrP_fin hpv] at hv
        rcases inBr_cases' hv with h | ⟨x, hx, hxv⟩
        · exact ⟨a' + 1, by omega, by omega, by rw [hz]; exact h.symm⟩
        · rw [← hz, ← he] at hx; rw [← hz] at hxv
          obtain ⟨t', ht', hxt⟩ := oports_shift_surjP _ _ hev x hx
          have hxv' : InBrP G (nd G δ (a' + 1))
              (((pd G δ (a' + 1)).val + t') % G.degree (nd G δ (a' + 1))) v := by
            rw [hpa, Nat.mod_add_mod, ← hxt]
            exact (inBrP_fin (by
              simp only [oports, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact hx.1)).2 hxv
          obtain ⟨i, hi1, hi2, hi3⟩ := hc1 t' (by omega) v hxv'
          exact ⟨i, by omega, by omega, hi3⟩
      · have hv' : InBrP G (nd G δ a') ((((pd G δ a').val + 1) % G.degree (nd G δ a') + t) %
            G.degree (nd G δ a')) v := by
          rw [Nat.mod_add_mod]; ring_nf at hv ⊢; exact hv
        obtain ⟨i, hi1, hi2, hi3⟩ := hc2 t (by omega) v hv'
        exact ⟨i, by omega, by omega, hi3⟩

end exc

/-- **Soundness of the certificate.** -/
theorem sound (s : V) (h0 : 0 < G.degree s) (q : ℕ) (hq : 1 ≤ q) (μ : ℕ → ℕ)
    (hc : Checks G ⟨(s, ⟨0, lt_of_lt_of_le h0 (G.degree_le s)⟩), h0⟩ q μ) :
    (((q / 2 : ℕ)) : ℕ∞) = ∑ t ∈ Finset.range (G.degree s), szP G s t ∧
    ∀ (c : Fin D), c.val < G.degree s → ∀ v, InBr G s c v →
      ∃ i ≤ q, nd G ⟨(s, ⟨0, lt_of_lt_of_le h0 (G.degree_le s)⟩), h0⟩ i = v := by
  set δ : Dart G := ⟨(s, ⟨0, lt_of_lt_of_le h0 (G.degree_le s)⟩), h0⟩ with hδ
  have hn0 : nd G δ 0 = s := rfl
  have hp0 : (pd G δ 0).val = 0 := rfl
  obtain ⟨m, hn, hp, hs, ht, hcov⟩ :=
    excursion δ q μ hc 1 (q + 1) (bal_full hc.pairing) le_rfl le_rfl
  simp only [Nat.add_sub_cancel, Nat.sub_self, hn0, hp0, zero_add] at hn hp hs ht hcov
  have hmod : m % G.degree s = 0 := by rw [← hp]; exact hc.v5
  have hm : m = G.degree s := by
    have hm0 : 1 ≤ m := by
      by_contra h
      have : m = 0 := by omega
      subst this
      simp only [Finset.range_zero, Finset.sum_empty] at hs
      have : q / 2 = 0 := by exact_mod_cast hs
      have hev := (bal_full hc.pairing).even
      obtain ⟨x, hx⟩ := hev
      omega
    by_contra hne
    rcases Nat.lt_or_ge m (G.degree s) with h | h
    · rw [Nat.mod_eq_of_lt h] at hmod; omega
    · obtain ⟨c, hc1, hc2, hc3, hc4, hc5, hc6⟩ := ht (G.degree s) (by omega)
      have := hc.v4 c (hc4 (by omega)) (by omega) hc3
        (fun k hk1 hk2 hk3 => hc5 k hk1 hk2 hk3)
      rw [hc6, Nat.mod_self] at this
      exact this rfl
  subst hm
  refine ⟨?_, fun c hc' v hv => ?_⟩
  · rw [hs]
    exact Finset.sum_congr rfl fun t ht => by rw [Nat.mod_eq_of_lt (Finset.mem_range.1 ht)]
  · have hv' : InBrP G s (c.val % G.degree s) v := by
      rw [Nat.mod_eq_of_lt hc']; exact (inBrP_fin hc').2 hv
    obtain ⟨i, -, hi2, hi3⟩ := hcov c.val hc' v hv'
    exact ⟨i, by omega, hi3⟩

end MobilityMatters.Survey.Exploration.TreeLog
