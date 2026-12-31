module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDests
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHNoT7

@[expose] public section

/-!
# Algorithm `A_H`, Task T4: removing a mover at fixed `b`

Source: [Cicerone2025Gathering] §5.2 Task T4, Lemma 5, proof of Thm 4 pp.18-19.
Subtask of #1320 (`HypercubeAHDescentT4.descent_T4`).

Write `S' = S.erase p`.  Since `S' ⊆ S` and `b` is kept, `free S' = free S`, so the cuts are the
same; `D`-side counts only drop, the cut `(i, s)` of `p` keeps its `D`-side count, so `mx` is kept
and `L0 S' ⊆ L0 S` consists of the cuts with `p` on the `S`-side.  Then `(i, s) ∈ L1 S'`.  A cut of
`L3 S'` lies in `L1 S` (all cuts of `L0 S` have the same `S`-side count); it is not in `L2 S`
(`L3 S = ∅` and the crossing target is not `p`), failures (a), (b) would leave `i` with no `S`-side
node in `S'`, and failure (c) makes it a failure (b) of `S'`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5 (T4 step, fixed b) | `t4_erase` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- If `i ∉ free S`, then no two nodes of `S` differ at coordinate `i`: for any `u v : W d` with `u ∈ S` and `v ∈ S`, `u i = v i`. -/
private theorem eq_of_not_free_t4 {d : ℕ} {S : Finset (W d)} {i : Fin d} (h : i ∉ free S) {u v : W d}
    (hu : u ∈ S) (hv : v ∈ S) : u i = v i := by
  by_contra hne
  exact h (by
    simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u, hu, v, hv, hne⟩)

/-- If `i ∈ free T`, then for every side `s : Bool` the `S`-side of the cut `(i, s)` is occupied: `0 < oS T (i, s)`. Here `oS T (i, s)` counts the nodes of `T` with value `s` at coordinate `i`. -/
private theorem oS_pos_of_free_t4 {d : ℕ} {T : Finset (W d)} {i : Fin d} (h : i ∈ free T) (s : Bool) :
    0 < oS T (i, s) := by
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨u, hu, v, hv, huv⟩ := h
  unfold oS
  rw [Finset.card_pos]
  by_cases hus : u i = s
  · exact ⟨u, Finset.mem_filter.2 ⟨hu, hus⟩⟩
  · refine ⟨v, Finset.mem_filter.2 ⟨hv, ?_⟩⟩
    show v i = s
    revert huv hus
    cases u i <;> cases v i <;> cases s <;> simp

/-- If `p ∈ S` and `p` lies on the `S`-side of the cut `pr`, i.e. `p pr.1 = pr.2`, then erasing `p` lowers the `S`-side count by exactly one: `oS (S.erase p) pr + 1 = oS S pr`. -/
private theorem oS_erase_side_t4 {d : ℕ} {S : Finset (W d)} {p : W d} {pr : Fin d × Bool} (hp : p ∈ S)
    (h : p pr.1 = pr.2) : oS (S.erase p) pr + 1 = oS S pr := by
  unfold oS
  rw [Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hp, h⟩)

/-- If `p` lies on the `S`-side of the cut `pr`, i.e. `p pr.1 = pr.2`, then erasing `p` does not change the `D`-side count: `oD (S.erase p) pr = oD S pr`. -/
private theorem oD_erase_side_t4 {d : ℕ} {S : Finset (W d)} {p : W d} {pr : Fin d × Bool}
    (h : p pr.1 = pr.2) : oD (S.erase p) pr = oD S pr := by
  unfold oD
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp [h]

/-- If `p ∈ S` and `p` lies on the `D`-side of the cut `pr`, i.e. `p pr.1 ≠ pr.2`, then erasing `p` lowers the `D`-side count by exactly one: `oD (S.erase p) pr + 1 = oD S pr`. -/
private theorem oD_erase_not_t4 {d : ℕ} {S : Finset (W d)} {p : W d} {pr : Fin d × Bool} (hp : p ∈ S)
    (h : p pr.1 ≠ pr.2) : oD (S.erase p) pr + 1 = oD S pr := by
  unfold oD
  rw [Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hp, h⟩)

/-- Erasing a node never increases a `D`-side count: for any `S`, `p` and cut `pr`, `oD (S.erase p) pr ≤ oD S pr`. -/
private theorem oD_erase_le_t4 {d : ℕ} (S : Finset (W d)) (p : W d) (pr : Fin d × Bool) :
    oD (S.erase p) pr ≤ oD S pr := by
  unfold oD
  rw [Finset.filter_erase]
  exact Finset.card_erase_le

/-- If `S.erase p` is nonempty (`hne`) and erasing `p` leaves the free coordinates unchanged (`free (S.erase p) = free S`), then `x` lies in the minimum bounding sub-cube of `S.erase p` exactly when it lies in that of `S`: `inQb (S.erase p) x ↔ inQb S x`. -/
private theorem inQb_erase_iff_t4 {d : ℕ} {S : Finset (W d)} {p x : W d} (hne : (S.erase p).Nonempty)
    (hfree : free (S.erase p) = free S) : inQb (S.erase p) x ↔ inQb S x := by
  unfold inQb
  simp only [hfree]
  constructor
  · intro h k hk v hv
    obtain ⟨w, hw⟩ := hne
    rw [h k hk w hw]
    exact eq_of_not_free_t4 hk (Finset.mem_of_mem_erase hw) hv
  · intro h k hk v hv
    exact h k hk v (Finset.mem_of_mem_erase hv)

/-- **Removing a T4 mover at fixed `b`.** If `p` lies on the `S`-side of a cut of `L2`, `L3 = ∅`
and erasing `p` keeps `b`, then `L1` stays nonempty and `L3` stays empty (no re-entry into T3). -/
theorem t4_erase {d : ℕ} {S : Finset (W d)} {p : W d} {i : Fin d} {s : Bool}
    (hL1 : (L1 S).Nonempty) (hL3 : L3 S = ∅) (hp : p ∈ S) (hi : (i, s) ∈ L2 S) (hpi : p i = s)
    (hb : (free (S.erase p)).card = (free S).card) :
    (L1 (S.erase p)).Nonempty ∧ L3 (S.erase p) = ∅ := by
  have _hL1 := hL1
  have hsub : S.erase p ⊆ S := Finset.erase_subset p S
  have hfree : free (S.erase p) = free S :=
    Finset.eq_of_subset_of_card_le (free_mono hsub) (by rw [hb])
  have hpairs : pairs (S.erase p) = pairs S := by simp only [pairs, hfree]
  have hiL1 : (i, s) ∈ L1 S := (Finset.mem_filter.1 hi).1
  have hiL0 : (i, s) ∈ L0 S := (Finset.mem_filter.1 hiL1).1
  have hilt : oS S (i, s) < oD S (i, s) := (Finset.mem_filter.1 hiL1).2
  have hiP : (i, s) ∈ pairs S := (Finset.mem_filter.1 hiL0).1
  have hiMx : oD S (i, s) = mx S := (Finset.mem_filter.1 hiL0).2
  have hoDi : oD (S.erase p) (i, s) = oD S (i, s) := oD_erase_side_t4 hpi
  have hoSi : oS (S.erase p) (i, s) + 1 = oS S (i, s) := oS_erase_side_t4 hp hpi
  have hmx : mx (S.erase p) = mx S := by
    apply le_antisymm
    · unfold mx
      rw [hpairs]
      apply Finset.sup_le
      intro pr hpr
      exact (oD_erase_le_t4 S p pr).trans (Finset.le_sup (f := oD S) hpr)
    · rw [← hiMx, ← hoDi]
      exact oD_le_mx (by rw [hpairs]; exact hiP)
  have hL0 : ∀ pr, pr ∈ L0 (S.erase p) → pr ∈ L0 S ∧ p pr.1 = pr.2 := by
    intro pr h
    obtain ⟨hP, hE⟩ := Finset.mem_filter.1 h
    rw [hpairs] at hP
    rw [hmx] at hE
    have hle := oD_le_mx (S := S) hP
    by_cases hside : p pr.1 = pr.2
    · refine ⟨Finset.mem_filter.2 ⟨hP, ?_⟩, hside⟩
      rw [← oD_erase_side_t4 hside]
      exact hE
    · have := oD_erase_not_t4 hp hside
      omega
  have hiL0' : (i, s) ∈ L0 (S.erase p) :=
    Finset.mem_filter.2 ⟨by rw [hpairs]; exact hiP, by rw [hmx, hoDi, hiMx]⟩
  refine ⟨⟨(i, s), Finset.mem_filter.2 ⟨hiL0', by rw [hoDi]; omega⟩⟩, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨j, t⟩ hjt
  obtain ⟨hjL2', v, hv, hvj, hfv⟩ := Finset.mem_filter.1 hjt
  obtain ⟨hjL1', hnf'⟩ := Finset.mem_filter.1 hjL2'
  have hjL0' := (Finset.mem_filter.1 hjL1').1
  obtain ⟨hjL0, hpj⟩ := hL0 _ hjL0'
  simp only at hpj hvj
  have hjP : (j, t) ∈ pairs S := (Finset.mem_filter.1 hjL0).1
  have hjMx : oD S (j, t) = mx S := (Finset.mem_filter.1 hjL0).2
  have hsumi := oS_add_oD S (i, s)
  have hsumj := oS_add_oD S (j, t)
  have hjlt : oS S (j, t) < oD S (j, t) := by omega
  have hjL1 : (j, t) ∈ L1 S := Finset.mem_filter.2 ⟨hjL0, hjlt⟩
  have hvS : v ∈ S := Finset.mem_of_mem_erase hv
  have hfvp : flip v j ≠ p := by
    intro h
    have := congrFun h j
    rw [flip_apply_self, hvj, hpj] at this
    cases t <;> simp at this
  have hfvS : flip v j ∉ S := fun h => hfv (Finset.mem_erase.2 ⟨hfvp, h⟩)
  by_cases hjL2 : (j, t) ∈ L2 S
  · have : (j, t) ∉ L3 S := by rw [hL3]; exact Finset.notMem_empty _
    exact this (Finset.mem_filter.2 ⟨hjL2, v, hvS, hvj, hfvS⟩)
  have hfail : failA S (j, t) ∨ failB S (j, t) ∨ failC S (j, t) := by
    by_contra hc
    exact hjL2 (Finset.mem_filter.2 ⟨hjL1, hc⟩)
  have hoSj : oS (S.erase p) (j, t) + 1 = oS S (j, t) := oS_erase_side_t4 hp hpj
  have hAB : oS S (j, t) ≠ 1 := by
    intro h1
    have := oS_pos_of_free_t4 (T := S.erase p) (by rw [hfree]; exact mem_pairs.1 hiP) s
    omega
  rcases hfail with hA | hB | hC
  · exact hAB hA.1
  · exact hAB hB.1
  obtain ⟨hC2, -, hCd, -⟩ := hC
  have hdE : dEmpty (S.erase p) (j, t) = dEmpty S (j, t) := by
    ext x
    simp only [dEmpty, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [inQb_erase_iff_t4 ⟨v, hv⟩ hfree]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun hx => h3 (Finset.mem_erase.2 ⟨?_, hx⟩)⟩
      rintro rfl
      exact h2 hpj
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun hx => h3 (Finset.mem_of_mem_erase hx)⟩
  have hone : oS (S.erase p) (j, t) = 1 := by omega
  have hjfree : j ∈ free (S.erase p) := by rw [hfree]; exact mem_pairs.1 hjP
  apply hnf'
  refine Or.inr (Or.inl ⟨hone, by rw [hdE]; exact hCd, ?_⟩)
  intro w hw hwj
  have hwv : w = v := by
    have hle : (Finset.filter (fun u : W d => u (j, t).1 = (j, t).2) (S.erase p)).card ≤ 1 := by
      have : oS (S.erase p) (j, t) = 1 := hone
      unfold oS at this
      omega
    exact Finset.card_le_one.1 hle w (Finset.mem_filter.2 ⟨hw, hwj⟩) v
      (Finset.mem_filter.2 ⟨hv, hvj⟩)
  subst hwv
  simp only [dEmpty, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_, hfv⟩
  · intro k hk u hu
    have hkj : k ≠ j := by rintro rfl; exact hk hjfree
    rw [flip_apply_ne _ hkj]
    exact eq_of_not_free_t4 hk hv hu
  · rw [flip_apply_self, hvj]
    cases t <;> simp

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
