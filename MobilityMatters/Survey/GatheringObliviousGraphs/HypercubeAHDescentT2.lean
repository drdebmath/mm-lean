module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHCrossL1
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHBigEquiv

@[expose] public section

/-!
# Algorithm `A_H`: Task T2 (`|L2| = 1`) ends within `O(1)` epochs, in T5 or with `b` smaller

Source: [Cicerone2025Gathering] §5.2 Task T2 and Lemma 3 (H1: T2 leads only to T2 or T5, "|L2|
does not increase"; H2: the self-loops are bounded by the robots of `S`), and the proof of
Theorem 4 p.18-19 (O(1) epochs). Simulation `search/hypercube-ah/t2epoch.py`: within `k` rounds
of a T2 round, `b` drops or T5 begins. Subtask of #1189 (`HypercubeAHDescent.descent_nonfull`).

Proof (`C = 1`): at `b ≥ 4` with `L2 = {c}`, `L0 = {c}` (`t2_L0_eq`: another cut of `L1` fails
DMA, so it has at most two `S`-side nodes and at most one empty `D`-side node, while the quarter of
`Q_b` on the `S`-side of `c` and the `D`-side of that cut has four nodes, `t2_quarter`, and a half
of `Q_b` has at most `2^(b-1)` nodes, `t2_card_side_le`).  A T2 move keeping `b` keeps
`L0 ⊆ {c}` (`t2_L0_step`), `c ∈ L1` (`crossed_L1_stays`) and `Q_b` not full (`t2_nonfull`), so
`L2` stays `{c}` or becomes empty (`t2_step`).  While it stays `{c}` only robots on the `S`-side
of `c` move, across `c`; after one epoch every robot has been active (`rrAct_cover`), so the
`S`-side is empty and the free coordinate of `c` is lost, contradicting `b` unchanged (`t2_run`).
Every start configuration, multiplicities allowed, any `d`, `k`, round-robin order `σ`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 3 and the epoch count of Thm 4 (T2 part, `C = 1`) | `descent_T2` | PROVED |
| Lemma 3, H1 (T2 → T2 with the same cut, or T5) | `t2_step` | PROVED |
| H3 for a T2 move (`Q_b` stays not full) | `t2_nonfull` | PROVED |
| Lemma 3, proof p.14 (counting step: `L0 = {c}` at `b ≥ 4`) | `t2_L0_eq` | PROVED |
| Lemma 3, H1 (`L0 ⊆ {c}` is kept by a T2 move) | `t2_L0_step` | PROVED |
| Lemma 3 along a round-robin run (T2 until an exit) | `t2_run` | PROVED |

Helpers (no source statement; DEFINED or PROVED as plain facts): `t2_inQb_mem`, `t2_inQb_flip`,
`t2_half`, `t2_card_side_le`, `t2_split`, `t2pt`, `t2_quarter`, `t2_L0_L1`, `T2Exit`.
Lemma 3 itself (p.13-14) says that from T2 the algorithm reduces `b` or reaches T2, T5.i, T5.ii
or T5.iii; here T5 is read as `L1 ≠ ∅`, `L2 = ∅` (the branch of `coreBig` that holds T5.a–c).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

/-- A node of `S` lies in the bounding sub-cube. -/
theorem t2_inQb_mem {d : ℕ} {S : Finset (W d)} {v : W d} (hv : v ∈ S) : inQb S v := by
  intro m hm w hw
  by_contra hne
  apply hm
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨v, hv, w, hw, hne⟩

/-- A neighbour across a free coordinate lies in the bounding sub-cube. -/
theorem t2_inQb_flip {d : ℕ} {S : Finset (W d)} {v : W d} (hv : v ∈ S) {j : Fin d}
    (hj : j ∈ free S) : inQb S (flip v j) := by
  intro m hm w hw
  have hmj : m ≠ j := fun e => hm (e ▸ hj)
  rw [flip_apply_ne _ hmj]
  exact t2_inQb_mem hv m hm w hw

/-- With `b = |free S| ≥ 1`, the bounding sub-cube `Q_b` has `2 ^ b = 2 * half S` nodes
(`half S = 2 ^ b / 2` divides evenly).  Used by `t2_nonfull` to compare `|S|` with `2 ^ b`. -/
theorem t2_half {d : ℕ} {S : Finset (W d)} (h : 1 ≤ (free S).card) :
    2 ^ (free S).card = 2 * half S := by
  unfold half
  obtain ⟨m, hm⟩ : ∃ m, (free S).card = m + 1 := ⟨(free S).card - 1, by omega⟩
  rw [hm, pow_succ, Nat.mul_div_cancel _ (by norm_num : 0 < 2), mul_comm]

/-- **A half of `Q_b`** (one side of a cut) has at most `2^(b-1)` nodes. -/
theorem t2_card_side_le {d : ℕ} (S : Finset (W d)) {j : Fin d} (hj : j ∈ free S) (t : Bool) :
    (Finset.univ.filter (fun x : W d => inQb S x ∧ x j ≠ t)).card ≤ half S := by
  classical
  have hF : ((free S).erase j).card + 1 = (free S).card := Finset.card_erase_add_one hj
  have hhalf : half S = 2 ^ ((free S).erase j).card := by
    unfold half; rw [← hF, pow_succ, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
  rw [hhalf]
  obtain ⟨v0, hv0, -⟩ : ∃ v0 ∈ S, ∃ w ∈ S, v0 j ≠ w j := by
    simpa [free] using hj
  have key : (Finset.univ.filter (fun x : W d => inQb S x ∧ x j ≠ t)).card ≤
      (Finset.univ : Finset ({m // m ∈ (free S).erase j} → Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun x m => x m.1)
    · intro x _; exact Finset.mem_univ _
    · intro x hx y hy hxy
      have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
      have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
      funext m
      by_cases hmj : m = j
      · rw [hmj]
        have h1 : x j ≠ t := hx'.2
        have h2 : y j ≠ t := hy'.2
        revert h1 h2
        generalize x j = a
        generalize y j = b
        cases a <;> cases b <;> cases t <;> decide
      · by_cases hmf : m ∈ free S
        · exact congrFun hxy ⟨m, Finset.mem_erase.2 ⟨hmj, hmf⟩⟩
        · rw [hx'.1 m hmf v0 hv0, hy'.1 m hmf v0 hv0]
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at key
  exact key

/-- The occupied and the empty nodes of the `D`-side of a cut fill at most half of `Q_b`. -/
theorem t2_split {d : ℕ} (S : Finset (W d)) {j : Fin d} (hj : j ∈ free S) (t : Bool) :
    oD S (j, t) + (dEmpty S (j, t)).card ≤ half S := by
  have h := t2_card_side_le S hj t
  have e : ((Finset.univ.filter (fun x : W d => inQb S x ∧ x j ≠ t)).filter
      (fun x => x ∈ S)).card + ((Finset.univ.filter (fun x : W d => inQb S x ∧ x j ≠ t)).filter
      (fun x => x ∉ S)).card = (Finset.univ.filter (fun x : W d => inQb S x ∧ x j ≠ t)).card :=
    Finset.card_filter_add_card_filter_not _
  have h1 : oD S (j, t) ≤ ((Finset.univ.filter (fun x : W d => inQb S x ∧ x j ≠ t)).filter
      (fun x => x ∈ S)).card := by
    unfold oD; apply Finset.card_le_card; intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨⟨t2_inQb_mem hx.1, hx.2⟩, hx.1⟩
  have h2 : (dEmpty S (j, t)).card ≤ ((Finset.univ.filter
      (fun x : W d => inQb S x ∧ x j ≠ t)).filter (fun x => x ∉ S)).card := by
    unfold dEmpty; apply Finset.card_le_card; intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
  omega

/-- A node of `Q_b` with four prescribed coordinates. -/
def t2pt {d : ℕ} (i j k1 k2 : Fin d) (s t : Bool) (v0 : W d) (ab : Bool × Bool) : W d :=
  fun m => if m = i then s else if m = j then !t else if m = k1 then ab.1
    else if m = k2 then ab.2 else v0 m

/-- **A quarter of `Q_b`** (`b ≥ 4`) has at least four nodes. -/
theorem t2_quarter {d : ℕ} (S : Finset (W d)) (h4 : 4 ≤ (free S).card) {i j : Fin d}
    (hij : i ≠ j) (hi : i ∈ free S) (hj : j ∈ free S) (s t : Bool) :
    4 ≤ (Finset.univ.filter (fun x : W d => inQb S x ∧ x i = s ∧ x j ≠ t)).card := by
  classical
  have hG : 1 < (((free S).erase i).erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩),
      Finset.card_erase_of_mem hi]
    omega
  obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.1 hG
  simp only [Finset.mem_erase] at hk1 hk2
  obtain ⟨hk1j, hk1i, hk1f⟩ := hk1
  obtain ⟨hk2j, hk2i, hk2f⟩ := hk2
  obtain ⟨v0, hv0, -⟩ : ∃ v0 ∈ S, ∃ w ∈ S, v0 i ≠ w i := by
    simpa [free] using hi
  have hinj : Function.Injective (t2pt i j k1 k2 s t v0) := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have e1 := congrFun h k1
    have e2 := congrFun h k2
    simp [t2pt, hk1i, hk1j] at e1
    simp [t2pt, hk2i, hk2j, Ne.symm hk12] at e2
    rw [e1, e2]
  have hmem : ∀ ab, t2pt i j k1 k2 s t v0 ab ∈
      Finset.univ.filter (fun x : W d => inQb S x ∧ x i = s ∧ x j ≠ t) := by
    intro ab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · intro m hm w hw
      have hmi : m ≠ i := fun e => hm (e ▸ hi)
      have hmj : m ≠ j := fun e => hm (e ▸ hj)
      have hm1 : m ≠ k1 := fun e => hm (e ▸ hk1f)
      have hm2 : m ≠ k2 := fun e => hm (e ▸ hk2f)
      simp only [t2pt, hmi, hmj, hm1, hm2, if_false]
      exact t2_inQb_mem hv0 m hm w hw
    · simp [t2pt]
    · simp [t2pt, Ne.symm hij]
  calc 4 = (Finset.univ.image (t2pt i j k1 k2 s t v0)).card := by
        rw [Finset.card_image_of_injective _ hinj]; rfl
    _ ≤ _ := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨ab, -, rfl⟩ := Finset.mem_image.1 hx
        exact hmem ab

/-- If some cut `c` lies in `L1 S`, every cut of `L0 S` lies in `L1 S`: all cuts of `L0` have the
same `D`-side occupancy `mx S`, and `oS + oD = |S|` for every cut (`oS_add_oD`), so the strict
inequality `oS < oD` of `c` holds for each of them. -/
theorem t2_L0_L1 {d : ℕ} {S : Finset (W d)} {c pr : Fin d × Bool} (hc : c ∈ L1 S)
    (hpr : pr ∈ L0 S) : pr ∈ L1 S := by
  have hc0 := (Finset.mem_filter.1 hc).1
  have hlt := (Finset.mem_filter.1 hc).2
  have e1 := (Finset.mem_filter.1 hc0).2
  have e2 := (Finset.mem_filter.1 hpr).2
  have a1 := oS_add_oD S c
  have a2 := oS_add_oD S pr
  exact Finset.mem_filter.2 ⟨hpr, by omega⟩

/-- **Lemma 3, counting**: at `b ≥ 4` with `L2 = {c}`, the only cut of `L0` is `c`.  A cut
`pr ∈ L0` is in `L1` (`t2_L0_L1`); if `pr ≠ c` it fails DMA (failure (a), (b) or (c)), so
`oS pr ≤ 2`, and `oS c = oS pr` (same `oD = mx`).  The opposite cut of the same coordinate is
excluded by `oS_eq_oD_not`.  For another coordinate, the quarter of `Q_b` on the `S`-side of `c`
and the `D`-side of `pr` has four nodes (`t2_quarter`) and at most two robot nodes, so `pr` has
at least two empty `D`-side nodes, against (b) and (c) (exactly one) and (a) (none, by
`t2_split`). -/
theorem t2_L0_eq {d : ℕ} {S : Finset (W d)} (h4 : 4 ≤ (free S).card) {c : Fin d × Bool}
    (hL2 : L2 S = {c}) {pr : Fin d × Bool} (hpr : pr ∈ L0 S) : pr = c := by
  have hcL2 : c ∈ L2 S := by rw [hL2]; exact Finset.mem_singleton_self c
  have hcL1 : c ∈ L1 S := (Finset.mem_filter.1 hcL2).1
  have hprL1 : pr ∈ L1 S := t2_L0_L1 hcL1 hpr
  by_contra hne
  have hfail : failA S pr ∨ failB S pr ∨ failC S pr := by
    by_contra hn
    have : pr ∈ L2 S := Finset.mem_filter.2 ⟨hprL1, hn⟩
    rw [hL2, Finset.mem_singleton] at this
    exact hne this
  have hcp := L1_sub_pairs hcL1
  have hprp := L1_sub_pairs hprL1
  have hc0 := (Finset.mem_filter.1 hcL1).1
  have hlt := (Finset.mem_filter.1 hcL1).2
  have e1 := (Finset.mem_filter.1 hc0).2
  have e2 := (Finset.mem_filter.1 hpr).2
  have a1 := oS_add_oD S c
  have a2 := oS_add_oD S pr
  obtain ⟨i, s⟩ := c
  obtain ⟨j, t⟩ := pr
  have hi : i ∈ free S := mem_pairs.1 hcp
  have hj : j ∈ free S := mem_pairs.1 hprp
  by_cases hji : j = i
  · rw [hji] at hne e2 a2
    have hts : t ≠ s := fun e => hne (by rw [e])
    have ht : t = !s := by revert hts; cases t <;> cases s <;> decide
    rw [ht] at e2 a2
    have := oS_eq_oD_not S i s
    omega
  · have hoS : oS S (j, t) ≤ 2 := by
      rcases hfail with h | h | h
      · rw [h.1]; norm_num
      · rw [h.1]; norm_num
      · rw [h.1]
    have hQ := t2_quarter S h4 (Ne.symm hji) hi hj s t
    have hsp : ((Finset.univ.filter (fun x : W d => inQb S x ∧ x i = s ∧ x j ≠ t)).filter
        (fun x => x ∈ S)).card + ((Finset.univ.filter
        (fun x : W d => inQb S x ∧ x i = s ∧ x j ≠ t)).filter (fun x => x ∉ S)).card =
        (Finset.univ.filter (fun x : W d => inQb S x ∧ x i = s ∧ x j ≠ t)).card :=
      Finset.card_filter_add_card_filter_not _
    have hin : ((Finset.univ.filter (fun x : W d => inQb S x ∧ x i = s ∧ x j ≠ t)).filter
        (fun x => x ∈ S)).card ≤ oS S (i, s) := by
      unfold oS; apply Finset.card_le_card; intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, hx.1.2.1⟩
    have hout : ((Finset.univ.filter (fun x : W d => inQb S x ∧ x i = s ∧ x j ≠ t)).filter
        (fun x => x ∉ S)).card ≤ (dEmpty S (j, t)).card := by
      unfold dEmpty; apply Finset.card_le_card; intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.1, hx.1.2.2, hx.2⟩
    have hdE : 2 ≤ (dEmpty S (j, t)).card := by omega
    rcases hfail with h | h | h
    · have hs2 := t2_split S hj t
      have := h.2
      omega
    · have := h.2.1; omega
    · have := h.2.2.1; omega

/-- **H3 for a T2 move**: at `b ≥ 4` with `Q_b` not full, a robot on the `S`-side of a cut
`(i, s) ∈ L1` crossing it (`p ↦ flip p i`) with `b` kept does not fill `Q_b`: if the target is
new, it is an empty `D`-side node of the cut, so `oS < oD ≤ half S - 1` (`t2_split`) and
`|S| + 1 < 2 * half S = 2 ^ b` (`t2_half`). -/
theorem t2_nonfull {d : ℕ} {S S' : Finset (W d)} (h4 : 4 ≤ (free S).card)
    (hc : S.card < 2 ^ (free S).card) {i : Fin d} {s : Bool} (hcL1 : (i, s) ∈ L1 S) {p : W d}
    (hp : p ∈ S) (hps : p i = s)
    (hS' : S' = insert (flip p i) S ∨ S' = insert (flip p i) (S.erase p))
    (hfree : free S' = free S) : S'.card < 2 ^ (free S').card := by
  rw [hfree]
  have hsub : S' ⊆ insert (flip p i) S := by
    rcases hS' with rfl | rfl
    · exact Finset.Subset.refl _
    · exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)
  by_cases hq : flip p i ∈ S
  · have : S' ⊆ S := by rw [Finset.insert_eq_of_mem hq] at hsub; exact hsub
    exact lt_of_le_of_lt (Finset.card_le_card this) hc
  · have hle : S'.card ≤ S.card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hi : i ∈ free S := mem_pairs.1 (L1_sub_pairs hcL1)
    have hsp := t2_split S hi s
    have hqE : flip p i ∈ dEmpty S (i, s) := by
      unfold dEmpty
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨t2_inQb_flip hp hi, ?_, hq⟩
      show flip p i i ≠ s
      rw [flip_apply_self, hps]; cases s <;> decide
    have hE : 1 ≤ (dEmpty S (i, s)).card := Finset.card_pos.2 ⟨_, hqE⟩
    have hlt := (Finset.mem_filter.1 hcL1).2
    have a1 := oS_add_oD S (i, s)
    have hh := t2_half (S := S) (by omega)
    generalize 2 ^ (free S).card = N at *
    omega

/-- **Lemma 3, H1**: if `L0 S ⊆ {c}` with `c = (i, s) ∈ L1 S`, a robot on the `S`-side of `c`
crosses it (`p ↦ flip p i`), `b` is kept (`free S' = free S`) and `c ∈ L1 S'`, then
`L0 S' ⊆ {c}`: the `D`-side of `c` gains at least what any other cut's `D`-side gains. -/
theorem t2_L0_step {d : ℕ} {S S' : Finset (W d)} {i : Fin d} {s : Bool}
    (hL0 : ∀ pr ∈ L0 S, pr = (i, s)) (hcL1 : (i, s) ∈ L1 S) {p : W d} (hps : p i = s)
    (hS' : S' = insert (flip p i) S ∨ S' = insert (flip p i) (S.erase p))
    (hfree : free S' = free S) (hcL1' : (i, s) ∈ L1 S') {pr : Fin d × Bool}
    (hpr : pr ∈ L0 S') : pr = (i, s) := by
  by_contra hne
  set q := flip p i with hqdef
  have hqi : q i ≠ s := by rw [hqdef, flip_apply_self, ← hps]; cases p i <;> simp
  have hpairs : pairs S' = pairs S := by unfold pairs; rw [hfree]
  have hprS : pr ∈ pairs S := hpairs ▸ (Finset.mem_filter.1 hpr).1
  have hnot : pr ∉ L0 S := fun h => hne (hL0 pr h)
  have hlt : oD S pr < mx S :=
    lt_of_le_of_ne (oD_le_mx hprS) (fun e => hnot (Finset.mem_filter.2 ⟨hprS, e⟩))
  have hmx : oD S (i, s) = mx S := (Finset.mem_filter.1 (Finset.mem_filter.1 hcL1).1).2
  have hmx' : oD S' pr = mx S' := (Finset.mem_filter.1 hpr).2
  have hmxc' : oD S' (i, s) = mx S' := (Finset.mem_filter.1 (Finset.mem_filter.1 hcL1').1).2
  have hsub : S' ⊆ insert q S := by
    rcases hS' with rfl | rfl
    · exact Finset.Subset.refl _
    · exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)
  have hDsub : S.filter (fun v => v i ≠ s) ⊆ S'.filter (fun v => v i ≠ s) := by
    intro v hv
    obtain ⟨hvS, hvi⟩ := Finset.mem_filter.1 hv
    have hvp : v ≠ p := fun e => hvi (by rw [e, hps])
    refine Finset.mem_filter.2 ⟨?_, hvi⟩
    rcases hS' with rfl | rfl
    · exact Finset.mem_insert_of_mem hvS
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hvp, hvS⟩)
  have hqD : q ∈ S'.filter (fun v => v i ≠ s) :=
    Finset.mem_filter.2 ⟨by rcases hS' with rfl | rfl <;> simp, hqi⟩
  by_cases hqS : q ∈ S
  · have h1 : oD S' pr ≤ oD S pr := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨hvS', hvi⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨Finset.insert_eq_of_mem hqS ▸ hsub hvS', hvi⟩
    have h2 : oD S (i, s) ≤ oD S' (i, s) := Finset.card_le_card hDsub
    omega
  · have h1 : oD S' pr ≤ oD S pr + 1 := by
      calc oD S' pr ≤ (insert q (S.filter (fun v => v pr.1 ≠ pr.2))).card := by
            apply Finset.card_le_card
            intro v hv
            obtain ⟨hvS', hvi⟩ := Finset.mem_filter.1 hv
            rcases Finset.mem_insert.1 (hsub hvS') with e | e
            · exact Finset.mem_insert.2 (Or.inl e)
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨e, hvi⟩)
        _ ≤ oD S pr + 1 := Finset.card_insert_le _ _
    have h2 : oD S (i, s) + 1 ≤ oD S' (i, s) := by
      have hnot : q ∉ S.filter (fun v => v i ≠ s) := fun h => hqS (Finset.mem_filter.1 h).1
      have := Finset.card_le_card (Finset.insert_subset hqD hDsub)
      rw [Finset.card_insert_of_notMem hnot] at this
      exact this
    omega

/-- **One round of T2** across `c = (i, s)` keeping `b`: the active robot ends on the `D`-side,
`Q_b` stays not full, `c ∈ L1`, and `L2` is `{c}` or empty. -/
theorem t2_step {d : ℕ} {S S' : Finset (W d)} (h4 : 4 ≤ (free S).card)
    (hc : S.card < 2 ^ (free S).card) {i : Fin d} {s : Bool} (hL2 : L2 S = {(i, s)})
    {p q : W d} (hp : p ∈ S) (hq : q ∈ ahNext S p)
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p)) (hb : (free S').card = (free S).card) :
    q i ≠ s ∧ free S' = free S ∧ S'.card < 2 ^ (free S').card ∧ (i, s) ∈ L1 S' ∧
      (L2 S' = ∅ ∨ L2 S' = {(i, s)}) := by
  have hcL2 : (i, s) ∈ L2 S := by rw [hL2]; exact Finset.mem_singleton_self _
  have hcL1 : (i, s) ∈ L1 S := (Finset.mem_filter.1 hcL2).1
  have hi : i ∈ free S := mem_pairs.1 (L1_sub_pairs hcL1)
  have hmem : ∀ j, j ∈ ahFlips S p ↔ j = i ∧ p i = s := by
    intro j
    have hL1ne : (L1 S).Nonempty := ⟨_, hcL1⟩
    have hL2ne : (L2 S).Nonempty := ⟨_, hcL2⟩
    have hcard : (L2 S).card = 1 := by rw [hL2]; exact Finset.card_singleton _
    rw [ahFlips_eq_coreBig h4, coreBig, if_pos hL1ne, if_pos hL2ne, if_pos hcard]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hL2, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨s', ⟨h1, h2⟩, h3⟩
      rw [h1] at h3; rw [← h2]; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨s, ⟨h1, rfl⟩, by rw [h1]; exact h2⟩
  have hL0 : ∀ pr ∈ L0 S, pr = (i, s) := fun pr h => t2_L0_eq h4 hL2 h
  rcases mem_ahNext hq with ⟨hemp, hqp⟩ | ⟨j, hj, hqj⟩
  · rw [hqp] at hS' ⊢
    have hpi : p i ≠ s := fun e => by
      have : i ∈ ahFlips S p := (hmem i).2 ⟨rfl, e⟩
      rw [hemp] at this; simp at this
    have hSS : S' = S := by
      rcases hS' with h | h
      · rw [h]; exact Finset.insert_eq_of_mem hp
      · rw [h]; exact Finset.insert_erase hp
    rw [hSS]
    exact ⟨hpi, rfl, hc, hcL1, Or.inr hL2⟩
  · obtain ⟨hji, hps⟩ := (hmem j).1 hj
    rw [hji] at hqj
    rw [hqj] at hS' ⊢
    have hsub := free_step_subset_big hp hi hS'
    have hfree : free S' = free S := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hcL1' := crossed_L1_stays hcL1 hp hps hS' hfree
    refine ⟨?_, hfree, t2_nonfull h4 hc hcL1 hp hps hS' hfree, hcL1', ?_⟩
    · rw [flip_apply_self, hps]; cases s <;> decide
    · have hsub2 : L2 S' ⊆ {(i, s)} := by
        intro pr hpr
        have h0 : pr ∈ L0 S' := (Finset.mem_filter.1 (Finset.mem_filter.1 hpr).1).1
        rw [Finset.mem_singleton]
        exact t2_L0_step hL0 hcL1 hps hS' hfree hcL1' h0
      exact Finset.subset_singleton_iff.1 hsub2

/-- The exits of T2 at round `t + v`: `b` dropped, or Task T5 (`b` unchanged, `Q_b` not full,
`L1 ≠ ∅`, `L2 = ∅`). -/
def T2Exit {d k : ℕ} (pos : ℕ → Fin k → W d) (t v : ℕ) : Prop :=
  (free (occ (pos (t + v)))).card < (free (occ (pos t))).card ∨
    ((free (occ (pos (t + v)))).card = (free (occ (pos t))).card ∧
      (occ (pos (t + v))).card < 2 ^ (free (occ (pos (t + v)))).card ∧
      (L1 (occ (pos (t + v)))).Nonempty ∧ L2 (occ (pos (t + v))) = ∅)

/-- **T2 along a run**: until an exit, the run stays in T2 with the same cut, and every robot
activated since `t` is on the `D`-side of the cut. -/
theorem t2_run {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k) (pos : ℕ → Fin k → W d)
    (hrun : IsRun pos (rrAct σ hk)) (t : ℕ) (h4 : 4 ≤ (free (occ (pos t))).card)
    {i : Fin d} {s : Bool} : ∀ u,
    (occ (pos t)).card < 2 ^ (free (occ (pos t))).card → L2 (occ (pos t)) = {(i, s)} →
    (∃ v, v ≤ u ∧ T2Exit pos t v) ∨
      (free (occ (pos (t + u))) = free (occ (pos t)) ∧ L2 (occ (pos (t + u))) = {(i, s)} ∧
        (occ (pos (t + u))).card < 2 ^ (free (occ (pos (t + u)))).card ∧
        ∀ r, (∃ w, t ≤ w ∧ w < t + u ∧ rrAct σ hk w = r) → pos (t + u) r i ≠ s) := by
  intro u hc hL2
  induction u with
  | zero =>
    right
    exact ⟨rfl, hL2, hc, fun r ⟨w, h1, h2, _⟩ => absurd h2 (by omega)⟩
  | succ u ih =>
    rcases ih with ⟨v, hv, hE⟩ | ⟨hfr, hL2u, hcu, hrob⟩
    · exact Or.inl ⟨v, by omega, hE⟩
    · have e : t + (u + 1) = t + u + 1 := by omega
      have hp : pos (t + u) (rrAct σ hk (t + u)) ∈ occ (pos (t + u)) :=
        (mem_occ _ _).2 ⟨_, rfl⟩
      have h4u : 4 ≤ (free (occ (pos (t + u)))).card := by rw [hfr]; exact h4
      have hle := card_free_step_big (by omega) hp hcu (hrun.lands (t + u))
        (hrun.occ_step (t + u))
      rcases lt_or_eq_of_le hle with hlt | heq
      · left
        refine ⟨u + 1, le_rfl, ?_⟩
        unfold T2Exit
        rw [e]
        left
        rw [← hfr]; exact hlt
      · obtain ⟨hqi, hfree, hc', hcL1', hL2'⟩ :=
          t2_step h4u hcu hL2u hp (hrun.lands (t + u)) (hrun.occ_step (t + u)) heq
        rcases hL2' with hL2' | hL2'
        · left
          refine ⟨u + 1, le_rfl, ?_⟩
          unfold T2Exit
          rw [e]
          right
          exact ⟨by rw [hfree, hfr], hc', ⟨_, hcL1'⟩, hL2'⟩
        · right
          rw [e]
          refine ⟨hfree.trans hfr, hL2', hc', ?_⟩
          rintro r ⟨w, h1, h2, h3⟩
          by_cases hr : r = rrAct σ hk (t + u)
          · rw [hr]; exact hqi
          · rw [hrun.stays (t + u) r hr]
            have hw : w ≠ t + u := fun h => hr (by rw [← h3, h])
            exact hrob r ⟨w, h1, by omega, h3⟩

/-- **T2 ends within `C` epochs**: from `b ≥ 4`, `Q_b` not full, `L1 ≠ ∅` and `|L2| = 1`, within
`C k` rounds `b` drops, or `b` is unchanged, `Q_b` not full, `L1 ≠ ∅` and `L2 = ∅` (Task T5). -/
theorem descent_T2 : ∃ C : ℕ, ∀ {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
    (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → ∀ t : ℕ,
    4 ≤ (free (occ (pos t))).card → (occ (pos t)).card < 2 ^ (free (occ (pos t))).card →
    (L1 (occ (pos t))).Nonempty → (L2 (occ (pos t))).card = 1 →
    ∃ s, s ≤ C * k ∧ ((free (occ (pos (t + s)))).card < (free (occ (pos t))).card ∨
      ((free (occ (pos (t + s)))).card = (free (occ (pos t))).card ∧
        (occ (pos (t + s))).card < 2 ^ (free (occ (pos (t + s)))).card ∧
        (L1 (occ (pos (t + s)))).Nonempty ∧ L2 (occ (pos (t + s))) = ∅)) := by
  refine ⟨1, ?_⟩
  intro d k σ hk pos hrun t h4 hc _ hL2
  obtain ⟨⟨i, s⟩, hL2eq⟩ := Finset.card_eq_one.1 hL2
  rcases t2_run σ hk pos hrun t h4 k hc hL2eq with ⟨v, hv, hE⟩ | ⟨hfr, -, -, hrob⟩
  · exact ⟨v, by omega, hE⟩
  · exfalso
    have hi : i ∈ free (occ (pos t)) := by
      have : (i, s) ∈ L2 (occ (pos t)) := by rw [hL2eq]; exact Finset.mem_singleton_self _
      exact mem_pairs.1 (L2_sub_pairs this)
    rw [← hfr] at hi
    simp only [free, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨x, hx, y, hy, hxy⟩ := hi
    obtain ⟨r1, rfl⟩ := (mem_occ _ _).1 hx
    obtain ⟨r2, rfl⟩ := (mem_occ _ _).1 hy
    have h1 := hrob r1 (rrAct_cover σ hk t r1)
    have h2 := hrob r2 (rrAct_cover σ hk t r2)
    revert h1 h2 hxy
    generalize pos (t + k) r1 i = a
    generalize pos (t + k) r2 i = b
    cases a <;> cases b <;> cases s <;> decide

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
