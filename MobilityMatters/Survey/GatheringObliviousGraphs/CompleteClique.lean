module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Complete

@[expose] public section

/-!
# Gathering on complete graphs: [Cicerone2021Gathering] `A_clique` (12 Nov 2026)

`obligation_Cicerone2021Gathering_complete_fsync_strong_0` (`ClaimTOn` on the class
`Models.solvableStart_complete_fsync_strong`, time `O(log k)`), exactly as generated.

**The rule** (`clique`, the proof of Theorem 10): with no multiplicity (move `m1`) a robot steps to
an empty node; otherwise (move `m2`) let `B̃` be the batch of fewest nodes (a batch: the nodes with
the same number of robots; ties to the larger number, `tOrder`); a robot not in `B̃` steps to a node
of `B̃`, a robot in `B̃` stays.  The frame (the adversary's bijection) chooses which node.

**The argument** (shorter than the source's): after the first round the robots are on at most
`n − k` nodes; then every round moves every robot onto the nodes of `B̃`, so the next occupied set
*is* `B̃` (`step_B`).  With `s ≥ 2` occupied nodes the numbers of robots cannot all be equal, since
`s ≤ n − k < lpf k` and `s ∣ k` would follow, so there are two batches and `|B̃| ≤ s / 2`
(`half`).  Hence one occupied node within `log₂ (n − k) + 2` rounds (`occ_bound`), and
`n − k < lpf k ≤ k`: `O(log k)`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.CompleteClique

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## 1. Batches -/

section batches

variable {n : ℕ}

/-- The number of nodes holding exactly `m` robots (the size of the batch of order `m`). -/
def bsize (v : Fin n → ℕ) (m : ℕ) : ℕ := (Finset.univ.filter (fun z => v z = m)).card

/-- The orders that occur. -/
def orders (v : Fin n → ℕ) : Finset ℕ := (Finset.univ.image v).filter (0 < ·)

/-- The order of the batch of fewest nodes, the larger order on ties. -/
noncomputable def tOrderOf (S : Finset ℕ) (f : ℕ → ℕ) : ℕ :=
  if h : S.Nonempty then
    (S.filter (fun m => f m = S.inf' h f)).max' (by
      obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_inf' h f
      exact ⟨m, Finset.mem_filter.2 ⟨hm, he.symm⟩⟩)
  else 0

theorem tOrderOf_spec (S : Finset ℕ) (f : ℕ → ℕ) (h : S.Nonempty) :
    tOrderOf S f ∈ S ∧ ∀ m ∈ S, f (tOrderOf S f) ≤ f m := by
  unfold tOrderOf
  rw [dif_pos h]
  set T := S.filter (fun m => f m = S.inf' h f)
  have hT : T.Nonempty := by
    obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_inf' h f
    exact ⟨m, Finset.mem_filter.2 ⟨hm, he.symm⟩⟩
  have hmem := Finset.max'_mem T hT
  rw [Finset.mem_filter] at hmem
  refine ⟨hmem.1, fun m hm => ?_⟩
  rw [hmem.2]
  exact Finset.inf'_le f hm

/-- The order of `B̃`. -/
noncomputable def tOrder (v : Fin n → ℕ) : ℕ := tOrderOf (orders v) (bsize v)

theorem bsize_perm (v : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    bsize (fun z => v (σ z)) = bsize v := by
  funext m
  unfold bsize
  apply Finset.card_bij (fun z _ => σ z)
  · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz
  · intro a _ b _ h; exact σ.injective h
  · intro x hx
    refine ⟨σ.symm x, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simpa using hx

theorem orders_perm (v : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    orders (fun z => v (σ z)) = orders v := by
  unfold orders
  congr 1
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨σ z, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨σ.symm x, by simp⟩

/-- **Every robot computes the same `B̃`**, whatever its frame. -/
theorem tOrder_perm (v : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    tOrder (fun z => v (σ z)) = tOrder v := by
  unfold tOrder; rw [orders_perm, bsize_perm]

theorem tOrder_spec (v : Fin n → ℕ) (h : ∃ z, 0 < v z) :
    0 < tOrder v ∧ (∃ z, v z = tOrder v) ∧
      ∀ z, 0 < v z → bsize v (tOrder v) ≤ bsize v (v z) := by
  have hne : (orders v).Nonempty := by
    obtain ⟨z, hz⟩ := h
    exact ⟨v z, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem v (Finset.mem_univ z), hz⟩⟩
  obtain ⟨hmem, hmin⟩ := tOrderOf_spec (orders v) (bsize v) hne
  have hmem' := hmem
  unfold orders at hmem'
  rw [Finset.mem_filter, Finset.mem_image] at hmem'
  obtain ⟨⟨z, -, hz⟩, hpos⟩ := hmem'
  refine ⟨hpos, ⟨z, hz⟩, fun z' hz' => hmin _ ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem v (Finset.mem_univ z'), hz'⟩

end batches

/-! ## 2. The rule -/

open Classical in
/-- **`A_clique`** ([Cicerone2021Gathering], proof of Theorem 10), as a rule of the engine: the
target as an index of the robot's frame (`0`: stay). -/
noncomputable def cliqueMove (n : ℕ) (v : Fin n → ℕ) : ℕ :=
  if hn : 0 < n then
    if ∀ z, v z ≤ 1 then
      (if h : ∃ z, v z = 0 then (Classical.choose h).val else 0)
    else if v ⟨0, hn⟩ = tOrder v then 0
    else (if h : ∃ z, v z = tOrder v then (Classical.choose h).val else 0)
  else 0

/-- The rule `A_clique`. -/
noncomputable def clique : CRule := ⟨cliqueMove⟩

/-! ## 3. Counting -/

section counting

variable {n k : ℕ}

/-- The occupied nodes. -/
def occ (c : Fin k → Fin n) : Finset (Fin n) := Finset.univ.image c

theorem mem_occ {c : Fin k → Fin n} {x : Fin n} : x ∈ occ c ↔ 0 < ccount c x := by
  unfold occ ccount
  rw [Finset.card_pos]
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  · rintro ⟨j, hj⟩
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩

theorem sum_count (c : Fin k → Fin n) : ∑ x, ccount c x = k := by
  have := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  simpa [ccount] using this.symm

theorem sum_count_occ (c : Fin k → Fin n) : ∑ x ∈ occ c, ccount c x = k := by
  have h := Finset.sum_subset (Finset.subset_univ (occ c)) (f := ccount c) (fun x _ hx => by
    by_contra h
    exact hx (mem_occ.2 (Nat.pos_of_ne_zero h)))
  rw [h]; exact sum_count c

/-- **Fewer occupied nodes than robots: a multiplicity.** -/
theorem multi_of_lt (c : Fin k → Fin n) (h : (occ c).card < k) : ∃ x, 2 ≤ ccount c x := by
  by_contra hc
  push Not at hc
  have : ∑ x ∈ occ c, ccount c x ≤ ∑ x ∈ occ c, 1 :=
    Finset.sum_le_sum fun x _ => by have := hc x; omega
  rw [sum_count_occ] at this
  simp at this
  omega

/-- **Equal numbers on the occupied nodes divide `k`.** -/
theorem dvd_of_equal (c : Fin k → Fin n) (c₀ : ℕ) (h : ∀ x ∈ occ c, ccount c x = c₀) :
    (occ c).card ∣ k := by
  have hs := sum_count_occ c
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul] at hs
  exact Dvd.intro c₀ hs

/-- **Two orders: the smallest batch has at most half the occupied nodes.** -/
theorem half (c : Fin k → Fin n) (x y : Fin n) (hx : x ∈ occ c) (hy : y ∈ occ c)
    (hxy : ccount c x ≠ ccount c y) :
    2 * bsize (ccount c) (tOrder (ccount c)) ≤ (occ c).card := by
  obtain ⟨-, -, hmin⟩ := tOrder_spec (ccount c) ⟨x, mem_occ.1 hx⟩
  have h1 := hmin x (mem_occ.1 hx)
  have h2 := hmin y (mem_occ.1 hy)
  have hsub : (Finset.univ.filter (fun z => ccount c z = ccount c x)) ∪
      (Finset.univ.filter (fun z => ccount c z = ccount c y)) ⊆ occ c := by
    intro z hz
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hz
    rcases hz with ⟨-, hz⟩ | ⟨-, hz⟩
    · exact mem_occ.2 (hz ▸ mem_occ.1 hx)
    · exact mem_occ.2 (hz ▸ mem_occ.1 hy)
  have hdis : Disjoint (Finset.univ.filter (fun z => ccount c z = ccount c x))
      (Finset.univ.filter (fun z => ccount c z = ccount c y)) := by
    rw [Finset.disjoint_filter]
    intro z _ h1 h2; exact hxy (h1.symm.trans h2)
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at this
  unfold bsize at h1 h2 ⊢
  omega

end counting

/-! ## 4. One round -/

section round

variable {axes : GatherAxes} {w : CInstance} (e : CExecution axes w clique)
  (hm : axes.multiplicity = .strong) (hs : axes.scheduler = .fsync)

theorem idx_val (z : Fin w.n) : w.idx z.val = z := Fin.ext (Nat.mod_eq_of_lt z.isLt)

include hm hs in
theorem step_eq (t : ℕ) (j : Fin w.k) : e.pos (t + 1) j = e.frame t j (w.idx (cliqueMove w.n
    (fun z => ccount (e.pos t) (e.frame t j z)))) := by
  have hall : j ∈ e.active t := by
    have := e.sched; rw [hs] at this; rw [this t]; trivial
  rw [e.step_active t j hall]
  simp only [cview, hm, cap]
  rfl

include hm hs in
/-- **Move `m1`**: with no multiplicity every robot steps to an empty node. -/
theorem step_m1 (t : ℕ) (hA : ∀ x, ccount (e.pos t) x ≤ 1) (hE : ∃ x, ccount (e.pos t) x = 0)
    (j : Fin w.k) : ccount (e.pos t) (e.pos (t + 1) j) = 0 := by
  rw [step_eq e hm hs t j]
  set σ := e.frame t j
  have hn : 0 < w.n := by have := w.three_le; omega
  have hA' : ∀ z, ccount (e.pos t) (σ z) ≤ 1 := fun z => hA _
  have hE' : ∃ z, ccount (e.pos t) (σ z) = 0 := by
    obtain ⟨x, hx⟩ := hE; exact ⟨σ.symm x, by simpa using hx⟩
  unfold cliqueMove
  rw [dif_pos hn, if_pos hA', dif_pos hE', idx_val]
  exact Classical.choose_spec hE'

include hm hs in
/-- **Move `m2`**: with a multiplicity every robot ends on a node of `B̃`, and a robot of `B̃`
stays. -/
theorem step_m2 (t : ℕ) (hB : ∃ x, 2 ≤ ccount (e.pos t) x) (j : Fin w.k) :
    ccount (e.pos t) (e.pos (t + 1) j) = tOrder (ccount (e.pos t)) ∧
      (ccount (e.pos t) (e.pos t j) = tOrder (ccount (e.pos t)) → e.pos (t + 1) j = e.pos t j) := by
  set σ := e.frame t j with hσ
  set N := ccount (e.pos t) with hN
  have hn : 0 < w.n := by have := w.three_le; omega
  have hA' : ¬ ∀ z, N (σ z) ≤ 1 := by
    obtain ⟨x, hx⟩ := hB
    intro h; have := h (σ.symm x); simp at this; omega
  have hT : tOrder (fun z => N (σ z)) = tOrder N := tOrder_perm N σ
  have h0 : σ ⟨0, hn⟩ = e.pos t j := e.frame_fix t j
  have hpos : ∃ x, 0 < N x := by obtain ⟨x, hx⟩ := hB; exact ⟨x, by omega⟩
  obtain ⟨-, ⟨z₀, hz₀⟩, -⟩ := tOrder_spec N hpos
  have hex : ∃ z, N (σ z) = tOrder (fun z => N (σ z)) := ⟨σ.symm z₀, by rw [hT]; simpa using hz₀⟩
  rw [step_eq e hm hs t j]
  unfold cliqueMove
  rw [dif_pos hn, if_neg hA']
  by_cases hstay : N (σ ⟨0, hn⟩) = tOrder (fun z => N (σ z))
  · rw [if_pos hstay]
    have : w.idx 0 = ⟨0, hn⟩ := Fin.ext (by simp [CInstance.idx])
    rw [this, h0]
    refine ⟨?_, fun _ => rfl⟩
    rw [← hT, ← h0]; exact hstay
  · rw [if_neg hstay, dif_pos hex, idx_val]
    refine ⟨?_, fun h => absurd (by rw [h0, h, hT]) hstay⟩
    rw [Classical.choose_spec hex, hT]

end round

/-! ## 5. The run -/

section run

variable {axes : GatherAxes} {w : CInstance} (e : CExecution axes w clique)
  (hm : axes.multiplicity = .strong) (hs : axes.scheduler = .fsync)

include hm hs in
/-- **After move `m2` the occupied nodes are the nodes of `B̃`.** -/
theorem occ_next (t : ℕ) (hB : ∃ x, 2 ≤ ccount (e.pos t) x) :
    occ (e.pos (t + 1)) =
      Finset.univ.filter (fun x => ccount (e.pos t) x = tOrder (ccount (e.pos t))) := by
  ext x
  rw [Finset.mem_filter]
  constructor
  · intro hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨Finset.mem_univ _, (step_m2 e hm hs t hB j).1⟩
  · rintro ⟨-, hx⟩
    have hpos : ∃ z, 0 < ccount (e.pos t) z := by obtain ⟨z, hz⟩ := hB; exact ⟨z, by omega⟩
    obtain ⟨h0, -, -⟩ := tOrder_spec _ hpos
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (mem_occ.2 (by rw [hx]; exact h0) : x ∈ occ (e.pos t))
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _,
      by rw [(step_m2 e hm hs t hB j).2 (by rw [hj]; exact hx), hj]⟩

theorem occ_nonempty {n k : ℕ} (c : Fin k → Fin n) (hk : 1 ≤ k) : 1 ≤ (occ c).card :=
  Finset.card_pos.2 ⟨c ⟨0, hk⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩

theorem gathered_of_card {n k : ℕ} (c : Fin k → Fin n) (h : (occ c).card = 1) :
    ∃ x, ∀ j, c j = x := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
  exact ⟨x, fun j => by
    have := Finset.mem_image_of_mem c (Finset.mem_univ j)
    change c j ∈ occ c at this
    rw [hx] at this; simpa using this⟩

include hm hs in
/-- **Gathered stays gathered.** -/
theorem stays (hk : 2 ≤ w.k) (t : ℕ) (x : Fin w.n) (hx : ∀ j, e.pos t j = x) :
    ∀ t', t ≤ t' → ∀ j, e.pos t' j = x := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => exact hx
  | succ t' _ ih =>
    intro j
    have hN : ∀ z, ccount (e.pos t') z = if z = x then w.k else 0 := by
      intro z
      unfold ccount
      split_ifs with h
      · subst h; rw [Finset.filter_true_of_mem (fun j _ => ih j)]; simp
      · rw [Finset.filter_false_of_mem (fun j _ => by rw [ih j]; exact Ne.symm h)]; simp
    have hB : ∃ z, 2 ≤ ccount (e.pos t') z := ⟨x, by rw [hN x, if_pos rfl]; exact hk⟩
    obtain ⟨h0, ⟨z, hz⟩, -⟩ := tOrder_spec (ccount (e.pos t')) ⟨x, by rw [hN x, if_pos rfl]; omega⟩
    have hzx : z = x := by by_contra h; rw [hN z, if_neg h] at hz; omega
    rw [(step_m2 e hm hs t' hB j).2 (by rw [ih j, ← hz, hzx]), ih j]

variable (hcl : Models.solvableStart_complete_fsync_strong w)
  (hinj : Function.Injective w.start)

include hm hs hcl hinj in
/-- **The first round**: the robots end on at most `n − k` nodes. -/
theorem first_round : (occ (e.pos 1)).card ≤ w.n - w.k := by
  obtain ⟨hk2, hkn, -⟩ := hcl
  have h0 : e.pos 0 = w.start := e.start
  have hA : ∀ x, ccount (e.pos 0) x ≤ 1 := by
    intro x
    unfold ccount
    apply Finset.card_le_one.2
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    rw [h0] at ha hb
    exact hinj (ha.2.trans hb.2.symm)
  have hocc0 : (occ (e.pos 0)).card = w.k := by
    unfold occ; rw [h0, Finset.card_image_of_injective _ hinj]; simp
  have hempty : Finset.univ.filter (fun x => ccount (e.pos 0) x = 0) = (occ (e.pos 0))ᶜ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    rw [mem_occ]; omega
  have hE : ∃ x, ccount (e.pos 0) x = 0 := by
    have : (occ (e.pos 0))ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have := Finset.card_compl (occ (e.pos 0))
      rw [h, hocc0] at this; simp at this; omega
    obtain ⟨x, hx⟩ := this
    rw [← hempty, Finset.mem_filter] at hx
    exact ⟨x, hx.2⟩
  have hsub : occ (e.pos 1) ⊆ (occ (e.pos 0))ᶜ := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    rw [← hempty, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, step_m1 e hm hs 0 hA hE j⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_compl, hocc0] at this
  simpa using this

include hm hs hcl hinj in
/-- **Halving**: from round `1` on, the occupied nodes at round `m + 1` number at most
`(n − k) / 2^m`, or one. -/
theorem occ_bound : ∀ m : ℕ, (occ (e.pos (m + 1))).card * 2 ^ m ≤ w.n - w.k ∨
    (occ (e.pos (m + 1))).card = 1 := by
  obtain ⟨hk2, hkn, hpr⟩ := hcl
  have hmk : w.n - w.k < w.k := lt_of_lt_of_le hpr (Nat.minFac_le (by omega))
  intro m
  induction m with
  | zero => left; simpa using first_round e hm hs ⟨hk2, hkn, hpr⟩ hinj
  | succ m ih =>
    set t := m + 1 with htdef
    set S := occ (e.pos t) with hSdef
    have hS1 := occ_nonempty (e.pos t) (by omega)
    have hlt : S.card < w.k := by
      rcases ih with h | h
      · have : S.card ≤ S.card * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      · omega
    have hB := multi_of_lt (e.pos t) hlt
    have hnext := occ_next e hm hs t hB
    have hcard : (occ (e.pos (t + 1))).card = bsize (ccount (e.pos t)) (tOrder (ccount (e.pos t))) := by
      rw [hnext]; rfl
    have hsub : occ (e.pos (t + 1)) ⊆ S := by
      rw [hnext]
      intro x hx
      rw [Finset.mem_filter] at hx
      have hpos : ∃ z, 0 < ccount (e.pos t) z := by obtain ⟨z, hz⟩ := hB; exact ⟨z, by omega⟩
      obtain ⟨h0, -, -⟩ := tOrder_spec _ hpos
      exact mem_occ.2 (by rw [hx.2]; exact h0)
    have hle := Finset.card_le_card hsub
    have hn1 := occ_nonempty (e.pos (t + 1)) (by omega)
    by_cases h1 : S.card = 1
    · right; omega
    · rcases ih with ih | ih
      · left
        -- two different numbers of robots on the occupied nodes
        obtain ⟨x₀, hx₀⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
        have hdiff : ∃ y ∈ S, ccount (e.pos t) y ≠ ccount (e.pos t) x₀ := by
          by_contra hc
          push Not at hc
          have hd : S.card ∣ w.k := dvd_of_equal (e.pos t) _ hc
          have := Nat.minFac_le_of_dvd (by omega : 2 ≤ S.card) hd
          have : S.card ≤ S.card * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
          omega
        obtain ⟨y, hy, hyx⟩ := hdiff
        have h2 := half (e.pos t) y x₀ hy hx₀ hyx
        rw [hcard, pow_succ]
        nlinarith
      · exact absurd ih h1

include hm hs hcl hinj in
/-- **`A_clique` gathers within `log₂ (n − k) + 2` rounds, for good.** -/
theorem gathers_by : ∃ x, ∀ t, Nat.log2 (w.n - w.k) + 2 ≤ t → ∀ j, e.pos t j = x := by
  have hk2 := hcl.1
  set m := Nat.log2 (w.n - w.k) + 1
  have hpow : w.n - w.k < 2 ^ m := Nat.lt_log2_self
  have hone : (occ (e.pos (m + 1))).card = 1 := by
    rcases occ_bound e hm hs hcl hinj m with h | h
    · have := occ_nonempty (e.pos (m + 1)) (by omega)
      have : 2 ^ m ≤ (occ (e.pos (m + 1))).card * 2 ^ m := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact h
  obtain ⟨x, hx⟩ := gathered_of_card _ hone
  exact ⟨x, fun t ht => stays e hm hs hk2 (m + 1) x hx t (by omega)⟩

end run

/-! ## 6. The time and the row -/

theorem fit_le {k : ℕ} {σ : RoundSchedule (Fin k)} {m T : ℕ} (h : EpochsFit σ m T) : m ≤ T := by
  obtain ⟨b, hb0, hb, hbT⟩ := h
  have : ∀ i, i ≤ m → i ≤ b i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih => intro hi; have := (hb i (by omega)).1; have := ih (by omega); omega
  exact le_trans (this m le_rfl) hbT

theorem epochsWithin_le_self {k : ℕ} (σ : RoundSchedule (Fin k)) (T : ℕ) : epochsWithin σ T ≤ T := by
  unfold epochsWithin
  apply csSup_le
  · exact ⟨0, fun _ => 0, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), Nat.zero_le _⟩
  · intro m hm; exact fit_le hm

theorem log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h

/-- **The time of `A_clique` on the class**: at most `log₂ k + 2` epochs, and it solves. -/
theorem clique_time (w : CInstance) (hcl : Models.solvableStart_complete_fsync_strong w)
    (hinj : Function.Injective w.start) :
    cSolves Models.axes_complete_fsync_strong clique w ∧
      cTimeBounded Models.axes_complete_fsync_strong clique w ∧
      cTime Models.axes_complete_fsync_strong clique w ≤ Nat.log2 w.k + 2 := by
  obtain ⟨hk2, hkn, hpr⟩ := hcl
  have hmk : w.n - w.k ≤ w.k := le_of_lt (lt_of_lt_of_le hpr (Nat.minFac_le (by omega)))
  have key : ∀ e : CExecution Models.axes_complete_fsync_strong w clique,
      Gathers e.pos ∧ cEpochTime e ≤ Nat.log2 w.k + 2 := by
    intro e
    obtain ⟨x, hx⟩ := gathers_by e rfl rfl ⟨hk2, hkn, hpr⟩ hinj
    refine ⟨⟨_, x, hx⟩, ?_⟩
    have hg : cGatherRound e.pos ≤ Nat.log2 (w.n - w.k) + 2 := Nat.sInf_le ⟨x, hx⟩
    have := epochsWithin_le_self e.active (cGatherRound e.pos)
    have := log2_mono hmk
    unfold cEpochTime
    omega
  exact ⟨⟨hinj, fun e => (key e).1⟩, ⟨_, key⟩, Nat.sInf_le key⟩

/-- An instance of the class: three nodes, two robots on two of them. -/
def w₀ : CInstance := ⟨3, le_rfl, 2, by norm_num, fun j => ⟨j.val, by omega⟩⟩

theorem w₀_inj : Function.Injective w₀.start := fun a b h => by
  simp only [w₀, Fin.mk.injEq] at h; exact Fin.ext h

theorem w₀_class : Models.solvableStart_complete_fsync_strong w₀ := by
  show 2 ≤ 2 ∧ 2 < 3 ∧ 3 - 2 < Nat.minFac 2
  norm_num

/-- **[Cicerone2021Gathering] Theorems 10, 11, `complete-fsync-strong`**, exactly as generated:
`A_clique` gathers every admitted start of the class in `O(log k)` rounds. -/
theorem obligation_Cicerone2021Gathering_complete_fsync_strong_0 :
    Claims.gathering_oblivious_graphs.obligation_Cicerone2021Gathering_complete_fsync_strong_0
      Models.model_complete_fsync_strong Models.model_complete_fsync_strong_assumptions
      Models.solvableStart_complete_fsync_strong := by
  refine ⟨clique, 0, ⟨w₀, ⟨w₀_inj, trivial⟩, w₀_class⟩, trivial, trivial,
    ⟨⟨2, fun w hw => ?_⟩, fun w hw => (clique_time w hw.2 hw.1.1).2.1⟩,
    fun w hw => (clique_time w hw.2 hw.1.1).1⟩
  have := (clique_time w hw.2 hw.1.1).2.2
  show cTime Models.axes_complete_fsync_strong clique w ≤ 2 * Nat.log2 w.k + 2
  omega

end MobilityMatters.Survey.GatheringObliviousGraphs.CompleteClique
