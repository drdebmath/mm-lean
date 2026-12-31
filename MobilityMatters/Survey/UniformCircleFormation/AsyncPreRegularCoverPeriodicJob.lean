module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverEqui
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleOccupiedSectorCount
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the moving class of a Periodic cautious job

Source: [Flocchini2017Uniform] (arXiv version), Thm 5.2.29 proof p. 52, Obs. 5.2.25 p. 50, Obs. 5.2.27 p. 51, Remark 4.2.2, Obs. 4.1.19. Subtask of #1120 (#1110, Thm 5.2.29).

For a Periodic set (`ucfClass = 3`) the moving set of the selected cautious job is one analogy class (of `S` for Move All to SEC via `selectC`/`pickClass`, of the footprints for `stdWalker`) or empty, so its size is `0`, `n/k` or `2n/k` with `k = period S`.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.29 proof (class sizes n/k, 2n/k) | `periodic_job_cases` | PROVED |

Helpers `pjc_*`: the moving set is empty or an analogy class (`pjc_select`, `pjc_walker`);
`cwNext` permutes the strong classes, so they all have the same size and
`|S| = period S * |strong class|` (`pjc_sc_card`, `pjc_card_mul`); an analogy class is one or
two strong classes (`pjc_analogy_card`); for six points and period 3 a two-point class is
`{x, cwSeq x 3}`, whose clockwise angle is `π` (`pjc_opposite`). Axioms: propext,
Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## The moving set is empty or one analogy class -/

/-- If `cautiousJob stdWalker stdFinish S = some (dir, M)`, then `S` is not a half-disk and the moving set `M` is either `selectC S` (the `all` branch) or `stdWalker S` (the `waiting` branch). The half-disk case returns `none`, so it cannot occur for a successful cautious job. -/
theorem pjc_job {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    ¬ IsHalfDisk S ∧ (M = selectC S ∨ M = stdWalker S) := by
  unfold cautiousJob at h
  dsimp only at h
  split_ifs at h <;> simp_all

/-- `pickClass S Q` is either empty, when no analogy class of `S` satisfies `Q`, or the analogy class `analogyClass S z` of some `z ∈ S`. -/
theorem pjc_pick (S : Finset P) (Q : Finset P → Prop) :
    pickClass S Q = ∅ ∨ ∃ z ∈ S, pickClass S Q = analogyClass S z := by
  unfold pickClass
  split_ifs with h
  · right
    obtain ⟨z, hz, hzm⟩ := Finset.mem_image.1 (Finset.min'_mem _ (h.image (mu S)))
    refine ⟨z, (Finset.mem_filter.1 hz).1, ?_⟩
    ext y
    rw [← hzm]
    simp only [analogyClass, Finset.mem_filter]
  · left; rfl

/-- `walkersOnSEC A` is either empty or the analogy class `analogyClass A z` of some `z ∈ A`. This follows from `pjc_pick`, since each non-empty branch of `walkersOnSEC` is a call to `pickClass`. -/
theorem pjc_walkers (A : Finset P) :
    walkersOnSEC A = ∅ ∨ ∃ z ∈ A, walkersOnSEC A = analogyClass A z := by
  unfold walkersOnSEC
  split_ifs
  · left; rfl
  all_goals exact pjc_pick _ _

/-- For a Periodic set, i.e. `ucfClass S = 3`, `selectC S` is either empty or the analogy class `analogyClass S z` of some `z ∈ S`. The hypothesis excludes the biangular and double-biangular cases, so `selectC` falls through to its `pickClass` branch. -/
theorem pjc_select {S : Finset P} (h3 : ucfClass S = 3) :
    selectC S = ∅ ∨ ∃ z ∈ S, selectC S = analogyClass S z := by
  have hB : ¬ IsBiangular S := by intro h; unfold ucfClass at h3; split_ifs at h3; simp_all
  have hD : ¬ IsDoubleBiangular S := by
    intro h; unfold ucfClass at h3; split_ifs at h3; simp_all
  unfold selectC
  simp only [ite_eq_right hB, ite_eq_right hD]
  exact pjc_pick _ _

/-- If `S` is nonempty, not co-radial, and `center S ∉ S`, then `stdWalker S` is either empty or the analogy class `analogyClass S z` of some `z ∈ S`. The proof transfers the corresponding statement for `walkersOnSEC` on `footSet S` back along `foot S`. -/
theorem pjc_walker {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S) (hc : center S ∉ S) :
    stdWalker S = ∅ ∨ ∃ z ∈ S, stdWalker S = analogyClass S z := by
  set c := center S
  set R := radius S
  obtain ⟨hcT, hRT⟩ := eqc_foot_sed hS hc
  have hRpos : 0 < R := pcd_radius_pos hS hc
  have hne : ∀ x ∈ S, x ≠ c := fun x hx h => hc (h ▸ hx)
  have hray : ∀ x ∈ S, ∃ k : ℝ, 0 < k ∧ foot S x - c = k • (x - c) := by
    intro x hx
    exact ⟨R / dist x c, div_pos hRpos (dist_pos.2 (hne x hx)), by
      unfold foot; rw [add_sub_cancel_left]⟩
  have hinj : Set.InjOn (foot S) S := by
    intro x hx y hy hxy
    by_contra hne'
    obtain ⟨k, hk, hkx⟩ := hray x hx
    obtain ⟨l, hl, hly⟩ := hray y hy
    have hkl : k • (x - c) = l • (y - c) := by rw [← hkx, ← hly, hxy]
    have e : x - c = (l / k) • (y - c) := by
      calc x - c = k⁻¹ • (k • (x - c)) := by rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
        _ = (l / k) • (y - c) := by rw [hkl, smul_smul, div_eq_inv_mul]
    exact hC ⟨x, hx, y, hy, hne', by
      rw [e]; exact SameRay.sameRay_pos_smul_left _ (div_pos hl hk)⟩
  have hCT : ¬ IsCoRadial (footSet S) := by
    rintro ⟨x', hx', y', hy', hne'', hsr⟩
    rw [hcT] at hsr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    have hn : ‖foot S x - c‖ = ‖foot S y - c‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, eqc_foot_dist (hne x hx) hRpos.le,
        eqc_foot_dist (hne y hy) hRpos.le]
    exact hne'' (sub_left_inj.1 (hsr.eq_of_norm_eq hn))
  have halpha : ∀ x ∈ S, alphaSeq (footSet S) (foot S x) = alphaSeq S x := fun x hx =>
    pcd_alpha rfl hinj hcT hCT hray hx
  have hmu : ∀ x ∈ S, mu (footSet S) (foot S x) = mu S x := fun x hx => by
    unfold mu betaSeq; rw [halpha x hx]
  show S.filter (fun x => foot S x ∈ walkersOnSEC (footSet S)) = ∅ ∨
    ∃ z ∈ S, S.filter (fun x => foot S x ∈ walkersOnSEC (footSet S)) = analogyClass S z
  rcases pjc_walkers (footSet S) with h | ⟨f, hf, h⟩
  · left
    rw [h]
    simp
  · right
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hf
    refine ⟨z, hz, ?_⟩
    rw [h]
    ext y
    simp only [analogyClass, Finset.mem_filter]
    constructor
    · rintro ⟨hy, -, hyz⟩
      exact ⟨hy, by rw [← hmu y hy, ← hmu z hz]; exact hyz⟩
    · rintro ⟨hy, hyz⟩
      exact ⟨hy, Finset.mem_image_of_mem _ hy, by rw [hmu y hy, hmu z hz]; exact hyz⟩

/-! ## Strong classes all have the same size -/

/-- For a non-co-radial set `S`, the clockwise successor `cwNext S` is injective on the members of `S`: if `y, z ∈ S` and `cwNext S y = cwNext S z`, then `y = z`. -/
theorem pjc_next_inj {S : Finset P} (hC : ¬ IsCoRadial S) {y z : P} (hy : y ∈ S) (hz : z ∈ S)
    (h : cwNext S y = cwNext S z) : y = z := by
  obtain ⟨j, hj, rfl⟩ := osc_seq_surj hC hy hz
  have hn : 0 < S.card := Finset.card_pos.2 ⟨y, hy⟩
  have e : cwSeq S y (1 % S.card) = cwSeq S y ((j + 1) % S.card) := by
    rw [osc_seq_mod hC hy, osc_seq_mod hC hy, fc_seq_succ S y j]
    exact h
  have hm := osc_seq_inj hC hy (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) e
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rfl
  · exfalso
    rw [Nat.mod_eq_of_lt (by omega : 1 < S.card)] at hm
    rcases Nat.lt_or_ge (j + 1) S.card with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at hm; omega
    · rw [show j + 1 = S.card by omega, Nat.mod_self] at hm; omega

/-- For a non-co-radial set `S` and `y ∈ S`, the strong class of `y` has no more points than the strong class of its clockwise successor: `(strongClass S y).card ≤ (strongClass S (cwNext S y)).card`. -/
theorem pjc_sc_le {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) :
    (strongClass S y).card ≤ (strongClass S (cwNext S y)).card := by
  apply Finset.card_le_card_of_injOn (cwNext S)
  · intro z hz
    obtain ⟨hzS, hzy⟩ := Finset.mem_filter.1 hz
    refine Finset.mem_filter.2 ⟨fc_next_mem hzS, ?_⟩
    change alphaSeq S (cwSeq S z 1) = alphaSeq S (cwSeq S y 1)
    rw [osc_alpha_rot hC hzS, osc_alpha_rot hC hy, hzy]
  · intro a ha b hb h
    exact pjc_next_inj hC (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 h

/-- For a non-co-radial set `S`, `y ∈ S` and any `j : ℕ`, `(strongClass S y).card ≤ (strongClass S (cwSeq S y j)).card`, by iterating `pjc_sc_le` along the clockwise sequence. -/
theorem pjc_sc_le_seq {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) (j : ℕ) :
    (strongClass S y).card ≤ (strongClass S (cwSeq S y j)).card := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [fc_seq_succ]; exact ih.trans (pjc_sc_le hC (fc_seq_mem hy j))

/-- For a non-co-radial set `S`, all strong classes have the same cardinality: for `x, z ∈ S`, `(strongClass S z).card = (strongClass S x).card`. -/
theorem pjc_sc_card {S : Finset P} (hC : ¬ IsCoRadial S) {x z : P} (hx : x ∈ S) (hz : z ∈ S) :
    (strongClass S z).card = (strongClass S x).card := by
  obtain ⟨i, hi, rfl⟩ := osc_seq_surj hC hx hz
  apply le_antisymm
  · have h := pjc_sc_le_seq hC (fc_seq_mem hx i) (S.card - i)
    rwa [osc_seq_add, show i + (S.card - i) = S.card by omega, fc_seq_card hC hx] at h
  · exact pjc_sc_le_seq hC hx i

/-- `|S| = k · |strong class|` with `k = period S`. -/
theorem pjc_card_mul {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) :
    S.card = period S * (strongClass S x).card := by
  rw [Finset.card_eq_sum_card_image (alphaSeq S) S]
  unfold period
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro L hL
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hL
  rw [← pjc_sc_card hC hx hz]
  rfl

/-- An analogy class is one strong class or two disjoint ones. -/
theorem pjc_analogy_card {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) :
    (analogyClass S x).card = (strongClass S x).card ∨
      (analogyClass S x).card = 2 * (strongClass S x).card := by
  have hsplit : analogyClass S x = strongClass S x ∪
      S.filter (fun y => alphaSeq S y = (alphaSeq S x).reverse) := by
    ext y
    simp only [analogyClass, strongClass, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hy, h⟩
      rcases osc_alpha_cases h.symm with h' | h'
      · exact Or.inl ⟨hy, h'⟩
      · exact Or.inr ⟨hy, h'⟩
    · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
      · exact ⟨hy, by unfold mu betaSeq; rw [h]⟩
      · exact ⟨hy, by unfold mu betaSeq; rw [h, List.reverse_reverse, min_comm]⟩
  by_cases hz : ∃ z ∈ S, alphaSeq S z = (alphaSeq S x).reverse
  · obtain ⟨z, hz, hzx⟩ := hz
    have e : S.filter (fun y => alphaSeq S y = (alphaSeq S x).reverse) = strongClass S z := by
      ext y; simp only [strongClass, Finset.mem_filter, hzx]
    rw [hsplit, e]
    by_cases hxz : alphaSeq S z = alphaSeq S x
    · left
      have : strongClass S z = strongClass S x := by
        ext y; simp only [strongClass, Finset.mem_filter, hxz]
      rw [this, Finset.union_self]
    · right
      have hdisj : Disjoint (strongClass S x) (strongClass S z) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [strongClass, Finset.mem_filter] at hy1 hy2
        exact hxz (hy2.2.symm.trans hy1.2)
      rw [Finset.card_union_of_disjoint hdisj, pjc_sc_card hC hx hz, two_mul]
  · left
    rw [hsplit, Finset.filter_false_of_mem (fun y hy h => hz ⟨y, hy, h⟩), Finset.union_empty]

/-! ## Six points, period 3: a two-point class lies on a diameter -/

/-- Let `S` be non-co-radial, not a half-disk, with `center S ∉ S` and `S.card = 6`, and let `z ∈ S` have a strong class and an analogy class of cardinality `2` each. Then any two distinct points `x, y` of `analogyClass S z` have `center S` on the segment between them: `center S ∈ segment ℝ x y`. -/
theorem pjc_opposite {S : Finset P} (hC : ¬ IsCoRadial S) (hH : ¬ IsHalfDisk S)
    (hc : center S ∉ S) (h6 : S.card = 6) {z : P} (hz : z ∈ S)
    (hsc : (strongClass S z).card = 2) (hac : (analogyClass S z).card = 2) :
    ∀ x ∈ analogyClass S z, ∀ y ∈ analogyClass S z, x ≠ y → center S ∈ segment ℝ x y := by
  intro x hx y hy hxy
  have hxS : x ∈ S := (Finset.mem_filter.1 hx).1
  have hyS : y ∈ S := (Finset.mem_filter.1 hy).1
  have hscx : (strongClass S x).card = 2 := by rw [pjc_sc_card hC hz hxS, hsc]
  have hsub : strongClass S x ⊆ analogyClass S z := by
    rw [← fc_analogy_uniq S z x hx]
    intro w hw
    obtain ⟨hwS, hwα⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_filter.2 ⟨hwS, by unfold mu betaSeq; rw [hwα]⟩
  have heq : strongClass S x = analogyClass S z :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hac, hscx])
  have hysc : y ∈ strongClass S x := by rw [heq]; exact hy
  obtain ⟨i, hi, rfl⟩ := osc_seq_surj hC hxS hyS
  have hi0 : i ≠ 0 := by rintro rfl; exact hxy rfl
  have hmem : ∀ m, alphaSeq S (cwSeq S x m) = alphaSeq S x → cwSeq S x m ∈ strongClass S x :=
    fun m h => Finset.mem_filter.2 ⟨fc_seq_mem hxS m, h⟩
  have hrot : (alphaSeq S x).rotate i = alphaSeq S x := by
    rw [← osc_alpha_rot hC hxS]; exact (Finset.mem_filter.1 hysc).2
  have hd : ∀ a b, a < 6 → b < 6 → a ≠ b → cwSeq S x a ≠ cwSeq S x b :=
    fun a b ha hb hab h => hab (osc_seq_inj hC hxS (by omega) (by omega) h)
  have hi3 : i = 3 := by
    by_contra hne3
    have h2i : alphaSeq S (cwSeq S x (2 * i % 6)) = alphaSeq S x := by
      rw [← h6, osc_seq_mod hC hxS, osc_alpha_rot hC hxS, two_mul, ← List.rotate_rotate, hrot,
        hrot]
    have hsub3 : ({cwSeq S x 0, cwSeq S x i, cwSeq S x (2 * i % 6)} : Finset P) ⊆
        strongClass S x := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hmem 0 rfl
      · exact hysc
      · exact hmem _ h2i
    have h3 : ({cwSeq S x 0, cwSeq S x i, cwSeq S x (2 * i % 6)} : Finset P).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨_, _, _, hd _ _ (by omega) (by omega) (by omega),
        hd _ _ (by omega) (by omega) (by omega), hd _ _ (by omega) (by omega) (by omega), rfl⟩
    have := Finset.card_le_card hsub3
    omega
  subst hi3
  have hα3 : alphaSeq S (cwSeq S x 3) = alphaSeq S x := (Finset.mem_filter.1 hysc).2
  have hnc : ∀ w ∈ S, w ≠ center S := fun w hw h => hc (h ▸ hw)
  have hth : ∀ j, j < 6 → theta S (cwSeq S x (3 + j)) (cwSeq S x (3 + (j + 1))) =
      theta S (cwSeq S x j) (cwSeq S x (j + 1)) := by
    intro j hj
    have hα3' := hα3
    unfold alphaSeq at hα3'
    have h := congrFun (List.ofFn_inj.1 hα3') ⟨j, by omega⟩
    simpa only [osc_seq_add, Fin.val_mk] using h
  have hgap : ∀ j, cw (center S) (cwSeq S x j) (cwSeq S x (j + 1)) < Real.pi := by
    intro j
    rw [fc_seq_succ]
    have hm := fc_seq_mem hxS j
    exact mlg_gap_lt_pi hC hH hm
      (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hm]; omega))
  have htg : ∀ j, theta S (cwSeq S x j) (cwSeq S x (j + 1)) =
      cw (center S) (cwSeq S x j) (cwSeq S x (j + 1)) := fun j =>
    mlg_theta_eq_cw S (hnc _ (fc_seq_mem hxS j)) (hnc _ (fc_seq_mem hxS (j + 1))) (hgap j).le
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun j => cw (center S) (cwSeq S x j) (cwSeq S x (j + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, D = fun j => cw (center S) x (cwSeq S x j) := ⟨_, rfl⟩
  have hgg : ∀ j, j < 3 → g (3 + j) = g j := by
    intro j hj
    have h := hth j (by omega)
    rw [htg j, show 3 + (j + 1) = 3 + j + 1 by ring, htg (3 + j)] at h
    rw [hg]; exact h
  have hstep : ∀ j, j + 1 < 6 → D (j + 1) = D j + g j := by
    intro j hj
    have h1 := osc_seq_lt hC hxS (lt_add_one j) (by omega : j + 1 < S.card)
    have hm1 := fc_cw_mem (center S) x (cwSeq S x (j + 1))
    have hm0 := fc_cw_mem (center S) x (cwSeq S x j)
    have h := fc_cw_trans (center S) x (cwSeq S x j) (cwSeq S x (j + 1))
    rw [fc_tm_nonneg (by linarith) (by linarith)] at h
    rw [hD, hg]; dsimp only; linarith
  have h0 : D 0 = 0 := by rw [hD]; exact fc_cw_self _ _
  have h5 : g 5 = 2 * Real.pi - D 5 := by
    have hpos := osc_seq_lt hC hxS (by norm_num : 0 < 5) (by omega : 5 < S.card)
    have hx0 : cw (center S) x (cwSeq S x 0) = 0 := fc_cw_self _ _
    have hm5 := fc_cw_mem (center S) x (cwSeq S x 5)
    have h6x : cwSeq S x 6 = x := by rw [← h6]; exact fc_seq_card hC hxS
    have h := fc_cw_trans (center S) x (cwSeq S x 5) x
    rw [fc_cw_self, fc_tm_neg (by linarith) (by linarith)] at h
    rw [hg, hD]; dsimp only
    rw [show 5 + 1 = 6 by rfl, h6x, h]; ring
  have s0 := hstep 0 (by norm_num)
  have s1 := hstep 1 (by norm_num)
  have s2 := hstep 2 (by norm_num)
  have s3 := hstep 3 (by norm_num)
  have s4 := hstep 4 (by norm_num)
  have e0 := hgg 0 (by norm_num)
  have e1 := hgg 1 (by norm_num)
  have e2 := hgg 2 (by norm_num)
  norm_num at s0 s1 s2 s3 s4 e0 e1 e2
  have hD3 : D 3 = Real.pi := by linarith
  have hθ : theta S x (cwSeq S x 3) = Real.pi := by
    have h := htg 0
    have hle : cw (center S) x (cwSeq S x 3) ≤ Real.pi := by
      have : D 3 = cw (center S) x (cwSeq S x 3) := by rw [hD]
      linarith
    rw [mlg_theta_eq_cw S (hnc _ hxS) (hnc _ (fc_seq_mem hxS 3)) hle]
    have : D 3 = cw (center S) x (cwSeq S x 3) := by rw [hD]
    linarith
  exact (EuclideanGeometry.angle_eq_pi_iff_sbtw.1 hθ).wbtw.mem_segment

/-! ## The theorem -/

/-- For a set `S` with `5 < S.card` that is non-co-radial and Periodic (`ucfClass S = 3`), and a successful cautious job `cautiousJob stdWalker stdFinish S = some (dir, M)`, one of three cases holds: either `2 * M.card < S.card` and (`7 ≤ S.card` or `M.card ≤ 1` or `center S` lies on the segment between any two distinct points of `M`); or `period S = 3` and `3 * M.card = 2 * S.card`; or `period S = 4` and `2 * M.card = S.card`. -/
theorem periodic_job_cases {S M : Finset P} {dir : Bool} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3)
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    (2 * M.card < S.card ∧ (7 ≤ S.card ∨ M.card ≤ 1 ∨
        ∀ x ∈ M, ∀ y ∈ M, x ≠ y → center S ∈ segment ℝ x y)) ∨
      (period S = 3 ∧ 3 * M.card = 2 * S.card) ∨ (period S = 4 ∧ 2 * M.card = S.card) := by
  obtain ⟨hH, hM⟩ := pjc_job hjob
  have hc : center S ∉ S := (pcd_job hjob).1
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  have hP : IsPeriodic S := by
    unfold ucfClass at h3
    split_ifs at h3 <;> first | assumption | omega
  obtain ⟨hk1, hk2⟩ := hP
  have hMc : M = ∅ ∨ ∃ z ∈ S, M = analogyClass S z := by
    rcases hM with rfl | rfl
    · exact pjc_select h3
    · exact pjc_walker hS hC hc
  rcases hMc with rfl | ⟨z, hz, rfl⟩
  · left
    simp only [Finset.card_empty]
    exact ⟨by omega, Or.inr (Or.inl (Nat.zero_le 1))⟩
  · have hmul := pjc_card_mul hC hz
    have hcard := pjc_analogy_card hC hz
    generalize hsdef : (strongClass S z).card = s at hmul hcard
    generalize hk : period S = k at hmul hk1 hk2 ⊢
    have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, mul_zero] at hmul; omega
      · exact h
    rcases hcard with hm | hm <;> rw [hm]
    · left
      refine ⟨by nlinarith, ?_⟩
      by_cases h7 : 7 ≤ S.card
      · exact Or.inl h7
      · right; right
        have h6 : S.card = 6 := by omega
        have hs2 : s = 2 := by
          rw [h6] at hmul hk2
          interval_cases k <;> omega
        exact pjc_opposite hC hH hc h6 hz (hsdef.trans hs2) (hm.trans hs2)
    · by_cases hk4 : k ≤ 4
      · right
        interval_cases k
        · exact Or.inl ⟨rfl, by omega⟩
        · exact Or.inr ⟨rfl, by omega⟩
      · left
        have hk5 : 4 < k := by omega
        refine ⟨by nlinarith, Or.inl ?_⟩
        by_contra h7
        have h6 : S.card = 6 := by omega
        rw [h6] at hmul hk2
        interval_cases k; omega

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
