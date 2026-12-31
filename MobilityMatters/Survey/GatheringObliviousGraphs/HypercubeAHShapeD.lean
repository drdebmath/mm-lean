module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHT1Transport

@[expose] public section

/-!
# Algorithm `A_H`: the facts of classes 2.1 and 3.3 on every `Q_d` (13 Nov 2026, session 4)

**`shapeFactsD : 3 ≤ d → ShapeFacts d`**, by `mem_ahFlips_transport` / `ahNext_frame`: every
move of a set with `b ≤ 3` is a `Q_3` move in some frame, and the shapes `P₂`, `P₃`, the
distance-two pair are carried both ways by the frame (`reflect_P2`, `reflect_P3`,
`preserve_P3`, `preserve_D2`).  The entries into classes 2.1 and 3.3 come from sets with
`b ≤ 3` and at most four nodes (`free_step_subset`), so Task T1 decides them on every `d`.
Hence `gathers_of_P2` holds on every `Q_d`, `d ≥ 3` (`gathers_of_P2_d`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

variable {d k : ℕ}

/-! ## Free coordinates of small sets -/

theorem free_subset_of {S : Finset (W d)} {K : Finset (Fin d)} {c : W d}
    (h : ∀ u ∈ S, ∀ i, i ∉ K → u i = c i) : free S ⊆ K := by
  intro i hi
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨u, hu, v, hv, huv⟩ := hi
  by_contra hiK
  exact huv (by rw [h u hu i hiK, h v hv i hiK])

theorem free_P2 (x : W d) (j : Fin d) : (free ({x, flip x j} : Finset (W d))).card ≤ 1 := by
  have : free ({x, flip x j} : Finset (W d)) ⊆ {j} := by
    apply free_subset_of (c := x)
    intro u hu i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hi
    rcases hu with rfl | rfl
    · rfl
    · exact flip_apply_ne _ hi
  exact (Finset.card_le_card this).trans (by simp)

theorem free_P3 (c : W d) (i i' : Fin d) :
    (free ({c, flip c i, flip c i'} : Finset (W d))).card ≤ 2 := by
  have : free ({c, flip c i, flip c i'} : Finset (W d)) ⊆ {i, i'} := by
    apply free_subset_of (c := c)
    intro u hu k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hk
    rcases hu with rfl | rfl | rfl
    · rfl
    · exact flip_apply_ne _ hk.1
    · exact flip_apply_ne _ hk.2
  exact (Finset.card_le_card this).trans (Finset.card_le_two)

/-- One move changes the free coordinates by at most the coordinate of the move. -/
theorem free_step_subset {S S' : Finset (W d)} {p : W d} {j : Fin d} (_hp : p ∈ S)
    (hS' : S' = insert (flip p j) S ∨ S' = insert (flip p j) (S.erase p)) :
    free S ⊆ insert j (free S') := by
  have hmap : ∀ u ∈ S, ∃ u' ∈ S', ∀ i, i ≠ j → u' i = u i := by
    intro u hu
    by_cases hup : u = p
    · refine ⟨flip p j, by rcases hS' with rfl | rfl <;> simp, fun i hi => ?_⟩
      rw [hup]; exact flip_apply_ne _ hi
    · refine ⟨u, ?_, fun _ _ => rfl⟩
      rcases hS' with rfl | rfl
      · exact Finset.mem_insert_of_mem hu
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hup, hu⟩)
  intro i hi
  rw [Finset.mem_insert]
  by_cases hij : i = j
  · exact Or.inl hij
  right
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  obtain ⟨u, hu, v, hv, huv⟩ := hi
  obtain ⟨u', hu', hu'e⟩ := hmap u hu
  obtain ⟨v', hv', hv'e⟩ := hmap v hv
  exact ⟨u', hu', v', hv', by rw [hu'e i hij, hv'e i hij]; exact huv⟩

theorem card_step_le {S S' : Finset (W d)} {p q : W d}
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p)) (hp : p ∈ S) : S.card ≤ S'.card + 1 := by
  rcases hS' with rfl | rfl
  · exact (Finset.card_le_card (Finset.subset_insert _ _)).trans (Nat.le_succ _)
  · have := Finset.card_le_card (Finset.subset_insert q (S.erase p))
    rw [Finset.card_erase_of_mem hp] at this
    have := Finset.card_pos.2 ⟨p, hp⟩
    omega

theorem ahNext_nonempty (S : Finset (W d)) (p : W d) : (ahNext S p).Nonempty := by
  unfold ahNext
  split_ifs with h
  · exact Finset.singleton_nonempty _
  · exact (Finset.nonempty_iff_ne_empty.2 h).image _

/-! ## Shapes through a frame -/

theorem mem_image_phi_iff (hd : 3 ≤ d) (h : Auto d) {T : Finset (W 3)} {z : W 3} :
    phi hd h z ∈ T.image (phi hd h) ↔ z ∈ T := by
  constructor
  · intro hz
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hz
    rwa [← phi_injective hd h e]
  · exact Finset.mem_image_of_mem _

theorem reflect_P2 (hd : 3 ≤ d) (h : Auto d) {T : Finset (W 3)} {x : W d} {j : Fin d}
    (e : T.image (phi hd h) = {x, flip x j}) : IsP2 T := by
  obtain ⟨x3, -, hx⟩ := mem_image_phi (show x ∈ T.image (phi hd h) by rw [e]; simp)
  obtain ⟨w, -, hw⟩ := mem_image_phi (show flip x j ∈ T.image (phi hd h) by rw [e]; simp)
  rw [hx] at hw
  obtain ⟨t, rfl, rfl⟩ := phi_flip_mem hd h hw
  refine ⟨x3, t, image_phi_pair hd h ?_⟩
  rw [e, hx, phi_flip]

theorem reflect_P3 (hd : 3 ≤ d) (h : Auto d) {T : Finset (W 3)} {c : W d} {i i' : Fin d}
    (hii' : i ≠ i') (e : T.image (phi hd h) = {c, flip c i, flip c i'}) :
    ∃ c3 t1 t2, t1 ≠ t2 ∧ T = {c3, flip c3 t1, flip c3 t2} ∧ phi hd h c3 = c := by
  obtain ⟨c3, -, hc⟩ := mem_image_phi (show c ∈ T.image (phi hd h) by rw [e]; simp)
  obtain ⟨w1, -, hw1⟩ := mem_image_phi (show flip c i ∈ T.image (phi hd h) by rw [e]; simp)
  obtain ⟨w2, -, hw2⟩ := mem_image_phi (show flip c i' ∈ T.image (phi hd h) by rw [e]; simp)
  rw [hc] at hw1 hw2
  obtain ⟨t1, rfl, rfl⟩ := phi_flip_mem hd h hw1
  obtain ⟨t2, rfl, rfl⟩ := phi_flip_mem hd h hw2
  refine ⟨c3, t1, t2, fun e' => hii' (by rw [e']), image_phi_triple hd h ?_, hc.symm⟩
  rw [e, hc, phi_flip, phi_flip]

theorem preserve_P3 (hd : 3 ≤ d) (h : Auto d) {T : Finset (W 3)} (hT : IsP3 T) :
    IsP3 (T.image (phi hd h)) := by
  obtain ⟨c, i, i', hii', rfl⟩ := hT
  refine ⟨phi hd h c, h.perm (eIdx hd i), h.perm (eIdx hd i'),
    fun e => hii' (eIdx_injective hd (h.perm.injective e)), ?_⟩
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, phi_flip, phi_flip]

theorem preserve_D2 (hd : 3 ≤ d) (h : Auto d) {T : Finset (W 3)} (hT : IsD2 T) :
    IsD2 (T.image (phi hd h)) := by
  obtain ⟨u, v, ⟨a, b, hab, rfl⟩, rfl⟩ := hT
  refine ⟨phi hd h u, _, ⟨h.perm (eIdx hd a), h.perm (eIdx hd b),
    fun e => hab (eIdx_injective hd (h.perm.injective e)), rfl⟩, ?_⟩
  rw [Finset.image_insert, Finset.image_singleton, phi_flip, phi_flip]

/-! ## The facts on `Q_d` -/

theorem P2_d (hd : 3 ≤ d) {S : Finset (W d)} {p : W d} {j : Fin d} (h2 : S.card = 2)
    (hp : p ∈ S) (hq : flip p j ∈ S) : ahNext S p = {flip p j} := by
  have hS : S = {p, flip p j} :=
    (Finset.eq_of_subset_of_card_le (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption) (by rw [h2, card_P2])).symm
  have h3 : (free S).card ≤ 3 := by rw [hS]; exact (free_P2 p j).trans (by norm_num)
  have hsub : ∀ q ∈ ahNext S p, q = flip p j := by
    intro q hq'
    obtain ⟨h, T, y, z, hST, rfl, rfl, hz⟩ :=
      ahNext_frame hd (by omega) h3 (by omega) hp hq'
    obtain ⟨w, hw, hwe⟩ := mem_image_phi (hST ▸ hq)
    obtain ⟨t, rfl, rfl⟩ := phi_flip_mem hd h hwe
    have hT2 : T.card = 2 := by
      rw [← h2, hST, Finset.card_image_of_injective _ (phi_injective hd h)]
    have hy : y ∈ T := (mem_image_phi_iff hd h).1 (hST ▸ hp)
    rw [ahNext_P2 hT2 hy hw, Finset.mem_singleton] at hz
    rw [hz, phi_flip]
  obtain ⟨q0, hq0⟩ := ahNext_nonempty S p
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, hsub⟩
  rw [← hsub q0 hq0]; exact hq0

theorem P3_d (hd : 3 ≤ d) {c : W d} {i i' : Fin d} (hii' : i ≠ i') :
    ∀ u ∈ ({c, flip c i, flip c i'} : Finset (W d)),
      ahNext {c, flip c i, flip c i'} u = {c} := by
  intro u hu
  set S : Finset (W d) := {c, flip c i, flip c i'} with hSdef
  have h3 : (free S).card ≤ 3 := (free_P3 c i i').trans (by norm_num)
  have hc3 : S.card = 3 := card_P3 c hii'
  have hsub : ∀ q ∈ ahNext S u, q = c := by
    intro q hq'
    obtain ⟨h, T, y, z, hST, rfl, rfl, hz⟩ :=
      ahNext_frame hd (by omega) h3 (by omega) hu hq'
    obtain ⟨c3, t1, t2, ht, hT, hc⟩ := reflect_P3 hd h hii' hST.symm
    have hy : y ∈ T := (mem_image_phi_iff hd h).1 (hST ▸ hu)
    rw [hT] at hy hz
    rw [P3_next3 ht y hy, Finset.mem_singleton] at hz
    rw [hz, hc]
  obtain ⟨q0, hq0⟩ := ahNext_nonempty S u
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, hsub⟩
  rw [← hsub q0 hq0]; exact hq0

theorem entry_d (hd : 3 ≤ d) {S S' : Finset (W d)} {p q : W d} (hp : p ∈ S)
    (hq : q ∈ ahNext S p) (hS' : S' = insert q S ∨ S' = insert q (S.erase p)) (hne : S' ≠ S) :
    (IsP3 S' → IsD2 S ∧ q ∉ S) ∧ (IsP2 S' → (IsD2 S ∧ q ∉ S) ∨ (IsP3 S ∧ q ∈ S)) := by
  -- the move is a flip, and `S` has at least two nodes
  have hsame : q ≠ p := by
    rintro rfl
    apply hne
    rcases hS' with rfl | rfl
    · exact Finset.insert_eq_of_mem hp
    · exact Finset.insert_erase hp
  obtain ⟨j, -, rfl⟩ : ∃ j ∈ ahFlips S p, q = flip p j := by
    rcases mem_ahNext hq with ⟨_, e⟩ | hh
    · exact absurd e hsame
    · exact hh
  have h1 : ¬ S.card ≤ 1 := fun hc => hsame (by
    have := hq; rw [ahNext_gathered hc, Finset.mem_singleton] at this; exact this)
  -- the work, for a target `S'` with `b ≤ 2` and at most three nodes
  have core : (free S').card ≤ 2 → S'.card ≤ 3 →
      ∃ (h : Auto d) (T T' : Finset (W 3)) (z : W 3), S = T.image (phi hd h) ∧
        S' = T'.image (phi hd h) ∧ flip p j = phi hd h z ∧
        ((IsP3 T' → IsD2 T ∧ z ∉ T) ∧ (IsP2 T' → (IsD2 T ∧ z ∉ T) ∨ (IsP3 T ∧ z ∈ T))) := by
    intro hf hc
    have h3 : (free S).card ≤ 3 := by
      have := Finset.card_le_card (free_step_subset hp hS')
      have := Finset.card_insert_le j (free S')
      omega
    have h8 : S.card ≠ 8 := by have := card_step_le hS' hp; omega
    obtain ⟨h, T, y, z, hST, hpy, hqz, hz⟩ := ahNext_frame hd h1 h3 h8 hp hq
    have hy : y ∈ T := (mem_image_phi_iff hd h).1 (by rw [← hpy, ← hST]; exact hp)
    have hinj := phi_injective hd h
    obtain ⟨T', hT', hS'T'⟩ : ∃ T', (T' = insert z T ∨ T' = insert z (T.erase y)) ∧
        S' = T'.image (phi hd h) := by
      rcases hS' with rfl | rfl
      · refine ⟨insert z T, Or.inl rfl, ?_⟩
        rw [Finset.image_insert, ← hST, hqz]
      · refine ⟨insert z (T.erase y), Or.inr rfl, ?_⟩
        rw [Finset.image_insert, Finset.image_erase hinj, ← hST, hqz, hpy]
    have hne' : T' ≠ T := fun e => hne (by rw [hS'T', e, hST])
    exact ⟨h, T, T', z, hST, hS'T', hqz, entry3 hy hz hT' hne'⟩
  refine ⟨fun h3' => ?_, fun h2' => ?_⟩
  · obtain ⟨c, i, i', hii', hc⟩ := h3'
    obtain ⟨h, T, T', z, hST, hS'T', hqz, E3, -⟩ := core
      (by rw [hc]; exact free_P3 c i i') (by rw [hc, card_P3 c hii'])
    obtain ⟨hD, hzT⟩ := E3 (by
      obtain ⟨c3, t1, t2, ht, hT, -⟩ := reflect_P3 hd h hii' (hS'T' ▸ hc)
      exact ⟨c3, t1, t2, ht, hT⟩)
    refine ⟨hST ▸ preserve_D2 hd h hD, ?_⟩
    rw [hST, hqz, mem_image_phi_iff]; exact hzT
  · obtain ⟨x, j', hx⟩ := h2'
    obtain ⟨h, T, T', z, hST, hS'T', hqz, -, E2⟩ := core
      (by rw [hx]; exact (free_P2 x j').trans (by norm_num)) (by rw [hx, card_P2]; norm_num)
    rcases E2 (reflect_P2 hd h (hS'T' ▸ hx)) with ⟨hD, hzT⟩ | ⟨hP3, hzT⟩
    · refine Or.inl ⟨hST ▸ preserve_D2 hd h hD, ?_⟩
      rw [hST, hqz, mem_image_phi_iff]; exact hzT
    · refine Or.inr ⟨hST ▸ preserve_P3 hd h hP3, ?_⟩
      rw [hST, hqz, mem_image_phi_iff]; exact hzT

/-- **The facts of classes 2.1 and 3.3 hold on every `Q_d`, `d ≥ 3`.** -/
theorem shapeFactsD (hd : 3 ≤ d) : ShapeFacts d where
  P2 := fun h2 hp hq => P2_d hd h2 hp hq
  P3 := fun hii' => P3_d hd hii'
  entry := fun hp hq hS' hne => entry_d hd hp hq hS' hne

/-- **Class 2.1 gathers within `k` rounds on every `Q_d`, `d ≥ 3`.** -/
theorem gathers_of_P2_d (hd : 3 ≤ d) {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk))
    (h0 : ¬ IsP2 (occ (pos 0))) (h0' : ¬ IsP3 (occ (pos 0))) {t : ℕ}
    (ht : IsP2 (occ (pos t))) : ∃ T, T ≤ t + k ∧ ∃ x, ∀ r, pos T r = x :=
  gathers_of_P2 (shapeFactsD hd) h h0 h0' ht

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
