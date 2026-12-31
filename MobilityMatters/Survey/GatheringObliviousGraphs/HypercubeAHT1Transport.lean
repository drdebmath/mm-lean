module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHQ3Bound

@[expose] public section

/-!
# Algorithm `A_H`: Task T1 on `Q_d` is Task T1 on a sub-cube `Q_3` (13 Nov 2026, session 4)

For `d ≥ 3` and an occupied set `S` with `b ≤ 3` (`2 ≤ |S|`, `|S| ≠ 8`), the moves of `A_H` on
`Q_d` are exactly the moves of `A_H` on `Q_3` inside the 3-dimensional sub-cubes that contain `S`
(the Lean form of `search/hypercube-ah/transport.py`).  A sub-cube is written as the image of
`Q_3` under `phi h = act h ∘ emb` for an automorphism `h` of `Q_d` (a *frame* of `S`).

* `eIdx hd t`: the coordinate `t < 3` of `Q_d`; `emb_flip`, `emb_injective`;
* `ext3 g`: an automorphism of `Q_3` extended to `Q_d` (identity off the first three
  coordinates), `act_ext3_emb`;
* **`mem_ahFlips_transport`**: `j ∈ ahFlips S p` iff, for some frame `h` with
  `S = h (emb T)`, `p = h (emb y)`, `j = h.perm (eIdx t)`, the move `t ∈ ahFlips T y` on `Q_3`;
* `exists_frame3`: every `S` with `b ≤ 3` has a frame;
* `ahNext_frame`: every destination on `Q_d` is a `Q_3` destination in some frame;
* `phi_flip_mem`: a neighbour of `phi h y` inside the sub-cube is `phi h (flip y t)`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

variable {d : ℕ}

/-! ## `Q_3` inside `Q_d` -/

/-- The coordinate `t < 3` of `Q_d`. -/
def eIdx (hd : 3 ≤ d) (t : Fin 3) : Fin d := ⟨t.val, by omega⟩

theorem eIdx_injective (hd : 3 ≤ d) : Function.Injective (eIdx hd) := fun _ _ h =>
  Fin.ext (Fin.mk.inj_iff.1 h)

/-- `eIdx` as an embedding. -/
def eIdxEmb (hd : 3 ≤ d) : Fin 3 ↪ Fin d := ⟨eIdx hd, eIdx_injective hd⟩

theorem emb_eIdx (hd : 3 ≤ d) (x : W 3) (t : Fin 3) : (emb x : W d) (eIdx hd t) = x t := by
  simp [emb, eIdx, t.isLt]

theorem emb_ge {x : W 3} {i : Fin d} (hi : ¬ i.val < 3) : (emb x : W d) i = false := by
  simp [emb, hi]

theorem mem_range_eIdx (hd : 3 ≤ d) {i : Fin d} (hi : i.val < 3) : i = eIdx hd ⟨i.val, hi⟩ := rfl

theorem emb_injective (hd : 3 ≤ d) : Function.Injective (emb : W 3 → W d) := fun x y h => by
  funext t
  have := congrFun h (eIdx hd t)
  rwa [emb_eIdx, emb_eIdx] at this

theorem emb3 (x : W 3) : (emb x : W 3) = x := by
  funext i; simp [emb, i.isLt]

theorem emb_flip (hd : 3 ≤ d) (y : W 3) (t : Fin 3) :
    (emb (flip y t) : W d) = flip (emb y) (eIdx hd t) := by
  funext i
  by_cases hi : i.val < 3
  · rw [mem_range_eIdx hd hi, emb_eIdx]
    by_cases ht : (⟨i.val, hi⟩ : Fin 3) = t
    · rw [ht, flip_apply_self, flip_apply_self, emb_eIdx]
    · rw [flip_apply_ne _ ht, flip_apply_ne _ (fun e => ht (eIdx_injective hd e)), emb_eIdx]
  · have hne : i ≠ eIdx hd t := fun e => hi (by rw [e]; exact t.isLt)
    rw [emb_ge hi, flip_apply_ne _ hne, emb_ge hi]

/-- The embedding of `Q_3` as the sub-cube of the frame `h`. -/
def phi (_hd : 3 ≤ d) (h : Auto d) (y : W 3) : W d := act h (emb y)

theorem phi_injective (hd : 3 ≤ d) (h : Auto d) : Function.Injective (phi hd h) :=
  fun _ _ e => emb_injective hd (act_injective h e)

theorem phi_flip (hd : 3 ≤ d) (h : Auto d) (y : W 3) (t : Fin 3) :
    phi hd h (flip y t) = flip (phi hd h y) (h.perm (eIdx hd t)) := by
  unfold phi; rw [emb_flip hd, act_flip]

/-- **A neighbour inside the sub-cube**: if `flip (phi h y) i = phi h w`, then `i` is a
coordinate of the sub-cube and `w = flip y t`. -/
theorem phi_flip_mem (hd : 3 ≤ d) (h : Auto d) {y w : W 3} {i : Fin d}
    (e : flip (phi hd h y) i = phi hd h w) : ∃ t, i = h.perm (eIdx hd t) ∧ w = flip y t := by
  unfold phi at e
  have e' := congrArg (act h⁻¹) e
  rw [act_flip, act_inv_act, act_inv_act] at e'
  set i' := h⁻¹.perm i with hi'
  by_cases hi : i'.val < 3
  · refine ⟨⟨i'.val, hi⟩, ?_, ?_⟩
    · rw [← mem_range_eIdx hd hi, hi']; simp
    · apply emb_injective hd
      rw [emb_flip hd, ← mem_range_eIdx hd hi, e']
  · exfalso
    have := congrFun e' i'
    rw [flip_apply_self, emb_ge hi, emb_ge hi] at this
    exact Bool.noConfusion this

theorem image_phi_pair (hd : 3 ≤ d) (h : Auto d) {T : Finset (W 3)} {a b : W 3}
    (e : T.image (phi hd h) = {phi hd h a, phi hd h b}) : T = {a, b} := by
  apply Finset.image_injective (phi_injective hd h)
  rw [e, Finset.image_insert, Finset.image_singleton]

theorem image_phi_triple (hd : 3 ≤ d) (h : Auto d) {T : Finset (W 3)} {a b c : W 3}
    (e : T.image (phi hd h) = {phi hd h a, phi hd h b, phi hd h c}) : T = {a, b, c} := by
  apply Finset.image_injective (phi_injective hd h)
  rw [e, Finset.image_insert, Finset.image_insert, Finset.image_singleton]

theorem actSet_image_emb (hd : 3 ≤ d) (h : Auto d) (T : Finset (W 3)) :
    actSet h (T.image emb) = T.image (phi hd h) := by
  unfold actSet phi; rw [Finset.image_image]; rfl

/-! ## Automorphisms of `Q_3` extended to `Q_d` -/

/-- An automorphism of `Q_3`, extended to `Q_d` by the identity off the first three coordinates. -/
noncomputable def ext3 (hd : 3 ≤ d) (g : Auto 3) : Auto d :=
  ⟨g.perm.viaEmbedding (eIdxEmb hd), emb g.mask⟩

theorem ext3_perm_eIdx (hd : 3 ≤ d) (g : Auto 3) (t : Fin 3) :
    (ext3 hd g).perm (eIdx hd t) = eIdx hd (g.perm t) :=
  Equiv.Perm.viaEmbedding_apply g.perm (eIdxEmb hd) t

theorem ext3_perm_symm_eIdx (hd : 3 ≤ d) (g : Auto 3) (t : Fin 3) :
    (ext3 hd g).perm.symm (eIdx hd t) = eIdx hd (g.perm.symm t) := by
  rw [Equiv.symm_apply_eq, ext3_perm_eIdx]; simp

theorem ext3_perm_symm_ge (hd : 3 ≤ d) (g : Auto 3) {i : Fin d} (hi : ¬ i.val < 3) :
    (ext3 hd g).perm.symm i = i := by
  rw [Equiv.symm_apply_eq]
  refine (Equiv.Perm.viaEmbedding_apply_of_notMem g.perm (eIdxEmb hd) i ?_).symm
  rintro ⟨t, rfl⟩
  exact hi t.isLt

theorem act_ext3_emb (hd : 3 ≤ d) (g : Auto 3) (y : W 3) :
    act (ext3 hd g) (emb y) = (emb (act g y) : W d) := by
  funext i
  by_cases hi : i.val < 3
  · rw [mem_range_eIdx hd hi]
    simp only [act]
    rw [ext3_perm_symm_eIdx, emb_eIdx, emb_eIdx]
    show xor (y (g.perm.symm ⟨i.val, hi⟩)) ((emb g.mask : W d) (eIdx hd ⟨i.val, hi⟩)) = _
    rw [emb_eIdx]; rfl
  · simp only [act]
    rw [ext3_perm_symm_ge hd g hi, emb_ge hi, emb_ge hi]
    show xor false ((emb g.mask : W d) i) = false
    rw [emb_ge hi]; rfl

theorem actSet_ext3_image (hd : 3 ≤ d) (g : Auto 3) (T : Finset (W 3)) :
    actSet (ext3 hd g) (T.image emb) = (actSet g T).image emb := by
  unfold actSet
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro y _
  exact act_ext3_emb hd g y

/-! ## Figure 6 in the first three coordinates -/

theorem t1Table_j_lt : ∀ e ∈ t1Table, e.j < 3 := by decide

theorem rep_toFinset_emb3 (e : T1Entry) : (e.rep.map (emb : W 3 → W 3)).toFinset = e.rep.toFinset := by
  have : (emb : W 3 → W 3) = id := funext emb3
  rw [this, List.map_id]

theorem rep_toFinset_emb (e : T1Entry) :
    (e.rep.map (emb : W 3 → W d)).toFinset = e.rep.toFinset.image emb := by
  ext x; simp

/-! ## The transport -/

/-- **Task T1 on `Q_d` is Task T1 on a sub-cube.** -/
theorem mem_ahFlips_transport (hd : 3 ≤ d) {S : Finset (W d)} (h1 : ¬ S.card ≤ 1)
    (h3 : (free S).card ≤ 3) (h8 : S.card ≠ 8) (p : W d) (j : Fin d) :
    j ∈ ahFlips S p ↔ ∃ (h : Auto d) (T : Finset (W 3)) (y : W 3) (t : Fin 3),
      S = T.image (phi hd h) ∧ p = phi hd h y ∧ j = h.perm (eIdx hd t) ∧ t ∈ ahFlips T y := by
  have hcardT : ∀ (h : Auto d) (T : Finset (W 3)), S = T.image (phi hd h) → T.card = S.card :=
    fun h T e => by rw [e, Finset.card_image_of_injective _ (phi_injective hd h)]
  have hfree3 : ∀ T : Finset (W 3), (free T).card ≤ 3 := fun T => by
    have := Finset.card_le_univ (free T); simpa using this
  rw [mem_ahFlips_T1 h1 h3 h8]
  constructor
  · rintro ⟨g, hg⟩
    simp only [coreT1, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨e, he, hS, hp, hj⟩ := hg
    have hj3 := t1Table_j_lt e he
    refine ⟨g⁻¹, e.rep.toFinset, e.src, ⟨e.j, hj3⟩, ?_, ?_, ?_, ?_⟩
    · rw [← actSet_image_emb hd, ← rep_toFinset_emb, ← hS, actSet_inv_actSet]
    · unfold phi; rw [← hp, act_inv_act]
    · have : eIdx hd ⟨e.j, hj3⟩ = g.perm j := Fin.ext (by simp [eIdx, hj])
      rw [this, inv_perm]; simp
    · have hT : (e.rep.toFinset).image (phi hd g⁻¹) = S := by
        rw [← actSet_image_emb hd, ← rep_toFinset_emb, ← hS, actSet_inv_actSet]
      have hc := hcardT g⁻¹ _ hT.symm
      rw [mem_ahFlips_T1 (by omega) (hfree3 _) (by omega)]
      refine ⟨1, ?_⟩
      simp only [coreT1, Finset.mem_filter, Finset.mem_univ, true_and, actSet_one, act_one]
      exact ⟨e, he, (rep_toFinset_emb3 e).symm, (emb3 _).symm, by simp⟩
  · rintro ⟨h, T, y, t, hS, hp, hj, ht⟩
    have hc := hcardT h T hS
    rw [mem_ahFlips_T1 (by omega) (hfree3 _) (by omega)] at ht
    obtain ⟨g3, hg3⟩ := ht
    simp only [coreT1, Finset.mem_filter, Finset.mem_univ, true_and] at hg3
    obtain ⟨e, he, hT, hy, ht'⟩ := hg3
    refine ⟨ext3 hd g3 * h⁻¹, ?_⟩
    simp only [coreT1, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨e, he, ?_, ?_, ?_⟩
    · rw [actSet_mul, hS, ← actSet_image_emb hd, actSet_inv_actSet, actSet_ext3_image, hT,
        rep_toFinset_emb3, rep_toFinset_emb]
    · rw [act_mul, hp]; unfold phi
      rw [act_inv_act, act_ext3_emb, hy, emb3]
    · rw [mul_perm, Equiv.Perm.mul_apply, hj]
      have : h⁻¹.perm (h.perm (eIdx hd t)) = eIdx hd t := by rw [inv_perm]; simp
      rw [this, ext3_perm_eIdx]
      simpa [eIdx] using ht'

/-! ## Frames exist -/

/-- **Every `S` with `b ≤ 3` lies in a sub-cube `Q_3`.** -/
theorem exists_frame3 (hd : 3 ≤ d) {S : Finset (W d)} (h3 : (free S).card ≤ 3)
    (hS : S.Nonempty) : ∃ (h : Auto d) (T : Finset (W 3)), S = T.image (phi hd h) := by
  classical
  obtain ⟨F, hF1, -, hF3⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ (free S))
    h3 (by simpa using hd)
  let f := F.orderEmbOfFin hF3
  have hfr : Set.range f = F := Finset.range_orderEmbOfFin F hF3
  let e : {i // i ∈ Set.range (eIdx hd)} ≃ {i // i ∈ Set.range f} :=
    ((eIdxEmb hd).toEquivRange).symm.trans f.toEmbedding.toEquivRange
  let π : Equiv.Perm (Fin d) := e.extendSubtype
  have hπ : ∀ t, π (eIdx hd t) = f t := fun t => by
    have := Equiv.extendSubtype_apply_of_mem e (eIdx hd t) ⟨t, rfl⟩
    rw [this]
    have h2 : ((eIdxEmb hd).toEquivRange).symm ⟨eIdx hd t, ⟨t, rfl⟩⟩ = t := by
      rw [Equiv.symm_apply_eq]; rfl
    show ((f.toEmbedding.toEquivRange) (((eIdxEmb hd).toEquivRange).symm
      ⟨eIdx hd t, ⟨t, rfl⟩⟩)).val = f t
    rw [h2]; rfl
  obtain ⟨v0, hv0⟩ := hS
  let h : Auto d := ⟨π, v0⟩
  -- off the sub-cube's coordinates, the nodes of `S` agree with `v0`
  have off : ∀ v ∈ S, ∀ i : Fin d, ¬ (h.perm.symm i).val < 3 → v i = v0 i := by
    intro v hv i hi
    by_contra hne
    have hfree : i ∈ free S := by
      simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, hv, v0, hv0, hne⟩
    have hiF : i ∈ Set.range f := by rw [hfr]; exact hF1 hfree
    obtain ⟨t, ht⟩ := hiF
    apply hi
    have : h.perm.symm i = eIdx hd t := by
      rw [Equiv.symm_apply_eq]; exact (ht ▸ (hπ t).symm)
    rw [this]; exact t.isLt
  let proj : W d → W 3 := fun x t => x (eIdx hd t)
  have hback : ∀ v ∈ S, phi hd h (proj (act h⁻¹ v)) = v := by
    intro v hv
    have hz : (emb (proj (act h⁻¹ v)) : W d) = act h⁻¹ v := by
      funext i
      by_cases hi : i.val < 3
      · rw [mem_range_eIdx hd hi, emb_eIdx]
      · rw [emb_ge hi]
        -- `act h⁻¹ v i = v (π i) ⊕ v0 (π i)`, and `π i` is off the sub-cube's coordinates
        have hcalc : act h⁻¹ v i = xor (v (h.perm i)) (v0 (h.perm i)) := by
          simp [act, h, Equiv.Perm.inv_def]
        rw [hcalc, off v hv (h.perm i) (by simpa using hi)]
        simp
    unfold phi; rw [hz, act_act_inv]
  refine ⟨h, S.image (fun v => proj (act h⁻¹ v)), ?_⟩
  rw [Finset.image_image]
  conv_lhs => rw [← Finset.image_id (s := S)]
  apply Finset.image_congr
  intro v hv
  exact (hback v hv).symm

/-! ## Destinations through frames -/

theorem mem_image_phi {hd : 3 ≤ d} {h : Auto d} {T : Finset (W 3)} {x : W d}
    (hx : x ∈ T.image (phi hd h)) : ∃ y ∈ T, x = phi hd h y := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; exact ⟨y, hy, rfl⟩

/-- **Every destination on `Q_d` is a `Q_3` destination in some frame.** -/
theorem ahNext_frame (hd : 3 ≤ d) {S : Finset (W d)} (h1 : ¬ S.card ≤ 1)
    (h3 : (free S).card ≤ 3) (h8 : S.card ≠ 8) {p q : W d} (hp : p ∈ S)
    (hq : q ∈ ahNext S p) : ∃ (h : Auto d) (T : Finset (W 3)) (y z : W 3),
      S = T.image (phi hd h) ∧ p = phi hd h y ∧ q = phi hd h z ∧ z ∈ ahNext T y := by
  rcases mem_ahNext hq with ⟨hem, rfl⟩ | ⟨j, hj, rfl⟩
  · obtain ⟨h, T, hS⟩ := exists_frame3 hd h3 ⟨_, hp⟩
    obtain ⟨y, hy, hpy⟩ := mem_image_phi (hS ▸ hp)
    refine ⟨h, T, y, y, hS, hpy, hpy, ?_⟩
    unfold ahNext
    by_cases hT : ahFlips T y = ∅
    · simp [hT]
    · exfalso
      obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hT
      have := (mem_ahFlips_transport hd h1 h3 h8 _ (h.perm (eIdx hd t))).2
        ⟨h, T, y, t, hS, hpy, rfl, ht⟩
      rw [hem] at this; simp at this
  · obtain ⟨h, T, y, t, hS, hp', hj', ht⟩ := (mem_ahFlips_transport hd h1 h3 h8 p j).1 hj
    refine ⟨h, T, y, flip y t, hS, hp', ?_, ?_⟩
    · rw [phi_flip, ← hp', ← hj']
    · unfold ahNext
      split_ifs with hh
      · exact absurd hh (Finset.ne_empty_of_mem ht)
      · exact Finset.mem_image_of_mem _ ht

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
