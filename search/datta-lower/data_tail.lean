/-! ## Every towerless start of at most four robots on `C_8` fails -/

lemma sum8 (g : ZMod 8 → ℕ) : ∑ x, g x = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 :=
  Fin.sum_univ_eight g

lemma inv_iff (c : ℕ) :
    Datta2013LowerCheck.Inv c ↔ oc c 0 + oc c 1 + oc c 2 + oc c 3 + oc c 4 + oc c 5 + oc c 6 + oc c 7 ≤ 4 := by
  unfold Datta2013LowerCheck.Inv
  rw [sum8]
  rfl

/-- The canonical starts fail, for every well-defined table. -/
lemma fails_canon {T : Tab} (hT : T.WD) (i : ℕ) (hi : i < 18) :
    FailsFrom T (occOf (startCodes.getD i 0)) := by
  have hz : (startCodes.getD i 0, certs.getD i .none) ∈ List.zip startCodes certs := by
    rw [List.getD_eq_getElem _ _ (by rw [startCodes_length]; exact hi),
      List.getD_eq_getElem _ _ (by rw [certs_length]; exact hi)]
    have := List.getElem_mem (l := List.zip startCodes certs)
      (n := i) (by simp [startCodes_length, certs_length, hi])
    simpa [List.getElem_zip] using this
  have hck := List.all_eq_true.1 certs_ok _ hz
  have hinv : Datta2013LowerCheck.Inv (startCodes.getD i 0) := by
    rw [inv_iff]
    have hm : startCodes.getD i 0 ∈ startCodes := by
      rw [List.getD_eq_getElem _ _ (by rw [startCodes_length]; exact hi)]
      exact List.getElem_mem _
    simpa using List.all_eq_true.1 starts_small _ hm
  exact check_sound hT _ [] _ (fun _ h => absurd h (by simp)) hinv hck

/-- The starts of the table fail. -/
lemma fails_table {T : Tab} (hT : T.WD) {t : ℕ × ℕ × ℕ × Bool} (ht : t ∈ startTable) :
    FailsFrom T (occOf t.1) := by
  have h := List.all_eq_true.1 table_ok _ ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hi, ha⟩, he⟩ := h
  rw [← he, symN_sound _ ha]
  exact failsFrom_sym hT _ (fails_canon hT _ hi)

/-- The occupancy of eight bits. -/
def bitsF (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ → ℕ := fun i =>
  ([b0, b1, b2, b3, b4, b5, b6, b7].getD i false).toNat

/-- **The table holds every towerless start of one to four robots** (kernel check). -/
theorem table_complete : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    1 ≤ b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat →
    b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat ≤ 4 →
    (startTable.any fun t => t.1 == enc (bitsF b0 b1 b2 b3 b4 b5 b6 b7)) = true := by
  decide +kernel

lemma toNat_of_le_one {m : ℕ} (h : m ≤ 1) : m = (decide (m = 1)).toNat := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with rfl | rfl <;> rfl

/-- **Every towerless start of one to four robots on `C_8` fails**, for every well-defined
table. -/
theorem fails_towerless {T : Tab} (hT : T.WD) (o : Occ (ZMod 8)) (h1 : ∀ x, o x ≤ 1)
    (hlo : 1 ≤ ∑ x, o x) (hhi : ∑ x, o x ≤ 4) : FailsFrom T o := by
  set f : ℕ → ℕ := fun i => o (i : ZMod 8) with hf
  have hocc : occOf (enc f) = o := by
    funext x
    unfold occOf
    rw [oc_enc f (fun i _ => lt_of_le_of_lt (h1 _) (by norm_num)) _ (val_lt x)]
    simp only [hf, ZMod.natCast_zmod_val]
  have hb : ∀ i, f i = (decide (f i = 1)).toNat := fun i => toNat_of_le_one (h1 _)
  have henc : enc f = enc (bitsF (decide (f 0 = 1)) (decide (f 1 = 1)) (decide (f 2 = 1))
      (decide (f 3 = 1)) (decide (f 4 = 1)) (decide (f 5 = 1)) (decide (f 6 = 1))
      (decide (f 7 = 1))) := by
    unfold enc bitsF
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← hb 0, ← hb 1, ← hb 2, ← hb 3, ← hb 4, ← hb 5, ← hb 6, ← hb 7]
  have hsum : ∑ x, o x = (decide (f 0 = 1)).toNat + (decide (f 1 = 1)).toNat +
      (decide (f 2 = 1)).toNat + (decide (f 3 = 1)).toNat + (decide (f 4 = 1)).toNat +
      (decide (f 5 = 1)).toNat + (decide (f 6 = 1)).toNat + (decide (f 7 = 1)).toNat := by
    rw [sum8, ← hb 0, ← hb 1, ← hb 2, ← hb 3, ← hb 4, ← hb 5, ← hb 6, ← hb 7]
    rfl
  rw [hsum] at hlo hhi
  obtain ⟨t, ht, hte⟩ := List.any_eq_true.1 (table_complete _ _ _ _ _ _ _ _ hlo hhi)
  rw [beq_iff_eq, ← henc] at hte
  rw [← hocc, ← hte]
  exact fails_table hT ht

/-! ## The paper model -/

lemma occN_le_one {k : ℕ} {c : Config (ZMod 8) (Fin 1) k} (hc : Function.Injective fun i => (c i).1)
    (x : ZMod 8) : occN c x ≤ 1 := by
  rw [card_occ, Finset.sum_boole]
  simp only [Nat.cast_id]
  refine Finset.card_le_one.2 (fun a ha b hb => hc ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact ha.trans hb.symm

lemma occN_sum {k : ℕ} (c : Config (ZMod 8) (Fin 1) k) : ∑ x, occN c x = k := by
  simp only [card_occ]
  rw [Finset.sum_comm]
  simp

/-- **No one-colour algorithm with at most four robots and a towerless start explores the ring
of eight nodes and terminates.** -/
theorem not_solves_eight (alg : RingAlgo) (hc : alg.colours = 1) (ht : TowerlessStart alg)
    (hk : alg.robots ≤ 4) : ¬ SolvesTerm alg 8 := by
  obtain ⟨colours, robots, hpos, rule, well, start⟩ := alg
  simp only at hc hk
  subst hc
  have hinj := ht 8 (by norm_num) (by simp only; omega)
  change ¬ SolvesFSYNC rule (start 8) ExploresTerminating
  apply not_solves_of_failsFrom well hpos
  refine fails_towerless (tabOf_wd well) _ (occN_le_one hinj) ?_ ?_
  · rw [occN_sum]; exact hpos
  · rw [occN_sum]; exact hk

