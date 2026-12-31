module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.Rule

@[expose] public section

/-! Chosen edge on an asymmetric convex polygon (Nakai2021Asynchronous, Algorithm 2). -/

/-
Source → Lean name → status
* [Nakai2021Asynchronous] Alg. 2, p.11 (with fn.8; Lemmas 4–7, pp.10–15): on a non-collinear,
  asymmetric configuration some minimum hull edge has a non-minimum predecessor, and its right end
  has a proper successor → `elect_exists_chosen` → PROVED (all n).
Helpers: `ec_succ_exists` (every hull vertex of a non-collinear set has a strict counter-clockwise
successor), `ec_succ_spec`, `ec_pred_spec` (the successor is a bijection of the hull vertices).
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Plane

/-- Membership in `verts`, unfolded. -/
theorem ec_vmem {A : Finset P} {v : P} (hv : v ∈ verts A) :
    v ∈ A ∧ v ∉ convexHull ℝ (↑(A.erase v) : Set P) := by
  unfold verts at hv
  exact Finset.mem_filter.1 hv

/-- A hull vertex is never between two other points of the set. -/
theorem ec_not_wbtw {A : Finset P} {x y z : P} (hy : y ∈ verts A) (hx : x ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hzy : z ≠ y) : ¬ Wbtw ℝ x y z := by
  intro h
  apply (ec_vmem hy).2
  have hs : y ∈ segment ℝ x z := mem_segment_iff_wbtw.2 h
  exact segment_subset_convexHull (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hxy, hx⟩))
    (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hzy, hz⟩)) hs

/-- Three distinct hull vertices are not collinear. -/
theorem ec_orient_ne {A : Finset P} {x y z : P} (hx : x ∈ verts A) (hy : y ∈ verts A)
    (hz : z ∈ verts A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Nakai.orient x y z ≠ 0 := by
  intro h0
  have hxA := (ec_vmem hx).1
  have hyA := (ec_vmem hy).1
  have hzA := (ec_vmem hz).1
  rcases (ru_col3 hxy h0).wbtw_or_wbtw_or_wbtw with h | h | h
  · exact ec_not_wbtw hy hxA hzA hxy (Ne.symm hyz) h
  · exact ec_not_wbtw hz hyA hxA hyz hxz h
  · exact ec_not_wbtw hx hzA hyA (Ne.symm hxz) (Ne.symm hxy) h

/-- The planar identity `[a,b] z = [z,b] a + [a,z] b`. -/
theorem ec_id (a b z : P) :
    Nakai.cross a b • z = Nakai.cross z b • a + Nakai.cross a z • b := by
  unfold Nakai.cross
  ext i; fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.isValue] <;> ring

/-- Every hull vertex of a non-collinear set has a strict counter-clockwise successor. -/
theorem ec_succ_exists {A : Finset P} (hA : ¬ Col A) {v : P} (hv : v ∈ verts A) :
    ∃ w ∈ verts A, w ≠ v ∧ ∀ y ∈ verts A, y ≠ v → y ≠ w → 0 < Nakai.orient v w y := by
  obtain ⟨_, hvK⟩ := ec_vmem hv
  have hne : ((verts A).erase v).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hA
    have hall : ∀ a ∈ A, a = v := by
      intro a ha
      have h1 := ru_subset_hull_verts A ha
      have h2 : (↑(verts A) : Set P) ⊆ {v} := by
        intro t ht
        by_contra htv
        have h3 : t ∈ (verts A).erase v := Finset.mem_erase.2 ⟨htv, ht⟩
        rw [h0] at h3
        simp at h3
      have h3 := convexHull_mono h2 h1
      rw [convexHull_singleton] at h3
      exact Set.mem_singleton_iff.1 h3
    intro a ha b hb c hc
    rw [hall a ha, hall b hb, hall c hc]
    unfold Nakai.orient Nakai.cross
    simp
  obtain ⟨f, u, hfv, hfK⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (↑(A.erase v) : Set P))
    (Set.Finite.isClosed_convexHull (𝕜 := ℝ) (A.erase v).finite_toSet) hvK
  have hpos : ∀ y ∈ verts A, y ≠ v → 0 < f (y - v) := by
    intro y hy hyv
    have hyK : y ∈ convexHull ℝ (↑(A.erase v) : Set P) :=
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hyv, (ec_vmem hy).1⟩))
    have := hfK y hyK
    rw [map_sub]
    linarith
  obtain ⟨k0, hk0⟩ := hne
  obtain ⟨hk0v, hk0V⟩ := Finset.mem_erase.1 hk0
  have hsk : 0 < f (k0 - v) := hpos k0 hk0V hk0v
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image ((verts A).erase v)
    (fun y => Nakai.cross (y - v) (k0 - v) / f (y - v)) ⟨k0, hk0⟩
  obtain ⟨hwv, hwV⟩ := Finset.mem_erase.1 hw
  refine ⟨w, hwV, hwv, fun y hy hyv hyw => ?_⟩
  have hle : Nakai.cross (y - v) (k0 - v) / f (y - v) ≤
      Nakai.cross (w - v) (k0 - v) / f (w - v) := hmax y (Finset.mem_erase.2 ⟨hyv, hy⟩)
  have hsy := hpos y hy hyv
  have hsw := hpos w hwV hwv
  rw [div_le_div_iff₀ hsy hsw] at hle
  have e := congrArg f (ec_id (w - v) (y - v) (k0 - v))
  simp only [map_add, map_smul, smul_eq_mul] at e
  have hanti : Nakai.cross (k0 - v) (y - v) = - Nakai.cross (y - v) (k0 - v) := by
    unfold Nakai.cross; ring
  rw [hanti] at e
  have hne0 := ec_orient_ne hv hwV hy (Ne.symm hwv) (Ne.symm hyv) (Ne.symm hyw)
  have ho : Nakai.orient v w y = Nakai.cross (w - v) (y - v) := rfl
  rcases lt_trichotomy (Nakai.orient v w y) 0 with h | h | h
  · rw [ho] at h
    have := mul_neg_of_neg_of_pos h hsk
    linarith
  · exact absurd h hne0
  · exact h

/-- The successor of a hull vertex of a non-collinear set: a different hull vertex with every
other hull vertex strictly to its left. -/
theorem ec_succ_spec {A : Finset P} (hA : ¬ Col A) {v : P} (hv : v ∈ verts A) :
    succV A v ∈ verts A ∧ succV A v ≠ v ∧
      ∀ y ∈ verts A, y ≠ v → y ≠ succV A v → 0 < Nakai.orient v (succV A v) y := by
  have h := ec_succ_exists hA hv
  unfold succV
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The successor is a bijection of the hull vertices: the predecessor is a hull vertex whose
successor is the given one. -/
theorem ec_pred_spec {A : Finset P} (hA : ¬ Col A) {v : P} (hv : v ∈ verts A) :
    predV A v ∈ verts A ∧ succV A (predV A v) = v := by
  have hinj : Set.InjOn (succV A) (↑(verts A) : Set P) := by
    intro a ha b hb hab
    exact ru_predV_unique A (succV A a) a b ⟨ha, (ec_succ_spec hA ha).2.1.symm, rfl⟩
      ⟨hb, by rw [hab]; exact (ec_succ_spec hA hb).2.1.symm, hab.symm⟩
  have himg : (verts A).image (succV A) = verts A :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact (ec_succ_spec hA hy).1)
      (Finset.card_image_of_injOn hinj).ge
  have hmem : v ∈ (verts A).image (succV A) := by rw [himg]; exact hv
  obtain ⟨u, hu, hsu⟩ := Finset.mem_image.1 hmem
  have hex : ∃ u ∈ verts A, u ≠ v ∧ succV A u = v :=
    ⟨u, hu, by rw [← hsu]; exact (ec_succ_spec hA hu).2.1.symm, hsu⟩
  unfold predV
  rw [dite_eq_left hex]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2.2⟩

theorem elect_exists_chosen {A : Finset P} (hA : ¬ Col A) (hs : ¬ Sym A) :
    ∃ v, ChosenE A v ∧ succV A v ≠ v := by
  have hAne : A.Nonempty := by
    by_contra h0
    apply hA
    intro a ha
    exact absurd ⟨a, ha⟩ h0
  obtain ⟨m, hm, hmmin⟩ := Finset.exists_min_image (verts A) (elen A) (ru_verts_nonempty hAne)
  have hw : ∃ w ∈ verts A, ¬ IsMinE A w := by
    by_contra h0
    simp only [not_exists, not_and, not_not] at h0
    apply hs
    intro x hx y hy
    exact le_antisymm (h0 x hx y hy) (h0 y hy x hx)
  obtain ⟨w, hwV, hwn⟩ := hw
  by_contra hno
  have hcl : ∀ v ∈ verts A, IsMinE A v → IsMinE A (predV A v) := by
    intro v hv hmv
    by_contra hp
    exact hno ⟨v, by unfold ChosenE; exact ⟨hv, hmv, hp⟩, (ec_succ_spec hA hv).2.1⟩
  obtain ⟨M, hM⟩ : ∃ M : Finset P, M = (verts A).filter (IsMinE A) := ⟨_, rfl⟩
  have hMm : ∀ x, x ∈ M ↔ x ∈ verts A ∧ IsMinE A x := fun x => by rw [hM, Finset.mem_filter]
  have hpinj : Set.InjOn (predV A) (↑M : Set P) := by
    intro a ha b hb hab
    have h1 := (ec_pred_spec hA ((hMm a).1 ha).1).2
    have h2 := (ec_pred_spec hA ((hMm b).1 hb).1).2
    calc a = succV A (predV A a) := h1.symm
      _ = succV A (predV A b) := by rw [hab]
      _ = b := h2
  have hpimg : M.image (predV A) = M :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        have hy' := (hMm y).1 hy
        exact (hMm _).2 ⟨(ec_pred_spec hA hy'.1).1, hcl y hy'.1 hy'.2⟩)
      (Finset.card_image_of_injOn hpinj).ge
  have hsM : ∀ x ∈ M, succV A x ∈ M := by
    intro x hx
    have hx' : x ∈ M.image (predV A) := by rw [hpimg]; exact hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
    rw [(ec_pred_spec hA ((hMm y).1 hy).1).2]
    exact hy
  have hwM : w ∉ M := fun h => hwn ((hMm w).1 h).2
  have hmM : m ∈ M := (hMm m).2 ⟨hm, hmmin⟩
  have hwK : w ∉ convexHull ℝ (↑M : Set P) := by
    intro hin
    apply (ec_vmem hwV).2
    refine convexHull_mono ?_ hin
    intro x hx
    have hx' := (hMm x).1 hx
    exact Finset.mem_coe.2 (Finset.mem_erase.2
      ⟨fun h => hwM (by rw [← h]; exact hx), (ec_vmem hx'.1).1⟩)
  obtain ⟨f, u, hfw, hfK⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (↑M : Set P))
    (Set.Finite.isClosed_convexHull (𝕜 := ℝ) M.finite_toSet) hwK
  obtain ⟨c, hcM, hcmin⟩ := Finset.exists_min_image M (fun x => f x) ⟨m, hmM⟩
  have hcV := ((hMm c).1 hcM).1
  obtain ⟨hpV, hpc⟩ := ec_pred_spec hA hcV
  have hpM : predV A c ∈ M := (hMm _).2 ⟨hpV, hcl c hcV ((hMm c).1 hcM).2⟩
  have hqM : succV A c ∈ M := hsM c hcM
  obtain ⟨hqV, hqc, hqspec⟩ := ec_succ_spec hA hcV
  have hpspec := (ec_succ_spec hA hpV).2.2
  rw [hpc] at hpspec
  have hwp : w ≠ predV A c := fun h => hwM (by rw [h]; exact hpM)
  have hwc : w ≠ c := fun h => hwM (by rw [h]; exact hcM)
  have hwq : w ≠ succV A c := fun h => hwM (by rw [h]; exact hqM)
  have a1 : 0 < Nakai.orient (predV A c) c w := hpspec w hwV hwp hwc
  have a2 : 0 < Nakai.orient c (succV A c) w := hqspec w hwV hwc hwq
  have hfp : f c ≤ f (predV A c) := hcmin _ hpM
  have hfq : f c ≤ f (succV A c) := hcmin _ hqM
  have hfwc : f w < f c := lt_trans hfw (hfK c (subset_convexHull ℝ _ (Finset.mem_coe.2 hcM)))
  by_cases hpq : predV A c = succV A c
  · rw [hpq] at a1
    have : Nakai.orient (succV A c) c w = - Nakai.orient c (succV A c) w := by
      unfold Nakai.orient Nakai.cross; simp only [PiLp.sub_apply]; ring
    linarith
  · have a3 : 0 < Nakai.orient (predV A c) c (succV A c) := hpspec _ hqV (Ne.symm hpq) hqc
    have e := congrArg f (ec_id (succV A c - c) (predV A c - c) (w - c))
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at e
    have i1 : Nakai.orient (predV A c) c (succV A c) =
        Nakai.cross (succV A c - c) (predV A c - c) := by
      unfold Nakai.orient Nakai.cross; simp only [PiLp.sub_apply]; ring
    have i2 : Nakai.orient (predV A c) c w = Nakai.cross (w - c) (predV A c - c) := by
      unfold Nakai.orient Nakai.cross; simp only [PiLp.sub_apply]; ring
    have i3 : Nakai.orient c (succV A c) w = Nakai.cross (succV A c - c) (w - c) := rfl
    rw [i1] at a3
    rw [i2] at a1
    rw [i3] at a2
    have b1 := mul_neg_of_pos_of_neg a3 (sub_neg.2 hfwc)
    have b2 := mul_nonneg a1.le (sub_nonneg.2 hfq)
    have b3 := mul_nonneg a2.le (sub_nonneg.2 hfp)
    linarith

end MobilityMatters.Survey.Gathering.NakaiN
