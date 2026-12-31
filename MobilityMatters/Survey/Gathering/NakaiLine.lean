module

public import MobilityMatters.Survey.Gathering.NakaiTriExit

@[expose] public section

/-!
# Nakai et al., three robots: the line phase in one dimension

`proof/gathering-lights-async.md` §8, step 3.  Once the three robots are on one line `ℓ`, every
destination of LUMI-Gather-in-ASYNC (Algorithm 5, `lumi`) is an occupied point, the midpoint of the
segment or the point showing E, so the line phase never leaves `ℓ`.  This file reads `lumi` on the
coordinates of the robots along `ℓ` (`lumi1`, on reals: the ends are the least and the greatest
occupied coordinate) and proves the bridge `lumi_embC`: on a snapshot embedded in the plane by
`x ↦ a + x • u` (`‖u‖ = 1`), `lumi` is `lumi1` followed by the embedding, up to the tie bit (the
robot at the exact midpoint of `SS+S` takes either end).
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical MobilityMatters.Plane
open MobilityMatters.Variants.Gathering.ThreeColourWitness

set_option linter.unusedSectionVars false

/-! ## Snapshots on a line -/

/-- A snapshot of the three robots on a line: coordinates and colours. -/
abbrev Cf1 := Fin 3 → ℝ × Fin 3

/-- The occupied coordinates. -/
noncomputable def occ1 (cf : Cf1) : Finset ℝ := Finset.univ.image fun j => (cf j).1

theorem occ1_ne (cf : Cf1) : (occ1 cf).Nonempty :=
  ⟨(cf 0).1, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩

theorem mem_occ1 (cf : Cf1) (j : Fin 3) : (cf j).1 ∈ occ1 cf :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- The least occupied coordinate. -/
noncomputable def lo1 (cf : Cf1) : ℝ := (occ1 cf).min' (occ1_ne cf)

/-- The greatest occupied coordinate. -/
noncomputable def hi1 (cf : Cf1) : ℝ := (occ1 cf).max' (occ1_ne cf)

/-- The ends of the segment. -/
noncomputable def ends1 (cf : Cf1) : Finset ℝ := {lo1 cf, hi1 cf}

/-- The inner occupied coordinates. -/
noncomputable def inner1 (cf : Cf1) : Finset ℝ := occ1 cf \ ends1 cf

/-- The midpoint of the segment. -/
noncomputable def mid1 (cf : Cf1) : ℝ := (lo1 cf + hi1 cf) / 2

/-- The colours shown at the coordinate `x`. -/
noncomputable def colsAt1 (cf : Cf1) (x : ℝ) : Finset (Fin 3) :=
  (Finset.univ.filter fun j => (cf j).1 = x).image fun j => (cf j).2

/-- The number of points showing colour `c`. -/
noncomputable def num1 (cf : Cf1) (c : Fin 3) : ℕ :=
  ((occ1 cf).filter fun x => c ∈ colsAt1 cf x).card

/-- The colours shown. -/
noncomputable def colset1 (cf : Cf1) : Finset (Fin 3) := Finset.univ.image fun j => (cf j).2

/-- The mean of a finite set of reals. -/
noncomputable def avg1 (s : Finset ℝ) : ℝ := (s.card : ℝ)⁻¹ * ∑ x ∈ s, x

/-- The points showing E. -/
noncomputable def ePts1 (cf : Cf1) : Finset ℝ := (occ1 cf).filter fun x => cE ∈ colsAt1 cf x

/-- The point showing E (when there is one). -/
noncomputable def pE1 (cf : Cf1) : ℝ := avg1 (ePts1 cf)

/-- The nearest end of robot `i`; at the exact midpoint the bit `tb` chooses. -/
noncomputable def pn1 (cf : Cf1) (i : Fin 3) (tb : Bool) : ℝ :=
  if (cf i).1 - lo1 cf < hi1 cf - (cf i).1 then lo1 cf
  else if hi1 cf - (cf i).1 < (cf i).1 - lo1 cf then hi1 cf
  else if tb then lo1 cf else hi1 cf

/-- **LUMI-Gather-in-ASYNC on coordinates**: `lumi` read on a line. -/
noncomputable def lumi1 (cf : Cf1) (i : Fin 3) (tb : Bool) : Fin 3 × ℝ :=
  let own := (cf i).1
  let oc := (cf i).2
  let k := (occ1 cf).card
  let isEnd := own ∈ ends1 cf
  if colset1 cf = {cS} then
    (if k = 1 then (oc, own) else if k = 2 then (cM, mid1 cf)
      else if isEnd then (oc, own) else (oc, pn1 cf i tb))
  else if colset1 cf = {cS, cM} then
    (if num1 cf cS = 1 then (if oc = cS then (cE, own) else (oc, own))
      else if num1 cf cS = 2 ∧ (∀ x ∈ occ1 cf, cS ∈ colsAt1 cf x → x ∈ ends1 cf) ∧ oc = cS then
        (cM, mid1 cf)
      else if 2 ≤ num1 cf cS ∧ oc = cS then (cM, own)
      else (oc, own))
  else if colset1 cf = {cS, cE} then
    (if k = 2 then (if oc = cE then (cS, own) else (oc, own))
      else if k = 3 ∧ ∀ x ∈ inner1 cf, colsAt1 cf x = {cE} then
        (if 1 < num1 cf cE ∧ isEnd ∧ oc = cE then (cS, own)
          else if (∀ x ∈ ends1 cf, colsAt1 cf x = {cS}) ∧ oc = cS then (cM, own)
          else (oc, own))
      else (oc, own))
  else if colset1 cf = {cM} then (cE, own)
  else if colset1 cf = {cM, cE} then
    (if num1 cf cE = 1 ∧ 2 ≤ k then (if own ≠ pE1 cf then (oc, pE1 cf) else (oc, own))
      else if oc = cM then (cE, own) else (oc, own))
  else if colset1 cf = {cE} then
    (if k = 1 then (oc, own) else if k = 2 then (cS, own)
      else if ∀ x ∈ inner1 cf, x = mid1 cf then (if isEnd then (cS, own) else (oc, own))
      else if isEnd then (oc, own) else (oc, mid1 cf))
  else
    (if ((occ1 cf).filter fun x => cS ∈ colsAt1 cf x ∨ cE ∈ colsAt1 cf x).card = 1 ∧ oc = cS then
        (cE, own)
      else if k = 3 ∧ (∀ x ∈ inner1 cf, colsAt1 cf x = {cE}) ∧ isEnd ∧ oc = cS ∧
          (∀ x ∈ ends1 cf, cE ∉ colsAt1 cf x) then (cM, own)
      else (oc, own))

/-! ## The ends -/

theorem lo1_le (cf : Cf1) {x : ℝ} (h : x ∈ occ1 cf) : lo1 cf ≤ x := Finset.min'_le _ _ h

theorem le_hi1 (cf : Cf1) {x : ℝ} (h : x ∈ occ1 cf) : x ≤ hi1 cf := Finset.le_max' _ _ h

theorem lo1_mem (cf : Cf1) : lo1 cf ∈ occ1 cf := Finset.min'_mem _ _

theorem hi1_mem (cf : Cf1) : hi1 cf ∈ occ1 cf := Finset.max'_mem _ _

theorem lo1_le_hi1 (cf : Cf1) : lo1 cf ≤ hi1 cf := lo1_le cf (hi1_mem cf)

/-- An occupied coordinate is an end exactly when it is strictly between no two occupied ones. -/
theorem mem_ends1_iff (cf : Cf1) {x : ℝ} (hx : x ∈ occ1 cf) :
    x ∈ ends1 cf ↔ ¬ ∃ y ∈ occ1 cf, ∃ z ∈ occ1 cf, x ∈ Set.uIcc y z ∧ x ≠ y ∧ x ≠ z := by
  have hlo : ∀ {y}, y ∈ occ1 cf → lo1 cf ≤ y := fun h => lo1_le cf h
  have hhi : ∀ {y}, y ∈ occ1 cf → y ≤ hi1 cf := fun h => le_hi1 cf h
  constructor
  · rintro hx' ⟨y, hy, z, hz, hb, hxy, hxz⟩
    rw [Set.mem_uIcc] at hb
    simp only [ends1, Finset.mem_insert, Finset.mem_singleton] at hx'
    have := hlo hy; have := hlo hz; have := hhi hy; have := hhi hz
    rcases hx' with rfl | rfl
    · rcases hb with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hxy (le_antisymm (by linarith) h1)
      · exact hxz (le_antisymm (by linarith) h1)
    · rcases hb with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact hxz (le_antisymm h1 (by linarith))
      · exact hxy (le_antisymm h1 (by linarith))
  · intro hno
    by_contra hne
    simp only [ends1, Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    exact hno ⟨_, lo1_mem cf, _, hi1_mem cf, Set.mem_uIcc.2 (Or.inl ⟨hlo hx, hhi hx⟩), hne.1, hne.2⟩

/-! ## The embedding of a line -/

/-- The point of coordinate `x` on the line through `a` with direction `u`. -/
def emb (a u : P) (x : ℝ) : P := a + x • u

/-- A snapshot on a line, in the plane. -/
def embC (a u : P) (cf : Cf1) : Cf := fun j => (emb a u (cf j).1, (cf j).2)

theorem embC_fst (a u : P) (cf : Cf1) (j : Fin 3) : (embC a u cf j).1 = emb a u (cf j).1 := rfl
theorem embC_snd (a u : P) (cf : Cf1) (j : Fin 3) : (embC a u cf j).2 = (cf j).2 := rfl

variable {a u : P}

theorem emb_inj (hu : u ≠ 0) : Function.Injective (emb a u) := by
  intro x y h
  have : (x - y) • u = 0 := by
    have h' : a + x • u - (a + y • u) = 0 := by simp only [emb] at h; rw [h, sub_self]
    rw [sub_smul]; rw [← h']; abel
  rcases smul_eq_zero.1 this with h1 | h1
  · linarith
  · exact absurd h1 hu

theorem emb_sub (x y : ℝ) : emb a u x - emb a u y = (x - y) • u := by
  simp only [emb, sub_smul]; abel

theorem dist_emb' (x y : ℝ) : dist (emb a u x) (emb a u y) = |x - y| * ‖u‖ := by
  rw [dist_eq_norm, emb_sub, norm_smul, Real.norm_eq_abs]

theorem dist_emb (hu : ‖u‖ = 1) (x y : ℝ) : dist (emb a u x) (emb a u y) = |x - y| := by
  rw [dist_eq_norm, emb_sub, norm_smul, hu, mul_one, Real.norm_eq_abs]

/-- The embedding as an affine map. -/
noncomputable def embA (a u : P) : ℝ →ᵃ[ℝ] P := AffineMap.lineMap a (a + u)

theorem embA_apply (x : ℝ) : embA a u x = emb a u x := by
  simp only [embA, AffineMap.lineMap_apply, emb, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
  abel

theorem sbtw_emb (hu : u ≠ 0) (x y z : ℝ) :
    Sbtw ℝ (emb a u y) (emb a u x) (emb a u z) ↔ x ∈ Set.uIcc y z ∧ x ≠ y ∧ x ≠ z := by
  have hinj : Function.Injective (embA a u) := by
    intro p q h; rw [embA_apply, embA_apply] at h; exact emb_inj hu h
  rw [← embA_apply, ← embA_apply, ← embA_apply, hinj.sbtw_map_iff]
  unfold Sbtw Wbtw
  rw [affineSegment_eq_segment, segment_eq_uIcc]

theorem card_image_emb (hu : u ≠ 0) (s : Finset ℝ) : (s.image (emb a u)).card = s.card :=
  Finset.card_image_of_injective _ (emb_inj hu)

theorem mem_image_emb (hu : u ≠ 0) (s : Finset ℝ) (x : ℝ) : emb a u x ∈ s.image (emb a u) ↔ x ∈ s :=
  (emb_inj hu).mem_finset_image

/-! ## The ingredients of `lumi` on an embedded snapshot -/

theorem occ_embC (cf : Cf1) : occ (embC a u cf) = (occ1 cf).image (emb a u) := by
  simp only [occ, occ1, embC, Finset.image_image]; rfl

theorem colsAt_embC (hu : u ≠ 0) (cf : Cf1) (x : ℝ) :
    colsAt (embC a u cf) (emb a u x) = colsAt1 cf x := by
  simp only [colsAt, colsAt1, embC, (emb_inj hu).eq_iff]

theorem colset_embC (cf : Cf1) : colset (embC a u cf) = colset1 cf := rfl

theorem card_occ_embC (hu : u ≠ 0) (cf : Cf1) : (occ (embC a u cf)).card = (occ1 cf).card := by
  rw [occ_embC, card_image_emb hu]

theorem ends_embC (hu : u ≠ 0) (cf : Cf1) : ends (embC a u cf) = (ends1 cf).image (emb a u) := by
  ext p
  simp only [ends, Finset.mem_filter, occ_embC]
  constructor
  · rintro ⟨hp, hno⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    rw [mem_image_emb hu, mem_ends1_iff cf hx]
    rintro ⟨y, hy, z, hz, hb⟩
    exact hno ⟨_, Finset.mem_image_of_mem _ hy, _, Finset.mem_image_of_mem _ hz,
      (sbtw_emb hu x y z).2 hb⟩
  · intro hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    have hxo : x ∈ occ1 cf := by
      simp only [ends1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact lo1_mem cf
      · exact hi1_mem cf
    refine ⟨Finset.mem_image_of_mem _ hxo, ?_⟩
    rintro ⟨q, hq, r, hr, hb⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr
    exact (mem_ends1_iff cf hxo).1 hx ⟨y, hy, z, hz, (sbtw_emb hu x y z).1 hb⟩

theorem mem_ends_embC (hu : u ≠ 0) (cf : Cf1) (x : ℝ) :
    emb a u x ∈ ends (embC a u cf) ↔ x ∈ ends1 cf := by
  rw [ends_embC hu, mem_image_emb hu]

theorem innerPts_embC (hu : u ≠ 0) (cf : Cf1) :
    innerPts (embC a u cf) = (inner1 cf).image (emb a u) := by
  rw [innerPts, inner1, occ_embC, ends_embC hu, Finset.image_sdiff_of_injOn]
  · exact (emb_inj hu).injOn
  · intro x hx
    simp only [ends1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact lo1_mem cf
    · exact hi1_mem cf

theorem filter_occ_embC (hu : u ≠ 0) (cf : Cf1) (p : Finset (Fin 3) → Prop) :
    (occ (embC a u cf)).filter (fun x => p (colsAt (embC a u cf) x)) =
      ((occ1 cf).filter fun x => p (colsAt1 cf x)).image (emb a u) := by
  rw [occ_embC, Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [colsAt_embC hu]

theorem num_embC (hu : u ≠ 0) (cf : Cf1) (c : Fin 3) : num (embC a u cf) c = num1 cf c := by
  unfold num num1
  rw [occ_embC, Finset.filter_image, card_image_emb hu]
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [colsAt_embC hu]

theorem centre_pair_emb (x y : ℝ) : centre ({emb a u x, emb a u y} : Finset P) = emb a u ((x + y) / 2) := by
  by_cases h : emb a u x = emb a u y
  · rw [h, Finset.pair_eq_singleton, centre_singleton]
    have : x = y ∨ u = 0 := by
      have h2 : (x - y) • u = 0 := by rw [← emb_sub, h, sub_self]
      rcases smul_eq_zero.1 h2 with h3 | h3
      · left; linarith
      · right; exact h3
    rcases this with rfl | hu0
    · congr 1; ring
    · simp [emb, hu0]
  · rw [centre, Finset.card_pair h, Finset.sum_pair h]
    simp only [emb]
    push_cast
    module

theorem mid_embC (hu : u ≠ 0) (cf : Cf1) : mid (embC a u cf) = emb a u (mid1 cf) := by
  rw [mid, ends_embC hu, ends1, Finset.image_insert, Finset.image_singleton, centre_pair_emb]; rfl

theorem centre_image_emb (hu : u ≠ 0) {s : Finset ℝ} (hs : s.Nonempty) :
    centre (s.image (emb a u)) = emb a u (avg1 s) := by
  rw [centre, card_image_emb hu, Finset.sum_image (fun x _ y _ h => emb_inj hu h), avg1]
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp only [emb, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_smul]
  rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul,
    show (↑s.card : ℝ)⁻¹ * ↑s.card = 1 from inv_mul_cancel₀ hc, one_smul]

theorem pE_embC (hu : u ≠ 0) (cf : Cf1) (h : (ePts1 cf).Nonempty) :
    pE (embC a u cf) = emb a u (pE1 cf) := by
  have h' : (occ (embC a u cf)).filter (fun x => cE ∈ colsAt (embC a u cf) x) =
      (ePts1 cf).image (emb a u) := by
    rw [occ_embC, Finset.filter_image, ePts1]
    congr 1
    apply Finset.filter_congr
    intro x _
    rw [colsAt_embC hu]
  unfold pE; rw [h', pE1]
  exact centre_image_emb hu h

/-! ## The nearest end -/

theorem nearSet_embC (hu0 : u ≠ 0) (cf : Cf1) (x : ℝ) :
    nearSet (embC a u cf) (emb a u x) =
      ((ends1 cf).filter fun e => ∀ e' ∈ ends1 cf, |x - e| ≤ |x - e'|).image (emb a u) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  rw [nearSet, ends_embC hu0, Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro e _
  simp only [Finset.forall_mem_image, dist_emb', mul_le_mul_iff_of_pos_right hn]

theorem two_centre_sub {N : Finset P} {A B c : P} (hN : N ⊆ {A, B}) (hc : c ∈ N) :
    (2 : ℝ) • centre N - c ∈ N := by
  by_cases hA : A ∈ N <;> by_cases hB : B ∈ N
  · have hN' : N = {A, B} := Finset.Subset.antisymm hN (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption)
    by_cases hAB : A = B
    · subst hAB; rw [hN', Finset.pair_eq_singleton] at hc ⊢
      rw [Finset.mem_singleton] at hc ⊢; subst hc; rw [centre_singleton]; module
    · rw [hN', centre, Finset.card_pair hAB, Finset.sum_pair hAB]
      rw [hN', Finset.mem_insert, Finset.mem_singleton] at hc
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hc with rfl | rfl
      · right; push_cast; module
      · left; push_cast; module
  · have hN' : N = {A} := Finset.Subset.antisymm (by
      intro z hz; have := hN hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd hz hB) (by simpa using hA)
    rw [hN'] at hc ⊢; rw [Finset.mem_singleton] at hc ⊢; subst hc; rw [centre_singleton]; module
  · have hN' : N = {B} := Finset.Subset.antisymm (by
      intro z hz; have := hN hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd hz hA
      · exact Finset.mem_singleton_self _) (by simpa using hB)
    rw [hN'] at hc ⊢; rw [Finset.mem_singleton] at hc ⊢; subst hc; rw [centre_singleton]; module
  · exfalso
    have := hN hc; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact hA hc
    · exact hB hc

/-- The nearest end chosen by `pn` on an embedded snapshot is the embedding of `pn1` for some bit. -/
theorem pn_embC (hu0 : u ≠ 0) (cf : Cf1) (i : Fin 3) (tb : Bool) :
    ∃ tb', pn (embC a u cf) i tb = emb a u (pn1 cf i tb') := by
  set N1 := (ends1 cf).filter fun e => ∀ e' ∈ ends1 cf, |(cf i).1 - e| ≤ |(cf i).1 - e'| with hN1
  have hN : nearSet (embC a u cf) (embC a u cf i).1 = N1.image (emb a u) := by
    rw [embC_fst]; exact nearSet_embC hu0 cf _
  -- the nearest set is not empty
  have hne1 : N1.Nonempty := by
    obtain ⟨e, he, hmin⟩ := (ends1 cf).exists_min_image (fun e => |(cf i).1 - e|)
      ⟨lo1 cf, by simp [ends1]⟩
    exact ⟨e, Finset.mem_filter.2 ⟨he, hmin⟩⟩
  have hne : (nearSet (embC a u cf) (embC a u cf i).1).Nonempty := by rw [hN]; exact hne1.image _
  -- `pn` lies in the nearest set
  have hsub : nearSet (embC a u cf) (embC a u cf i).1 ⊆ {emb a u (lo1 cf), emb a u (hi1 cf)} := by
    intro p hp
    rw [hN] at hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
    have := (Finset.mem_filter.1 he).1
    simp only [ends1, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> simp
  have hmem : pn (embC a u cf) i tb ∈ nearSet (embC a u cf) (embC a u cf i).1 := by
    unfold pn
    split
    swap; · contradiction
    cases tb
    · exact two_centre_sub hsub hne.choose_spec
    · exact hne.choose_spec
  rw [hN] at hmem
  obtain ⟨e, he, hpe⟩ := Finset.mem_image.1 hmem
  rw [← hpe]
  obtain ⟨he1, hmin⟩ := Finset.mem_filter.1 he
  have hx := mem_occ1 cf i
  have h1 := lo1_le cf hx; have h2 := le_hi1 cf hx
  have hlo := hmin (lo1 cf) (by simp [ends1]); have hhi := hmin (hi1 cf) (by simp [ends1])
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (cf i).1 - lo1 cf)] at hlo
  rw [abs_of_nonpos (by linarith : (cf i).1 - hi1 cf ≤ 0)] at hhi
  simp only [ends1, Finset.mem_insert, Finset.mem_singleton] at he1
  rcases he1 with rfl | rfl
  · refine ⟨true, ?_⟩
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (cf i).1 - lo1 cf)] at hhi
    unfold pn1; split_ifs with h3 h4 <;> first | rfl | linarith | simp_all
  · refine ⟨false, ?_⟩
    rw [abs_of_nonpos (by linarith : (cf i).1 - hi1 cf ≤ 0)] at hlo
    unfold pn1; split_ifs with h3 h4 <;> first | rfl | linarith | simp_all

/-! ## The bridge -/

theorem forall_occ_embC (hu : u ≠ 0) (cf : Cf1) (p : P → Finset (Fin 3) → Prop) :
    (∀ x ∈ occ (embC a u cf), p x (colsAt (embC a u cf) x)) ↔
      ∀ x ∈ occ1 cf, p (emb a u x) (colsAt1 cf x) := by
  rw [occ_embC, Finset.forall_mem_image]
  simp only [colsAt_embC hu]

theorem ePts1_ne_of_colset (cf : Cf1) (h : cE ∈ colset1 cf) : (ePts1 cf).Nonempty := by
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
  refine ⟨(cf j).1, Finset.mem_filter.2 ⟨mem_occ1 cf j, ?_⟩⟩
  exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, hj⟩

/-- **The bridge**: on a snapshot embedded in the plane, `lumi` is `lumi1` followed by the
embedding (for some tie bit). -/
theorem lumi_embC_of_pn (hu0 : u ≠ 0) (cf : Cf1) (i : Fin 3) {tb tb' : Bool}
    (hpn : pn (embC a u cf) i tb = emb a u (pn1 cf i tb')) :
    lumi (embC a u cf) i tb = ((lumi1 cf i tb').1, emb a u (lumi1 cf i tb').2) := by
  have hk := card_occ_embC (a := a) hu0 cf
  have hend := mem_ends_embC (a := a) hu0 cf (cf i).1
  have hnum := num_embC (a := a) hu0 cf
  have hmid := mid_embC (a := a) hu0 cf
  have hinner := innerPts_embC (a := a) hu0 cf
  have hends := ends_embC (a := a) hu0 cf
  have hSE : ((occ (embC a u cf)).filter fun x =>
      cS ∈ colsAt (embC a u cf) x ∨ cE ∈ colsAt (embC a u cf) x).card =
      ((occ1 cf).filter fun x => cS ∈ colsAt1 cf x ∨ cE ∈ colsAt1 cf x).card := by
    rw [occ_embC, Finset.filter_image, card_image_emb hu0]
    congr 1
    apply Finset.filter_congr
    intro x _
    rw [colsAt_embC hu0]
  have hA : (∀ x ∈ occ (embC a u cf), cS ∈ colsAt (embC a u cf) x → x ∈ ends (embC a u cf)) ↔
      (∀ x ∈ occ1 cf, cS ∈ colsAt1 cf x → x ∈ ends1 cf) := by
    rw [forall_occ_embC hu0 cf (fun x s => cS ∈ s → x ∈ ends (embC a u cf))]
    simp only [mem_ends_embC hu0]
  have hB : (∀ x ∈ innerPts (embC a u cf), colsAt (embC a u cf) x = {cE}) ↔
      (∀ x ∈ inner1 cf, colsAt1 cf x = {cE}) := by
    rw [hinner, Finset.forall_mem_image]; simp only [colsAt_embC hu0]
  have hC : (∀ x ∈ ends (embC a u cf), colsAt (embC a u cf) x = {cS}) ↔
      (∀ x ∈ ends1 cf, colsAt1 cf x = {cS}) := by
    rw [hends, Finset.forall_mem_image]; simp only [colsAt_embC hu0]
  have hD : (∀ x ∈ innerPts (embC a u cf), x = emb a u (mid1 cf)) ↔
      (∀ x ∈ inner1 cf, x = mid1 cf) := by
    rw [hinner, Finset.forall_mem_image]; simp only [(emb_inj hu0).eq_iff]
  have hF : (∀ x ∈ ends (embC a u cf), cE ∉ colsAt (embC a u cf) x) ↔
      (∀ x ∈ ends1 cf, cE ∉ colsAt1 cf x) := by
    rw [hends, Finset.forall_mem_image]; simp only [colsAt_embC hu0]
  by_cases hEn : (ePts1 cf).Nonempty
  · have hpE := pE_embC (a := a) hu0 cf hEn
    have hG : (emb a u (cf i).1 ≠ emb a u (pE1 cf)) ↔ ((cf i).1 ≠ pE1 cf) := (emb_inj hu0).ne_iff
    unfold lumi lumi1
    simp only [embC_fst, embC_snd]
    simp only [colset_embC, hk]
    simp only [hend]
    simp only [hnum]
    simp only [hmid]
    simp only [hSE]
    simp only [hA]
    simp only [hB]
    simp only [hC]
    simp only [hD]
    simp only [hF]
    simp only [hpE]
    simp only [hG]
    simp only [hpn]
    simp only [apply_ite (fun p : Fin 3 × ℝ => (p.1, emb a u p.2))]
    rfl
  · have hME : colset1 cf ≠ {cM, cE} := by
      intro h; apply hEn; apply ePts1_ne_of_colset; rw [h]; simp
    unfold lumi lumi1
    simp only [embC_fst, embC_snd]
    simp only [colset_embC, hk]
    simp only [hend]
    simp only [hnum]
    simp only [hmid]
    simp only [hSE]
    simp only [hA]
    simp only [hB]
    simp only [hC]
    simp only [hD]
    simp only [hF]
    simp only [hpn]
    simp only [hME, ite_false]
    simp only [apply_ite (fun p : Fin 3 × ℝ => (p.1, emb a u p.2))]
    rfl

theorem lumi_embC (hu : ‖u‖ = 1) (cf : Cf1) (i : Fin 3) (tb : Bool) :
    ∃ tb', lumi (embC a u cf) i tb = ((lumi1 cf i tb').1, emb a u (lumi1 cf i tb').2) := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  obtain ⟨tb', hpn⟩ := pn_embC (a := a) hu0 cf i tb
  exact ⟨tb', lumi_embC_of_pn hu0 cf i hpn⟩

end MobilityMatters.Survey.Gathering.Nakai
