module

public import MobilityMatters.Survey.Gathering.NakaiGather
public import MobilityMatters.Survey.Gathering.TwoColourAwareNative

@[expose] public section

/-!
# Nakai et al., three robots: the rule commutes with chirality frames

`proof/gathering-lights-async.md` §8, step 4.  A robot computes `out4` on its snapshot in its own
frame (a similarity without reflection: rotation `R` with `det R = 1`, positive scale, any origin).
**`out4_frame`**: the outcome, read back in global coordinates, is `out4` of the global snapshot, for
some tie bit.  On a triangle the orientation keeps its sign, distances scale, centres map; on a line
the one-dimensional bridge `lumi_embC_of_pn` is used twice, on the two embeddings of the same
coordinates.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical MobilityMatters.Plane
open MobilityMatters.Variants.Gathering.ThreeColourWitness
open MobilityMatters.Survey.Gathering.TwoColourAwareNative MobilityMatters.Survey.Gathering.ThreeColourGeometry

set_option linter.unusedSectionVars false

/-! ## Nearest ends, for every bit -/

theorem two_centre_cover {N : Finset P} {A B c e : P} (hN : N ⊆ {A, B}) (hc : c ∈ N) (he : e ∈ N) :
    e = c ∨ e = (2 : ℝ) • centre N - c := by
  have hA : ∀ z ∈ N, z = A ∨ z = B := fun z hz => by
    have := hN hz; simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  by_cases hec : e = c
  · exact Or.inl hec
  · right
    have hN' : N = {c, e} := by
      apply Finset.Subset.antisymm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hA z hz with rfl | rfl <;> rcases hA c hc with h1 | h1 <;> rcases hA e he with h2 | h2 <;>
          first | exact Or.inl h1.symm | exact Or.inr h2.symm | (exfalso; exact hec (h2.trans h1.symm))
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
    rw [hN', centre, Finset.card_pair (Ne.symm hec), Finset.sum_pair (Ne.symm hec)]
    push_cast; module

variable {a u : P}

theorem pn1_near (cf : Cf1) (i : Fin 3) (b : Bool) :
    pn1 cf i b ∈ (ends1 cf).filter fun e => ∀ e' ∈ ends1 cf, |(cf i).1 - e| ≤ |(cf i).1 - e'| := by
  have hx := mem_occ1 cf i
  have h1 := lo1_le cf hx; have h2 := le_hi1 cf hx
  rw [Finset.mem_filter]
  unfold pn1
  simp only [ends1, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (cf i).1 - lo1 cf),
    abs_of_nonpos (by linarith : (cf i).1 - hi1 cf ≤ 0)]
  split_ifs with e1 e2 e3 <;> simp only [true_or, or_true, true_and] <;>
    first
    | (rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (cf i).1 - lo1 cf)]; constructor <;> linarith)
    | (rw [abs_of_nonpos (by linarith : (cf i).1 - hi1 cf ≤ 0)]; constructor <;> linarith)

/-- Every nearest end is taken for some bit. -/
theorem pn_embC_surj (hu0 : u ≠ 0) (cf : Cf1) (i : Fin 3) (tb' : Bool) :
    ∃ tb, pn (embC a u cf) i tb = emb a u (pn1 cf i tb') := by
  set N1 := (ends1 cf).filter fun e => ∀ e' ∈ ends1 cf, |(cf i).1 - e| ≤ |(cf i).1 - e'|
  have hN : nearSet (embC a u cf) (embC a u cf i).1 = N1.image (emb a u) := by
    rw [embC_fst]; exact nearSet_embC hu0 cf _
  have hmem : emb a u (pn1 cf i tb') ∈ nearSet (embC a u cf) (embC a u cf i).1 := by
    rw [hN]; exact Finset.mem_image_of_mem _ (pn1_near cf i tb')
  have hne : (nearSet (embC a u cf) (embC a u cf i).1).Nonempty := ⟨_, hmem⟩
  have hsub : nearSet (embC a u cf) (embC a u cf i).1 ⊆ {emb a u (lo1 cf), emb a u (hi1 cf)} := by
    intro p hp
    rw [hN] at hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
    have := (Finset.mem_filter.1 he).1
    simp only [ends1, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> simp
  rcases two_centre_cover hsub hne.choose_spec hmem with h | h
  · refine ⟨true, ?_⟩; unfold pn; rw [dif_pos hne]; exact h.symm
  · refine ⟨false, ?_⟩; unfold pn; rw [dif_pos hne]; exact h.symm

theorem lumi_embC_surj (hu0 : u ≠ 0) (cf : Cf1) (i : Fin 3) (tb' : Bool) :
    ∃ tb, lumi (embC a u cf) i tb = ((lumi1 cf i tb').1, emb a u (lumi1 cf i tb').2) := by
  obtain ⟨tb, h⟩ := pn_embC_surj (a := a) hu0 cf i tb'
  exact ⟨tb, lumi_embC_of_pn hu0 cf i h⟩

theorem lumi_embC_gen (hu0 : u ≠ 0) (cf : Cf1) (i : Fin 3) (tb : Bool) :
    ∃ tb', lumi (embC a u cf) i tb = ((lumi1 cf i tb').1, emb a u (lumi1 cf i tb').2) := by
  obtain ⟨tb', h⟩ := pn_embC (a := a) hu0 cf i tb
  exact ⟨tb', lumi_embC_of_pn hu0 cf i h⟩

/-! ## A frame as an affine map -/

/-- The linear part of the local coordinates of a frame. -/
noncomputable def frameLin (F : Frame) : P →ₗ[ℝ] P where
  toFun v := WithLp.toLp (2 : ENNReal) (F.scale • F.R.mulVec v.ofLp)
  map_add' := by
    intro x y
    apply WithLp.ofLp_injective
    simp [WithLp.ofLp_add, Matrix.mulVec_add]
    constructor <;> ring
  map_smul' := by
    intro r x
    apply WithLp.ofLp_injective
    simp [WithLp.ofLp_smul, Matrix.mulVec_smul]
    constructor <;> ring

theorem toLocal_eq (F : Frame) (x : P) : F.toLocal x = frameLin F (x - F.origin) := rfl

theorem toLocal_sub (F : Frame) (x y : P) : F.toLocal x - F.toLocal y = frameLin F (x - y) := by
  rw [toLocal_eq, toLocal_eq, ← map_sub]; congr 1; abel

theorem toLocal_line (F : Frame) (a u : P) (x : ℝ) :
    F.toLocal (a + x • u) = F.toLocal a + x • frameLin F u := by
  rw [← map_smul, ← sub_eq_iff_eq_add', toLocal_sub]; congr 1; abel

theorem frameLin_ne (F : Frame) {u : P} (hu : u ≠ 0) : frameLin F u ≠ 0 := by
  intro h
  apply hu
  have h2 : F.toLocal (F.origin + u) = F.toLocal F.origin := by
    rw [toLocal_eq, toLocal_eq, add_sub_cancel_left, h, sub_self, map_zero]
  have := toLocal_injective F h2
  simpa using this

theorem cross_frameLin (F : Frame) (v w : P) :
    cross (frameLin F v) (frameLin F w) = F.scale ^ 2 * F.R.det * cross v w := by
  simp only [cross, frameLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.det_fin_two]
  simp only [PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

theorem orient_toLocal (F : Frame) (hdet : F.R.det = 1) (x y z : P) :
    orient (F.toLocal x) (F.toLocal y) (F.toLocal z) = F.scale ^ 2 * orient x y z := by
  unfold orient
  rw [toLocal_sub, toLocal_sub, cross_frameLin, hdet, mul_one]

theorem centre_toLocal (F : Frame) {s : Finset P} (hs : s.Nonempty) :
    centre (s.image F.toLocal) = F.toLocal (centre s) := by
  have := centre_frame F s hs
  rw [← this, F.toLocal_toGlobal]

/-! ## The rule in a frame -/

/-- A snapshot read in the frame `F`. -/
def cfLoc (F : Frame) (cf : Cf) : Cf := fun j => (F.toLocal (cf j).1, (cf j).2)

section Loc

variable (F : Frame) (hdet : F.R.det = 1) (cf : Cf)
include hdet

theorem orient_loc : orient (cfLoc F cf 0).1 (cfLoc F cf 1).1 (cfLoc F cf 2).1 =
    F.scale ^ 2 * orient (cf 0).1 (cf 1).1 (cf 2).1 := orient_toLocal F hdet _ _ _

theorem onLine_loc : OnLine (cfLoc F cf) ↔ OnLine cf := by
  unfold OnLine; rw [orient_loc F hdet]
  have : F.scale ^ 2 ≠ 0 := pow_ne_zero _ F.scale_pos.ne'
  constructor
  · intro h; exact (mul_eq_zero.1 h).resolve_left this
  · intro h; rw [h, mul_zero]

theorem pos_loc : 0 < orient (cfLoc F cf 0).1 (cfLoc F cf 1).1 (cfLoc F cf 2).1 ↔
    0 < orient (cf 0).1 (cf 1).1 (cf 2).1 := by
  rw [orient_loc F hdet]; exact mul_pos_iff_of_pos_left (pow_pos F.scale_pos 2)

theorem nx_loc (i : Fin 3) : nx (cfLoc F cf) i = nx cf i := by simp only [nx, pos_loc F hdet]
theorem pv_loc (i : Fin 3) : pv (cfLoc F cf) i = pv cf i := by simp only [pv, pos_loc F hdet]

theorem len_loc (i : Fin 3) : len (cfLoc F cf) i = F.scale * len cf i := by
  unfold len; rw [nx_loc F hdet]; exact Frame.dist_toLocal F _ _

theorem isMinE_loc (i : Fin 3) : IsMinE (cfLoc F cf) i ↔ IsMinE cf i := by
  unfold IsMinE; simp only [len_loc F hdet]
  exact forall_congr' fun j => mul_le_mul_iff_of_pos_left F.scale_pos

theorem chosen_loc (i : Fin 3) : Chosen (cfLoc F cf) i ↔ Chosen cf i := by
  unfold Chosen; rw [isMinE_loc F hdet, pv_loc F hdet, isMinE_loc F hdet]

theorem equi_loc : Equi (cfLoc F cf) ↔ Equi cf := by
  unfold Equi; simp only [len_loc F hdet]
  have h := F.scale_pos.ne'
  constructor
  · rintro ⟨a, b⟩; exact ⟨mul_left_cancel₀ h a, mul_left_cancel₀ h b⟩
  · rintro ⟨a, b⟩; rw [a, b]; exact ⟨rfl, rfl⟩

theorem centroid_loc : centroid (cfLoc F cf) = F.toLocal (centroid cf) := by
  unfold centroid cfLoc
  simp only [toLocal_eq]
  rw [← map_add, ← map_add, ← map_smul]; congr 1; module

theorem electDest_loc (i : Fin 3) : electDest (cfLoc F cf) i = F.toLocal (electDest cf i) := by
  unfold electDest
  simp only [equi_loc F hdet, chosen_loc F hdet, pv_loc F hdet, centroid_loc F hdet]
  split_ifs <;> rfl

theorem simTri_loc (i : Fin 3) :
    simTri (cfLoc F cf) i = ((simTri cf i).1, F.toLocal (simTri cf i).2) := by
  have hH : ∀ k, Has (cfLoc F cf) k ↔ Has cf k := fun k => Iff.rfl
  have hne : electDest (cfLoc F cf) i ≠ (cfLoc F cf i).1 ↔ electDest cf i ≠ (cf i).1 := by
    rw [electDest_loc F hdet]; exact (toLocal_injective F).ne_iff
  unfold simTri
  simp only [hH, hne]
  simp only [electDest_loc F hdet]
  split_ifs <;> rfl

end Loc

/-- On a line, a snapshot is the embedding of coordinates. -/
theorem onLine_rep {cf : Cf} (hL : OnLine cf) :
    ∃ (a u : P) (cf1 : Cf1), u ≠ 0 ∧ cf = embC a u cf1 := by
  by_cases hall : ∀ k, (cf k).1 = (cf 0).1
  · refine ⟨(cf 0).1, EuclideanSpace.single 0 1, fun k => (0, (cf k).2), ?_, ?_⟩
    · intro h; have := congrArg (fun v : P => v 0) h; simp at this
    · funext k; exact Prod.ext (by simp [embC, emb, hall k]) rfl
  · push_neg at hall
    obtain ⟨j, hj⟩ := hall
    have hv : (cf j).1 - (cf 0).1 ≠ 0 := sub_ne_zero.2 hj
    have h0j : (0 : Fin 3) ≠ j := by intro e; rw [← e] at hj; exact hj rfl
    have hpar : ∀ k, ∃ t : ℝ, (cf k).1 = (cf 0).1 + t • ((cf j).1 - (cf 0).1) := by
      intro k
      have hor : orient (cf 0).1 (cf j).1 (cf k).1 = 0 := by
        by_cases hk0 : k = 0
        · subst hk0; unfold orient cross; simp only [sub_self, PiLp.zero_apply]; ring
        · by_cases hkj : k = j
          · subst hkj; unfold orient cross; ring
          · exact (onLine_iff_perm cf h0j (Ne.symm hkj) (Ne.symm hk0)).1 hL
      obtain ⟨t, ht⟩ := parallel_of_cross hv hor
      exact ⟨t, by rw [← ht]; abel⟩
    choose t ht using hpar
    exact ⟨(cf 0).1, (cf j).1 - (cf 0).1, fun k => (t k, (cf k).2), hv,
      funext fun k => Prod.ext (ht k) rfl⟩

/-- **The rule commutes with chirality frames**, up to the tie bit. -/
theorem out4_frame (F : Frame) (hdet : F.R.det = 1) (cf : Cf) (i : Fin 3) (b : Bool) :
    ∃ b', out4 (cfLoc F cf) i b = ((out4 cf i b').1, F.toLocal (out4 cf i b').2) := by
  by_cases hL : OnLine cf
  · rw [out4, if_pos ((onLine_loc F hdet cf).2 hL)]
    obtain ⟨a, u, cf1, hu, rfl⟩ := onLine_rep hL
    have hloc : cfLoc F (embC a u cf1) = embC (F.toLocal a) (frameLin F u) cf1 := by
      funext k; simp only [cfLoc, embC, emb]; rw [toLocal_line]
    rw [hloc]
    obtain ⟨b1, hb1⟩ := lumi_embC_gen (a := F.toLocal a) (frameLin_ne F hu) cf1 i b
    obtain ⟨b', hb'⟩ := lumi_embC_surj (a := a) hu cf1 i b1
    refine ⟨b', ?_⟩
    rw [out4, if_pos hL, hb1, hb']
    simp only [emb]; rw [toLocal_line]
  · refine ⟨b, ?_⟩
    rw [out4, if_neg (fun h => hL ((onLine_loc F hdet cf).1 h)), out4, if_neg hL]
    exact simTri_loc F hdet cf i

end MobilityMatters.Survey.Gathering.Nakai
