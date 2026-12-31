module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import Mathlib.Analysis.Convex.Side
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Anchor

@[expose] public section

/-!
# Phase 2, round 2 (hub task #2073 split): two seen stationary robots on the side line flank every crossing

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `dc_flank` | PROVED (given crossing bounds and the side condition) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- A non-scout robot `j` of the layout `D` is still at its input position `p j` in round 2 of the state, and its light is not `2`. -/
private theorem flank_state_stationary {k : ℕ} {p : Fin k → P} (D : Phase2Layout p)
    {j : Fin k} (hj : ¬ D.scout j) : (D.state 2 j).1 = p j ∧ (D.state 2 j).2 ≠ 2 := by
  classical
  by_cases hc : j ∈ D.corners <;> simp [Phase2Layout.state, hc, hj]

/-- A scout `j` moves in round 2 perpendicular to its side edge: its coordinate along the side edge is unchanged, and its height above the edge equals `D.scoutHeight j`. -/
private theorem flank_state_scout {k : ℕ} {p : Fin k → P} (D : Phase2Layout p)
    {j : Fin k} (hj : D.scout j) :
    (D.sideEdge j).along (D.state 2 j).1 = (D.sideEdge j).along (p j) ∧
      (D.sideEdge j).height (D.state 2 j).1 = D.scoutHeight j := by
  classical
  have hq : (D.state 2 j).1 = p j + D.scoutHeight j • (D.sideEdge j).n := by
    simp [Phase2Layout.state, hj.1, hj]
  rw [hq]
  constructor
  · unfold Phase2Edge.along
    rw [show p j + D.scoutHeight j • (D.sideEdge j).n - p (D.sideEdge j).a =
      (p j - p (D.sideEdge j).a) + D.scoutHeight j • (D.sideEdge j).n by abel]
    simp [inner_add_right, inner_smul_right, (D.sideEdge j).orthogonal]
  · rw [an_normal_shift, (sc_side D hj.1).1, real_inner_self_eq_norm_sq, (D.sideEdge j).unit_n]
    ring

/-- Two robots `j` and `l` lying on the line of the edge `e` (height `0`) are at distance `|e.along (p j) - e.along (p l)|`. -/
private theorem flank_dist {k : ℕ} {p : Fin k → P} (e : Phase2Edge p)
    {j l : Fin k} (hj : e.height (p j) = 0) (hl : e.height (p l) = 0) :
    dist (p j) (p l) = |e.along (p j) - e.along (p l)| := by
  rw [dist_eq_norm, sc_rel e (p j) (p l), hj, hl, sub_zero, zero_smul, add_zero,
    norm_smul, Real.norm_eq_abs, e.unit_u, mul_one]

/-- If `r` is the only non-corner robot near `i` (hypothesis `h`), then `scEg D i j` equals `|scXg D i j - scXg D i r| + |scXg D i r|` for every `j`. -/
private theorem flank_extra_single {k : ℕ} {p : Fin k → P} (D : Phase2Layout p)
    (i r : Fin k) (h : ∀ l, D.near i l ∧ l ∉ D.corners ↔ l = r) (j : Fin k) :
    scEg D i j = |scXg D i j - scXg D i r| + |scXg D i r| := by
  classical
  simp [scEg, h]

/-- A scout `i` whose round-2 position lies strictly above its side edge, with every scout that starts inside staying inside, sees in direction `s = ±1` along the edge a non-scout robot `J` on the edge line, strictly ahead of `i` in that direction, in the opaque-visibility sense on the round-2 positions. -/
private theorem flank_seen_forward {k : ℕ} {p : Fin k → P} (D : Phase2Layout p)
    (i : Fin k) (hi : D.scout i)
    (hpos : 0 < (D.sideEdge i).height (D.state 2 i).1)
    (hinside : ∀ r, D.scout r → (D.sideEdge i).height (p r) < 0 →
      (D.sideEdge i).height (D.state 2 r).1 < 0)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ J, ¬ D.scout J ∧ (D.sideEdge i).height (p J) = 0 ∧
      s * (D.sideEdge i).along (p i) < s * (D.sideEdge i).along (p J) ∧
      SeesOpaque (fun l => (D.state 2 l).1) i J := by
  classical
  let e := D.sideEdge i
  let x := fun z : P => s * e.along z
  let q := fun l => (D.state 2 l).1
  have h0 : e.height (p i) = 0 := (sc_side D hi.1).1
  have hsign : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hcoord (u v : P) (a b : ℝ) (hab : a + b = 1) :
      x (a • u + b • v) = a * x u + b * x v := by
    dsimp [x]
    rw [an_along_comb _ _ _ _ _ hab]
    ring
  have heq (j l : Fin k) (hj : e.height (p j) = 0) (hl : e.height (p l) = 0)
      (h : x (p j) = x (p l)) : j = l := by
    have hx : e.along (p j) = e.along (p l) := mul_left_cancel₀ hsign h
    apply sc_inj D
    rw [an_on_line e _ hj, an_on_line e _ hl, hx]
  have hopen (j l m : Fin k) (hj : e.height (p j) = 0) (hl : e.height (p l) = 0)
      (hm : e.height (p m) = 0) (hjl : x (p j) < x (p l)) (hlm : x (p l) < x (p m)) :
      p l ∈ openSegment ℝ (p j) (p m) := by
    apply an_open_line' e _ _ _ hl hj hm
    rcases hs with hs | hs
    · left
      simpa [x, hs] using And.intro hjl hlm
    · right
      simpa [x, hs] using And.intro hlm hjl
  have hdist (j l : Fin k) (hj : e.height (p j) = 0) (hl : e.height (p l) = 0)
      (h : x (p j) < x (p l)) : dist (p j) (p l) = x (p l) - x (p j) := by
    rw [flank_dist e hj hl]
    rcases hs with hs | hs
    · simp only [x, hs, one_mul] at h ⊢
      rw [abs_of_neg (sub_neg.mpr h)]
      ring
    · simp only [x, hs, neg_mul, one_mul] at h ⊢
      rw [abs_of_pos (by linarith : 0 < e.along (p j) - e.along (p l))]
      ring
  have hda := sc_edge_a e
  have hdb := sc_edge_b e
  have hends : e.a ∈ D.corners ∧ e.b ∈ D.corners := D.ends (D.edgeAt i)
  obtain ⟨L, R, hLc, hRc, hL0, hR0, hcorners, hinterior⟩ :
      ∃ L R : Fin k, L ∈ D.corners ∧ R ∈ D.corners ∧
        e.height (p L) = 0 ∧ e.height (p R) = 0 ∧
        (∀ j, j ∈ D.corners → e.height (p j) = 0 → j = L ∨ j = R) ∧
        (∀ j, j ∉ D.corners → e.height (p j) = 0 → x (p L) < x (p j) ∧ x (p j) < x (p R)) := by
    have hc (j : Fin k) (hj : j ∈ D.corners) (hz : e.height (p j) = 0) : j = e.a ∨ j = e.b :=
      (D.corner_on_edge (D.edgeAt i) j hj).1 hz
    have hI (j : Fin k) (hj : j ∉ D.corners) (hz : e.height (p j) = 0) :
        0 < e.along (p j) ∧ e.along (p j) < e.length := by
      have he := an_sideEdge_eq D (an_edgeAt D (D.edgeAt i) j hj hz)
      have := (sc_side D hj).2
      rwa [he] at this
    rcases hs with hs | hs
    · refine ⟨e.a, e.b, hends.1, hends.2, hda.2, hdb.2, hc, ?_⟩
      intro j hj hz
      simpa [x, hs, hda.1, hdb.1] using hI j hj hz
    · refine ⟨e.b, e.a, hends.2, hends.1, hdb.2, hda.2, fun j hj hz => (hc j hj hz).symm, ?_⟩
      intro j hj hz
      have h := hI j hj hz
      simp [x, hs, hda.1, hdb.1]
      exact ⟨h.2, h.1⟩
  obtain ⟨hLi, hiR⟩ := hinterior i hi.1 h0
  let S := Finset.univ.filter fun j => ¬ D.scout j ∧ e.height (p j) = 0 ∧ x (p i) < x (p j)
  have hS (j : Fin k) : j ∈ S ↔ ¬ D.scout j ∧ e.height (p j) = 0 ∧ x (p i) < x (p j) := by
    simp [S]
  obtain ⟨J, hJS, hmin⟩ := S.exists_min_image (fun j => x (p j))
    ⟨R, (hS R).2 ⟨fun h => h.1 hRc, hR0, hiR⟩⟩
  obtain ⟨hJs, hJ0, hiJ⟩ := (hS J).1 hJS
  refine ⟨J, hJs, hJ0, hiJ, ?_⟩
  intro r hri hrJ hr
  change q r ∈ openSegment ℝ (q i) (q J) at hr
  obtain ⟨a, b, ha, hb, hab, hqr⟩ := hr
  have hqi := flank_state_scout D hi
  have hqJ : q J = p J := (flank_state_stationary D hJs).1
  have hhr : e.height (q r) = a * e.height (q i) := by
    rw [← hqr, an_height_comb _ _ _ _ _ hab, hqJ, hJ0, mul_zero, add_zero]
  have hrpos : 0 < e.height (q r) := by rw [hhr]; exact mul_pos ha hpos
  have hrs : D.scout r := by
    by_contra hn
    rw [show q r = p r from (flank_state_stationary D hn).1] at hrpos
    exact (not_lt_of_ge (e.supports r)) hrpos
  have hr0 : e.height (p r) = 0 :=
    (e.supports r).eq_of_not_lt fun h => (not_lt_of_ge hrpos.le) (hinside r hrs h)
  have her : D.sideEdge r = e := an_sideEdge_eq D (an_edgeAt D (D.edgeAt i) r hrs.1 hr0)
  have hqrc := flank_state_scout D hrs
  rw [her] at hqrc
  have hxi : x (q i) = x (p i) := congrArg (s * ·) hqi.1
  have hxr : x (q r) = x (p r) := congrArg (s * ·) hqrc.1
  have hxmix : x (p r) = a * x (p i) + b * x (p J) := by
    rw [← hxr, ← hqr, hcoord _ _ _ _ hab, hxi, hqJ]
  have hir : x (p i) < x (p r) := by
    nlinarith only [hxmix, mul_pos hb (sub_pos.mpr hiJ), congrArg (fun t : ℝ => t * x (p i)) hab]
  have hrj : x (p r) < x (p J) := by
    nlinarith only [hxmix, mul_pos ha (sub_pos.mpr hiJ), congrArg (fun t : ℝ => t * x (p J)) hab]
  obtain ⟨hrL, hrR⟩ := hinterior r hrs.1 hr0
  have hnear_blocks (v w l : Fin k) (hvw : D.near v w)
      (hlv : l ≠ v) (hlw : l ≠ w) (h : p l ∈ openSegment ℝ (p v) (p w)) : False :=
    hvw.2.2 l hlv hlw h
  have hirL : D.near i L := by
    obtain ⟨c, hc, hnear⟩ := hi.2
    rcases hcorners c hc hnear.2.1 with h | h
    · simpa only [h] using hnear
    · rw [h] at hnear
      exact (hnear_blocks i R r hnear hri (by intro h; exact hrs.1 (h ▸ hRc))
        (hopen i r R h0 hr0 hR0 hir hrR)).elim
  have hrrR : D.near r R := by
    obtain ⟨c, hc, hnear⟩ := hrs.2
    have hc0 := hnear.2.1
    rw [her] at hc0
    rcases hcorners c hc hc0 with h | h
    · rw [h] at hnear
      exact (hnear_blocks r L i hnear hri.symm (by intro h; exact hi.1 (h ▸ hLc))
        (openSegment_symm ℝ (p L) (p r) ▸ hopen L i r hL0 h0 hr0 hLi hir)).elim
    · simpa only [h] using hnear
  have hJR : J = R := by
    rcases hcorners J (by
      by_contra hnc
      have hJR := (hinterior J hnc hJ0).2
      exact hnear_blocks r R J hrrR hrJ.symm (by intro h; simp [h] at hJR)
        (hopen r J R hr0 hJ0 hR0 hrj hJR)) hJ0 with h | h
    · rw [h] at hiJ
      exact (lt_asymm hiJ hLi).elim
    · exact h
  subst J
  have hmid (l : Fin k) (hl0 : e.height (p l) = 0)
      (hil : x (p i) < x (p l)) (hlr : x (p l) < x (p r)) : False := by
    have hli : l ≠ i := by intro h; simp [h] at hil
    have hlr' : l ≠ r := by intro h; simp [h] at hlr
    have hls : ¬ D.scout l := by
      intro h
      obtain ⟨c, hc, hnear⟩ := h.2
      have hc0 := hnear.2.1
      rw [an_sideEdge_eq D (an_edgeAt D (D.edgeAt i) l h.1 hl0)] at hc0
      rcases hcorners c hc hc0 with h | h
      · rw [h] at hnear
        exact hnear_blocks l L i hnear hli.symm (by intro h'; exact hi.1 (h' ▸ hLc))
          (openSegment_symm ℝ (p L) (p l) ▸ hopen L i l hL0 h0 hl0 hLi hil)
      · rw [h] at hnear
        exact hnear_blocks l R r hnear hlr'.symm (by intro h'; exact hrs.1 (h' ▸ hRc))
          (hopen l r R hl0 hr0 hR0 hlr hrR)
    have := hmin l ((hS l).2 ⟨hls, hl0, hil⟩)
    exact (not_lt_of_ge this) (hlr.trans hrR)
  have hall (l : Fin k) (hl0 : e.height (p l) = 0) : l = L ∨ l = i ∨ l = r ∨ l = R := by
    by_cases hc : l ∈ D.corners
    · rcases hcorners l hc hl0 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    obtain ⟨hLl, hlR⟩ := hinterior l hc hl0
    rcases lt_trichotomy (x (p l)) (x (p i)) with h | h | h
    · exact (hnear_blocks i L l hirL (by intro he; simp [he] at h)
        (fun he => hc (he ▸ hLc))
        (openSegment_symm ℝ (p L) (p i) ▸ hopen L l i hL0 hl0 h0 hLl h)).elim
    · exact Or.inr (Or.inl (heq l i hl0 h0 h))
    rcases lt_trichotomy (x (p l)) (x (p r)) with h' | h' | h'
    · exact (hmid l hl0 h h').elim
    · exact Or.inr (Or.inr (Or.inl (heq l r hl0 hr0 h')))
    · exact (hnear_blocks r R l hrrR (by intro he; simp [he] at h')
        (fun he => hc (he ▸ hRc)) (hopen r l R hr0 hl0 hR0 h' hlR)).elim
  have hirNear : D.near i r := by
    refine ⟨hri.symm, hr0, ?_⟩
    intro l hli hlr hm
    obtain ⟨c, d, hc, hd, hcd, hl⟩ := hm
    have hl0 : e.height (p l) = 0 := by
      rw [← hl, an_height_comb _ _ _ _ _ hcd, h0, hr0]
      ring
    have hx : x (p l) = c * x (p i) + d * x (p r) := by rw [← hl, hcoord _ _ _ _ hcd]
    apply hmid l hl0
    · nlinarith only [hx, mul_pos hd (sub_pos.mpr hir), congrArg (fun t : ℝ => t * x (p i)) hcd]
    · nlinarith only [hx, mul_pos hc (sub_pos.mpr hir), congrArg (fun t : ℝ => t * x (p r)) hcd]
  have hriNear : D.near r i := ⟨hri, her.symm ▸ h0, an_sees_symm p hirNear.2.2⟩
  have hrNear (l : Fin k) (hl : D.near r l) : l = i ∨ l = R := by
    have hl0 := hl.2.1
    rw [her] at hl0
    rcases hall l hl0 with h | h | h | h
    · subst l
      exact (hnear_blocks r L i hl hri.symm (by intro he; exact hi.1 (he ▸ hLc))
        (openSegment_symm ℝ (p L) (p r) ▸ hopen L i r hL0 h0 hr0 hLi hir)).elim
    · exact Or.inl h
    · exact (hl.1 h.symm).elim
    · exact Or.inr h
  have hsingleI (l : Fin k) : D.near i l ∧ l ∉ D.corners ↔ l = r := by
    constructor
    · rintro ⟨hn, hc⟩
      rcases hall l hn.2.1 with h | h | h | h
      · exact (hc (h ▸ hLc)).elim
      · exact (hn.1 h.symm).elim
      · exact h
      · exact (hc (h ▸ hRc)).elim
    · rintro rfl
      exact ⟨hirNear, hrs.1⟩
  have hsingleR (l : Fin k) : D.near r l ∧ l ∉ D.corners ↔ l = i := by
    constructor
    · rintro ⟨hn, hc⟩
      exact (hrNear l hn).resolve_right fun h => hc (h ▸ hRc)
    · rintro rfl
      exact ⟨hriNear, hi.1⟩
  let B := x (p r) - x (p i)
  let C := x (p R) - x (p r)
  have hB : 0 < B := sub_pos.mpr hir
  have hC : 0 < C := sub_pos.mpr hrR
  have hdB : dist (p i) (p r) = B := hdist i r h0 hr0 hir
  have hdC : dist (p r) (p R) = C := hdist r R hr0 hR0 hrR
  let G := fun m => sInf {d : ℝ | ∃ j, D.near m j ∧ d = dist (p m) (p j)}
  let F := fun m => sInf {v : ℝ | ∃ j, 0 < scYg D m j ∧
    v = scYg D m j / (2 * (scYg D m j + |scXg D m j| + scEg D m j))}
  have hF : F i = F r := by
    have hy (j : Fin k) : scYg D i j = scYg D r j := by simp [scYg, her, e]
    have hx (j : Fin k) : |scXg D i j| + scEg D i j = |scXg D r j| + scEg D r j := by
      rw [flank_extra_single D i r hsingleI, flank_extra_single D r i hsingleR]
      unfold scXg
      rw [her]
      rw [show e.along (p j) - e.along (p i) - (e.along (p r) - e.along (p i)) =
        e.along (p j) - e.along (p r) by ring,
        show e.along (p j) - e.along (p r) - (e.along (p i) - e.along (p r)) =
        e.along (p j) - e.along (p i) by ring,
        abs_sub_comm (e.along (p r)) (e.along (p i))]
      ring
    change sInf _ = sInf _
    congr 1
    ext v
    change (∃ j, 0 < scYg D i j ∧ v = _) ↔ (∃ j, 0 < scYg D r j ∧ v = _)
    have hden (j : Fin k) : scYg D r j + |scXg D i j| + scEg D i j =
        scYg D r j + |scXg D r j| + scEg D r j := by linarith only [hx j]
    simp only [hy, hden]
  have hGi : G i ≤ B := by
    apply csInf_le
    · exact ⟨0, by rintro _ ⟨j, -, rfl⟩; exact dist_nonneg⟩
    · exact ⟨r, hirNear, hdB.symm⟩
  have hGr : min B C ≤ G r := by
    apply le_csInf
    · exact ⟨C, R, hrrR, hdC.symm⟩
    · rintro _ ⟨l, hl, rfl⟩
      rcases hrNear l hl with rfl | rfl
      · rw [dist_comm, hdB]
        exact min_le_left _ _
      · rw [hdC]
        exact min_le_right _ _
  have hFi : 0 ≤ F i := by
    apply Real.sInf_nonneg
    rintro _ ⟨j, hj, rfl⟩
    have := sc_Eg_nonneg D i j
    positivity
  rw [hqi.2, sc_scoutHeight] at hhr
  change e.height (q r) = a * (G i * F i) at hhr
  rw [hqrc.2, sc_scoutHeight] at hhr
  change G r * F r = a * (G i * F i) at hhr
  rw [← hF] at hhr
  have hFp : 0 < F i := by
    by_contra! hn
    have hz := le_antisymm hn hFi
    rw [hqrc.2, sc_scoutHeight] at hrpos
    change 0 < G r * F r at hrpos
    rw [← hF, hz, mul_zero] at hrpos
    exact (lt_irrefl 0) hrpos
  have hle : G r ≤ a * B := by
    apply le_of_mul_le_mul_right _ hFp
    rw [hhr, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGi hFi) ha.le
  have hCmix : C = a * (B + C) := by
    dsimp [B, C]
    nlinarith only [hxmix, congrArg (fun t : ℝ => t * x (p R)) hab]
  have haB : a * B < B := by
    nlinarith only [mul_pos hb hB, congrArg (fun t : ℝ => t * B) hab]
  have haC : a * B < C := by
    calc
      a * B < a * B + a * C := lt_add_of_pos_right _ (mul_pos ha hC)
      _ = C := by rw [← mul_add, ← hCmix]
  exact (not_lt_of_ge (hGr.trans hle)) (lt_min haB haC)

/-- Flank lemma (Sharma et al. 2016, pp. 332, 339–342): given the crossing bounds `hcross` and the side condition `hinside`, every scout `i` sees in round 2 two distinct non-scout robots `j1`, `j2` on its side-edge line (neither with light `2`), and every segment from its round-2 position to a robot below the edge crosses the edge line inside the segment between `p j1` and `p j2`. -/
theorem dc_flank {k : ℕ} {p : Fin k → P} (D : Phase2Layout p)
    (hcross : ∀ m, D.scout m → 0 < (D.sideEdge m).height (D.state 2 m).1 ∧
      ∀ j, (D.sideEdge m).height (p j) < 0 → ∀ X ∈ segment ℝ (D.state 2 m).1 (p j),
        (D.sideEdge m).height X = 0 → ∀ l, l ≠ m → (D.sideEdge m).height (p l) = 0 →
          2 * |(D.sideEdge m).along X - (D.sideEdge m).along (p m)| <
            |(D.sideEdge m).along (p l) - (D.sideEdge m).along (p m)|)
    (hinside : ∀ m m', D.scout m → D.scout m' → (D.sideEdge m).height (p m') < 0 →
      (D.sideEdge m).height (D.state 2 m').1 < 0)
    (i : Fin k) (hi : D.scout i) :
    ∃ j1 j2, j1 ≠ i ∧ SeesOpaque (fun l => (D.state 2 l).1) i j1 ∧
      j2 ≠ i ∧ SeesOpaque (fun l => (D.state 2 l).1) i j2 ∧
      (D.state 2 j1).2 ≠ 2 ∧ (D.state 2 j2).2 ≠ 2 ∧ p j1 ≠ p j2 ∧
      (D.sideEdge i).height (p j1) = 0 ∧ (D.sideEdge i).height (p j2) = 0 ∧
      ∀ j, (D.sideEdge i).height (p j) < 0 → ∀ X ∈ segment ℝ (D.state 2 i).1 (p j),
        (D.sideEdge i).height X = 0 → X ∈ segment ℝ (p j1) (p j2) := by
  have hp := (hcross i hi).1
  have hin := fun l hl => hinside i l hi hl
  obtain ⟨L, hLs, hL0, hLi, hLvis⟩ := flank_seen_forward D i hi hp hin (-1) (Or.inr rfl)
  obtain ⟨R, hRs, hR0, hiR, hRvis⟩ := flank_seen_forward D i hi hp hin 1 (Or.inl rfl)
  simp only [neg_mul, one_mul, neg_lt_neg_iff] at hLi hiR
  have hLi' : L ≠ i := by intro h; rw [h] at hLi; exact (lt_irrefl _) hLi
  have hRi' : R ≠ i := by intro h; rw [h] at hiR; exact (lt_irrefl _) hiR
  refine ⟨L, R, hLi', hLvis, hRi', hRvis, (flank_state_stationary D hLs).2,
    (flank_state_stationary D hRs).2, ?_, hL0, hR0, ?_⟩
  · intro h
    rw [h] at hLi
    exact (lt_asymm hLi hiR)
  intro j hj X hX hX0
  have hleft := (hcross i hi).2 j hj X hX hX0 L hLi' hL0
  have hright := (hcross i hi).2 j hj X hX hX0 R hRi' hR0
  rw [abs_of_neg (sub_neg.mpr hLi)] at hleft
  rw [abs_of_pos (sub_pos.mpr hiR)] at hright
  have habs := abs_nonneg ((D.sideEdge i).along X - (D.sideEdge i).along (p i))
  have hlo := neg_abs_le ((D.sideEdge i).along X - (D.sideEdge i).along (p i))
  have hhi := le_abs_self ((D.sideEdge i).along X - (D.sideEdge i).along (p i))
  exact openSegment_subset_segment ℝ _ _
    (an_open_line' _ _ _ _ hX0 hL0 hR0 (Or.inl ⟨by linarith, by linarith⟩))

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
