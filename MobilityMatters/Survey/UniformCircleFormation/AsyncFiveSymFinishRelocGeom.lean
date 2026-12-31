module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishMiddle
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsgHalfdisk

@[expose] public section

/-!
# Five robots, Bi finish guard: the perpendicular antipodal pair relocates I(M)

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_sym_finish_reloc_geom` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Scalar multiplication pulls out of the first argument of the dot product: `dot (k • v) w = k * dot v w`. -/
private theorem fsg_dot_smul (k : ℝ) (v w : P) : dot (k • v) w = k * dot v w := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The dot product is symmetric: `dot v w = dot w v`. -/
private theorem fsg_dot_comm (v w : P) : dot v w = dot w v := by
  unfold dot
  ring

/-- If the reflection of `e` in the line through `c` with direction `v` fixes `e`, then `e - c` is the multiple `(dot (e - c) v / dot v v) • v` of `v`, i.e. `e` lies on the axis. -/
private theorem fsg_fixed_line {c v e : P} (he : reflect c v e = e) :
    e - c = (dot (e - c) v / dot v v) • v := by
  have h := congrArg (· - c) he
  change reflect c v e - c = e - c at h
  have hs : reflect c v e - c = (2 * dot (e - c) v / dot v v) • v - (e - c) := by
    unfold reflect
    abel
  rw [hs, show 2 * dot (e - c) v / dot v v = 2 * (dot (e - c) v / dot v v) by ring,
    mul_smul] at h
  apply mlg_pt_ext
  · have h0 := congrArg (fun p : P => p.ofLp 0) h
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
    linarith
  · have h1 := congrArg (fun p : P => p.ofLp 1) h
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
    linarith

/-- Let `s p` be at the same distance from `c` as `p`, with `p ≠ s p` and clockwise angle from `e` to `s p` equal to that from `p` to `e` (a reflection in the line through `e`). Then one of `p`, `s p` has clockwise angle from `e` strictly between `0` and `π`. -/
private theorem fsg_oriented_pair {c e : P} {s : P → P} {p : P}
    (hd : ‖s p - c‖ = ‖p - c‖)
    (hangle : cw c e (s p) = cw c p e) (hne : p ≠ s p) :
    (0 < cw c e p ∧ cw c e p < Real.pi) ∨
      (0 < cw c e (s p) ∧ cw c e (s p) < Real.pi) := by
  have hneq : cw c e p ≠ cw c e (s p) :=
    fun h => hne (mlg_eq_of_cw hd.symm h)
  have hpos : 0 < cw c e p := by
    by_contra! hn
    have hz := le_antisymm hn (fc_cw_mem c e p).1
    have he := mht_cw_ge (e := e) (p := p) (q := e) (by rw [hz, fc_cw_self])
    rw [hangle, he, hz, fc_cw_self, sub_zero] at hneq
    exact hneq rfl
  have hs : cw c e (s p) = 2 * Real.pi - cw c e p := by
    rw [hangle, mht_cw_lt (e := e) (p := p) (q := e) (by rwa [fc_cw_self])]
    rw [fc_cw_self]
    ring
  rcases lt_or_gt_of_ne hneq with h | h
  · exact Or.inl ⟨hpos, by linarith⟩
  · exact Or.inr ⟨by linarith [(fc_cw_mem c e p).2], by linarith⟩

/-- If `T = E ∪ R` is valid with centre `c`, `R = {p, q}` with `p ≠ q`, and `p`, `q` are not consecutive in `T`, then `p` and `q` do not lie in the same sector of `E` around `c`. -/
private theorem fsg_not_pr_sector {T E R : Finset P} {c p q : P}
    (hT : T = E ∪ R) (hc : center T = c) (hv : IsValid T)
    (hR : R = {p, q}) (hpq : p ≠ q)
    (hn : ¬ Consecutive T p q) :
    ¬ SameSector c E p q := by
  intro h
  have next {x y : P} (hxy : x ≠ y) (hR' : R = {x, y})
      (hs : ∀ z ∈ E, cw c x y < cw c x z) : cwNext T x = y := by
    apply fc_next_eq hv.2.1
    · rw [hT, hR']
      exact Finset.mem_erase.2 ⟨hxy.symm, by simp⟩
    · intro z hz
      rw [hc]
      obtain ⟨hzx, hz⟩ := Finset.mem_erase.1 hz
      rw [hT, hR'] at hz
      rcases Finset.mem_union.1 hz with hz | hz
      · exact (hs z hz).le
      · rcases (show z = x ∨ z = y by simpa using hz) with he | rfl
        · exact (hzx he).elim
        · exact le_rfl
  apply hn
  refine ⟨hpq, ?_⟩
  rcases h with h | h
  · exact Or.inl (next hpq hR h)
  · exact Or.inr (next hpq.symm (hR.trans (Finset.pair_comm _ _)) h)

/-- If the interior points of `M` are `{x, y}` with `x ≠ y`, and `r ≠ r'` lie on the smallest enclosing circle of `M` with `r` in the sector of `x` and `r'` in the sector of `y` (sectors of the exterior points around the centre), then `{r, r'}` is a relocation of `M`. -/
private theorem fsg_reloc_pair {M : Finset P} {x y r r' : P}
    (hI : intPts M = {x, y}) (hxy : x ≠ y) (hrr' : r ≠ r')
    (hr : OnSEC M r) (hr' : OnSEC M r')
    (hx : SameSector (center M) (extPts M) x r)
    (hy : SameSector (center M) (extPts M) y r') :
    IsRelocation M {r, r'} := by
  classical
  let f : P → P := fun z => if z = x then r else r'
  have hfx : f x = r := ite_eq_left rfl
  have hfy : f y = r' := ite_eq_right hxy.symm
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro z hz w hw hzw
    change z ∈ intPts M at hz
    change w ∈ intPts M at hw
    rw [hI, Finset.mem_insert, Finset.mem_singleton] at hz hw
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
    · rfl
    · exact (hrr' (hfx.symm.trans (hzw.trans hfy))).elim
    · exact (hrr' (hfx.symm.trans (hzw.symm.trans hfy))).elim
    · rfl
  · intro z hz
    rw [hI, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hfx.symm ▸ ⟨hr, hx⟩
    · exact hfy.symm ▸ ⟨hr', hy⟩
  · rw [hI, Finset.image_insert, Finset.image_singleton, hfx, hfy]

/-- Flocchini2017Uniform, Thm 5.4.3, pp. 74–75. For a valid chain link from `A` to `B` (five robots, walker `fiveWalker`, finish `fiveFinish`) with common axis `v`, and the Bi finish guard on `M`, the configuration after the walkers move to their anti-feet, there is a point `r` on the smallest enclosing circle of `M` with `dot v (r - center A) = 0` such that `{r, antipode M r}` is a relocation of `M`. Reflection in `v` preserves the exterior points of `M`, and these lie strictly on both sides of the axis. -/
theorem five_sym_finish_reloc_geom {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M)) :
    let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
    ∃ r : P, OnSEC M r ∧ dot v (r - center A) = 0 ∧ IsRelocation M {r, antipode M r} ∧
      (extPts M).image (reflect (center A) v) = extPts M ∧
      (∃ a ∈ extPts M, dot v (a - center A) < 0) ∧
      (∃ b ∈ extPts M, 0 < dot v (b - center A)) := by
  classical
  let c := center A
  let W := fiveWalker A
  let E := A \ W
  let M := E ∪ W.image (antiFoot A)
  change FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M) at hguard
  change ∃ r : P, OnSEC M r ∧ dot v (r - c) = 0 ∧ IsRelocation M {r, antipode M r} ∧
    (extPts M).image (reflect c v) = extPts M ∧
    (∃ a ∈ extPts M, dot v (a - c) < 0) ∧ (∃ b ∈ extPts M, 0 < dot v (b - c))
  obtain ⟨_, hMv, hcM, hrM⟩ : M.card = 5 ∧ IsValid M ∧ center M = c ∧ radius M = radius A :=
    five_sym_finish_middle h hvA hvB hguard
  obtain ⟨hA5, hAv, hsec, hWne, -⟩ := h
  have hr := ft_radius_pos hAv
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAwait : IsWaiting A := by
    refine ⟨fun x hx hlt => ?_, fun x hx => ?_⟩
    · have hd : dist x c = radius A := hsec x hx
      unfold InInt3 at hlt
      change dist x c < radius A / 3 at hlt
      linarith
    · exact False.elim ((fc_int_mem hx).2 (hsec x (fc_int_mem hx).1))
  have hk : 1 < numClasses A := by
    have hpos : 0 < numClasses A := Finset.card_pos.2 (hAne.image (mu A))
    by_contra hk
    exact Finset.not_nonempty_empty (fiveWalker_none A hA5 hAv hAwait (by omega) ▸ hWne)
  have hmov := fiveWalker_movable A hA5 hAv hAwait hsec hk
  obtain ⟨_, hinj, _, _, _, _, _, _, _, hI, hE, hrelW⟩ :=
    movable_class_radial_geometry hAv hsec hmov
  change intPts M = W.image (antiFoot A) at hI
  change extPts M = E at hE
  change IsRelocation M W at hrelW
  obtain ⟨a, haA, hW⟩ : IsAnalogyClass A W := hmov.1
  have hWA : W ⊆ A := hW.symm ▸ Finset.filter_subset _ _
  let s := reflect c v
  have hv : dot v v ≠ 0 := by
    rw [← mlg_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hvA.1)
  let F := mlgFrame c (mlgRef v v) (mlgRef_orth hv rfl)
  have hF : F.toLocal = s := funext (mlgRef_reflect hv)
  have hFc : F.toLocal c = c := mlgFrame_center _ _ _
  have hdet : ¬ 0 < F.R.det := mlgRef_det hv rfl
  have hsA : A.image s = A := hvA.2
  have hsMem (x : P) (hx : x ∈ A) : s x ∈ A := hsA ▸ Finset.mem_image_of_mem _ hx
  have hsInj : Function.Injective s := hF ▸ frame_injective F
  have hsW (x : P) (hx : x ∈ A) : s x ∈ W ↔ x ∈ W := by
    have hmu := mu_frame F hAne hAv.2.1 hx
    rw [hF, hsA] at hmu
    rw [hW, analogyClass, Finset.mem_filter, Finset.mem_filter, hmu]
    exact ⟨fun h => ⟨hx, h.2⟩, fun h => ⟨hsMem x hx, h.2⟩⟩
  have hsE : E.image s = E := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hyA, hyW⟩ := Finset.mem_sdiff.1 hy
      exact Finset.mem_sdiff.2 ⟨hsMem y hyA, fun h => hyW ((hsW y hyA).1 h)⟩
    · rw [Finset.card_image_of_injective _ hsInj]
  have hsEMem (x : P) (hx : x ∈ E) : s x ∈ E := hsE ▸ Finset.mem_image_of_mem _ hx
  have hsWMem (x : P) (hx : x ∈ W) : s x ∈ W := (hsW x (hWA hx)).2 hx
  have hsSub (x : P) : s x - c = (2 * dot (x - c) v / dot v v) • v - (x - c) := by
    change reflect c v x - c = _
    unfold reflect
    abel
  have hsDot (x : P) : dot (s x - c) v = dot (x - c) v := by
    rw [hsSub, show ∀ a b : P, dot (a - b) v = dot a v - dot b v by
      intro a b
      simp only [dot, PiLp.sub_apply]
      ring, fsg_dot_smul]
    field_simp
    ring
  have hsInv (x : P) : s (s x) = x := by
    apply sub_left_inj.mp
    rw [hsSub (s x), hsDot, hsSub x]
    abel
  have hsDist (x : P) : dist (s x) c = dist x c := by
    have hd := frame_dist F x c
    rw [hFc, hF] at hd
    simpa [F, mlgFrame, secFrame] using hd
  have hangle {e x : P} (he : s e = e) (hec : e ≠ c) (hxc : x ≠ c) :
      cw c e (s x) = cw c x e := by
    simpa only [hFc, hF, he, ite_eq_right hdet] using frame_cw F c e x hec hxc
  have hfixTwo {e x : P} (he : s e = e) (hx : s x = x) (hec : e ≠ c) (hxc : x ≠ c)
      (hd : dist x c = dist e c) : x = e ∨ x = c - (e - c) := by
    have h := hangle he hec hxc
    rw [hx] at h
    have hd' : ‖x - c‖ = ‖e - c‖ := by simpa only [dist_eq_norm] using hd
    by_cases hz : cw c e x = 0
    · exact Or.inl (mlg_eq_of_cw hd' (hz.trans (fc_cw_self c e).symm))
    · have hp : 0 < cw c e x := lt_of_le_of_ne (fc_cw_mem c e x).1 (Ne.symm hz)
      rw [mht_cw_lt (e := e) (p := x) (q := e) (by rwa [fc_cw_self]), fc_cw_self] at h
      apply Or.inr
      apply mlg_eq_of_cw
      · rw [show c - (e - c) - c = -(e - c) by abel, norm_neg]
        exact hd'
      · rw [mht_cw_pi hec]
        linarith
  have hEn : ∀ x ∈ E, x ≠ c := fun x hx => fc_sec_ne hr (hsec x (Finset.sdiff_subset hx))
  have hWn : ∀ x ∈ W, x ≠ c := fun x hx => fc_sec_ne hr (hsec x (hWA hx))
  let R := principalReloc M
  let T := extPts M ∪ R
  have hR2 : R.card = 2 := hguard.2.1
  have hrelR : IsRelocation M R := (std_principalReloc_spec hMv).1
  have hcardRel {Q : Finset P} (hq : IsRelocation M Q) : Q.card = (intPts M).card := by
    obtain ⟨f, hf, rfl⟩ := hq
    exact Finset.card_image_of_injOn hf.1
  have hW2 : W.card = 2 := (hcardRel hrelW).trans ((hcardRel hrelR).symm.trans hR2)
  have hE3 : E.card = 3 := by
    have hh := Finset.card_sdiff_add_card_eq_card hWA
    change E.card + W.card = A.card at hh
    omega
  -- The external triple consists of a reflected pair and one fixed point.
  obtain ⟨b, hbE, hbs⟩ : ∃ x ∈ E, x ≠ s x := by
    by_contra! hfix
    obtain ⟨e, he⟩ : E.Nonempty := Finset.card_pos.1 (by omega)
    have hsub : E ⊆ {e, c - (e - c)} := by
      intro x hx
      have hd : dist x c = dist e c :=
        (hsec x (Finset.sdiff_subset hx)).trans (hsec e (Finset.sdiff_subset he)).symm
      simpa using hfixTwo (hfix e he).symm (hfix x hx).symm (hEn e he) (hEn x hx) hd
    have hle := Finset.card_le_card hsub
    have hp : ({e, c - (e - c)} : Finset P).card ≤ 2 := Finset.card_insert_le _ _
    omega
  have hsbe := hsEMem b hbE
  have hpairSub : ({b, s b} : Finset P) ⊆ E := Finset.insert_subset hbE (Finset.singleton_subset_iff.2 hsbe)
  have hdif : (E \ {b, s b}).card = 1 := by
    have hc := Finset.card_sdiff_add_card_eq_card hpairSub
    rw [Finset.card_pair hbs] at hc
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 hdif
  have heD : e ∈ E \ {b, s b} := he ▸ Finset.mem_singleton_self e
  obtain ⟨heE, heb⟩ := Finset.mem_sdiff.1 heD
  have hEFix : s e = e := by
    have hse : s e ∈ E \ {b, s b} := by
      refine Finset.mem_sdiff.2 ⟨hsEMem e heE, ?_⟩
      intro hs
      apply heb
      rcases (show s e = b ∨ s e = s b by simpa using hs) with hs | hs
      · exact Finset.mem_insert_of_mem (by simpa only [hsInv, Finset.mem_singleton] using congrArg s hs)
      · exact Finset.mem_insert.2 (Or.inl (hsInj hs))
    simpa only [he, Finset.mem_singleton] using hse
  have hEform : E = {e, b, s b} := by
    ext x
    constructor
    · intro hx
      by_cases hxb : x ∈ ({b, s b} : Finset P)
      · exact Finset.mem_insert_of_mem hxb
      · have hxd : x ∈ E \ {b, s b} := Finset.mem_sdiff.2 ⟨hx, hxb⟩
        exact Finset.mem_insert.2 (Or.inl (by simpa only [he, Finset.mem_singleton] using hxd))
    · intro hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact heE
      · exact hpairSub hx
  -- A second fixed point is possible on the circle, so the two walkers cannot both be fixed.
  have hWorb : ∃ a ∈ W, a ≠ s a := by
    by_contra! hfix
    have hsub : W ⊆ {c - (e - c)} := by
      intro x hx
      have hd : dist x c = dist e c :=
        (hsec x (hWA hx)).trans (hsec e (Finset.sdiff_subset heE)).symm
      rcases hfixTwo hEFix (hfix x hx).symm (hEn e heE) (hWn x hx) hd with rfl | hq
      · exact ((Finset.mem_sdiff.1 heE).2 hx).elim
      · simpa using hq
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton, hW2] at this
    omega
  have hnormS (x : P) : ‖s x - c‖ = ‖x - c‖ := by simpa only [dist_eq_norm] using hsDist x
  have horient {x : P} (hxc : x ≠ c) (hxs : x ≠ s x) :=
    fsg_oriented_pair (hnormS x) (hangle hEFix (hEn e heE) hxc) hxs
  have hEorient : ∃ b ∈ E, E = {e, b, s b} ∧ 0 < cw c e b ∧ cw c e b < Real.pi := by
    rcases horient (hEn b hbE) hbs with hb | hb
    · exact ⟨b, hbE, hEform, hb⟩
    · refine ⟨s b, hsbe, ?_, hb⟩
      rw [hsInv, hEform, Finset.pair_comm b (s b)]
  obtain ⟨b', hb'E, hEform', hb'pos, hb'pi⟩ := hEorient
  obtain ⟨w, hwW, hws⟩ := hWorb
  have hWform : W = {w, s w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hwW (Finset.singleton_subset_iff.2 (hsWMem w hwW))
    · rw [Finset.card_pair hws, hW2]
  obtain ⟨w', hw'W, hWform', hw'pos, hw'pi⟩ :
      ∃ w ∈ W, W = {w, s w} ∧ 0 < cw c e w ∧ cw c e w < Real.pi := by
    rcases horient (hWn w hwW) hws with hw | hw
    · exact ⟨w, hwW, hWform, hw⟩
    · refine ⟨s w, hsWMem w hwW, ?_, hw⟩
      rw [hsInv, hWform, Finset.pair_comm w (s w)]
  clear hWform hEform
  have hrev {x : P} (hxc : x ≠ c) (hp : 0 < cw c e x) :
      cw c e (s x) = 2 * Real.pi - cw c e x := by
    rw [hangle hEFix (hEn e heE) hxc,
      mht_cw_lt (e := e) (p := x) (q := e) (by rwa [fc_cw_self]), fc_cw_self]
    ring
  have hb'rev := hrev (hEn b' hb'E) hb'pos
  have hw'rev := hrev (hWn w' hw'W) hw'pos
  have hw'ne : w' ≠ s w' := by
    intro h
    have he := congrArg (cw c e) h
    linarith
  have hTval : IsValid T := (std_relocation_valid hMv hrelR).1
  have hTc : center T = c :=
    (ft_center_radius (ft_valid_nonempty hMv) Finset.subset_union_left (by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · exact (fc_ext_mem hz).2
      · exact fr_reloc_onSEC hrelR hz)).1.trans hcM
  -- Compose the two relocations sector by sector. If the walkers shared a sector,
  -- the principal pair would be consecutive there.
  have hwSep : ¬ SameSector c E w' (s w') := by
    intro hwSame
    obtain ⟨g, hg, hgIm⟩ := hrelW
    obtain ⟨f, hf, hfIm⟩ := hrelR
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.1 (hgIm ▸ hw'W)
    obtain ⟨y, hy, hgy⟩ := Finset.mem_image.1 (hgIm ▸ hsWMem w' hw'W)
    have hxy : x ≠ y := fun h => hw'ne (hgx.symm.trans ((congrArg g h).trans hgy))
    have hfx : f x ∈ R := hfIm.symm ▸ Finset.mem_image_of_mem _ hx
    have hfy : f y ∈ R := hfIm.symm ▸ Finset.mem_image_of_mem _ hy
    have hfne : f x ≠ f y := fun h => hxy (hf.1 hx hy h)
    have hRpair : R = {f x, f y} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hfx (Finset.singleton_subset_iff.2 hfy)
      · rw [hR2, Finset.card_pair hfne]
    have hT' : T = E ∪ R := by dsimp [T]; rw [hE]
    have hNot := fsg_not_pr_sector hT' hTc hTval hRpair hfne (hguard.2.2.1 _ hfx _ hfy)
    have hXg : SameSector c E x w' := by simpa only [hcM, hE, hgx] using (hg.2 x hx).2
    have hYg : SameSector c E y (s w') := by simpa only [hcM, hE, hgy] using (hg.2 y hy).2
    have hXf : SameSector c E x (f x) := by simpa only [hcM, hE] using (hf.2 x hx).2
    have hYf : SameSector c E y (f y) := by simpa only [hcM, hE] using (hf.2 y hy).2
    have hxw := mht_trans heE hXg hXf
    have hyw := mht_trans heE hYg hYf
    exact hNot (mht_trans heE hxw (mht_trans heE (mht_comm.1 hwSame) hyw))
  have hwlt : cw c e w' < cw c e b' := by
    by_contra! hle
    have hne : cw c e w' ≠ cw c e b' := by
      intro heq
      have hd : ‖w' - c‖ = ‖b' - c‖ := by
        simpa only [dist_eq_norm] using
          (hsec w' (hWA hw'W)).trans (hsec b' (Finset.sdiff_subset hb'E)).symm
      exact (Finset.mem_sdiff.1 hb'E).2 ((mlg_eq_of_cw hd heq) ▸ hw'W)
    have hslt : cw c e (s w') < cw c e (s b') := by rw [hw'rev, hb'rev]; linarith [lt_of_le_of_ne hle hne.symm]
    apply hwSep
    apply (mht_iff_le heE (show cw c e w' ≤ cw c e (s w') by linarith)).2
    intro z hz hzi
    rw [hEform', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rw [fc_cw_self] at hzi
      exact hw'pos.not_ge hzi.1
    · exact hne (le_antisymm hzi.1 hle)
    · exact hslt.not_ge hzi.2
  have hec := hEn e heE
  have hcos {x : P} (hx : x ≠ c) :
      Real.cos (cw c e x) * (‖e - c‖ * ‖x - c‖) = dot (e - c) (x - c) := by
    simpa only [mlg_cplx_norm] using mlg_cos_cw hec hx
  -- If the external pair lay within a quarter-turn of the fixed point, all of A
  -- would lie in the closed half-disk facing that point.
  have hbFar : Real.pi / 2 < cw c e b' := by
    by_contra! hle
    apply hAv.2.2.1
    refine ucf_halfdisk_of_nonneg_dot (sub_ne_zero.2 hec) fun x hx => ?_
    have hxnc := fc_sec_ne hr (hsec x hx)
    rw [← hcos hxnc]
    refine mul_nonneg ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcpos {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ Real.pi / 2) : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) ht'
    by_cases hxw : x ∈ W
    · rw [hWform', Finset.mem_insert, Finset.mem_singleton] at hxw
      rcases hxw with rfl | rfl
      · exact hcpos hw'pos.le (hwlt.le.trans hle)
      · rw [hw'rev, Real.cos_two_pi_sub]
        exact hcpos hw'pos.le (hwlt.le.trans hle)
    · have hxe : x ∈ E := Finset.mem_sdiff.2 ⟨hx, hxw⟩
      rw [hEform', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl | rfl
      · simp [fc_cw_self]
      · exact hcpos hb'pos.le hle
      · rw [hb'rev, Real.cos_two_pi_sub]
        exact hcpos hb'pos.le hle
  -- The quarter-turn from the fixed point lies in the walker sector on this side.
  -- Reflection gives the point for the other sector.
  let r := fr_pt c (radius A) (argAt c e - Real.pi / 2)
  have hrA : OnSEC A r := fr_pt_dist c hr.le _
  have hrc := fc_sec_ne hr hrA
  have hrAngle : cw c e r = Real.pi / 2 := by
    change cw c e (fr_pt c (radius A) (argAt c e - Real.pi / 2)) = Real.pi / 2
    rw [fr_cw_pt_right c e hr, show argAt c e - (argAt c e - Real.pi / 2) = Real.pi / 2 by ring]
    exact fc_tm_nonneg (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  let k := dot (e - c) v / dot v v
  have hkLine : e - c = k • v := fsg_fixed_line hEFix
  have hkNe : k ≠ 0 := by
    intro hz
    exact (sub_ne_zero.2 hec) (by rw [hkLine, hz, zero_smul])
  have hdots (x : P) : dot (e - c) (x - c) = k * dot v (x - c) := by
    conv_lhs => rw [hkLine]
    exact fsg_dot_smul _ _ _
  have hrv : dot v (r - c) = 0 := by
    have h := hcos hrc
    rw [hrAngle, Real.cos_pi_div_two, zero_mul, hdots] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hkNe
  have heDot : 0 < k * dot v (e - c) := by
    rw [← hdots, ← mlg_norm_sq]
    exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hec)) _
  have hbDot : k * dot v (b' - c) < 0 := by
    rw [← hdots, ← hcos (hEn b' hb'E)]
    exact mul_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt hbFar (by linarith [Real.pi_pos]))
      (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hec)) (norm_pos_iff.2 (sub_ne_zero.2 (hEn b' hb'E))))
  have hsides : (∃ a ∈ E, dot v (a - c) < 0) ∧ (∃ b ∈ E, 0 < dot v (b - c)) := by
    rcases lt_or_gt_of_ne hkNe with h | h
    · exact ⟨⟨e, heE, neg_of_mul_pos_right heDot h.le⟩, ⟨b', hb'E, pos_of_mul_neg_right hbDot h.le⟩⟩
    · exact ⟨⟨b', hb'E, neg_of_mul_neg_right hbDot h.le⟩, ⟨e, heE, pos_of_mul_pos_right heDot h.le⟩⟩
  have hwSector : SameSector c E w' r := by
    apply (mht_sector_iff heE _ _).2
    intro z hz hzi
    have hlow : 0 < min (cw c e w') (cw c e r) := lt_min hw'pos (by rw [hrAngle]; linarith [Real.pi_pos])
    have hhigh : max (cw c e w') (cw c e r) < cw c e b' := max_lt hwlt (hrAngle.symm ▸ hbFar)
    rw [hEform', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rw [fc_cw_self] at hzi
      exact hlow.not_ge hzi.1
    · exact hhigh.not_ge hzi.2
    · rw [hb'rev] at hzi
      linarith [hzi.2]
  let r' := antipode M r
  have hsr : s r = r' := by
    change reflect c v r = antipode M r
    unfold reflect antipode
    rw [hcM, fsg_dot_comm (r - c) v, hrv]
    simp
  have hrMOn : OnSEC M r := by simpa only [OnSEC, hcM, hrM] using hrA
  have hr'MOn : OnSEC M r' := by
    rw [← hsr, OnSEC, hcM, hrM, hsDist]
    exact hrA
  have hrr' : r ≠ r' := by
    intro h
    have hanti : r' = c - (r - c) := by unfold r' antipode; rw [hcM]
    have hh := mht_cw_pi hrc
    rw [← hanti, ← h, fc_cw_self] at hh
    exact Real.pi_ne_zero hh.symm
  have hswSector : SameSector c E (s w') r' := by
    have hs := (sameSector_frame F c E w' r (hWn w' hw'W) hrc hEn).2 hwSector
    simpa only [hFc, hF, hsE, hsr] using hs
  have hsecW := hsec w' (hWA hw'W)
  have hsecSW := hsec (s w') (hWA (hsWMem w' hw'W))
  have hrayW := mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub hr hsecW)
  have hraySW := mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub hr hsecSW)
  change argAt c (antiFoot A w') = argAt c w' at hrayW
  change argAt c (antiFoot A (s w')) = argAt c (s w') at hraySW
  have hIS : intPts M = {antiFoot A w', antiFoot A (s w')} := by
    rw [hI, hWform', Finset.image_insert, Finset.image_singleton]
  have hafNe : antiFoot A w' ≠ antiFoot A (s w') := by
    intro h
    apply hw'ne
    apply hinj (hWA hw'W) (hWA (hsWMem w' hw'W))
    change (if w' ∈ W then antiFoot A w' else w') =
      (if s w' ∈ W then antiFoot A (s w') else s w')
    simpa only [ite_eq_left hw'W, ite_eq_left (hsWMem w' hw'W)] using h
  refine ⟨r, hrMOn, hrv, fsg_reloc_pair hIS hafNe hrr' hrMOn hr'MOn ?_ ?_, ?_, ?_⟩
  · simpa only [hcM, hE, SameSector, cw, hrayW] using hwSector
  · simpa only [hcM, hE, SameSector, cw, hraySW] using hswSector
  · rwa [hE]
  · rwa [hE]


end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
