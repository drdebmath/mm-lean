module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialFresh
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialShrink

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the run invariant up to the first non-Co-radial time

Source: [Flocchini2017Uniform] (arXiv version), procedure Co-radial p. 36 and Lemma 5.3.5
pp. 59-61. Subtask of #1291 (`co_radial_exit`).

From a frozen Co-radial start that is not Central or Half-disk, at the first time `t1` at which the
configuration is not Co-radial: the smallest enclosing disk is unchanged, the configuration is not
Central or Half-disk, some robot lies in `SED/3` (the turner that left its ray), and every robot is
frozen or stands in the interior of `SED/3` with its pending end on a segment to a point `q` of
`SEC/3` (its commanded destination) that avoids the centre and the rays of all other robots.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 pp. 59-61, invariant at the exit time | `coRadialExit_run` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

open Classical in
/-- The destination commanded to each robot by its most recent idle `look` event up to step `u` (the initial position before any look). It is chosen with `Classical.choose` from the look specification `pc_look`, and stays unchanged at steps where the robot does not look from the idle phase. -/
noncomputable def coRadial1355_command {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (hT : GenSpec tg W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) : ℕ → Fin n → P
  | 0, i => r.posAt 0 i
  | u + 1, i =>
      if h : r.ev u = .look i ∧ (r.state u).phase i = .idle then
        Classical.choose (pc_look hT r u i h.2 h.1).2.2
      else coRadial1355_command hT r u i

/-- An idle `look` event of robot `i` moves no robot: the positions at step `u + 1` equal those at step `u`, because a look only changes the robot's phase and not the configuration. -/
private theorem coRadial1355_look_positions {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) {u : ℕ} {i : Fin n}
    (he : r.ev u = .look i) (hi : (r.state u).phase i = .idle) :
    r.posAt (u + 1) = r.posAt u := by
  have hs : r.state (u + 1) = (r.state u).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv u) (r.ev u) := rfl
  have hconf : (r.state (u + 1)).conf = (r.state u).conf := by
    rw [hs, he]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hi]
  funext j
  unfold PlaneEventRun.posAt MobilityMatters.Assemble.PlaneEvents.ERun.pos
  rw [hconf]

/-- Co-radial rays through the centre of `S` are transitive when the middle point `b` is not the centre: `a` and `b` on one ray, and `b` and `c` on one ray, put `a` and `c` on one ray. -/
private theorem coRadial1355_ray_trans {S : Finset P} {a b c : P} (hb : b ≠ center S)
    (hab : CoRadialRay S a b) (hbc : CoRadialRay S b c) : CoRadialRay S a c :=
  hab.trans hbc fun h => (hb (sub_eq_zero.mp h)).elim

/-- Geometry of a Co-radial destination. Assume the disk of `T` equals that of `S` (same centre and radius, positive), `x` is a robot of `T` off the centre, and `x` lies in `SED/3` unless it is on the ray of `root`. For any `d` in the Co-radial destination of `x` (or `x` itself, by staying), then `d` is on `SEC/3` whenever it differs from `x`, and every point of the segment from `x` to `d` that is off the ray of `root` lies in `SED/3`. -/
private theorem coRadial1355_command_geometry {S T : Finset P} {root x d : P}
    (hc : center T = center S) (hr : radius T = radius S) (hR : 0 < radius S)
    (hx : x ≠ center S) (hxT : x ∈ T)
    (hoff : ¬ CoRadialRay S root x → InSED3 S x)
    (hd : d ∈ orStay (coRadialDest T x) x) :
    (d ≠ x → OnSEC3 S d) ∧
      ∀ q ∈ segment ℝ x d, ¬ CoRadialRay S root q → InSED3 S q := by
  classical
  by_cases he : d = x
  · subst d
    refine ⟨fun h => (h rfl).elim, ?_⟩
    intro q hq
    rw [segment_same, Set.mem_singleton_iff] at hq
    subst q
    exact hoff
  have hd' : d ∈ coRadialDest T x := by
    by_cases hn : (coRadialDest T x).Nonempty
    · simpa only [orStay, if_pos hn] using hd
    · exact (he (by simpa only [orStay, if_neg hn, Set.mem_singleton_iff] using hd)).elim
  have kind : d = antiFoot T x ∨ (InSED3 T x ∧ OnSEC3 T d) := by
    unfold coRadialDest at hd'
    split_ifs at hd'
    · exact Or.inl (Set.mem_singleton_iff.mp hd')
    · exact (he (Set.mem_singleton_iff.mp hd')).elim
    · exact Or.inl (Set.mem_singleton_iff.mp hd')
    · exact (he (Set.mem_singleton_iff.mp hd')).elim
    · have hclosest : ClosestCoRadial T x := ‹ClosestCoRadial T x›
      have hnone : ¬ (∃ y ∈ T, ClosestCoRadial T y ∧ ¬ InSED3 T y) := by assumption
      exact Or.inr ⟨by_contra fun hx' => hnone ⟨x, hxT, hclosest, hx'⟩, hd'.1⟩
    · exact (he (Set.mem_singleton_iff.mp hd')).elim
  have inner_segment {y q : P} (hi : InSED3 S x) (hy : OnSEC3 S y)
      (hq : q ∈ segment ℝ x y) : InSED3 S q := by
    change dist y (center S) = radius S / 3 at hy
    have hy' : y ∈ Metric.closedBall (center S) (radius S / 3) :=
      Metric.mem_closedBall.mpr hy.le
    exact (convex_closedBall (center S) (radius S / 3)).segment_subset hi hy' hq
  rcases kind with rfl | ⟨hi, hon⟩
  · let k : ℝ := (radius S / 3) / dist x (center S)
    have hdpos : 0 < dist x (center S) := dist_pos.mpr hx
    have hk : 0 < k := div_pos (by linarith) hdpos
    have hf : antiFoot T x = center S + k • (x - center S) := by
      unfold antiFoot
      rw [hc, hr]
    have hon : OnSEC3 S (antiFoot T x) := by
      change dist (antiFoot T x) (center S) = radius S / 3
      rw [hf]
      exact pc_radial_dist hdpos (by linarith)
    refine ⟨fun _ => hon, ?_⟩
    intro q hq hn
    by_cases hroot : CoRadialRay S root x
    · exfalso
      apply hn
      apply coRadial1355_ray_trans hx hroot
      obtain ⟨a, b, ha, hb, hab, hqeq⟩ := hq
      have hkq : 0 < a + b * k := by
        by_cases hb0 : b = 0
        · rw [hb0] at hab ⊢
          linarith
        · exact add_pos_of_nonneg_of_pos ha (mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hk)
      have hqv : q - center S = (a + b * k) • (x - center S) := by
        rw [← hqeq, hf]
        calc
          _ = (a + b) • center S - center S + (a + b * k) • (x - center S) := by module
          _ = _ := by rw [hab, one_smul, sub_self, zero_add]
      change SameRay ℝ (x - center S) (q - center S)
      rw [hqv]
      first
      | exact (SameRay.refl _).smul_right hkq.le
      | exact (SameRay.refl _).smul_right hkq
      | exact Or.inr (Or.inr ⟨a + b * k, (1 : ℝ), hkq, zero_lt_one, by rw [one_smul]⟩)
    · exact inner_segment (hoff hroot) hon hq
  · change dist x (center T) ≤ radius T / 3 at hi
    change dist d (center T) = radius T / 3 at hon
    rw [hc, hr] at hi hon
    exact ⟨fun _ => hon, fun q hq _ => inner_segment hi hon hq⟩

/-- Lemma 5.3.5 over event runs, at the first non-Co-radial time `t1`. -/
theorem coRadialExit_run {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t0 : ℕ} (hz : FrozenAt r t0)
    (hc : ¬ IsCentral (cfgAt r t0)) (hh : ¬ IsHalfDisk (cfgAt r t0))
    (hco : IsCoRadial (cfgAt r t0)) {t1 : ℕ} (h01 : t0 ≤ t1)
    (hco1 : ∀ t, t0 ≤ t → t < t1 → IsCoRadial (cfgAt r t))
    (hnco : ¬ IsCoRadial (cfgAt r t1)) :
    center (cfgAt r t1) = center (cfgAt r t0) ∧ radius (cfgAt r t1) = radius (cfgAt r t0) ∧
    ¬ IsCentral (cfgAt r t1) ∧ ¬ IsHalfDisk (cfgAt r t1) ∧
    (∃ k, InSED3 (cfgAt r t1) (r.posAt t1 k)) ∧
    ∀ i, pcPend r t1 i = r.posAt t1 i ∨
      (InInt3 (cfgAt r t1) (r.posAt t1 i) ∧ ∃ q, OnSEC3 (cfgAt r t1) q ∧
        pcPend r t1 i ∈ segment ℝ (r.posAt t1 i) q ∧
        ∀ a ∈ segment ℝ (r.posAt t1 i) q, a ≠ center (cfgAt r t1) ∧
          ∀ j, j ≠ i → ¬ SameRay ℝ (a - center (cfgAt r t1)) (r.posAt t1 j - center (cfgAt r t1))) := by
  classical
  let S := cfgAt r t0
  let x₀ := r.posAt t0
  let D := coRadial1355_command hT r
  let path (u : ℕ) (i : Fin n) : Set P :=
    if pcPend r u i = r.posAt u i then {r.posAt u i}
    else segment ℝ (r.posAt u i) (D u i)
  let Inv (u : ℕ) := CoRadialPathInvariant S x₀ (r.posAt u) (path u)
  let Good (u : ℕ) := Inv u ∧
    (∀ i, pcPend r u i ∈ segment ℝ (r.posAt u i) (D u i)) ∧
    (∀ i, pcPend r u i ≠ r.posAt u i → OnSEC3 S (D u i)) ∧
    (∀ i q, q ∈ path u i → ¬ CoRadialRay S (x₀ i) q → InSED3 S q)
  have single (u : ℕ) (i : Fin n) (h : pcPend r u i = r.posAt u i) :
      path u i = {r.posAt u i} := by simp only [path, if_pos h]
  have track (u : ℕ) (i : Fin n) (h : pcPend r u i ≠ r.posAt u i) :
      path u i = segment ℝ (r.posAt u i) (D u i) := by simp only [path, if_neg h]
  have pos_mem (u : ℕ) (i : Fin n) : r.posAt u i ∈ path u i := by
    by_cases h : pcPend r u i = r.posAt u i
    · rw [single u i h]
      exact Set.mem_singleton _
    · rw [track u i h]
      exact left_mem_segment ℝ _ _
  have path_subset (u : ℕ) (i : Fin n) :
      path u i ⊆ segment ℝ (r.posAt u i) (D u i) := by
    by_cases h : pcPend r u i = r.posAt u i
    · rw [single u i h]
      exact Set.singleton_subset_iff.mpr (left_mem_segment ℝ _ _)
    · rw [track u i h]
  have hmem (u : ℕ) (i : Fin n) : r.posAt u i ∈ cfgAt r u :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcard (u : ℕ) : 5 ≤ (cfgAt r u).card := by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ (hI u), Finset.card_fin]
    exact hn
  have h₀away (i : Fin n) : x₀ i ≠ center S := by
    intro he
    apply hc
    change center S ∈ S
    rw [← he]
    exact hmem t0 i
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hSED := isSED_center (show S.Nonempty from ⟨x₀ i₀, hmem t0 i₀⟩)
  have hR : 0 < radius S :=
    radius_pos (hmem t0 i₀) (hmem t0 i₁) (fun he => by
      have he' := congrArg Fin.val (hI t0 he)
      change (0 : ℕ) = 1 at he'
      omega)
  have ray_eq {a b : P} (h : CoRadialRay S a b)
      (he : dist a (center S) = dist b (center S)) : a = b :=
    sub_left_inj.mp (h.eq_of_norm_eq (by simpa only [dist_eq_norm] using he))
  have fixed (u : ℕ) (h : Inv u) :
      center (cfgAt r u) = center S ∧ radius (cfgAt r u) = radius S ∧
        ¬ IsHalfDisk (cfgAt r u) :=
    coRadial_fixed_disk hn hh h₀away (pos_mem u) h
  have not_central (u : ℕ) (h : Inv u) (he : center (cfgAt r u) = center S) :
      ¬ IsCentral (cfgAt r u) := by
    intro hcen
    change center (cfgAt r u) ∈ cfgAt r u at hcen
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hcen
    exact h.away i _ (pos_mem u i) (hi.trans he)
  have init : Good t0 := by
    have hp := (pc_frozen_iff r t0).mp hz
    have hpoint (i : Fin n) {q : P} (hq : q ∈ path t0 i) : q = x₀ i := by
      simpa only [single t0 i (hp i), Set.mem_singleton_iff] using hq
    have hroot (i : Fin n) {q : P} (hq : q ∈ path t0 i) : CoRadialRay S (x₀ i) q := by
      rw [hpoint i hq] <;> exact SameRay.refl _
    refine ⟨?_, fun i => ?_, fun i h => (h (hp i)).elim,
      fun i _ hq h => (h (hroot i hq)).elim⟩
    · refine
        { away := fun i q hq => (hpoint i hq).trans_ne (h₀away i)
          bounds := ?_
          exterior := fun i _ => single t0 i (hp i)
          anchors := fun i _ _ hq => hroot i hq
          angle_bound := ?_
          overlap := fun i j _ _ hq _ hz' _ => ⟨hroot i hq, hroot j hz'⟩
          order := ?_
          root_endpoint := fun i _ hq h => (h (hroot i hq)).elim
          turn_closest := fun i _ hq h => (h (hroot i hq)).elim
          active := fun i => Or.inl (single t0 i (hp i)) }
      · intro i q hq
        rw [hpoint i hq]
        exact hSED.1 _ (hmem t0 i)
      · intro i q hq
        rw [hpoint i hq, coRadial_theta_self S (h₀away i)]
        exact div_nonneg (coRadial_minGap_nonneg S) (by norm_num)
      · intro i j _ hlt q hq _ q' hq' _
        rw [hpoint i hq, hpoint j hq']
        exact hlt
    · rw [hp i]
      exact left_mem_segment ℝ _ _
  have other (u : ℕ) (i : Fin n)
      (hnl : ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle))
      (hJ : pcPend r u i ∈ segment ℝ (r.posAt u i) (D u i)) :
      D (u + 1) i = D u i ∧
      pcPend r (u + 1) i ∈ segment ℝ (r.posAt (u + 1) i) (D (u + 1) i) ∧
      (pcPend r (u + 1) i ≠ r.posAt (u + 1) i → pcPend r u i ≠ r.posAt u i) ∧
      path (u + 1) i ⊆ path u i ∧
      (path (u + 1) i = {r.posAt (u + 1) i} ∨
        ∃ d, path u i = segment ℝ (r.posAt u i) d ∧
          path (u + 1) i = segment ℝ (r.posAt (u + 1) i) d) := by
    have hd : D (u + 1) i = D u i := by
      simp only [D, coRadial1355_command, dif_neg hnl]
    obtain ⟨hp, hx⟩ := pc_other r u i hnl
    have hx' := (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hJ hx
    have hJ' : pcPend r (u + 1) i ∈ segment ℝ (r.posAt (u + 1) i) (D (u + 1) i) := by
      rw [hp, hd]
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp hJ).trans_left_right (mem_segment_iff_wbtw.mp hx))
    have stay (h : pcPend r u i = r.posAt u i) : r.posAt (u + 1) i = r.posAt u i := by
      simpa only [h, segment_same, Set.mem_singleton_iff] using hx
    have active (h : pcPend r (u + 1) i ≠ r.posAt (u + 1) i) :
        pcPend r u i ≠ r.posAt u i :=
      fun he => h (hp.trans (he.trans (stay he).symm))
    refine ⟨hd, hJ', active, ?_⟩
    by_cases he : pcPend r (u + 1) i = r.posAt (u + 1) i
    · refine ⟨?_, Or.inl (single _ _ he)⟩
      rw [single _ _ he, Set.singleton_subset_iff]
      by_cases he₀ : pcPend r u i = r.posAt u i
      · rw [stay he₀]
        exact pos_mem u i
      · rw [track _ _ he₀]
        exact hx'
    · have he₀ := active he
      have hseg : path (u + 1) i = segment ℝ (r.posAt (u + 1) i) (D u i) := by
        rw [track _ _ he, hd]
      refine ⟨?_, Or.inr ⟨D u i, track _ _ he₀, hseg⟩⟩
      rw [hseg, track _ _ he₀]
      exact (convex_segment _ _).segment_subset hx' (right_mem_segment ℝ _ _)
  have step (u : ℕ) (hu : t0 ≤ u) (hu1 : u < t1) (h : Good u) : Good (u + 1) := by
    obtain ⟨hi, hJ, hK, hOff⟩ := h
    by_cases hl : ∃ i, r.ev u = .look i ∧ (r.state u).phase i = .idle
    · obtain ⟨i, hL⟩ := hl
      have hx := coRadial1355_look_positions r hL.1 hL.2
      have hid : pcPend r u i = r.posAt u i := by
        unfold pcPend pcPendS
        rw [hL.2]
        rfl
      have hchoose : D (u + 1) i = Classical.choose (pc_look hT r u i hL.2 hL.1).2.2 := by
        simp only [D, coRadial1355_command, dif_pos hL]
      obtain ⟨hd, τ, hpend⟩ := Classical.choose_spec (pc_look hT r u i hL.2 hL.1).2.2
      rw [← hchoose] at hd hpend
      have hco' := hco1 u hu hu1
      obtain ⟨hc', hr', hh'⟩ := fixed u hi
      have hcen := not_central u hi hc'
      have hpre : ¬ IsPreRegular (cfgAt r u) :=
        fun hp => coRadial_preRegular_not_coRadial (hcard u) hcen hh' hp hco'
      have hreg : ¬ IsRegular (cfgAt r u) := by
        intro hreg
        obtain ⟨a, ha, b, hb, hab, hray⟩ := hco'
        have ha' := coRadial_regular_onSEC (hcard u) hreg a ha
        have hb' := coRadial_regular_onSEC (hcard u) hreg b hb
        change dist a (center (cfgAt r u)) = radius (cfgAt r u) at ha'
        change dist b (center (cfgAt r u)) = radius (cfgAt r u) at hb'
        change CoRadialRay (cfgAt r u) a b at hray
        rw [hc'] at ha' hb'
        have hray' : CoRadialRay S a b := by
          change SameRay ℝ (a - center (cfgAt r u)) (b - center (cfgAt r u)) at hray
          rwa [hc'] at hray
        exact hab (ray_eq hray' (ha'.trans hb'.symm))
      have hd' : D (u + 1) i ∈ orStay (coRadialDest (cfgAt r u) (r.posAt u i)) (r.posAt u i) := by
        simpa only [genDest, genStep, if_neg hreg, if_neg hpre, if_neg hcen, if_neg hh',
          if_pos hco'] using hd
      have hJ' : pcPend r (u + 1) i ∈ segment ℝ (r.posAt (u + 1) i) (D (u + 1) i) := by
        rw [hx, hpend]
        exact stopPoint_mem_segment _ _ _ _
      have hgeom := coRadial1355_command_geometry hc' hr' hR (hi.away i _ (pos_mem u i))
        (hmem u i) (hOff i _ (pos_mem u i)) hd'
      have hnother (j : Fin n) (hji : j ≠ i) :
          ¬ (r.ev u = .look j ∧ (r.state u).phase j = .idle) := by
        intro hj
        have he := hj.1.symm.trans hL.1
        injection he with hji'
        exact hji hji'
      have path_eq (j : Fin n) (hji : j ≠ i) : path (u + 1) j = path u j := by
        have hnj := hnother j hji
        have hdj := (other u j hnj (hJ j)).1
        have hpj := (pc_other r u j hnj).1
        simp only [path, hx, hdj, hpj]
      have update : path (u + 1) = Function.update (path u) i (path (u + 1) i) := by
        funext j
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
        · rw [Function.update_of_ne hji]
          exact path_eq j hji
      have hsub : path (u + 1) i ⊆ segment ℝ (r.posAt u i) (D (u + 1) i) := by
        simpa only [hx] using path_subset (u + 1) i
      refine ⟨?_, ?_, ?_, ?_⟩
      · change CoRadialPathInvariant S x₀ (r.posAt (u + 1)) (path (u + 1))
        rw [hx, update]
        exact coRadial_fresh_invariant hi (hI t0) h₀away (pos_mem u) hco' hc' hr' hR
          i (single u i hid) (by simpa only [hx] using pos_mem (u + 1) i) ⟨_, hd', hsub⟩
      · intro j
        by_cases hji : j = i
        · subst j
          exact hJ'
        · exact (other u j (hnother j hji) (hJ j)).2.1
      · intro j hp
        by_cases hji : j = i
        · subst j
          apply hgeom.1
          intro he
          apply hp
          have hseg := hJ'
          rw [hx, he, segment_same, Set.mem_singleton_iff] at hseg
          simpa only [hx] using hseg
        · have hstep := other u j (hnother j hji) (hJ j)
          rw [hstep.1]
          exact hK j (hstep.2.2.1 hp)
      · intro j q hq hqr
        by_cases hji : j = i
        · subst j
          exact hgeom.2 q (hsub hq) hqr
        · exact hOff j q (path_eq j hji ▸ hq) hqr
    · have hs (i : Fin n) := other u i (fun h => hl ⟨i, h⟩) (hJ i)
      refine ⟨coRadial_shrink_invariant hi (hI t0) (pos_mem u) (pos_mem (u + 1))
        (fun i => (hs i).2.2.2.1) (fun i => (hs i).2.2.2.2),
        fun i => (hs i).2.1, ?_, ?_⟩
      · intro i hp
        rw [(hs i).1]
        exact hK i ((hs i).2.2.1 hp)
      · exact fun i q hq hn => hOff i q ((hs i).2.2.2.1 hq) hn
  have goodThrough : ∀ m, t0 + m ≤ t1 → Good (t0 + m) := by
    intro m
    induction m with
    | zero =>
        intro _
        simpa only [Nat.add_zero] using init
    | succ m ih =>
        intro h
        exact step (t0 + m) (by omega) (by omega) (ih (by omega))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h01
  have hfinal : Good t1 := by
    rw [hm]
    exact goodThrough m (by omega)
  obtain ⟨hi, hJ, hK, hOff⟩ := hfinal
  obtain ⟨hc', hr', hh'⟩ := fixed t1 hi
  have coradial_of_ray {i j : Fin n} (hij : i ≠ j)
      (hray : CoRadialRay S (r.posAt t1 i) (r.posAt t1 j)) : IsCoRadial (cfgAt r t1) := by
    refine ⟨_, hmem t1 i, _, hmem t1 j, fun he => hij (hI t1 he), ?_⟩
    change SameRay ℝ (r.posAt t1 i - center (cfgAt r t1))
      (r.posAt t1 j - center (cfgAt r t1))
    rw [hc']
    exact hray
  have off_root (i : Fin n) (hna : ¬ CoRadialRayAnchor S x₀ i) :
      ¬ CoRadialRay S (x₀ i) (r.posAt t1 i) := by
    intro hir
    let E := (Finset.univ : Finset (Fin n)).filter fun j => CoRadialRay S (x₀ i) (x₀ j)
    have hE : E.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameRay.refl _⟩⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image E (fun k => dist (x₀ k) (center S)) hE
    have hij : CoRadialRay S (x₀ i) (x₀ j) := (Finset.mem_filter.mp hj).2
    have ha : CoRadialRayAnchor S x₀ j := by
      intro k hk
      exact hmax k (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, coRadial1355_ray_trans (h₀away j) hij hk⟩)
    have hne : i ≠ j := fun he => hna (he.symm ▸ ha)
    have hjr := hi.anchors j ha _ (pos_mem t1 j)
    exact hnco (coradial_of_ray hne
      (coRadial1355_ray_trans (h₀away i) hir.symm
        (coRadial1355_ray_trans (h₀away j) hij hjr)))
  refine ⟨hc', hr', not_central t1 hi hc', hh', ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, hab, hray⟩ := hco
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    change CoRadialRay S (x₀ i) (x₀ j) at hray
    have hne : dist (x₀ i) (center S) ≠ dist (x₀ j) (center S) :=
      fun he => hab (ray_eq hray he)
    have inner (k : Fin n) (hna : ¬ CoRadialRayAnchor S x₀ k) :
        InSED3 (cfgAt r t1) (r.posAt t1 k) := by
      change dist (r.posAt t1 k) (center (cfgAt r t1)) ≤ radius (cfgAt r t1) / 3
      rw [hc', hr']
      exact hOff k _ (pos_mem t1 k) (off_root k hna)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, inner i (fun h => hlt.not_ge (h j hray))⟩
    · exact ⟨j, inner j (fun h => hlt.not_ge (h i hray.symm))⟩
  · intro i
    by_cases hp : pcPend r t1 i = r.posAt t1 i
    · exact Or.inl hp
    have hseg := track t1 i hp
    have hp_mem : pcPend r t1 i ∈ path t1 i := by
      rw [hseg]
      exact hJ i
    have hinner : InInt3 S (r.posAt t1 i) := by
      rcases hi.active i with he | ⟨h, -⟩ | ⟨hna, hrad⟩
      · exact (hp (by simpa only [he, Set.mem_singleton_iff] using hp_mem)).elim
      · rcases h with hin | ⟨hir, hna⟩
        · exact hin
        · exact (off_root i hna hir).elim
      · exact (off_root i hna (hrad _ (pos_mem t1 i)).1).elim
    refine Or.inr ⟨?_, D t1 i, ?_, hJ i, ?_⟩
    · change dist (r.posAt t1 i) (center (cfgAt r t1)) < radius (cfgAt r t1) / 3
      rw [hc', hr']
      exact hinner
    · change dist (D t1 i) (center (cfgAt r t1)) = radius (cfgAt r t1) / 3
      rw [hc', hr']
      exact hK i hp
    · intro a ha
      have ha' : a ∈ path t1 i := by
        rw [hseg]
        exact ha
      refine ⟨hc'.symm ▸ hi.away i a ha', ?_⟩
      intro j hji hsame
      have hsame' : CoRadialRay S a (r.posAt t1 j) := by
        change SameRay ℝ (a - center S) (r.posAt t1 j - center S)
        simpa only [hc'] using hsame
      have har := (hi.overlap i j hji.symm a ha' _ (pos_mem t1 j) hsame').1
      have hir : CoRadialRay S (x₀ i) (r.posAt t1 i) := by
        by_contra hn
        have he := hi.root_endpoint i _ (pos_mem t1 i) hn a ha' har
        exact hn (he ▸ har)
      exact hnco (coradial_of_ray hji.symm
        (coRadial1355_ray_trans (hi.away i a ha')
          (coRadial1355_ray_trans (h₀away i) hir.symm har) hsame'))

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
