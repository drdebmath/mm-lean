module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkersSet
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousEvents
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialInvariant

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Move Walkers to SEC/3 keeps the footprint set (Lemma 5.3.8)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.8 pp. 63-64 and the second paragraph of
the proof of Lemma 5.3.13 p. 70 (the new walkers move radially to `SEC/3`, so the footprint set is
unchanged). Subtask of #974 (part C2 of #964). The statement is `waiting_moves_walkers` (#1227,
`AsyncCirclePhaseWalkers`) with the footprint set added to the outcome at `t_(i+1)`; #1227
follows from it by dropping that conjunct.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.8, radial moves keep `F(R)` | `waiting_moves_walkers_foot` | PROVED (CONDITIONAL: `RulesOk` and `CritOk`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- If `y - c = a • (x - c)` with `a > 0`, then `dist y c = a * dist x c`: a positive scaling about `c` scales the distance to `c` by `a`. -/
private theorem phaseWalkScaledDist {c x y : P} {a : ℝ} (ha : 0 < a)
    (h : y - c = a • (x - c)) : dist y c = a * dist x c := by
  rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg ha.le, ← dist_eq_norm]

/-- If `T` has the same centre and radius as `S` and `y` lies on the ray from the centre of `S` through `x` (`y - center S = a • (x - center S)`, `a > 0`, `x` off the centre), then `y` in `T` has the same foot and anti-foot as `x` in `S`. -/
private theorem phaseWalkScaledFeet {S T : Finset P} {x y : P} {a : ℝ}
    (hc : center T = center S) (hr : radius T = radius S)
    (hx : 0 < dist x (center S)) (ha : 0 < a)
    (h : y - center S = a • (x - center S)) :
    foot T y = foot S x ∧ antiFoot T y = antiFoot S x := by
  have hd := phaseWalkScaledDist ha h
  have hmul (ρ : ℝ) : ρ / (a * dist x (center S)) * a = ρ / dist x (center S) := by
    field_simp [ha.ne', hx.ne']
  constructor
  · simp only [foot, hc, hr]
    rw [hd, h, smul_smul, hmul]
  · simp only [antiFoot, hc, hr]
    rw [hd, h, smul_smul, hmul]

/-- Positive scalars can be cancelled in `SameRay`: `SameRay ℝ (a • u) (b • v)` with `a, b > 0` gives `SameRay ℝ u v`. -/
private theorem phaseWalkSameRay {u v : P} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : SameRay ℝ (a • u) (b • v)) : SameRay ℝ u v := by
  rcases h with hu | hv | ⟨r, s, hr, hs, he⟩
  · exact Or.inl ((smul_eq_zero.mp hu).resolve_left ha.ne')
  · exact Or.inr (Or.inl ((smul_eq_zero.mp hv).resolve_left hb.ne'))
  · exact Or.inr (Or.inr ⟨r * a, s * b, mul_pos hr ha, mul_pos hs hb,
      by simpa only [smul_smul] using he⟩)

/-- If `g` sends `S` onto `T` (same centre) by positive radial scalings about the centre, and `S` is neither co-radial nor a half disk, then `g` is injective on `S` and `T` is neither co-radial nor a half disk. -/
private theorem phaseWalkRadialImage {S T : Finset P} {g : P → P}
    (hc : center T = center S) (himg : S.image g = T)
    (hray : ∀ x ∈ S, ∃ a : ℝ, 0 < a ∧ g x - center S = a • (x - center S))
    (hco : ¬ IsCoRadial S) (hh : ¬ IsHalfDisk S) :
    Set.InjOn g (S : Set P) ∧ ¬ IsCoRadial T ∧ ¬ IsHalfDisk T := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy he
    by_contra hxy
    obtain ⟨a, ha, hax⟩ := hray x hx
    obtain ⟨b, hb, hby⟩ := hray y hy
    apply hco
    refine ⟨x, hx, y, hy, hxy, Or.inr (Or.inr ⟨a, b, ha, hb, ?_⟩)⟩
    rw [← hax, ← hby, he]
  · rintro ⟨u, hu, v, hv, huv, hs⟩
    rw [← himg] at hu hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a, ha, hax⟩ := hray x hx
    obtain ⟨b, hb, hby⟩ := hray y hy
    change SameRay ℝ (g x - center T) (g y - center T) at hs
    rw [hc, hax, hby] at hs
    exact hco ⟨x, hx, y, hy, fun hxy => huv (congrArg g hxy), phaseWalkSameRay ha hb hs⟩
  · rintro ⟨v, hv, hside⟩
    apply hh
    refine ⟨v, hv, fun x hx => ?_⟩
    obtain ⟨a, ha, hax⟩ := hray x hx
    have hhx := hside (g x) (himg ▸ Finset.mem_image_of_mem g hx)
    rw [hc, hax, wg_cross_smul] at hhx
    exact nonpos_of_mul_nonpos_right hhx ha

/-- For `x` with distance to the centre in `[radius S / 3, radius S]` (positive radius), every point `y` of the segment from `x` to its anti-foot lies on the ray from the centre through `x` (positive scalar) and keeps its distance to the centre in `[radius S / 3, radius S]`. -/
private theorem phaseWalkInwardSegment {S : Finset P} {x y : P} (hr : 0 < radius S)
    (hlo : radius S / 3 ≤ dist x (center S)) (hhi : dist x (center S) ≤ radius S)
    (hy : y ∈ segment ℝ x (antiFoot S x)) :
    ∃ a : ℝ, 0 < a ∧ y - center S = a • (x - center S) ∧
      radius S / 3 ≤ dist y (center S) ∧ dist y (center S) ≤ radius S := by
  have hd : 0 < dist x (center S) := by linarith
  let k : ℝ := (radius S / 3) / dist x (center S)
  have hk : 0 < k := div_pos (by linarith) hd
  have hkd : k * dist x (center S) = radius S / 3 := div_mul_cancel₀ _ hd.ne'
  obtain ⟨p, q, hp, hq, hpq, hxy⟩ := hy
  have ha : 0 < p + q * k := by
    by_cases h : 0 < q
    · exact add_pos_of_nonneg_of_pos hp (mul_pos h hk)
    · have hq0 : q = 0 := le_antisymm (le_of_not_gt h) hq
      simp [hq0] at hpq ⊢
      linarith
  have hvec : y - center S = (p + q * k) • (x - center S) := by
    rw [← hxy]
    change p • x + q • (center S + k • (x - center S)) - center S = _
    calc
      _ = (p + q - 1) • center S + (p + q * k) • (x - center S) := by module
      _ = _ := by rw [hpq, sub_self, zero_smul, zero_add]
  have hdist : dist y (center S) = p * dist x (center S) + q * (radius S / 3) := by
    rw [phaseWalkScaledDist ha hvec]
    calc
      _ = p * dist x (center S) + q * (k * dist x (center S)) := by ring
      _ = _ := by rw [hkd]
  have hsum (d : ℝ) : p * d + q * d = d := by rw [← add_mul, hpq, one_mul]
  refine ⟨p + q * k, ha, hvec, ?_, ?_⟩
  · calc
      radius S / 3 = p * (radius S / 3) + q * (radius S / 3) := (hsum _).symm
      _ ≤ p * dist x (center S) + q * (radius S / 3) :=
        add_le_add (mul_le_mul_of_nonneg_left hlo hp) le_rfl
      _ = dist y (center S) := hdist.symm
  · rw [hdist]
    calc
      _ ≤ p * radius S + q * radius S :=
        add_le_add (mul_le_mul_of_nonneg_left hhi hp)
          (mul_le_mul_of_nonneg_left (by linarith) hq)
      _ = _ := hsum _

/-- In a Valid, Waiting configuration that is not Regular, Pre-regular or Central, with the internal robots among the walkers `W S` (and on their finish lines when Ready), the cautious job is `some (false, W S)`: move exactly the walkers, with no finish step. -/
private theorem phaseWalkInwardJob {S : Finset P} {W : WalkerRule} {Fs : FinishRule}
    (hV : IsValid S) (hW : IsWaiting S) (hsub : intPts S ⊆ W S)
    (hNR : ¬ IsRegular S) (hNP : ¬ IsPreRegular S) (hNC : ¬ IsCentral S)
    (hFL : IsReady S → ∀ x ∈ intPts S, OnFinishLine Fs S x) :
    cautiousJob W Fs S = some (false, W S) := by
  have hno : ¬ ∃ x ∈ S, InInt3 S x := by
    rintro ⟨x, hx, hi⟩
    exact hW.1 x hx hi
  by_cases hready : IsReady S
  · have hfin : ¬ ∃ x ∈ intPts S, ¬ OnFinishLine Fs S x := by
      rintro ⟨x, hx, hn⟩
      exact hn (hFL hready x hx)
    simp [cautiousJob, hNR, hNP, hNC, hV.2.1, hV.2.2.1, hV, hsub, hready, hno, hfin]
  · simp [cautiousJob, hNR, hNP, hNC, hV.2.1, hV.2.2.1, hV, hW, hsub, hready]

/-- Lemma 5.3.8 with footprints: frozen in a Valid and Waiting configuration (internal robots on
their finish lines if it is also Ready) whose internal robots are all walkers, with some walker, a
fair collision-free run freezes later either Regular or Pre-regular, or at a time `t_(i+1)`: Valid,
Waiting and Ready, the walkers on `SEC/3`, every other robot on `SEC`, and the same footprint set
(all moves of Move Walkers to SEC/3 are radial and keep `SED`). -/
theorem waiting_moves_walkers_foot {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hz : FrozenAt r t)
    (hV : IsValid (cfgAt r t)) (hW : IsWaiting (cfgAt r t))
    (hFL : IsReady (cfgAt r t) → ∀ x ∈ intPts (cfgAt r t), OnFinishLine Fs (cfgAt r t) x)
    (hsub : intPts (cfgAt r t) ⊆ W (cfgAt r t)) (hne : (W (cfgAt r t)).Nonempty)
    (hNR : ¬ IsRegular (cfgAt r t)) (hNP : ¬ IsPreRegular (cfgAt r t))
    (hNC : ¬ IsCentral (cfgAt r t)) :
    (∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (IsRegular (cfgAt r t') ∨ IsPreRegular (cfgAt r t'))) ∨
    ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (cfgAt r t').card = n ∧ IsValid (cfgAt r t') ∧
      IsWaiting (cfgAt r t') ∧ IsReady (cfgAt r t') ∧
      (∀ x ∈ cfgAt r t', (x ∈ W (cfgAt r t') → OnSEC3 (cfgAt r t') x) ∧
        (x ∉ W (cfgAt r t') → OnSEC (cfgAt r t') x)) ∧
      footSet (cfgAt r t') = footSet (cfgAt r t) := by
  classical
  let I := cfgAt r t
  let A := footSet I
  let B := A \ W A
  let M : Finset (Fin n) := Finset.univ.filter fun i => foot I (r.posAt t i) ∈ W A
  let E (i : Fin n) := if i ∈ M then antiFoot I (r.posAt t i) else r.posAt t i
  let track (s : ℕ) := ∀ i, r.posAt s i ∈ segment ℝ (r.posAt t i) (E i) ∧
    pcPend r s i ∈ segment ℝ (r.posAt s i) (E i)
  let done (s : ℕ) := t ≤ s ∧ FrozenAt r s ∧ (cfgAt r s).card = n ∧
    IsValid (cfgAt r s) ∧ IsWaiting (cfgAt r s) ∧ IsReady (cfgAt r s) ∧
    (∀ x ∈ cfgAt r s, (x ∈ W (cfgAt r s) → OnSEC3 (cfgAt r s) x) ∧
      (x ∉ W (cfgAt r s) → OnSEC (cfgAt r s) x)) ∧ footSet (cfgAt r s) = A
  change _ ∨ ∃ s, done s
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have : Nonempty (Fin n) := ⟨i₀⟩
  have hmem (s : ℕ) (i : Fin n) : r.posAt s i ∈ cfgAt r s :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hcfgne (s : ℕ) : (cfgAt r s).Nonempty := ⟨_, hmem s i₀⟩
  have hcard (s : ℕ) : (cfgAt r s).card = n := by
    simp [cfgAt, Finset.card_image_of_injective _ (hI s)]
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    change (0 : ℕ) = 1 at hval
    omega
  have hr : 0 < radius I := radius_pos (hmem t i₀) (hmem t i₁) (fun h => hi01 (hI t h))
  have hlo (x : P) (hx : x ∈ I) : radius I / 3 ≤ dist x (center I) :=
    not_lt.mp (hW.1 x hx)
  have hhi (x : P) (hx : x ∈ I) : dist x (center I) ≤ radius I :=
    (isSED_center (hcfgne t)).1 x hx
  have hpos (x : P) (hx : x ∈ I) : 0 < dist x (center I) := by
    linarith [hlo x hx]
  have hfoot_self (x : P) (hx : x ∈ I) (he : OnSEC I x) : foot I x = x :=
    cev_endpoint_self (dir := true) (hpos x hx) he
  have hApos (i : Fin n) : foot I (r.posAt t i) ∈ A :=
    Finset.mem_image_of_mem _ (hmem t i)
  have hAfrom (z : P) (hzA : z ∈ A) : ∃ i, foot I (r.posAt t i) = z := by
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hzA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, hfx⟩
  have hAne : A.Nonempty := ⟨_, hApos i₀⟩
  have ⟨hAc, hAr⟩ : center A = center I ∧ radius A = radius I := by
    apply coRadial_sed_of_ext (hcfgne t) hAne
    · intro z hzA
      obtain ⟨i, rfl⟩ := hAfrom z hzA
      exact (cev_endpoint_dist (dir := true) hr (hpos _ (hmem t i))).le
    · intro x hx
      obtain ⟨hxI, hxsec⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_image.mpr ⟨x, hxI, hfoot_self x hxI hxsec⟩
  have hAsec (z : P) (hzA : z ∈ A) : OnSEC A z := by
    obtain ⟨i, rfl⟩ := hAfrom z hzA
    change dist (foot I (r.posAt t i)) (center A) = radius A
    rw [hAc, hAr]
    exact cev_endpoint_dist (dir := true) hr (hpos _ (hmem t i))
  have hAray (x : P) (hx : x ∈ I) :
      ∃ a : ℝ, 0 < a ∧ foot I x - center I = a • (x - center I) := by
    refine ⟨radius I / dist x (center I), div_pos hr (hpos x hx), ?_⟩
    simp only [foot, add_sub_cancel_left]
  obtain ⟨hAinj, hAco, hAh⟩ :=
    phaseWalkRadialImage hAc (show I.image (foot I) = A from rfl) hAray hV.2.1 hV.2.2.1
  have hAcard : A.card = n := by
    change (I.image (foot I)).card = n
    rw [Finset.card_image_of_injOn hAinj]
    exact hcard t
  have hI2 : 2 ≤ I.card := by
    rw [hcard t]
    omega
  have hAmu := walkers_radial_mu hAc hV.2.1 hAco hI2
    (show I.image (foot I) = A from rfl) hAinj hAray
  have hAwait : IsWaiting A := by
    refine ⟨fun x hx hi => ?_, fun x hx _ _ => ?_⟩
    · have hsec : dist x (center A) = radius A := hAsec x hx
      change dist x (center A) < radius A / 3 at hi
      rw [hAr] at hsec hi
      linarith
    · obtain ⟨hxA, hnx⟩ := Finset.mem_filter.mp hx
      exact (hnx (hAsec x hxA)).elim
  have hAval : IsValid A := ⟨by rw [hAcard]; omega, hAco, hAh, Or.inr hAwait⟩
  have hIW : W I = I.filter fun x => foot I x ∈ W A :=
    hR.walker_foot I (hcard t) hV hW
  have hWne : (W A).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    change x ∈ W I at hx
    rw [hIW] at hx
    exact ⟨foot I x, (Finset.mem_filter.mp hx).2⟩
  have hclasses : 1 < numClasses A := by
    have hp : 0 < numClasses A := by
      unfold numClasses
      exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (hApos i₀)⟩
    have hn₁ : numClasses A ≠ 1 := by
      intro h
      obtain ⟨x, hx⟩ := hWne
      rw [hR.walker_none A hAcard hAval hAwait h] at hx
      simp at hx
    omega
  have hmover := hR.walker_movable A hAcard hAval hAwait hAsec hclasses
  obtain ⟨a, _, haClass⟩ := hmover.1
  have hWA : W A ⊆ A := by
    rw [haClass]
    exact Finset.filter_subset _ _
  have hBne : B.Nonempty := by
    by_contra h
    apply hmover.2.1
    apply Finset.Subset.antisymm hWA
    intro x hx
    by_contra hxW
    exact h ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxW⟩⟩
  have hBsed : IsSED B (center I) (radius I) := by
    have hcB : center B = center A := hmover.2.2.1
    have hrB : radius B = radius A := hmover.2.2.2
    simpa only [hcB, hrB, hAc, hAr] using isSED_center hBne
  have hM (i : Fin n) : i ∈ M ↔ foot I (r.posAt t i) ∈ W A := by simp [M]
  have hmuM {i j : Fin n} (hi : i ∈ M) (hj : j ∈ M) :
      mu I (r.posAt t i) = mu I (r.posAt t j) := by
    have hx := (hM i).mp hi
    have hy := (hM j).mp hj
    rw [haClass] at hx hy
    unfold analogyClass at hx hy
    rw [← hAmu _ (hmem t i), ← hAmu _ (hmem t j),
      (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
  have hnon (i : Fin n) (hi : i ∉ M) : OnSEC I (r.posAt t i) := by
    by_contra h
    have hw := hsub (Finset.mem_filter.mpr ⟨hmem t i, h⟩)
    change r.posAt t i ∈ W I at hw
    rw [hIW] at hw
    exact hi ((hM i).mpr (Finset.mem_filter.mp hw).2)
  have hEm (i : Fin n) (hi : i ∈ M) : E i = antiFoot I (r.posAt t i) := by simp [E, hi]
  have hEn (i : Fin n) (hi : i ∉ M) : E i = r.posAt t i := by simp [E, hi]
  have hAanti (i : Fin n) : antiFoot A (foot I (r.posAt t i)) = antiFoot I (r.posAt t i) := by
    obtain ⟨a, ha, hax⟩ := hAray _ (hmem t i)
    exact (phaseWalkScaledFeet hAc hAr (hpos _ (hmem t i)) ha hax).2
  -- The fixed SEC points in B preserve the disk, so the radial tracks preserve the footprints.
  have hstate (s : ℕ) (hs : track s) :
      center (cfgAt r s) = center I ∧ radius (cfgAt r s) = radius I ∧
      (∀ i, foot (cfgAt r s) (r.posAt s i) = foot I (r.posAt t i) ∧
        antiFoot (cfgAt r s) (r.posAt s i) = antiFoot I (r.posAt t i)) ∧
      (∀ i ∉ M, r.posAt s i = r.posAt t i) ∧
      IsValid (cfgAt r s) ∧ IsWaiting (cfgAt r s) ∧
      intPts (cfgAt r s) ⊆ M.image (r.posAt s) ∧ W (cfgAt r s) = M.image (r.posAt s) ∧
      footSet (cfgAt r s) = A ∧ ∀ i, radius I / 3 ≤ dist (r.posAt s i) (center I) := by
    let T := cfgAt r s
    have hstay (i : Fin n) (hi : i ∉ M) : r.posAt s i = r.posAt t i := by
      have hx := (hs i).1
      rwa [hEn i hi, segment_same, Set.mem_singleton_iff] at hx
    have hradial (i : Fin n) :
        ∃ a : ℝ, 0 < a ∧ r.posAt s i - center I = a • (r.posAt t i - center I) ∧
          radius I / 3 ≤ dist (r.posAt s i) (center I) ∧
          dist (r.posAt s i) (center I) ≤ radius I := by
      by_cases hi : i ∈ M
      · have hx := (hs i).1
        rw [hEm i hi] at hx
        exact phaseWalkInwardSegment hr (hlo _ (hmem t i)) (hhi _ (hmem t i)) hx
      · rw [hstay i hi]
        exact ⟨1, one_pos, (one_smul ℝ _).symm, hlo _ (hmem t i), hhi _ (hmem t i)⟩
    have hBsub : B ⊆ T := by
      intro z hzB
      obtain ⟨hzA, hzW⟩ := Finset.mem_sdiff.mp hzB
      obtain ⟨i, hi⟩ := hAfrom z hzA
      have hnM : i ∉ M := fun h => hzW (hi ▸ (hM i).mp h)
      have he := hfoot_self _ (hmem t i) (hnon i hnM)
      rw [he] at hi
      exact (hstay i hnM |>.trans hi) ▸ hmem s i
    have hsed : IsSED T (center I) (radius I) := by
      refine ⟨?_, fun c ρ hcov => hBsed.2 c ρ (fun x hx => hcov x (hBsub hx))⟩
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, _, _, _, hi⟩ := hradial i
      exact hi
    obtain ⟨hc, hd⟩ := isSED_unique (isSED_center (hcfgne s)) hsed
    have hfeet (i : Fin n) : foot T (r.posAt s i) = foot I (r.posAt t i) ∧
        antiFoot T (r.posAt s i) = antiFoot I (r.posAt t i) := by
      obtain ⟨a, ha, hv, _, _⟩ := hradial i
      exact phaseWalkScaledFeet hc hd (hpos _ (hmem t i)) ha hv
    have hlower (i : Fin n) : radius I / 3 ≤ dist (r.posAt s i) (center I) := by
      obtain ⟨_, _, _, h, _⟩ := hradial i
      exact h
    let g : P → P := r.posAt s ∘ Function.invFun (r.posAt t)
    have hg (i : Fin n) : g (r.posAt t i) = r.posAt s i := by
      unfold g Function.comp
      rw [Function.leftInverse_invFun (hI t) i]
    have hgi : I.image g = T := by
      change (Finset.univ.image (r.posAt t)).image g = Finset.univ.image (r.posAt s)
      rw [Finset.image_image]
      exact congrArg (fun f : Fin n → P => Finset.univ.image f) (funext hg)
    have hgray (x : P) (hx : x ∈ I) : ∃ a : ℝ, 0 < a ∧ g x - center I = a • (x - center I) := by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a, ha, hray, _, _⟩ := hradial i
      exact ⟨a, ha, by rw [hg i]; exact hray⟩
    obtain ⟨hginj, hco, hhalf⟩ := phaseWalkRadialImage hc hgi hgray hV.2.1 hV.2.2.1
    have hmu := walkers_radial_mu hc hV.2.1 hco hI2 hgi hginj hgray
    have hmupos (i : Fin n) : mu T (r.posAt s i) = mu I (r.posAt t i) := by
      simpa only [hg i] using hmu _ (hmem t i)
    have hsec (i : Fin n) (hi : i ∉ M) : OnSEC T (r.posAt s i) := by
      change dist (r.posAt s i) (center T) = radius T
      rw [hc, hd, hstay i hi]
      exact hnon i hi
    have hint : intPts T ⊆ M.image (r.posAt s) := by
      intro x hx
      obtain ⟨hxT, hnx⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxT
      exact Finset.mem_image.mpr ⟨i, by by_contra hi; exact hnx (hsec i hi), rfl⟩
    have hw : IsWaiting T := by
      refine ⟨?_, ?_⟩
      · intro x hx hx3
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        change dist (r.posAt s i) (center T) < radius T / 3 at hx3
        rw [hc, hd] at hx3
        exact not_lt_of_ge (hlower i) hx3
      · intro x hx y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hint hx)
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hint hy)
        rw [hmupos i, hmupos j, hmuM hi hj]
    have hv : IsValid T := ⟨by rw [hcard s]; omega, hco, hhalf, Or.inr hw⟩
    have hfs : footSet T = A := by
      change (Finset.univ.image (r.posAt s)).image (foot T) =
        (Finset.univ.image (r.posAt t)).image (foot I)
      rw [Finset.image_image, Finset.image_image]
      exact congrArg (fun f : Fin n → P => Finset.univ.image f) (funext fun i => (hfeet i).1)
    have hwalk : W T = M.image (r.posAt s) := by
      rw [hR.walker_foot T (hcard s) hv hw, hfs]
      ext x
      constructor
      · intro hx
        obtain ⟨hxT, hxf⟩ := Finset.mem_filter.mp hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxT
        rw [(hfeet i).1] at hxf
        exact Finset.mem_image.mpr ⟨i, (hM i).mpr hxf, rfl⟩
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨hmem s i, (hfeet i).1.symm ▸ (hM i).mp hi⟩
    exact ⟨hc, hd, hfeet, hstay, hv, hw, hint, hwalk, hfs, hlower⟩
  have hfinish (s : ℕ) (hts : t ≤ s) (hs : track s)
      (harr : ∀ i ∈ M, r.posAt s i = antiFoot I (r.posAt t i)) : done s := by
    obtain ⟨hc, hd, _, hstay, hv, hw, _, hwalk, hfoot, _⟩ := hstate s hs
    have hEpos (i : Fin n) : r.posAt s i = E i := by
      by_cases hi : i ∈ M
      · rw [hEm i hi]; exact harr i hi
      · rw [hEn i hi]; exact hstay i hi
    have hfrozen : FrozenAt r s := by
      apply (pc_frozen_iff r s).mpr
      intro i
      have hp := (hs i).2
      rwa [← hEpos i, segment_same, Set.mem_singleton_iff] at hp
    have hcfg : cfgAt r s = B ∪ (W A).image (antiFoot A) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        by_cases hi : i ∈ M
        · apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨_, (hM i).mp hi, (hAanti i).trans (harr i hi).symm⟩
        · apply Finset.mem_union_left
          rw [hstay i hi, ← hfoot_self _ (hmem t i) (hnon i hi)]
          exact Finset.mem_sdiff.mpr ⟨hApos i, fun h => hi ((hM i).mpr h)⟩
      · intro hx
        rcases Finset.mem_union.mp hx with hxB | hxA
        · obtain ⟨hxA, hxW⟩ := Finset.mem_sdiff.mp hxB
          obtain ⟨i, hi⟩ := hAfrom x hxA
          have hnM : i ∉ M := fun h => hxW (hi ▸ (hM i).mp h)
          rw [hfoot_self _ (hmem t i) (hnon i hnM)] at hi
          exact ((hstay i hnM).trans hi) ▸ hmem s i
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxA
          obtain ⟨i, hi⟩ := hAfrom y (hWA hy)
          have hiM := (hM i).mpr (hi.symm ▸ hy)
          rw [← hi, hAanti i, ← harr i hiM]
          exact hmem s i
    have hready : IsReady (cfgAt r s) := by
      rw [hcfg]
      exact (walkers_set_ready hR hAcard hAval hAwait hAsec hclasses).2.2.2.1
    refine ⟨hts, hfrozen, hcard s, hv, hw, hready, ?_, hfoot⟩
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    constructor
    · intro hi
      rw [hwalk] at hi
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
      have hiM : i ∈ M := hI s he ▸ hj
      change dist (r.posAt s i) (center (cfgAt r s)) = radius (cfgAt r s) / 3
      rw [hc, hd, harr i hiM]
      exact cev_endpoint_dist (dir := false) hr (hpos _ (hmem t i))
    · intro hi
      have hnM : i ∉ M := by
        intro hm
        exact hi (hwalk.symm ▸ Finset.mem_image_of_mem _ hm)
      change dist (r.posAt s i) (center (cfgAt r s)) = radius (cfgAt r s)
      rw [hc, hd, hstay i hnM]
      exact hnon i hnM
  have hjob₀ : cautiousJob W Fs I = some (false, W I) :=
    phaseWalkInwardJob hV hW hsub hNR hNP hNC hFL
  have htrack₀ : track t := by
    intro i
    rw [(pc_frozen_iff r t).mp hz i]
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  by_cases harr₀ : ∀ i ∈ M, r.posAt t i = antiFoot I (r.posAt t i)
  · exact Or.inr ⟨t, hfinish t le_rfl htrack₀ harr₀⟩
  by_contra hfail
  -- Unless an allowed outcome occurs, the same cautious job remains active after every event.
  have hpref (k : ℕ) : CautiousPrefix W Fs r t (t + k) false M ∧ track (t + k) := by
    induction k with
    | zero =>
      rw [Nat.add_zero]
      obtain ⟨_, _, _, _, _, _, _, hwalk, _, _⟩ := hstate t htrack₀
      refine ⟨⟨le_rfl, ?_⟩, htrack₀⟩
      intro s hs hst
      have he : s = t := le_antisymm hst hs
      subst s
      exact ⟨hjob₀.trans (congrArg (fun C => some (false, C)) hwalk),
        rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
    | succ k ih =>
      let s := t + k
      change CautiousPrefix W Fs r t (s + 1) false M ∧ track (s + 1)
      obtain ⟨hp, hs⟩ := ih
      have hts : t ≤ s := Nat.le_add_right _ _
      obtain ⟨hjob, _, _, hfeet, _⟩ := hp.2 s hts le_rfl
      have htrack : track (s + 1) := by
        intro i
        obtain ⟨hx, he⟩ := hs i
        have step : r.posAt (s + 1) i ∈ segment ℝ (r.posAt s i) (E i) ∧
            pcPend r (s + 1) i ∈ segment ℝ (r.posAt (s + 1) i) (E i) := by
          by_cases hL : r.ev s = .look i ∧ (r.state s).phase i = .idle
          · obtain ⟨hpos', _, D, hD, τ, hpD⟩ := pc_look hT r s i hL.2 hL.1
            rw [genDest_eq_cautiousDest hjob] at hD
            obtain ⟨hseg, hsel⟩ := pc_segment_spec hD
            have hDs : D ∈ segment ℝ (r.posAt s i) (E i) := by
              by_cases heq : D = r.posAt s i
              · rw [heq]; exact left_mem_segment ℝ _ _
              · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (hsel heq).1
                have hi : i ∈ M := hI s hji ▸ hj
                change D ∈ segment ℝ (r.posAt s i) (antiFoot (cfgAt r s) (r.posAt s i)) at hseg
                rw [(hfeet i hi).2, ← hEm i hi] at hseg
                exact hseg
            rw [hpos', hpD]
            exact ⟨left_mem_segment ℝ _ _, (convex_segment _ _).segment_subset
              (left_mem_segment ℝ _ _) hDs (stopPoint_mem_segment _ _ _ _)⟩
          · obtain ⟨hp', hx'⟩ := pc_other r s i hL
            rw [hp']
            exact ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) he hx',
              mem_segment_iff_wbtw.mpr
                ((mem_segment_iff_wbtw.mp he).trans_left_right (mem_segment_iff_wbtw.mp hx'))⟩
        exact ⟨(convex_segment _ _).segment_subset hx (right_mem_segment ℝ _ _) step.1, step.2⟩
      have hnext : t ≤ s + 1 := hts.trans (Nat.le_succ s)
      have hna : ¬ ∀ i ∈ M, r.posAt (s + 1) i = antiFoot I (r.posAt t i) :=
        fun ha => hfail (Or.inr ⟨s + 1, hfinish _ hnext htrack ha⟩)
      obtain ⟨hc, hd, hf, hstay, hv, hw, hint, hwalk, _, hbound⟩ := hstate (s + 1) htrack
      have halt := (cautious_arrival_or_annulus hC hT r hz hp (fun v _ => hI v) hr hlo).2
      have halternative : r.posAt (s + 1) = r.posAt t ∨
          ∃ i, radius I / 3 < dist (r.posAt (s + 1) i) (center I) ∧
            dist (r.posAt (s + 1) i) (center I) < radius I := by
        apply halt
        intro ha
        apply hna
        intro i hi
        simpa [cautiousEndpoint] using ha i hi
      have hjob' : cautiousJob W Fs (cfgAt r (s + 1)) = some (false, M.image (r.posAt (s + 1))) := by
        rw [← hwalk]
        rcases halternative with heq | ⟨i, hlow, hhigh⟩
        · have hcfg : cfgAt r (s + 1) = I := by
            change Finset.univ.image (r.posAt (s + 1)) = Finset.univ.image (r.posAt t)
            rw [heq]
          rw [hcfg]
          exact hjob₀
        · have hnpre : ¬ IsPreRegular (cfgAt r (s + 1)) := by
            intro hpre
            have hfrozen := hC.intercept hT r hz hp (fun v _ => hI v) hpre
            exact hfail (Or.inl ⟨s + 1, hnext, hfrozen, Or.inr hpre⟩)
          have hnreg : ¬ IsRegular (cfgAt r (s + 1)) := by
            intro hreg
            have he : dist (r.posAt (s + 1) i) (center (cfgAt r (s + 1))) =
                radius (cfgAt r (s + 1)) :=
              coRadial_regular_onSEC (by rw [hcard]; exact hn) hreg _ (hmem _ i)
            rw [hc, hd] at he
            exact hhigh.ne he
          have hnready : ¬ IsReady (cfgAt r (s + 1)) := by
            intro hready
            rcases hready.1 _ (hmem _ i) with he | he
            · change dist (r.posAt (s + 1) i) (center (cfgAt r (s + 1))) =
                radius (cfgAt r (s + 1)) at he
              rw [hc, hd] at he
              exact hhigh.ne he
            · change dist (r.posAt (s + 1) i) (center (cfgAt r (s + 1))) ≤
                radius (cfgAt r (s + 1)) / 3 at he
              rw [hc, hd] at he
              exact (not_le_of_gt hlow) he
          have hncenter (x : P) (hx : x ∈ cfgAt r (s + 1)) :
              x ≠ center (cfgAt r (s + 1)) := by
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
            intro he
            have hb := hbound j
            rw [hc] at he
            rw [he, dist_self] at hb
            linarith
          have hnc : ¬ IsCentral (cfgAt r (s + 1)) :=
            fun h => hncenter _ h rfl
          exact phaseWalkInwardJob hv hw (hwalk.symm ▸ hint) hnreg hnpre hnc
            (fun h => (hnready h).elim)
      refine ⟨⟨hnext, ?_⟩, htrack⟩
      intro v htv hv
      rcases eq_or_lt_of_le hv with he | hlt
      · subst v
        exact ⟨hjob', hc, hd, fun i _ => hf i, hstay⟩
      · exact hp.2 v htv (Nat.lt_succ_iff.mp hlt)
  have hp (s : ℕ) (hs : t ≤ s) : CautiousPrefix W Fs r t s false M := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    exact (hpref k).1
  obtain ⟨s, hs, harr⟩ := cautious_move_completes hC hT r hI hF hz hp
  have htrack : track s := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    exact (hpref k).2
  exact hfail (Or.inr ⟨s, hfinish s hs htrack (by simpa using harr)⟩)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
