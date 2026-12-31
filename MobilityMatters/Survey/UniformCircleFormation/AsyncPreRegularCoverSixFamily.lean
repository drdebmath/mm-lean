module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyPair
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyRays
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyRatio
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyLevels

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the n = 6 companion continuum is one two-ray family (Lemma 5.2.30)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54, Lemma 5.2.31 pp. 54-55
(intervals `aa'`, `bb'`, lines `l`, `l'` parallel), §4.2.1 pp. 33-34. Subtask of #1140, shared
with #1149 and #1152 (coordinator ruling of 24 Nov 2026).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.30 + Lemma 5.2.31 (`A = {r0, r1}` companions): one family on two rays with `|xa| = λ|xb|`, levels `bb'` and `aa'` closed intervals | `sixFamily` | PROVED from subtasks #1201-#1204 (`sixFamily_pair`, `sixFamily_rays`, `sixFamily_ratio`, `sixFamily_levels`) |
| §4.2.1: the continuum data do not change while the movers slide on their rays | `sixFamily_transport` | PROVED |
| same, along a cautious prefix | `sixFamily_prefix` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Assembly of Lemma 5.2.30 from the subtasks (#1201-#1204) -/

/-- The levels of `a` are the levels of `b` scaled by the ratio. -/
theorem sf_scale {S M : Finset P} {a b : P} {l : ℝ}
    (hrays : ∀ T ∈ sixCompanion S M, ∃ qa qb : P, T \ (S \ M) = {qa, qb} ∧ qa ≠ center S ∧
      qb ≠ center S ∧ OnRay (center S) a qa ∧ OnRay (center S) b qb ∧
      ¬ OnRay (center S) a qb ∧ ¬ OnRay (center S) b qa)
    (hl : ∀ T ∈ sixCompanion S M, ∀ qa qb : P, T \ (S \ M) = {qa, qb} →
      qa ≠ center S → qb ≠ center S → OnRay (center S) a qa → OnRay (center S) b qb →
      dist qa (center S) = l * dist qb (center S)) :
    sixLevels S M a = (fun v => l * v) '' sixLevels S M b := by
  ext u
  simp only [sixLevels, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨T, hT, p, hp, hpc, hpa, rfl⟩
    obtain ⟨qa, qb, hTq, hqa, hqb, ra, rb, nab, -⟩ := hrays T hT
    rw [hTq, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp
    · rw [hp]
      exact ⟨dist qb (center S), ⟨T, hT, qb, by rw [hTq]; simp, hqb, rb, rfl⟩,
        (hl T hT qa qb hTq hqa hqb ra rb).symm⟩
    · exact absurd (hp ▸ hpa : OnRay (center S) a qb) nab
  · rintro ⟨v, ⟨T, hT, p, hp, hpc, hpb, rfl⟩, rfl⟩
    obtain ⟨qa, qb, hTq, hqa, hqb, ra, rb, -, nba⟩ := hrays T hT
    rw [hTq, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp
    · exact absurd (hp ▸ hpb : OnRay (center S) b qa) nba
    · rw [hp]
      exact ⟨T, hT, qa, by rw [hTq]; simp, hqa, ra, (hl T hT qa qb hTq hqa hqb ra rb).symm⟩

/-- Lemma 5.2.30 assembled for an ordered pair `(a, b)` with ratio `l ≥ 1`. -/
theorem sf_assemble {S M : Finset P} {a b : P} {l lo hi : ℝ} (hab : a ≠ b) (hM : M = {a, b})
    (hrays : ∀ T ∈ sixCompanion S M, ∃ qa qb : P, T \ (S \ M) = {qa, qb} ∧ qa ≠ center S ∧
      qb ≠ center S ∧ OnRay (center S) a qa ∧ OnRay (center S) b qb ∧
      ¬ OnRay (center S) a qb ∧ ¬ OnRay (center S) b qa)
    (hl : ∀ T ∈ sixCompanion S M, ∀ qa qb : P, T \ (S \ M) = {qa, qb} →
      qa ≠ center S → qb ≠ center S → OnRay (center S) a qa → OnRay (center S) b qb →
      dist qa (center S) = l * dist qb (center S))
    (hl1 : 1 ≤ l) (hlo : 0 < lo) (hlohi : lo < hi) (hLb : sixLevels S M b = Set.Icc lo hi) :
    ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ M = {a, b} ∧ 0 < sixLow S M ∧ 1 ≤ sixRatio S M ∧
      sixLow S M < sixHigh S M / sixRatio S M ∧
      sixLevels S M b = Set.Icc (sixLow S M) (sixHigh S M / sixRatio S M) ∧
      sixLevels S M a = Set.Icc (sixRatio S M * sixLow S M) (sixHigh S M) ∧
      ∀ T ∈ sixCompanion S M, ∃ qa qb : P, T \ (S \ M) = {qa, qb} ∧
        qa ≠ center S ∧ qb ≠ center S ∧ OnRay (center S) a qa ∧ OnRay (center S) b qb ∧
        dist qa (center S) = sixRatio S M * dist qb (center S) := by
  have hl0 : 0 < l := by linarith
  have hLa : sixLevels S M a = Set.Icc (l * lo) (l * hi) := by
    rw [sf_scale hrays hl, hLb, Set.image_mul_left_Icc hl0.le hlohi.le]
  have hMs : (M : Set P) = {a, b} := by rw [hM, Finset.coe_pair]
  have himg : ∀ F : Set ℝ → ℝ, (fun m => F (sixLevels S M m)) '' (M : Set P) =
      {F (Set.Icc (l * lo) (l * hi)), F (Set.Icc lo hi)} := by
    intro F
    rw [hMs, Set.image_pair, hLa, hLb]
  have h1 : l * lo ≤ l * hi := mul_le_mul_of_nonneg_left hlohi.le hl0.le
  have h2 : lo ≤ l * lo := le_mul_of_one_le_left hlo.le hl1
  have h3 : hi ≤ l * hi := le_mul_of_one_le_left (by linarith) hl1
  have hlow : sixLow S M = lo := by
    unfold sixLow
    rw [himg sInf, csInf_Icc h1, csInf_Icc hlohi.le, csInf_pair]
    exact inf_eq_right.2 h2
  have hratio : sixRatio S M = l := by
    unfold sixRatio
    rw [himg sInf, hlow, csInf_Icc h1, csInf_Icc hlohi.le, csSup_pair, sup_eq_left.2 h2,
      mul_div_cancel_right₀ l hlo.ne']
  have hhigh : sixHigh S M = l * hi := by
    unfold sixHigh
    rw [himg sSup, csSup_Icc h1, csSup_Icc hlohi.le, csSup_pair]
    exact sup_eq_left.2 h3
  refine ⟨a, by rw [hM]; simp, b, by rw [hM]; simp, hab, hM, ?_⟩
  rw [hlow, hratio, hhigh, hLa, hLb, mul_div_cancel_left₀ hi hl0.ne']
  refine ⟨hlo, hl1, hlohi, rfl, rfl, ?_⟩
  intro T hT
  obtain ⟨qa, qb, hTq, hqa, hqb, ra, rb, -, -⟩ := hrays T hT
  exact ⟨qa, qb, hTq, hqa, hqb, ra, rb, hl T hT qa qb hTq hqa hqb ra rb⟩

/-- Lemma 5.2.30 (with the set-up of Lemma 5.2.31, `A = {r0, r1}` companions), n = 6: when the
selected cautious job has infinitely many radial completions, the moving class is two points
`a ≠ b`; in every companion completion the moved points are one point `qa` on the ray of `a` and
one point `qb` on the ray of `b` with `|qa| = λ |qb|`, `λ = sixRatio S M ≥ 1` (all far edges are
parallel, intercept theorem); the levels of `b` form the closed interval `bb' = [sixLow,
sixHigh / λ]` (nondegenerate) and those of `a` the interval `aa' = [λ sixLow, sixHigh]`. -/
theorem sixFamily {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite) :
    ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ M = {a, b} ∧ 0 < sixLow S M ∧ 1 ≤ sixRatio S M ∧
      sixLow S M < sixHigh S M / sixRatio S M ∧
      sixLevels S M b = Set.Icc (sixLow S M) (sixHigh S M / sixRatio S M) ∧
      sixLevels S M a = Set.Icc (sixRatio S M * sixLow S M) (sixHigh S M) ∧
      ∀ T ∈ sixCompanion S M, ∃ qa qb : P, T \ (S \ M) = {qa, qb} ∧
        qa ≠ center S ∧ qb ≠ center S ∧ OnRay (center S) a qa ∧ OnRay (center S) b qb ∧
        dist qa (center S) = sixRatio S M * dist qb (center S) := by
  obtain ⟨a, ha, b, hb, hab, hM⟩ := sixFamily_pair h6 hC h4 hjob hinf
  have hrays := fun T (hT : T ∈ sixCompanion S M) =>
    sixFamily_rays h6 hC h4 hjob hinf hab hM hT
  obtain ⟨l, hl0, hl⟩ := sixFamily_ratio h6 hC h4 hjob hinf hab hM
  by_cases hl1 : 1 ≤ l
  · obtain ⟨lo, hi, hlo, hlohi, hLb⟩ := sixFamily_levels h6 hC h4 hjob hinf hb
    exact sf_assemble hab hM hrays hl hl1 hlo hlohi hLb
  · have hM' : M = {b, a} := hM.trans (Finset.pair_comm a b)
    have hrays' := fun T (hT : T ∈ sixCompanion S M) =>
      sixFamily_rays h6 hC h4 hjob hinf hab.symm hM' hT
    obtain ⟨lo, hi, hlo, hlohi, hLa⟩ := sixFamily_levels h6 hC h4 hjob hinf ha
    refine sf_assemble (l := l⁻¹) hab.symm hM' hrays' ?_ ?_ hlo hlohi hLa
    · intro T hT qb qa hTq hqb hqa rb ra
      have h := hl T hT qa qb (by rw [hTq, Finset.pair_comm]) hqa hqb ra rb
      rw [h, ← mul_assoc, inv_mul_cancel₀ hl0.ne', one_mul]
    · exact (one_le_inv₀ hl0).2 (not_le.1 hl1).le

/-! ## Helpers for the transport (G3) -/

/-- The still points agree when the non-movers stayed (as `slr_still`). -/
theorem sf_still {n : ℕ} {a b : Fin n → P} (ha : Function.Injective a)
    (hb : Function.Injective b) (movers : Finset (Fin n)) (hst : ∀ i ∉ movers, b i = a i) :
    Finset.univ.image b \ movers.image b = Finset.univ.image a \ movers.image a := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, rfl⟩, hn⟩
    have hk : k ∉ movers := fun hk => hn ⟨k, hk, rfl⟩
    refine ⟨⟨k, (hst k hk).symm⟩, ?_⟩
    rintro ⟨m, hm, hmk⟩
    rw [hst k hk] at hmk
    exact hk (ha hmk ▸ hm)
  · rintro ⟨⟨k, rfl⟩, hn⟩
    have hk : k ∉ movers := fun hk => hn ⟨k, hk, rfl⟩
    refine ⟨⟨k, hst k hk⟩, ?_⟩
    rintro ⟨m, hm, hmk⟩
    rw [← hst k hk] at hmk
    exact hk (hb hmk ▸ hm)

/-- A ray does not change when its defining point slides along it. -/
theorem sf_onRay {c x y p : P} {κ : ℝ} (hκ : 0 < κ) (h : y - c = κ • (x - c)) :
    OnRay c y p ↔ OnRay c x p := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * κ, mul_nonneg ht hκ.le, by rw [h, smul_smul]⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t / κ, div_nonneg ht hκ.le, ?_⟩
    rw [h, smul_smul, div_mul_cancel₀ t hκ.ne']

/-- The point at level `l` on a ray does not depend on the point defining the ray. -/
theorem sf_pt {c x y : P} {κ : ℝ} (hκ : 0 < κ) (h : y - c = κ • (x - c)) (l : ℝ) :
    (l / dist y c) • (y - c) = (l / dist x c) • (x - c) := by
  have hd : dist y c = κ * dist x c := by
    rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg hκ.le, ← dist_eq_norm]
  rw [hd, h, smul_smul]
  rcases eq_or_ne (dist x c) 0 with h0 | h0
  · have hx : x = c := dist_eq_zero.1 h0
    simp [hx]
  · have hκ0 : κ ≠ 0 := hκ.ne'
    congr 1
    field_simp

/-- Images of the movers under functions that agree mover by mover. -/
theorem sf_img {n : ℕ} {a b : Fin n → P} {movers : Finset (Fin n)} {Fa Fb : P → ℝ}
    (h : ∀ i ∈ movers, Fb (b i) = Fa (a i)) :
    Fb '' ↑(movers.image b) = Fa '' ↑(movers.image a) := by
  rw [Finset.coe_image, Finset.coe_image, Set.image_image, Set.image_image]
  exact Set.image_congr h

/-- The companion continuum, its levels, `sixLow`, `sixHigh`, `sixRatio` and the chain points do
not change when the movers slide along their rays and the enclosing disk stays (as
`pcrit_rc_eq` for the radial completions). -/
theorem sixFamily_transport {n : ℕ} {a b : Fin n → P} (hb : Function.Injective b)
    (ha : Function.Injective a) (movers : Finset (Fin n))
    (hc : center (Finset.univ.image b) = center (Finset.univ.image a))
    (hR : radius (Finset.univ.image b) = radius (Finset.univ.image a))
    (hst : ∀ i ∉ movers, b i = a i)
    (hray : ∀ i ∈ movers, ∃ κ : ℝ, 0 < κ ∧
      b i - center (Finset.univ.image a) = κ • (a i - center (Finset.univ.image a))) :
    sixCompanion (Finset.univ.image b) (movers.image b) =
        sixCompanion (Finset.univ.image a) (movers.image a) ∧
      (∀ i ∈ movers, sixLevels (Finset.univ.image b) (movers.image b) (b i) =
        sixLevels (Finset.univ.image a) (movers.image a) (a i)) ∧
      sixLow (Finset.univ.image b) (movers.image b) =
        sixLow (Finset.univ.image a) (movers.image a) ∧
      sixHigh (Finset.univ.image b) (movers.image b) =
        sixHigh (Finset.univ.image a) (movers.image a) ∧
      sixRatio (Finset.univ.image b) (movers.image b) =
        sixRatio (Finset.univ.image a) (movers.image a) ∧
      sixChainPts (Finset.univ.image b) (movers.image b) =
        sixChainPts (Finset.univ.image a) (movers.image a) := by
  set Sa := Finset.univ.image a
  set Sb := Finset.univ.image b
  set Ma := movers.image a
  set Mb := movers.image b
  have hstill : Sb \ Mb = Sa \ Ma := sf_still ha hb movers hst
  have hrc : radialCompletions Sb Mb = radialCompletions Sa Ma :=
    pcrit_rc_eq hb ha movers hc hR hst hray
  have hcomp : sixCompanion Sb Mb = sixCompanion Sa Ma := by
    ext T
    simp only [sixCompanion, Set.mem_ofPred_eq, hrc, hstill]
  have hlev : ∀ i ∈ movers, sixLevels Sb Mb (b i) = sixLevels Sa Ma (a i) := by
    intro i hi
    obtain ⟨κ, hκ, hbκ⟩ := hray i hi
    ext u
    simp only [sixLevels, Set.mem_ofPred_eq, hcomp, hstill, hc, sf_onRay hκ hbκ]
  have hinf : (fun m => sInf (sixLevels Sb Mb m)) '' ↑Mb =
      (fun m => sInf (sixLevels Sa Ma m)) '' ↑Ma :=
    sf_img (fun i hi => by simp only [hlev i hi])
  have hsup : (fun m => sSup (sixLevels Sb Mb m)) '' ↑Mb =
      (fun m => sSup (sixLevels Sa Ma m)) '' ↑Ma :=
    sf_img (fun i hi => by simp only [hlev i hi])
  have hlow : sixLow Sb Mb = sixLow Sa Ma := congrArg sInf hinf
  have hhigh : sixHigh Sb Mb = sixHigh Sa Ma := congrArg sSup hsup
  have hratio : sixRatio Sb Mb = sixRatio Sa Ma :=
    congrArg₂ HDiv.hDiv (congrArg sSup hinf) hlow
  have hchain : sixChainLevels Sb Mb = sixChainLevels Sa Ma := by
    unfold sixChainLevels
    rw [hlow, hratio, hhigh, hR]
  refine ⟨hcomp, hlev, hlow, hhigh, hratio, ?_⟩
  ext q
  simp only [sixChainPts, Set.mem_ofPred_eq, hchain, hc]
  constructor
  · rintro ⟨m, hm, l, hl, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨κ, hκ, hbκ⟩ := hray i hi
    exact ⟨a i, Finset.mem_image_of_mem a hi, l, hl, by rw [sf_pt hκ hbκ l]⟩
  · rintro ⟨m, hm, l, hl, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨κ, hκ, hbκ⟩ := hray i hi
    exact ⟨b i, Finset.mem_image_of_mem b hi, l, hl, by rw [sf_pt hκ hbκ l]⟩

/-- Along a cautious prefix the companion continuum data at `s` are those at `start`. -/
theorem sixFamily_prefix {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t) (hI0 : Function.Injective (r.posAt start))
    (hIs : Function.Injective (r.posAt s)) :
    sixCompanion (cfgAt r s) (movers.image (r.posAt s)) =
        sixCompanion (cfgAt r start) (movers.image (r.posAt start)) ∧
      (∀ i ∈ movers, sixLevels (cfgAt r s) (movers.image (r.posAt s)) (r.posAt s i) =
        sixLevels (cfgAt r start) (movers.image (r.posAt start)) (r.posAt start i)) ∧
      sixLow (cfgAt r s) (movers.image (r.posAt s)) =
        sixLow (cfgAt r start) (movers.image (r.posAt start)) ∧
      sixHigh (cfgAt r s) (movers.image (r.posAt s)) =
        sixHigh (cfgAt r start) (movers.image (r.posAt start)) ∧
      sixRatio (cfgAt r s) (movers.image (r.posAt s)) =
        sixRatio (cfgAt r start) (movers.image (r.posAt start)) ∧
      sixChainPts (cfgAt r s) (movers.image (r.posAt s)) =
        sixChainPts (cfgAt r start) (movers.image (r.posAt start)) := by
  have hPs := hP.2 s h1 h2
  dsimp only at hPs
  obtain ⟨-, hcen, hrad, -, hst⟩ := hPs
  exact sixFamily_transport hIs hI0 movers hcen hrad hst (fun i hi => pcrit_ray hP h1 h2 hi)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
