module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverAperiodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRunLate
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupSccNotPre

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Cautious-Move-reachable completions are anchored along an n = 6 cautious move

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1137 (sixLaggard_envelope, #1134).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31 run invariant (companion continuum) | `sixLaggard_run_anchor` | PROVED (via `sixRun_late_companion`, task #1149, `AsyncPreRegularCoverSixRunLate`, now sorry-free) |
| reduction to the core run invariant | `sixLaggard_run_anchor_of_core` | PROVED (CONDITIONAL: hypothesis `SixRunLateCore`) |
| Lemma 5.2.31 core run invariant (late companion completion) | `SixRunLateCore` | a definition of the statement; proved as `sixRun_late_companion` in task #1149 |
| (helpers) still points, rays, levels | `slr_not_pre`, `slr_ray`, `slr_level`, `slr_still` | PROVED |

Reduction (proved here): the radial completions, the still points and the centre are constant
along the prefix (`pcrit_rc_eq`, `pcrit_ray`, `slr_still`), so a laggard completion `T` of the
current configuration is a radial completion of the start configuration, non-companion or
companion with the same moved set. In a companion one some mover moves (otherwise `T` is the
current configuration, which is not Pre-regular on a cautious branch, `slr_not_pre`); the moving
mover `i` is extreme and stops not past another mover `j`, which therefore does not move; there
are at most two movers (`apf_select`, `apf_walker`), so `T` is the current configuration with `i`
moved alone. `SixRunLateCore` then says `j` is unmoved or at level `sixLow`/`sixHigh`;
`j`'s position is the anchor (`slr_level`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A cautious job is not selected on a Pre-regular set. -/
theorem slr_not_pre {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) : ¬ IsPreRegular S :=
  dsn_not_pre h

/-- A point on the ray through `x`, where `x` is on the ray through `p`, is on the ray through
`p`. -/
theorem slr_ray {c x p y : P} {κ : ℝ} (hκ : 0 < κ) (hx : x - c = κ • (p - c))
    (h : OnRay c x y) : OnRay c p y := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s * κ, mul_nonneg hs hκ.le, by rw [hx, smul_smul]⟩

/-- A point of the ray through `p` at distance `L` from `c`. -/
theorem slr_level {c p q : P} {κ L : ℝ} (hκ : 0 < κ) (hq : q - c = κ • (p - c))
    (hL : dist q c = L) : q = c + (L / dist p c) • (p - c) :=
  dsn_level hκ hq hL

/-- Along a cautious prefix the still points do not change. -/
theorem slr_still {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {start t : ℕ} {movers : Finset (Fin n)} (hinj0 : Function.Injective (r.posAt start))
    (hinjt : Function.Injective (r.posAt t))
    (hstill : ∀ i ∉ movers, r.posAt t i = r.posAt start i) :
    cfgAt r t \ movers.image (r.posAt t) = cfgAt r start \ movers.image (r.posAt start) :=
  dsn_still hinj0 hinjt hstill

/-- The core run invariant of Lemma 5.2.31 (n = 6, Cautious Move order with the chain critical
points), as a proposition: at the end `t` of a cautious prefix, if moving the extreme mover `i`
alone along its ray to `x'` (forwards, not past the level of the other mover `j`) gives a
companion completion of the start configuration, then `j` has not moved since `start`, or `j`
stands at level `sixLow` or `sixHigh`. Not proved here (see the module docstring). -/
def SixRunLateCore : Prop :=
  ∀ {Cr : CritRule},
    (∀ (S : Finset P) (dir : Bool) (M : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
      cautiousJob stdWalker stdFinish S = some (dir, M) → ¬ (radialCompletions S M).Finite →
      Cr S = crHalf S ∪ sixRule S) →
    ∀ {tg : View .none → P}, GenSpec tg stdWalker stdFinish Cr →
    ∀ (r : PlaneEventRun axes_async (localAlgo 6 tg)) {start : ℕ} {dir : Bool}
      {movers : Finset (Fin 6)}, FrozenAt r start → ucfClass (cfgAt r start) = 4 →
    ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
      (∀ s ≤ t, Function.Injective (r.posAt s)) →
      ¬ (radialCompletions (cfgAt r t) (movers.image (r.posAt t))).Finite →
    ∀ {i j : Fin 6}, i ∈ movers → j ∈ movers → i ≠ j → ∀ {x' : P},
      OnRay (center (cfgAt r start)) (r.posAt start i) x' →
      (if dir then
        dist (r.posAt t i) (center (cfgAt r start)) < dist x' (center (cfgAt r start)) ∧
          dist x' (center (cfgAt r start)) ≤ dist (r.posAt t j) (center (cfgAt r start))
      else
        dist (r.posAt t j) (center (cfgAt r start)) ≤ dist x' (center (cfgAt r start)) ∧
          dist x' (center (cfgAt r start)) < dist (r.posAt t i) (center (cfgAt r start))) →
      (if dir then ∀ z ∈ movers.image (r.posAt t),
        dist (r.posAt t i) (center (cfgAt r start)) ≤ dist z (center (cfgAt r start))
      else ∀ z ∈ movers.image (r.posAt t),
        dist z (center (cfgAt r start)) ≤ dist (r.posAt t i) (center (cfgAt r start))) →
      Finset.univ.image (Function.update (r.posAt t) i x') ∈
        sixCompanion (cfgAt r start) (movers.image (r.posAt start)) →
      r.posAt t j = r.posAt start j ∨
        dist (r.posAt t j) (center (cfgAt r start)) =
          sixLow (cfgAt r start) (movers.image (r.posAt start)) ∨
        dist (r.posAt t j) (center (cfgAt r start)) =
          sixHigh (cfgAt r start) (movers.image (r.posAt start))

/-- The reduction of `sixLaggard_run_anchor` to the core run invariant `SixRunLateCore`. -/
theorem sixLaggard_run_anchor_of_core (hcore : SixRunLateCore) {Cr : CritRule}
    (hCr : ∀ (S : Finset P) (dir : Bool) (M : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
      cautiousJob stdWalker stdFinish S = some (dir, M) → ¬ (radialCompletions S M).Finite →
      Cr S = crHalf S ∪ sixRule S)
    {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo 6 tg)) {start : ℕ} {dir : Bool}
    {movers : Finset (Fin 6)} (hF : FrozenAt r start) (h4 : ucfClass (cfgAt r start) = 4)
    {t : ℕ} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s))
    (hinf : ¬ (radialCompletions (cfgAt r t) (movers.image (r.posAt t))).Finite)
    {T : Finset P} (hT : T ∈ sixLaggard (cfgAt r t) (movers.image (r.posAt t)) dir) :
    T ∈ sixNonCompanion (cfgAt r start) (movers.image (r.posAt start)) ∨
      (T ∈ sixCompanion (cfgAt r start) (movers.image (r.posAt start)) ∧
        ∃ q ∈ T \ (cfgAt r start \ movers.image (r.posAt start)), ∃ i ∈ movers,
          q = r.posAt start i ∨
          q = center (cfgAt r start) +
            (sixLow (cfgAt r start) (movers.image (r.posAt start)) /
              dist (r.posAt start i) (center (cfgAt r start))) •
              (r.posAt start i - center (cfgAt r start)) ∨
          q = center (cfgAt r start) +
            (sixHigh (cfgAt r start) (movers.image (r.posAt start)) /
              dist (r.posAt start i) (center (cfgAt r start))) •
              (r.posAt start i - center (cfgAt r start))) := by
  have hst : start ≤ t := hP.1
  have hinjt : Function.Injective (r.posAt t) := hI t le_rfl
  have hinj0 : Function.Injective (r.posAt start) := hI start hst
  have hPt := hP.2 t hst le_rfl
  dsimp only at hPt
  obtain ⟨hjobt, hcen, hrad, -, hstill⟩ := hPt
  have hrc : radialCompletions (cfgAt r t) (movers.image (r.posAt t)) =
      radialCompletions (cfgAt r start) (movers.image (r.posAt start)) :=
    pcrit_rc_eq hinjt hinj0 movers hcen hrad hstill fun i hi => pcrit_ray hP hst le_rfl hi
  have hstillset := slr_still hinj0 hinjt hstill
  obtain ⟨hTrc, g, hTg, hoff, hon⟩ := hT
  have hTrc0 : T ∈ radialCompletions (cfgAt r start) (movers.image (r.posAt start)) :=
    hrc ▸ hTrc
  by_cases hcomp : OnMarkedEdge T (T \ (cfgAt r start \ movers.image (r.posAt start)))
  swap
  · exact Or.inl ⟨hTrc0, hcomp⟩
  refine Or.inr ⟨⟨hTrc0, hcomp⟩, ?_⟩
  have hmemt : ∀ k, r.posAt t k ∈ cfgAt r t := fun k =>
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  by_cases hall : ∀ x ∈ movers.image (r.posAt t), g x = x
  · exfalso
    apply slr_not_pre hjobt
    have hfix : ∀ z ∈ cfgAt r t, g z = z := fun z hz =>
      if hzM : z ∈ movers.image (r.posAt t) then hall z hzM else hoff z hz hzM
    have hTS : T = cfgAt r t := by
      rw [hTg, Finset.image_congr (g := id) (fun z hz => hfix z hz), Finset.image_id]
    rw [← hTS]
    exact hTrc.1
  push Not at hall
  obtain ⟨x, hxM, hgx⟩ := hall
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hxM
  have hmv := (hon _ hxM).2 hgx
  have hrayt := (hon _ hxM).1
  obtain ⟨y, hyM, hyx, hgy, hlev, hlow⟩ : ∃ y ∈ movers.image (r.posAt t),
      y ≠ r.posAt t i ∧ g y = y ∧
      (if dir then dist (r.posAt t i) (center (cfgAt r t)) <
            dist (g (r.posAt t i)) (center (cfgAt r t)) ∧
          dist (g (r.posAt t i)) (center (cfgAt r t)) ≤ dist y (center (cfgAt r t))
        else dist y (center (cfgAt r t)) ≤ dist (g (r.posAt t i)) (center (cfgAt r t)) ∧
          dist (g (r.posAt t i)) (center (cfgAt r t)) < dist (r.posAt t i) (center (cfgAt r t))) ∧
      (if dir then ∀ z ∈ movers.image (r.posAt t),
          dist (r.posAt t i) (center (cfgAt r t)) ≤ dist z (center (cfgAt r t))
        else ∀ z ∈ movers.image (r.posAt t),
          dist z (center (cfgAt r t)) ≤ dist (r.posAt t i) (center (cfgAt r t))) := by
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmv ⊢
      obtain ⟨h1, h2, y, hyM, h3⟩ := hmv
      have hyx : y ≠ r.posAt t i := by rintro rfl; linarith
      refine ⟨y, hyM, hyx, ?_, ⟨h3, h2⟩, h1⟩
      by_contra hgy
      have key := (hon y hyM).2 hgy
      simp only [Bool.false_eq_true, ↓reduceIte] at key
      linarith [key.1 _ hxM]
    · simp only [↓reduceIte] at hmv ⊢
      obtain ⟨h1, h2, y, hyM, h3⟩ := hmv
      have hyx : y ≠ r.posAt t i := by rintro rfl; linarith
      refine ⟨y, hyM, hyx, ?_, ⟨h2, h3⟩, h1⟩
      by_contra hgy
      have key := (hon y hyM).2 hgy
      simp only [↓reduceIte] at key
      linarith [key.1 _ hxM]
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hyM
  have hij : i ≠ j := fun h => hyx (by rw [h])
  rw [hcen] at hlev hlow hrayt
  -- at most two movers (Aperiodic analogy classes)
  have h4t : ucfClass (cfgAt r t) = 4 := (ucfClass_prefix hP hI hst le_rfl).trans h4
  have hSne : (cfgAt r t).Nonempty := ⟨_, hmemt i⟩
  have hinjα := apf_alpha_inj h4t hSne
  have hMS2 : movers.image (r.posAt t) ⊆ cfgAt r t ∧ (movers.image (r.posAt t)).card ≤ 2 := by
    rcases (apf_job hjobt).2 with h | h
    · rw [h]; exact apf_select hinjα h4t
    · rw [h]; exact apf_walker hSne (pcd_job hjobt).2 (pcd_job hjobt).1 hinjα
  have hcard : movers.card ≤ 2 := by
    rw [← Finset.card_image_of_injective movers hinjt]; exact hMS2.2
  have hk2 : ∀ k ∈ movers, k = i ∨ k = j := by
    intro k hk
    by_contra hne
    push Not at hne
    have hsub : ({i, j, k} : Finset (Fin 6)) ⊆ movers := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h <;> rw [h] <;> assumption
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_eq_three.2 ⟨i, j, k, hij, Ne.symm hne.1, Ne.symm hne.2, rfl⟩] at h3
    omega
  have hTeq : T = Finset.univ.image (Function.update (r.posAt t) i (g (r.posAt t i))) := by
    rw [hTg]
    unfold cfgAt
    rw [Finset.image_image]
    apply Finset.image_congr
    intro k _
    simp only [Function.comp_apply]
    by_cases hki : k = i
    · rw [hki, Function.update_self]
    · rw [Function.update_of_ne hki]
      by_cases hk : k ∈ movers
      · rcases hk2 k hk with h | h
        · exact absurd h hki
        · rw [h]; exact hgy
      · refine hoff _ (hmemt k) fun h => hk ?_
        obtain ⟨m, hm, hmk⟩ := Finset.mem_image.1 h
        exact hinjt hmk ▸ hm
  obtain ⟨κi, hκi, hκieq⟩ := pcrit_ray hP hst le_rfl hi
  have hray' := slr_ray hκi hκieq hrayt
  have hTc : Finset.univ.image (Function.update (r.posAt t) i (g (r.posAt t i))) ∈
      sixCompanion (cfgAt r start) (movers.image (r.posAt start)) := by
    rw [← hTeq]; exact ⟨hTrc0, hcomp⟩
  have hD := hcore hCr hG r hF h4 hP hI hinf hi hj hij hray' hlev hlow hTc
  refine ⟨r.posAt t j, Finset.mem_sdiff.2 ⟨?_, ?_⟩, j, hj, ?_⟩
  · rw [hTg]
    have := Finset.mem_image_of_mem g (hmemt j)
    rwa [hgy] at this
  · rw [← hstillset]
    intro h
    exact (Finset.mem_sdiff.1 h).2 (Finset.mem_image_of_mem _ hj)
  · obtain ⟨κ, hκ, hκeq⟩ := pcrit_ray hP hst le_rfl hj
    rcases hD with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (slr_level hκ hκeq h))
    · exact Or.inr (Or.inr (slr_level hκ hκeq h))

/-- Lemma 5.2.31 run invariant (n = 6): along a cautious prefix with infinitely many completions,
every Cautious-Move-reachable completion of the current configuration is a non-companion
completion of the start configuration, or a companion completion of the start configuration
one of whose moved points is anchored: the start position of a mover, or the point of a mover's
ray at the lowest (`sixLow`) or highest (`sixHigh`) level of the continuum. -/
theorem sixLaggard_run_anchor {Cr : CritRule}
    (hCr : ∀ (S : Finset P) (dir : Bool) (M : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
      cautiousJob stdWalker stdFinish S = some (dir, M) → ¬ (radialCompletions S M).Finite →
      Cr S = crHalf S ∪ sixRule S)
    {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo 6 tg)) {start : ℕ} {dir : Bool}
    {movers : Finset (Fin 6)} (hF : FrozenAt r start) (h4 : ucfClass (cfgAt r start) = 4)
    {t : ℕ} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s))
    (hinf : ¬ (radialCompletions (cfgAt r t) (movers.image (r.posAt t))).Finite)
    {T : Finset P} (hT : T ∈ sixLaggard (cfgAt r t) (movers.image (r.posAt t)) dir) :
    T ∈ sixNonCompanion (cfgAt r start) (movers.image (r.posAt start)) ∨
      (T ∈ sixCompanion (cfgAt r start) (movers.image (r.posAt start)) ∧
        ∃ q ∈ T \ (cfgAt r start \ movers.image (r.posAt start)), ∃ i ∈ movers,
          q = r.posAt start i ∨
          q = center (cfgAt r start) +
            (sixLow (cfgAt r start) (movers.image (r.posAt start)) /
              dist (r.posAt start i) (center (cfgAt r start))) •
              (r.posAt start i - center (cfgAt r start)) ∨
          q = center (cfgAt r start) +
            (sixHigh (cfgAt r start) (movers.image (r.posAt start)) /
              dist (r.posAt start i) (center (cfgAt r start))) •
              (r.posAt start i - center (cfgAt r start))) := by
  exact sixLaggard_run_anchor_of_core (fun {_Cr} hCr {_tg} hG r {_start} {_dir} {_movers} hF h4 {_t} hP hI hinf {_i} {_j} hi hj hij {_x'} hray hlev hlow hT =>
    sixRun_late_companion hCr hG r hF h4 hP hI hinf hi hj hij hray hlev hlow hT)
    hCr hG r hF h4 hP hI hinf hT

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
