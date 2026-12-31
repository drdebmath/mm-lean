module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverCore
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverMono

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a companion completion reachable late in an n = 6 cautious move is anchored

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1137 (core run invariant used by #1141, `sixLaggard_run_anchor`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31 run invariant (companion continuum, chain `c_i`, midpoint stops) | `sixRun_late_companion` | PROVED (the `sixFamily` subtasks of #1185 are done; build sorry-free) |
| (helper) the moved points of a one-mover update | `srl_sd` | PROVED |

Proof. As `sixCompanion_formed_core` (`AsyncPreRegularCoverSixCoverCore`), with the virtual
configuration `f = update (posAt t) i x'` in place of the configuration at `t + 1`. `sixFamily`
gives the two-ray family `|qa| = λ |qb|`, `λ = sixRatio ≥ 1`; `f` is injective (six points), so
`{qa, qb} = {x', x_j(t)}`. For `dir = true`, `λ > 1`, the level order `|x'| ≤ |x_j(t)|` forces
`x_j(t) = qa`; every command of `j` ends below `λ·max(L, |x_i|)` (`scc_run`, `sixRun_mono`), which
is at most `λ|x'| = |x_j(t)|` at `t`, so `j` did not move. For `λ = 1` every command of `j` ends
at most at `max(L, |x_i|)` (laggard completion or chain), and `|x_i| < |x'| = |x_j(t)|`, so `j`
did not move or stands at `L`. `dir = false` is the mirror (`min(H, |x_i|)/λ`, level `H`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The moved points of an injective update that fixes the non-movers. -/
theorem srl_sd {f a : Fin 6 → P} {movers : Finset (Fin 6)} (hf : Function.Injective f)
    (ha : Function.Injective a) (hst : ∀ k ∉ movers, f k = a k) :
    Finset.univ.image f \ (Finset.univ.image a \ movers.image a) = movers.image f := by
  ext y
  constructor
  · intro hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy1
    by_cases hk : k ∈ movers
    · exact Finset.mem_image_of_mem _ hk
    · exfalso
      apply hy2
      have hm : f k ∈ Finset.univ.image a := by
        rw [hst k hk]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      refine Finset.mem_sdiff.2 ⟨hm, fun h => ?_⟩
      obtain ⟨m, hm, hmk⟩ := Finset.mem_image.1 h
      have e : m = k := ha (hmk.trans (hst k hk))
      exact hk (e ▸ hm)
  · intro hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    refine Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
    obtain ⟨m, -, hmk⟩ := Finset.mem_image.1 h1
    have hmM : m ∉ movers := fun hm => h2 (Finset.mem_image.2 ⟨m, hm, hmk⟩)
    have e : m = k := hf ((hst m hmM).trans hmk)
    exact hmM (e ▸ hk)

/-- Lemma 5.2.31 run invariant (n = 6, Cautious Move order with the chain critical points): at the
end `t` of a cautious prefix, if moving the extreme mover `i` alone along its ray to `x'` (forwards,
not past the level of the other mover `j`) gives a companion completion of the start
configuration, then `j` has not moved since `start`, or `j` stands at level `sixLow` or `sixHigh`. -/
theorem sixRun_late_companion {Cr : CritRule}
    (hCr : ∀ (S : Finset P) (dir : Bool) (M : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
      cautiousJob stdWalker stdFinish S = some (dir, M) → ¬ (radialCompletions S M).Finite →
      Cr S = crHalf S ∪ sixRule S)
    {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo 6 tg)) {start : ℕ} {dir : Bool}
    {movers : Finset (Fin 6)} (hF : FrozenAt r start) (h4 : ucfClass (cfgAt r start) = 4)
    {t : ℕ} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s))
    (hinf : ¬ (radialCompletions (cfgAt r t) (movers.image (r.posAt t))).Finite)
    {i j : Fin 6} (hi : i ∈ movers) (hj : j ∈ movers) (hij : i ≠ j) {x' : P}
    (hray : OnRay (center (cfgAt r start)) (r.posAt start i) x')
    (hlev : if dir then
        dist (r.posAt t i) (center (cfgAt r start)) < dist x' (center (cfgAt r start)) ∧
          dist x' (center (cfgAt r start)) ≤ dist (r.posAt t j) (center (cfgAt r start))
      else
        dist (r.posAt t j) (center (cfgAt r start)) ≤ dist x' (center (cfgAt r start)) ∧
          dist x' (center (cfgAt r start)) < dist (r.posAt t i) (center (cfgAt r start)))
    (hlow : if dir then ∀ z ∈ movers.image (r.posAt t),
        dist (r.posAt t i) (center (cfgAt r start)) ≤ dist z (center (cfgAt r start))
      else ∀ z ∈ movers.image (r.posAt t),
        dist z (center (cfgAt r start)) ≤ dist (r.posAt t i) (center (cfgAt r start)))
    (hT : Finset.univ.image (Function.update (r.posAt t) i x') ∈
      sixCompanion (cfgAt r start) (movers.image (r.posAt start))) :
    r.posAt t j = r.posAt start j ∨
      dist (r.posAt t j) (center (cfgAt r start)) =
        sixLow (cfgAt r start) (movers.image (r.posAt start)) ∨
      dist (r.posAt t j) (center (cfgAt r start)) =
        sixHigh (cfgAt r start) (movers.image (r.posAt start)) := by
  by_cases hts : t = start
  · subst hts
    exact Or.inl rfl
  obtain ⟨t0, rfl⟩ : ∃ t0, t = t0 + 1 := ⟨t - 1, by have := hP.1; omega⟩
  have hst0 : start ≤ t0 := by have := hP.1; omega
  have hP0 : CautiousPrefix stdWalker stdFinish r start t0 dir movers := by
    unfold CautiousPrefix
    exact ⟨hst0, fun w h1 h2 => hP.2 w h1 (by omega)⟩
  have hmemc : ∀ u j, r.posAt u j ∈ cfgAt r u := fun u j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hI0 : Function.Injective (r.posAt start) := hI start (by omega)
  have hIt : Function.Injective (r.posAt (t0 + 1)) := hI (t0 + 1) le_rfl
  obtain ⟨hjob0, -⟩ := hP.2 start le_rfl hP.1
  have hC0 : ¬ IsCoRadial (cfgAt r start) := (pcd_job hjob0).2
  have hcard : ∀ w ≤ t0 + 1, (cfgAt r w).card = 6 := by
    intro w hw
    unfold cfgAt
    rw [Finset.card_image_of_injective _ (hI w hw), Finset.card_univ, Fintype.card_fin]
  have hinf0 : ¬ (radialCompletions (cfgAt r start) (movers.image (r.posAt start))).Finite := by
    obtain ⟨-, hct, hRt, -, hstt⟩ := hP.2 (t0 + 1) hP.1 le_rfl
    have hrc : radialCompletions (cfgAt r (t0 + 1)) (movers.image (r.posAt (t0 + 1))) =
        radialCompletions (cfgAt r start) (movers.image (r.posAt start)) :=
      pcrit_rc_eq hIt hI0 movers hct hRt hstt (fun k hk => pcrit_ray hP hP.1 le_rfl hk)
    rw [← hrc]
    exact hinf
  obtain ⟨a, ha, b, hb, hab, hM2, hL0, hlam1, hLH, hlevb, hleva, hfam⟩ :=
    sixFamily (hcard start (by omega)) hC0 h4 hjob0 hinf0
  obtain ⟨c, hc⟩ : ∃ c, c = center (cfgAt r start) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = radius (cfgAt r start) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = sixLow (cfgAt r start) (movers.image (r.posAt start)) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = sixHigh (cfgAt r start) (movers.image (r.posAt start)) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = sixRatio (cfgAt r start) (movers.image (r.posAt start)) :=
    ⟨_, rfl⟩
  have hcf : (sixChainPts (cfgAt r start) (movers.image (r.posAt start))).Finite := by
    refine scc_chain_fin hL0 hlam1 ?_ ?_
    · have h' := hLH
      have hq0 : 0 < sixRatio (cfgAt r start) (movers.image (r.posAt start)) := by linarith
      have := (lt_div_iff₀ hq0).1 h'
      nlinarith
    · rw [← hR]
      have hw := scc_window (show sixLow (cfgAt r start) (movers.image (r.posAt start)) ∈
        sixLevels (cfgAt r start) (movers.image (r.posAt start)) b by
          rw [hlevb]; exact ⟨le_rfl, hLH.le⟩)
      rw [← hR] at hw
      linarith [hw.1]
  have hLwin : R / 3 ≤ L ∧ L ≤ R := by
    have hw := scc_window (show sixLow (cfgAt r start) (movers.image (r.posAt start)) ∈
      sixLevels (cfgAt r start) (movers.image (r.posAt start)) b by
        rw [hlevb]; exact ⟨le_rfl, hLH.le⟩)
    rw [← hR, ← hL] at hw
    exact hw
  simp only [← hL, ← hH, ← hlam, ← hc] at hL0 hlam1 hLH hlevb hleva hfam
  rw [← hc] at hray hlev hlow
  rw [← hc, ← hL, ← hH]
  have hlpos : 0 < lam := by linarith
  have hlamL : lam * L < H := by
    have := (lt_div_iff₀ hlpos).1 hLH
    linarith
  have hHwin : R / 3 ≤ H ∧ H ≤ R := by
    have hw := scc_window (show sixHigh (cfgAt r start) (movers.image (r.posAt start)) ∈
      sixLevels (cfgAt r start) (movers.image (r.posAt start)) a by
        rw [hleva, ← hH]; exact ⟨hlamL.le, le_rfl⟩)
    rw [← hR, ← hH] at hw
    exact hw
  have hHpos : 0 < H := by nlinarith
  have hRpos : 0 < R := by linarith [hLwin.2]
  have hpre := fun w (h1 : start ≤ w) (h2 : w ≤ t0 + 1) =>
    sixFamily_prefix hP h1 h2 hI0 (hI w h2)
  -- prefix facts
  have hWf : ∀ w, start ≤ w → w ≤ t0 + 1 →
      cautiousJob stdWalker stdFinish (cfgAt r w) = some (dir, movers.image (r.posAt w)) ∧
      center (cfgAt r w) = c ∧ radius (cfgAt r w) = R ∧
      Cr (cfgAt r w) = crHalf (cfgAt r w) ∪ sixRule (cfgAt r w) ∧
      ¬ (radialCompletions (cfgAt r w) (movers.image (r.posAt w))).Finite ∧
      (∀ x ∈ cfgAt r w, x ≠ c) := by
    intro w h1 h2
    obtain ⟨hjob, hcw, hRw, -, hstw⟩ := hP.2 w h1 h2
    have hrc : radialCompletions (cfgAt r w) (movers.image (r.posAt w)) =
        radialCompletions (cfgAt r start) (movers.image (r.posAt start)) :=
      pcrit_rc_eq (hI w h2) hI0 movers hcw hRw hstw (fun i hi => pcrit_ray hP h1 h2 hi)
    have hinfw : ¬ (radialCompletions (cfgAt r w) (movers.image (r.posAt w))).Finite := by
      rw [hrc]; exact hinf0
    have hC : ¬ IsCoRadial (cfgAt r w) := (pcd_job hjob).2
    have h4w : ucfClass (cfgAt r w) = 4 := (ucfClass_prefix hP hI h1 h2).trans h4
    refine ⟨hjob, hcw.trans hc.symm, hRw.trans hR.symm, hCr _ _ _ hC h4w hjob hinfw, hinfw, ?_⟩
    intro x hx hxc
    apply (pcd_job hjob).1
    unfold IsCentral
    rw [hcw, ← hc, ← hxc]
    exact hx
  have hnct : ∀ k, r.posAt (t0 + 1) k ≠ c := fun k =>
    (hWf (t0 + 1) hP.1 le_rfl).2.2.2.2.2 _ (hmemc _ k)
  have hchl : ∀ w, start ≤ w → w ≤ t0 + 1 → ∀ l,
      ((∃ i : ℕ, l = L * lam ^ i) ∨ (∃ i : ℕ, l = H / lam ^ i)) → R / 3 ≤ l → l ≤ R →
      l ∈ sixChainLevels (cfgAt r w) (movers.image (r.posAt w)) := by
    intro w h1 h2 l hl hl1 hl2
    obtain ⟨-, -, hLw, hHw, hlw, -⟩ := hpre w h1 h2
    obtain ⟨-, -, hRw, -⟩ := hWf w h1 h2
    unfold sixChainLevels
    rw [hLw, hHw, hlw, hRw, ← hL, ← hH, ← hlam]
    exact ⟨hl, hl1, hl2⟩
  have hchC : ∀ w, start ≤ w → w ≤ t0 + 1 → ∀ x ∈ movers.image (r.posAt w),
      ∀ l ∈ sixChainLevels (cfgAt r w) (movers.image (r.posAt w)),
      icvRay c x l ∈ Cr (cfgAt r w) := by
    intro w h1 h2 x hx l hl
    obtain ⟨hjob, hcw, -, hCrw, hinfw, -⟩ := hWf w h1 h2
    obtain ⟨-, -, -, -, -, hchw⟩ := hpre w h1 h2
    rw [hCrw]
    refine Finset.mem_union_right _ (scc_rule_chain hjob hinfw (by rw [hchw]; exact hcf)
      ⟨x, hx, l, hl, ?_⟩)
    rw [hcw]; rfl
  have hlagC : ∀ w, start ≤ w → w ≤ t0 + 1 →
      ∀ T ∈ sixLaggard (cfgAt r w) (movers.image (r.posAt w)) dir, ∀ p ∈ T,
      p ∈ Cr (cfgAt r w) := by
    intro w h1 h2 T hT p hp
    obtain ⟨hjob, -, -, hCrw, hinfw, -⟩ := hWf w h1 h2
    rw [hCrw]
    exact Finset.mem_union_right _ (scc_rule_lag hjob hinfw (scc_lag_fin (hcard w h2)
      (pcd_job hjob).2 ((ucfClass_prefix hP hI h1 h2).trans h4) hjob) hT hp)
  -- the virtual configuration `f`: `i` moved to `x'`
  obtain ⟨f, hf⟩ : ∃ f, f = Function.update (r.posAt (t0 + 1)) i x' := ⟨_, rfl⟩
  rw [← hf] at hT
  obtain ⟨-, -, -, -, hstt⟩ := hP.2 (t0 + 1) hP.1 le_rfl
  have hfi : f i = x' := by rw [hf, Function.update_apply, ite_eq_left rfl]
  have hfk : ∀ k, k ≠ i → f k = r.posAt (t0 + 1) k := fun k hk => by
    rw [hf, Function.update_apply, ite_eq_right hk]
  have hji : j ≠ i := fun h => hij h.symm
  have hx'c : x' ≠ c := by
    intro h
    rw [h, dist_self] at hlev
    split_ifs at hlev with hd
    · exact absurd hlev.1 (not_lt.2 dist_nonneg)
    · exact hnct j (dist_le_zero.1 hlev.1)
  have hfinj : Function.Injective f := by
    obtain ⟨-, g, hg, hTg, -, -⟩ := hT.1
    have h1 : (Finset.univ.image f).card = 6 := by
      rw [hTg, Finset.card_image_of_injOn hg, hcard start (by omega)]
    have h2 : (Finset.univ.image f).card = (Finset.univ : Finset (Fin 6)).card := by
      rw [h1, Finset.card_univ, Fintype.card_fin]
    intro x y hxy
    exact Finset.card_image_iff.1 h2 (Finset.mem_coe.2 (Finset.mem_univ x))
      (Finset.mem_coe.2 (Finset.mem_univ y)) hxy
  have hmvf : ∀ k ∈ movers, ∃ κ : ℝ, 0 < κ ∧ f k - c = κ • (r.posAt start k - c) := by
    intro k hk
    by_cases hki : k = i
    · rw [hki, hfi]
      obtain ⟨τ, hτ, hx'⟩ := hray
      refine ⟨τ, lt_of_le_of_ne hτ ?_, ?_⟩
      · rintro rfl
        apply hx'c
        rw [hx', zero_smul, add_zero]
      · rw [hx', add_sub_cancel_left]
    · rw [hfk k hki]
      obtain ⟨κ, hκ, he⟩ := pcrit_ray hP hP.1 le_rfl hk
      rw [← hc] at he
      exact ⟨κ, hκ, he⟩
  have hstf : ∀ k ∉ movers, f k = r.posAt start k := fun k hk => by
    rw [hfk k (fun h => hk (by rw [h]; exact hi)), hstt k hk]
  have hsd : Finset.univ.image f \ (cfgAt r start \ movers.image (r.posAt start)) =
      movers.image f := srl_sd hfinj hI0 hstf
  obtain ⟨qa, qb, hTd, hqac, hqbc, hqar, hqbr, hqal⟩ := hfam _ hT
  rw [hsd] at hTd
  have hqaM : qa ∈ movers.image f := by rw [hTd]; simp
  have hqbM : qb ∈ movers.image f := by rw [hTd]; simp
  obtain ⟨X, hX, hXq⟩ := Finset.mem_image.1 hqaM
  obtain ⟨Y, hY, hYq⟩ := Finset.mem_image.1 hqbM
  have hmc : movers.card = 2 := by
    rw [← Finset.card_image_of_injective movers hI0, hM2, Finset.card_pair hab]
  have hXY : X ≠ Y := by
    intro hxy
    subst hxy
    have h' : (movers.image f).card = 1 := by
      rw [hTd, ← hXq, ← hYq]; simp
    rw [Finset.card_image_of_injective _ hfinj, hmc] at h'
    norm_num at h'
  have hmov : ∀ k ∈ movers, k = X ∨ k = Y := by
    intro k hk
    have h' : f k ∈ ({qa, qb} : Finset P) := by
      rw [← hTd]; exact Finset.mem_image_of_mem _ hk
    rcases Finset.mem_insert.1 h' with h | h
    · exact Or.inl (hfinj (h.trans hXq.symm))
    · exact Or.inr (hfinj ((Finset.mem_singleton.1 h).trans hYq.symm))
  have hiXY : (j = X ∧ i = Y) ∨ (j = Y ∧ i = X) := by
    rcases hmov j hj with h1 | h1 <;> rcases hmov i hi with h2 | h2
    · exact absurd (h2.trans h1.symm) hij
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h2.trans h1.symm) hij
  have hvb : dist qb c ∈ Set.Icc L (H / lam) := by
    rw [← hlevb]
    refine ⟨_, hT, qb, ?_, ?_, ?_, ?_⟩
    · rw [hsd, hTd]; simp
    · rw [← hc]; exact hqbc
    · rw [← hc]; exact hqbr
    · rw [← hc]
  have hua : dist qa c ∈ Set.Icc (lam * L) H := by
    rw [← hleva]
    refine ⟨_, hT, qa, ?_, ?_, ?_, ?_⟩
    · rw [hsd, hTd]; simp
    · rw [← hc]; exact hqac
    · rw [← hc]; exact hqar
    · rw [← hc]
  have hHl : H / lam ≤ H := div_le_self hHpos.le hlam1
  have hflev : ∀ k ∈ movers, L ≤ dist (f k) c ∧ dist (f k) c ≤ H := by
    intro k hk
    rcases hmov k hk with rfl | rfl
    · rw [hXq]; exact ⟨by nlinarith [hua.1], hua.2⟩
    · rw [hYq]; exact ⟨hvb.1, hvb.2.trans hHl⟩
  have hx'L : L ≤ dist x' c := by rw [← hfi]; exact (hflev i hi).1
  have hx'H : dist x' c ≤ H := by rw [← hfi]; exact (hflev i hi).2
  have hjf : f j = r.posAt (t0 + 1) j := hfk j hji
  -- the rays of the two movers
  have hrX : ∀ w, start ≤ w → w ≤ t0 + 1 → ∀ p, OnRay c a p → p ≠ c →
      ∃ κ : ℝ, 0 < κ ∧ p - c = κ • (r.posAt w X - c) := by
    intro w h1 h2 p hp hpc
    obtain ⟨κ1, hκ1, hκ1e⟩ := hmvf X hX
    obtain ⟨κ2, hκ2, hκ2e⟩ := pcrit_ray hP h1 h2 hX
    rw [hXq] at hκ1e
    rw [← hc] at hκ2e
    exact scc_ray hκ1 hκ2 hp hqar hqac hpc hκ1e hκ2e
  have hrY : ∀ w, start ≤ w → w ≤ t0 + 1 → ∀ p, OnRay c b p → p ≠ c →
      ∃ κ : ℝ, 0 < κ ∧ p - c = κ • (r.posAt w Y - c) := by
    intro w h1 h2 p hp hpc
    obtain ⟨κ1, hκ1, hκ1e⟩ := hmvf Y hY
    obtain ⟨κ2, hκ2, hκ2e⟩ := pcrit_ray hP h1 h2 hY
    rw [hYq] at hκ1e
    rw [← hc] at hκ2e
    exact scc_ray hκ1 hκ2 hp hqbr hqbc hpc hκ1e hκ2e
  -- λ = 1: moving one mover to the level of the other gives a companion completion
  have hCOMP : lam = 1 → ∀ w, start ≤ w → w ≤ t0 + 1 → ∀ Z W : Fin 6,
      (Z = X ∧ W = Y ∨ Z = Y ∧ W = X) → ∀ ℓ, L ≤ ℓ → ℓ ≤ H → dist (r.posAt w W) c = ℓ →
      Finset.univ.image (Function.update (r.posAt w) Z (icvRay c (r.posAt w Z) ℓ)) ∈
        sixCompanion (cfgAt r start) (movers.image (r.posAt start)) := by
    intro hl1 w h1 h2 Z W hZW ℓ hℓ1 hℓ2 hWℓ
    obtain ⟨-, -, -, -, -, hnc⟩ := hWf w h1 h2
    obtain ⟨-, -, -, -, hstw⟩ := hP.2 w h1 h2
    have hℓb : ℓ ∈ sixLevels (cfgAt r start) (movers.image (r.posAt start)) b := by
      rw [hlevb, hl1, div_one]; exact ⟨hℓ1, hℓ2⟩
    obtain ⟨T0, hT0c, p, hp, -, -, hpl⟩ := hℓb
    rw [← hc] at hpl
    obtain ⟨qa0, qb0, hT0d, hqa0c, hqb0c, hqa0r, hqb0r, hqa0l⟩ := hfam T0 hT0c
    rw [hl1, one_mul] at hqa0l
    have hpq : dist qa0 c = ℓ ∧ dist qb0 c = ℓ := by
      rw [hT0d] at hp
      rcases Finset.mem_insert.1 hp with h | h
      · rw [h] at hpl
        exact ⟨hpl.symm, hqa0l.symm.trans hpl.symm⟩
      · rw [Finset.mem_singleton] at h
        rw [h] at hpl
        exact ⟨hqa0l.trans hpl.symm, hpl.symm⟩
    obtain ⟨κa, hκa, hκae⟩ := hrX w h1 h2 qa0 hqa0r hqa0c
    obtain ⟨κb, hκb, hκbe⟩ := hrY w h1 h2 qb0 hqb0r hqb0c
    have hqa0e : qa0 = icvRay c (r.posAt w X) ℓ := scc_level hκa hκae hpq.1
    have hqb0e : qb0 = icvRay c (r.posAt w Y) ℓ := scc_level hκb hκbe hpq.2
    have hZm : Z ∈ movers := by rcases hZW with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
    have hfk' : ∀ k, k = X ∨ k = Y →
        Function.update (r.posAt w) Z (icvRay c (r.posAt w Z) ℓ) k = icvRay c (r.posAt w k) ℓ := by
      intro k hk
      rw [Function.update_apply]
      split_ifs with hkZ
      · rw [hkZ]
      · have hkW : k = W := by
          rcases hZW with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rcases hk with h3 | h3
          · exact absurd (h3.trans h1'.symm) hkZ
          · exact h3.trans h2'.symm
          · exact h3.trans h2'.symm
          · exact absurd (h3.trans h1'.symm) hkZ
        rw [hkW, ← hWℓ, icv_ray_self (hnc _ (hmemc w W))]
    have hsub : cfgAt r start \ movers.image (r.posAt start) ⊆ T0 := by
      obtain ⟨-, g, -, hT0g, hfix, -⟩ := hT0c.1
      intro y hy
      rw [hT0g]
      rw [Finset.mem_sdiff] at hy
      rw [← hfix y hy.1 hy.2]
      exact Finset.mem_image_of_mem _ hy.1
    have hqa0T : qa0 ∈ T0 \ (cfgAt r start \ movers.image (r.posAt start)) := by
      rw [hT0d]; exact Finset.mem_insert_self _ _
    have hqb0T : qb0 ∈ T0 \ (cfgAt r start \ movers.image (r.posAt start)) := by
      rw [hT0d]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    convert hT0c using 1
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k ∈ movers
      · rcases hmov k hk with h | h
        · rw [hfk' k (Or.inl h), h, ← hqa0e]; exact (Finset.mem_sdiff.1 hqa0T).1
        · rw [hfk' k (Or.inr h), h, ← hqb0e]; exact (Finset.mem_sdiff.1 hqb0T).1
      · have hkZ : k ≠ Z := fun h => hk (by rw [h]; exact hZm)
        rw [Function.update_apply, ite_eq_right hkZ, hstw k hk]
        refine hsub (Finset.mem_sdiff.2 ⟨hmemc start k, fun h => hk ?_⟩)
        obtain ⟨m, hm, hmk⟩ := Finset.mem_image.1 h
        rw [← hI0 hmk]; exact hm
    · intro hy
      by_cases hy' : y ∈ cfgAt r start \ movers.image (r.posAt start)
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hy').1
        have hk : k ∉ movers := fun hk =>
          (Finset.mem_sdiff.1 hy').2 (Finset.mem_image_of_mem _ hk)
        refine ⟨k, ?_⟩
        rw [Function.update_apply, ite_eq_right (fun h => hk (by rw [h]; exact hZm)), hstw k hk]
      · have h' : y ∈ T0 \ (cfgAt r start \ movers.image (r.posAt start)) :=
          Finset.mem_sdiff.2 ⟨hy, hy'⟩
        rw [hT0d] at h'
        rcases Finset.mem_insert.1 h' with h | h
        · exact ⟨X, by rw [hfk' X (Or.inl rfl), ← hqa0e, h]⟩
        · rw [Finset.mem_singleton] at h
          exact ⟨Y, by rw [hfk' Y (Or.inr rfl), ← hqb0e, h]⟩
  -- λ = 1: the two movers never stand at one level of the continuum inside the prefix
  have hEQ : lam = 1 → ∀ w, start ≤ w → w ≤ t0 + 1 → ∀ Z W : Fin 6,
      (Z = X ∧ W = Y ∨ Z = Y ∧ W = X) → dist (r.posAt w Z) c = dist (r.posAt w W) c →
      L ≤ dist (r.posAt w W) c → dist (r.posAt w W) c ≤ H → False := by
    intro hl1 w h1 h2 Z W hZW heq hl hh
    obtain ⟨hjob, -, -, -, -, hnc⟩ := hWf w h1 h2
    have h' := hCOMP hl1 w h1 h2 Z W hZW _ hl hh rfl
    rw [← heq, icv_ray_self (hnc _ (hmemc w Z)), Function.update_eq_self] at h'
    exact scc_not_pre hjob h'.1.1
  -- λ = 1: the two moved points of `f` are at one level
  have hjlev : lam = 1 → dist (r.posAt (t0 + 1) j) c = dist x' c := by
    intro hl1'
    rw [← hjf, ← hfi]
    rcases hiXY with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [h1', h2', hXq, hYq, hqal, hl1', one_mul]
    · rw [h1', h2', hXq, hYq, hqal, hl1', one_mul]
  -- the laggard completion: moving `j` to the level of `i` (λ = 1)
  have hLAG : lam = 1 → ∀ w, start ≤ w → w ≤ t0 + 1 →
      ∀ D ∈ cautiousDest (cfgAt r w) (movers.image (r.posAt w)) (Cr (cfgAt r w)) dir
        (r.posAt w j), D ≠ r.posAt w j →
      L ≤ dist (r.posAt w i) c → dist (r.posAt w i) c ≤ H →
      (if dir then dist (r.posAt w j) c < dist (r.posAt w i) c
        else dist (r.posAt w i) c < dist (r.posAt w j) c) →
      icvRay c (r.posAt w j) (dist (r.posAt w i) c) ∈ pathCritical (cfgAt r w) (Cr (cfgAt r w))
        (icvRay c (r.posAt w j) (if dir then R else R / 3)) (r.posAt w j) := by
    intro hl1' w h1 h2 D hD hDx hWL hWH hlt
    obtain ⟨-, hcw, -, -, -, hnc⟩ := hWf w h1 h2
    have hxc : r.posAt w j ≠ c := hnc _ (hmemc w j)
    have hext := ((icv_dest_segment_spec hD).2 hDx).2
    rw [hcw] at hext
    obtain ⟨g2, hg2⟩ : ∃ g2, g2 = Function.update (r.posAt w) j
        (icvRay c (r.posAt w j) (dist (r.posAt w i) c)) := ⟨_, rfl⟩
    have hT1 := hCOMP hl1' w h1 h2 j i hiXY _ hWL hWH rfl
    rw [← hg2] at hT1
    have hlag : Finset.univ.image g2 ∈ sixLaggard (cfgAt r w) (movers.image (r.posAt w)) dir := by
      refine ⟨?_, pcritRe (r.posAt w) g2, ?_, ?_, ?_⟩
      · have hT2 := hT1
        rw [← (hpre w h1 h2).1] at hT2
        exact hT2.1
      · unfold cfgAt
        rw [Finset.image_image]
        exact Finset.image_congr (fun k _ => (pcritRe_apply (hI w h2) _ k).symm)
      · intro x hx hxM'
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
        have hk : k ∉ movers := fun h => hxM' (Finset.mem_image_of_mem _ h)
        rw [pcritRe_apply (hI w h2), hg2, Function.update_apply,
          ite_eq_right (fun h => hk (by rw [h]; exact hj))]
      · intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
        rw [pcritRe_apply (hI w h2), hcw]
        by_cases hkZ : k = j
        · rw [hkZ, hg2, Function.update_apply, ite_eq_left rfl]
          refine ⟨⟨_, div_nonneg dist_nonneg dist_nonneg, rfl⟩, fun _ => ?_⟩
          rw [icv_ray_dist_c hxc dist_nonneg]
          split_ifs at hlt hext ⊢ with hd
          · exact ⟨hext, hlt, r.posAt w i, Finset.mem_image_of_mem _ hi, le_rfl⟩
          · exact ⟨hext, hlt, r.posAt w i, Finset.mem_image_of_mem _ hi, le_rfl⟩
        · rw [hg2, Function.update_apply, ite_eq_right hkZ]
          exact ⟨⟨1, zero_le_one, by rw [one_smul, add_sub_cancel]⟩, fun h => absurd rfl h⟩
    have hZ'T : icvRay c (r.posAt w j) (dist (r.posAt w i) c) ∈ Finset.univ.image g2 :=
      Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [hg2, Function.update_apply, ite_eq_left rfl]⟩
    exact scc_pc_C hcw dist_nonneg (hlagC w h1 h2 _ hlag _ hZ'T)
  have hmono := fun k (hk : k ∈ movers) τ τ' (a1 : start ≤ τ) (a2 : τ ≤ τ') (a3 : τ' ≤ t0 + 1) =>
    sixRun_mono (by norm_num) hG r hF hP0 hI hk a1 a2 a3
  cases dir
  · -- `dir = false`: Move Walkers to SEC/3, the levels decrease
    rw [ite_eq_right Bool.false_ne_true] at hlev
    have hmon : ∀ k ∈ movers, ∀ τ τ', start ≤ τ → τ ≤ τ' → τ' ≤ t0 + 1 →
        dist (r.posAt τ' k) c ≤ dist (r.posAt τ k) c := fun k hk τ τ' a1 a2 a3 => by
      have := hmono k hk τ τ' a1 a2 a3
      rw [ite_eq_right Bool.false_ne_true, ← hc] at this
      exact this
    have hext : ∀ w, start ≤ w → w ≤ t0 + 1 → ∀ Z, ∀ D ∈ cautiousDest (cfgAt r w)
        (movers.image (r.posAt w)) (Cr (cfgAt r w)) false (r.posAt w Z), D ≠ r.posAt w Z →
        ∀ k ∈ movers, dist (r.posAt w k) c ≤ dist (r.posAt w Z) c := by
      intro w h1 h2 Z D hD hDx k hk
      obtain ⟨-, hfar⟩ := (icv_dest_segment_spec hD).2 hDx
      rw [ite_eq_right Bool.false_ne_true] at hfar
      have h' := hfar _ (Finset.mem_image_of_mem _ hk)
      rwa [(hWf w h1 h2).2.1] at h'
    have hfin : ∀ w, start ≤ w → w ≤ t0 + 1 → ∀ Z, ∀ D ∈ cautiousDest (cfgAt r w)
        (movers.image (r.posAt w)) (Cr (cfgAt r w)) false (r.posAt w Z), D ≠ r.posAt w Z →
        ∀ lq, lq < dist (r.posAt w Z) c → R / 3 ≤ lq →
        icvRay c (r.posAt w Z) lq ∈ pathCritical (cfgAt r w) (Cr (cfgAt r w))
          (icvRay c (r.posAt w Z) (R / 3)) (r.posAt w Z) → lq ≤ dist D c := by
      intro w h1 h2 Z D hD hDx lq ha hb hm
      obtain ⟨-, hcw, hRw, -, -, hnc⟩ := hWf w h1 h2
      have h' := scc_cb (R' := R / 3) (s := -1) hcw hRw (by simp) (by simp) hRpos
        (hnc _ (hmemc w Z)) hD hDx hm (by linarith) (by linarith) (by linarith)
      linarith
    have hit : ∀ w, start ≤ w → w ≤ t0 + 1 → dist x' c < dist (r.posAt w i) c := fun w h1 h2 =>
      hlev.2.trans_le (hmon i hi w (t0 + 1) h1 h2 le_rfl)
    rcases eq_or_lt_of_le hlam1 with hl1 | hl1
    · -- `λ = 1`
      have hl1' : lam = 1 := hl1.symm
      have hstepD : ∀ w, start ≤ w → w ≤ t0 + 1 →
          ∀ D ∈ cautiousDest (cfgAt r w) (movers.image (r.posAt w)) (Cr (cfgAt r w)) false
            (r.posAt w j), D ≠ r.posAt w j → min H (dist (r.posAt w i) c) ≤ dist D c := by
        intro w h1 h2 D hD hDx
        obtain ⟨hjob, hcw, hRw, -, -, hnc⟩ := hWf w h1 h2
        have hxM : r.posAt w j ∈ movers.image (r.posAt w) := Finset.mem_image_of_mem _ hj
        have hhigh := hext w h1 h2 j D hD hDx i hi
        have hWL : L ≤ dist (r.posAt w i) c := hx'L.trans (hit w h1 h2).le
        by_cases huH : H < dist (r.posAt w j) c
        · have h' := hfin w h1 h2 j D hD hDx H huH hHwin.1 (scc_pc_C hcw hHpos.le
            (hchC w h1 h2 _ hxM H (hchl w h1 h2 H (Or.inr ⟨0, by simp⟩) hHwin.1 hHwin.2)))
          exact (min_le_left _ _).trans h'
        · push Not at huH
          rcases lt_or_eq_of_le hhigh with hlt | heq
          · have hpc := hLAG hl1' w h1 h2 D hD hDx hWL (hhigh.trans huH)
              (by rw [ite_eq_right Bool.false_ne_true]; exact hlt)
            rw [ite_eq_right Bool.false_ne_true] at hpc
            have h' := hfin w h1 h2 j D hD hDx _ hlt (hLwin.1.trans hWL) hpc
            exact (min_le_right _ _).trans h'
          · exact (hEQ hl1' w h1 h2 j i hiXY heq.symm hWL (heq.le.trans huH)).elim
      have J := scc_run hG r hF hP0 hc.symm hj (fun x y => min H y ≤ x) (sg := -1) (by simp)
        (fun x x' y (h : min H y ≤ x) (h' : -1 * x' ≤ -1 * x) =>
          (show min H y ≤ x' by linarith))
        (fun x y y' (h : min H y ≤ x) (h' : -1 * y ≤ -1 * y') =>
          (show min H y' ≤ x from le_trans (min_le_min_left H (by linarith)) h))
        (fun τ a1 a2 => by have := hmon i hi τ (τ + 1) a1 (by omega) (by omega); linarith)
        (fun w a1 a2 => hstepD w a1 (by omega)) le_rfl (t0 - start) (by omega)
      rw [show start + (t0 - start) = t0 by omega] at J
      rcases J with J | J
      · exact Or.inl J
      · right; right
        have J' : min H (dist (r.posAt t0 i) c) ≤ dist (r.posAt (t0 + 1) j) c := J
        have hjH : dist (r.posAt (t0 + 1) j) c ≤ H := by rw [← hjf]; exact (hflev j hj).2
        rcases min_le_iff.1 J' with h | h
        · exact le_antisymm hjH h
        · exfalso
          have h3 := hit t0 hst0 (by omega)
          have h4 := hmon i hi t0 (t0 + 1) hst0 (by omega) le_rfl
          rw [hjlev hl1'] at h
          linarith
    · -- `λ > 1`
      have hLl : L < lam * L := by nlinarith
      have hXY' : j = Y ∧ i = X := by
        rcases hiXY with ⟨h1', h2'⟩ | h
        · exfalso
          have e1 : dist (r.posAt (t0 + 1) j) c = lam * dist x' c := by
            rw [← hjf, ← hfi, h1', h2', hXq, hqal, hYq]
          have hp : 0 < dist x' c := dist_pos.2 hx'c
          have := mul_lt_mul_of_pos_right hl1 hp
          rw [one_mul] at this
          linarith [hlev.1]
        · exact h
      obtain ⟨hjY, hiX⟩ := hXY'
      rw [← hjY] at hYq
      rw [← hiX] at hXq
      have hstepB : ∀ w, start ≤ w → w ≤ t0 + 1 → ∀ D ∈ cautiousDest (cfgAt r w)
          (movers.image (r.posAt w)) (Cr (cfgAt r w)) false (r.posAt w j), D ≠ r.posAt w j →
          min H (dist (r.posAt w i) c) / lam < dist D c := by
        intro w h1 h2 D hD hDx
        obtain ⟨hjob, hcw, hRw, -, -, hnc⟩ := hWf w h1 h2
        have hxM : r.posAt w j ∈ movers.image (r.posAt w) := Finset.mem_image_of_mem _ hj
        have hxc : r.posAt w j ≠ c := hnc _ (hmemc w j)
        have hhigh := hext w h1 h2 j D hD hDx i hi
        have huu : dist qa c ≤ dist (r.posAt w i) c := by
          rw [← hXq, hfi]; exact (hit w h1 h2).le
        have hmin : min H (dist (r.posAt w i) c) / lam ≤ dist (r.posAt w j) c / lam :=
          (div_le_div_iff_of_pos_right hlpos).2 ((min_le_right _ _).trans hhigh)
        have chainP : ∀ l, ((∃ i : ℕ, l = L * lam ^ i) ∨ (∃ i : ℕ, l = H / lam ^ i)) →
            R / 3 ≤ l → l ≤ R → icvRay c (r.posAt w j) l ∈ Cr (cfgAt r w) :=
          fun l hl a1 a2 => hchC w h1 h2 _ hxM l (hchl w h1 h2 l hl a1 a2)
        have hvL : L < dist (r.posAt w j) c := by linarith [hua.1]
        by_cases hvH : H < dist (r.posAt w j) c
        · have h' := hfin w h1 h2 j D hD hDx H hvH hHwin.1 (scc_pc_C hcw hHpos.le
            (chainP H (Or.inr ⟨0, by simp⟩) hHwin.1 hHwin.2))
          have h'' : min H (dist (r.posAt w i) c) / lam < H :=
            lt_of_le_of_lt ((div_le_div_iff_of_pos_right hlpos).2 (min_le_left _ _))
              (div_lt_self hHpos hl1)
          linarith
        · push Not at hvH
          have hvpos : 0 < dist (r.posAt w j) c := by linarith
          obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hvpos).2 hvH) hl1
          have hpk : 0 < lam ^ k := pow_pos hlpos k
          have hA : dist (r.posAt w j) c ≤ H / lam ^ k := by
            rw [le_div_iff₀ hpk, mul_comm]; exact (le_div_iff₀ hvpos).1 hk1
          have hB : H / lam ^ (k + 1) < dist (r.posAt w j) c := by
            rw [div_lt_iff₀ (pow_pos hlpos _), mul_comm]; exact (div_lt_iff₀ hvpos).1 hk2
          have hmk : H / lam ^ (k + 1) = H / lam ^ k / lam := by rw [pow_succ, div_div]
          have hm0 : 0 ≤ H / lam ^ (k + 1) := div_nonneg hHpos.le (pow_pos hlpos _).le
          have hmH : H / lam ^ (k + 1) ≤ H := div_le_self hHpos.le (one_le_pow₀ hlam1)
          have hvm : dist (r.posAt w j) c / lam ≤ H / lam ^ (k + 1) := by
            rw [hmk]; exact (div_le_div_iff_of_pos_right hlpos).2 hA
          by_cases hmR : R / 3 ≤ H / lam ^ (k + 1)
          · rcases lt_or_eq_of_le hA with hA' | hA'
            · have h' := hfin w h1 h2 j D hD hDx _ hB hmR (scc_pc_C hcw hm0
                (chainP _ (Or.inr ⟨k + 1, rfl⟩) hmR (hmH.trans hHwin.2)))
              have h'' : dist (r.posAt w j) c / lam < H / lam ^ (k + 1) := by
                rw [hmk]; exact (div_lt_div_iff_of_pos_right hlpos).2 hA'
              linarith
            · have h' := hfin w h1 h2 j D hD hDx ((dist (r.posAt w j) c + H / lam ^ (k + 1)) / 2)
                (by linarith) (by linarith) (scc_pc_mid hcw hxc dist_nonneg hm0
                  (chainP _ (Or.inr ⟨k, hA'⟩) (hmR.trans hB.le) (hvH.trans hHwin.2))
                  (chainP _ (Or.inr ⟨k + 1, rfl⟩) hmR (hmH.trans hHwin.2)))
              linarith
          · push Not at hmR
            have h' := hfin w h1 h2 j D hD hDx (R / 3) (by linarith [hLwin.1]) le_rfl
              (scc_pc_E hcw (by linarith))
            linarith
      have J := scc_run hG r hF hP0 hc.symm hj (fun x y => min H y / lam < x) (sg := -1) (by simp)
        (fun x x' y (h : min H y / lam < x) (h' : -1 * x' ≤ -1 * x) =>
          (show min H y / lam < x' by linarith))
        (fun x y y' (h : min H y / lam < x) (h' : -1 * y ≤ -1 * y') =>
          (show min H y' / lam < x from lt_of_le_of_lt
            ((div_le_div_iff_of_pos_right hlpos).2 (min_le_min_left H (by linarith))) h))
        (fun τ a1 a2 => by have := hmon i hi τ (τ + 1) a1 (by omega) (by omega); linarith)
        (fun w a1 a2 => hstepB w a1 (by omega)) le_rfl (t0 - start) (by omega)
      rw [show start + (t0 - start) = t0 by omega] at J
      rcases J with J | J
      · exact Or.inl J
      · exfalso
        have J' : min H (dist (r.posAt t0 i) c) / lam < dist (r.posAt (t0 + 1) j) c := J
        have hXt : dist qa c ≤ dist (r.posAt t0 i) c := by
          rw [← hXq, hfi]; exact (hit t0 hst0 (by omega)).le
        have hmn : dist qa c ≤ min H (dist (r.posAt t0 i) c) := le_min hua.2 hXt
        have h' := (div_le_div_iff_of_pos_right hlpos).2 hmn
        rw [← hjf, hYq] at J'
        rw [hqal, mul_div_cancel_left₀ _ hlpos.ne'] at h'
        linarith
  · -- `dir = true`: Move All to SEC, the levels increase
    rw [ite_eq_left rfl] at hlev
    have hmon : ∀ k ∈ movers, ∀ τ τ', start ≤ τ → τ ≤ τ' → τ' ≤ t0 + 1 →
        dist (r.posAt τ k) c ≤ dist (r.posAt τ' k) c := fun k hk τ τ' a1 a2 a3 => by
      have := hmono k hk τ τ' a1 a2 a3
      rw [ite_eq_left rfl, ← hc] at this
      exact this
    have hext : ∀ w, start ≤ w → w ≤ t0 + 1 → ∀ Z, ∀ D ∈ cautiousDest (cfgAt r w)
        (movers.image (r.posAt w)) (Cr (cfgAt r w)) true (r.posAt w Z), D ≠ r.posAt w Z →
        ∀ k ∈ movers, dist (r.posAt w Z) c ≤ dist (r.posAt w k) c := by
      intro w h1 h2 Z D hD hDx k hk
      obtain ⟨-, hfar⟩ := (icv_dest_segment_spec hD).2 hDx
      rw [ite_eq_left rfl] at hfar
      have h' := hfar _ (Finset.mem_image_of_mem _ hk)
      rwa [(hWf w h1 h2).2.1] at h'
    have hfin : ∀ w, start ≤ w → w ≤ t0 + 1 → ∀ Z, ∀ D ∈ cautiousDest (cfgAt r w)
        (movers.image (r.posAt w)) (Cr (cfgAt r w)) true (r.posAt w Z), D ≠ r.posAt w Z →
        ∀ lq, dist (r.posAt w Z) c < lq → lq ≤ R →
        icvRay c (r.posAt w Z) lq ∈ pathCritical (cfgAt r w) (Cr (cfgAt r w))
          (icvRay c (r.posAt w Z) R) (r.posAt w Z) → dist D c ≤ lq := by
      intro w h1 h2 Z D hD hDx lq ha hb hm
      obtain ⟨-, hcw, hRw, -, -, hnc⟩ := hWf w h1 h2
      have h' := scc_cb (R' := R) (s := 1) hcw hRw (by simp) (by simp) hRpos
        (hnc _ (hmemc w Z)) hD hDx hm
        (by linarith [dist_nonneg (x := r.posAt w Z) (y := c)]) (by linarith) (by linarith)
      linarith
    have hit : ∀ w, start ≤ w → w ≤ t0 + 1 → dist (r.posAt w i) c < dist x' c := fun w h1 h2 =>
      (hmon i hi w (t0 + 1) h1 h2 le_rfl).trans_lt hlev.1
    rcases eq_or_lt_of_le hlam1 with hl1 | hl1
    · -- `λ = 1`
      have hl1' : lam = 1 := hl1.symm
      have hstepC : ∀ w, start ≤ w → w ≤ t0 + 1 →
          ∀ D ∈ cautiousDest (cfgAt r w) (movers.image (r.posAt w)) (Cr (cfgAt r w)) true
            (r.posAt w j), D ≠ r.posAt w j → dist D c ≤ max L (dist (r.posAt w i) c) := by
        intro w h1 h2 D hD hDx
        obtain ⟨hjob, hcw, hRw, -, -, hnc⟩ := hWf w h1 h2
        have hxM : r.posAt w j ∈ movers.image (r.posAt w) := Finset.mem_image_of_mem _ hj
        have hlow := hext w h1 h2 j D hD hDx i hi
        have hWH : dist (r.posAt w i) c ≤ H := (hit w h1 h2).le.trans hx'H
        by_cases huL : dist (r.posAt w j) c < L
        · have h' := hfin w h1 h2 j D hD hDx L huL hLwin.2 (scc_pc_C hcw hL0.le
            (hchC w h1 h2 _ hxM L (hchl w h1 h2 L (Or.inl ⟨0, by simp⟩) hLwin.1 hLwin.2)))
          exact h'.trans (le_max_left _ _)
        · push Not at huL
          rcases lt_or_eq_of_le hlow with hlt | heq
          · have hpc := hLAG hl1' w h1 h2 D hD hDx (huL.trans hlow) hWH
              (by rw [ite_eq_left rfl]; exact hlt)
            rw [ite_eq_left rfl] at hpc
            have h' := hfin w h1 h2 j D hD hDx _ hlt (hWH.trans hHwin.2) hpc
            exact h'.trans (le_max_right _ _)
          · exact (hEQ hl1' w h1 h2 j i hiXY heq (huL.trans heq.le) hWH).elim
      have J := scc_run hG r hF hP0 hc.symm hj (fun x y => x ≤ max L y) (sg := 1) (by simp)
        (fun x x' y (h : x ≤ max L y) (h' : 1 * x' ≤ 1 * x) =>
          (show x' ≤ max L y by linarith))
        (fun x y y' (h : x ≤ max L y) (h' : 1 * y ≤ 1 * y') =>
          (show x ≤ max L y' from le_trans h (max_le_max le_rfl (by linarith))))
        (fun τ a1 a2 => by have := hmon i hi τ (τ + 1) a1 (by omega) (by omega); linarith)
        (fun w a1 a2 => hstepC w a1 (by omega)) le_rfl (t0 - start) (by omega)
      rw [show start + (t0 - start) = t0 by omega] at J
      rcases J with J | J
      · exact Or.inl J
      · right; left
        have J' : dist (r.posAt (t0 + 1) j) c ≤ max L (dist (r.posAt t0 i) c) := J
        have hjL : L ≤ dist (r.posAt (t0 + 1) j) c := by rw [← hjf]; exact (hflev j hj).1
        rcases le_max_iff.1 J' with h | h
        · exact le_antisymm h hjL
        · exfalso
          have h3 := hit t0 hst0 (by omega)
          rw [hjlev hl1'] at h
          linarith
    · -- `λ > 1`
      have hLl : L < lam * L := by nlinarith
      have hXY' : j = X ∧ i = Y := by
        rcases hiXY with h | ⟨h1', h2'⟩
        · exact h
        · exfalso
          have e1 : dist x' c = lam * dist (r.posAt (t0 + 1) j) c := by
            rw [← hjf, ← hfi, h1', h2', hXq, hqal, hYq]
          have hp : 0 < dist (r.posAt (t0 + 1) j) c := dist_pos.2 (hnct j)
          have := mul_lt_mul_of_pos_right hl1 hp
          rw [one_mul] at this
          linarith [hlev.2]
      obtain ⟨hjX, hiY⟩ := hXY'
      rw [← hjX] at hXq
      rw [← hiY] at hYq
      have hstepA : ∀ w, start ≤ w → w ≤ t0 + 1 → ∀ D ∈ cautiousDest (cfgAt r w)
          (movers.image (r.posAt w)) (Cr (cfgAt r w)) true (r.posAt w j), D ≠ r.posAt w j →
          dist D c < lam * max L (dist (r.posAt w i) c) := by
        intro w h1 h2 D hD hDx
        obtain ⟨hjob, hcw, hRw, -, -, hnc⟩ := hWf w h1 h2
        have hxM : r.posAt w j ∈ movers.image (r.posAt w) := Finset.mem_image_of_mem _ hj
        have hxc : r.posAt w j ≠ c := hnc _ (hmemc w j)
        have hlow := hext w h1 h2 j D hD hDx i hi
        have hvv : dist (r.posAt w i) c ≤ dist qb c := by
          rw [← hYq, hfi]; exact (hit w h1 h2).le
        have chainP : ∀ l, ((∃ i : ℕ, l = L * lam ^ i) ∨ (∃ i : ℕ, l = H / lam ^ i)) →
            R / 3 ≤ l → l ≤ R → icvRay c (r.posAt w j) l ∈ Cr (cfgAt r w) :=
          fun l hl a1 a2 => hchC w h1 h2 _ hxM l (hchl w h1 h2 l hl a1 a2)
        have hmaxv : lam * dist (r.posAt w i) c ≤ lam * max L (dist (r.posAt w i) c) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hlpos.le
        have hmaxL : lam * L ≤ lam * max L (dist (r.posAt w i) c) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hlpos.le
        have hluv : lam * dist (r.posAt w j) c ≤ lam * dist (r.posAt w i) c :=
          mul_le_mul_of_nonneg_left hlow hlpos.le
        by_cases huL : dist (r.posAt w j) c < L
        · have h' := hfin w h1 h2 j D hD hDx L huL hLwin.2 (scc_pc_C hcw hL0.le
            (chainP L (Or.inl ⟨0, by simp⟩) hLwin.1 hLwin.2))
          linarith
        · push Not at huL
          obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hL0).2 huL) hl1
          have hk1' : lam ^ k * L ≤ dist (r.posAt w j) c := (le_div_iff₀ hL0).1 hk1
          have hk2' : dist (r.posAt w j) c < lam ^ (k + 1) * L := (div_lt_iff₀ hL0).1 hk2
          have hm : lam ^ (k + 1) * L = lam * (lam ^ k * L) := by ring
          have hm0 : 0 ≤ lam ^ (k + 1) * L := (mul_pos (pow_pos hlpos _) hL0).le
          have hmL : L ≤ lam ^ (k + 1) * L := le_mul_of_one_le_left hL0.le (one_le_pow₀ hlam1)
          have hlu : lam * (lam ^ k * L) ≤ lam * dist (r.posAt w j) c :=
            mul_le_mul_of_nonneg_left hk1' hlpos.le
          by_cases hmR : lam ^ (k + 1) * L ≤ R
          · rcases lt_or_eq_of_le hk1' with hk1'' | hk1''
            · have h' := hfin w h1 h2 j D hD hDx _ hk2' hmR (scc_pc_C hcw hm0
                (chainP _ (Or.inl ⟨k + 1, by ring⟩) (hLwin.1.trans hmL) hmR))
              have h'' : lam * (lam ^ k * L) < lam * dist (r.posAt w j) c :=
                mul_lt_mul_of_pos_left hk1'' hlpos
              linarith
            · have h' := hfin w h1 h2 j D hD hDx ((dist (r.posAt w j) c + lam ^ (k + 1) * L) / 2)
                (by linarith) (by linarith) (scc_pc_mid hcw hxc dist_nonneg hm0
                  (chainP _ (Or.inl ⟨k, by rw [← hk1'']; ring⟩) (by linarith [hLwin.1])
                    (by linarith))
                  (chainP _ (Or.inl ⟨k + 1, by ring⟩) (hLwin.1.trans hmL) hmR))
              linarith
          · push Not at hmR
            have huR : dist (r.posAt w j) c < R := by
              have := div_lt_self hHpos hl1
              linarith [hvb.2, hHwin.2]
            have h' := hfin w h1 h2 j D hD hDx R huR le_rfl (scc_pc_E hcw hRpos.le)
            linarith
      have J := scc_run hG r hF hP0 hc.symm hj (fun x y => x < lam * max L y) (sg := 1) (by simp)
        (fun x x' y (h : x < lam * max L y) (h' : 1 * x' ≤ 1 * x) =>
          (show x' < lam * max L y by linarith))
        (fun x y y' (h : x < lam * max L y) (h' : 1 * y ≤ 1 * y') =>
          (show x < lam * max L y' from lt_of_lt_of_le h
            (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) hlpos.le)))
        (fun τ a1 a2 => by have := hmon i hi τ (τ + 1) a1 (by omega) (by omega); linarith)
        (fun w a1 a2 => hstepA w a1 (by omega)) le_rfl (t0 - start) (by omega)
      rw [show start + (t0 - start) = t0 by omega] at J
      rcases J with J | J
      · exact Or.inl J
      · exfalso
        have J' : dist (r.posAt (t0 + 1) j) c < lam * max L (dist (r.posAt t0 i) c) := J
        have hYt : dist (r.posAt t0 i) c ≤ dist qb c := by
          rw [← hYq, hfi]; exact (hit t0 hst0 (by omega)).le
        have hmx : max L (dist (r.posAt t0 i) c) ≤ dist qb c := max_le hvb.1 hYt
        have h' := mul_le_mul_of_nonneg_left hmx hlpos.le
        rw [← hjf, hXq, hqal] at J'
        linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
