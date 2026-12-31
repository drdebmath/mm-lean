module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamily
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverLaggard
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverNonCompanion
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupSccNotPre

@[expose] public section

/-!
# Uniform circle formation in ASYNC: n = 6 companion formation, robot form of the Lemma 5.2.31 run invariant

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1140 (`sixCompanion_formed`, cover side of #1135). The Lemma 5.2.30
geometry (one two-ray family, level intervals, prefix invariance) is `sixFamily`,
`sixFamily_transport`, `sixFamily_prefix` of `AsyncPreRegularCoverSixFamily` (#1185).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31 run invariant (companion continuum), robot form | `sixCompanion_formed_core` | PROVED (uses `sixFamily`, `sixFamily_prefix` of #1185, proved) |
| §4.2.1 Cautious Move: a nontrivial move stops no later than any candidate of the path | `scc_cb` | PROVED |
| §4.2.1 run tracking of one mover against a monotone bound | `scc_run` | PROVED |

Proof. Let `a`, `b` be the two movers of `sixFamily` (`|qa| = λ |qb|`, `λ = sixRatio ≥ 1`, levels
`bb' = [L, H/λ]`, `aa' = [λL, H]`), and `X`, `Y` the robots ending at `qa`, `qb`. The chain points,
the laggard completions and the still points are in `Cr = crHalf ∪ sixRule` at every prefix
configuration (finite: `scc_chain_fin`, `scc_lag_fin`). A mover moves only when it is extreme
(`icv_dest_segment_spec`) and stops no later than any candidate of `pathCritical` (`scc_cb`).
`scc_run` tracks one robot with its pending move (`icv_look`, `icv_other`, frozen start): if every
nontrivial command satisfies a bound that is monotone in the other robot's level, then the robot
has not moved since `s` or satisfies the bound against the other robot's level at `t`.
* `λ > 1`, `dir = true`: a command of `X` ends below `λ·max(L, |Y|)` (next chain level `Lλ^(k+1)`,
  the midpoint of two chain levels, or `SEC`); with `|qa| = λ|qb|`, `|qb| ≥ L`, `X` did not move.
  `dir = false` is the mirror for `Y` (bound `min(H, |X|)/λ`, chain `H/λ^k`, `SEC/3`).
* `λ = 1`: two movers at one level of `[L, H]` form a companion completion (`hCOMP`), excluded
  inside the prefix (`scc_not_pre`); so the extreme mover stops at most at the other's level
  (laggard completion, in `sixRule`) or at `L` (`H`). If both moved since `s`, the formed level is
  `L` (`H`), a chain level.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- If `u ∈ sixLevels S M m`, then `u` lies in the window `radius S / 3 ≤ u ∧ u ≤ radius S`: a level of a mover `m` in a companion completion is a distance from `center S` bounded by the radius window. -/
theorem scc_window {S M : Finset P} {m : P} {u : ℝ} (h : u ∈ sixLevels S M m) :
    radius S / 3 ≤ u ∧ u ≤ radius S := by
  obtain ⟨T, ⟨⟨-, g, -, rfl, hfix, hmv⟩, -⟩, p, hp, -, -, rfl⟩ := h
  rw [Finset.mem_sdiff] at hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp.1
  by_cases hxM : x ∈ M
  · obtain ⟨k, -, -, h1, h2⟩ := hmv x hxM
    exact ⟨h1, h2⟩
  · exact absurd (by rw [hfix x hx hxM]; exact Finset.mem_sdiff.2 ⟨hx, hxM⟩) hp.2

/-- The geometric levels `L * q ^ i` (with `i : ℕ`) not exceeding `R` form a finite set, provided `0 < L` and `1 ≤ q`. If `q = 1` there is only `L`; if `1 < q` the powers grow unboundedly, so only finitely many stay `≤ R`. -/
theorem scc_pow_fin {L q R : ℝ} (hL : 0 < L) (hq : 1 ≤ q) :
    {u : ℝ | ∃ i : ℕ, u = L * q ^ i ∧ u ≤ R}.Finite := by
  rcases eq_or_lt_of_le hq with h1 | h1
  · refine (Set.finite_singleton L).subset ?_
    rintro u ⟨i, rfl, -⟩
    rw [← h1, one_pow, mul_one]
    rfl
  · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (R / L) h1
    refine ((Finset.range N).finite_toSet.image (fun i => L * q ^ i)).subset ?_
    rintro u ⟨i, rfl, hi⟩
    refine ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 ?_), rfl⟩
    by_contra hiN
    push_neg at hiN
    have h2 : q ^ N ≤ q ^ i := pow_le_pow_right₀ h1.le hiN
    have h3 : R < L * q ^ i := by
      have h4 := (div_lt_iff₀ hL).1 (hN.trans_le h2)
      linarith [mul_comm (q ^ i) L]
    linarith

/-- The geometric levels `H / q ^ i` (with `i : ℕ`) that are at least `R / 3` form a finite set, provided `1 ≤ q` and `0 < R` (`_hH : 0 < H` is not used). If `q = 1` there is only `H`; if `1 < q` the quotients tend to `0`, so only finitely many stay `≥ R / 3`. -/
theorem scc_div_fin {H q R : ℝ} (_hH : 0 < H) (hq : 1 ≤ q) (hR : 0 < R) :
    {u : ℝ | ∃ i : ℕ, u = H / q ^ i ∧ R / 3 ≤ u}.Finite := by
  rcases eq_or_lt_of_le hq with h1 | h1
  · refine (Set.finite_singleton H).subset ?_
    rintro u ⟨i, rfl, -⟩
    rw [← h1, one_pow, div_one]
    rfl
  · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (3 * H / R) h1
    refine ((Finset.range N).finite_toSet.image (fun i => H / q ^ i)).subset ?_
    rintro u ⟨i, rfl, hi⟩
    refine ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 ?_), rfl⟩
    by_contra hiN
    push_neg at hiN
    have h2 : q ^ N ≤ q ^ i := pow_le_pow_right₀ h1.le hiN
    have hp : 0 < q ^ i := pow_pos (by linarith) i
    have h3 : 3 * H < R * q ^ i := by
      have h4 := (div_lt_iff₀ hR).1 (hN.trans_le h2)
      linarith [mul_comm (q ^ i) R]
    rw [le_div_iff₀ hp] at hi
    linarith

/-- The chain points `sixChainPts S M` are finite when `0 < sixLow S M`, `1 ≤ sixRatio S M`, `0 < sixHigh S M` and `0 < radius S`: the chain levels `sixChainLevels S M` are a subset of the finite union given by `scc_pow_fin` and `scc_div_fin`, and each level gives one point on each mover's ray. -/
theorem scc_chain_fin {S M : Finset P} (hL : 0 < sixLow S M) (hq : 1 ≤ sixRatio S M)
    (hH : 0 < sixHigh S M) (hR : 0 < radius S) : (sixChainPts S M).Finite := by
  have hlev : (sixChainLevels S M).Finite := by
    refine ((scc_pow_fin hL hq (R := radius S)).union (scc_div_fin hH hq hR)).subset ?_
    rintro u ⟨hu | hu, h1, h2⟩
    · obtain ⟨i, rfl⟩ := hu
      exact Or.inl ⟨i, rfl, h2⟩
    · obtain ⟨i, rfl⟩ := hu
      exact Or.inr ⟨i, rfl, h1⟩
  refine ((M.finite_toSet.prod hlev).image
    (fun p : P × ℝ => center S + (p.2 / dist p.1 (center S)) • (p.1 - center S))).subset ?_
  rintro q ⟨m, hm, l, hl, rfl⟩
  exact ⟨(m, l), ⟨hm, hl⟩, rfl⟩

/-- Under a cautious job `cautiousJob stdWalker stdFinish S = some (dir, M)` with infinitely many radial completions (`¬ (radialCompletions S M).Finite`), a point `q ∈ sixChainPts S M` belongs to `sixRule S` when `sixChainPts S M` is finite, since `sixRule` then includes `sixFinPts (sixChainPts S M)`. -/
theorem scc_rule_chain {S M : Finset P} {dir : Bool}
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite) (hfin : (sixChainPts S M).Finite)
    {q : P} (hq : q ∈ sixChainPts S M) : q ∈ sixRule S := by
  rw [sr_of_job hjob, if_neg hinf]
  refine Finset.mem_union_right _ ?_
  unfold sixFinPts
  rw [dif_pos hfin]
  exact hfin.mem_toFinset.2 hq

/-- Under a cautious job `cautiousJob stdWalker stdFinish S = some (dir, M)` with infinitely many radial completions (`¬ (radialCompletions S M).Finite`), every `q ∈ T` for `T ∈ sixLaggard S M dir` belongs to `sixRule S` when `sixLaggard S M dir` is finite, since `sixRule` then includes the supremum `sixFinSup (sixLaggard S M dir)`. -/
theorem scc_rule_lag {S M : Finset P} {dir : Bool}
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite) (hfin : (sixLaggard S M dir).Finite)
    {T : Finset P} (hT : T ∈ sixLaggard S M dir) {q : P} (hq : q ∈ T) : q ∈ sixRule S := by
  rw [sr_of_job hjob, if_neg hinf]
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  unfold sixFinSup
  rw [dif_pos hfin]
  exact Finset.le_sup (f := id) (hfin.mem_toFinset.2 hT) hq

/-- For a six-robot, non-co-radial configuration `S` (`S.card = 6`, `¬ IsCoRadial S`) of class `4` with cautious job `cautiousJob stdWalker stdFinish S = some (dir, M)`, the laggard completions `sixLaggard S M dir` are finite: they are covered by the companion laggards and the non-companion completions, each finite under these hypotheses. -/
theorem scc_lag_fin {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    (sixLaggard S M dir).Finite := by
  refine ((sixLaggard_companion_finite h6 hC h4 hjob).union
    (sixNonCompanion_finite h6 hC h4 hjob)).subset ?_
  intro T hT
  by_cases hc : OnMarkedEdge T (T \ (S \ M))
  · exact Or.inl ⟨hT, hT.1, hc⟩
  · exact Or.inr ⟨hT.1, hc⟩

/-- Cautious Move bound: with `center S = c`, `radius S = R`, `s = if dir then 1 else -1`, `R' = if dir then R else R / 3`, `0 < R`, `x ≠ c`, a destination `D ∈ cautiousDest S M C dir x` with `D ≠ x`, a path-critical candidate `icvRay c x lq ∈ pathCritical S C (icvRay c x R') x` with `0 ≤ lq`, `s * dist x c < s * lq` and `s * lq ≤ s * R'`, the destination stops no later than the candidate: `s * dist D c ≤ s * lq`. -/
theorem scc_cb {S M C : Finset P} {dir : Bool} {c x D : P} {s R R' lq : ℝ}
    (hc : center S = c) (hRS : radius S = R)
    (hs : s = if dir then 1 else -1) (hR' : R' = if dir then R else R / 3)
    (hR : 0 < R) (hx : x ≠ c)
    (hD : D ∈ cautiousDest S M C dir x) (hDx : D ≠ x)
    (hq : icvRay c x lq ∈ pathCritical S C (icvRay c x R') x)
    (_hlq : 0 ≤ lq) (h1 : s * dist x c < s * lq) (h2 : s * lq ≤ s * R') :
    s * dist D c ≤ s * lq := by
  subst hc hRS
  have hsg : s = 1 ∨ s = -1 := by rw [hs]; exact icv_sgpm dir
  have hR'0 : 0 ≤ R' := by rw [hR']; split_ifs <;> linarith
  have hE : icvEndpoint S dir x = icvRay (center S) x R' := by
    rw [icv_endpoint_eq, hR']; rfl
  have hdx : ∀ L, dist x (icvRay (center S) x L) = |dist x (center S) - L| := by
    intro L
    rw [← icv_ray_dist hx (dist x (center S)) L, icv_ray_self hx]
  have hseg := (icv_dest_segment_spec hD).1
  rw [hE] at hseg
  obtain ⟨lD, hlD, hlD0, hlD1, hlD2⟩ := icv_seg_H hsg (icv_ray_self hx).symm rfl dist_nonneg hR'0
    (le_of_lt (h1.trans_le h2)) hseg
  have hmin := icv_min (w := icvRay (center S) x lq) hD hDx (by rw [hE]; exact hq)
    (by rw [hE, icv_ray_dist hx, hdx]; exact icv_num2 hsg h1 h2)
  rw [hlD, hdx, hdx] at hmin
  rw [hlD, icv_ray_dist_c hx hlD0]
  exact icv_num1 hsg h1 h2 hlD1 hlD2 hmin

/-- If `center S = c`, `0 ≤ l` and `icvRay c x l ∈ C`, then the point at level `l` on the ray from `c` through `x` is path-critical: `icvRay c x l ∈ pathCritical S C d x` (for any destination `d`). -/
theorem scc_pc_C {S C : Finset P} {c d x : P} (hc : center S = c) {l : ℝ} (hl : 0 ≤ l)
    (hq : icvRay c x l ∈ C) : icvRay c x l ∈ pathCritical S C d x := by
  subst hc
  exact icv_pc_ray hq ⟨l / dist x (center S), div_nonneg hl dist_nonneg, rfl⟩

/-- If `center S = c` and `0 ≤ R'`, then the endpoint `icvRay c x R'` of the ray from `c` through `x` is path-critical for the destination itself: `icvRay c x R' ∈ pathCritical S C (icvRay c x R') x`. -/
theorem scc_pc_E {S C : Finset P} {c x : P} (hc : center S = c) {R' : ℝ} (hR' : 0 ≤ R') :
    icvRay c x R' ∈ pathCritical S C (icvRay c x R') x := by
  subst hc
  unfold pathCritical
  dsimp only
  exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _,
    ⟨R' / dist x (center S), div_nonneg hR' dist_nonneg, rfl⟩⟩)

/-- If `center S = c`, `x ≠ c`, `0 ≤ l1`, `0 ≤ l2` and both `icvRay c x l1` and `icvRay c x l2` lie in `C`, then their midpoint level `(l1 + l2) / 2` is path-critical: `icvRay c x ((l1 + l2) / 2) ∈ pathCritical S C d x` (for any destination `d`). -/
theorem scc_pc_mid {S C : Finset P} {c d x : P} (hc : center S = c) (hx : x ≠ c) {l1 l2 : ℝ}
    (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (hq1 : icvRay c x l1 ∈ C) (hq2 : icvRay c x l2 ∈ C) :
    icvRay c x ((l1 + l2) / 2) ∈ pathCritical S C d x := by
  subst hc
  have e : center S + (dist (icvRay (center S) x l1) (center S) / dist x (center S)) •
      (x - center S) = icvRay (center S) x l1 := by
    rw [icv_ray_dist_c hx h1]; rfl
  refine icv_pc_mid hq1 hq2 ?_ ⟨l2 / dist x (center S), div_nonneg h2 dist_nonneg, rfl⟩ ?_
  · rw [e]; exact ⟨l1 / dist x (center S), div_nonneg h1 dist_nonneg, rfl⟩
  · rw [e, icv_ray_mid]

/-- Ray rescaling: if `q0` and `q` lie on the ray from `c` through `a` (`OnRay c a q0`, `OnRay c a q`) with `q ≠ c` and `q0 ≠ c`, and `q - c = κ1 • (z - c)` and `y - c = κ2 • (z - c)` for `0 < κ1` and `0 < κ2`, then `q0 - c = κ • (y - c)` for some `κ` with `0 < κ`. -/
theorem scc_ray {c a q q0 y z : P} {κ1 κ2 : ℝ} (hκ1 : 0 < κ1) (hκ2 : 0 < κ2)
    (h0 : OnRay c a q0) (h : OnRay c a q) (hq : q ≠ c) (hq0 : q0 ≠ c)
    (hqz : q - c = κ1 • (z - c)) (hyz : y - c = κ2 • (z - c)) :
    ∃ κ : ℝ, 0 < κ ∧ q0 - c = κ • (y - c) := by
  obtain ⟨t0, ht0, rfl⟩ := h0
  obtain ⟨t1, ht1, rfl⟩ := h
  have ht1' : 0 < t1 := lt_of_le_of_ne ht1 (by rintro rfl; apply hq; simp)
  have ht0' : 0 < t0 := lt_of_le_of_ne ht0 (by rintro rfl; apply hq0; simp)
  rw [add_sub_cancel_left] at hqz ⊢
  refine ⟨t0 * κ1 / (t1 * κ2), by positivity, ?_⟩
  rw [hyz, smul_smul]
  have e : t0 • (a - c) = (t0 / t1) • (t1 • (a - c)) := by
    rw [smul_smul, div_mul_cancel₀ _ ht1'.ne']
  rw [e, hqz, smul_smul]
  congr 1
  field_simp

theorem scc_not_pre {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) : ¬ IsPreRegular S :=
  dsn_not_pre h

theorem scc_level {c p q : P} {κ L : ℝ} (hκ : 0 < κ) (hq : q - c = κ • (p - c))
    (hL : dist q c = L) : q = c + (L / dist p c) • (p - c) :=
  dsn_level hκ hq hL

theorem scc_still {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {start t : ℕ} {movers : Finset (Fin n)} (hinj0 : Function.Injective (r.posAt start))
    (hinjt : Function.Injective (r.posAt t))
    (hstill : ∀ i ∉ movers, r.posAt t i = r.posAt start i) :
    cfgAt r t \ movers.image (r.posAt t) = cfgAt r start \ movers.image (r.posAt start) :=
  dsn_still hinj0 hinjt hstill

theorem scc_run {n : ℕ} {Cr : CritRule} {tg : View .none → P}
    (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start)
    (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    {c : P} (hc : center (cfgAt r start) = c)
    {Z W : Fin n} (hZ : Z ∈ movers) (Good : ℝ → ℝ → Prop) {sg : ℝ}
    (hsg : sg = if dir then 1 else -1)
    (hGx : ∀ x x' y, Good x y → sg * x' ≤ sg * x → Good x' y)
    (hGy : ∀ x y y', Good x y → sg * y ≤ sg * y' → Good x y')
    (hWm : ∀ τ, start ≤ τ → τ ≤ t →
      sg * dist (r.posAt τ W) c ≤ sg * dist (r.posAt (τ + 1) W) c)
    (hstep : ∀ w, start ≤ w → w ≤ t →
      ∀ D ∈ cautiousDest (cfgAt r w) (movers.image (r.posAt w)) (Cr (cfgAt r w)) dir
        (r.posAt w Z), D ≠ r.posAt w Z → Good (dist D c) (dist (r.posAt w W) c))
    {s0 : ℕ} (hs0 : start ≤ s0) :
    ∀ k, s0 + k ≤ t → r.posAt (s0 + k + 1) Z = r.posAt s0 Z ∨
      Good (dist (r.posAt (s0 + k + 1) Z) c) (dist (r.posAt (s0 + k) W) c) := by
  obtain ⟨hst, hpre⟩ := hP
  have hmemc : ∀ u j, r.posAt u j ∈ cfgAt r u := fun u j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨hjob0, -⟩ := hpre start le_rfl hst
  have hjf := icv_job_facts hjob0
  obtain ⟨R, hR⟩ : ∃ R, R = radius (cfgAt r start) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = if dir then R else R / 3 := ⟨_, rfl⟩
  have hsgpm : sg = 1 ∨ sg = -1 := by rw [hsg]; exact icv_sgpm dir
  have ha : r.posAt start Z ≠ c := by
    intro h
    apply hjf.1
    unfold IsCentral
    rw [hc, ← h]
    exact hmemc start Z
  have hSED : dist (r.posAt start Z) c ≤ R := by
    rw [← hc, hR]
    exact (isSED_center ⟨_, hmemc start Z⟩).1 _ (hmemc start Z)
  have hint : R / 3 ≤ dist (r.posAt start Z) c := by
    rw [← hc, hR]
    exact not_lt.mp (hjf.2 _ (hmemc start Z))
  have hRpos : 0 < R := lt_of_lt_of_le (dist_pos.mpr ha) hSED
  have hR'pos : 0 < R' := icv_R'pos hR' hRpos
  have hsgR : sg * dist (r.posAt start Z) c ≤ sg * R' := icv_sgR hsg hR' hSED hint
  obtain ⟨E, hE⟩ : ∃ E, E = icvRay c (r.posAt start Z) R' := ⟨_, rfl⟩
  have hEdef : icvEndpoint (cfgAt r start) dir (r.posAt start Z) = E := by
    rw [hE]
    unfold icvRay
    rw [icv_endpoint_eq, hc, ← hR, ← hR']
  have F1 : ∀ u, start ≤ u → u ≤ t → ∀ D,
      D ∈ genDest stdWalker stdFinish Cr (cfgAt r u) (r.posAt u Z) →
      D ∈ segment ℝ (r.posAt u Z) E ∧
        (D ≠ r.posAt u Z → Good (dist D c) (dist (r.posAt u W) c)) := by
    intro u hu1 hu2 D hD
    obtain ⟨hjob, -, -, hfeet, -⟩ := hpre u hu1 hu2
    rw [genDest_eq_cautiousDest hjob] at hD
    refine ⟨?_, hstep u hu1 hu2 D hD⟩
    obtain ⟨hseg, -⟩ := icv_dest_segment_spec hD
    have hEj : icvEndpoint (cfgAt r u) dir (r.posAt u Z) = E := by
      rw [← hEdef]
      obtain ⟨hf, hfa⟩ := hfeet Z hZ
      unfold icvEndpoint
      split_ifs
      · exact hf
      · exact hfa
    rw [hEj] at hseg
    exact hseg
  have hlev : ∀ p y z, p ∈ segment ℝ (r.posAt start Z) E → y ∈ segment ℝ p E →
      z ∈ segment ℝ p y →
      sg * dist p c ≤ sg * dist z c ∧ sg * dist z c ≤ sg * dist y c ∧ z ∈ segment ℝ p E := by
    intro p y z hp hy hz
    obtain ⟨Lp, hLp, hLp0, -, hLp2⟩ := icv_seg_H hsgpm (icv_ray_self ha).symm hE dist_nonneg
      hR'pos.le hsgR hp
    obtain ⟨Ly, hLy, hLy0, hLy1, -⟩ := icv_seg_H hsgpm hLp hE hLp0 hR'pos.le hLp2 hy
    obtain ⟨Lz, hLz, hLz0, hLz1, hLz2⟩ := icv_seg_H hsgpm hLp hLy hLp0 hLy0 hLy1 hz
    have dp : dist p c = Lp := by rw [hLp, icv_ray_dist_c ha hLp0]
    have dy : dist y c = Ly := by rw [hLy, icv_ray_dist_c ha hLy0]
    have dz : dist z c = Lz := by rw [hLz, icv_ray_dist_c ha hLz0]
    rw [dp, dy, dz]
    exact ⟨hLz1, hLz2, (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hy hz⟩
  have hinv : ∀ k, start + k ≤ t + 1 →
      r.posAt (start + k) Z ∈ segment ℝ (r.posAt start Z) E ∧
        icvPend r (start + k) Z ∈ segment ℝ (r.posAt (start + k) Z) E ∧
        (icvPend r (start + k) Z = r.posAt (start + k) Z ∨
          Good (dist (icvPend r (start + k) Z) c) (dist (r.posAt (start + k) W) c)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, (icv_frozen_iff r start).1 hF Z]
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _, Or.inl rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨g1, g2, g3⟩ := ih (by omega)
      have hu1 : start ≤ start + k := by omega
      have hu2 : start + k ≤ t := by omega
      rw [show start + (k + 1) = start + k + 1 by omega]
      have hWk := hWm (start + k) hu1 hu2
      by_cases hL : r.ev (start + k) = .look Z ∧ (r.state (start + k)).phase Z = .idle
      · obtain ⟨hx, D, hD, hpend⟩ := icv_look hG r (start + k) Z hL.2 hL.1
        obtain ⟨hDseg, hDgood⟩ := F1 (start + k) hu1 hu2 D hD
        rw [hx]
        refine ⟨g1, (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hDseg hpend, ?_⟩
        by_cases hDx : D = r.posAt (start + k) Z
        · left
          rw [hDx, segment_same] at hpend
          exact hpend
        · right
          have hl := hlev _ _ _ g1 hDseg hpend
          exact hGy _ _ _ (hGx _ _ _ (hDgood hDx) hl.2.1) hWk
      · obtain ⟨hpe, hpos⟩ := icv_other r (start + k) Z hL
        rw [hpe]
        have hl := hlev _ _ _ g1 g2 hpos
        refine ⟨(convex_segment _ _).segment_subset g1 (right_mem_segment ℝ _ _) hl.2.2,
          mem_segment_iff_wbtw.mpr
            ((mem_segment_iff_wbtw.mp g2).trans_left_right (mem_segment_iff_wbtw.mp hpos)), ?_⟩
        rcases g3 with g3 | g3
        · left
          rw [g3, segment_same] at hpos
          rw [g3]
          exact hpos.symm
        · exact Or.inr (hGy _ _ _ g3 hWk)
  have hSTEP : ∀ τ, start ≤ τ → τ ≤ t → r.posAt (τ + 1) Z = r.posAt τ Z ∨
      Good (dist (r.posAt (τ + 1) Z) c) (dist (r.posAt τ W) c) := by
    intro τ h1 h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨g1, g2, g3⟩ := hinv k (by omega)
    by_cases hL : r.ev (start + k) = .look Z ∧ (r.state (start + k)).phase Z = .idle
    · exact Or.inl (icv_look hG r (start + k) Z hL.2 hL.1).1
    · obtain ⟨-, hpos⟩ := icv_other r (start + k) Z hL
      rcases g3 with g3 | g3
      · left
        rw [g3, segment_same] at hpos
        exact hpos
      · exact Or.inr (hGx _ _ _ g3 (hlev _ _ _ g1 g2 hpos).2.1)
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [Nat.add_zero]
    exact hSTEP s0 hs0 (by omega)
  | succ k ih =>
    intro hk
    rw [show s0 + (k + 1) + 1 = s0 + k + 1 + 1 by omega, show s0 + (k + 1) = s0 + k + 1 by omega]
    rcases hSTEP (s0 + k + 1) (by omega) (by omega) with h | h
    · rw [h]
      rcases ih (by omega) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hGy _ _ _ h' (hWm (s0 + k) (by omega) (by omega)))
    · exact Or.inr h

theorem sixCompanion_formed_core {Cr : CritRule}
    (hCr : ∀ (S : Finset P) (dir : Bool) (M : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
      cautiousJob stdWalker stdFinish S = some (dir, M) → ¬ (radialCompletions S M).Finite →
      Cr S = crHalf S ∪ sixRule S)
    {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo 6 tg)) {start : ℕ} {dir : Bool}
    {movers : Finset (Fin 6)} (hF : FrozenAt r start) (h4 : ucfClass (cfgAt r start) = 4)
    (hinf : ¬ (radialCompletions (cfgAt r start) (movers.image (r.posAt start))).Finite)
    {t : ℕ} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s)) (hR : IsPreRegular (cfgAt r (t + 1)))
    (hmono : ∀ i ∈ movers, ∀ s s' : ℕ, start ≤ s → s ≤ s' → s' ≤ t + 1 →
      if dir then
        dist (r.posAt s i) (center (cfgAt r start)) ≤ dist (r.posAt s' i) (center (cfgAt r start))
      else
        dist (r.posAt s' i) (center (cfgAt r start)) ≤ dist (r.posAt s i) (center (cfgAt r start)))
    (s : ℕ) (h1 : start ≤ s) (h2 : s ≤ t)
    (hT : cfgAt r (t + 1) ∈ sixCompanion (cfgAt r s) (movers.image (r.posAt s))) :
    (∃ i ∈ movers, (∃ j ∈ movers, j ≠ i) ∧ ∀ k ∈ movers, k ≠ i →
        r.posAt (t + 1) k = r.posAt s k ∧
        if dir then
          dist (r.posAt (t + 1) i) (center (cfgAt r s)) ≤ dist (r.posAt s k) (center (cfgAt r s))
        else
          dist (r.posAt s k) (center (cfgAt r s)) ≤ dist (r.posAt (t + 1) i) (center (cfgAt r s))) ∨
      ∀ p ∈ cfgAt r (t + 1), p ∉ cfgAt r s \ movers.image (r.posAt s) →
        p ∈ sixChainPts (cfgAt r s) (movers.image (r.posAt s)) := by
  have hmemc : ∀ u j, r.posAt u j ∈ cfgAt r u := fun u j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hIt : ∀ s ≤ t, Function.Injective (r.posAt s) := fun s hs => hI s (by omega)
  have hst0 : start ≤ t := hP.1
  have hI0 : Function.Injective (r.posAt start) := hI start (by omega)
  have hI1 : Function.Injective (r.posAt (t + 1)) := hI (t + 1) le_rfl
  obtain ⟨hjob0, -⟩ := hP.2 start le_rfl hst0
  have hC0 : ¬ IsCoRadial (cfgAt r start) := (pcd_job hjob0).2
  have hcard : ∀ w ≤ t + 1, (cfgAt r w).card = 6 := by
    intro w hw
    unfold cfgAt
    rw [Finset.card_image_of_injective _ (hI w hw), Finset.card_univ, Fintype.card_fin]
  obtain ⟨a, ha, b, hb, hab, hM2, hL0, hlam1, hLH, hlevb, hleva, hfam⟩ :=
    sixFamily (hcard start (by omega)) hC0 h4 hjob0 hinf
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
  simp only [← hc] at hmono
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
  obtain ⟨-, hcs, -, -, hsts⟩ := hP.2 s h1 h2
  have hcs' : center (cfgAt r s) = c := hcs.trans hc.symm
  have hpre := fun w (h1 : start ≤ w) (h2 : w ≤ t) => sixFamily_prefix hP h1 h2 hI0 (hIt w h2)
  -- the final configuration
  obtain ⟨hst1, hmv1⟩ := pcrit_track (by norm_num) hG r hF hP hI
  have hT0 : cfgAt r (t + 1) ∈ sixCompanion (cfgAt r start) (movers.image (r.posAt start)) := by
    rw [← (hpre s h1 h2).1]; exact hT
  have hsd : cfgAt r (t + 1) \ (cfgAt r start \ movers.image (r.posAt start)) =
      movers.image (r.posAt (t + 1)) := by
    rw [← scc_still hI0 hI1 hst1]
    exact Finset.sdiff_sdiff_eq_self (Finset.image_subset_image (Finset.subset_univ _))
  obtain ⟨qa, qb, hTd, hqac, hqbc, hqar, hqbr, hqal⟩ := hfam _ hT0
  rw [hsd] at hTd
  have hqaM : qa ∈ movers.image (r.posAt (t + 1)) := by rw [hTd]; simp
  have hqbM : qb ∈ movers.image (r.posAt (t + 1)) := by rw [hTd]; simp
  obtain ⟨X, hX, hXq⟩ := Finset.mem_image.1 hqaM
  obtain ⟨Y, hY, hYq⟩ := Finset.mem_image.1 hqbM
  have hmc : movers.card = 2 := by
    rw [← Finset.card_image_of_injective movers hI0, hM2, Finset.card_pair hab]
  have hXY : X ≠ Y := by
    intro hxy
    subst hxy
    have h' : (movers.image (r.posAt (t + 1))).card = 1 := by
      rw [hTd, ← hXq, ← hYq]; simp
    rw [Finset.card_image_of_injective _ hI1, hmc] at h'
    norm_num at h'
  have hmov : ∀ k ∈ movers, k = X ∨ k = Y := by
    intro k hk
    have h' : r.posAt (t + 1) k ∈ ({qa, qb} : Finset P) := by
      rw [← hTd]; exact Finset.mem_image_of_mem _ hk
    rcases Finset.mem_insert.1 h' with h | h
    · exact Or.inl (hI1 (h.trans hXq.symm))
    · exact Or.inr (hI1 ((Finset.mem_singleton.1 h).trans hYq.symm))
  have hvb : dist qb c ∈ Set.Icc L (H / lam) := by
    rw [← hlevb]
    refine ⟨_, hT0, qb, ?_, ?_, ?_, ?_⟩
    · rw [hsd, hTd]; simp
    · rw [← hc]; exact hqbc
    · rw [← hc]; exact hqbr
    · rw [← hc]
  have hua : dist qa c ∈ Set.Icc (lam * L) H := by
    rw [← hleva]
    refine ⟨_, hT0, qa, ?_, ?_, ?_, ?_⟩
    · rw [hsd, hTd]; simp
    · rw [← hc]; exact hqac
    · rw [← hc]; exact hqar
    · rw [← hc]
  have hHl : H / lam ≤ H := div_le_self hHpos.le hlam1
  have hfinlev : ∀ k ∈ movers, L ≤ dist (r.posAt (t + 1) k) c ∧ dist (r.posAt (t + 1) k) c ≤ H := by
    intro k hk
    rcases hmov k hk with rfl | rfl
    · rw [hXq]; exact ⟨by nlinarith [hua.1], hua.2⟩
    · rw [hYq]; exact ⟨hvb.1, hvb.2.trans hHl⟩
  -- prefix facts
  have hWf : ∀ w, start ≤ w → w ≤ t →
      cautiousJob stdWalker stdFinish (cfgAt r w) = some (dir, movers.image (r.posAt w)) ∧
      center (cfgAt r w) = c ∧ radius (cfgAt r w) = R ∧
      Cr (cfgAt r w) = crHalf (cfgAt r w) ∪ sixRule (cfgAt r w) ∧
      ¬ (radialCompletions (cfgAt r w) (movers.image (r.posAt w))).Finite ∧
      (∀ x ∈ cfgAt r w, x ≠ c) := by
    intro w h1 h2
    obtain ⟨hjob, hcw, hRw, -, hstw⟩ := hP.2 w h1 h2
    have hrc : radialCompletions (cfgAt r w) (movers.image (r.posAt w)) =
        radialCompletions (cfgAt r start) (movers.image (r.posAt start)) :=
      pcrit_rc_eq (hIt w h2) hI0 movers hcw hRw hstw (fun i hi => pcrit_ray hP h1 h2 hi)
    have hinfw : ¬ (radialCompletions (cfgAt r w) (movers.image (r.posAt w))).Finite := by
      rw [hrc]; exact hinf
    have hC : ¬ IsCoRadial (cfgAt r w) := (pcd_job hjob).2
    have h4w : ucfClass (cfgAt r w) = 4 := (ucfClass_prefix hP hIt h1 h2).trans h4
    refine ⟨hjob, hcw.trans hc.symm, hRw.trans hR.symm, hCr _ _ _ hC h4w hjob hinfw, hinfw, ?_⟩
    intro x hx hxc
    apply (pcd_job hjob).1
    unfold IsCentral
    rw [hcw, ← hc, ← hxc]
    exact hx
  have hchl : ∀ w, start ≤ w → w ≤ t → ∀ l,
      ((∃ i : ℕ, l = L * lam ^ i) ∨ (∃ i : ℕ, l = H / lam ^ i)) → R / 3 ≤ l → l ≤ R →
      l ∈ sixChainLevels (cfgAt r w) (movers.image (r.posAt w)) := by
    intro w h1 h2 l hl hl1 hl2
    obtain ⟨-, -, hLw, hHw, hlw, -⟩ := hpre w h1 h2
    obtain ⟨-, -, hRw, -⟩ := hWf w h1 h2
    unfold sixChainLevels
    rw [hLw, hHw, hlw, hRw, ← hL, ← hH, ← hlam]
    exact ⟨hl, hl1, hl2⟩
  have hchC : ∀ w, start ≤ w → w ≤ t → ∀ x ∈ movers.image (r.posAt w),
      ∀ l ∈ sixChainLevels (cfgAt r w) (movers.image (r.posAt w)),
      icvRay c x l ∈ Cr (cfgAt r w) := by
    intro w h1 h2 x hx l hl
    obtain ⟨hjob, hcw, -, hCrw, hinfw, -⟩ := hWf w h1 h2
    obtain ⟨-, -, -, -, -, hchw⟩ := hpre w h1 h2
    rw [hCrw]
    refine Finset.mem_union_right _ (scc_rule_chain hjob hinfw (by rw [hchw]; exact hcf)
      ⟨x, hx, l, hl, ?_⟩)
    rw [hcw]; rfl
  have hlagC : ∀ w, start ≤ w → w ≤ t →
      ∀ T ∈ sixLaggard (cfgAt r w) (movers.image (r.posAt w)) dir, ∀ p ∈ T,
      p ∈ Cr (cfgAt r w) := by
    intro w h1 h2 T hT p hp
    obtain ⟨hjob, -, -, hCrw, hinfw, -⟩ := hWf w h1 h2
    rw [hCrw]
    exact Finset.mem_union_right _ (scc_rule_lag hjob hinfw (scc_lag_fin (hcard w (by omega))
      (pcd_job hjob).2 ((ucfClass_prefix hP hIt h1 h2).trans h4) hjob) hT hp)
  -- the rays of the two movers
  have hrX : ∀ w, start ≤ w → w ≤ t → ∀ p, OnRay c a p → p ≠ c →
      ∃ κ : ℝ, 0 < κ ∧ p - c = κ • (r.posAt w X - c) := by
    intro w h1 h2 p hp hpc
    obtain ⟨κ1, hκ1, hκ1e, -⟩ := hmv1 X hX
    obtain ⟨κ2, hκ2, hκ2e⟩ := pcrit_ray hP h1 h2 hX
    rw [← hc, hXq] at hκ1e
    rw [← hc] at hκ2e
    exact scc_ray hκ1 hκ2 hp hqar hqac hpc hκ1e hκ2e
  have hrY : ∀ w, start ≤ w → w ≤ t → ∀ p, OnRay c b p → p ≠ c →
      ∃ κ : ℝ, 0 < κ ∧ p - c = κ • (r.posAt w Y - c) := by
    intro w h1 h2 p hp hpc
    obtain ⟨κ1, hκ1, hκ1e, -⟩ := hmv1 Y hY
    obtain ⟨κ2, hκ2, hκ2e⟩ := pcrit_ray hP h1 h2 hY
    rw [← hc, hYq] at hκ1e
    rw [← hc] at hκ2e
    exact scc_ray hκ1 hκ2 hp hqbr hqbc hpc hκ1e hκ2e
  -- λ = 1: moving one mover to the level of the other gives a companion completion
  have hCOMP : lam = 1 → ∀ w, start ≤ w → w ≤ t → ∀ Z W : Fin 6,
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
    have hfk : ∀ k, k = X ∨ k = Y →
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
        · rw [hfk k (Or.inl h), h, ← hqa0e]; exact (Finset.mem_sdiff.1 hqa0T).1
        · rw [hfk k (Or.inr h), h, ← hqb0e]; exact (Finset.mem_sdiff.1 hqb0T).1
      · have hkZ : k ≠ Z := fun h => hk (by rw [h]; exact hZm)
        rw [Function.update_apply, if_neg hkZ, hstw k hk]
        refine hsub (Finset.mem_sdiff.2 ⟨hmemc start k, fun h => hk ?_⟩)
        obtain ⟨m, hm, hmk⟩ := Finset.mem_image.1 h
        rw [← hI0 hmk]; exact hm
    · intro hy
      by_cases hy' : y ∈ cfgAt r start \ movers.image (r.posAt start)
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hy').1
        have hk : k ∉ movers := fun hk =>
          (Finset.mem_sdiff.1 hy').2 (Finset.mem_image_of_mem _ hk)
        refine ⟨k, ?_⟩
        rw [Function.update_apply, if_neg (fun h => hk (by rw [h]; exact hZm)), hstw k hk]
      · have h' : y ∈ T0 \ (cfgAt r start \ movers.image (r.posAt start)) :=
          Finset.mem_sdiff.2 ⟨hy, hy'⟩
        rw [hT0d] at h'
        rcases Finset.mem_insert.1 h' with h | h
        · exact ⟨X, by rw [hfk X (Or.inl rfl), ← hqa0e, h]⟩
        · rw [Finset.mem_singleton] at h
          exact ⟨Y, by rw [hfk Y (Or.inr rfl), ← hqb0e, h]⟩
  -- λ = 1: the two movers never stand at one level of the continuum inside the prefix
  have hEQ : lam = 1 → ∀ w, start ≤ w → w ≤ t → ∀ Z W : Fin 6,
      (Z = X ∧ W = Y ∨ Z = Y ∧ W = X) → dist (r.posAt w Z) c = dist (r.posAt w W) c →
      L ≤ dist (r.posAt w W) c → dist (r.posAt w W) c ≤ H → False := by
    intro hl1 w h1 h2 Z W hZW heq hl hh
    obtain ⟨hjob, -, -, -, -, hnc⟩ := hWf w h1 h2
    have h' := hCOMP hl1 w h1 h2 Z W hZW _ hl hh rfl
    rw [← heq, icv_ray_self (hnc _ (hmemc w Z)), Function.update_eq_self] at h'
    exact scc_not_pre hjob h'.1.1
  have hchainF : ∀ ℓ, ((∃ i : ℕ, ℓ = L * lam ^ i) ∨ (∃ i : ℕ, ℓ = H / lam ^ i)) →
      R / 3 ≤ ℓ → ℓ ≤ R → (∀ k ∈ movers, dist (r.posAt (t + 1) k) c = ℓ) →
      ∀ p ∈ cfgAt r (t + 1), p ∉ cfgAt r s \ movers.image (r.posAt s) →
        p ∈ sixChainPts (cfgAt r s) (movers.image (r.posAt s)) := by
    intro ℓ hℓ hℓ1 hℓ2 hlev p hp hpn
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    by_cases hk : k ∈ movers
    · obtain ⟨κ, hκ, hκe⟩ := pcrit_ray hP h1 h2 hk
      obtain ⟨κ', hκ', hκe', -⟩ := hmv1 k hk
      have hμ : r.posAt (t + 1) k - c = (κ' / κ) • (r.posAt s k - c) := by
        rw [hc, hκe, hκe', smul_smul, div_mul_cancel₀ _ hκ.ne']
      have he := scc_level (div_pos hκ' hκ) hμ (hlev k hk)
      refine ⟨r.posAt s k, Finset.mem_image_of_mem _ hk, ℓ, hchl s h1 h2 ℓ hℓ hℓ1 hℓ2, ?_⟩
      rw [hcs']; exact he
    · exfalso
      apply hpn
      rw [hst1 k hk, ← hsts k hk]
      refine Finset.mem_sdiff.2 ⟨hmemc s k, fun h => hk ?_⟩
      obtain ⟨m, hm, hmk⟩ := Finset.mem_image.1 h
      rw [← hIt s h2 hmk]; exact hm
  have hlevt : ∀ k ∈ movers, r.posAt (t + 1) k = qa ∨ r.posAt (t + 1) k = qb := by
    intro k hk
    rcases hmov k hk with rfl | rfl
    · exact Or.inl hXq
    · exact Or.inr hYq
  have hother : ∀ Z W : Fin 6, (Z = X ∧ W = Y ∨ Z = Y ∧ W = X) → ∀ k ∈ movers, k ≠ Z → k = W := by
    intro Z W hZW k hk hkZ
    rcases hZW with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rcases hmov k hk with h3 | h3
    · exact absurd (h3.trans h1'.symm) hkZ
    · exact h3.trans h2'.symm
    · exact h3.trans h2'.symm
    · exact absurd (h3.trans h1'.symm) hkZ
  have hmemZ : ∀ Z W : Fin 6, (Z = X ∧ W = Y ∨ Z = Y ∧ W = X) → Z ∈ movers ∧ W ∈ movers ∧ Z ≠ W := by
    intro Z W hZW
    rcases hZW with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rw [h1', h2']
    · exact ⟨hX, hY, hXY⟩
    · exact ⟨hY, hX, hXY.symm⟩
  have hall : lam = 1 → ∀ k ∈ movers, dist (r.posAt (t + 1) k) c = dist qb c := by
    intro hl k hk
    rcases hlevt k hk with h | h
    · rw [h, hqal, hl, one_mul]
    · rw [h]
  cases dir
  · -- `dir = false`: Move Walkers to SEC/3, the levels decrease
    have hmon : ∀ j ∈ movers, ∀ τ τ', start ≤ τ → τ ≤ τ' → τ' ≤ t + 1 →
        dist (r.posAt τ' j) c ≤ dist (r.posAt τ j) c := fun j hj τ τ' a1 a2 a3 => by
      simpa using hmono j hj τ τ' a1 a2 a3
    have hext : ∀ w, start ≤ w → w ≤ t → ∀ Z, ∀ D ∈ cautiousDest (cfgAt r w)
        (movers.image (r.posAt w)) (Cr (cfgAt r w)) false (r.posAt w Z), D ≠ r.posAt w Z →
        ∀ k ∈ movers, dist (r.posAt w k) c ≤ dist (r.posAt w Z) c := by
      intro w h1 h2 Z D hD hDx k hk
      obtain ⟨-, hfar⟩ := (icv_dest_segment_spec hD).2 hDx
      rw [if_neg Bool.false_ne_true] at hfar
      have h' := hfar _ (Finset.mem_image_of_mem _ hk)
      rwa [(hWf w h1 h2).2.1] at h'
    have hfin : ∀ w, start ≤ w → w ≤ t → ∀ Z, ∀ D ∈ cautiousDest (cfgAt r w)
        (movers.image (r.posAt w)) (Cr (cfgAt r w)) false (r.posAt w Z), D ≠ r.posAt w Z →
        ∀ lq, lq < dist (r.posAt w Z) c → R / 3 ≤ lq →
        icvRay c (r.posAt w Z) lq ∈ pathCritical (cfgAt r w) (Cr (cfgAt r w))
          (icvRay c (r.posAt w Z) (R / 3)) (r.posAt w Z) → lq ≤ dist D c := by
      intro w h1 h2 Z D hD hDx lq ha hb hm
      obtain ⟨-, hcw, hRw, -, -, hnc⟩ := hWf w h1 h2
      have h' := scc_cb (R' := R / 3) (s := -1) hcw hRw (by simp) (by simp) hRpos
        (hnc _ (hmemc w Z)) hD hDx hm (by linarith) (by linarith) (by linarith)
      linarith
    rcases eq_or_lt_of_le hlam1 with hl1 | hl1
    · -- `λ = 1`
      have hl1' : lam = 1 := hl1.symm
      have hstepD : ∀ Z W : Fin 6, (Z = X ∧ W = Y ∨ Z = Y ∧ W = X) → ∀ w, start ≤ w → w ≤ t →
          ∀ D ∈ cautiousDest (cfgAt r w) (movers.image (r.posAt w)) (Cr (cfgAt r w)) false
            (r.posAt w Z), D ≠ r.posAt w Z → min H (dist (r.posAt w W) c) ≤ dist D c := by
        intro Z W hZW w h1 h2 D hD hDx
        obtain ⟨hZm, hWm, -⟩ := hmemZ Z W hZW
        obtain ⟨hjob, hcw, hRw, -, -, hnc⟩ := hWf w h1 h2
        have hxM : r.posAt w Z ∈ movers.image (r.posAt w) := Finset.mem_image_of_mem _ hZm
        have hxc : r.posAt w Z ≠ c := hnc _ (hmemc w Z)
        have hhigh := hext w h1 h2 Z D hD hDx W hWm
        have hWL : L ≤ dist (r.posAt w W) c :=
          (hfinlev W hWm).1.trans (hmon W hWm w (t + 1) h1 (by omega) le_rfl)
        by_cases huH : H < dist (r.posAt w Z) c
        · have h' := hfin w h1 h2 Z D hD hDx H huH hHwin.1 (scc_pc_C hcw hHpos.le
            (hchC w h1 h2 _ hxM H (hchl w h1 h2 H (Or.inr ⟨0, by simp⟩) hHwin.1 hHwin.2)))
          exact (min_le_left _ _).trans h'
        · push_neg at huH
          rcases lt_or_eq_of_le hhigh with hlt | heq
          · obtain ⟨f, hf⟩ : ∃ f, f = Function.update (r.posAt w) Z
                (icvRay c (r.posAt w Z) (dist (r.posAt w W) c)) := ⟨_, rfl⟩
            have hT1 := hCOMP hl1' w h1 h2 Z W hZW _ hWL (hhigh.trans huH) rfl
            rw [← hf] at hT1
            have hlag : Finset.univ.image f ∈
                sixLaggard (cfgAt r w) (movers.image (r.posAt w)) false := by
              refine ⟨?_, pcritRe (r.posAt w) f, ?_, ?_, ?_⟩
              · have hT2 := hT1
                rw [← (hpre w h1 h2).1] at hT2
                exact hT2.1
              · unfold cfgAt
                rw [Finset.image_image]
                exact Finset.image_congr (fun k _ => (pcritRe_apply (hIt w h2) _ k).symm)
              · intro x hx hxM'
                obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
                have hk : k ∉ movers := fun h => hxM' (Finset.mem_image_of_mem _ h)
                rw [pcritRe_apply (hIt w h2), hf, Function.update_apply,
                  if_neg (fun h => hk (by rw [h]; exact hZm))]
              · intro x hx
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
                rw [pcritRe_apply (hIt w h2), hcw]
                by_cases hkZ : k = Z
                · rw [hkZ, hf, Function.update_apply, if_pos rfl]
                  refine ⟨⟨_, div_nonneg dist_nonneg dist_nonneg, rfl⟩, fun _ => ?_⟩
                  rw [if_neg Bool.false_ne_true, icv_ray_dist_c hxc dist_nonneg]
                  refine ⟨fun y hy => ?_, hlt, r.posAt w W, Finset.mem_image_of_mem _ hWm, le_rfl⟩
                  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy
                  exact hext w h1 h2 Z D hD hDx k' hk'
                · rw [hf, Function.update_apply, if_neg hkZ]
                  exact ⟨⟨1, zero_le_one, by rw [one_smul, add_sub_cancel]⟩, fun h => absurd rfl h⟩
            have hZ'T : icvRay c (r.posAt w Z) (dist (r.posAt w W) c) ∈ Finset.univ.image f :=
              Finset.mem_image.2 ⟨Z, Finset.mem_univ _, by rw [hf, Function.update_apply, if_pos rfl]⟩
            have h' := hfin w h1 h2 Z D hD hDx _ hlt (hLwin.1.trans hWL)
              (scc_pc_C hcw dist_nonneg (hlagC w h1 h2 _ hlag _ hZ'T))
            exact (min_le_right _ _).trans h'
          · exact (hEQ hl1' w h1 h2 Z W hZW heq.symm hWL (heq.le.trans huH)).elim
      have hex : ∃ Z W : Fin 6, (Z = X ∧ W = Y ∨ Z = Y ∧ W = X) ∧
          dist (r.posAt (t + 1) Z) c < dist (r.posAt t Z) c := by
        by_cases hXt : dist (r.posAt (t + 1) X) c < dist (r.posAt t X) c
        · exact ⟨X, Y, Or.inl ⟨rfl, rfl⟩, hXt⟩
        by_cases hYt : dist (r.posAt (t + 1) Y) c < dist (r.posAt t Y) c
        · exact ⟨Y, X, Or.inr ⟨rfl, rfl⟩, hYt⟩
        exfalso
        push_neg at hXt hYt
        have eX := le_antisymm hXt (hmon X hX t (t + 1) hst0 (by omega) le_rfl)
        have eY := le_antisymm hYt (hmon Y hY t (t + 1) hst0 (by omega) le_rfl)
        refine hEQ hl1' t hst0 le_rfl X Y (Or.inl ⟨rfl, rfl⟩) ?_ ?_ ?_
        · rw [eX, eY, hall hl1' X hX, hall hl1' Y hY]
        · rw [eY]; exact (hfinlev Y hY).1
        · rw [eY]; exact (hfinlev Y hY).2
      obtain ⟨Z, W, hZW, hZlt⟩ := hex
      obtain ⟨hZm, hWm, hZWne⟩ := hmemZ Z W hZW
      have hZW' : W = X ∧ Z = Y ∨ W = Y ∧ Z = X := hZW.symm.imp And.symm And.symm
      have hlevZW : dist (r.posAt (t + 1) Z) c = dist (r.posAt (t + 1) W) c :=
        (hall hl1' Z hZm).trans (hall hl1' W hWm).symm
      by_cases hWs : r.posAt (t + 1) W = r.posAt s W
      · left
        refine ⟨Z, hZm, ⟨W, hWm, hZWne.symm⟩, fun k hk hkZ => ?_⟩
        rw [hother Z W hZW k hk hkZ, if_neg Bool.false_ne_true, hcs', ← hWs]
        exact ⟨rfl, hlevZW.symm.le⟩
      · right
        have J := scc_run hG r hF hP hc.symm hWm (fun x y => min H y ≤ x) (sg := -1) (by simp)
          (fun x x' y (h : min H y ≤ x) (h' : -1 * x' ≤ -1 * x) =>
            (show min H y ≤ x' by linarith))
          (fun x y y' (h : min H y ≤ x) (h' : -1 * y ≤ -1 * y') =>
            (show min H y' ≤ x from le_trans (min_le_min_left H (by linarith)) h))
          (fun τ a1 a2 => by have := hmon Z hZm τ (τ + 1) a1 (by omega) (by omega); linarith)
          (hstepD W Z hZW') h1 (t - s) (by omega)
        rw [show s + (t - s) = t by omega] at J
        rcases J with J | J
        · exact absurd J hWs
        · have J' : min H (dist (r.posAt t Z) c) ≤ dist (r.posAt (t + 1) W) c := J
          have hℓ : dist (r.posAt (t + 1) W) c = H := by
            rcases min_le_iff.1 J' with h | h
            · exact le_antisymm (hfinlev W hWm).2 h
            · exfalso; rw [← hlevZW] at h; linarith
          refine hchainF H (Or.inr ⟨0, by simp⟩) hHwin.1 hHwin.2 (fun k hk => ?_)
          rw [hall hl1' k hk, ← hall hl1' W hWm, hℓ]
    · -- `λ > 1`
      have hLl : L < lam * L := by nlinarith
      have hstepB : ∀ w, start ≤ w → w ≤ t → ∀ D ∈ cautiousDest (cfgAt r w)
          (movers.image (r.posAt w)) (Cr (cfgAt r w)) false (r.posAt w Y), D ≠ r.posAt w Y →
          min H (dist (r.posAt w X) c) / lam < dist D c := by
        intro w h1 h2 D hD hDx
        obtain ⟨hjob, hcw, hRw, -, -, hnc⟩ := hWf w h1 h2
        have hxM : r.posAt w Y ∈ movers.image (r.posAt w) := Finset.mem_image_of_mem _ hY
        have hxc : r.posAt w Y ≠ c := hnc _ (hmemc w Y)
        have hhigh := hext w h1 h2 Y D hD hDx X hX
        have huu : dist qa c ≤ dist (r.posAt w X) c := by
          rw [← hXq]; exact hmon X hX w (t + 1) h1 (by omega) le_rfl
        have hmin : min H (dist (r.posAt w X) c) / lam ≤ dist (r.posAt w Y) c / lam :=
          (div_le_div_iff_of_pos_right hlpos).2 ((min_le_right _ _).trans hhigh)
        have chainP : ∀ l, ((∃ i : ℕ, l = L * lam ^ i) ∨ (∃ i : ℕ, l = H / lam ^ i)) →
            R / 3 ≤ l → l ≤ R → icvRay c (r.posAt w Y) l ∈ Cr (cfgAt r w) :=
          fun l hl a1 a2 => hchC w h1 h2 _ hxM l (hchl w h1 h2 l hl a1 a2)
        have hvL : L < dist (r.posAt w Y) c := by linarith [hua.1]
        by_cases hvH : H < dist (r.posAt w Y) c
        · have h' := hfin w h1 h2 Y D hD hDx H hvH hHwin.1 (scc_pc_C hcw hHpos.le
            (chainP H (Or.inr ⟨0, by simp⟩) hHwin.1 hHwin.2))
          have h'' : min H (dist (r.posAt w X) c) / lam < H :=
            lt_of_le_of_lt ((div_le_div_iff_of_pos_right hlpos).2 (min_le_left _ _))
              (div_lt_self hHpos hl1)
          linarith
        · push_neg at hvH
          have hvpos : 0 < dist (r.posAt w Y) c := by linarith
          obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hvpos).2 hvH) hl1
          have hpk : 0 < lam ^ k := pow_pos hlpos k
          have hA : dist (r.posAt w Y) c ≤ H / lam ^ k := by
            rw [le_div_iff₀ hpk, mul_comm]; exact (le_div_iff₀ hvpos).1 hk1
          have hB : H / lam ^ (k + 1) < dist (r.posAt w Y) c := by
            rw [div_lt_iff₀ (pow_pos hlpos _), mul_comm]; exact (div_lt_iff₀ hvpos).1 hk2
          have hmk : H / lam ^ (k + 1) = H / lam ^ k / lam := by rw [pow_succ, div_div]
          have hm0 : 0 ≤ H / lam ^ (k + 1) := div_nonneg hHpos.le (pow_pos hlpos _).le
          have hmH : H / lam ^ (k + 1) ≤ H := div_le_self hHpos.le (one_le_pow₀ hlam1)
          have hvm : dist (r.posAt w Y) c / lam ≤ H / lam ^ (k + 1) := by
            rw [hmk]; exact (div_le_div_iff_of_pos_right hlpos).2 hA
          by_cases hmR : R / 3 ≤ H / lam ^ (k + 1)
          · rcases lt_or_eq_of_le hA with hA' | hA'
            · have h' := hfin w h1 h2 Y D hD hDx _ hB hmR (scc_pc_C hcw hm0
                (chainP _ (Or.inr ⟨k + 1, rfl⟩) hmR (hmH.trans hHwin.2)))
              have h'' : dist (r.posAt w Y) c / lam < H / lam ^ (k + 1) := by
                rw [hmk]; exact (div_lt_div_iff_of_pos_right hlpos).2 hA'
              linarith
            · have h' := hfin w h1 h2 Y D hD hDx ((dist (r.posAt w Y) c + H / lam ^ (k + 1)) / 2)
                (by linarith) (by linarith) (scc_pc_mid hcw hxc dist_nonneg hm0
                  (chainP _ (Or.inr ⟨k, hA'⟩) (hmR.trans hB.le) (hvH.trans hHwin.2))
                  (chainP _ (Or.inr ⟨k + 1, rfl⟩) hmR (hmH.trans hHwin.2)))
              linarith
          · push_neg at hmR
            have h' := hfin w h1 h2 Y D hD hDx (R / 3) (by linarith [hLwin.1]) le_rfl
              (scc_pc_E hcw (by linarith))
            linarith
      have J := scc_run hG r hF hP hc.symm hY (fun x y => min H y / lam < x) (sg := -1) (by simp)
        (fun x x' y (h : min H y / lam < x) (h' : -1 * x' ≤ -1 * x) =>
          (show min H y / lam < x' by linarith))
        (fun x y y' (h : min H y / lam < x) (h' : -1 * y ≤ -1 * y') =>
          (show min H y' / lam < x from lt_of_le_of_lt
            ((div_le_div_iff_of_pos_right hlpos).2 (min_le_min_left H (by linarith))) h))
        (fun τ a1 a2 => by have := hmon X hX τ (τ + 1) a1 (by omega) (by omega); linarith)
        hstepB h1 (t - s) (by omega)
      rw [show s + (t - s) = t by omega] at J
      rcases J with J | J
      · left
        refine ⟨X, hX, ⟨Y, hY, hXY.symm⟩, fun k hk hkX => ?_⟩
        rw [hother X Y (Or.inl ⟨rfl, rfl⟩) k hk hkX, if_neg Bool.false_ne_true, hcs', ← J, hXq,
          hYq, hqal]
        exact ⟨rfl, le_mul_of_one_le_left dist_nonneg hlam1⟩
      · exfalso
        have J' : min H (dist (r.posAt t X) c) / lam < dist (r.posAt (t + 1) Y) c := J
        have hXt : dist qa c ≤ dist (r.posAt t X) c := by
          rw [← hXq]; exact hmon X hX t (t + 1) hst0 (by omega) le_rfl
        have hmn : dist qa c ≤ min H (dist (r.posAt t X) c) := le_min hua.2 hXt
        have h' := (div_le_div_iff_of_pos_right hlpos).2 hmn
        rw [hYq] at J'
        rw [hqal, mul_div_cancel_left₀ _ hlpos.ne'] at h'
        linarith
  · -- `dir = true`: Move All to SEC, the levels increase
    have hmon : ∀ j ∈ movers, ∀ τ τ', start ≤ τ → τ ≤ τ' → τ' ≤ t + 1 →
        dist (r.posAt τ j) c ≤ dist (r.posAt τ' j) c := fun j hj τ τ' a1 a2 a3 => by
      simpa using hmono j hj τ τ' a1 a2 a3
    have hext : ∀ w, start ≤ w → w ≤ t → ∀ Z, ∀ D ∈ cautiousDest (cfgAt r w)
        (movers.image (r.posAt w)) (Cr (cfgAt r w)) true (r.posAt w Z), D ≠ r.posAt w Z →
        ∀ k ∈ movers, dist (r.posAt w Z) c ≤ dist (r.posAt w k) c := by
      intro w h1 h2 Z D hD hDx k hk
      obtain ⟨-, hfar⟩ := (icv_dest_segment_spec hD).2 hDx
      rw [if_pos rfl] at hfar
      have h' := hfar _ (Finset.mem_image_of_mem _ hk)
      rwa [(hWf w h1 h2).2.1] at h'
    have hfin : ∀ w, start ≤ w → w ≤ t → ∀ Z, ∀ D ∈ cautiousDest (cfgAt r w)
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
    rcases eq_or_lt_of_le hlam1 with hl1 | hl1
    · -- `λ = 1`
      have hl1' : lam = 1 := hl1.symm
      have hstepC : ∀ Z W : Fin 6, (Z = X ∧ W = Y ∨ Z = Y ∧ W = X) → ∀ w, start ≤ w → w ≤ t →
          ∀ D ∈ cautiousDest (cfgAt r w) (movers.image (r.posAt w)) (Cr (cfgAt r w)) true
            (r.posAt w Z), D ≠ r.posAt w Z → dist D c ≤ max L (dist (r.posAt w W) c) := by
        intro Z W hZW w h1 h2 D hD hDx
        obtain ⟨hZm, hWm, -⟩ := hmemZ Z W hZW
        obtain ⟨hjob, hcw, hRw, -, -, hnc⟩ := hWf w h1 h2
        have hxM : r.posAt w Z ∈ movers.image (r.posAt w) := Finset.mem_image_of_mem _ hZm
        have hxc : r.posAt w Z ≠ c := hnc _ (hmemc w Z)
        have hlow := hext w h1 h2 Z D hD hDx W hWm
        have hWH : dist (r.posAt w W) c ≤ H :=
          (hmon W hWm w (t + 1) h1 (by omega) le_rfl).trans (hfinlev W hWm).2
        by_cases huL : dist (r.posAt w Z) c < L
        · have h' := hfin w h1 h2 Z D hD hDx L huL hLwin.2 (scc_pc_C hcw hL0.le
            (hchC w h1 h2 _ hxM L (hchl w h1 h2 L (Or.inl ⟨0, by simp⟩) hLwin.1 hLwin.2)))
          exact h'.trans (le_max_left _ _)
        · push_neg at huL
          rcases lt_or_eq_of_le hlow with hlt | heq
          · obtain ⟨f, hf⟩ : ∃ f, f = Function.update (r.posAt w) Z
                (icvRay c (r.posAt w Z) (dist (r.posAt w W) c)) := ⟨_, rfl⟩
            have hT1 := hCOMP hl1' w h1 h2 Z W hZW _ (huL.trans hlow) hWH rfl
            rw [← hf] at hT1
            have hlag : Finset.univ.image f ∈
                sixLaggard (cfgAt r w) (movers.image (r.posAt w)) true := by
              refine ⟨?_, pcritRe (r.posAt w) f, ?_, ?_, ?_⟩
              · have hT2 := hT1
                rw [← (hpre w h1 h2).1] at hT2
                exact hT2.1
              · unfold cfgAt
                rw [Finset.image_image]
                exact Finset.image_congr (fun k _ => (pcritRe_apply (hIt w h2) _ k).symm)
              · intro x hx hxM'
                obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
                have hk : k ∉ movers := fun h => hxM' (Finset.mem_image_of_mem _ h)
                rw [pcritRe_apply (hIt w h2), hf, Function.update_apply,
                  if_neg (fun h => hk (by rw [h]; exact hZm))]
              · intro x hx
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
                rw [pcritRe_apply (hIt w h2), hcw]
                by_cases hkZ : k = Z
                · rw [hkZ, hf, Function.update_apply, if_pos rfl]
                  refine ⟨⟨_, div_nonneg dist_nonneg dist_nonneg, rfl⟩, fun _ => ?_⟩
                  rw [if_pos rfl, icv_ray_dist_c hxc dist_nonneg]
                  refine ⟨fun y hy => ?_, hlt, r.posAt w W, Finset.mem_image_of_mem _ hWm, le_rfl⟩
                  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy
                  exact hext w h1 h2 Z D hD hDx k' hk'
                · rw [hf, Function.update_apply, if_neg hkZ]
                  exact ⟨⟨1, zero_le_one, by rw [one_smul, add_sub_cancel]⟩, fun h => absurd rfl h⟩
            have hZ'T : icvRay c (r.posAt w Z) (dist (r.posAt w W) c) ∈ Finset.univ.image f :=
              Finset.mem_image.2 ⟨Z, Finset.mem_univ _, by rw [hf, Function.update_apply, if_pos rfl]⟩
            have h' := hfin w h1 h2 Z D hD hDx _ hlt (hWH.trans hHwin.2)
              (scc_pc_C hcw dist_nonneg (hlagC w h1 h2 _ hlag _ hZ'T))
            exact h'.trans (le_max_right _ _)
          · exact (hEQ hl1' w h1 h2 Z W hZW heq (huL.trans heq.le) hWH).elim
      have hex : ∃ Z W : Fin 6, (Z = X ∧ W = Y ∨ Z = Y ∧ W = X) ∧
          dist (r.posAt t Z) c < dist (r.posAt (t + 1) Z) c := by
        by_cases hXt : dist (r.posAt t X) c < dist (r.posAt (t + 1) X) c
        · exact ⟨X, Y, Or.inl ⟨rfl, rfl⟩, hXt⟩
        by_cases hYt : dist (r.posAt t Y) c < dist (r.posAt (t + 1) Y) c
        · exact ⟨Y, X, Or.inr ⟨rfl, rfl⟩, hYt⟩
        exfalso
        push_neg at hXt hYt
        have eX := le_antisymm (hmon X hX t (t + 1) hst0 (by omega) le_rfl) hXt
        have eY := le_antisymm (hmon Y hY t (t + 1) hst0 (by omega) le_rfl) hYt
        refine hEQ hl1' t hst0 le_rfl X Y (Or.inl ⟨rfl, rfl⟩) ?_ ?_ ?_
        · rw [eX, eY, hall hl1' X hX, hall hl1' Y hY]
        · rw [eY]; exact (hfinlev Y hY).1
        · rw [eY]; exact (hfinlev Y hY).2
      obtain ⟨Z, W, hZW, hZlt⟩ := hex
      obtain ⟨hZm, hWm, hZWne⟩ := hmemZ Z W hZW
      have hZW' : W = X ∧ Z = Y ∨ W = Y ∧ Z = X := hZW.symm.imp And.symm And.symm
      have hlevZW : dist (r.posAt (t + 1) Z) c = dist (r.posAt (t + 1) W) c :=
        (hall hl1' Z hZm).trans (hall hl1' W hWm).symm
      by_cases hWs : r.posAt (t + 1) W = r.posAt s W
      · left
        refine ⟨Z, hZm, ⟨W, hWm, hZWne.symm⟩, fun k hk hkZ => ?_⟩
        rw [hother Z W hZW k hk hkZ, if_pos rfl, hcs', ← hWs]
        exact ⟨rfl, hlevZW.le⟩
      · right
        have J := scc_run hG r hF hP hc.symm hWm (fun x y => x ≤ max L y) (sg := 1) (by simp)
          (fun x x' y (h : x ≤ max L y) (h' : 1 * x' ≤ 1 * x) =>
            (show x' ≤ max L y by linarith))
          (fun x y y' (h : x ≤ max L y) (h' : 1 * y ≤ 1 * y') =>
            (show x ≤ max L y' from le_trans h (max_le_max le_rfl (by linarith))))
          (fun τ a1 a2 => by have := hmon Z hZm τ (τ + 1) a1 (by omega) (by omega); linarith)
          (hstepC W Z hZW') h1 (t - s) (by omega)
        rw [show s + (t - s) = t by omega] at J
        rcases J with J | J
        · exact absurd J hWs
        · have J' : dist (r.posAt (t + 1) W) c ≤ max L (dist (r.posAt t Z) c) := J
          have hℓ : dist (r.posAt (t + 1) W) c = L := by
            rcases le_max_iff.1 J' with h | h
            · exact le_antisymm h (hfinlev W hWm).1
            · exfalso; rw [← hlevZW] at h; linarith
          refine hchainF L (Or.inl ⟨0, by simp⟩) hLwin.1 hLwin.2 (fun k hk => ?_)
          rw [hall hl1' k hk, ← hall hl1' W hWm, hℓ]
    · -- `λ > 1`
      have hLl : L < lam * L := by nlinarith
      have hstepA : ∀ w, start ≤ w → w ≤ t → ∀ D ∈ cautiousDest (cfgAt r w)
          (movers.image (r.posAt w)) (Cr (cfgAt r w)) true (r.posAt w X), D ≠ r.posAt w X →
          dist D c < lam * max L (dist (r.posAt w Y) c) := by
        intro w h1 h2 D hD hDx
        obtain ⟨hjob, hcw, hRw, -, -, hnc⟩ := hWf w h1 h2
        have hxM : r.posAt w X ∈ movers.image (r.posAt w) := Finset.mem_image_of_mem _ hX
        have hxc : r.posAt w X ≠ c := hnc _ (hmemc w X)
        have hlow := hext w h1 h2 X D hD hDx Y hY
        have hvv : dist (r.posAt w Y) c ≤ dist qb c := by
          rw [← hYq]; exact hmon Y hY w (t + 1) h1 (by omega) le_rfl
        have chainP : ∀ l, ((∃ i : ℕ, l = L * lam ^ i) ∨ (∃ i : ℕ, l = H / lam ^ i)) →
            R / 3 ≤ l → l ≤ R → icvRay c (r.posAt w X) l ∈ Cr (cfgAt r w) :=
          fun l hl a1 a2 => hchC w h1 h2 _ hxM l (hchl w h1 h2 l hl a1 a2)
        have hmaxv : lam * dist (r.posAt w Y) c ≤ lam * max L (dist (r.posAt w Y) c) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hlpos.le
        have hmaxL : lam * L ≤ lam * max L (dist (r.posAt w Y) c) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hlpos.le
        have hluv : lam * dist (r.posAt w X) c ≤ lam * dist (r.posAt w Y) c :=
          mul_le_mul_of_nonneg_left hlow hlpos.le
        by_cases huL : dist (r.posAt w X) c < L
        · have h' := hfin w h1 h2 X D hD hDx L huL hLwin.2 (scc_pc_C hcw hL0.le
            (chainP L (Or.inl ⟨0, by simp⟩) hLwin.1 hLwin.2))
          linarith
        · push_neg at huL
          obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hL0).2 huL) hl1
          have hk1' : lam ^ k * L ≤ dist (r.posAt w X) c := (le_div_iff₀ hL0).1 hk1
          have hk2' : dist (r.posAt w X) c < lam ^ (k + 1) * L := (div_lt_iff₀ hL0).1 hk2
          have hm : lam ^ (k + 1) * L = lam * (lam ^ k * L) := by ring
          have hm0 : 0 ≤ lam ^ (k + 1) * L := (mul_pos (pow_pos hlpos _) hL0).le
          have hmL : L ≤ lam ^ (k + 1) * L := le_mul_of_one_le_left hL0.le (one_le_pow₀ hlam1)
          have hlu : lam * (lam ^ k * L) ≤ lam * dist (r.posAt w X) c :=
            mul_le_mul_of_nonneg_left hk1' hlpos.le
          by_cases hmR : lam ^ (k + 1) * L ≤ R
          · rcases lt_or_eq_of_le hk1' with hk1'' | hk1''
            · have h' := hfin w h1 h2 X D hD hDx _ hk2' hmR (scc_pc_C hcw hm0
                (chainP _ (Or.inl ⟨k + 1, by ring⟩) (hLwin.1.trans hmL) hmR))
              have h'' : lam * (lam ^ k * L) < lam * dist (r.posAt w X) c :=
                mul_lt_mul_of_pos_left hk1'' hlpos
              linarith
            · have h' := hfin w h1 h2 X D hD hDx ((dist (r.posAt w X) c + lam ^ (k + 1) * L) / 2)
                (by linarith) (by linarith) (scc_pc_mid hcw hxc dist_nonneg hm0
                  (chainP _ (Or.inl ⟨k, by rw [← hk1'']; ring⟩) (by linarith [hLwin.1])
                    (by linarith))
                  (chainP _ (Or.inl ⟨k + 1, by ring⟩) (hLwin.1.trans hmL) hmR))
              linarith
          · push_neg at hmR
            have huR : dist (r.posAt w X) c < R := by
              have := div_lt_self hHpos hl1
              linarith [hvb.2, hHwin.2]
            have h' := hfin w h1 h2 X D hD hDx R huR le_rfl (scc_pc_E hcw hRpos.le)
            linarith
      have J := scc_run hG r hF hP hc.symm hX (fun x y => x < lam * max L y) (sg := 1) (by simp)
        (fun x x' y (h : x < lam * max L y) (h' : 1 * x' ≤ 1 * x) =>
          (show x' < lam * max L y by linarith))
        (fun x y y' (h : x < lam * max L y) (h' : 1 * y ≤ 1 * y') =>
          (show x < lam * max L y' from lt_of_lt_of_le h
            (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) hlpos.le)))
        (fun τ a1 a2 => by have := hmon Y hY τ (τ + 1) a1 (by omega) (by omega); linarith)
        hstepA h1 (t - s) (by omega)
      rw [show s + (t - s) = t by omega] at J
      rcases J with J | J
      · left
        refine ⟨Y, hY, ⟨X, hX, hXY⟩, fun k hk hkY => ?_⟩
        rw [hother Y X (Or.inr ⟨rfl, rfl⟩) k hk hkY, if_pos rfl, hcs', ← J, hXq, hYq, hqal]
        exact ⟨rfl, le_mul_of_one_le_left dist_nonneg hlam1⟩
      · exfalso
        have J' : dist (r.posAt (t + 1) X) c < lam * max L (dist (r.posAt t Y) c) := J
        have hYt : dist (r.posAt t Y) c ≤ dist qb c := by
          rw [← hYq]; exact hmon Y hY t (t + 1) hst0 (by omega) le_rfl
        have hmx : max L (dist (r.posAt t Y) c) ≤ dist qb c := max_le hvb.1 hYt
        have h' := mul_le_mul_of_nonneg_left hmx hlpos.le
        rw [hXq, hqal] at J'
        linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
