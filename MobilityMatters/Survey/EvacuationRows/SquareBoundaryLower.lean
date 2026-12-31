module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.SquareBoundarySplit

@[expose] public section

/-!
# Two wireless robots on the boundary of the square: the lower bound `1 + x + d` (11 Nov 2026)

[Czyzowicz2015Wireless] Theorem 6, lower bound, with the source's case analysis repaired
(`proof/linear-search-rows.md`, "Theorem 6, lower bound: a gap and its repair"): the source
assumes a robot reaches `E = (1, 2x)` through its corner; a robot may go straight to `E`, and
then its corner is reached late, with the opposite corner still unvisited.

**The common run** (`common_run`).  For finitely many candidate exits `Q a`, the run with the
exit `Q z` discovered last agrees with every run `a` until `Q a` is first found, so it carries
the first-visit times `τ a` of all of them, and every robot at a time `t ≤ τ a` is at most
`T − t` from `Q a`.

**The cases** (`square_cases`): only the pairwise orders of the first visits of `A, B, C, D, E`.
-/

namespace MobilityMatters.Survey.EvacuationRows.SquareBoundaryLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows.Polygons
open MobilityMatters.Survey.EvacuationRows.Split
open MobilityMatters.Survey.EvacuationRows.SquareBoundarySplit
open MobilityMatters.Survey.EvacuationRows.TriangleBoundarySplit (moved)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. The common run -/

/-- **The common run.** For a finite nonempty type `ι` of candidate exits `Q a`, `k` robots
(`hk : 0 < k`), runs `run a i` and deadline `T`: every run starts all robots at `s` (`start`),
moves at speed at most `1` (`speed`), any two runs `a` and `b` agree at every time `s'` while
no robot has yet visited `Q a` in run `a` or `Q b` in run `b` (`agree`), and every robot `i`
visits `Q a` in run `a` at some time in `[0, T]` (`solve`). There is then a single run `ρ` and,
for each `a`, a first-visit time `τ a ≥ 0` with some robot at `Q a` at `τ a`, such that `ρ`
also starts at `s`, moves at speed at most `1`, and for every `a`, robot `i` and time `t` with
`0 ≤ t ≤ τ a`, `t + dist (ρ i t) (Q a) ≤ T`. -/
theorem common_run {ι : Type} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : 0 < k) (Q : ι → E)
    (run : ι → Fin k → ℝ → E) (s : E) (T : ℝ)
    (start : ∀ a i, run a i 0 = s) (speed : ∀ a i, SpeedBounded 1 (run a i))
    (agree : ∀ a b, ∀ s', 0 ≤ s' →
      (∀ j u, 0 ≤ u → u ≤ s' → run a j u ≠ Q a) →
      (∀ j u, 0 ≤ u → u ≤ s' → run b j u ≠ Q b) → ∀ i, run a i s' = run b i s')
    (solve : ∀ a i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ run a i t = Q a) :
    ∃ (ρ : Fin k → ℝ → E) (τ : ι → ℝ), (∀ i, ρ i 0 = s) ∧ (∀ i, SpeedBounded 1 (ρ i)) ∧
      (∀ a, 0 ≤ τ a ∧ ∃ i, ρ i (τ a) = Q a) ∧
      (∀ a i t, 0 ≤ t → t ≤ τ a → t + dist (ρ i t) (Q a) ≤ T) := by
  classical
  have hex : ∀ a, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run a i F = Q a) ∧
      ∀ i t, 0 ≤ t → run a i t = Q a → F ≤ t := fun a =>
    team_hit_spec hk (speed a) (fun i => by
      obtain ⟨t, ht0, -, ht⟩ := solve a i
      exact ⟨t, ht0, ht⟩)
  choose F hF0 hFhit hFmin using hex
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  -- the run `z` agrees with the run `a` until `F a`
  have hag : ∀ a i t, 0 ≤ t → t ≤ F a → run z i t = run a i t := by
    intro a i t ht0 htF
    have hlt : ∀ s', 0 ≤ s' → s' < F a → run z i s' = run a i s' := by
      intro s' hs0 hsF
      apply agree z a s' hs0
      · intro j u hu0 hus hu
        have := hFmin z j u hu0 hu
        have := hz a (Finset.mem_univ _)
        linarith
      · intro j u hu0 hus hu
        have := hFmin a j u hu0 hu
        linarith
    rcases htF.lt_or_eq with h | h
    · exact hlt t ht0 h
    · rcases ht0.lt_or_eq with h0 | h0
      · rw [h]
        exact agree_at_limit (speed z i) (speed a i) (by linarith) (fun s' hs0 hsF => hlt s' hs0 hsF)
      · rw [← h0, start, start]
  refine ⟨run z, F, fun i => start z i, fun i => speed z i, fun a => ⟨hF0 a, ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := hFhit a
    exact ⟨i, (hag a i (F a) (hF0 a) le_rfl).trans hi⟩
  · intro a i t ht0 htF
    obtain ⟨t', ht'0, ht'T, ht'⟩ := solve a i
    have hle : F a ≤ t' := hFmin a i t' ht'0 ht'
    have hsp := speed a i t t' ht0 (by linarith)
    rw [ht', one_mul] at hsp
    rw [hag a i t ht0 htF]
    linarith

/-! ## 2. The distances of the frame -/

section dists

variable (f : Fin 8) (x : ℝ)

/-- The distance from the start `pt f x 0` to `A = pt f 0 0` in frame `f` is `x`, provided
`hx0 : 0 ≤ x`. -/
theorem d_sA (hx0 : 0 ≤ x) : dist (pt f x 0) (pt f 0 0) = x := dist_pt_eq f hx0 (by ring)
/-- The distance from the start `pt f x 0` to `B = pt f 1 0` in frame `f` is `1 - x`, provided
`hx1 : x ≤ 1`. -/
theorem d_sB (hx1 : x ≤ 1) : dist (pt f x 0) (pt f 1 0) = 1 - x :=
  dist_pt_eq f (by linarith) (by ring)
/-- The distance from the start `pt f x 0` to `C = pt f 0 1` in frame `f` is
`Real.sqrt (1 + x ^ 2)`, for the given `x`. -/
theorem d_sC : dist (pt f x 0) (pt f 0 1) = Real.sqrt (1 + x ^ 2) := by
  rw [SquareBoundarySplit.dist_pt]; congr 1; ring
/-- The distance from the start `pt f x 0` to `D = pt f 1 1` in frame `f` is
`Real.sqrt ((1 - x) ^ 2 + 1)`, for the given `x`. -/
theorem d_sD : dist (pt f x 0) (pt f 1 1) = Real.sqrt ((1 - x) ^ 2 + 1) := by
  rw [SquareBoundarySplit.dist_pt]; congr 1; ring
/-- The distance from the start `pt f x 0` to `E = pt f 1 (2 * x)` in frame `f` is
`Real.sqrt ((1 - x) ^ 2 + 4 * x ^ 2)`, for the given `x`. -/
theorem d_sE : dist (pt f x 0) (pt f 1 (2 * x)) = Real.sqrt ((1 - x) ^ 2 + 4 * x ^ 2) := by
  rw [SquareBoundarySplit.dist_pt]; congr 1; ring
/-- The distance from `A = pt f 0 0` to `B = pt f 1 0` in frame `f` is `1`. -/
theorem d_AB : dist (pt f 0 0) (pt f 1 0) = 1 := dist_pt_eq f zero_le_one (by ring)
/-- The distance from `B = pt f 1 0` to `C = pt f 0 1` in frame `f` is `Real.sqrt 2`. -/
theorem d_BC : dist (pt f 1 0) (pt f 0 1) = Real.sqrt 2 := by rw [SquareBoundarySplit.dist_pt]; congr 1; ring
/-- The distance from `A = pt f 0 0` to `D = pt f 1 1` in frame `f` is `Real.sqrt 2`. -/
theorem d_AD : dist (pt f 0 0) (pt f 1 1) = Real.sqrt 2 := by rw [SquareBoundarySplit.dist_pt]; congr 1; ring
/-- The distance from `C = pt f 0 1` to `E = pt f 1 (2 * x)` in frame `f` is `dd x`, for the
given `x`. -/
theorem d_CE : dist (pt f 0 1) (pt f 1 (2 * x)) = dd x := by
  rw [SquareBoundarySplit.dist_pt]; unfold dd; congr 1; ring
/-- The distance from `B = pt f 1 0` to `E = pt f 1 (2 * x)` in frame `f` is `2 * x`, provided
`hx0 : 0 ≤ x`. -/
theorem d_BE (hx0 : 0 ≤ x) : dist (pt f 1 0) (pt f 1 (2 * x)) = 2 * x :=
  dist_pt_eq f (by linarith) (by ring)
/-- The distance from `A = pt f 0 0` to `E = pt f 1 (2 * x)` in frame `f` is
`Real.sqrt (1 + 4 * x ^ 2)`, for the given `x`. -/
theorem d_AE : dist (pt f 0 0) (pt f 1 (2 * x)) = Real.sqrt (1 + 4 * x ^ 2) := by
  rw [SquareBoundarySplit.dist_pt]; congr 1; ring
theorem d_CA : dist (pt f 0 1) (pt f 0 0) = 1 := dist_pt_eq f zero_le_one (by ring)

end dists

/-! ## 3. The inequalities -/

section ineqs

variable {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
include hx0 hx1

omit hx0 hx1 in
theorem s2_facts : 0 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ^ 2 = 2 :=
  ⟨Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num)⟩

theorem dd_le_s2 : dd x ≤ Real.sqrt 2 := by
  unfold dd; exact Real.sqrt_le_sqrt (by nlinarith)

/-- `√(1+x²) + √2 ≥ 1 + x + d` (equality at `x = 0`). -/
theorem J1 : 1 + x + dd x ≤ Real.sqrt (1 + x ^ 2) + Real.sqrt 2 := by
  obtain ⟨hs0, hs2⟩ := s2_facts
  set u := Real.sqrt (1 + x ^ 2)
  have hu2 : u ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hu1 : 1 ≤ u := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hu3 : u ≤ 1 + x ^ 2 / 2 := by
    rw [show 1 + x ^ 2 / 2 = Real.sqrt ((1 + x ^ 2 / 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs15 : Real.sqrt 2 < 3 / 2 := by nlinarith
  obtain ⟨-, hd2, -⟩ := dd_facts hx0 hx1
  have hd0 : 0 ≤ dd x := Real.sqrt_nonneg _
  -- `d ≤ u + (√2 − 1) − x`, squared
  have hR : 0 ≤ u + (Real.sqrt 2 - 1) - x := by linarith
  have key : dd x ^ 2 ≤ (u + (Real.sqrt 2 - 1) - x) ^ 2 := by
    rw [hd2]
    rcases le_total x (Real.sqrt 2 - 1) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu3) (sub_nonneg.mpr h)]
  have hle : dd x ≤ u + (Real.sqrt 2 - 1) - x := (pow_le_pow_iff_left₀ hd0 hR (by norm_num)).mp key
  linarith

theorem J2 : 1 + x + dd x ≤ Real.sqrt ((1 - x) ^ 2 + 1) + Real.sqrt 2 := by
  have := J1 hx0 hx1
  have : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt ((1 - x) ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

omit hx0 in
theorem J4 : 1 + x + dd x ≤ 2 - x + Real.sqrt 2 := by
  obtain ⟨hs0, hs2⟩ := s2_facts
  have : dd x ≤ (1 - 2 * x) + Real.sqrt 2 := by
    unfold dd
    rw [show (1 - 2 * x) + Real.sqrt 2 = Real.sqrt (((1 - 2 * x) + Real.sqrt 2) ^ 2) by
      rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

omit hx0 in
theorem sE_ge : 1 - x ≤ Real.sqrt ((1 - x) ^ 2 + 4 * x ^ 2) :=
  calc 1 - x = Real.sqrt ((1 - x) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)

omit hx0 hx1 in
theorem AE_ge : 1 ≤ Real.sqrt (1 + 4 * x ^ 2) :=
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)

theorem sC_ge : x ≤ Real.sqrt (1 + x ^ 2) := by
  rw [show x = Real.sqrt (x ^ 2) by rw [Real.sqrt_sq hx0]]
  exact Real.sqrt_le_sqrt (by nlinarith)

omit hx0 in
theorem s2_ge : 2 * x ≤ Real.sqrt 2 := by
  have : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  linarith

end ineqs

/-! ## 4. The cases -/

/-- **The case analysis**, on a common run of two robots with the first-visit times of
`A, B, C, D, E` (indices `0 … 4`). -/
theorem square_cases {k : ℕ} (hk : k = 2) {f : Fin 8} {x T : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (ρ : Fin k → ℝ → E) (τ : Fin 5 → ℝ)
    (Q : Fin 5 → E) (hQ : Q = ![pt f 0 0, pt f 1 0, pt f 0 1, pt f 1 1, pt f 1 (2 * x)])
    (start : ∀ i, ρ i 0 = pt f x 0) (speed : ∀ i, SpeedBounded 1 (ρ i))
    (hit : ∀ a, 0 ≤ τ a ∧ ∃ i, ρ i (τ a) = Q a)
    (bound : ∀ a i t, 0 ≤ t → t ≤ τ a → t + dist (ρ i t) (Q a) ≤ T) :
    1 + x + dd x ≤ T := by
  choose hτ0 v hv using hit
  -- the three principles
  have pB : ∀ a b, τ a ≤ τ b → τ a + dist (Q a) (Q b) ≤ T := fun a b h => by
    have := bound b (v a) (τ a) (hτ0 a) h; rwa [hv a] at this
  have pS : ∀ a, dist (pt f x 0) (Q a) ≤ τ a := fun a => by
    have := speed (v a) 0 (τ a) le_rfl (hτ0 a); rwa [start, hv a, one_mul, sub_zero] at this
  have pR : ∀ a b r, ρ r (τ a) = Q a → ρ r (τ b) = Q b → τ a ≤ τ b →
      τ a + dist (Q a) (Q b) ≤ τ b := fun a b r ha hb h => by
    have := speed r (τ a) (τ b) (hτ0 a) h; rw [ha, hb, one_mul] at this; linarith
  have q0 : Q 0 = pt f 0 0 := by rw [hQ]; rfl
  have q1 : Q 1 = pt f 1 0 := by rw [hQ]; rfl
  have q2 : Q 2 = pt f 0 1 := by rw [hQ]; rfl
  have q3 : Q 3 = pt f 1 1 := by rw [hQ]; rfl
  have q4 : Q 4 = pt f 1 (2 * x) := by rw [hQ]; rfl
  -- the distances
  have sA := d_sA f x hx0; have sB := d_sB f x (by linarith); have sC := d_sC f x
  have sD := d_sD f x; have sE := d_sE f x; have AB := d_AB f; have BC := d_BC f
  have AD := d_AD f; have CE := d_CE f x; have BE := d_BE f x hx0; have AE := d_AE f x
  have CA := d_CA f
  have hJ1 := J1 hx0 hx1; have hJ2 := J2 hx0 hx1; have hJ4 := J4 hx1
  have hsE := sE_ge hx1; have hAE := AE_ge (x := x); have hsC := sC_ge hx0 hx1
  have hs2 := s2_ge hx1; have hdd := dd_le_s2 hx0 hx1
  have hvA : ρ (v 0) (τ 0) = pt f 0 0 := (hv 0).trans q0
  have hvB : ρ (v 1) (τ 1) = pt f 1 0 := (hv 1).trans q1
  have hvC : ρ (v 2) (τ 2) = pt f 0 1 := (hv 2).trans q2
  have hvE : ρ (v 4) (τ 4) = pt f 1 (2 * x) := (hv 4).trans q4
  have pS0 := pS 0; have pS1 := pS 1; have pS2 := pS 2; have pS3 := pS 3; have pS4 := pS 4
  rw [q0, sA] at pS0; rw [q1, sB] at pS1; rw [q2, sC] at pS2; rw [q3, sD] at pS3
  rw [q4, sE] at pS4
  by_contra hcon
  push Not at hcon
  -- 1. `C` before `B`; 2. `D` before `A`
  have hBC : τ 1 < τ 2 := by
    by_contra h; push Not at h
    have := pB 2 1 h; rw [q2, q1, dist_comm, BC] at this; linarith
  have hAD : τ 0 < τ 3 := by
    by_contra h; push Not at h
    have := pB 3 0 h; rw [q3, q0, dist_comm, AD] at this
    have : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt ((1 - x) ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have tBC := pB 1 2 hBC.le; rw [q1, q2, BC] at tBC
  have tAD := pB 0 3 hAD.le; rw [q0, q3, AD] at tAD
  -- 3. one robot visits `A` and `B`
  by_cases hsame : v 0 = v 1
  · rcases le_total (τ 0) (τ 1) with h | h
    · have h1 := pR 0 1 (v 0) (hv 0) (by rw [hsame]; exact hv 1) h
      rw [q0, q1, AB] at h1; linarith
    · have h1 := pR 1 0 (v 1) (hv 1) (by rw [← hsame]; exact hv 0) h
      rw [q1, q0, dist_comm, AB] at h1; linarith
  -- 4. different robots
  have hother : ∀ r : Fin k, r = v 0 ∨ r = v 1 := by
    intro r
    have h0 := (v 0).isLt; have h1 := (v 1).isLt; have hr := r.isLt
    have hne : (v 0).val ≠ (v 1).val := fun h => hsame (Fin.ext h)
    rcases Nat.lt_or_ge r.val 1 with hlt | hge
    · rcases Nat.lt_or_ge (v 0).val 1 with h0' | h0'
      · left; exact Fin.ext (by omega)
      · right; exact Fin.ext (by omega)
    · rcases Nat.lt_or_ge (v 0).val 1 with h0' | h0'
      · right; exact Fin.ext (by omega)
      · left; exact Fin.ext (by omega)
  rcases le_total (τ 2) (τ 4) with hCE | hEC
  · -- (a) `C` first: `T ≥ τ C + d`
    have hT := pB 2 4 hCE
    rw [q2, q4, CE] at hT
    rcases hother (v 2) with hr | hr
    · rcases le_total (τ 0) (τ 2) with h | h
      · have := pR 0 2 (v 0) (hv 0) (by rw [← hr]; exact hv 2) h
        rw [q0, q2, dist_comm, CA] at this; linarith
      · have h1 := pR 2 0 (v 0) (by rw [← hr]; exact hv 2) (hv 0) h
        rw [q2, q0, CA] at h1; linarith
    · have := pR 1 2 (v 1) (hv 1) (by rw [← hr]; exact hv 2) hBC.le
      rw [q1, q2, BC] at this; linarith
  · -- (b) `E` first: `T ≥ τ E + d`
    have hT := pB 4 2 hEC
    rw [q4, q2, dist_comm, CE] at hT
    rcases hother (v 4) with hr | hr
    · rcases le_total (τ 0) (τ 4) with h | h
      · have := pR 0 4 (v 0) (hv 0) (by rw [← hr]; exact hv 4) h
        rw [q0, q4, AE] at this; linarith
      · have h1 := pR 4 0 (v 0) (by rw [← hr]; exact hv 4) (hv 0) h
        rw [q4, q0, dist_comm, AE] at h1; linarith
    · rcases le_total (τ 1) (τ 4) with h | h
      · have := pR 1 4 (v 1) (hv 1) (by rw [← hr]; exact hv 4) h
        rw [q1, q4, BE] at this; linarith
      · have h1 := pR 4 1 (v 1) (by rw [← hr]; exact hv 4) (hv 1) h
        rw [q4, q1, dist_comm, BE] at h1; linarith

/-! ## 5. The model -/

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
/-- A point of a side of the frame is on the boundary of the square. -/
theorem pt_exit (f : Fin 8) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hside : a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1) : SquareExit (pt f a b) := by
  refine ⟨pt_mem f ha0 ha1 hb0 hb1, ?_⟩
  rcases hside with rfl | rfl | rfl | rfl <;> fin_cases f <;>
    first
    | (refine ⟨0, ?_⟩; simp [pt, ax, ay, ux, uy, vx, vy]; done)
    | (refine ⟨1, ?_⟩; simp [pt, ax, ay, ux, uy, vx, vy]; done)

/-- **The lower bound on the deadline**: every algorithm of `square-boundary-two-wireless` that
solves its admitted instances has `startBound s ≥ 1 + x + d` at every admitted start. -/
theorem lower_startBound (alg : Models.model_square_boundary_two_wireless.Algo)
    (hsol : ∀ w : Models.model_square_boundary_two_wireless.World,
      Models.model_square_boundary_two_wireless.admits alg w →
      Models.model_square_boundary_two_wireless.Solves alg w)
    (w₀ : Models.model_square_boundary_two_wireless.World)
    (hw₀ : Models.model_square_boundary_two_wireless.admits alg w₀) :
    1 + startOffsetOf w₀.1 + dd (startOffsetOf w₀.1) ≤ alg.1.startBound w₀.1.start := by
  have hadmOld : Admissible Models.parts_square_boundary_two_wireless alg.val := alg.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadmOld
  have hk2 : alg.1.k = 2 := hk
  have hwf₀ : WellFormed Models.parts_square_boundary_two_wireless w₀.1 := w₀.2
  obtain ⟨hst, -, hD, -⟩ := sqFacts (P := Models.parts_square_boundary_two_wireless) rfl hwf₀
  obtain ⟨x, hx0, hx1, hsx⟩ := frame_start hst
  rw [startOffset_eq hD hst, xs_eq hsx hx0]
  set f := frameOf w₀.1.start with hfdef
  have hfaulty : w₀.1.faulty = ∅ :=
    Finset.card_eq_zero.mp (Nat.le_zero.mp (WellFormed.card_faulty (P := Models.parts_square_boundary_two_wireless) hwf₀))
  set Q : Fin 5 → E := ![pt f 0 0, pt f 1 0, pt f 0 1, pt f 1 1, pt f 1 (2 * x)] with hQ
  have hQex : ∀ a, SquareExit (Q a) := by
    intro a
    fin_cases a
    · exact pt_exit f le_rfl zero_le_one le_rfl zero_le_one (Or.inl rfl)
    · exact pt_exit f zero_le_one le_rfl le_rfl zero_le_one (Or.inr (Or.inl rfl))
    · exact pt_exit f le_rfl zero_le_one zero_le_one le_rfl (Or.inl rfl)
    · exact pt_exit f zero_le_one le_rfl zero_le_one le_rfl (Or.inr (Or.inl rfl))
    · exact pt_exit f zero_le_one le_rfl (by linarith) (by linarith) (Or.inr (Or.inl rfl))
  have hwf : ∀ a, WellFormed Models.parts_square_boundary_two_wireless (moved w₀.1 (Q a)) := by
    intro a
    obtain ⟨h1, -, ⟨⟨hs, -⟩, hD', -⟩, h4, h5, h6, h7, h8⟩ := hwf₀
    exact ⟨h1, by show ({Q a} : Finset E).card = 1; simp, ⟨⟨hs, hQex a⟩, hD',
      Finset.mem_singleton_self _⟩, h4, h5, h6, h7, h8⟩
  let inst : Fin 5 → Models.model_square_boundary_two_wireless.World :=
    fun a => ⟨moved w₀.1 (Q a), hwf a⟩
  let run : Fin 5 → Fin alg.1.k → ℝ → E := fun a => alg.1.γ (inst a).1 alg.1.coins
  obtain ⟨ρ, τ, hρ0, hρs, hhit, hbound⟩ := common_run (k := alg.1.k) (by omega) Q run
    w₀.1.start (alg.1.startBound w₀.1.start)
    (fun a i => hstart _ (hwf a) _ i)
    (fun a i => hspeed _ (hwf a) i)
    (by
      intro a b s hs0 hna hnb i
      by_contra hne
      obtain ⟨j, u, hu0, hus, hfound⟩ :=
        CommOk.found_of_none (P := Models.parts_square_boundary_two_wireless) rfl
          (hcomm _ _ (hwf a) (hwf b)) (by simp [SameShape, moved]) alg.1.coins i s hne
      rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
      · exact hna j s' hs'0 (by linarith) hs'
      · exact hnb j s' hs'0 (by linarith) hs')
    (by
      intro a r
      have h : ∀ r : Fin alg.1.k, r.val ∉ (moved w₀.1 (Q a)).faulty →
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ alg.1.startBound w₀.1.start ∧
            ∃ e ∈ (moved w₀.1 (Q a)).exits, alg.1.γ (moved w₀.1 (Q a)) alg.1.coins r t = e :=
        hsol (inst a) hw₀
      obtain ⟨t, ht0, htT, e, he, het⟩ := h r (by simp [moved, hfaulty])
      have : e = Q a := by simpa [moved] using he
      exact ⟨t, ht0, htT, het.trans this⟩)
  exact square_cases hk2 hx0 hx1 ρ τ Q hQ (fun i => (hρ0 i).trans hsx) hρs hhit hbound

/-- The cost of an algorithm of `square-boundary-two-wireless` is its deadline at the start. -/
theorem cost_eq (alg : Models.model_square_boundary_two_wireless.Algo)
    (w : Models.model_square_boundary_two_wireless.World) :
    Models.model_square_boundary_two_wireless.cost alg w = alg.1.startBound w.1.start := by
  show alg.1.dist.expect (fun _ => measureOf Models.parts_square_boundary_two_wireless alg.1 w.1) = _
  rw [SearchDistribution.expect_const]
  rfl

/-- **[Czyzowicz2015Wireless] Theorem 6 (lower bound, with the case analysis repaired),
`square-boundary-two-wireless`** — `1 + x + √(1 + (1 − 2x)²)`, exactly as generated. -/
theorem obligation_lb_Czyzowicz2015Wireless_square_boundary_two_wireless_0 :
    Claims.evacuation.obligation_lb_Czyzowicz2015Wireless_square_boundary_two_wireless_0
      Models.model_square_boundary_two_wireless
      Models.model_square_boundary_two_wireless_assumptions := by
  intro alg hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have h1 := lower_startBound alg hsol w₀ hw₀
  rw [cost_eq]
  show 1 + startOffsetOf w₀.1 + Real.sqrt (1 + (1 - 2 * startOffsetOf w₀.1) ^ 2) - ε ≤ _
  unfold dd at h1
  linarith

/-- **The optimality row of `square-boundary-two-wireless`**: `1 + x + √(1 + (1 − 2x)²)` is
tight from every start. -/
theorem obligation_optimal_time_square_boundary_two_wireless :
    Claims.evacuation.obligation_optimal_time_square_boundary_two_wireless
      Models.model_square_boundary_two_wireless
      Models.model_square_boundary_two_wireless_assumptions :=
  ⟨obligation_Czyzowicz2015Wireless_square_boundary_two_wireless_0,
    obligation_lb_Czyzowicz2015Wireless_square_boundary_two_wireless_0⟩

#print axioms obligation_lb_Czyzowicz2015Wireless_square_boundary_two_wireless_0
#print axioms obligation_optimal_time_square_boundary_two_wireless

end MobilityMatters.Survey.EvacuationRows.SquareBoundaryLower
