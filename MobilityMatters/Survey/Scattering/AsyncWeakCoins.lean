module

public import MobilityMatters.Survey.Scattering.AsyncWeakCoinModel

@[expose] public section

/-!
# [Lechine2019Asynchronous] Theorem 4 on the ASYNC coin runs (hub task #7066)

Variant `scattering/async-weak`, at `model_async_weak_coins` (`AsyncWeakCoinModel.lean`). Source: arXiv
1905.09177, Algorithm 3 and Theorem 4 (p. 13), proof pp. 13-15.

**Theorem 4 is false for Algorithm 3 as printed** (`theorem4_printed_fails`). For the repaired line 12
it is open here: neither proved nor refuted. The two survey rows ask for *some* algorithm, so they are
not refuted. They are proved by another algorithm in `AsyncWeakDense.lean` (#7070), not here.

## Status

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 13), line 12 as printed | `theorem4_printed_fails` | its NEGATION is PROVED (witness `squareStart`) |
| Theorem 4 (p. 13), line 12 repaired (our repair) | `Theorem4Repaired` | STATED ONLY (open here); a scheduler that seems to defeat it is known numerically only (#7070, notes 34240 to 34243) |
| row `obligation_Lechine2019Asynchronous_async_weak_0` | `Row0AtCoins` | PROVED in `AsyncWeakDense.lean` by another algorithm; here `row0_of_repaired` is PROVED (CONDITIONAL: `Theorem4Repaired`) |
| row `obligation_optimal_colours_async_weak` | `OptimalColoursAtCoins` | PROVED in `AsyncWeakDense.lean` by another algorithm; here `optimal_colours_of_repaired` is PROVED (CONDITIONAL: `Theorem4Repaired`) |
| a time bound for Algorithm 3 | none | NOT STATED: the source gives none; the row's time is `finite`, which asks nothing |

## Gaps of the source

* **G1** (line 12, p. 13; PROVED). `u` is the "smallest distance between H_i and another polygon or
  G". For a robot at the barycenter `G`, `H_i = {G}`, so `u = 0` and it never moves. Witness: two
  robots at the centre of a square and one on each corner. The centre is the barycenter for the mean
  of the vertices and for the centre of mass alike, by symmetry.
* **G2** (p. 15; numbers only, NOT FORMALISED). "Property S": a robot at rest that is not
  `θ`-farthest never becomes `θ`-farthest. It fails on the outer polygon, which no polygon encloses.
  Square `(±1, ±1)`, direction `(0.01, 1)`: only `(1, 1)` is farthest, at 1.01; a pair at `(-1, 1)`
  moves `u/3 = 1/3` outward and reaches 1.138 or 1.285.
* **G3** (line 15; by hand, NOT FORMALISED). The line uses `-θ`, not `θ + π`. If the scheduler turns
  the frame so that `GA` is the first axis, `θ = 0` and the four draws give two headings, both
  outward. The proof's inward choice ("theta-closer") does not exist.
* **G4** (inner polygons; by hand, NOT FORMALISED). Two robots at `(0, -1/2)` inside a square whose
  corners are stable, `θ = 0`, direction `(0, 1)`: they are farthest among the inner robots, and both
  headings go down. "At least one is making r go theta-further" fails.
* **G5** (by hand, NOT FORMALISED). "Successively apply the strategy to all theta in [0;pi[" is
  infinitely many steps and half of the directions, and "at most n times" is not argued. So the bound
  `p > 0` that Theorem 1 (p. 5) needs is not shown.
* **G6** (a reading). For collinear robots the polygon is a segment; the model takes its two ends as
  the border.

## The proof of G1

From a *stuck* start every robot computes the null move, whatever its frame, so no robot ever moves
(`posRun_stuck`), against any scheduler. In `squareStart` only the two robots at the centre share a
point. Their view is symmetric about 0, so `bary = 0` (`bary_symm`) and `u = 0`
(`reachPrinted_zero`). The serial scheduler is allowed, so the algorithm fails.
-/

namespace MobilityMatters.Survey.Scattering.AsyncWeakCoins

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane.AsyncCoinRuns
open MobilityMatters.Assemble.Plane.CoinRuns (Coin CoinOutcome coinLaw ProbOne)
open AsyncRigidBlindCoinModel (crowded twinWorld)
open AsyncWeakCoinModel

open Classical

noncomputable section

/-! ## A program that never leaves the start -/

/-- From `s` every robot computes the null move, whatever its frame. -/
def Stuck (A : CurveProgram .weak) {k : ℕ} (s : Config k) : Prop :=
  ∀ (fr : Frame) i τ, fr.origin = s i → A (cview .weak fr s i) τ = segCurve 0

/-- All robots are at the start `s`, and every pending move is the null move. -/
def Frozen {k : ℕ} (s : Config k) (S : CState k) : Prop :=
  S.pos = s ∧ ∀ i, match S.phase i with
    | .idle => True
    | .looked fr seen => fr.origin = s i ∧ seen = s
    | .moving _ fr γ _ _ => fr.origin = s i ∧ γ = segCurve 0

theorem toGlobal_zero (fr : Frame) (x : ℝ) : fr.toGlobal ((segCurve 0).1 x) = fr.origin := by
  simp [segCurve, segFun, Frame.toGlobal]

theorem frozen_step {A : CurveProgram .weak} {k : ℕ} {s : Config k} (h : Stuck A s)
    (ω : CoinOutcome k) (S : CState k) (hS : Frozen s S) (e : CEv k) : Frozen s (cstep A ω S e) := by
  have hS' := hS
  obtain ⟨hp, hph⟩ := hS
  cases e with
  | idle => exact ⟨hp, hph⟩
  | look i fr =>
    cases hi : S.phase i with
    | idle =>
      rw [cstep_look_idle A ω S fr hi]
      refine ⟨hp, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp [hp]
      · simpa [Function.update_of_ne hj] using hph j
    | looked _ _ => (simp only [cstep, hi]; exact hS')
    | moving _ _ _ _ _ => (simp only [cstep, hi]; exact hS')
  | compute i =>
    cases hi : S.phase i with
    | looked fr seen =>
      have hi' := hph i
      rw [hi] at hi'
      obtain ⟨ho, rfl⟩ := hi'
      rw [cstep_compute_looked A ω S hi]
      refine ⟨hp, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp [ho, h fr j _ ho]
      · simpa [Function.update_of_ne hj] using hph j
    | idle => (simp only [cstep, hi]; exact hS')
    | moving _ _ _ _ _ => (simp only [cstep, hi]; exact hS')
  | progress i x =>
    cases hi : S.phase i with
    | moving st fr γ x₀ τ =>
      have hi' := hph i
      rw [hi] at hi'
      obtain ⟨ho, rfl⟩ := hi'
      by_cases hx : x₀ ≤ x ∧ x ≤ 1
      · rw [cstep_progress_moving A ω S x hi hx.1 hx.2]
        refine ⟨?_, fun j => ?_⟩
        · show Function.update S.pos i _ = s
          rw [toGlobal_zero, ho, hp, Function.update_eq_self]
        · by_cases hj : j = i
          · subst hj; simp [ho]
          · simpa [Function.update_of_ne hj] using hph j
      · (simp only [cstep, hi, hx, ite_false]; exact hS')
    | idle => (simp only [cstep, hi]; exact hS')
    | looked _ _ => (simp only [cstep, hi]; exact hS')
  | arrive i =>
    cases hi : S.phase i with
    | moving st fr γ x₀ τ =>
      rw [cstep_arrive_moving A ω S hi]
      refine ⟨hp, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using hph j
    | idle => (simp only [cstep, hi]; exact hS')
    | looked _ _ => (simp only [cstep, hi]; exact hS')

/-- **From a stuck start no robot ever moves**, against every scheduler and every outcome. -/
theorem posRun_stuck {A : CurveProgram .weak} {k : ℕ} {s : Config k} (h : Stuck A s)
    (adv : CAdv k) (ω : CoinOutcome k) (t : ℕ) : posRun A adv s ω t = s := by
  have : Frozen s (crun A adv s ω t) := by
    induction t with
    | zero => exact ⟨rfl, fun _ => trivial⟩
    | succ t ih => rw [crun_succ]; exact frozen_step h ω _ ih _
  exact this.1

/-- A stuck start with a multiplicity is never scattered. -/
theorem stuck_fails {A : VisionAlgo} {k : ℕ} {s : Config (k + 1)} (h : Stuck A.program s)
    (hs : ¬ Function.Injective s) : ¬ model_async_weak_coins.Solves A ⟨k + 1, s⟩ := by
  intro hA
  obtain ⟨ω, T, hT⟩ := probOne_nonempty (hA (serialAdv k) (serial_allowed A s))
  have h1 : Function.Injective (posRun A.program (serialAdv k) s ω T) := hT.1
  rw [posRun_stuck h] at h1
  exact hs h1

/-! ## Line 12 as printed: robots at the barycenter never move -/

/-- A set symmetric about 0 has its barycenter at 0. -/
theorem bary_symm {S : Finset P} (h : ∀ x ∈ S, -x ∈ S) : bary S = 0 := by
  have hset : -(S : Set P) = S := by
    ext x
    constructor
    · intro hx; simpa using h _ hx
    · intro hx; exact h x hx
  have hh : ∀ x, x ∈ hull S → -x ∈ hull S := by
    intro x hx
    have : -x ∈ -hull S := by simpa using hx
    rw [hull, ← convexHull_neg, hset] at this
    exact this
  have hv : ∀ x ∈ verts S, -x ∈ verts S := by
    intro x hx
    rw [verts, Finset.mem_filter] at hx ⊢
    refine ⟨h x hx.1, hh x hx.2.1, ?_⟩
    intro a ha b hb hab
    have hab' : x ∈ openSegment ℝ (-a) (-b) := by
      obtain ⟨p, q, hp, hq, hpq, he⟩ := hab
      exact ⟨p, q, hp, hq, hpq, by rw [smul_neg, smul_neg, ← neg_add, he, neg_neg]⟩
    have := hx.2.2 (hh a ha) (hh b hb) hab'
    exact neg_eq_iff_eq_neg.1 this
  have hsum : ∑ v ∈ verts S, v = -∑ v ∈ verts S, v := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_bij' (fun x _ => -x) (fun x _ => -x) hv hv (by simp) (by simp) (by simp)
  have h0 : ∑ v ∈ verts S, v = 0 := by
    generalize ∑ v ∈ verts S, v = z at hsum
    ext a
    have := congrArg (fun v : P => v a) hsum
    simp only [PiLp.neg_apply] at this
    simp only [PiLp.zero_apply]
    linarith
  rw [bary, h0, smul_zero]

/-- **Line 12 as printed gives `u = 0`** to a robot at the centre of a symmetric set. -/
theorem reachPrinted_zero {S : Finset P} (h0 : (0 : P) ∈ S) (h : ∀ x ∈ S, -x ∈ S) :
    reachPrinted S = 0 := by
  have hb := bary_symm h
  have hr : ratio S 0 = 0 := by
    refine IsLeast.csInf_eq ⟨⟨le_rfl, 0, subset_convexHull ℝ _ h0, by simp [hb]⟩, fun l hl => hl.1⟩
  have hd0 : ∀ X Y, 0 ≤ setDist X Y := fun X Y =>
    Real.sInf_nonneg (by rintro d ⟨x, -, y, -, rfl⟩; exact dist_nonneg)
  have hz : setDist (shell S 0) {bary S} = 0 := by
    refine le_antisymm ?_ (hd0 _ _)
    refine Real.sInf_nonpos ?_
    rintro d ⟨x, ⟨y, -, rfl⟩, z, hz, rfl⟩
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simp [hr]
  refine le_antisymm ?_ (Real.sInf_nonneg ?_)
  · refine csInf_le ⟨0, ?_⟩ (Or.inr hz.symm)
    rintro d (⟨r, -, -, rfl⟩ | rfl) <;> exact hd0 _ _
  · rintro d (⟨r, -, -, rfl⟩ | rfl) <;> exact hd0 _ _

/-- Two robots at the centre of a square, one on each corner. -/
def squareStart : Config 6 :=
  ![0, 0, !₂[1, 1], !₂[-1, -1], !₂[-1, 1], !₂[1, -1]]

theorem toLocal_neg_of_origin (fr : Frame) (h : fr.origin = 0) (x : P) :
    fr.toLocal (-x) = -fr.toLocal x := by
  ext i
  simp [Frame.toLocal, h, Matrix.mulVec_neg]

theorem mem_visible {fr : Frame} {k : ℕ} {s : Config k} {i : Fin k} {x : P} :
    x ∈ visiblePositions .unlimited fr s i ↔ ∃ j, fr.toLocal (s j) = x := by
  simp only [visiblePositions, visibleRobots, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro (h | ⟨j, -, h⟩)
    · exact ⟨i, h.symm⟩
    · exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases hj : j = i
    · subst hj; exact Or.inl h.symm
    · exact Or.inr ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, by trivial⟩, h⟩

theorem mem_points {fr : Frame} {k : ℕ} {s : Config k} {i : Fin k} {x : P} :
    x ∈ points (cview .weak fr s i) ↔ ∃ j, fr.toLocal (s j) = x := by
  rw [← mem_visible (i := i)]
  simp only [points, cview, Multiplicity.observe, Finset.mem_image, Multiset.mem_toFinset]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy
  · intro h; exact ⟨_, ⟨x, h, rfl⟩, rfl⟩

/-- A robot alone on its point does not have the multiplicity bit. -/
theorem crowded_imp {fr : Frame} {k : ℕ} {s : Config k} {i : Fin k}
    (h : crowded (cview .weak fr s i) = true) : ∃ j, j ≠ i ∧ s j = s i := by
  by_contra hne
  push Not at hne
  have hinj : ∀ x y, fr.toLocal x = fr.toLocal y → x = y := fun x y hxy => by
    rw [← Frame.toGlobal_toLocal fr x, hxy, Frame.toGlobal_toLocal]
  have hc : (visiblePositions .unlimited fr s i).count (fr.toLocal (s i)) = 1 := by
    rw [visiblePositions, Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem]
    rw [Multiset.mem_map]
    rintro ⟨j, hj, he⟩
    rw [Finset.mem_val, visibleRobots, Finset.mem_filter] at hj
    exact hne j hj.2.1 (hinj _ _ he)
  simp only [crowded, cview, Multiplicity.observe, decide_eq_true_eq, Finset.mem_image,
    Prod.mk.injEq] at h
  obtain ⟨y, -, rfl, hy⟩ := h
  rw [Occupancy.ofCount_multiple] at hy
  exact hy hc

theorem square_neg (j : Fin 6) : ∃ j', squareStart j' = -squareStart j := by
  fin_cases j
  · exact ⟨0, by simp [squareStart]⟩
  · exact ⟨0, by simp [squareStart]⟩
  · exact ⟨3, by ext a; fin_cases a <;> simp [squareStart]⟩
  · exact ⟨2, by ext a; fin_cases a <;> simp [squareStart]⟩
  · exact ⟨5, by ext a; fin_cases a <;> simp [squareStart]⟩
  · exact ⟨4, by ext a; fin_cases a <;> simp [squareStart]⟩

theorem square_alone (i : Fin 6) (h : ∃ j, j ≠ i ∧ squareStart j = squareStart i) :
    squareStart i = 0 := by
  obtain ⟨j, hj, he⟩ := h
  have h0 := congrArg (fun v : P => v 0) he
  have h1 := congrArg (fun v : P => v 1) he
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd rfl hj
    | (exfalso; simp [squareStart] at h0 h1; done)
    | (exfalso; simp [squareStart] at h0 h1; linarith)

/-- With line 12 as printed, no robot of `squareStart` ever moves. -/
theorem square_stuck : Stuck (algorithm3 reachPrinted).program squareStart := by
  intro fr i τ ho
  show segCurve _ = segCurve 0
  congr 1
  unfold algorithm3
  split_ifs with hb hc
  · exfalso
    have hi : fr.origin = 0 := ho.trans (square_alone i (crowded_imp hb))
    have a : fr.toLocal (squareStart 0) = fr.toLocal (squareStart 2) :=
      Finset.card_le_one.1 hc _ (mem_points.2 ⟨0, rfl⟩) _ (mem_points.2 ⟨2, rfl⟩)
    have b : squareStart 0 = squareStart 2 := by
      rw [← Frame.toGlobal_toLocal fr (squareStart 0), a, Frame.toGlobal_toLocal]
    have := congrArg (fun v : P => v 0) b
    simp [squareStart] at this
  · have hi : fr.origin = 0 := ho.trans (square_alone i (crowded_imp hb))
    rw [reachPrinted_zero, zero_div, zero_smul]
    · exact mem_points.2 ⟨0, by simp [Frame.toLocal, hi, squareStart]⟩
    · intro x hx
      obtain ⟨j, rfl⟩ := mem_points.1 hx
      obtain ⟨j', hj'⟩ := square_neg j
      exact mem_points.2 ⟨j', by rw [hj', toLocal_neg_of_origin fr hi]⟩
  · rfl

/-- **Theorem 4 fails for line 12 as printed.** -/
theorem theorem4_printed_fails : ¬ Theorem4 reachPrinted := fun h =>
  stuck_fails (k := 5) square_stuck (fun hi => absurd (@hi 0 1 rfl) (by decide)) (h ⟨6, squareStart⟩)

/-! ## What stays open: the repaired theorem and the two rows -/

/-- **STATED ONLY**: Theorem 4 (p. 13) with line 12 repaired (our repair, not the paper's). Neither
proved nor refuted here; G2 to G5 say why the printed proof does not give it. -/
def Theorem4Repaired : Prop := Theorem4 reachRepaired

/-- **STATED ONLY**: the row `obligation_Lechine2019Asynchronous_async_weak_0` at the coin model. -/
def Row0AtCoins : Prop :=
  Claims.scattering.obligation_Lechine2019Asynchronous_async_weak_0
    model_async_weak_coins model_async_weak_coins_assumptions

/-- **STATED ONLY**: the row `obligation_optimal_colours_async_weak` at the coin model. -/
def OptimalColoursAtCoins : Prop :=
  Claims.scattering.obligation_optimal_colours_async_weak
    model_async_weak_coins model_async_weak_coins_assumptions

/-- CONDITIONAL: the repaired theorem would give the result row. -/
theorem row0_of_repaired (h : Theorem4Repaired) : Row0AtCoins :=
  ⟨algorithm3 reachRepaired, 0, ⟨twinWorld, trivial, trivial⟩, fun _ _ => le_rfl, trivial, trivial,
    fun w _ => h w⟩

/-- CONDITIONAL: the repaired theorem would give the optimality row; its lower half is empty at 0. -/
theorem optimal_colours_of_repaired (h : Theorem4Repaired) : OptimalColoursAtCoins :=
  ⟨row0_of_repaired h, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end

end MobilityMatters.Survey.Scattering.AsyncWeakCoins
