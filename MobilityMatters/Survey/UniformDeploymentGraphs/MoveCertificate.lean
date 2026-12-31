module

public import MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolverN

@[expose] public section

/-! A local charge for actual traversals of the dynamic deployment solver. -/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.MoveCertificate

open MobilityMatters.Assemble.UniformDeployment
open DynamicSolver
open MobilityMatters.Survey.UniformDeploymentGraphs.Places

open scoped BigOperators

noncomputable section

variable (w : UInstance) (sch : USchedule w.k) (adv : UAdversary dyn w.n w.k)

/-- A successful edge traversal in one round, counted from the actual positions. -/
def traversed (t : ℕ) (i : Fin w.k) : ℕ :=
  if (cf w sch adv (t + 1)).pos i = (cf w sch adv t).pos i then 0 else 1

/-- The agents still away from their destinations at the beginning of a subphase. -/
def active (D : Fin w.k → ZMod w.n) (T : ℕ) : Finset (Fin w.k) :=
  Finset.univ.filter fun i => (cf w sch adv T).pos i ≠ D i

/-- Actual edge traversals in `len` rounds beginning at `T`. -/
def routeMoves (T len : ℕ) : ℕ :=
  ∑ s ∈ Finset.range len, ∑ i : Fin w.k, traversed w sch adv (T + s) i

/-- A settled agent stays settled, so subsequent rounds cannot charge it. -/
theorem settled_forever (hsync : ∀ t i, sch t i = true) (D : Fin w.k → ZMod w.n)
    (T : ℕ) (i : Fin w.k) (h : DepOK w sch adv D T i)
    (hp : (cf w sch adv T).pos i = D i) :
    ∀ s, DepOK w sch adv D (T + s) i ∧ (cf w sch adv (T + s)).pos i = D i := by
  intro s
  induction s with
  | zero => simpa using And.intro h hp
  | succ s ih =>
    have hstep := settled_step w sch adv hsync D (T + s) i ih.1 ih.2
    simpa [Nat.add_assoc] using And.intro hstep.1 hstep.2.1

/-- One subphase charges at most `n` traversals to each initially active agent.
The candidate-set hypothesis and distinct destinations bound the number of charges. -/
theorem subphase_moves_le (hsync : ∀ t i, sch t i = true)
    (D : Fin w.k → ZMod w.n) (hD : Function.Injective D) (T : ℕ)
    (C : Finset (ZMod w.n))
    (hok : ∀ i, DepOK w sch adv D T i)
    (hC : ∀ i, (cf w sch adv T).pos i ≠ D i → D i ∈ C) :
    routeMoves w sch adv T w.n ≤ w.n * C.card := by
  have hactive : (active w sch adv D T).card ≤ C.card := by
    have hsub : (active w sch adv D T).image D ⊆ C := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hC i (Finset.mem_filter.mp hi).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hD] at hcard
    exact hcard
  have hround : ∀ s, (∑ i : Fin w.k, traversed w sch adv (T + s) i) ≤
      (active w sch adv D T).card := by
    intro s
    calc
      _ ≤ ∑ i : Fin w.k, if i ∈ active w sch adv D T then 1 else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ active w sch adv D T
        · simp only [hi, if_true, traversed]; split <;> omega
        · have hp : (cf w sch adv T).pos i = D i := by
            simpa [active] using hi
          have hs := settled_forever w sch adv hsync D T i (hok i) hp
          have he : (cf w sch adv (T + s + 1)).pos i = (cf w sch adv (T + s)).pos i := by
            rw [show T + s + 1 = T + (s + 1) by omega, (hs (s + 1)).2, (hs s).2]
          simp [hi, traversed, he]
      _ = (active w sch adv D T).card := by simp
  unfold routeMoves
  calc
    _ ≤ ∑ _s ∈ Finset.range w.n, (active w sch adv D T).card :=
      Finset.sum_le_sum fun s _ => hround s
    _ = w.n * (active w sch adv D T).card := by simp
    _ ≤ w.n * C.card := Nat.mul_le_mul_left _ hactive

/-- The rounding error in halving costs at most one per subphase. -/
theorem csz_sum_potential (k m : ℕ) :
    (∑ j ∈ Finset.range m, csz k j) + 2 * csz k m ≤ 2 * k + m := by
  induction m with
  | zero => simp [csz]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h : 2 * csz k (m + 1) ≤ csz k m + 1 := by
      simp only [csz]
      omega
    omega

/-- Summed candidates are linear in the team size. -/
theorem csz_sum_le (k : ℕ) :
    (∑ j ∈ Finset.range (nSub k), csz k j) ≤ 3 * k := by
  have h := csz_sum_potential k (nSub k)
  have hc : nSub k ≤ k := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le).trans (by omega)
  omega

/-- Charge each actual splitting subphase using the solver's candidate invariant. -/
theorem phase_moves_le [NeZero w.n] (hn3 : 3 ≤ w.n) (hsync : ∀ t i, sch t i = true)
    (D : Fin w.k → ZMod w.n) (hD : Function.Injective D)
    (U : Finset (ZMod w.n)) (hU : U.card ≤ w.k) (hDU : ∀ i, D i ∈ U)
    (hD0 : ∀ i, DepOK w sch adv D (3 * w.n + 1) i)
    (hC0 : ∀ i, Cabs w sch adv (3 * w.n + 1) i = U)
    (j : ℕ) (hj : j ≤ nSub w.k) :
    routeMoves w sch adv (T2 w.n + j * w.n) w.n ≤ w.n * csz w.k j := by
  obtain ⟨x, C, hC, hinv⟩ := phases w sch adv hn3 hsync D U hU hDU hD0 hC0 j hj
  exact (subphase_moves_le w sch adv hsync D hD _ C (fun i => (hinv i).1)
    (fun i hi => ((hinv i).2 hi).2.2)).trans (Nat.mul_le_mul_left _ hC)

/-- All splitting subphases together cost at most `3*n*k`. -/
theorem phase_moves_sum_le [NeZero w.n] (hn3 : 3 ≤ w.n) (hsync : ∀ t i, sch t i = true)
    (D : Fin w.k → ZMod w.n) (hD : Function.Injective D)
    (U : Finset (ZMod w.n)) (hU : U.card ≤ w.k) (hDU : ∀ i, D i ∈ U)
    (hD0 : ∀ i, DepOK w sch adv D (3 * w.n + 1) i)
    (hC0 : ∀ i, Cabs w sch adv (3 * w.n + 1) i = U) :
    (∑ j ∈ Finset.range (nSub w.k), routeMoves w sch adv (T2 w.n + j * w.n) w.n)
      ≤ 3 * w.n * w.k := by
  calc
    _ ≤ ∑ j ∈ Finset.range (nSub w.k), w.n * csz w.k j := by
      apply Finset.sum_le_sum
      intro j hj
      exact phase_moves_le w sch adv hn3 hsync D hD U hU hDU hD0 hC0 j (Nat.le_of_lt (Finset.mem_range.mp hj))
    _ = w.n * (∑ j ∈ Finset.range (nSub w.k), csz w.k j) := by rw [Finset.mul_sum]
    _ ≤ w.n * (3 * w.k) := Nat.mul_le_mul_left _ (csz_sum_le w.k)
    _ = 3 * w.n * w.k := by ring

/-- Concatenate consecutive intervals. -/
theorem routeMoves_add (T a b : ℕ) :
    routeMoves w sch adv T (a + b) =
      routeMoves w sch adv T a + routeMoves w sch adv (T + a) b := by
  unfold routeMoves
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.add_assoc]

/-- Each agent can traverse at most one edge in each round. -/
theorem routeMoves_le (T len : ℕ) : routeMoves w sch adv T len ≤ len * w.k := by
  unfold routeMoves
  calc
    _ ≤ ∑ _s ∈ Finset.range len, w.k := by
      apply Finset.sum_le_sum
      intro s _
      calc
        _ ≤ ∑ _i : Fin w.k, 1 := by
          apply Finset.sum_le_sum
          intro i _
          simp only [traversed]
          split <;> omega
        _ = w.k := by simp
    _ = len * w.k := by simp

/-- Splitting the time interval into equal-sized subphases. -/
theorem routeMoves_blocks (T n m : ℕ) :
    routeMoves w sch adv T (m * n) =
      ∑ j ∈ Finset.range m, routeMoves w sch adv (T + j * n) n := by
  induction m with
  | zero => simp [routeMoves]
  | succ m ih =>
    rw [Nat.succ_mul, routeMoves_add, ih, Finset.sum_range_succ]

/-- Once the program has halted, every later interval has zero traversals. -/
theorem routeMoves_frozen (T len : ℕ) (h : ∀ i, (dec w sch adv T i).ph = .done) :
    routeMoves w sch adv T len = 0 := by
  unfold routeMoves traversed
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro i _
  have h1 := frozen w sch adv T h (T + s) (by omega) i
  have h2 := frozen w sch adv T h (T + s + 1) (by omega) i
  simp [h1.2, h2.2]

/-- Every finite prefix of the run has at most `10*n*k + k` traversals. -/
theorem dyn_moves_bound (hw : InstanceOk w) (hsync : ∀ t i, sch t i = true) (t : ℕ) :
    routeMoves w sch adv 0 t ≤ 10 * w.n * w.k + w.k := by
  obtain ⟨hn3, hk1, hkn, hinj⟩ := hw
  have hw' : InstanceOk w := ⟨hn3, hk1, hkn, hinj⟩
  haveI : NeZero w.n := ⟨by omega⟩
  by_cases hk2 : 2 ≤ w.k
  · obtain ⟨B, hB⟩ := decided w sch adv hw' hk2 hsync
    let D : Fin w.k → ZMod w.n := fun j => place (Hs w) B (w.start j)
    let U := (Hs w).image (place (Hs w) B)
    have hcard : U.card ≤ w.k := Finset.card_image_le.trans (Hs_card w hw').le
    have hmem : ∀ i, D i ∈ U := fun i =>
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hHs := Hs_card w hw'
    have hDin : Function.Injective D := by
      intro a b hab
      exact hinj (place_injOn (Hs w) (by omega) B
        (Finset.mem_image_of_mem _ (Finset.mem_univ a))
        (Finset.mem_image_of_mem _ (Finset.mem_univ b)) hab)
    have hD0 : ∀ i, DepOK w sch adv D (3 * w.n + 1) i := fun i => (hB i).1
    have hC0 : ∀ i, Cabs w sch adv (3 * w.n + 1) i = U := fun i => (hB i).2.2
    have hp := phase_moves_sum_le w sch adv hn3 hsync D hDin U hcard hmem hD0 hC0
    have hblocks := routeMoves_blocks w sch adv (T2 w.n) w.n (nSub w.k)
    have hpre := routeMoves_le w sch adv 0 (T2 w.n)
    have hlast := routeMoves_le w sch adv (Tend w.n w.k) 1
    have hbound : routeMoves w sch adv 0 (Tend w.n w.k + 1) ≤ 10 * w.n * w.k + w.k := by
      have heq : routeMoves w sch adv 0 (Tend w.n w.k + 1) =
          routeMoves w sch adv 0 (T2 w.n) +
          routeMoves w sch adv (T2 w.n) (nSub w.k * w.n) +
          routeMoves w sch adv (Tend w.n w.k) 1 := by
        rw [show Tend w.n w.k + 1 = (T2 w.n + nSub w.k * w.n) + 1 by rfl,
          routeMoves_add, routeMoves_add]
        simp [Tend]
      rw [heq, hblocks]
      simp only [T2] at hpre hp ⊢
      have hnk : w.k ≤ w.n * w.k := by nlinarith
      nlinarith
    obtain ⟨i₀, hfin⟩ := final w sch adv hn3 hk1 hsync D hDin U hcard hmem hD0 hC0
    by_cases ht : t ≤ Tend w.n w.k + 1
    · have he := routeMoves_add w sch adv 0 t (Tend w.n w.k + 1 - t)
      have he' : t + (Tend w.n w.k + 1 - t) = Tend w.n w.k + 1 := by omega
      rw [he'] at he
      omega
    · have ht' : Tend w.n w.k + 1 ≤ t := by omega
      have he := routeMoves_add w sch adv 0 (Tend w.n w.k + 1) (t - (Tend w.n w.k + 1))
      have hf := routeMoves_frozen w sch adv (Tend w.n w.k + 1) (t - (Tend w.n w.k + 1)) (fun i => (hfin i).1)
      simp only [Nat.zero_add, hf, add_zero] at he
      rw [show Tend w.n w.k + 1 + (t - (Tend w.n w.k + 1)) = t by omega] at he
      omega
  · have h0 : ∀ i, (dec w sch adv 0 i).ph = .done := by
      intro i; rw [dec_zero]; simp [initSt, hk2]
    have h := routeMoves_frozen w sch adv 0 t h0
    omega

/-- Actual position-change count for the solver that initially knows only `n`. -/
def routeMovesN (advN : UAdversary DynamicSolverN.dynN w.n w.k) (T len : ℕ) : ℕ :=
  ∑ s ∈ Finset.range len, ∑ i : Fin w.k,
    if (DynamicSolverN.cfN w sch advN (T + s + 1)).pos i =
       (DynamicSolverN.cfN w sch advN (T + s)).pos i then 0 else 1

/-- Simulation preserves the exact count, not merely an upper bound. -/
theorem routeMovesN_eq (advN : UAdversary DynamicSolverN.dynN w.n w.k)
    (hw : InstanceOk w) (hk2 : 2 ≤ w.k) (hsync : ∀ t i, sch t i = true) (T len : ℕ) :
    routeMovesN w sch advN T len = routeMoves w sch (DynamicSolverN.advD w sch advN) T len := by
  haveI : NeZero w.n := ⟨by have := hw.1; omega⟩
  unfold routeMovesN routeMoves traversed
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  rw [(DynamicSolverN.sim w sch advN hw hk2 hsync (T + s + 1)).1,
      (DynamicSolverN.sim w sch advN hw hk2 hsync (T + s)).1]

/-- All finite prefixes, for every adversary admitted by the existing `dynN` result. -/
theorem dynN_moves_bound (advN : UAdversary DynamicSolverN.dynN w.n w.k)
    (hw : InstanceOk w) (hk2 : 2 ≤ w.k) (hsync : ∀ t i, sch t i = true) (t : ℕ) :
    routeMovesN w sch advN 0 t ≤ 11 * w.k * w.n + 11 := by
  rw [routeMovesN_eq w sch advN hw hk2 hsync]
  have h := dyn_moves_bound w sch (DynamicSolverN.advD w sch advN) hw hsync t
  have hnk : w.k ≤ w.n * w.k := by have := hw.1; nlinarith
  nlinarith

end
end MobilityMatters.Survey.UniformDeploymentGraphs.MoveCertificate
