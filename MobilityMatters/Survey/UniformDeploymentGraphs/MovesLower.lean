module

public import MobilityMatters.Survey.UniformDeploymentGraphs.Proofs

@[expose] public section

/-!
# `Ω(kn)` moves for uniform deployment on rings (11 Nov 2026)

[Shibata2018Uniform] (as reported by [Shibata2022Almost], Section 2 and Table 1) and
[Shibata2022Almost], Theorem 3: when the agents start close together, uniform deployment (and
almost uniform deployment) needs `Ω(kn)` moves in all, for `k ≤ pn`.

**The argument** (`spread_lower`).  The `k` agents start on the nodes `0, 1, …, k-1` (the
*arc start*, `arcInstance n k`).  Take the synchronous run with no missing edge, which is
admissible in every variant, and the configuration in which the goal holds: ignoring one agent
`i₀` (any agent, for exact deployment), the agents are on distinct nodes of a uniform set `U`,
whose distinct nodes are at least `q = ⌊n/k⌋` apart clockwise (`UniformSet.far`).  An agent
that has changed node `c` times is within `c` edges of its home (`disp_le_changes`).  Let
`D = ⌊n/8⌋`.  The agents other than `i₀` that end within `D` of their homes end on nodes
`-D + a_i` with offsets `a_i ≤ k + 2D < n`; two of them end at least `q` apart, so
`i ↦ a_i / q` is injective on them and there are at most `(k + 2D)/q + 1 ≤ k/3 + 1` of them
(this uses `16k ≤ n`).  The other `≥ k/2` agents (`16 ≤ k`) each move more than `D ≥ n/8 - 1`
times: `kn ≤ 16 · moves`.

**What is proved.**

* `arc_moveBound_lower`: for every variant (`ax` arbitrary: directed or not, static or
  1-interval connected, synchronous or not, exact or almost), every algorithm that solves the arc
  start of `k` agents on a ring of `n` nodes with `16 ≤ k` and `16 k ≤ n`, and every move bound
  `m` of it: `k n ≤ 16 m`.  This is the **faithful** form: for **every** pair `(n, k)` in the
  range, not only for a family of instances the prover picks.
* `moves_lower_every_team` (and `_knowsN`): the same, read on the models' move measures.
* **Every ratio `p < 1`** (`spread_lower_general`, using also that every arc of `⌈n/k⌉` nodes
  holds a node of a uniform set, `UniformSet.hit`): `k (n - k)² ≤ 16 n m + 40 n²` for every team
  (`arc_moveBound_lower_general`), so `k n ≤ 16 r² m + 40 r² n` when `k ≤ (1 - 1/r) n`
  (`arc_moveBound_lower_ratio`, model forms `moves_lower_ratio`, `_knowsN`), and the
  **faithful shape** `NeedsOmegaTimeEveryTeam` (every size, every team `80 r² ≤ k ≤ (1-1/r) n`)
  on the generated models (`static_ring_moves_lower_everyTeam`,
  `dynamic_ring_almost_moves_lower_everyTeam`, `dynamic_ring_almost_knows_n_moves_lower_everyTeam`).
* The generated rows 5, 7, 16 and 18 of `verify/survey/uniform-deployment-graphs.md`, over the
  generated models, in the every-team shape the generator emits since 11 Nov 2026
  (`NeedsOmegaTimeEveryTeam`, `Formalization/TeamFromInstance.lean`); the weak growth shape
  (witnesses with teams `k = N + 16` growing with the size `n = 16 k`) is kept as
  `static_ring_moves_lower_weak`, `dynamic_ring_almost_moves_lower_weak`.  Not vacuous: `Solver.solver` (static rings, `≤ k (2n + 1)` moves),
  `DynamicSolver.dyn` (`≤ 10 n k + k` moves) and `DynamicSolverN.dynN` (`≤ 11 k n + 11` moves)
  solve every admitted instance of the respective models.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.MovesLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs
open MobilityMatters.Survey.UniformDeploymentGraphs.Models

open scoped BigOperators

/-! ## The arc start -/

/-- **The arc start**: `k` agents on the nodes `0, 1, …, k - 1` of a ring of `n` nodes. -/
abbrev arcInstance (n k : ℕ) : UInstance := ⟨n, k, fun i => ((i.val : ℕ) : ZMod n)⟩

theorem arcInstance_ok {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    InstanceOk (arcInstance n k) := by
  refine ⟨hn, hk, hkn, ?_⟩
  intro i j hij
  have hi : i.val < k := i.isLt
  have hj : j.val < k := j.isLt
  simp only [arcInstance, ZMod.natCast_eq_natCast_iff'] at hij
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
  exact Fin.ext hij

/-! ## Moves and displacement -/

/-- The node changes of agent `i` before step `t`. -/
def changes (alg : UAlgorithm) (dir : Direction) (w : UInstance) (sch : USchedule w.k)
    (adv : UAdversary alg w.n w.k) (i : Fin w.k) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t,
    if (run alg dir w sch adv (s + 1)).pos i = (run alg dir w sch adv s).pos i then 0 else 1

theorem changes_succ (alg : UAlgorithm) (dir : Direction) (w : UInstance)
    (sch : USchedule w.k) (adv : UAdversary alg w.n w.k) (i : Fin w.k) (t : ℕ) :
    changes alg dir w sch adv i (t + 1) = changes alg dir w sch adv i t +
      if (run alg dir w sch adv (t + 1)).pos i = (run alg dir w sch adv t).pos i then 0 else 1 :=
  Finset.sum_range_succ _ _

/-- The moves of a run are the node changes of its agents. -/
theorem movesBy_eq_sum_changes (alg : UAlgorithm) (dir : Direction) (w : UInstance)
    (sch : USchedule w.k) (adv : UAdversary alg w.n w.k) (t : ℕ) :
    movesBy alg dir w sch adv t = ∑ i, changes alg dir w sch adv i t := by
  unfold movesBy changes
  exact Finset.sum_comm

/-- In a step an agent stays, or moves one edge either way. -/
theorem pos_step (alg : UAlgorithm) (dir : Direction) (w : UInstance)
    (sch : USchedule w.k) (adv : UAdversary alg w.n w.k) (i : Fin w.k) (t : ℕ) :
    (run alg dir w sch adv (t + 1)).pos i = (run alg dir w sch adv t).pos i ∨
      (run alg dir w sch adv (t + 1)).pos i = (run alg dir w sch adv t).pos i + 1 ∨
      (run alg dir w sch adv (t + 1)).pos i = (run alg dir w sch adv t).pos i - 1 := by
  simp only [run, Conf.next]
  split_ifs
  · exact moveResult_cases _ _ _ _
  · exact Or.inl rfl

/-- **The displacement is at most the node changes**: after `t` steps agent `i` is `z` edges
from its home, `|z|` at most its node changes. -/
theorem disp_le_changes (alg : UAlgorithm) (dir : Direction) (w : UInstance)
    (sch : USchedule w.k) (adv : UAdversary alg w.n w.k) (i : Fin w.k) :
    ∀ t, ∃ z : ℤ, z.natAbs ≤ changes alg dir w sch adv i t ∧
      (run alg dir w sch adv t).pos i = w.start i + (z : ZMod w.n)
  | 0 => ⟨0, by simp [changes], by simp [run, initConf]⟩
  | t + 1 => by
    obtain ⟨z, hz, hp⟩ := disp_le_changes alg dir w sch adv i t
    rw [changes_succ]
    by_cases h : (run alg dir w sch adv (t + 1)).pos i = (run alg dir w sch adv t).pos i
    · rw [if_pos h, h]
      exact ⟨z, by omega, hp⟩
    · rw [if_neg h]
      rcases pos_step alg dir w sch adv i t with h' | h' | h'
      · exact absurd h' h
      · refine ⟨z + 1, ?_, by rw [h', hp]; push_cast; ring⟩
        have := Int.natAbs_add_le z 1
        simp only [Int.natAbs_one] at this
        omega
      · refine ⟨z - 1, ?_, by rw [h', hp]; push_cast; ring⟩
        have := Int.natAbs_sub_le z 1
        simp only [Int.natAbs_one] at this
        omega

/-! ## The counting -/

/-- **The spreading bound.**  `k` agents from the arc start, `16 ≤ k`, `16 k ≤ n`, displaced by
`z i`, ending (ignoring `i₀`) on distinct nodes of a uniform set: `k n ≤ 16 ∑ |z i|`. -/
theorem spread_lower {n k : ℕ} [NeZero n] (hk : 16 ≤ k) (hkn : 16 * k ≤ n)
    (p : Fin k → ZMod n) (z : Fin k → ℤ)
    (hp : ∀ i, p i = ((i.val : ℕ) : ZMod n) + (z i : ZMod n))
    (i₀ : Fin k) (U : Finset (ZMod n)) (hU : UniformSet n k U)
    (hin : ∀ i, i ≠ i₀ → p i ∈ U) (hinj : ∀ i j, i ≠ i₀ → j ≠ i₀ → p i = p j → i = j) :
    k * n ≤ 16 * ∑ i, (z i).natAbs := by
  classical
  set D := n / 8 with hD
  set q := n / k with hq
  have hD8 : 8 * D ≤ n := by omega
  have hD8' : n < 8 * D + 8 := by omega
  have hqk : q * k ≤ n := Nat.div_mul_le_self n k
  have hqk' : n < q * k + k := by
    have h1 := Nat.div_add_mod n k
    have h2 := Nat.mod_lt n (show 0 < k by omega)
    rw [hq]; nlinarith [Nat.mul_comm (n / k) k]
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  set E := Finset.univ.erase i₀ with hE
  set S := E.filter (fun i => (z i).natAbs ≤ D) with hS
  set T := E.filter (fun i => ¬ (z i).natAbs ≤ D) with hT
  set m := (k + 2 * D) / q with hm
  have hEcard : E.card = k - 1 := by
    rw [hE, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hST : S.card + T.card = k - 1 := by
    rw [hS, hT, Finset.card_filter_add_card_filter_not, hEcard]
  have hSmem : ∀ i ∈ S, i ≠ i₀ ∧ (z i).natAbs ≤ D := by
    intro i hi
    rw [hS, Finset.mem_filter, hE, Finset.mem_erase] at hi
    exact ⟨hi.1.1, hi.2⟩
  -- the offsets
  let a : Fin k → ℕ := fun i => ((i.val : ℤ) + z i + D).toNat
  have ha : ∀ i ∈ S, ((a i : ℕ) : ℤ) = (i.val : ℤ) + z i + D ∧ a i ≤ k + 2 * D := by
    intro i hi
    have hzi := (hSmem i hi).2
    have hil := i.isLt
    have h1 : -(D : ℤ) ≤ z i := by omega
    have h2 : z i ≤ D := by omega
    refine ⟨Int.toNat_of_nonneg (by omega), ?_⟩
    show ((i.val : ℤ) + z i + D).toNat ≤ k + 2 * D
    omega
  have hpa : ∀ i ∈ S, p i = ((a i : ℕ) : ZMod n) - (D : ZMod n) := by
    intro i hi
    rw [hp i]
    have : ((a i : ℕ) : ZMod n) = (((a i : ℕ) : ℤ) : ZMod n) := by simp
    rw [this, (ha i hi).1]
    push_cast; ring
  have hlt : k + 2 * D < n := by omega
  have key : ∀ i ∈ S, ∀ j ∈ S, a i < a j → a i / q < a j / q := by
    intro i hi j hj hij
    have hsub : p j - p i = ((a j - a i : ℕ) : ZMod n) := by
      rw [hpa i hi, hpa j hj, Nat.cast_sub hij.le]; ring
    have hval : (p j - p i).val = a j - a i := by
      rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt]
      have := (ha j hj).2
      omega
    have hne : p i ≠ p j := by
      intro h
      have := hinj i j (hSmem i hi).1 (hSmem j hj).1 h
      subst this
      exact lt_irrefl _ hij
    have hfar : q ≤ a j - a i := by
      rw [← hval]
      exact UniformSet.far hU (hin i (hSmem i hi).1) (hin j (hSmem j hj).1) hne
    have h3 : (a i + q) / q ≤ a j / q := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ (by omega)] at h3
    omega
  have hScard : S.card ≤ m + 1 := by
    have h := Finset.card_le_card_of_injOn (fun i => a i / q) (t := Finset.range (m + 1))
      (s := S) ?_ ?_
    · simpa using h
    · intro i hi
      have hi' : i ∈ S := by simpa using hi
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (ha i hi').2)
    · intro i hi j hj hij
      have hi' : i ∈ S := by simpa using hi
      have hj' : j ∈ S := by simpa using hj
      simp only at hij
      rcases lt_trichotomy (a i) (a j) with h | h | h
      · exact absurd hij (key i hi' j hj' h).ne
      · have : p i = p j := by rw [hpa i hi', hpa j hj', h]
        exact hinj i j (hSmem i hi').1 (hSmem j hj').1 this
      · exact absurd hij (key j hj' i hi' h).ne'
  -- `3 m ≤ k`
  have hm3 : 3 * m ≤ k := by
    have hmq : m * q ≤ k + 2 * D := Nat.div_mul_le_self _ _
    by_contra hcon
    have h1 : (k + 1) * q ≤ 3 * (k + 2 * D) := by
      have : (k + 1) * q ≤ (3 * m) * q := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have h2 : (k + 1) * q * k ≤ 3 * (k + 2 * D) * k := Nat.mul_le_mul_right _ h1
    have h3 : (k + 1) * (n + 1) ≤ (k + 1) * (q * k + k) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  -- the far agents
  have hTsum : T.card * (D + 1) ≤ ∑ i, (z i).natAbs := by
    have h1 : T.card • (D + 1) ≤ ∑ i ∈ T, (z i).natAbs := by
      apply Finset.card_nsmul_le_sum
      intro i hi
      rw [hT, Finset.mem_filter] at hi
      omega
    rw [smul_eq_mul] at h1
    exact h1.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hT2 : k ≤ 2 * T.card := by omega
  calc k * n ≤ (2 * T.card) * (8 * (D + 1)) := Nat.mul_le_mul hT2 (by omega)
    _ = 16 * (T.card * (D + 1)) := by ring
    _ ≤ 16 * ∑ i, (z i).natAbs := Nat.mul_le_mul_left _ hTsum

/-- Both goals give the almost-uniform form: ignoring some agent, distinct nodes of a uniform
set. -/
theorem deployed_almost_form {g : GoalKind} {n k : ℕ} (hk : 1 ≤ k) {pos : Fin k → ZMod n}
    (h : Deployed g pos) : ∃ i₀ : Fin k, ∃ U, UniformSet n k U ∧ (∀ i, i ≠ i₀ → pos i ∈ U) ∧
      ∀ i j, i ≠ i₀ → j ≠ i₀ → pos i = pos j → i = j := by
  cases g with
  | exact =>
    obtain ⟨hinj, hU⟩ := h
    exact ⟨⟨0, hk⟩, _, hU, fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i),
      fun i j _ _ h => hinj h⟩
  | almost => exact h

/-! ## The lower bound, for every variant -/

/-- **`Ω(kn)` moves, every variant**: an algorithm that solves the arc start with `16 ≤ k`,
`16 k ≤ n` makes at least `kn / 16` moves in its synchronous run with no missing edge. -/
theorem arc_moves_lower (ax : UDAxes) (alg : UAlgorithm) {n k : ℕ} (hk : 16 ≤ k)
    (hkn : 16 * k ≤ n) (hsol : USolves ax alg (arcInstance n k)) :
    ∃ t, k * n ≤ 16 * movesBy alg ax.direction (arcInstance n k) (syncSched k)
      (noAdv alg n k) t := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨t, hdone, -⟩ := hsol.2 (syncSched k) (noAdv alg n k) (syncSched_ok ax k)
    (noAdv_ok ax alg n k)
  refine ⟨t, ?_⟩
  obtain ⟨i₀, U, hU, hin, hinj⟩ := deployed_almost_form (show 1 ≤ k by omega) hdone
  choose z hz hp using fun i =>
    disp_le_changes alg ax.direction (arcInstance n k) (syncSched k) (noAdv alg n k) i t
  have h := spread_lower hk hkn _ z hp i₀ U hU hin hinj
  rw [movesBy_eq_sum_changes]
  exact h.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => hz i))

/-- **`Ω(kn)` moves, every variant, every move bound** (the faithful form): for every `n` and
every team `k` with `16 ≤ k` and `16 k ≤ n`, an algorithm that solves the arc start has no move
bound below `kn / 16`. -/
theorem arc_moveBound_lower (ax : UDAxes) (alg : UAlgorithm) {n k : ℕ} (hk : 16 ≤ k)
    (hkn : 16 * k ≤ n) (hsol : USolves ax alg (arcInstance n k)) {m : ℕ}
    (hm : MoveBound ax alg (arcInstance n k) m) : k * n ≤ 16 * m := by
  obtain ⟨t, ht⟩ := arc_moves_lower ax alg hk hkn hsol
  have := hm (syncSched k) (noAdv alg n k) (syncSched_ok ax k) (noAdv_ok ax alg n k) t
  omega

/-- The least move bound, when there is one. -/
theorem arc_instanceMoves_lower (ax : UDAxes) (alg : UAlgorithm) {n k : ℕ} (hk : 16 ≤ k)
    (hkn : 16 * k ≤ n) (hsol : USolves ax alg (arcInstance n k))
    (hb : ∃ m, MoveBound ax alg (arcInstance n k) m) :
    k * n ≤ 16 * instanceMoves ax alg (arcInstance n k) := by
  classical
  unfold instanceMoves
  rw [dif_pos hb]
  exact arc_moveBound_lower ax alg hk hkn hsol (Nat.find_spec hb)

/-- **`Ω(kn)` moves on the assembled model, for every team in the range** (the faithful form,
on the model's move measure): every algorithm, every `n`, every `k` with `16 ≤ k ≤ n / 16`:
if it solves the arc start, its moves there are unbounded or at least `kn / 16`. -/
theorem moves_lower_every_team (ax : UDAxes) (g : UDGoal) (alg : UAlgorithm) {n k : ℕ}
    (hk : 16 ≤ k) (hkn : 16 * k ≤ n) (hsol : (assemble ax g).Solves alg (arcInstance n k)) :
    ¬ (assemble ax g).movesBounded alg (arcInstance n k) ∨
      k * n ≤ 16 * (assemble ax g).moves alg (arcInstance n k) := by
  classical
  by_cases hb : ∃ m, MoveBound ax alg (arcInstance n k) m
  · right
    show k * n ≤ 16 * (if InstanceOk (arcInstance n k) then
      instanceMoves ax alg (arcInstance n k) else 0)
    rw [if_pos (arcInstance_ok (by omega) (by omega) (by omega))]
    exact arc_instanceMoves_lower ax alg hk hkn hsol hb
  · left; exact hb

/-- The same on the model of agents that know only `n` (`k ≥ 2`), the model of Theorem 4 of
[Shibata2022Almost]. -/
theorem moves_lower_every_team_knowsN (ax : UDAxes) (g : UDGoal) (alg : UAlgorithm) {n k : ℕ}
    (hk : 16 ≤ k) (hkn : 16 * k ≤ n)
    (hsol : ((assembleK ax .size g).excluding (teamAtLeast 2)).Solves alg (arcInstance n k)) :
    ¬ ((assembleK ax .size g).excluding (teamAtLeast 2)).movesBounded alg (arcInstance n k) ∨
      k * n ≤ 16 * ((assembleK ax .size g).excluding (teamAtLeast 2)).moves alg
        (arcInstance n k) := by
  classical
  by_cases hb : ∃ m, MoveBound ax (alg.knowing .size) (arcInstance n k) m
  · right
    show k * n ≤ 16 * (if InstanceOk (arcInstance n k) then
      instanceMoves ax (alg.knowing .size) (arcInstance n k) else 0)
    rw [if_pos (arcInstance_ok (by omega) (by omega) (by omega))]
    exact arc_instanceMoves_lower ax _ hk hkn hsol.1 hb
  · left; exact hb

/-! ## Every ratio `k ≤ p n`, `p < 1`

The bound above needs `16 k ≤ n`, since it only uses that the nodes of a uniform set are
`⌊n/k⌋` apart.  The sharper count uses the other half of `UniformSet`: every arc of `⌈n/k⌉`
nodes holds a node of the set (`UniformSet.hit`).  The arc of `n - k - 2D` nodes outside the
reach of the near agents then holds at least `(n - k - 2D) / ⌈n/k⌉` nodes of the set that no near
agent occupies, so at most `k - (n - k - 2D)/⌈n/k⌉` agents are near.  With `D = ⌊(n-k)/4⌋`:
`k (n - k)² ≤ 16 n · moves + 40 n²` for **every** team `1 ≤ k ≤ n` (`spread_lower_general`),
hence `k n ≤ 16 r² · moves + 40 r² n` whenever `k ≤ (1 - 1/r) n` (`arc_moveBound_lower_ratio`):
`Ω(kn)` for every constant `p < 1`, up to an additive `O(n)`. -/

/-- **Every arc of `⌈n/k⌉` nodes holds a node of a uniform set.** -/
theorem UniformSet.hit {n k : ℕ} [NeZero n] (hk : 1 ≤ k) {U : Finset (ZMod n)}
    (hU : UniformSet n k U) (x : ZMod n) :
    ∃ d : ℕ, d < (n + k - 1) / k ∧ x + (d : ZMod n) ∈ U := by
  have hne : U.Nonempty := by rw [← Finset.card_pos, hU.1]; omega
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image U (fun u => (u - x).val) hne
  obtain ⟨e, he1, heG, heU⟩ := (hU.2 u hu).2
  set a := (u - x).val with ha
  have han : a < n := ZMod.val_lt _
  have hux : u = x + (a : ZMod n) := by rw [ha, ZMod.natCast_zmod_val]; ring
  by_cases hlt : a + e < n
  · exfalso
    have hv : ((u + (e : ZMod n)) - x).val = a + e := by
      have : u + (e : ZMod n) - x = ((a + e : ℕ) : ZMod n) := by rw [hux]; push_cast; ring
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have := hmax _ heU
    rw [hv] at this
    omega
  · refine ⟨a + e - n, by omega, ?_⟩
    have : x + ((a + e - n : ℕ) : ZMod n) = u + (e : ZMod n) := by
      rw [hux, Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
    rw [this]; exact heU

/-- **The spreading bound, every team.**  `k` agents from the arc start, displaced by `z i`,
ending (ignoring `i₀`) on distinct nodes of a uniform set: `k (n - k)² ≤ 16 n ∑ |z i| + 40 n²`. -/
theorem spread_lower_general {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : Fin k → ZMod n) (z : Fin k → ℤ)
    (hp : ∀ i, p i = ((i.val : ℕ) : ZMod n) + (z i : ZMod n))
    (i₀ : Fin k) (U : Finset (ZMod n)) (hU : UniformSet n k U)
    (hin : ∀ i, i ≠ i₀ → p i ∈ U) (hinj : ∀ i j, i ≠ i₀ → j ≠ i₀ → p i = p j → i = j) :
    k * (n - k) ^ 2 ≤ 16 * n * ∑ i, (z i).natAbs + 40 * n ^ 2 := by
  classical
  have hn1 : 1 ≤ n := by omega
  set D := (n - k) / 4 with hD
  set L := k + 2 * D with hL
  set G := (n + k - 1) / k with hG
  set J := (n - L) / G with hJ
  have hG1 : 1 ≤ G := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hGk : G * k ≤ n + k - 1 := Nat.div_mul_le_self _ _
  have hLn : L ≤ n := by omega
  have hJG : J * G ≤ n - L := Nat.div_mul_le_self _ _
  have hJG' : n - L < J * G + G := by
    have h1 := Nat.div_add_mod (n - L) G
    have h2 := Nat.mod_lt (n - L) (show 0 < G by omega)
    rw [hJ]; nlinarith [Nat.mul_comm ((n - L) / G) G]
  set E := Finset.univ.erase i₀ with hE
  set S := E.filter (fun i => (z i).natAbs ≤ D) with hS
  set T := E.filter (fun i => ¬ (z i).natAbs ≤ D) with hT
  have hEcard : E.card = k - 1 := by
    rw [hE, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hST : S.card + T.card = k - 1 := by
    rw [hS, hT, Finset.card_filter_add_card_filter_not, hEcard]
  have hSmem : ∀ i ∈ S, i ≠ i₀ ∧ (z i).natAbs ≤ D := by
    intro i hi
    rw [hS, Finset.mem_filter, hE, Finset.mem_erase] at hi
    exact ⟨hi.1.1, hi.2⟩
  -- the offsets of the near agents
  let a : Fin k → ℕ := fun i => ((i.val : ℤ) + z i + D).toNat
  have ha : ∀ i ∈ S, ((a i : ℕ) : ℤ) = (i.val : ℤ) + z i + D ∧ a i < L := by
    intro i hi
    have hzi := (hSmem i hi).2
    have hil := i.isLt
    have h1 : -(D : ℤ) ≤ z i := by omega
    have h2 : z i ≤ D := by omega
    refine ⟨Int.toNat_of_nonneg (by omega), ?_⟩
    show ((i.val : ℤ) + z i + D).toNat < k + 2 * D
    omega
  have hpa : ∀ i ∈ S, p i = ((a i : ℕ) : ZMod n) - (D : ZMod n) := by
    intro i hi
    rw [hp i]
    have : ((a i : ℕ) : ZMod n) = (((a i : ℕ) : ℤ) : ZMod n) := by simp
    rw [this, (ha i hi).1]
    push_cast; ring
  -- the nodes of `U` beyond the reach of the near agents
  have hhit : ∀ j : ℕ, ∃ d : ℕ, d < G ∧
      (-(D : ZMod n)) + ((L + j * G : ℕ) : ZMod n) + (d : ZMod n) ∈ U :=
    fun j => UniformSet.hit hk hU _
  choose d hdG hdU using hhit
  let o : ℕ → ℕ := fun j => L + j * G + d j
  have ho : ∀ j < J, o j < n := by
    intro j hj
    have h1 := hdG j
    have h2 : (j + 1) * G ≤ J * G := Nat.mul_le_mul_right _ hj
    have h3 : (j + 1) * G = j * G + G := by ring
    show L + j * G + d j < n
    omega
  have hmono : ∀ j j', j < j' → o j < o j' := by
    intro j j' hjj
    have h1 := hdG j
    have h2 : (j + 1) * G ≤ j' * G := Nat.mul_le_mul_right _ hjj
    have h3 : (j + 1) * G = j * G + G := by ring
    show L + j * G + d j < L + j' * G + d j'
    omega
  let y : ℕ → ZMod n := fun j => ((o j : ℕ) : ZMod n) - (D : ZMod n)
  have hyU : ∀ j, y j ∈ U := by
    intro j
    have := hdU j
    have heq : y j = (-(D : ZMod n)) + ((L + j * G : ℕ) : ZMod n) + (d j : ZMod n) := by
      simp only [y, o]; push_cast; ring
    rw [heq]; exact this
  have hcast : ∀ b c : ℕ, b < n → c < n →
      (b : ZMod n) - (D : ZMod n) = (c : ZMod n) - (D : ZMod n) → b = c := by
    intro b c hb hc h
    have h' : (b : ZMod n) = (c : ZMod n) := sub_left_injective h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] at h'
    exact h'
  have hyinj : Set.InjOn y (Finset.range J) := by
    intro j hj j' hj' h
    have hj1 : j < J := by simpa using hj
    have hj2 : j' < J := by simpa using hj'
    have := hcast _ _ (ho j hj1) (ho j' hj2) h
    rcases lt_trichotomy j j' with hlt | hlt | hlt
    · exact absurd this (hmono j j' hlt).ne
    · exact hlt
    · exact absurd this (hmono j' j hlt).ne'
  have hdisj : Disjoint (S.image p) ((Finset.range J).image y) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 hx'
    rw [hpa i hi] at hj'
    have hai := (ha i hi).2
    have := hcast _ _ (ho j (Finset.mem_range.1 hj)) (by omega) hj'
    have hoL : L ≤ o j := by show L ≤ L + j * G + d j; omega
    omega
  have hpinj : Set.InjOn p S := fun i hi j hj h => hinj i j (hSmem i hi).1 (hSmem j hj).1 h
  have hcardU : S.card + J ≤ k := by
    have h1 : (S.image p ∪ (Finset.range J).image y).card ≤ U.card := by
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx; exact hin i (hSmem i hi).1
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact hyU j
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hpinj,
      Finset.card_image_of_injOn hyinj, Finset.card_range, hU.1] at h1
    exact h1
  -- the far agents
  have hTsum : T.card * (D + 1) ≤ ∑ i, (z i).natAbs := by
    have h1 : T.card • (D + 1) ≤ ∑ i ∈ T, (z i).natAbs := by
      apply Finset.card_nsmul_le_sum
      intro i hi
      rw [hT, Finset.mem_filter] at hi
      omega
    rw [smul_eq_mul] at h1
    exact h1.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hTJ : J + 1 ≤ T.card + 2 := by omega
  -- the arithmetic
  obtain ⟨e, he⟩ : ∃ e, n = k + e := ⟨n - k, by omega⟩
  have hnk : n - k = e := by omega
  rw [hnk]
  have h4D : e < 4 * (D + 1) := by omega
  have h4D' : 4 * (D + 1) ≤ n + 4 := by omega
  have hnL : e ≤ 2 * (n - L) := by omega
  have hA : n - L < (J + 1) * G := by
    have : (J + 1) * G = J * G + G := by ring
    omega
  have hGk2 : G * k ≤ 2 * n := by omega
  have h1 : k * e ≤ (J + 1) * (4 * n) :=
    calc k * e ≤ k * (2 * (n - L)) := Nat.mul_le_mul_left _ hnL
      _ ≤ k * (2 * ((J + 1) * G)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA.le)
      _ = 2 * (J + 1) * (G * k) := by ring
      _ ≤ 2 * (J + 1) * (2 * n) := Nat.mul_le_mul_left _ hGk2
      _ = (J + 1) * (4 * n) := by ring
  have h2 : k * e ^ 2 ≤ (T.card + 2) * (4 * n) * (4 * (D + 1)) := by
    have h3 : (J + 1) * (4 * n) ≤ (T.card + 2) * (4 * n) := Nat.mul_le_mul_right _ hTJ
    calc k * e ^ 2 = (k * e) * e := by ring
      _ ≤ ((T.card + 2) * (4 * n)) * (4 * (D + 1)) := Nat.mul_le_mul (h1.trans h3) h4D.le
  have h5 : (T.card + 2) * (4 * n) * (4 * (D + 1)) =
      16 * n * (T.card * (D + 1)) + 8 * n * (4 * (D + 1)) := by ring
  have h6 : 16 * n * (T.card * (D + 1)) ≤ 16 * n * ∑ i, (z i).natAbs :=
    Nat.mul_le_mul_left _ hTsum
  have h7 : 8 * n * (4 * (D + 1)) ≤ 40 * n ^ 2 := by
    have h8 : 8 * n * (4 * (D + 1)) ≤ 8 * n * (n + 4) := Nat.mul_le_mul_left _ h4D'
    have e1 : 8 * n * (n + 4) = 8 * n ^ 2 + 32 * n := by ring
    have e2 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    omega
  linarith

/-- **`Ω(kn)` moves for every team** (the faithful form, every variant): an algorithm that
solves the arc start of `k` agents on a ring of `n` nodes, with a move bound `m`, has
`k (n - k)² ≤ 16 n m + 40 n²`. -/
theorem arc_moveBound_lower_general (ax : UDAxes) (alg : UAlgorithm) {n k : ℕ}
    (hsol : USolves ax alg (arcInstance n k)) {m : ℕ}
    (hm : MoveBound ax alg (arcInstance n k) m) : k * (n - k) ^ 2 ≤ 16 * n * m + 40 * n ^ 2 := by
  have hn3 : 3 ≤ n := hsol.1.1
  have hk1 : 1 ≤ k := hsol.1.2.1
  have hkn : k ≤ n := hsol.1.2.2.1
  have : NeZero n := ⟨by omega⟩
  obtain ⟨t, hdone, -⟩ := hsol.2 (syncSched k) (noAdv alg n k) (syncSched_ok ax k)
    (noAdv_ok ax alg n k)
  obtain ⟨i₀, U, hU, hin, hinj⟩ := deployed_almost_form (show 1 ≤ k from hk1) hdone
  choose z hz hp using fun i =>
    disp_le_changes alg ax.direction (arcInstance n k) (syncSched k) (noAdv alg n k) i t
  have h := spread_lower_general (show 1 ≤ k from hk1) (show k ≤ n from hkn) _ z hp i₀ U hU hin
    hinj
  have hmv := hm (syncSched k) (noAdv alg n k) (syncSched_ok ax k) (noAdv_ok ax alg n k) t
  rw [movesBy_eq_sum_changes] at hmv
  have hsum : ∑ i, (z i).natAbs ≤ m := (Finset.sum_le_sum fun i _ => hz i).trans hmv
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _)

/-- **Theorem 3 of [Shibata2022Almost], every constant `p < 1`** (with `p = 1 - 1/r`): when
`k ≤ (1 - 1/r) n`, i.e. `n ≤ r (n - k)`, every move bound `m` of an algorithm that solves the arc
start has `k n ≤ 16 r² m + 40 r² n`: `m ≥ (k n - 40 r² n) / (16 r²)`, which is `Ω(kn)` once
`k ≥ 80 r²` (and then `k n ≤ 32 r² m`, `arc_moveBound_lower_ratio'`). -/
theorem arc_moveBound_lower_ratio (ax : UDAxes) (alg : UAlgorithm) {n k : ℕ} (r : ℕ)
    (hr : n ≤ r * (n - k)) (hsol : USolves ax alg (arcInstance n k)) {m : ℕ}
    (hm : MoveBound ax alg (arcInstance n k) m) : k * n ≤ 16 * r ^ 2 * m + 40 * r ^ 2 * n := by
  have hn3 : 3 ≤ n := hsol.1.1
  have hn : 0 < n := by omega
  have h := arc_moveBound_lower_general ax alg hsol hm
  have h2 : n ^ 2 ≤ r ^ 2 * (n - k) ^ 2 := by rw [← mul_pow]; exact Nat.pow_le_pow_left hr 2
  have h3 : k * n ^ 2 ≤ r ^ 2 * (16 * n * m + 40 * n ^ 2) := by
    calc k * n ^ 2 ≤ k * (r ^ 2 * (n - k) ^ 2) := Nat.mul_le_mul_left _ h2
      _ = r ^ 2 * (k * (n - k) ^ 2) := by ring
      _ ≤ r ^ 2 * (16 * n * m + 40 * n ^ 2) := Nat.mul_le_mul_left _ h
  have h4 : n * (k * n) ≤ n * (16 * r ^ 2 * m + 40 * r ^ 2 * n) := by
    calc n * (k * n) = k * n ^ 2 := by ring
      _ ≤ r ^ 2 * (16 * n * m + 40 * n ^ 2) := h3
      _ = n * (16 * r ^ 2 * m + 40 * r ^ 2 * n) := by ring
  exact Nat.le_of_mul_le_mul_left h4 hn

/-- The same with a team of at least `80 r²`: `k n ≤ 32 r² m`. -/
theorem arc_moveBound_lower_ratio' (ax : UDAxes) (alg : UAlgorithm) {n k : ℕ} (r : ℕ)
    (hr : n ≤ r * (n - k)) (hk : 80 * r ^ 2 ≤ k) (hsol : USolves ax alg (arcInstance n k))
    {m : ℕ} (hm : MoveBound ax alg (arcInstance n k) m) : k * n ≤ 32 * r ^ 2 * m := by
  have h := arc_moveBound_lower_ratio ax alg r hr hsol hm
  have h2 : 80 * r ^ 2 * n ≤ k * n := Nat.mul_le_mul_right _ hk
  nlinarith

/-- **Theorem 3 of [Shibata2022Almost] on the assembled model, every constant `p = 1 - 1/r < 1`,
every team** (the faithful form, on the model's move measure): every algorithm, every `n`, `k`
with `n ≤ r (n - k)`: if it solves the arc start, its moves there are unbounded or
`k n ≤ 16 r² · moves + 40 r² n`. -/
theorem moves_lower_ratio (ax : UDAxes) (g : UDGoal) (alg : UAlgorithm) {n k : ℕ} (r : ℕ)
    (hr : n ≤ r * (n - k)) (hsol : (assemble ax g).Solves alg (arcInstance n k)) :
    ¬ (assemble ax g).movesBounded alg (arcInstance n k) ∨
      k * n ≤ 16 * r ^ 2 * (assemble ax g).moves alg (arcInstance n k) + 40 * r ^ 2 * n := by
  classical
  by_cases hb : ∃ m, MoveBound ax alg (arcInstance n k) m
  · right
    show k * n ≤ 16 * r ^ 2 * (if InstanceOk (arcInstance n k) then
      instanceMoves ax alg (arcInstance n k) else 0) + 40 * r ^ 2 * n
    rw [if_pos hsol.1]
    unfold instanceMoves
    rw [dif_pos hb]
    exact arc_moveBound_lower_ratio ax alg r hr hsol (Nat.find_spec hb)
  · left; exact hb

/-- The same on the model of agents that know only `n` (`k ≥ 2`). -/
theorem moves_lower_ratio_knowsN (ax : UDAxes) (g : UDGoal) (alg : UAlgorithm) {n k : ℕ}
    (r : ℕ) (hr : n ≤ r * (n - k))
    (hsol : ((assembleK ax .size g).excluding (teamAtLeast 2)).Solves alg (arcInstance n k)) :
    ¬ ((assembleK ax .size g).excluding (teamAtLeast 2)).movesBounded alg (arcInstance n k) ∨
      k * n ≤ 16 * r ^ 2 * ((assembleK ax .size g).excluding (teamAtLeast 2)).moves alg
        (arcInstance n k) + 40 * r ^ 2 * n := by
  classical
  by_cases hb : ∃ m, MoveBound ax (alg.knowing .size) (arcInstance n k) m
  · right
    show k * n ≤ 16 * r ^ 2 * (if InstanceOk (arcInstance n k) then
      instanceMoves ax (alg.knowing .size) (arcInstance n k) else 0) + 40 * r ^ 2 * n
    rw [if_pos hsol.1.1]
    unfold instanceMoves
    rw [dif_pos hb]
    exact arc_moveBound_lower_ratio ax _ r hr hsol.1 (Nat.find_spec hb)
  · left; exact hb

/-! ## The generated shapes -/

/-- The witness of size `N`: `k = N + 16` agents on a ring of `16 k` nodes. -/
abbrev wN (N : ℕ) : UInstance := arcInstance (16 * (N + 16)) (N + 16)

theorem wN_ok (N : ℕ) : InstanceOk (wN N) := arcInstance_ok (by omega) (by omega) (by omega)

theorem wN_grow (N : ℕ) : N ≤ (N + 16) * (16 * (N + 16)) := by nlinarith

/-- **`Ω(kn)` moves on the assembled model**, the generated shape (the team of the witnesses
grows with `n`). -/
theorem needsOmegaTimeT_moves_assembled (ax : UDAxes) (g : UDGoal) :
    NeedsOmegaTimeT (assemble ax g).onMoves (fun w => (assemble ax g).team w *
      (assemble ax g).size w) := by
  intro alg hsol
  refine ⟨16, by norm_num, fun N => ⟨wN N, wN_ok N, trivial, wN_grow N, ?_⟩⟩
  rcases moves_lower_every_team ax g alg (n := 16 * (N + 16)) (k := N + 16) (by omega) le_rfl
      (hsol _ (wN_ok N) trivial) with h | h
  · exact Or.inl h
  · exact Or.inr (Nat.le_add_right_of_le h)

/-- The same on the model of agents that know only `n`. -/
theorem needsOmegaTimeT_moves_knowsN (ax : UDAxes) (g : UDGoal) :
    NeedsOmegaTimeT ((assembleK ax .size g).excluding (teamAtLeast 2)).onMoves
      (fun w => ((assembleK ax .size g).excluding (teamAtLeast 2)).team w *
        ((assembleK ax .size g).excluding (teamAtLeast 2)).size w) := by
  intro alg hsol
  have hadm : ((assembleK ax .size g).excluding (teamAtLeast 2)).onMoves.admits alg (wN 0) :=
    ⟨wN_ok 0, by show 2 ≤ 0 + 16; omega⟩
  refine ⟨16, by norm_num, fun N => ⟨wN N, ⟨wN_ok N, by show 2 ≤ N + 16; omega⟩, trivial,
    wN_grow N, ?_⟩⟩
  rcases moves_lower_every_team_knowsN ax g alg (n := 16 * (N + 16)) (k := N + 16) (by omega)
      le_rfl (hsol _ ⟨wN_ok N, by show 2 ≤ N + 16; omega⟩ trivial) with h | h
  · exact Or.inl h
  · exact Or.inr (Nat.le_add_right_of_le h)

/-! ## `dyn` on the move measure (the variant's own model) -/

/-- The traversal count of the certificate is the model's. -/
theorem movesBy_dyn (w : UInstance) (sch : USchedule w.k)
    (adv : UAdversary DynamicSolver.dyn w.n w.k) (t : ℕ) :
    movesBy DynamicSolver.dyn .undirected w sch adv t =
      MoveCertificate.routeMoves w sch adv 0 t := by
  unfold movesBy MoveCertificate.routeMoves MoveCertificate.traversed
  simp only [Nat.zero_add]

/-- **Every synchronous run of `dyn` makes at most `10 n k + k` traversals.** -/
theorem dyn_moveBound (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (w : UInstance) (hw : InstanceOk w) :
    MoveBound ax DynamicSolver.dyn w (10 * w.n * w.k + w.k) := by
  intro sch adv hsch _ t
  have hs : ∀ t i, sch t i = true := by
    unfold SchedOk at hsch; rw [hsync] at hsch; exact hsch
  rw [hdir, movesBy_dyn]
  exact MoveCertificate.dyn_moves_bound w sch adv hw hs t

/-- **`dyn` (agents that know `n` and `k`), `O(kn)` moves and `O(k log n)` bits**, on the
assembled model read on its moves. -/
theorem dyn_moves_claimT (ax : UDAxes) (hsync : ax.timing = .sync)
    (hdir : ax.direction = .undirected) (hgoal : ax.goal = .almost) (g : UDGoal) :
    ClaimT (assemble ax g).onMoves .finite .finite (.bigO fun w => w.k * Nat.log2 w.n)
      (.bigO fun w => w.k * w.n) := by
  classical
  refine ⟨DynamicSolver.dyn, 0, ⟨Solver.lbInstance 0, Solver.lbInstance_ok 0, trivial⟩, trivial,
    ⟨13, fun w hw => ?_⟩, ⟨⟨11, fun w hw => ?_⟩, fun w hw =>
      ⟨_, dyn_moveBound ax hsync hdir w hw.1⟩⟩,
      fun w hw => DynamicSolver.dyn_solves ax hsync hdir hgoal w hw.1⟩
  · show (if InstanceOk w then Nat.clog 2 (DynamicSolver.dyn.states w.n w.k) else 0) ≤ _
    have hw' : InstanceOk w := hw.1
    simp only [hw', ↓reduceIte]
    exact DynamicSolver.dyn_bits_le _ _ hw'.1 hw'.2.1 hw'.2.2.1
  · show (if InstanceOk w then instanceMoves ax DynamicSolver.dyn w else 0) ≤ _
    have hw' : InstanceOk w := hw.1
    simp only [hw', ↓reduceIte]
    refine (instanceMoves_le ax _ w (dyn_moveBound ax hsync hdir w hw')).trans ?_
    have := hw'.1
    nlinarith

/-! ## The weak growth shape (the rows' statements before 11 Nov 2026)

`NeedsOmegaTimeT` on the moves, whose witnesses the prover picks (teams `k = N + 16` growing
with the size `n = 16 k`).  Kept as lemmas; the rows are now stated for every team
(`NeedsOmegaTimeEveryTeam`, below). -/

/-- Row 5 in the weak shape, over `model_static_ring` read on its moves. -/
theorem static_ring_moves_lower_weak :
    NeedsOmegaTimeT model_static_ring.onMoves
      (fun w => model_static_ring.team w * model_static_ring.size w) :=
  needsOmegaTimeT_moves_assembled axes_static_ring familyGoal

/-- Row 16 in the weak shape, over the variant's own model. -/
theorem dynamic_ring_almost_moves_lower_weak :
    NeedsOmegaTimeT model_dynamic_ring_almost.onMoves
      (fun w => model_dynamic_ring_almost.team w * model_dynamic_ring_almost.size w) :=
  needsOmegaTimeT_moves_assembled axes_dynamic_ring_almost familyGoal

/-! ## The faithful shape: every size, every team of the class

`NeedsOmegaTimeT` lets the prover pick the instances, so a family with a fixed team (three
agents on adjacent nodes, `Ω(n)` moves) would meet `Ω(kn)` (the growth clause only asks
`k n → ∞`).  The survey's bound is a worst case **for every team** `k ≤ p n`.  The shape below
(proposed to the generator, `verify/survey/uniform-deployment-graphs.md`) asks it for every
size `n` and every team `k ≥ K` of the class `P` that has an admitted instance of that size and
team.  The class of [Shibata2022Almost], Theorem 3, is `k ≤ p n` for a constant `p < 1`; with
`p = 1 - 1/r` it is `ratioClass r : n ≤ r (n - k)`.  It cannot be dropped: at `k = n` the arc
start is already uniform. -/

-- `NeedsOmegaTimeEveryTeam` (every size, every team of the class) is defined in
-- `Formalization/TeamFromInstance.lean` (moved there on 11 Nov 2026, the generator's shape).

/-- The class `k ≤ (1 - 1/r) n`. -/
def ratioClass (r : ℕ) (w : UInstance) : Prop := w.n ≤ r * (w.n - w.k)

/-- **`Ω(kn)` moves for every team `80 r² ≤ k ≤ (1 - 1/r) n`**, on the assembled model read on
its moves (every variant). -/
theorem everyTeam_assembled (ax : UDAxes) (g : UDGoal) (r : ℕ) :
    NeedsOmegaTimeEveryTeam (assemble ax g).onMoves
      (fun w => (assemble ax g).team w * (assemble ax g).size w) (ratioClass r) := by
  intro alg hsol
  refine ⟨32 * r ^ 2 + 1, by omega, 80 * r ^ 2, fun n k hK ⟨w, hwn, hwk, hadm, hP⟩ => ?_⟩
  have hok : InstanceOk w := hadm
  have hn3 : 3 ≤ n := hwn ▸ hok.1
  have hk1 : 1 ≤ k := hwk ▸ hok.2.1
  have hkn : k ≤ n := hwn ▸ hwk ▸ hok.2.2.1
  have hr : n ≤ r * (n - k) := by
    have : w.n ≤ r * (w.n - w.k) := hP
    have hwn' : w.n = n := hwn
    have hwk' : w.k = k := hwk
    rwa [hwn', hwk'] at this
  have hadm' : InstanceOk (arcInstance n k) := arcInstance_ok hn3 hk1 hkn
  refine ⟨arcInstance n k, rfl, rfl, hadm', hr, ?_⟩
  rcases moves_lower_ratio ax g alg r hr (hsol _ hadm' hr) with h | h
  · exact Or.inl h
  · right
    show k * n ≤ (32 * r ^ 2 + 1) * (assemble ax g).moves alg (arcInstance n k) + _
    have h2 : 80 * r ^ 2 * n ≤ k * n := Nat.mul_le_mul_right _ hK
    have h3 : 32 * r ^ 2 * (assemble ax g).moves alg (arcInstance n k) ≤
        (32 * r ^ 2 + 1) * (assemble ax g).moves alg (arcInstance n k) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-- The same on the model of agents that know only `n` (`k ≥ 2`). -/
theorem everyTeam_knowsN (ax : UDAxes) (g : UDGoal) (r : ℕ) :
    NeedsOmegaTimeEveryTeam ((assembleK ax .size g).excluding (teamAtLeast 2)).onMoves
      (fun w => ((assembleK ax .size g).excluding (teamAtLeast 2)).team w *
        ((assembleK ax .size g).excluding (teamAtLeast 2)).size w) (ratioClass r) := by
  intro alg hsol
  refine ⟨32 * r ^ 2 + 1, by omega, 80 * r ^ 2, fun n k hK ⟨w, hwn, hwk, hadm, hP⟩ => ?_⟩
  have hok : InstanceOk w := hadm.1
  have hk2 : 2 ≤ w.k := hadm.2
  have hn3 : 3 ≤ n := hwn ▸ hok.1
  have hk1 : 2 ≤ k := hwk ▸ hk2
  have hkn : k ≤ n := hwn ▸ hwk ▸ hok.2.2.1
  have hr : n ≤ r * (n - k) := by
    have : w.n ≤ r * (w.n - w.k) := hP
    have hwn' : w.n = n := hwn
    have hwk' : w.k = k := hwk
    rwa [hwn', hwk'] at this
  have hadm' : ((assembleK ax .size g).excluding (teamAtLeast 2)).onMoves.admits alg
      (arcInstance n k) := ⟨arcInstance_ok hn3 (by omega) hkn, hk1⟩
  refine ⟨arcInstance n k, rfl, rfl, hadm', hr, ?_⟩
  rcases moves_lower_ratio_knowsN ax g alg r hr (hsol _ hadm' hr) with h | h
  · exact Or.inl h
  · right
    show k * n ≤ (32 * r ^ 2 + 1) *
      ((assembleK ax .size g).excluding (teamAtLeast 2)).moves alg (arcInstance n k) + _
    have h2 : 80 * r ^ 2 * n ≤ k * n := Nat.mul_le_mul_right _ hK
    have h3 : 32 * r ^ 2 *
          ((assembleK ax .size g).excluding (teamAtLeast 2)).moves alg (arcInstance n k) ≤
        (32 * r ^ 2 + 1) *
          ((assembleK ax .size g).excluding (teamAtLeast 2)).moves alg (arcInstance n k) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-- **Row 5, faithful**: `Ω(kn)` moves on static rings for every team `80 r² ≤ k ≤ (1-1/r) n`,
every `r`, over the generated model read on its moves. -/
theorem static_ring_moves_lower_everyTeam (r : ℕ) :
    NeedsOmegaTimeEveryTeam model_static_ring.onMoves
      (fun w => model_static_ring.team w * model_static_ring.size w) (ratioClass r) :=
  everyTeam_assembled axes_static_ring familyGoal r

/-- **Row 16, faithful** (Theorem 3 of [Shibata2022Almost], every `p = 1 - 1/r`), over the
variant's own generated model read on its moves. -/
theorem dynamic_ring_almost_moves_lower_everyTeam (r : ℕ) :
    NeedsOmegaTimeEveryTeam model_dynamic_ring_almost.onMoves
      (fun w => model_dynamic_ring_almost.team w * model_dynamic_ring_almost.size w)
      (ratioClass r) :=
  everyTeam_assembled axes_dynamic_ring_almost familyGoal r

/-- Row 16, faithful, over the model of Theorem 4 (agents that know only `n`). -/
theorem dynamic_ring_almost_knows_n_moves_lower_everyTeam (r : ℕ) :
    NeedsOmegaTimeEveryTeam model_dynamic_ring_almost_knows_n.onMoves
      (fun w => model_dynamic_ring_almost_knows_n.team w *
        model_dynamic_ring_almost_knows_n.size w) (ratioClass r) :=
  everyTeam_knowsN axes_dynamic_ring_almost familyGoal r

/-- **The faithful shape is not vacuous** on the three models: for `r = 2` (`p = 1/2`, teams from
`K = 80 r² = 320` on) the arc start with `n = 640`, `k = 320` is admitted and in the class, and
`Solver.solver`, `DynamicSolver.dyn` and `DynamicSolverN.dynN` solve every admitted instance of
their models (rows 2, 13 and `Proofs.dynamic_ring_almost_solvable`). -/
theorem ratioClass_inhabited : ratioClass 2 (arcInstance 640 320) ∧
    InstanceOk (arcInstance 640 320) :=
  ⟨by show 640 ≤ 2 * (640 - 320); omega, arcInstance_ok (by omega) (by omega) (by omega)⟩

/-! ## The rows, over the generated models (11 Nov 2026: the every-team shape)

The generator states rows 5, 7, 16 and 18 for every team (reviewed table `EVERY_TEAM_MOVES` of
`scripts/formalize.py`): `∀ r, NeedsOmegaTimeEveryTeam M.onMoves (k n) (n ≤ r (n - k))`, the
class `k ≤ (1 - 1/r) n` of [Shibata2022Almost] Theorem 3 being `ratioClass r`. -/

/-- **Row 5, [Shibata2018Uniform]: `Ω(kn)` moves on static rings, for every team
`k ≤ (1 - 1/r) n`**, over the generated model read on its moves.  Not vacuous: `Solver.solver`
solves every admitted instance (`Proofs.obligation_Shibata2018Uniform_static_ring_0_moves`). -/
theorem obligation_lb_Shibata2018Uniform_static_ring_0 :
    Claims.uniform_deployment_graphs.obligation_lb_Shibata2018Uniform_static_ring_0
      model_static_ring model_static_ring_assumptions :=
  fun r => static_ring_moves_lower_everyTeam r

/-- **Row 7: the moves of `static-ring` are `Θ(kn)`**, over the generated model (row 2 and
row 5). -/
theorem obligation_optimal_moves_static_ring :
    Claims.uniform_deployment_graphs.obligation_optimal_moves_static_ring
      model_static_ring model_static_ring_assumptions :=
  ⟨Proofs.obligation_Shibata2018Uniform_static_ring_0_moves,
    obligation_lb_Shibata2018Uniform_static_ring_0⟩

/-- **Row 16, [Shibata2022Almost] Theorem 3: `Ω(kn)` moves for almost uniform deployment, for
every team `k ≤ (1 - 1/r) n`**, over the variant's own generated model (agents that know `n` and
`k`) read on its moves.  Not vacuous: `DynamicSolver.dyn` solves every admitted instance
(`Proofs.dynamic_ring_almost_solvable`). -/
theorem obligation_lb_Shibata2022Almost_dynamic_ring_almost_0 :
    Claims.uniform_deployment_graphs.obligation_lb_Shibata2022Almost_dynamic_ring_almost_0
      model_dynamic_ring_almost model_dynamic_ring_almost_assumptions :=
  fun r => dynamic_ring_almost_moves_lower_everyTeam r

/-- Row 16 on the model of Theorem 4 (agents that know only `n`, `k ≥ 2`).  Not vacuous:
`DynamicSolverN.dynN`. -/
theorem lb_dynamic_ring_almost_0_knows_n :
    Claims.uniform_deployment_graphs.obligation_lb_Shibata2022Almost_dynamic_ring_almost_0
      model_dynamic_ring_almost_knows_n model_dynamic_ring_almost_knows_n_assumptions :=
  fun r => dynamic_ring_almost_knows_n_moves_lower_everyTeam r

/-- **Row 18: the moves of `dynamic-ring-almost` are `Θ(kn)`**, over the model of Theorem 4
(agents that know only `n`, the model of rows 12–13): row 13 (`dynN`, `≤ 11kn + 11` moves) and
the lower bound on the same model. -/
theorem obligation_optimal_moves_dynamic_ring_almost :
    Claims.uniform_deployment_graphs.obligation_optimal_moves_dynamic_ring_almost
      model_dynamic_ring_almost_knows_n model_dynamic_ring_almost_knows_n_assumptions :=
  ⟨Proofs.obligation_Shibata2022Almost_dynamic_ring_almost_0_moves,
    lb_dynamic_ring_almost_0_knows_n⟩

/-- Row 18 over the variant's own model (agents that know `n` and `k`): `dyn` (`≤ 10nk + k`
moves) and row 16. -/
theorem optimal_moves_dynamic_ring_almost_knowing_both :
    Claims.uniform_deployment_graphs.obligation_optimal_moves_dynamic_ring_almost
      model_dynamic_ring_almost model_dynamic_ring_almost_assumptions :=
  ⟨dyn_moves_claimT axes_dynamic_ring_almost rfl rfl rfl familyGoal,
    obligation_lb_Shibata2022Almost_dynamic_ring_almost_0⟩

end MobilityMatters.Survey.UniformDeploymentGraphs.MovesLower
