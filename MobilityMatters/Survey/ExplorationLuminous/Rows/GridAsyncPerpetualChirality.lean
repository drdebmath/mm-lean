module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncPerpetualChirality
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridAsyncPerpetualChirality
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridAsyncPerpetualChirality
public import MobilityMatters.Survey.ExplorationLuminous.GridTwoRobotsAsync

@[expose] public section

/-!
# The rows of the variant `grid_async_perpetual_chirality` (hub task 764)

[Bramas2026AsyncGrid] Theorem 2 (conference PDF p. 8; journal TCS 1082 (2026) 116072, §3.1
p. 7): no algorithm solves perpetual exploration of finite grids with node-exclusive robots of
visibility range one, whatever the number of robots and colours, even with a common chirality.
Stated over the generated model `model_grid_async_perpetual_chirality` (fair SSYNC rounds,
`φ = 1`, common chirality, lights, designated start, goal `ExclusivePerpetual.meaning` =
perpetual exploration and no two robots on one node, grids with at least `k` rows and `k`
columns).

| Source | Lean name | Status |
|---|---|---|
| [Bramas2026AsyncGrid] Thm 2, p. 8 (TCS §3.1 p. 7) | `obligation_lb_Bramas2026AsyncGrid_grid_async_perpetual_chirality_0` | PROVED |
| survey optimality (agents: impossible), from Thm 2 | `obligation_optimal_agents_grid_async_perpetual_chirality` | PROVED |
| survey optimality (colours: impossible), from Thm 2 | `obligation_optimal_colours_grid_async_perpetual_chirality` | PROVED |
| the adversary's run defeats every program on some admitted grid | `fails` | PROVED |

**The proof (an own, precise version of the source's test of the fence).**  For a team of `k`
robots the grid has `(k + 1)(4k + 2)` rows and `4k + 1` columns (`gridK`; it satisfies the
instance condition `k ≤ a, k ≤ b`).  Among the `k + 1` nodes `u_i = (2k + i(4k+2), 2k)` some
`u` is at L∞-distance at least `2k + 1` from every start node (pigeonhole, `exists_centre`),
and every node within L∞-distance `2k - 1` of `u` is complete.  The scheduler activates one
robot per round in turn (`active`, a fair SSYNC schedule; the source's round-robin of full
cycles, TCS p. 7).  The adversary's frames (`advFrame`, rotations only): a robot on a complete
node that sees no other robot (`Free`) has the same view in every frame (`view_inv`); when it
steps, its frame is turned so that it steps away from `u` in the first coordinate, which never
lowers its L∞-distance to `u` (`lin_out`, the source's "not towards the inside of the fence").
Every other robot gets the identity frame.

Assume the run meets the goal, so no two robots ever share a node.  Let `cnt t j` be the number
of robots at L∞-distance `< j` from `u` at round `t`.  **Band lemma** (`band`): if `cnt (j+2) ≤
n + 1` at every round then `cnt j ≤ n` at every round.  Indeed, `cnt j` grows only when the
round's robot steps from distance `j` to `j - 1`; its only neighbour at distance `j - 1` is its
destination, which is empty (a robot there would form a tower, the source's Lemma 2), so if no
other robot were at distance `j` or `j + 1` the robot would be `Free` and the adversary would
have turned it away.  Hence another robot stands in the band `{j, j+1}`, and `cnt j < cnt (j+2)`
after the step.  From `cnt (2k+1) ≤ k` the band lemma gives `cnt (2n+1) ≤ n` for every `n ≤ k`,
so `cnt 1 = 0`: no robot ever stands on `u` (`never`), and the perpetual goal fails.

Deviations of the audit (hub task 240 and the #764 2b) used: GR-async (the scheduler admits the
fair SSYNC runs; the adversary's run is one, so the impossibility is stated for fair SSYNC,
stronger than the source's ASYNC); node exclusion is the goal's conjunct `runExclusive`
(#154); edge exclusivity is not modelled (not used).  The bound holds for any number of colours
and states, and does not use the admissibility of the program.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualChirality

open MobilityMatters.Formalization
open MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.GridTwoRobotsAsync
open MobilityMatters.Survey.ExplorationLuminous.Models

/-! ## A. The L∞-distance to the centre -/

/-- The L∞-distance of the node `x` to the node `u`. -/
def lin {a b : ℕ} (u x : Fin a × Fin b) : ℕ :=
  max ((x.1.val : ℤ) - u.1.val).natAbs ((x.2.val : ℤ) - u.2.val).natAbs

theorem lin_self {a b : ℕ} (u : Fin a × Fin b) : lin u u = 0 := by
  simp [lin]

theorem lin_adj {a b : ℕ} (u : Fin a × Fin b) {x y : Fin a × Fin b} (h : dst x y = 1) :
    lin u y ≤ lin u x + 1 ∧ lin u x ≤ lin u y + 1 := by
  rw [dst_eq] at h
  unfold lin
  omega

/-- The four neighbours of a node. -/
theorem adj_cases {a b : ℕ} {x q : Fin a × Fin b} (h : dst x q = 1) :
    ((q.1.val : ℤ) = x.1.val + 1 ∧ (q.2.val : ℤ) = x.2.val) ∨
      ((q.1.val : ℤ) = x.1.val - 1 ∧ (q.2.val : ℤ) = x.2.val) ∨
      ((q.1.val : ℤ) = x.1.val ∧ (q.2.val : ℤ) = x.2.val + 1) ∨
      ((q.1.val : ℤ) = x.1.val ∧ (q.2.val : ℤ) = x.2.val - 1) := by
  rw [dst_eq] at h
  omega

/-- **One inward neighbour**: two neighbours of `x` closer to `u` are the same node. -/
theorem inward_unique {a b : ℕ} (u : Fin a × Fin b) {x q n : Fin a × Fin b}
    (hq : dst x q = 1) (hn : dst x n = 1) (hlq : lin u q + 1 = lin u x)
    (hln : lin u n + 1 = lin u x) : q = n := by
  unfold lin at hlq hln
  rcases adj_cases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases adj_cases hn with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  · rw [h1, h2] at hlq
    rw [h3, h4] at hln
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The unit step away from `u` in the first coordinate. -/
def outD {a b : ℕ} (u x : Fin a × Fin b) : ℤ × ℤ :=
  if u.1.val ≤ x.1.val then (1, 0) else (-1, 0)

theorem outD_spec {a b : ℕ} (u x : Fin a × Fin b) :
    ((outD u x).1 = 1 ∧ (outD u x).2 = 0 ∧ u.1.val ≤ x.1.val) ∨
      ((outD u x).1 = -1 ∧ (outD u x).2 = 0 ∧ x.1.val < u.1.val) := by
  unfold outD
  split_ifs <;> dsimp only <;> omega

theorem outD_unit {a b : ℕ} (u x : Fin a × Fin b) : mNorm (outD u x) = 1 := by
  unfold outD
  split_ifs <;> decide

/-- **The step away from `u` does not bring a robot closer to `u`.** -/
theorem lin_out {a b : ℕ} (u x : Fin a × Fin b) (hc : Cpl x) :
    lin u x ≤ lin u (nb x (outD u x)) := by
  have h := nb_cpl x (outD u x) hc (outD_unit u x).le
  have hs := outD_spec u x
  generalize nb x (outD u x) = y at h
  unfold lin
  omega

/-! ## B. The counting argument, on an abstract sequence of positions -/

/-- The robot can be steered: on a complete node, and no other robot within distance one
except on its own node. -/
def Free {a b k : ℕ} (x : Fin k → Fin a × Fin b) (i : Fin k) : Prop :=
  Cpl (x i) ∧ ∀ j, x j = x i ∨ 2 ≤ dst (x i) (x j)

/-- The facts about the adversary's run that the counting argument uses. -/
structure Hyp {a b : ℕ} (k : ℕ) (u : Fin a × Fin b) (pos : ℕ → Fin k → Fin a × Fin b) :
    Prop where
  excl : ∀ t i j, i ≠ j → pos t i ≠ pos t j
  one : ∀ t i j, pos (t + 1) i ≠ pos t i → j ≠ i → pos (t + 1) j = pos t j
  adj : ∀ t i, pos (t + 1) i = pos t i ∨ dst (pos t i) (pos (t + 1) i) = 1
  free : ∀ t i, Free (pos t) i → pos (t + 1) i ≠ pos t i →
    pos (t + 1) i = nb (pos t i) (outD u (pos t i))
  cpl : ∀ x, lin u x < 2 * k → Cpl x
  start : ∀ i, 2 * k + 1 ≤ lin u (pos 0 i)

/-- The number of robots at L∞-distance less than `j` from `u` at round `t`. -/
def cnt {a b k : ℕ} (u : Fin a × Fin b) (pos : ℕ → Fin k → Fin a × Fin b) (t j : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => lin u (pos t i) < j)).card

/-- **The band lemma** (the test of the fence of width two). -/
theorem band {a b k : ℕ} {u : Fin a × Fin b} {pos : ℕ → Fin k → Fin a × Fin b}
    (H : Hyp k u pos) (j n : ℕ) (_hj1 : 1 ≤ j) (hj2 : j < 2 * k)
    (hout : ∀ t, cnt u pos t (j + 2) ≤ n + 1) : ∀ t, cnt u pos t j ≤ n := by
  intro t
  induction t with
  | zero =>
    have : cnt u pos 0 j = 0 := by
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have := H.start i
      omega
    omega
  | succ t ih =>
    by_cases hsub : ∀ i, lin u (pos (t + 1) i) < j → lin u (pos t i) < j
    · refine le_trans (Finset.card_le_card (fun i hi => ?_)) ih
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hsub i hi
    · push Not at hsub
      obtain ⟨r, hr1, hr0⟩ := hsub
      have hmv : pos (t + 1) r ≠ pos t r := fun h => by rw [h] at hr1; omega
      have hd : dst (pos t r) (pos (t + 1) r) = 1 := (H.adj t r).resolve_left hmv
      have hl := lin_adj u hd
      have hlx : lin u (pos t r) = j := by omega
      have hly : lin u (pos (t + 1) r) + 1 = lin u (pos t r) := by omega
      have hwit : ∃ i, i ≠ r ∧ j ≤ lin u (pos t i) ∧ lin u (pos t i) < j + 2 := by
        by_contra hno
        push Not at hno
        have hfr : Free (pos t) r := by
          refine ⟨H.cpl _ (by omega), fun i => ?_⟩
          by_cases hir : i = r
          · left; rw [hir]
          · by_cases h2 : 2 ≤ dst (pos t r) (pos t i)
            · right; exact h2
            · exfalso
              have hi' := H.one t r i hmv hir
              have hne := H.excl (t + 1) i r hir
              rw [hi'] at hne
              rcases Nat.lt_or_ge (dst (pos t r) (pos t i)) 1 with h0 | h1
              · exact H.excl t i r hir (eq_of_dst (by omega)).symm
              · have hd1 : dst (pos t r) (pos t i) = 1 := by omega
                have hli := lin_adj u hd1
                have hlow : lin u (pos t i) + 1 = lin u (pos t r) := by
                  have := hno i hir
                  omega
                exact hne (inward_unique u hd1 hd hlow hly)
        have hnew := H.free t r hfr hmv
        have hout' := lin_out u (pos t r) (H.cpl _ (by omega))
        rw [← hnew] at hout'
        omega
      obtain ⟨i, hir, hi1, hi2⟩ := hwit
      have hi' := H.one t r i hmv hir
      have hss : Finset.univ.filter (fun i => lin u (pos (t + 1) i) < j) ⊂
          Finset.univ.filter (fun i => lin u (pos (t + 1) i) < j + 2) := by
        rw [Finset.ssubset_iff_of_subset (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)]
        refine ⟨i, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hi']; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hi']; omega
      have h1 := Finset.card_lt_card hss
      have h2 := hout (t + 1)
      unfold cnt at h2 ⊢
      omega

/-- **No robot ever stands on `u`.** -/
theorem never {a b k : ℕ} {u : Fin a × Fin b} {pos : ℕ → Fin k → Fin a × Fin b}
    (H : Hyp k u pos) : ∀ t i, pos t i ≠ u := by
  have key : ∀ d n, n + d = k → ∀ t, cnt u pos t (2 * n + 1) ≤ n := by
    intro d
    induction d with
    | zero =>
      intro n hn t
      unfold cnt
      refine le_trans (Finset.card_filter_le _ _) ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    | succ d ih =>
      intro n hn
      refine band H (2 * n + 1) n (by omega) (by omega) (fun t => ?_)
      have := ih (n + 1) (by omega) t
      rwa [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring] at this
  intro t i hi
  have h0 := key k 0 (by simp) t
  have hmem : i ∈ Finset.univ.filter (fun i => lin u (pos t i) < 2 * 0 + 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hi, lin_self]
    omega
  have := Finset.card_pos.2 ⟨i, hmem⟩
  unfold cnt at h0
  omega

/-! ## C. The grid and its centre -/

/-- The grid of `(k + 1)(4k + 2)` rows and `4k + 1` columns. Its placement field is never read:
the start is designated, so the run starts from the program's own `initPos`
(`StartPolicy.pick .designated program _ = program`); `fails` takes the far centre against those
starts, whatever they are. -/
def gridK (k : ℕ) : GridRobotInstance :=
  ⟨k * (4 * k + 2) + (4 * k + 2), 4 * k + 1, by omega, by omega,
    fun _ _ => (⟨0, by omega⟩, ⟨0, by omega⟩)⟩

/-- **Pigeonhole**: among `k + 1` centres spaced `4k + 2` apart, one is far from `k` numbers. -/
theorem exists_centre (k : ℕ) (xs : Fin k → ℕ) :
    ∃ i, i ≤ k ∧ ∀ r, xs r + (2 * k + 1) ≤ 2 * k + i * (4 * k + 2) ∨
      2 * k + i * (4 * k + 2) + (2 * k + 1) ≤ xs r := by
  classical
  have hcard : (Finset.univ.image (fun r => xs r / (4 * k + 2))).card <
      (Finset.range (k + 1)).card := by
    calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
      _ < k + 1 := by omega
      _ = _ := by simp
  obtain ⟨i, hi, hni⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨i, by simpa [Nat.lt_succ_iff] using hi, fun r => ?_⟩
  have hne : xs r / (4 * k + 2) ≠ i := fun h =>
    hni (Finset.mem_image.2 ⟨r, Finset.mem_univ _, h⟩)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := (Nat.div_lt_iff_lt_mul (by omega)).1 h
    left; omega
  · have := (Nat.le_div_iff_mul_le (by omega)).1 h
    rw [Nat.succ_mul] at this
    right; omega

/-- **The centre**: a node far from the start nodes, whose L∞-ball of radius `2k` is made of
nodes of the grid. -/
theorem exists_far_centre (k : ℕ) (s : Fin k → Fin (gridK k).a × Fin (gridK k).b) :
    ∃ u : Fin (gridK k).a × Fin (gridK k).b,
      (∀ x : Fin (gridK k).a × Fin (gridK k).b, lin u x < 2 * k → Cpl x) ∧
      ∀ r, 2 * k + 1 ≤ lin u (s r) := by
  obtain ⟨i, hik, hi⟩ := exists_centre k (fun r => (s r).1.val)
  have hP : i * (4 * k + 2) ≤ k * (4 * k + 2) := Nat.mul_le_mul_right _ hik
  refine ⟨(⟨2 * k + i * (4 * k + 2), ?_⟩, ⟨2 * k, ?_⟩), fun x hx => ?_, fun r => ?_⟩
  · show 2 * k + i * (4 * k + 2) < k * (4 * k + 2) + (4 * k + 2); omega
  · show 2 * k < 4 * k + 1; omega
  · have h1 := x.1.isLt
    have h2 := x.2.isLt
    change x.1.val < k * (4 * k + 2) + (4 * k + 2) at h1
    change x.2.val < 4 * k + 1 at h2
    unfold lin at hx
    dsimp only at hx
    unfold Cpl Near
    change ¬ (x.1.val ≤ 0 ∨ x.2.val ≤ 0 ∨ k * (4 * k + 2) + (4 * k + 2) ≤ x.1.val + 0 + 1 ∨
      4 * k + 1 ≤ x.2.val + 0 + 1)
    omega
  · have := hi r
    unfold lin
    dsimp only
    omega

/-! ## D. The adversary's run -/

open Classical in
/-- **The adversary's frames**: a free robot that steps gets the rotation that sends it away
from `u`; every other robot gets the identity frame. -/
noncomputable def advFrame {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance)
    (u : Fin w.a × Fin w.b) (cfg : Configuration (Sys p w) (Fin K)) (j : Fin p.robots) :
    GFrame :=
  if Free (fun i => (cfg i).1.1) j then
    match idAct p w cfg j with
    | .stay => idF
    | .step δ => frameFor (outD u (cfg j).1.1) δ
  else idF

theorem frameFor_oriented (v δ : ℤ × ℤ) : (frameFor v δ).Oriented := by
  unfold frameFor
  split <;> rfl

theorem advFrame_oriented {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance)
    (u : Fin w.a × Fin w.b) (cfg : Configuration (Sys p w) (Fin K)) (j : Fin p.robots) :
    (advFrame p w u cfg j).Oriented := by
  unfold advFrame
  split_ifs
  · split
    · rfl
    · exact frameFor_oriented _ _
  · rfl

/-- The robots activated in round `t`: one robot per round, in turn. -/
def active (k t : ℕ) : Set (Fin k) := {i | i.val = t % k}

/-- **The adversary's run.** -/
noncomputable def confAt {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance)
    (u : Fin w.a × Fin w.b) : ℕ → Configuration (Sys p w) (Fin K)
  | 0 => Assumptions.Model.Topology.GridEgo.startConfig
      Assumptions.Engine.Start.Designated.meaning p w 1
  | t + 1 => step (Sys p w) (Alg p w) (active p.robots t) (advFrame p w u (confAt p w u t))
      (confAt p w u t)

/-- **One round of the adversary.** -/
theorem step_facts {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance)
    (u : Fin w.a × Fin w.b) (cfg : Configuration (Sys p w) (Fin K))
    (A : Set (Fin p.robots)) (m : Fin p.robots) :
    (m ∉ A → (step (Sys p w) (Alg p w) A (advFrame p w u cfg) cfg m).1.1 = (cfg m).1.1) ∧
    ((step (Sys p w) (Alg p w) A (advFrame p w u cfg) cfg m).1.1 = (cfg m).1.1 ∨
      dst (cfg m).1.1 (step (Sys p w) (Alg p w) A (advFrame p w u cfg) cfg m).1.1 = 1) ∧
    (Free (fun i => (cfg i).1.1) m →
      (step (Sys p w) (Alg p w) A (advFrame p w u cfg) cfg m).1.1 ≠ (cfg m).1.1 →
      (step (Sys p w) (Alg p w) A (advFrame p w u cfg) cfg m).1.1 =
        nb (cfg m).1.1 (outD u (cfg m).1.1)) := by
  by_cases hm : m ∈ A
  · have hnew := step_active_position (Sys p w) (Alg p w) A (advFrame p w u cfg) cfg hm
    refine ⟨fun h => absurd hm h, ?_, fun hF hne => ?_⟩
    · rw [hnew]
      exact move_cases (advFrame p w u cfg) (fun j => (cfg j).1) m _
    · have hl : (Sys p w).look (advFrame p w u cfg) (fun j => (cfg j).1) m =
          (Sys p w).look (fun _ => idF) (fun j => (cfg j).1) m := by
        show egoView w.a w.b 1 (advFrame p w u cfg) (fun j => (cfg j).1) m =
          egoView w.a w.b 1 (fun _ => idF) (fun j => (cfg j).1) m
        exact view_inv _ _ m hF.1 hF.2
      obtain ⟨δ, hact, hδ⟩ := move_unit (advFrame p w u cfg) (fun j => (cfg j).1) m _
        (fun h => hne (hnew.trans h))
      have hid : idAct p w cfg m = .step δ := by
        unfold idAct; rw [← hl]; exact hact
      have hframe : advFrame p w u cfg m = frameFor (outD u (cfg m).1.1) δ := by
        unfold advFrame
        simp only [hF, ↓reduceIte, hid]
      have hu1 := outD_unit u (cfg m).1.1
      have hsub := gAx_nb_sub (cfg m).1.1 (outD u (cfg m).1.1) hF.1 hu1.le
      rw [hnew, hact]
      refine move_target _ _ m δ _ ?_ ?_
      · show mNorm (gAx _ - gAx _) = 1
        rw [hsub]; exact hu1
      · rw [hframe, hsub]; exact frameFor_fwd _ _ hu1 hδ
  · have h := step_inactive (Sys p w) (Alg p w) A (advFrame p w u cfg) cfg hm
    rw [h]
    exact ⟨fun _ => rfl, Or.inl rfl, fun _ hne => absurd rfl hne⟩

/-- **Every program fails** on the grid `gridK` of its team, in the model of the variant. -/
theorem fails (alg : EgoAlgorithm) : ∃ w : GridRobotInstance,
    parts_grid_async_perpetual_chirality.fits alg.team w ∧
      ¬ Assumptions.Model.Topology.GridEgo.task parts_grid_async_perpetual_chirality alg w := by
  obtain ⟨u, hcpl, hfar⟩ := exists_far_centre alg.program.robots
    (fun i => (Assumptions.Model.Topology.GridEgo.startConfig
      Assumptions.Engine.Start.Designated.meaning alg.program (gridK alg.program.robots) 1 i).1.1)
  refine ⟨gridK alg.program.robots, ⟨?_, ?_⟩, fun hT => ?_⟩
  · show alg.program.robots ≤ alg.program.robots * (4 * alg.program.robots + 2) +
      (4 * alg.program.robots + 2)
    omega
  · show alg.program.robots ≤ 4 * alg.program.robots + 1
    omega
  let w := gridK alg.program.robots
  rcases Nat.eq_zero_or_pos alg.program.robots with h0 | hk1
  · let e : EgoProgram.Run alg.program w.a w.b 1 :=
      { conf := fun _ => Assumptions.Model.Topology.GridEgo.startConfig
          Assumptions.Engine.Start.Designated.meaning alg.program w 1
        sched := fun _ => ∅
        adv := fun _ _ => idF }
    have hfol : ∀ t i, e.FollowsStep t i := fun _ i => absurd i.isLt (by omega)
    have hg := hT e rfl ⟨fun _ _ _ => rfl, trivial, hfol, trivial, trivial, trivial⟩
      ⟨fun a _ => absurd a.isLt (by omega), fun _ => ?_⟩
    · let d : CrashData e :=
        { crashed := ∅, crashAt := fun _ => 0, correct := fun t i _ => hfol t i,
          crashes := fun i hi => absurd hi (by simp) }
      obtain ⟨t', -, r, -, -⟩ := hg.1 d ⟨Set.finite_empty, by simp [d]⟩ u 0
      exact absurd r.isLt (by omega)
    · refine ⟨⟨e.conf 0, fun _ => .idle, fun _ _ => idF⟩, fun i => absurd i.isLt (by omega),
        fun t => ?_⟩
      have : MobilityMatters.Common.Async.roundStart (ι := Fin alg.program.robots) t = 0 := by
        simp [MobilityMatters.Common.Async.roundStart, MobilityMatters.Common.Async.roundLength,
          MobilityMatters.Common.Async.N, h0]
      rw [this]
      rfl
  have : Nonempty (Fin alg.program.robots) := ⟨⟨0, hk1⟩⟩
  let e : EgoProgram.Run alg.program w.a w.b 1 :=
    { conf := confAt alg.program w u
      sched := active alg.program.robots
      adv := fun t => advFrame alg.program w u (confAt alg.program w u t) }
  have hfol : ∀ t i, e.FollowsStep t i := fun _ _ => rfl
  have hfair : e.sched.Fair := by
    intro a t
    refine ⟨alg.program.robots * t + a.val, by nlinarith [a.isLt], ?_⟩
    show a.val = (alg.program.robots * t + a.val) % alg.program.robots
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hg := hT e rfl
    ⟨fun _ i _ => advFrame_oriented _ _ _ _ i, trivial, hfol, trivial, trivial, trivial⟩
    ⟨hfair, fun hnf => AsyncRun.of_fair (e.toExecution hnf) hfair⟩
  have hfacts := fun t m => step_facts alg.program w u (confAt alg.program w u t)
    (active alg.program.robots t) m
  have H : Hyp alg.program.robots u (fun t i => (confAt alg.program w u t i).1.1) :=
    { excl := fun t i j hij => hg.2 t i j hij
      one := fun t i j hi hji => by
        have hiA : i ∈ active alg.program.robots t := by
          by_contra h
          exact hi ((hfacts t i).1 h)
        have hjA : j ∉ active alg.program.robots t := by
          intro h
          apply hji
          apply Fin.ext
          exact h.trans hiA.symm
        exact (hfacts t j).1 hjA
      adj := fun t i => (hfacts t i).2.1
      free := fun t i hF hne => (hfacts t i).2.2 hF hne
      cpl := hcpl
      start := hfar }
  have hnever := never H
  let d : CrashData e :=
    { crashed := ∅, crashAt := fun _ => 0, correct := fun t i _ => hfol t i,
      crashes := fun i hi => absurd hi (by simp) }
  obtain ⟨t', -, r, -, hr⟩ := hg.1 d ⟨Set.finite_empty, by simp [d]⟩ u 0
  exact hnever t' r hr

/-- **[Bramas2026AsyncGrid] Theorem 2 in the model**: no program of any team and palette meets
the goal on every grid it admits. -/
theorem no_claim : Question model_grid_async_perpetual_chirality Bound.finite Bound.finite
    Bound.finite Bound.finite := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  obtain ⟨w, hw, hn⟩ := fails alg.1
  exact hn (hall w ⟨hw, trivial⟩)

/-- **[Bramas2026AsyncGrid] Theorem 2** (p. 8; TCS §3.1 p. 7): perpetual exploration of grids
by node-exclusive robots with visibility one is impossible, for any team and palette. -/
theorem obligation_lb_Bramas2026AsyncGrid_grid_async_perpetual_chirality_0 :
    Claims.exploration_luminous.obligation_lb_Bramas2026AsyncGrid_grid_async_perpetual_chirality_0
      model_grid_async_perpetual_chirality model_grid_async_perpetual_chirality_assumptions :=
  no_claim

/-- **Survey optimality, agents: impossible** (from [Bramas2026AsyncGrid] Theorem 2). -/
theorem obligation_optimal_agents_grid_async_perpetual_chirality :
    Claims.exploration_luminous.obligation_optimal_agents_grid_async_perpetual_chirality
      model_grid_async_perpetual_chirality model_grid_async_perpetual_chirality_assumptions :=
  no_claim

/-- **Survey optimality, colours: impossible** (from [Bramas2026AsyncGrid] Theorem 2). -/
theorem obligation_optimal_colours_grid_async_perpetual_chirality :
    Claims.exploration_luminous.obligation_optimal_colours_grid_async_perpetual_chirality
      model_grid_async_perpetual_chirality model_grid_async_perpetual_chirality_assumptions :=
  no_claim

end MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualChirality
