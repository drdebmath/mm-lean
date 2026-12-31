module

public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Assumptions.SilbotLine
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.SilbotLine

@[expose] public section

/-!
# `Ω(n²)` moves for line formation on `silbot-line` ([Derakhshandeh2015Leader], Lemma 7)

Task 138 (`verify/survey/shape-formation-amoebots.md` row 12).  The row
`obligation_lb_Derakhshandeh2015Leader_silbot_line_0` is the `Ω(n²)` lower bound on the
**moves** (`Model.onMoves`, the measure of task 113: the least uniform bound, over the admitted
runs, on the number of particle-rounds in which a particle's occupied nodes change, that is, its
expansions and contractions, `Amoebot.roundMoves`) over the generated model `model_silbot_line`.
Since the coordinator's 2b of hub task 145 (29 Nov 2026) that model is the SILBOT engine's
(`Silbot.model _ Silbot.lineReading`), whose move measure is `Silbot.work` (the steps in which the
configuration changes: one expansion or one contraction each); the row is proved there by the same
argument (section "The row over the SILBOT model").

| source | statement | Lean | status |
|---|---|---|---|
| [Derakhshandeh2015Leader], §4.3, Lemma 7 (p. 23) | the worst-case work of any algorithm for line formation is `Ω(n²)` | `obligation_lb_Derakhshandeh2015Leader_silbot_line_0` | **PROVED** (the generated statement over the generated model) |
| proof of Lemma 7 (p. 23) | the start: a connected structure of diameter at most `2√n + 2`, "e.g. … a hexagonal or square shape" | `blockInstance` (the `k × k` square of the lattice, `n = k²`), `blockNodes_connected`, `blockInstance_physicallyValid` | DEFINED, admitted (the diameter `2(k - 1)` is not stated as a theorem; the proof uses the `k` columns) |
| proof of Lemma 7 | every movement moves a particle by at most one lattice step | `moveFrom_fst`, `step_fst`, `fst_le_particleMoves` | PROVED (on the column coordinate) |
| proof of Lemma 7 | many particles travel far, summed over particles | `line_work_lower` | PROVED |
| CODEX §2 (non-vacuity) | the goal is met with fewer moves on another admitted start | `stay_meets_line` (SILBOT stay program, every admitted run, success at step `0`, no move; the round-robin run `SilbotRow.rrRun` is admitted) | PROVED |
| [Derakhshandeh2015Leader], Lemma 7, over the variant's own goal (hub task 316) | a line on **any** axis, every particle contracted ([Navarra2023Line], Definition 2) | `lb_axis` over `model_axis` (the old amoebot engine with the variant's goal) | PROVED; it was the row until the 2b of hub task 145, and is kept for the old engine |
| [Derakhshandeh2015Leader], Lemma 7, over the SILBOT model (hub task 145 2b) | the row over `model_silbot_line` | `obligation_lb_Derakhshandeh2015Leader_silbot_line_0` | **PROVED** (constant `c = 32`, the block start) |
| proof of Lemma 7, SILBOT steps | one step changes at most one particle; a changed shape is within one lattice step of its old nodes; changes of all particles ≤ `Silbot.work` | `SilbotRow.step_shape`, `SilbotRow.moveShape_proj`, `SilbotRow.proj_le_changes`, `SilbotRow.sum_changes_le_work`, `SilbotRow.proj_work_lower`, `SilbotRow.axis_work_lower` | PROVED |
| proof of Lemma 7, any axis | the first coordinate for the axis `0`, the second for the axes `1` and `2` | `proj_le_particleMoves`, `proj_work_lower`, `axis_work_lower` | PROVED |
| CODEX §2 (non-vacuity), own goal | the goal is met with no move on the contracted line start | `stay_meets_axis_line` | PROVED |

**The argument** (the paper's, with one coordinate).  A lattice step changes the first
coordinate (the column) of a node by at most one (`dirVec_fst_abs`), so a particle that starts
contracted in the column `s` occupies, after `T` rounds, only nodes within `particleMoves e i T`
columns of `s` (`fst_le_particleMoves`); the moves of a run are the sum of the particles' moves
(`movesUpTo_eq_sum`).  In the block start every particle is in one of the columns `0, …, k - 1`.
The target, a translate of the line of `L` nodes, has its nodes in `L` distinct columns; at most
`k + 2D` of them are within `D` columns of the block, the other `≥ L - k - 2D` nodes are each
occupied by a particle that made at least `D` moves, and a particle occupies at most two nodes.
So `D · (L - k - 2D) ≤ 2 · moves` (`line_work_lower`).  With `k = 4m`, `L = n = 16m²`,
`D = 4m²` this gives `n² = 256 m⁴ ≤ 32 · moves`.

**How the row is met.**  `NeedsOmegaTimeT` asks, for every algorithm that solves every admitted
instance, a constant `c` and, for every `N`, an admitted instance with `N ≤ size²` on which the
moves are unbounded or `size² ≤ c · moves + c`.  The instance is the block start of `n = (4m)²`
particles (`m = N + 1`) with the line `lineNodes n` as target: connected and physically valid
(the shape axis `holes`, `ConnectedShape`), with a finite connected target of `n` nodes (the
family's input condition).  The connectivity axis `may-disconnect` and the weak scheduler are
not used: the bound holds for **every** admitted run that forms the line, and a solver has one
(`Readings.solves`).  The constant is `c = 32`; the size is the number of occupied nodes,
`n` (`blockInstance_config_card`).

**Non-vacuity** (`stay_meets_line`).  The stationary oblivious program meets the goal, with a
uniform move bound and **zero** moves, on the admitted line start `lineInstance L` (`L ≥ 1`),
under every admitted run, and an admitted run exists (since the 2b of hub task 145: the SILBOT
stay program and the round-robin run `SilbotRow.rrRun`; before it, `stay_meets_axis_line` over
the old engine, all particles active in every round, a common orientation).  So the goal can be met, smaller values of the measure exist, and the
`Ω(n²)` comes from the compact start.  Whether some program solves **every** admitted instance
(the hypothesis of the row) is the upper bound of the variant ([Navarra2023Line], row
`obligation_Navarra2023Line_silbot_line_0`), not proved here.

[Derakhshandeh2015Leader]: https://arxiv.org/abs/1503.07991
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.LineWorkLower

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.Amoebot

/-- A lattice step changes the column by at most one. -/
theorem dirVec_fst_abs (d : ZMod 6) : |(dirVec d).1| ≤ 1 := by
  fin_cases d <;> simp [dirVec]

/-- Every node a particle occupies after its *Move* is within one column of a node it occupied
before (an expansion adds a neighbour of the head; the other actions keep a subset). -/
theorem moveFrom_fst {ι : Type*} (c : ι → Amp) (p : Amp) (o : LocalOrientation) (a : AmpAction) :
    ∀ y ∈ (moveFrom c p o a).occupied, ∃ z ∈ p.occupied, |y.1 - z.1| ≤ 1 := by
  classical
  have hsub : ∀ q : Amp, q.occupied ⊆ p.occupied →
      ∀ y ∈ q.occupied, ∃ z ∈ p.occupied, |y.1 - z.1| ≤ 1 :=
    fun q hq y hy => ⟨y, hq hy, by simp⟩
  cases p with
  | mk hd tl =>
    cases tl with
    | some t =>
        apply hsub
        cases a with
        | handover d =>
            simp only [moveFrom]
            split
            · intro y hy; simp [Amp.occupied] at hy ⊢; left; exact hy
            · exact subset_rfl
        | _ => intro y hy; simp [moveFrom, Amp.occupied] at hy ⊢; tauto
    | none =>
        intro y hy
        refine ⟨hd, by simp [Amp.occupied], ?_⟩
        cases a with
        | expand d =>
            simp only [moveFrom] at hy
            split at hy
            · simp [Amp.occupied] at hy; subst hy; simp
            · simp only [Amp.occupied, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl
              · simp
              · simp only [Amp.neighbour, Prod.fst_add, add_sub_cancel_left]
                exact dirVec_fst_abs _
        | _ => simp [moveFrom, Amp.occupied] at hy; subst hy; simp

/-- One round of an execution moves every occupied node of a particle by at most one column. -/
theorem step_fst {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (t : ℕ) (i : Fin n) :
    ∀ y ∈ ((e.conf (t + 1) i).1.1).occupied, ∃ z ∈ ((e.conf t i).1.1).occupied,
      |y.1 - z.1| ≤ 1 := by
  rw [e.step_eq t]
  by_cases hi : i ∈ e.sched t
  · rw [step_active_position _ _ _ _ _ hi]
    exact moveFrom_fst _ _ _ _
  · rw [step_inactive _ _ _ _ _ hi]
    intro y hy
    exact ⟨y, hy, by simp⟩

/-- The moves of the particle `i` in the first `T` rounds. -/
noncomputable def particleMoves {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (i : Fin n) (T : ℕ) : ℕ := by
  classical
  exact ∑ t ∈ Finset.range T,
    if ((e.conf (t + 1) i).1.1).occupied ≠ ((e.conf t i).1.1).occupied then 1 else 0

/-- The moves of a run are the sum of the moves of its particles. -/
theorem movesUpTo_eq_sum {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (T : ℕ) :
    Amoebot.movesUpTo e T = ∑ i, particleMoves e i T := by
  classical
  unfold Amoebot.movesUpTo particleMoves Amoebot.roundMoves
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- A particle that starts contracted in the column `s` occupies, after `T` rounds, only nodes
within `particleMoves e i T` columns of `s`. -/
theorem fst_le_particleMoves {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (i : Fin n)
    (h0 : ((e.conf 0 i).1.1).tail = none) :
    ∀ T, ∀ y ∈ ((e.conf T i).1.1).occupied,
      |y.1 - ((e.conf 0 i).1.1).head.1| ≤ particleMoves e i T := by
  classical
  intro T
  induction T with
  | zero =>
      intro y hy
      rw [Amp.occupied_of_contracted _ h0, Finset.mem_singleton] at hy
      subst hy
      simp
  | succ T ih =>
      intro y hy
      have hsucc : particleMoves e i (T + 1) = particleMoves e i T +
          (if ((e.conf (T + 1) i).1.1).occupied ≠ ((e.conf T i).1.1).occupied then 1 else 0) := by
        unfold particleMoves
        rw [Finset.sum_range_succ]
      by_cases hc : ((e.conf (T + 1) i).1.1).occupied = ((e.conf T i).1.1).occupied
      · rw [hsucc]
        simp only [ne_eq, hc, not_true_eq_false, ↓reduceIte, add_zero]
        exact ih y (hc ▸ hy)
      · rw [hsucc]
        simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte]
        obtain ⟨z, hz, hyz⟩ := step_fst e T i y hy
        have := ih z hz
        push_cast
        calc |y.1 - ((e.conf 0 i).1.1).head.1|
            = |(y.1 - z.1) + (z.1 - ((e.conf 0 i).1.1).head.1)| := by ring_nf
          _ ≤ |y.1 - z.1| + |z.1 - ((e.conf 0 i).1.1).head.1| := abs_add_le _ _
          _ ≤ 1 + (particleMoves e i T : ℤ) := add_le_add hyz this
          _ = (particleMoves e i T : ℤ) + 1 := by ring


open MobilityMatters.Survey.ShapeFormationAmoebots (occupiedSet) in
/-- **The counting bound.** If every particle starts contracted in one of the columns
`0, …, k - 1` and the particles occupy a translate of the line of `L` nodes after `T` rounds, then
`D · (L - k - 2D) ≤ 2 · moves`: at least `L - k - 2D` nodes of the line are `D` columns away from
every start column, each is occupied by a particle that made at least `D` moves, and a particle
occupies at most two nodes. -/
theorem line_work_lower {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (k D L : ℕ)
    (h0 : ∀ i, ((e.conf 0 i).1.1).tail = none ∧ 0 ≤ ((e.conf 0 i).1.1).head.1 ∧
      ((e.conf 0 i).1.1).head.1 < k)
    (T : ℕ) (hT : MobilityMatters.Specs.IsTranslateOf (occupiedSet e T) (lineNodes L)) :
    D * (L - (k + 2 * D)) ≤ 2 * Amoebot.movesUpTo e T := by
  classical
  obtain ⟨v, hv⟩ := hT
  set a : ℤ := v.1 with ha
  let far : ℕ → Prop := fun j => (k : ℤ) - 1 + D ≤ a + j ∨ a + j ≤ -(D : ℤ)
  let Y := (Finset.range L).filter far
  let NF := (Finset.range L).filter (fun j => ¬ far j)
  have hYNF : Y.card + NF.card = L := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hNF : NF.card ≤ k + 2 * D := by
    have hinj : Set.InjOn (fun j : ℕ => (j : ℤ)) NF := fun x _ y _ h => by
      simpa using h
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : NF.image (fun j : ℕ => (j : ℤ)) ⊆
        Finset.Ioo (-(D : ℤ) - a) ((k : ℤ) - 1 + D - a) := by
      intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [NF, far, Finset.mem_filter, not_or, not_le] at hj
      simp only [Finset.mem_Ioo]
      omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Ioo]
    omega
  let F := (Finset.univ : Finset (Fin n)).filter (fun i => D ≤ particleMoves e i T)
  let g : ℕ → Node := fun j => (a + j, v.2)
  have hY : Y.card ≤ 2 * F.card := by
    have hinj : Set.InjOn g Y := fun x _ y _ h => by
      simp only [g, Prod.mk.injEq] at h
      omega
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : Y.image g ⊆ F.biUnion (fun i => ((e.conf T i).1.1).occupied) := by
      intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [Y, Finset.mem_filter, Finset.mem_range] at hj
      have hocc : g j ∈ occupiedSet e T := by
        rw [hv]
        refine ⟨((j : ℤ), 0), lineNodes.mem L j hj.1, ?_⟩
        simp [g, ha, Prod.ext_iff, add_comm]
      obtain ⟨i, hi⟩ := hocc
      rw [Finset.mem_biUnion]
      refine ⟨i, ?_, hi⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := fst_le_particleMoves e i (h0 i).1 T _ hi
      obtain ⟨-, hs0, hsk⟩ := h0 i
      simp only [g] at hle
      have hfar := hj.2
      simp only [far] at hfar
      have : (D : ℤ) ≤ (particleMoves e i T : ℤ) := by
        rcases hfar with hf | hf
        · have h1 : (D : ℤ) ≤ a + j - ((e.conf 0 i).1.1).head.1 := by omega
          exact h1.trans ((le_abs_self _).trans hle)
        · have h1 : (D : ℤ) ≤ -(a + j - ((e.conf 0 i).1.1).head.1) := by omega
          exact h1.trans ((neg_le_abs _).trans hle)
      exact_mod_cast this
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ i ∈ F, (((e.conf T i).1.1).occupied).card ≤ ∑ _i ∈ F, 2 :=
          Finset.sum_le_sum fun i _ => Amp.occupied_card_le _
      _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hF : F.card * D ≤ Amoebot.movesUpTo e T := by
    rw [movesUpTo_eq_sum]
    calc F.card * D = ∑ _i ∈ F, D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ F, particleMoves e i T :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i, particleMoves e i T :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.zero_le _)
  have hYL : L - (k + 2 * D) ≤ Y.card := by omega
  calc D * (L - (k + 2 * D)) ≤ D * Y.card := Nat.mul_le_mul_left _ hYL
    _ ≤ D * (2 * F.card) := Nat.mul_le_mul_left _ hY
    _ = 2 * (F.card * D) := by ring
    _ ≤ 2 * Amoebot.movesUpTo e T := Nat.mul_le_mul_left _ hF

/-! ## Any axis (hub task 316): the argument on a coordinate that a step changes by at most one

The variant's own goal (`ExecGoalAxisLine`, hub task 316) asks for a line along **some** axis.
A line along the axis `0` has distinct first coordinates; lines along the axes `1` and `2`
(`axisVec 1 = (0, 1)`, `axisVec 2 = (-1, 1)`) have distinct second coordinates.  The lemmas
below are the column lemmas above for any additive coordinate `π : Node →+ ℤ` that a lattice
step changes by at most one: the first (`dirVec_abs_fst`) and the second (`dirVec_abs_snd`). -/

/-- A lattice step changes the first coordinate by at most one. -/
theorem dirVec_abs_fst (d : ZMod 6) : |(AddMonoidHom.fst ℤ ℤ) (dirVec d)| ≤ 1 := by
  fin_cases d <;> simp [dirVec]

/-- A lattice step changes the second coordinate by at most one. -/
theorem dirVec_abs_snd (d : ZMod 6) : |(AddMonoidHom.snd ℤ ℤ) (dirVec d)| ≤ 1 := by
  fin_cases d <;> simp [dirVec]

/-- `moveFrom_fst` for a coordinate `π` that a lattice step changes by at most one. -/
theorem moveFrom_proj (π : Node →+ ℤ) (hπ : ∀ d, |π (dirVec d)| ≤ 1) {ι : Type*}
    (c : ι → Amp) (p : Amp) (o : LocalOrientation) (a : AmpAction) :
    ∀ y ∈ (moveFrom c p o a).occupied, ∃ z ∈ p.occupied, |π y - π z| ≤ 1 := by
  classical
  have hsub : ∀ q : Amp, q.occupied ⊆ p.occupied →
      ∀ y ∈ q.occupied, ∃ z ∈ p.occupied, |π y - π z| ≤ 1 :=
    fun q hq y hy => ⟨y, hq hy, by simp⟩
  cases p with
  | mk hd tl =>
    cases tl with
    | some t =>
        apply hsub
        cases a with
        | handover d =>
            simp only [moveFrom]
            split
            · intro y hy; simp [Amp.occupied] at hy ⊢; left; exact hy
            · exact subset_rfl
        | _ => intro y hy; simp [moveFrom, Amp.occupied] at hy ⊢; tauto
    | none =>
        intro y hy
        refine ⟨hd, by simp [Amp.occupied], ?_⟩
        cases a with
        | expand d =>
            simp only [moveFrom] at hy
            split at hy
            · simp [Amp.occupied] at hy; subst hy; simp
            · simp only [Amp.occupied, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl
              · simp
              · simp only [Amp.neighbour, map_add, add_sub_cancel_left]
                exact hπ _
        | _ => simp [moveFrom, Amp.occupied] at hy; subst hy; simp

/-- `step_fst` for a coordinate `π` that a lattice step changes by at most one. -/
theorem step_proj (π : Node →+ ℤ) (hπ : ∀ d, |π (dirVec d)| ≤ 1) {n : ℕ} {S : Type}
    {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (t : ℕ) (i : Fin n) :
    ∀ y ∈ ((e.conf (t + 1) i).1.1).occupied, ∃ z ∈ ((e.conf t i).1.1).occupied,
      |π y - π z| ≤ 1 := by
  rw [e.step_eq t]
  by_cases hi : i ∈ e.sched t
  · rw [step_active_position _ _ _ _ _ hi]
    exact moveFrom_proj π hπ _ _ _ _
  · rw [step_inactive _ _ _ _ _ hi]
    intro y hy
    exact ⟨y, hy, by simp⟩

/-- `fst_le_particleMoves` for a coordinate `π` that a lattice step changes by at most one. -/
theorem proj_le_particleMoves (π : Node →+ ℤ) (hπ : ∀ d, |π (dirVec d)| ≤ 1) {n : ℕ}
    {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (i : Fin n)
    (h0 : ((e.conf 0 i).1.1).tail = none) :
    ∀ T, ∀ y ∈ ((e.conf T i).1.1).occupied,
      |π y - π ((e.conf 0 i).1.1).head| ≤ particleMoves e i T := by
  classical
  intro T
  induction T with
  | zero =>
      intro y hy
      rw [Amp.occupied_of_contracted _ h0, Finset.mem_singleton] at hy
      subst hy
      simp
  | succ T ih =>
      intro y hy
      have hsucc : particleMoves e i (T + 1) = particleMoves e i T +
          (if ((e.conf (T + 1) i).1.1).occupied ≠ ((e.conf T i).1.1).occupied then 1 else 0) := by
        unfold particleMoves
        rw [Finset.sum_range_succ]
      by_cases hc : ((e.conf (T + 1) i).1.1).occupied = ((e.conf T i).1.1).occupied
      · rw [hsucc]
        simp only [ne_eq, hc, not_true_eq_false, ↓reduceIte, add_zero]
        exact ih y (hc ▸ hy)
      · rw [hsucc]
        simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte]
        obtain ⟨z, hz, hyz⟩ := step_proj π hπ e T i y hy
        have := ih z hz
        push_cast
        calc |π y - π ((e.conf 0 i).1.1).head|
            = |(π y - π z) + (π z - π ((e.conf 0 i).1.1).head)| := by ring_nf
          _ ≤ |π y - π z| + |π z - π ((e.conf 0 i).1.1).head| := abs_add_le _ _
          _ ≤ 1 + (particleMoves e i T : ℤ) := add_le_add hyz this
          _ = (particleMoves e i T : ℤ) + 1 := by ring

open MobilityMatters.Survey.ShapeFormationAmoebots (occupiedSet) in
/-- **The counting bound on a coordinate.**  If every particle starts contracted with its
coordinate `π` in `0, …, k - 1`, and after `T` rounds the particles occupy `L` nodes `g j`,
`j < L`, with `π (g j) = c + j`, then `D · (L - k - 2D) ≤ 2 · moves` (the argument of
`line_work_lower`, on the coordinate `π`). -/
theorem proj_work_lower (π : Node →+ ℤ) (hπ : ∀ d, |π (dirVec d)| ≤ 1) {n : ℕ} {S : Type}
    {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (k D L : ℕ)
    (h0 : ∀ i, ((e.conf 0 i).1.1).tail = none ∧ 0 ≤ π ((e.conf 0 i).1.1).head ∧
      π ((e.conf 0 i).1.1).head < k)
    (T : ℕ) (g : ℕ → Node) (c : ℤ) (hg : ∀ j : ℕ, π (g j) = c + j)
    (hocc : ∀ j < L, g j ∈ occupiedSet e T) :
    D * (L - (k + 2 * D)) ≤ 2 * Amoebot.movesUpTo e T := by
  classical
  let far : ℕ → Prop := fun j => (k : ℤ) - 1 + D ≤ c + j ∨ c + j ≤ -(D : ℤ)
  let Y := (Finset.range L).filter far
  let NF := (Finset.range L).filter (fun j => ¬ far j)
  have hYNF : Y.card + NF.card = L := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hNF : NF.card ≤ k + 2 * D := by
    have hinj : Set.InjOn (fun j : ℕ => (j : ℤ)) NF := fun x _ y _ h => by
      simpa using h
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : NF.image (fun j : ℕ => (j : ℤ)) ⊆
        Finset.Ioo (-(D : ℤ) - c) ((k : ℤ) - 1 + D - c) := by
      intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [NF, far, Finset.mem_filter, not_or, not_le] at hj
      simp only [Finset.mem_Ioo]
      omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Ioo]
    omega
  let F := (Finset.univ : Finset (Fin n)).filter (fun i => D ≤ particleMoves e i T)
  have hY : Y.card ≤ 2 * F.card := by
    have hinj : Set.InjOn g Y := fun x _ y _ h => by
      have h1 := congrArg π h
      rw [hg, hg] at h1
      omega
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : Y.image g ⊆ F.biUnion (fun i => ((e.conf T i).1.1).occupied) := by
      intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [Y, Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨i, hi⟩ := hocc j hj.1
      rw [Finset.mem_biUnion]
      refine ⟨i, ?_, hi⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := proj_le_particleMoves π hπ e i (h0 i).1 T _ hi
      obtain ⟨-, hs0, hsk⟩ := h0 i
      rw [hg] at hle
      have hfar := hj.2
      simp only [far] at hfar
      have : (D : ℤ) ≤ (particleMoves e i T : ℤ) := by
        rcases hfar with hf | hf
        · have h1 : (D : ℤ) ≤ c + j - π ((e.conf 0 i).1.1).head := by omega
          exact h1.trans ((le_abs_self _).trans hle)
        · have h1 : (D : ℤ) ≤ -(c + j - π ((e.conf 0 i).1.1).head) := by omega
          exact h1.trans ((neg_le_abs _).trans hle)
      exact_mod_cast this
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ i ∈ F, (((e.conf T i).1.1).occupied).card ≤ ∑ _i ∈ F, 2 :=
          Finset.sum_le_sum fun i _ => Amp.occupied_card_le _
      _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hF : F.card * D ≤ Amoebot.movesUpTo e T := by
    rw [movesUpTo_eq_sum]
    calc F.card * D = ∑ _i ∈ F, D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ F, particleMoves e i T :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i, particleMoves e i T :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.zero_le _)
  have hYL : L - (k + 2 * D) ≤ Y.card := by omega
  calc D * (L - (k + 2 * D)) ≤ D * Y.card := Nat.mul_le_mul_left _ hYL
    _ ≤ D * (2 * F.card) := Nat.mul_le_mul_left _ hY
    _ = 2 * (F.card * D) := by ring
    _ ≤ 2 * Amoebot.movesUpTo e T := Nat.mul_le_mul_left _ hF

open MobilityMatters.Survey.ShapeFormationAmoebots (occupiedSet axisLine axisVec) in
/-- **The counting bound for a line on any axis** (hub task 316).  If every particle starts
contracted with both coordinates in `0, …, k - 1` and the particles occupy a translate of the
line of `L` nodes along the axis `a` after `T` rounds, then `D · (L - k - 2D) ≤ 2 · moves`: the
axis `0` on the first coordinate, the axes `1` and `2` on the second. -/
theorem axis_work_lower {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (k D L : ℕ)
    (h0 : ∀ i, ((e.conf 0 i).1.1).tail = none ∧ 0 ≤ ((e.conf 0 i).1.1).head.1 ∧
      ((e.conf 0 i).1.1).head.1 < k ∧ 0 ≤ ((e.conf 0 i).1.1).head.2 ∧
      ((e.conf 0 i).1.1).head.2 < k)
    (T : ℕ) (a : Fin 3)
    (hT : MobilityMatters.Specs.IsTranslateOf (occupiedSet e T) (axisLine L a : Set Node)) :
    D * (L - (k + 2 * D)) ≤ 2 * Amoebot.movesUpTo e T := by
  obtain ⟨v, hv⟩ := hT
  have hocc : ∀ j < L,
      ((j : ℤ) * (axisVec a).1, (j : ℤ) * (axisVec a).2) + v ∈ occupiedSet e T := by
    intro j hj
    rw [hv]
    exact ⟨((j : ℤ) * (axisVec a).1, (j : ℤ) * (axisVec a).2),
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩), rfl⟩
  have ha : ∀ b : Fin 3, b = 0 ∨ b = 1 ∨ b = 2 := by decide
  rcases ha a with rfl | rfl | rfl
  · exact proj_work_lower (AddMonoidHom.fst ℤ ℤ) dirVec_abs_fst e k D L
      (fun i => ⟨(h0 i).1, (h0 i).2.1, (h0 i).2.2.1⟩) T _ v.1
      (fun j => by simp [axisVec]; ring) hocc
  · exact proj_work_lower (AddMonoidHom.snd ℤ ℤ) dirVec_abs_snd e k D L
      (fun i => ⟨(h0 i).1, (h0 i).2.2.2.1, (h0 i).2.2.2.2⟩) T _ v.2
      (fun j => by simp [axisVec]; ring) hocc
  · exact proj_work_lower (AddMonoidHom.snd ℤ ℤ) dirVec_abs_snd e k D L
      (fun i => ⟨(h0 i).1, (h0 i).2.2.2.1, (h0 i).2.2.2.2⟩) T _ v.2
      (fun j => by simp [axisVec]; ring) hocc


/-- The **block** of `k × k` nodes `(a, b)`, `a, b < k`: the "square shape" of the lattice. -/
def blockNodes (k : ℕ) : Set Node := {x | ∃ a b : ℕ, a < k ∧ b < k ∧ x = ((a : ℤ), (b : ℤ))}

/-- The node of the particle `i` in the block start. -/
def blockPos (k : ℕ) (i : ℕ) : Node := (((i / k : ℕ) : ℤ), ((i % k : ℕ) : ℤ))

/-- Distinct particles of the block start sit on distinct nodes. -/
theorem blockPos_injOn (k : ℕ) {i j : ℕ} (h : blockPos k i = blockPos k j) : i = j := by
  simp only [blockPos, Prod.mk.injEq, Nat.cast_inj] at h
  rw [← Nat.div_add_mod i k, ← Nat.div_add_mod j k, h.1, h.2]

/-- The **block start** of `k²` particles. -/
def blockInstance (k : ℕ) : MatterInstance where
  n := k * k
  init := fun i => ⟨blockPos k i.val, none⟩
  target := lineNodes (k * k)
  object := lineNodes (k * k)
  site₁ := (0, 0)
  site₂ := (0, 0)
  sources := ∅
  cost := 0
  colour := fun _ => false
  h := 0
  α := 1
  δ := 0

/-- The block start occupies the block. -/
theorem blockInstance_occupied (k : ℕ) : (blockInstance k).occupied = blockNodes k := by
  ext x
  constructor
  · rintro ⟨i, hi⟩
    simp only [blockInstance, Amp.occupied, Finset.mem_singleton] at hi
    have hik : i.val < k * k := i.isLt
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hik)
    refine ⟨i.val / k, i.val % k, ?_, Nat.mod_lt _ hk, hi⟩
    exact Nat.div_lt_of_lt_mul hik
  · rintro ⟨a, b, ha, hb, rfl⟩
    have hi : a * k + b < k * k := by nlinarith
    refine ⟨⟨a * k + b, hi⟩, ?_⟩
    have hk : 0 < k := by omega
    simp only [blockInstance, Amp.occupied, Finset.mem_singleton, blockPos]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hb, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hb]
    simp

/-- The block is connected (shape axis `holes`). -/
theorem blockNodes_connected (k : ℕ) (hk : 1 ≤ k) : ConnectedShape (blockNodes k) := by
  have mem : ∀ a b : ℕ, a < k → b < k → ((a : ℤ), (b : ℤ)) ∈ blockNodes k :=
    fun a b ha hb => ⟨a, b, ha, hb, rfl⟩
  have col : ∀ b (hb : b < k), (induced (blockNodes k)).Reachable
      ⟨(((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)), mem 0 0 hk hk⟩ ⟨(((0 : ℕ) : ℤ), (b : ℤ)), mem 0 b hk hb⟩ := by
    intro b
    induction b with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ b ih =>
        intro hb
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        refine SimpleGraph.induce_adj.mpr ⟨1, ?_⟩
        simp [dirVec]
  have all : ∀ a (ha : a < k) b (hb : b < k), (induced (blockNodes k)).Reachable
      ⟨(((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)), mem 0 0 hk hk⟩ ⟨((a : ℤ), (b : ℤ)), mem a b ha hb⟩ := by
    intro a
    induction a with
    | zero => intro _ b hb; exact col b hb
    | succ a ih =>
        intro ha b hb
        refine (ih (by omega) b hb).trans (SimpleGraph.Adj.reachable ?_)
        refine SimpleGraph.induce_adj.mpr ⟨0, ?_⟩
        simp [dirVec]
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := ⟨⟨_, mem 0 0 hk hk⟩⟩)
  intro u v
  obtain ⟨a, b, ha, hb, hu⟩ := u.2
  obtain ⟨c, d, hc, hd, hv⟩ := v.2
  have hu' : u = ⟨((a : ℤ), (b : ℤ)), mem a b ha hb⟩ := Subtype.ext hu
  have hv' : v = ⟨((c : ℤ), (d : ℤ)), mem c d hc hd⟩ := Subtype.ext hv
  rw [hu', hv']
  exact (all a ha b hb).symm.trans (all c hc d hd)

/-- The block start is physically valid: contracted particles on distinct nodes. -/
theorem blockInstance_physicallyValid (k : ℕ) : (blockInstance k).PhysicallyValid := by
  refine ⟨fun i => by simp [blockInstance, Amp.WellFormed], ?_⟩
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hx hxj
  simp only [blockInstance, Amp.occupied, Finset.mem_singleton] at hx hxj
  exact hij (Fin.ext (blockPos_injOn k (hx.symm.trans hxj)))

/-- The size of the block start is `k²`. -/
theorem blockInstance_config_card (k : ℕ) : (blockInstance k).config.card = k * k := by
  unfold MatterInstance.config
  rw [Finset.card_biUnion]
  · simp only [blockInstance, Amp.occupied, Finset.card_singleton, Finset.sum_const, smul_eq_mul,
      mul_one]
    exact Finset.card_fin (k * k)
  · intro i _ j _ hij
    exact (blockInstance_physicallyValid k).2 i j hij

/-- **The block-to-edge instance** (hub task 316, row 3 of the variant `deterministic`,
restated; CONDITIONAL, not booked): the contracted block start of `k²` particles
(`blockInstance k`) with the target one edge `{(0, 0), (1, 0)}`, the base shape SF of
[DiLuna2020Shape], Theorem 2 (p. 13). -/
def blockEdgeInstance (k : ℕ) : MatterInstance :=
  { blockInstance k with target := {(0, 0), (1, 0)} }

/-- **The start family of row 3 of `deterministic`** (`obligation_lb_DiLuna2020Shape_deterministic_0`,
restated after the independent review of 25 Nov 2026, finding 10; the block start only): the
block starts of side `k ≥ 2` with the edge target.  Once the amended D2 goal (`GoalEquiv`,
`Goal.lean`) is the goal of the generated model `M` of the variant, the row reads
`NeedsOmegaTimeT M.onMoves (fun w => M.size w ^ 2) compactEdge`: every algorithm that solves
every admitted block-to-edge instance needs `Ω(n²)` moves on some of them.  This is the survey's
precondition "some initial configurations and shapes", proved by the distance argument of
Theorem 2 (whose own witness start is the hexagon `H_d`); the premise is weaker than "universal",
so the statement is at least as strong as the paper's.  The edge is a base shape (it contains an
edge, `hasEdge_edge`; its minimality is owed to the generator step that installs D2).
CONDITIONAL (E1): the model has no messages, so whether some Lean program solves this family is
open; if none does, the row is vacuously true.  The present translate-only statement is not
booked. -/
def compactEdge (w : MatterInstance) : Prop := ∃ k, 2 ≤ k ∧ w = blockEdgeInstance k

/-- The block-to-edge instance starts in the block. -/
theorem blockEdgeInstance_occupied (k : ℕ) :
    (blockEdgeInstance k).occupied = blockNodes k :=
  blockInstance_occupied k

/-- The target of the block-to-edge instance is one edge. -/
theorem blockEdgeInstance_target (k : ℕ) :
    (blockEdgeInstance k).target = ({(0, 0), (1, 0)} : Set Node) := rfl

/-- The line of `L` nodes as a finite set. -/
theorem lineNodes_eq (L : ℕ) :
    lineNodes L = ↑((Finset.range L).image (fun j : ℕ => ((j : ℤ), (0 : ℤ)))) := by
  ext x
  simp [lineNodes, eq_comm]

/-- The line is finite. -/
theorem lineNodes_finite (L : ℕ) : (lineNodes L).Finite := by
  rw [lineNodes_eq]; exact Finset.finite_toSet _

/-- The line of `L` nodes has `L` nodes. -/
theorem lineNodes_ncard (L : ℕ) : (lineNodes L).ncard = L := by
  rw [lineNodes_eq, Set.ncard_coe_finset, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  simpa using h


/-! ## The row -/

/-- On an admitted instance with a uniform move bound, the move measure is itself a move bound. -/
theorem moveBound_moves (R : Readings) {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (hc : w.n = p.particles ∧ R.shape w.occupied ∧ w.PhysicallyValid)
    (h : ∃ m, R.MoveBound p w m) : R.MoveBound p w (R.moves p w) := by
  classical
  unfold Readings.moves
  split_ifs
  exact Nat.find_spec h

/-- In the block start every particle is contracted in one of the columns `0, …, k - 1`. -/
theorem blockInstance_start (k : ℕ) (i : Fin (blockInstance k).n) :
    ((blockInstance k).init i).tail = none ∧ 0 ≤ ((blockInstance k).init i).head.1 ∧
      ((blockInstance k).init i).head.1 < k := by
  refine ⟨rfl, by simp only [blockInstance, blockPos]; positivity, ?_⟩
  have hi : i.val < k * k := i.isLt
  have : i.val / k < k := Nat.div_lt_of_lt_mul hi
  simp only [blockInstance, blockPos]
  exact_mod_cast this

/-! ## The row over the variant's own goal (hub task 316)

The coordinator ruling of 25 Nov 2026 on hub task 316 gives the variant `silbot-line` its own
goal (`Assemble/Matter/Assumptions/Goal/ShapeFormationAmoebots/SilbotLine.lean`): a line of `n`
nodes along **some** axis, kept, with every particle contracted ([Navarra2023Line],
Definition 2), from a contracted start.  Until the generator patch of hub task 316 is applied,
`model_silbot_line` reads the family goal; `model_axis` is the model the patch produces (the
variant's parts with that goal), so the row below is the row over the regenerated model, and the
row above becomes `lb_axis` once the model is regenerated. -/

open MobilityMatters.Survey.ShapeFormationAmoebots.Models in
/-- The parts of the variant `silbot-line` with the variant's own goal (hub task 316). -/
def parts_axis : Amoebot.Parts :=
  { parts_silbot_line with
    goal := MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.SilbotLine.meaning }

open MobilityMatters.Survey.ShapeFormationAmoebots.Models in
/-- The model of the variant `silbot-line` with the variant's own goal: the model that the
generator patch of hub task 316 produces as `model_silbot_line`. -/
noncomputable def model_axis : Model :=
  Amoebot.assembleT axes_silbot_line familyGoal parts_axis

/-- The assumptions of `model_axis` are the ones the survey records for the variant. -/
theorem model_axis_assumptions :
    model_axis.assumptions = Claims.shape_formation_amoebots.assumptions_silbot_line := by
  decide

/-- In the block start every particle is contracted, with both coordinates in `0, …, k - 1`. -/
theorem blockInstance_start_axis (k : ℕ) (i : Fin (blockInstance k).n) :
    ((blockInstance k).init i).tail = none ∧ 0 ≤ ((blockInstance k).init i).head.1 ∧
      ((blockInstance k).init i).head.1 < k ∧ 0 ≤ ((blockInstance k).init i).head.2 ∧
      ((blockInstance k).init i).head.2 < k := by
  obtain ⟨h1, h2, h3⟩ := blockInstance_start k i
  refine ⟨h1, h2, h3, by simp only [blockInstance, blockPos]; positivity, ?_⟩
  have hi : i.val < k * k := i.isLt
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have : i.val % k < k := Nat.mod_lt _ hk
  simp only [blockInstance, blockPos]
  exact_mod_cast this

/-- **Row 12 over the variant's own goal: [Derakhshandeh2015Leader], Lemma 7** (hub task 316) —
`Ω(n²)` moves for line formation **on any axis**, with every particle contracted at the end,
over `model_axis` on its move measure, with the constant `c = 32`, witnessed by the block start
of `(4(N + 1))²` particles.  The premise is the paper's: the algorithm forms a line (on some
axis) from every admitted start. -/
theorem lb_axis :
    Claims.shape_formation_amoebots.obligation_lb_Derakhshandeh2015Leader_silbot_line_0
      model_axis model_axis_assumptions := by
  intro u hsol
  refine ⟨32, by norm_num, fun N => ?_⟩
  have hk : 1 ≤ 4 * (N + 1) := by omega
  have hadm : model_axis.onMoves.admits u (blockInstance (4 * (N + 1))) := by
    refine (Amoebot.assembleT_admits _ _ _ u _).2 ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show 0 < 4 * (N + 1) * (4 * (N + 1)); positivity
    · show ConnectedShape _
      rw [blockInstance_occupied]; exact blockNodes_connected _ hk
    · exact blockInstance_physicallyValid _
    · show ∀ i, ((blockInstance (4 * (N + 1))).init i).tail = none
      exact fun _ => rfl
  refine ⟨blockInstance (4 * (N + 1)), hadm, trivial, ?_, ?_⟩
  · show N ≤ (blockInstance (4 * (N + 1))).config.card ^ 2
    rw [blockInstance_config_card]
    have h1 : N ≤ 4 * (N + 1) * (4 * (N + 1)) := by nlinarith
    exact h1.trans (Nat.le_self_pow two_ne_zero _)
  · by_cases hb : model_axis.onMoves.timeBounded u (blockInstance (4 * (N + 1)))
    · right
      have hs := hsol _ hadm trivial
      obtain ⟨e, he⟩ := hs.1
      obtain ⟨-, -, htask⟩ := hs.2 e he
      obtain ⟨T, ⟨a, hT⟩, -, -⟩ := htask
      have h0 : ∀ i, ((e.conf 0 i).1.1).tail = none ∧ 0 ≤ ((e.conf 0 i).1.1).head.1 ∧
          ((e.conf 0 i).1.1).head.1 < ((4 * (N + 1) : ℕ) : ℤ) ∧
          0 ≤ ((e.conf 0 i).1.1).head.2 ∧
          ((e.conf 0 i).1.1).head.2 < ((4 * (N + 1) : ℕ) : ℤ) := by
        intro i
        have hpos : (e.conf 0 i).1.1 = (blockInstance (4 * (N + 1))).init i := by
          rw [he.1]; rfl
        rw [hpos]
        exact blockInstance_start_axis _ i
      have hlow := axis_work_lower e (4 * (N + 1)) (4 * ((N + 1) * (N + 1)))
        (4 * (N + 1) * (4 * (N + 1))) h0 T a hT
      have hup : Amoebot.movesUpTo e T ≤ model_axis.onMoves.time u
          (blockInstance (4 * (N + 1))) :=
        (moveBound_moves _ _ _ hadm.1 hb).2 e he T
      show (blockInstance (4 * (N + 1))).config.card ^ 2 ≤ 32 * _ + 32
      rw [blockInstance_config_card]
      generalize model_axis.onMoves.time u (blockInstance (4 * (N + 1))) = mv at hup ⊢
      generalize Amoebot.movesUpTo e T = mu at hlow hup
      have hq : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_self _
      generalize hQ : (N + 1) * (N + 1) = Q at hq hlow
      have e1 : 4 * (N + 1) * (4 * (N + 1)) = 16 * Q := by rw [← hQ]; ring
      rw [e1] at hlow ⊢
      have e2 : 16 * Q - (4 * (N + 1) + 2 * (4 * Q)) ≥ 4 * Q := by omega
      have e3 : 4 * Q * (4 * Q) ≤ 2 * mu :=
        (Nat.mul_le_mul_left _ e2).trans hlow
      nlinarith
    · exact Or.inl hb



/-! ## Non-vacuity: the goal is met, with no move, on an admitted line start -/

/-- The **stationary** program: one state, every particle stays put.  It is oblivious. -/
def stayProgram : MatterProgram 1 1 where
  init := 0
  compute _ s _ := (.stay, s, fun _ => none)
  leader _ := False
  battery _ := 0
  harvest _ := 0
  spin _ := 0
  particles := 1
  bound := 0

/-- Under a program whose action is always `stay`, no particle ever moves. -/
theorem stay_positions {k q : ℕ} {p : MatterProgram k q}
    (hp : ∀ v s m, (p.compute v s m).1 = .stay) (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n))
    (h0 : e.conf 0 = initialConfiguration (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)
      (fun i => w.init i)) :
    ∀ t i, (e.conf t i).1.1 = w.init i := by
  intro t
  induction t with
  | zero => intro i; rw [h0]; rfl
  | succ t ih =>
      intro i
      rw [e.step_eq t]
      by_cases hi : i ∈ e.sched t
      · rw [step_active_position _ _ _ _ _ hi]
        show moveFrom _ _ _ (p.compute _ _ _).1 = _
        rw [hp]
        exact ih i
      · rw [step_inactive _ _ _ _ _ hi]; exact ih i

/-! ## Non-vacuity over the variant's own goal (hub task 316) -/

/-- The line of `L` nodes along the axis `0` is the line `lineNodes L`. -/
theorem axisLine_zero_eq (L : ℕ) :
    (MobilityMatters.Survey.ShapeFormationAmoebots.axisLine L 0 : Set Node) = lineNodes L := by
  rw [lineNodes_eq, Finset.coe_inj]
  simp [MobilityMatters.Survey.ShapeFormationAmoebots.axisLine,
    MobilityMatters.Survey.ShapeFormationAmoebots.axisVec]

/-- The stationary program, as an algorithm of the model `model_axis`. -/
def stayAlgoAxis : model_axis.onMoves.Algo :=
  ⟨1, 1, stayProgram, ⟨⟨Nat.one_pos, le_rfl, fun _ _ _ => rfl⟩, rfl⟩⟩

/-- **Non-vacuity witness over the variant's own goal** (hub task 316).  The contracted line
start of `L ≥ 1` particles is admitted by `model_axis`, and the stationary program meets the goal
on it (a line along the axis `0`, every particle contracted) under every weak run, with a uniform
move bound and **no move at all**.  So the goal can be met and smaller values of the measure
exist; the `Ω(n²)` of `lb_axis` is about the compact start. -/
theorem stay_meets_axis_line (L : ℕ) (hL : 1 ≤ L) :
    model_axis.onMoves.admits stayAlgoAxis (lineInstance L) ∧
      model_axis.onMoves.Solves stayAlgoAxis (lineInstance L) ∧
      model_axis.onMoves.timeBounded stayAlgoAxis (lineInstance L) ∧
      model_axis.onMoves.time stayAlgoAxis (lineInstance L) = 0 := by
  have hadm : model_axis.onMoves.admits stayAlgoAxis (lineInstance L) := by
    refine (Amoebot.assembleT_admits _ _ _ stayAlgoAxis _).2 ⟨⟨hL, ?_, ?_⟩, ?_⟩
    · show ConnectedShape _
      rw [lineInstance_occupied]; exact lineNodes_connected _ hL
    · exact lineInstance_physicallyValid _
    · show ∀ i, ((lineInstance L).init i).tail = none
      exact fun _ => rfl
  -- the run in which every particle is active in every round
  let e₀ : Execution (amoebaSystem (Fin L))
      (({stayProgram with particles := max 1 L} : MatterProgram 1 1).toAlgorithm L) :=
    execOf (({stayProgram with particles := max 1 L} : MatterProgram 1 1).toAlgorithm L)
      (fun _ => Set.univ) (fun _ _ => ⟨0, false⟩)
      (initialConfiguration (amoebaSystem (Fin L))
        (({stayProgram with particles := max 1 L} : MatterProgram 1 1).toAlgorithm L)
        (fun i => (lineInstance L).init i))
  have hrun : parts_axis.readings.runAdmissible
      ({stayProgram with particles := max 1 L} : MatterProgram 1 1) (lineInstance L) e₀ := by
    refine ⟨rfl, ?_, rfl, fun _ _ _ => rfl⟩
    exact Assemble.Matter.Assumptions.Model.Scheduler.Weak.of_fair (by omega) e₀
      (fun _ t => ⟨t, le_rfl, trivial⟩)
  have hocc : ∀ (e : Execution (amoebaSystem (Fin L))
      (({stayProgram with particles := max 1 L} : MatterProgram 1 1).toAlgorithm L)),
      parts_axis.readings.runAdmissible
        ({stayProgram with particles := max 1 L} : MatterProgram 1 1) (lineInstance L) e →
      ∀ t, (fun i => (e.conf t i).1.1) = (lineInstance L).init :=
    fun e he t => funext (stay_positions (fun _ _ _ => rfl) (lineInstance L) e he.1 t)
  have hbound : parts_axis.readings.MoveBound
      ({stayProgram with particles := max 1 L} : MatterProgram 1 1) (lineInstance L) 0 := by
    refine ⟨⟨e₀, hrun⟩, fun e he T => ?_⟩
    have hz : ∀ t, Amoebot.roundMoves e t = 0 := by
      intro t
      unfold Amoebot.roundMoves
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have h1 := congrFun (hocc e he (t + 1)) i
      have h2 := congrFun (hocc e he t) i
      simp only at h1 h2
      rw [h1, h2]
      exact fun h => h rfl
    simp [Amoebot.movesUpTo, hz]
  refine ⟨hadm, ⟨⟨e₀, hrun⟩, fun e he => ⟨?_, trivial, ?_⟩⟩, ⟨0, hbound⟩,
    Nat.le_zero.mp (Readings.moves_le _ hbound)⟩
  all_goals
    have hS : ∀ t, occupiedNodes (fun i => (e.conf t i).1.1) = lineNodes L := fun t => by
      ext x
      constructor
      · rintro ⟨i, hi⟩
        rw [← lineInstance_occupied]
        exact ⟨i, (congrArg (fun a : Amp => x ∈ a.occupied)
          (stay_positions (fun _ _ _ => rfl) (lineInstance L) e he.1 t i)).mp hi⟩
      · intro hx
        rw [← lineInstance_occupied] at hx
        obtain ⟨i, hi⟩ := hx
        exact ⟨i, (congrArg (fun a : Amp => x ∈ a.occupied)
          (stay_positions (fun _ _ _ => rfl) (lineInstance L) e he.1 t i)).mpr hi⟩
  · constructor
    · exact (congrArg ConnectedShape (hS 0)).mpr (lineNodes_connected L hL)
    · exact (congrArg ConnectedShape (hS _)).mpr (lineNodes_connected L hL)
  · refine ⟨0, ⟨0, 0, (hS 0).trans ?_⟩, fun t _ => (hS t).trans (hS 0).symm, fun t _ i => ?_⟩
    · show lineNodes L =
        (· + (0 : Node)) '' (MobilityMatters.Survey.ShapeFormationAmoebots.axisLine L 0 : Set Node)
      rw [axisLine_zero_eq]
      ext x
      simp
    · rw [stay_positions (fun _ _ _ => rfl) (lineInstance L) e he.1 t i]
      rfl


/-! ## The row over the SILBOT model (hub task 145, coordinator 2b of 29 Nov 2026)

Since the 2b of hub task 145, `model_silbot_line` is the SILBOT engine's model
`Silbot.model _ Silbot.lineReading` (`Assemble/Matter/Silbot.lean`): a particle occupies its head
and, when expanded, the edge to its tail; the 2-hop view, committed expansions, forced
contractions and stale decisions are the sources'.  Its move measure is `Silbot.work`, the steps in
which the configuration changes (one expansion or one contraction each), and its programs are SILBOT
programs, so `lb_axis` (over the old engine's `model_axis`) is no longer the row.  The argument of
Lemma 7 is the same: a step changes the shape of at most one particle (`step_shape`); a changed shape
occupies only nodes within one lattice step of nodes it occupied before (`moveShape_proj`); so a
particle that starts contracted stays within `changes c i T` of its start on a coordinate
(`proj_le_changes`), and the changes of all particles are at most the work (`sum_changes_le_work`).
The counting is `proj_work_lower`'s. -/

namespace SilbotRow

open scoped Classical
open MobilityMatters.Survey.ShapeFormationAmoebots (axisLine axisVec)

/-- One SILBOT step changes the shapes of at most one particle, by its own `moveShape`. -/
theorem step_shape {ι : Type} [DecidableEq ι] (s : Silbot.State ι) (P : Silbot.Program)
    (sig : Silbot.Sensing) (o : ι → LocalOrientation) (e : Silbot.Event ι) :
    (s.step P sig o e).shape = s.shape ∨
      ∃ i a, (s.step P sig o e).shape = Function.update s.shape i (Silbot.moveShape s.shape i a) := by
  cases e with
  | idle => exact Or.inl rfl
  | look i =>
    left
    simp only [Silbot.State.step]
    split <;> rfl
  | move i =>
    simp only [Silbot.State.step]
    split
    · exact Or.inl rfl
    · next a _ => exact Or.inr ⟨i, a, rfl⟩

/-- A step of a run changes the shapes of at most one particle. -/
theorem run_step {ι : Type} [DecidableEq ι] (r : Silbot.Run ι) (P : Silbot.Program)
    (sig : Silbot.Sensing) (init : ι → Amp) (u : ℕ) :
    (r.state P sig init (u+1)).shape = (r.state P sig init u).shape ∨
      ∃ i a, (r.state P sig init (u+1)).shape =
        Function.update (r.state P sig init u).shape i
          (Silbot.moveShape (r.state P sig init u).shape i a) :=
  step_shape _ P sig r.orient (r.ev u)

/-- A changed shape occupies only nodes within one lattice step (on the coordinate `π`) of nodes
the particle occupied before: a contraction keeps its tail, an expansion adds a neighbour of the
head. -/
theorem moveShape_proj (π : Node →+ ℤ) (hπ : ∀ d, |π (dirVec d)| ≤ 1) {ι : Type}
    (c : ι → Amp) (i : ι) (a : Silbot.Decision) :
    ∀ y ∈ (Silbot.moveShape c i a).occupied, ∃ z ∈ (c i).occupied, |π y - π z| ≤ 1 := by
  have keep : ∀ y ∈ (c i).occupied, ∃ z ∈ (c i).occupied, |π y - π z| ≤ 1 :=
    fun y hy => ⟨y, hy, by simp⟩
  cases ht : (c i).tail with
  | some w =>
    by_cases hw : Silbot.occupiedAt c w
    · rw [Silbot.contract_blocked c i w a ht hw]; exact keep
    · rw [Silbot.contract_forced c i w a ht hw]
      intro y hy
      have hy' : y = w := by simpa [Amp.occupied] using hy
      subst hy'
      exact ⟨y, Amp.mem_occupied_tail _ _ ht, by simp⟩
  | none =>
    cases a with
    | stay =>
      have h : Silbot.moveShape c i .stay = c i := by simp [Silbot.moveShape, ht]
      rw [h]; exact keep
    | toward w =>
      by_cases he : lattice.Adj (c i).head w ∧ ¬ Silbot.edgeOccupied c (c i).head w
      · rw [Silbot.expand_on_free_edge c i w ht he.1 he.2]
        intro y hy
        have hy' : y = (c i).head ∨ y = w := by simpa [Amp.occupied] using hy
        refine ⟨(c i).head, Amp.mem_occupied_head _, ?_⟩
        rcases hy' with rfl | rfl
        · simp
        · obtain ⟨d, hd⟩ := he.1
          rw [hd, map_add, add_sub_cancel_left]
          exact hπ d
      · have h : Silbot.moveShape c i (.toward w) = c i := by simp [Silbot.moveShape, ht, he]
        rw [h]; exact keep

/-- The steps before `t` in which the shape of the particle `i` changes. -/
noncomputable def changes {ι : Type} (c : ℕ → ι → Amp) (i : ι) (t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range t, if c (u+1) i = c u i then 0 else 1

/-- **The changes of all particles are at most the work**: in a step at most one particle
changes, and then the configuration changes. -/
theorem sum_changes_le_work {n : ℕ} (r : Silbot.Run (Fin n)) (P : Silbot.Program)
    (sig : Silbot.Sensing) (init : Fin n → Amp) (t : ℕ) :
    ∑ i, changes (fun u => (r.state P sig init u).shape) i t ≤
      Silbot.work (fun u => (r.state P sig init u).shape) t := by
  unfold changes Silbot.work
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  by_cases heq : (r.state P sig init (u+1)).shape = (r.state P sig init u).shape
  · simp [heq]
  · rw [ite_eq_right heq]
    rcases run_step r P sig init u with h | ⟨k, a, h⟩
    · exact absurd h heq
    · calc ∑ i, (if (r.state P sig init (u+1)).shape i = (r.state P sig init u).shape i
              then 0 else 1)
            ≤ ∑ i : Fin n, if i = k then 1 else 0 := by
              apply Finset.sum_le_sum
              intro i _
              by_cases hik : i = k
              · subst hik
                split <;> simp
              · have hi : (r.state P sig init (u+1)).shape i = (r.state P sig init u).shape i := by
                  rw [h, Function.update_of_ne hik]
                simp [hi, hik]
        _ = 1 := by simp

/-- `proj_le_particleMoves` for SILBOT runs: a particle that starts contracted occupies, after
`T` steps, only nodes within `changes c i T` of its start on the coordinate `π`. -/
theorem proj_le_changes (π : Node →+ ℤ) (hπ : ∀ d, |π (dirVec d)| ≤ 1) {n : ℕ}
    (r : Silbot.Run (Fin n)) (P : Silbot.Program) (sig : Silbot.Sensing) (init : Fin n → Amp)
    (i : Fin n) (h0 : (init i).tail = none) :
    ∀ T, ∀ y ∈ ((r.state P sig init T).shape i).occupied,
      |π y - π (init i).head| ≤ changes (fun u => (r.state P sig init u).shape) i T := by
  intro T
  induction T with
  | zero =>
      intro y hy
      change y ∈ (init i).occupied at hy
      rw [Amp.occupied_of_contracted _ h0, Finset.mem_singleton] at hy
      subst hy
      simp
  | succ T ih =>
      intro y hy
      have hsucc : changes (fun u => (r.state P sig init u).shape) i (T + 1) =
          changes (fun u => (r.state P sig init u).shape) i T +
            (if (r.state P sig init (T+1)).shape i = (r.state P sig init T).shape i
              then 0 else 1) := by
        unfold changes
        rw [Finset.sum_range_succ]
      rw [hsucc]
      by_cases hc : (r.state P sig init (T+1)).shape i = (r.state P sig init T).shape i
      · rw [ite_eq_left hc, add_zero]
        exact ih y (hc ▸ hy)
      · rw [ite_eq_right hc]
        have hstep : ∃ z ∈ ((r.state P sig init T).shape i).occupied, |π y - π z| ≤ 1 := by
          rcases run_step r P sig init T with h | ⟨k, a, h⟩
          · exact absurd (congrFun h i) hc
          · rw [h] at hy
            by_cases hik : i = k
            · subst hik
              rw [Function.update_self] at hy
              exact moveShape_proj π hπ _ i a y hy
            · rw [Function.update_of_ne hik] at hy
              exact ⟨y, hy, by simp⟩
        obtain ⟨z, hz, hyz⟩ := hstep
        have := ih z hz
        push_cast
        calc |π y - π (init i).head|
            = |(π y - π z) + (π z - π (init i).head)| := by ring_nf
          _ ≤ |π y - π z| + |π z - π (init i).head| := abs_add_le _ _
          _ ≤ 1 + (changes (fun u => (r.state P sig init u).shape) i T : ℤ) := add_le_add hyz this
          _ = (changes (fun u => (r.state P sig init u).shape) i T : ℤ) + 1 := by ring

/-- **The counting bound on a coordinate, for SILBOT runs** (the argument of
`proj_work_lower`, with `changes` and `Silbot.work`): if every particle starts contracted with its
coordinate `π` in `0, …, k - 1`, and after `T` steps the occupied and semi-occupied nodes contain
`L` nodes `g j`, `j < L`, with `π (g j) = c + j`, then `D · (L - k - 2D) ≤ 2 · work`. -/
theorem proj_work_lower (π : Node →+ ℤ) (hπ : ∀ d, |π (dirVec d)| ≤ 1) {n : ℕ}
    (r : Silbot.Run (Fin n)) (P : Silbot.Program) (sig : Silbot.Sensing) (init : Fin n → Amp)
    (k D L : ℕ)
    (h0 : ∀ i, (init i).tail = none ∧ 0 ≤ π (init i).head ∧ π (init i).head < k)
    (T : ℕ) (g : ℕ → Node) (c : ℤ) (hg : ∀ j : ℕ, π (g j) = c + j)
    (hocc : ∀ j < L, g j ∈ Silbot.support (r.state P sig init T).shape) :
    D * (L - (k + 2 * D)) ≤ 2 * Silbot.work (fun u => (r.state P sig init u).shape) T := by
  classical
  let far : ℕ → Prop := fun j => (k : ℤ) - 1 + D ≤ c + j ∨ c + j ≤ -(D : ℤ)
  let Y := (Finset.range L).filter far
  let NF := (Finset.range L).filter (fun j => ¬ far j)
  have hYNF : Y.card + NF.card = L := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hNF : NF.card ≤ k + 2 * D := by
    have hinj : Set.InjOn (fun j : ℕ => (j : ℤ)) NF := fun x _ y _ h => by
      simpa using h
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : NF.image (fun j : ℕ => (j : ℤ)) ⊆
        Finset.Ioo (-(D : ℤ) - c) ((k : ℤ) - 1 + D - c) := by
      intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [NF, far, Finset.mem_filter, not_or, not_le] at hj
      simp only [Finset.mem_Ioo]
      omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Ioo]
    omega
  let F := (Finset.univ : Finset (Fin n)).filter
    (fun i => D ≤ changes (fun u => (r.state P sig init u).shape) i T)
  have hY : Y.card ≤ 2 * F.card := by
    have hinj : Set.InjOn g Y := fun x _ y _ h => by
      have h1 := congrArg π h
      rw [hg, hg] at h1
      omega
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : Y.image g ⊆ F.biUnion (fun i => ((r.state P sig init T).shape i).occupied) := by
      intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [Y, Finset.mem_filter, Finset.mem_range] at hj
      have hsup := hocc j hj.1
      rw [Silbot.support_eq_occupiedNodes] at hsup
      obtain ⟨i, hi⟩ := hsup
      rw [Finset.mem_biUnion]
      refine ⟨i, ?_, hi⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := proj_le_changes π hπ r P sig init i (h0 i).1 T _ hi
      obtain ⟨-, hs0, hsk⟩ := h0 i
      rw [hg] at hle
      have hfar := hj.2
      simp only [far] at hfar
      have : (D : ℤ) ≤ (changes (fun u => (r.state P sig init u).shape) i T : ℤ) := by
        rcases hfar with hf | hf
        · have h1 : (D : ℤ) ≤ c + j - π (init i).head := by omega
          exact h1.trans ((le_abs_self _).trans hle)
        · have h1 : (D : ℤ) ≤ -(c + j - π (init i).head) := by omega
          exact h1.trans ((neg_le_abs _).trans hle)
      exact_mod_cast this
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ i ∈ F, (((r.state P sig init T).shape i).occupied).card ≤ ∑ _i ∈ F, 2 :=
          Finset.sum_le_sum fun i _ => Amp.occupied_card_le _
      _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hF : F.card * D ≤ Silbot.work (fun u => (r.state P sig init u).shape) T := by
    calc F.card * D = ∑ _i ∈ F, D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ F, changes (fun u => (r.state P sig init u).shape) i T :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i, changes (fun u => (r.state P sig init u).shape) i T :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := sum_changes_le_work r P sig init T
  have hYL : L - (k + 2 * D) ≤ Y.card := by omega
  calc D * (L - (k + 2 * D)) ≤ D * Y.card := Nat.mul_le_mul_left _ hYL
    _ ≤ D * (2 * F.card) := Nat.mul_le_mul_left _ hY
    _ = 2 * (F.card * D) := by ring
    _ ≤ 2 * Silbot.work (fun u => (r.state P sig init u).shape) T := Nat.mul_le_mul_left _ hF

/-- **The counting bound for a line on any axis, for SILBOT runs**: the axis `0` on the first
coordinate, the axes `1` and `2` on the second (as `axis_work_lower`). -/
theorem axis_work_lower {n : ℕ} (r : Silbot.Run (Fin n)) (P : Silbot.Program)
    (sig : Silbot.Sensing) (init : Fin n → Amp) (k D L : ℕ)
    (h0 : ∀ i, (init i).tail = none ∧ 0 ≤ (init i).head.1 ∧ (init i).head.1 < k ∧
      0 ≤ (init i).head.2 ∧ (init i).head.2 < k)
    (T : ℕ) (a : Fin 3)
    (hT : MobilityMatters.Specs.IsTranslateOf (Silbot.support (r.state P sig init T).shape)
      (axisLine L a : Set Node)) :
    D * (L - (k + 2 * D)) ≤ 2 * Silbot.work (fun u => (r.state P sig init u).shape) T := by
  obtain ⟨v, hv⟩ := hT
  have hocc : ∀ j < L, ((j : ℤ) * (axisVec a).1, (j : ℤ) * (axisVec a).2) + v ∈
      Silbot.support (r.state P sig init T).shape := by
    intro j hj
    rw [hv]
    exact ⟨((j : ℤ) * (axisVec a).1, (j : ℤ) * (axisVec a).2),
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩), rfl⟩
  have ha : ∀ b : Fin 3, b = 0 ∨ b = 1 ∨ b = 2 := by decide
  rcases ha a with rfl | rfl | rfl
  · exact proj_work_lower (AddMonoidHom.fst ℤ ℤ) dirVec_abs_fst r P sig init k D L
      (fun i => ⟨(h0 i).1, (h0 i).2.1, (h0 i).2.2.1⟩) T _ v.1
      (fun j => by simp [axisVec]; ring) hocc
  · exact proj_work_lower (AddMonoidHom.snd ℤ ℤ) dirVec_abs_snd r P sig init k D L
      (fun i => ⟨(h0 i).1, (h0 i).2.2.2.1, (h0 i).2.2.2.2⟩) T _ v.2
      (fun j => by simp [axisVec]; ring) hocc
  · exact proj_work_lower (AddMonoidHom.snd ℤ ℤ) dirVec_abs_snd r P sig init k D L
      (fun i => ⟨(h0 i).1, (h0 i).2.2.2.1, (h0 i).2.2.2.2⟩) T _ v.2
      (fun j => by simp [axisVec]; ring) hocc

/-- A contracted start whose particles occupy disjoint nodes is a valid SILBOT start. -/
theorem valid_of_contracted {n : ℕ} (init : Fin n → Amp) (hc : ∀ i, (init i).tail = none)
    (hx : Exclusive init) : Silbot.Valid init := by
  refine ⟨fun i => by simp [Amp.WellFormed, hc i], fun i j hij => ⟨fun h => ?_, ?_⟩⟩
  · have hj : (init i).head ∈ (init j).occupied := by rw [h]; exact Amp.mem_occupied_head _
    exact Finset.disjoint_left.mp (hx i j hij) (Amp.mem_occupied_head _) hj
  · intro x y hu
    rcases hu with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [hc i] at h

end SilbotRow

open MobilityMatters.Survey.ShapeFormationAmoebots.Models in
open scoped Classical in
/-- **Row 12: [Derakhshandeh2015Leader], Lemma 7** — `Ω(n²)` moves for line formation over
`model_silbot_line` on its move measure, the SILBOT model of the 2b of hub task 145 (the moves are
`Silbot.work`, expansions plus contractions), with the constant `c = 32`, witnessed by the block
start of `(4(N + 1))²` particles: on every admitted run, the success step of a line on any axis
comes after at least `n²/32` changes.  No solver hypothesis is needed: a move bound already
provides an admitted run. -/
theorem obligation_lb_Derakhshandeh2015Leader_silbot_line_0 :
    Claims.shape_formation_amoebots.obligation_lb_Derakhshandeh2015Leader_silbot_line_0
      model_silbot_line model_silbot_line_assumptions := by
  intro P _
  refine ⟨32, by norm_num, fun N => ?_⟩
  have hk : 1 ≤ 4 * (N + 1) := by omega
  have hadm : model_silbot_line.onMoves.admits P (blockInstance (4 * (N + 1))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show 0 < 4 * (N + 1) * (4 * (N + 1)); positivity
    · show ConnectedShape _
      rw [blockInstance_occupied]; exact blockNodes_connected _ hk
    · exact SilbotRow.valid_of_contracted _ (fun _ => rfl) (blockInstance_physicallyValid _).2
    · exact fun _ => rfl
  refine ⟨blockInstance (4 * (N + 1)), hadm, trivial, ?_, ?_⟩
  · show N ≤ (blockInstance (4 * (N + 1))).config.card ^ 2
    rw [blockInstance_config_card]
    have h1 : N ≤ 4 * (N + 1) * (4 * (N + 1)) := by nlinarith
    exact h1.trans (Nat.le_self_pow two_ne_zero _)
  · by_cases hb : model_silbot_line.onMoves.timeBounded P (blockInstance (4 * (N + 1)))
    · right
      have hb' : ∃ b, Silbot.UniformBound Silbot.lineReading P (blockInstance (4 * (N + 1)))
          true b := hb
      have htime : model_silbot_line.onMoves.time P (blockInstance (4 * (N + 1))) =
          Nat.find hb' := dite_eq_left hb'
      obtain ⟨-, hall⟩ := Nat.find_spec hb'
      obtain ⟨r, hr⟩ := (Nat.find_spec hb').1
      obtain ⟨T, ⟨⟨⟨a, hT⟩, -, -⟩, -⟩, hw⟩ := hall r hr
      simp only [ite_true] at hw
      have h0 : ∀ i, ((blockInstance (4 * (N + 1))).init i).tail = none ∧
          0 ≤ ((blockInstance (4 * (N + 1))).init i).head.1 ∧
          ((blockInstance (4 * (N + 1))).init i).head.1 < ((4 * (N + 1) : ℕ) : ℤ) ∧
          0 ≤ ((blockInstance (4 * (N + 1))).init i).head.2 ∧
          ((blockInstance (4 * (N + 1))).init i).head.2 < ((4 * (N + 1) : ℕ) : ℤ) :=
        fun i => blockInstance_start_axis _ i
      have hlow := SilbotRow.axis_work_lower r P Silbot.lineReading.sensing
        (blockInstance (4 * (N + 1))).init (4 * (N + 1)) (4 * ((N + 1) * (N + 1)))
        (4 * (N + 1) * (4 * (N + 1))) h0 T a hT
      show (blockInstance (4 * (N + 1))).config.card ^ 2 ≤ 32 * _ + 32
      rw [blockInstance_config_card, htime]
      generalize Nat.find hb' = mv at hw ⊢
      generalize Silbot.work _ T = mu at hlow hw
      have hq : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_self _
      generalize hQ : (N + 1) * (N + 1) = Q at hq hlow
      have e1 : 4 * (N + 1) * (4 * (N + 1)) = 16 * Q := by rw [← hQ]; ring
      rw [e1] at hlow ⊢
      have e2 : 16 * Q - (4 * (N + 1) + 2 * (4 * Q)) ≥ 4 * Q := by omega
      have e3 : 4 * Q * (4 * Q) ≤ 2 * mu :=
        (Nat.mul_le_mul_left _ e2).trans hlow
      nlinarith
    · exact Or.inl hb

/-! ## Non-vacuity over the SILBOT model (hub task 145 2b) -/

namespace SilbotRow

open scoped Classical

/-- The **round-robin run** of `L ≥ 1` particles: the particle `k % L` looks at the step `2k`
and moves at the step `2k + 1`; a common orientation. -/
def rrRun (L : ℕ) (hL : 0 < L) : Silbot.Run (Fin L) :=
  ⟨fun t => if t % 2 = 0 then .look ⟨(t / 2) % L, Nat.mod_lt _ hL⟩
    else .move ⟨(t / 2) % L, Nat.mod_lt _ hL⟩, fun _ => ⟨0, false⟩⟩

/-- At an even step `2 * k`, the round-robin run `rrRun L hL` (with `0 < L`) schedules a
look by the particle `k % L`. -/
theorem rr_even (L : ℕ) (hL : 0 < L) (k : ℕ) :
    (rrRun L hL).ev (2 * k) = .look ⟨k % L, Nat.mod_lt _ hL⟩ := by
  simp [rrRun]

/-- At an odd step `2 * k + 1`, the round-robin run `rrRun L hL` (with `0 < L`) schedules a
move by the particle `k % L`. -/
theorem rr_odd (L : ℕ) (hL : 0 < L) (k : ℕ) :
    (rrRun L hL).ev (2 * k + 1) = .move ⟨k % L, Nat.mod_lt _ hL⟩ := by
  have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [rrRun, h1, ite_false, h2]

/-- Under the stay program the round-robin run holds no decision at even steps. -/
theorem rr_ready (L : ℕ) (hL : 0 < L) (sig : Silbot.Sensing) (init : Fin L → Amp) (k : ℕ) :
    ((rrRun L hL).state Silbot.stayProgram sig init (2 * k)).pending = fun _ => none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp only [Silbot.Run.state, rr_even, rr_odd, Silbot.State.step, ih, ite_true,
      Function.update_self]
    funext j
    by_cases hj : j = ⟨k % L, Nat.mod_lt _ hL⟩
    · subst hj; simp
    · simp [Function.update_of_ne hj]

/-- The round-robin run is phased and fair under the stay program. -/
theorem rr_admitted (L : ℕ) (hL : 0 < L) (sig : Silbot.Sensing) (init : Fin L → Amp) :
    Silbot.Phased (rrRun L hL) ((rrRun L hL).state Silbot.stayProgram sig init) ∧
      Silbot.Fair (rrRun L hL) := by
  constructor
  · intro t i
    obtain ⟨k, ht | ht⟩ : ∃ k, t = 2 * k ∨ t = 2 * k + 1 := ⟨t / 2, by omega⟩
    all_goals subst t
    · refine ⟨fun _ => by rw [rr_ready], fun h => ?_⟩
      rw [rr_even] at h; cases h
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [rr_odd] at h; cases h
      · rw [rr_odd] at h
        cases h
        simp [Silbot.Run.state, rr_even, Silbot.State.step, rr_ready]
  · intro i t
    have hi : (L * t + i.val) % L = i.val := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt i.isLt
    have hge : t ≤ L * t + i.val := le_add_right (Nat.le_mul_of_pos_left t hL)
    refine ⟨⟨2 * (L * t + i.val), by omega, ?_⟩, ⟨2 * (L * t + i.val) + 1, by omega, ?_⟩⟩
    · rw [rr_even]; congr 1; exact Fin.ext hi
    · rw [rr_odd]; congr 1; exact Fin.ext hi

end SilbotRow

open MobilityMatters.Survey.ShapeFormationAmoebots.Models in
open scoped Classical in
/-- **Non-vacuity witness over the SILBOT model** (hub task 145 2b).  The contracted line start
of `L ≥ 1` particles is admitted by `model_silbot_line`, and the SILBOT stay program meets the
goal on it (a line along the axis `0`, every particle contracted) under every admitted run, with a
uniform move bound and **no move at all**: success at step `0`.  So the goal can be met and smaller
values of the measure exist; the `Ω(n²)` of the row is about the compact start. -/
theorem stay_meets_line (L : ℕ) (hL : 1 ≤ L) :
    model_silbot_line.onMoves.admits Silbot.stayProgram (lineInstance L) ∧
      model_silbot_line.onMoves.Solves Silbot.stayProgram (lineInstance L) ∧
      model_silbot_line.onMoves.timeBounded Silbot.stayProgram (lineInstance L) ∧
      model_silbot_line.onMoves.time Silbot.stayProgram (lineInstance L) = 0 := by
  have hc : ∀ i, ((lineInstance L).init i).contracted := fun _ => rfl
  have hS : Silbot.support (lineInstance L).init = lineNodes L :=
    (Silbot.support_eq_occupiedNodes _).trans (lineInstance_occupied L)
  have hadm : model_silbot_line.onMoves.admits Silbot.stayProgram (lineInstance L) := by
    refine ⟨hL, ?_, SilbotRow.valid_of_contracted _ (fun _ => rfl) (lineInstance_exclusive L),
      fun _ => rfl⟩
    show ConnectedShape _
    rw [lineInstance_occupied]; exact lineNodes_connected _ hL
  have hrun : Silbot.Admissible Silbot.lineReading Silbot.stayProgram (lineInstance L)
      (SilbotRow.rrRun L hL) :=
    ⟨fun _ _ => rfl, SilbotRow.rr_admitted L hL _ _⟩
  have hsucc : ∀ r : Silbot.Run (Fin (lineInstance L).n),
      Silbot.successAt Silbot.lineReading (lineInstance L)
        (fun u => (r.state Silbot.stayProgram Silbot.lineReading.sensing (lineInstance L).init
          u).shape) 0 := by
    intro r
    rw [Silbot.stay_run (lineInstance L) hc r]
    refine ⟨⟨⟨0, 0, ?_⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_⟩
    · show Silbot.support (lineInstance L).init =
        (· + (0 : Node)) '' (MobilityMatters.Survey.ShapeFormationAmoebots.axisLine L 0 : Set Node)
      rw [hS, axisLine_zero_eq]
      ext x
      simp
    all_goals
      show ConnectedShape (Silbot.support (lineInstance L).init)
      rw [hS]; exact lineNodes_connected _ hL
  have hub : Silbot.UniformBound Silbot.lineReading Silbot.stayProgram (lineInstance L) true 0 :=
    ⟨⟨_, hrun⟩, fun r _ => ⟨0, hsucc r, by simp [Silbot.work]⟩⟩
  have hb : ∃ b, Silbot.UniformBound Silbot.lineReading Silbot.stayProgram (lineInstance L)
      true b := ⟨0, hub⟩
  refine ⟨hadm, ⟨⟨_, hrun⟩, fun r _ => ⟨0, hsucc r⟩⟩, hb, ?_⟩
  show (if h : ∃ b, Silbot.UniformBound Silbot.lineReading Silbot.stayProgram (lineInstance L)
      true b then Nat.find h else 0) = 0
  rw [dite_eq_left hb]
  exact Nat.le_zero.mp (Nat.find_min' hb hub)

end MobilityMatters.Survey.ShapeFormationAmoebots.LineWorkLower

#print axioms MobilityMatters.Survey.ShapeFormationAmoebots.LineWorkLower.obligation_lb_Derakhshandeh2015Leader_silbot_line_0
#print axioms MobilityMatters.Survey.ShapeFormationAmoebots.LineWorkLower.lb_axis
#print axioms MobilityMatters.Survey.ShapeFormationAmoebots.LineWorkLower.stay_meets_axis_line
#print axioms MobilityMatters.Survey.ShapeFormationAmoebots.LineWorkLower.stay_meets_line
