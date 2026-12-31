module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerHoleRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# five-ring tower prefix with one robot on node 1

| Source | Lean declaration | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3, p. 5, omitted tower placement | `singlePrefix` | PROVED |

The order is the rank sort (`Tuple.sort`) of the key: one robot `C₁` of node 3, the robots of
node 0, the robot `B` of node 1, the other robots of node 3.  `C₁` moves 3 → 2, the robots of
node 0 move to 1, `B` moves 1 → 0 and the next robot moves 3 → 4.  With three or more robots on
node 3 the ring is then full (next blocks 3, 2, 1, 0, 4); with exactly two, `C₁` moves 2 → 3 and
the first robot of the old node 0 moves 1 → 2 (next blocks 1, 0, 4, 3, 2).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerHole

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- If two robots `i` and `j` of the configuration `c` stand on different nodes (`h`), then `c` is not gathered. -/
private theorem not_gathered_of {alg : RingProgram} (c : Config alg) (i j : Fin alg.robots)
    (h : c i ≠ c j) : ¬ Gathered c := fun hg => h (hg i j)

/-- Builds a monotone surjective rank function `Fin k → Fin 5` from a monotone map `f : ℕ → ℕ` with values at most 4 (`hf`, `hm`) that takes every value `q ≤ 4` at some index below `k` (`hs`); the rank of `i` has value `f i`. -/
private theorem mkRank {k : ℕ} (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 4)
    (hm : ∀ i j, i ≤ j → f i ≤ f j) (hs : ∀ q ≤ 4, ∃ i < k, f i = q) :
    ∃ r : Fin k → Fin 5, Monotone r ∧ Function.Surjective r ∧ ∀ i, (r i).val = f i.val :=
  ⟨fun i => ⟨f i, by have := hf i; omega⟩, fun _ _ h => Fin.mk_le_mk.2 (hm _ _ h),
    fun q => by
      obtain ⟨i, hi, he⟩ := hs q.val (by omega)
      exact ⟨⟨i, hi⟩, Fin.ext he⟩, fun _ => rfl⟩

set_option maxHeartbeats 1600000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Prefix construction for the five-ring tower start with exactly one robot on node 1 (`one`): for every start configuration `c`, there is a `Prefix` of the run in which the robots, ordered by the rank sort described in the module docstring, move one after another until the ring is full (three or more robots on node 3) or, with exactly two on node 3, until `C₁` and the first old-node-0 robot have moved back, with no intermediate configuration gathered. -/
theorem singlePrefix (alg : RingProgram) (moving : Prop) (moves : Moves alg moving)
    (hk : 0 < alg.robots) (c : Config alg) (hc : Start (alg := alg) c)
    (one : ∃ j, c j = 1 ∧ ∀ i, c i = 1 → i = j) :
    Nonempty (Prefix alg moving hk c) := by
  classical
  obtain ⟨hthree, ⟨a₁, a₂, ha, ha₁, ha₂⟩, ⟨C₁, D, hCD, hC₁, hD⟩⟩ := hc
  obtain ⟨B, hB, hBu⟩ := one
  have hval : ∀ j, c j = 0 ∨ c j = 1 ∨ c j = 3 := fun j => (hthree (c j)).1 ⟨j, rfl⟩
  have hBC : B ≠ C₁ := by rintro rfl; rw [hB] at hC₁; exact absurd hC₁ (by decide)
  have h0C : ∀ j, c j = 0 → j ≠ C₁ := by rintro j hj rfl; rw [hj] at hC₁; exact absurd hC₁ (by decide)
  have h0B : ∀ j, c j = 0 → j ≠ B := by rintro j hj rfl; rw [hj] at hB; exact absurd hB (by decide)
  -- the rank key
  obtain ⟨key, hkey⟩ : ∃ key : Fin alg.robots → ℕ, key = fun j =>
      if j = C₁ then 0 else if c j = 0 then 1 else if c j = 1 then 2 else 3 := ⟨_, rfl⟩
  have kC : key C₁ = 0 := by simp [hkey]
  have kA : ∀ j, c j = 0 → key j = 1 := fun j hj => by simp [hkey, h0C j hj, hj]
  have kB : key B = 2 := by simp [hkey, hBC, hB]; decide
  have k3 : ∀ j, j ≠ C₁ → c j = 3 → key j = 3 := fun j h1 h2 => by
    simp [hkey, h1, h2]; decide
  have k0 : ∀ j, key j = 0 → j = C₁ := fun j h => by
    by_contra h'; simp only [hkey, h'] at h; split_ifs at h <;> first | contradiction | omega
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin alg.robots), Monotone (key ∘ σ) :=
    ⟨_, Tuple.monotone_sort key⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin alg.robots → ℕ, τ = fun j => (σ.symm j).val := ⟨_, rfl⟩
  have τσ : ∀ i, τ (σ i) = i.val := fun i => by simp [hτ]
  have τlt : ∀ j, τ j < alg.robots := fun j => by simp [hτ]
  have τinj : ∀ i j, τ i = τ j → i = j := fun i j h => by
    simp only [hτ] at h; exact σ.symm.injective (Fin.ext h)
  have hlt : ∀ i j, key i < key j → τ i < τ j := by
    intro i j h
    by_contra h'
    have := hσ (show σ.symm j ≤ σ.symm i from Fin.le_def.2 (by simp only [hτ] at h'; omega))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    omega
  have τC : τ C₁ = 0 := by
    have := hσ (show (⟨0, hk⟩ : Fin alg.robots) ≤ σ.symm C₁ from Fin.le_def.2 (Nat.zero_le _))
    simp only [Function.comp_apply, Equiv.apply_symm_apply, kC] at this
    have := k0 _ (Nat.le_zero.1 this)
    rw [← this, τσ]
  obtain ⟨M, hM⟩ : ∃ M, M = τ B := ⟨_, rfl⟩
  have hA : ∀ j, c j = 0 → 1 ≤ τ j ∧ τ j < M := fun j hj => by
    refine ⟨?_, ?_⟩
    · by_contra h; exact h0C j hj (τinj _ _ (by omega))
    · rw [hM]; exact hlt _ _ (by rw [kA j hj, kB]; omega)
  have hC3 : ∀ j, j ≠ C₁ → c j = 3 → M < τ j := fun j h1 h2 => by
    rw [hM]; exact hlt _ _ (by rw [k3 j h1 h2, kB]; omega)
  have hM1 : 1 ≤ M := by
    have := τinj B C₁; by_contra h; exact hBC (this (by omega))
  -- classification by the rank
  have cl0 : ∀ j, τ j = 0 → j = C₁ := fun j h => τinj _ _ (by omega)
  have clA : ∀ j, 1 ≤ τ j → τ j < M → c j = 0 := fun j h1 h2 => by
    rcases hval j with h | h | h
    · exact h
    · have := hBu j h; subst this; omega
    · by_cases hj : j = C₁
      · subst hj; omega
      · have := hC3 j hj h; omega
  have clB : ∀ j, τ j = M → j = B := fun j h => τinj _ _ (by omega)
  have cl3 : ∀ j, M < τ j → j ≠ C₁ ∧ c j = 3 := fun j h => by
    have hj : j ≠ C₁ := by rintro rfl; omega
    refine ⟨hj, ?_⟩
    rcases hval j with h' | h' | h'
    · have := hA j h'; omega
    · have := hBu j h'; subst this; omega
    · exact h'
  have hM3 : 3 ≤ M := by
    have := hA a₁ ha₁; have := hA a₂ ha₂
    have : τ a₁ ≠ τ a₂ := fun h => ha (τinj _ _ h)
    omega
  have hMk : M + 1 < alg.robots := by
    have := hC3 D (fun h => hCD h.symm) hD
    have := τlt D; omega
  have hk2 : alg.robots ≤ 2 * alg.robots := by omega
  -- destinations of the first move of each robot
  obtain ⟨new, hnew⟩ : ∃ new : Fin alg.robots → ZMod 5, new = fun j =>
      if j = C₁ then 2 else if c j = 0 then 1 else if c j = 1 then 0 else 4 := ⟨_, rfl⟩
  have nC : new C₁ = 2 := by simp [hnew]
  have nA : ∀ j, c j = 0 → new j = 1 := fun j hj => by simp [hnew, h0C j hj, hj]
  have nB : new B = 0 := by simp [hnew, hBC, hB]
  have n3 : ∀ j, j ≠ C₁ → c j = 3 → new j = 4 := fun j h1 h2 => by
    simp [hnew, h1, h2]; decide
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Config alg, P = fun t j => if τ j < t then new j else c j :=
    ⟨_, rfl⟩
  -- values of `P t` by rank
  have vC : ∀ t, P t C₁ = if 0 < t then 2 else 3 := fun t => by
    simp only [hP, τC, nC, hC₁]
  have vA : ∀ t j, 1 ≤ τ j → τ j < M → P t j = if τ j < t then 1 else 0 := fun t j h1 h2 => by
    have := clA j h1 h2; simp only [hP, nA j this, this]
  have vB : ∀ t j, τ j = M → P t j = if M < t then 0 else 1 := fun t j h => by
    have := clB j h; subst this; simp only [hP, h, nB, hB]
  have v3 : ∀ t j, M < τ j → P t j = if τ j < t then 4 else 3 := fun t j h => by
    have := cl3 j h; simp only [hP, n3 j this.1 this.2, this.2]
  have hact : ∀ t, τ (active hk σ t) = t % alg.robots := fun t => by simp [active, τσ]
  have hstepP : ∀ t, t < alg.robots →
      P (t + 1) = Function.update (P t) (active hk σ t) (new (active hk σ t)) := by
    intro t ht
    funext j
    have ha := hact t
    rw [Nat.mod_eq_of_lt ht] at ha
    by_cases hj : j = active hk σ t
    · subst hj; simp [hP, ha]
    · rw [Function.update_of_ne hj]
      have : τ j ≠ t := fun h => hj (τinj _ _ (by omega))
      simp only [hP]
      congr 1
      exact propext (by omega)
  have val : ∀ t j, P t j = if τ j = 0 then (if 0 < t then 2 else 3) else
      if τ j < M then (if τ j < t then 1 else 0) else
      if τ j = M then (if M < t then 0 else 1) else (if τ j < t then 4 else 3) := by
    intro t j
    by_cases h0 : τ j = 0
    · simp only [h0, ↓reduceIte]; rw [cl0 j h0, vC]
    simp only [h0, ↓reduceIte]
    by_cases h1 : τ j < M
    · simp only [h1, ↓reduceIte]; rw [vA t j (by omega) h1]
    simp only [h1, ↓reduceIte]
    by_cases h2 : τ j = M
    · simp only [h2, ↓reduceIte]; rw [vB t j h2]
    simp only [h2, ↓reduceIte]; rw [v3 t j (by omega)]
  have five : ∀ p : ZMod 5, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by decide
  have τ1 : τ (σ ⟨1, by omega⟩) = 1 := τσ _
  have τ2 : τ (σ ⟨2, by omega⟩) = 2 := τσ _
  have τM1 : τ (σ ⟨M + 1, hMk⟩) = M + 1 := τσ _
  have τa₁ := hA a₁ ha₁
  have hBτ : τ B = M := hM.symm
  have neτ : ∀ i j, τ i ≠ τ j → i ≠ j := fun i j h e => h (e ▸ rfl)
  have hole4A : ∀ t, 1 ≤ t → t < M → Hole (P t) 4 := by
    intro t h1 h2 p
    constructor
    · rintro ⟨j, rfl⟩
      rw [val]; split_ifs <;> first | omega | decide | contradiction
    · intro hp
      rcases five p with rfl | rfl | rfl | rfl | rfl
      · exact ⟨σ ⟨t, by omega⟩, by rw [val, τσ, Fin.val_mk]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨B, by rw [val, hBτ]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨C₁, by rw [val, τC]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨σ ⟨M + 1, hMk⟩, by rw [val, τM1]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact absurd rfl hp
  have hole4C : Hole (P (M + 1)) 4 := by
    intro p
    constructor
    · rintro ⟨j, rfl⟩
      have := τlt j
      rw [val]; split_ifs <;> first | omega | decide | contradiction
    · intro hp
      rcases five p with rfl | rfl | rfl | rfl | rfl
      · exact ⟨B, by rw [val, hBτ]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨a₁, by rw [val]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨C₁, by rw [val, τC]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨σ ⟨M + 1, hMk⟩, by rw [val, τM1]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact absurd rfl hp
  have three123 : Three (P M) 1 2 3 := by
    intro p
    constructor
    · rintro ⟨j, rfl⟩
      rw [val]; split_ifs <;> first | omega | decide | contradiction
    · rintro (rfl | rfl | rfl)
      · exact ⟨B, by rw [val, hBτ]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨C₁, by rw [val, τC]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨σ ⟨M + 1, hMk⟩, by rw [val, τM1]; split_ifs <;> first | omega | rfl | contradiction⟩
  have hP0 : P 0 = c := by funext j; simp [hP]
  have hLeg : ∀ t, t < M + 2 → Legal alg (P t) (active hk σ t) (new (active hk σ t)) := by
    intro t ht
    have hτj := hact t
    rw [Nat.mod_eq_of_lt (by omega)] at hτj
    generalize active hk σ t = j at hτj ⊢
    rcases (show t = 0 ∨ (1 ≤ t ∧ t < M) ∨ t = M ∨ t = M + 1 by omega)
      with h | ⟨h1, h2⟩ | h | h
    · rw [cl0 j (by omega), nC, h, hP0]
      exact moves.first c C₁ hthree hC₁
    · have hc0 := clA j (by omega) (by omega)
      have hv : P t j = 0 := by rw [val]; split_ifs <;> first | omega | rfl | contradiction
      rw [nA j hc0]
      exact moves.endNode (P t) j 4 (hole4A t h1 h2) (Or.inr (by rw [hv]; decide)) 1
        (Or.inl (by rw [hv]; decide))
    · rw [clB j (by omega), nB, h]
      exact moves.outward (P M) B three123 (by rw [val, hBτ]; split_ifs <;> first | omega | rfl | contradiction)
    · have h3 := cl3 j (by omega)
      have hv : P t j = 3 := by rw [val]; split_ifs <;> first | omega | rfl | contradiction
      rw [n3 j h3.1 h3.2]
      rw [h] at hv ⊢
      exact moves.endNode (P (M + 1)) j 4 hole4C (Or.inl (by rw [hv]; decide)) 4
        (Or.inl (by rw [hv]; decide))
  have safeP : ∀ t, ¬ Gathered (P t) := fun t =>
    not_gathered_of _ C₁ B (by rw [val, val, τC, hBτ]; split_ifs <;> first | omega | decide | contradiction)
  by_cases hm : M + 2 < alg.robots
  · -- at least three robots on node 3: the prefix stops after the second one moved
    have hfull : Function.Surjective (P (M + 2)) := by
      intro p
      rcases five p with rfl | rfl | rfl | rfl | rfl
      · exact ⟨B, by rw [val, hBτ]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨a₁, by rw [val]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨C₁, by rw [val, τC]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨σ ⟨M + 2, hm⟩, by rw [val, τσ, Fin.val_mk]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨σ ⟨M + 1, hMk⟩, by rw [val, τM1]; split_ifs <;> first | omega | rfl | contradiction⟩
    have hready : Ready (alg := alg) hk σ (M + 2) (P (M + 2)) := by
      obtain ⟨r, hr1, hr2, hr3⟩ := mkRank (k := alg.robots)
        (fun i => if i < alg.robots - (M + 2) then 0 else if i = alg.robots - (M + 2) then 1
          else if i < alg.robots - 2 then 2 else if i = alg.robots - 2 then 3 else 4)
        (fun i => by split_ifs <;> omega)
        (fun i j h => by split_ifs <;> omega)
        (fun q hq => by
          interval_cases q
          · exact ⟨0, by omega, by split_ifs <;> omega⟩
          · exact ⟨alg.robots - (M + 2), by omega, by split_ifs <;> omega⟩
          · exact ⟨alg.robots - (M + 2) + 1, by omega, by split_ifs <;> omega⟩
          · exact ⟨alg.robots - 2, by omega, by split_ifs <;> omega⟩
          · exact ⟨alg.robots - 1, by omega, by split_ifs <;> omega⟩)
      refine ⟨3, r, hr1, hr2, fun i => ?_⟩
      rw [hr3 i]
      have hi := i.2
      have hτj := hact (M + 2 + i.val)
      rw [mod_eq_ite_of_lt_two_mul (by omega)] at hτj
      generalize active hk σ (M + 2 + i.val) = j at hτj ⊢
      rw [val, hτj]
      split_ifs <;> first | omega | decide | contradiction
    exact ⟨⟨σ, M + 2, P, hP0, fun t ht => ⟨_, hLeg t ht, hstepP t (by omega)⟩,
      fun t _ => safeP t, hfull, fun _ => hready⟩⟩
  · -- exactly two robots on node 3
    have hkM : alg.robots = M + 2 := by omega
    obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = σ ⟨1, by omega⟩ := ⟨_, rfl⟩
    have τA₁ : τ A₁ = 1 := by rw [hA₁, τσ]
    have iffA : ∀ j, j = A₁ ↔ τ j = 1 := fun j =>
      ⟨fun h => h ▸ τA₁, fun h => τinj _ _ (by rw [h, τA₁])⟩
    have iffC : ∀ j, j = C₁ ↔ τ j = 0 := fun j =>
      ⟨fun h => h ▸ τC, fun h => τinj _ _ (by rw [h, τC])⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Config alg, Q = fun t =>
        if t ≤ alg.robots then P t
        else if t = alg.robots + 1 then Function.update (P alg.robots) C₁ 3
        else Function.update (Function.update (P alg.robots) C₁ 3) A₁ 2 := ⟨_, rfl⟩
    have Q1 : ∀ j, Q (alg.robots + 1) j =
        if τ j = 0 then 3 else P alg.robots j := fun j => by
      rw [hQ]
      simp only [show ¬ (alg.robots + 1 ≤ alg.robots) by omega, ↓reduceIte,
        Function.update_apply, iffC]
    have Q2 : ∀ j, Q (alg.robots + 2) j =
        if τ j = 1 then 2 else if τ j = 0 then 3 else P alg.robots j := fun j => by
      rw [hQ]
      simp only [show ¬ (alg.robots + 2 ≤ alg.robots) by omega,
        show ¬ (alg.robots + 2 = alg.robots + 1) by omega, ↓reduceIte,
        Function.update_apply, iffC, iffA]
    have hole3 : Hole (P alg.robots) 3 := by
      intro p
      constructor
      · rintro ⟨j, rfl⟩
        have := τlt j
        rw [val]; split_ifs <;> first | omega | decide | contradiction
      · intro hp
        rcases five p with rfl | rfl | rfl | rfl | rfl
        · exact ⟨B, by rw [val, hBτ]; split_ifs <;> first | omega | rfl | contradiction⟩
        · exact ⟨a₁, by rw [val]; split_ifs <;> first | omega | rfl | contradiction⟩
        · exact ⟨C₁, by rw [val, τC]; split_ifs <;> first | omega | rfl | contradiction⟩
        · exact absurd rfl hp
        · exact ⟨σ ⟨M + 1, hMk⟩, by rw [val, τM1]; split_ifs <;> first | omega | rfl | contradiction⟩
    have hole2 : Hole (Q (alg.robots + 1)) 2 := by
      intro p
      constructor
      · rintro ⟨j, rfl⟩
        have := τlt j
        rw [Q1, val]; split_ifs <;> first | omega | decide | contradiction
      · intro hp
        rcases five p with rfl | rfl | rfl | rfl | rfl
        · exact ⟨B, by rw [Q1, val, hBτ]; split_ifs <;> first | omega | rfl | contradiction⟩
        · exact ⟨a₁, by rw [Q1, val]; split_ifs <;> first | omega | rfl | contradiction⟩
        · exact absurd rfl hp
        · exact ⟨C₁, by rw [Q1, val, τC]; split_ifs <;> first | omega | rfl | contradiction⟩
        · exact ⟨σ ⟨M + 1, hMk⟩, by
            rw [Q1, val, τM1]; split_ifs <;> first | omega | rfl | contradiction⟩
    have hfull : Function.Surjective (Q (alg.robots + 2)) := by
      intro p
      rcases five p with rfl | rfl | rfl | rfl | rfl
      · exact ⟨B, by rw [Q2, val, hBτ]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨σ ⟨2, by omega⟩, by
          rw [Q2, val, τ2]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨A₁, by rw [Q2, val, τA₁]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨C₁, by rw [Q2, val, τC]; split_ifs <;> first | omega | rfl | contradiction⟩
      · exact ⟨σ ⟨M + 1, hMk⟩, by
          rw [Q2, val, τM1]; split_ifs <;> first | omega | rfl | contradiction⟩
    have hQle : ∀ t, t ≤ alg.robots → Q t = P t := fun t h => by simp only [hQ, h, ↓reduceIte]
    have hready : Ready (alg := alg) hk σ (alg.robots + 2) (Q (alg.robots + 2)) := by
      obtain ⟨r, hr1, hr2, hr3⟩ := mkRank (k := alg.robots)
        (fun i => if i < M - 2 then 0 else if i = M - 2 then 1
          else if i = M - 1 then 2 else if i = M then 3 else 4)
        (fun i => by split_ifs <;> omega)
        (fun i j h => by split_ifs <;> omega)
        (fun q hq => by
          interval_cases q
          · exact ⟨0, by omega, by split_ifs <;> omega⟩
          · exact ⟨M - 2, by omega, by split_ifs <;> omega⟩
          · exact ⟨M - 1, by omega, by split_ifs <;> omega⟩
          · exact ⟨M, by omega, by split_ifs <;> omega⟩
          · exact ⟨M + 1, by omega, by split_ifs <;> omega⟩)
      refine ⟨1, r, hr1, hr2, fun i => ?_⟩
      rw [hr3 i]
      have hi := i.2
      have hτj : τ (active hk σ (alg.robots + 2 + i.val)) =
          if 2 + i.val < alg.robots then 2 + i.val else 2 + i.val - alg.robots := by
        rw [hact, show alg.robots + 2 + i.val = alg.robots + (2 + i.val) by omega,
          Nat.add_mod_left, mod_eq_ite_of_lt_two_mul (by omega)]
      generalize active hk σ (alg.robots + 2 + i.val) = j at hτj ⊢
      rw [Q2, val, hτj]
      split_ifs <;> first | omega | decide | contradiction
    refine ⟨⟨σ, alg.robots + 2, Q, by rw [hQle 0 (Nat.zero_le _), hP0], fun t ht => ?_,
      fun t ht => ?_, hfull, fun _ => hready⟩⟩
    · rcases (show t < alg.robots ∨ t = alg.robots ∨ t = alg.robots + 1 by omega) with h | h | h
      · rw [hQle t h.le, hQle (t + 1) h]
        exact ⟨_, hLeg t (by omega), hstepP t h⟩
      · subst h
        have hτj := hact alg.robots
        rw [Nat.mod_self] at hτj
        rw [cl0 _ hτj, hQle _ le_rfl]
        refine ⟨3, ?_, by funext j; simp only [hQ]; simp⟩
        have hv : P alg.robots C₁ = 2 := by rw [val, τC]; split_ifs <;> first | omega | rfl
        exact moves.endNode _ C₁ 3 hole3 (Or.inl (by rw [hv]; decide)) 3
          (Or.inl (by rw [hv]; decide))
      · subst h
        have hτj := hact (alg.robots + 1)
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hτj
        rw [(iffA _).2 hτj]
        refine ⟨2, ?_, by funext j; simp only [hQ]; simp⟩
        have hv : Q (alg.robots + 1) A₁ = 1 := by
          rw [Q1, val, τA₁]; split_ifs <;> first | omega | rfl | contradiction
        exact moves.endNode _ A₁ 2 hole2 (Or.inl (by rw [hv]; decide)) 2
          (Or.inl (by rw [hv]; decide))
    · rcases (show t ≤ alg.robots ∨ t = alg.robots + 1 ∨ t = alg.robots + 2 by omega)
        with h | h | h
      · rw [hQle t h]; exact safeP t
      · rw [h]
        exact not_gathered_of _ C₁ B (by
          rw [Q1, Q1, val, val, τC, hBτ]; split_ifs <;> first | omega | decide | contradiction)
      · rw [h]
        exact not_gathered_of _ C₁ B (by
          rw [Q2, Q2, val, val, τC, hBτ]; split_ifs <;> first | omega | decide | contradiction)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerHole
