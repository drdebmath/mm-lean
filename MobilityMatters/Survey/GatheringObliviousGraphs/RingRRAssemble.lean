module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRShape

@[expose] public section

/-!
# GATHERRING, part 4e: the assembly, with Lemma V.1 as one hypothesis (12 Nov 2026)

**The hypothesis** `V1Hyp` (a `Prop` on the runs of the rule, not an axiom): from a configuration
of task T1 that is not two holes of one node (case (ii), proved in `RingRRPair`), within
`k (6n + 4)` rounds the run reaches the shape of task T4/T5 (`RingRRContract.Inv`), two holes of
one node, or — on the 6-ring — one hole of one node.  It is the exit bound of task T1
(`proof/gatherring-lemma-v1.md` §S6 and §L1–L4); it is **proved** in `RingRRV1.v1Hyp` (the
6-ring disjunct is not needed there), so `gathers_ge7` and `gathers_six` hold outright
(`RingRRV1.gathers_ge7'`, `RingRRV1.gathers_six'`).  The per-epoch growth on all of T1 is false
(§S5) and is not stated.

**The phases** (`from_inv`, `from_twoOnes`, `from_T2`, `from_T3`): each reaches the next shape in
`O(n)` epochs, with the rule checked against the answers it needs (part 4c).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRAssemble

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCyc
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRRule
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCheck
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRShape
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRContract

/-! ## 1. Task T1 and the hypothesis -/

/-- **Task T1**: none of the predicates of tasks T2–T8 holds (Table II). -/
def InT1 {n : ℕ} (A : ZMod n → Prop) : Prop :=
  ¬ O1A A ∧ ¬ O2A A ∧ ¬ O3A A ∧ ¬ PA A ∧ ¬ TwoHolesA A (fun l₁ l₂ => l₁ = 1 ∧ 2 ≤ l₂) ∧
    ¬ OneHoleA A (fun l => 5 ≤ l) ∧ ¬ NoHoleA A ∧ ¬ OneHoleA A (fun l => l ≤ 4)

/-- Two holes of one node (task T1, case (ii)). -/
def TwoOnesA {n : ℕ} (A : ZMod n → Prop) : Prop := TwoHolesA A (fun l₁ l₂ => l₁ = 1 ∧ l₂ = 1)

/-- **Lemma V.1, as the exit bound of task T1** — the one hypothesis of the assembly. -/
def V1Hyp : Prop :=
  ∀ (axes : GatherAxes) (w : RingInstance) (alg : RingProgram) (e : Execution axes w alg),
    alg.move = grMove → axes.multiplicity = .none → RoundRobin e.active → 6 ≤ w.n →
    ∀ t₁, InT1 (OccC (e.pos t₁)) → ¬ TwoOnesA (OccC (e.pos t₁)) →
      ∃ t, t₁ ≤ t ∧ t ≤ t₁ + alg.robots * (6 * w.n + 4) ∧
        ((∃ g a b, Inv (e.pos t) g a b) ∨ TwoOnesA (OccC (e.pos t)) ∨
          (w.n = 6 ∧ ∃ (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (l : ℤ),
            (∀ i, e.pos t i = b₀ + (D i : ZMod w.n)) ∧ RingRRIsland.IslI D l (l + 4)))

/-! ## 2. The phases -/

section phases

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  (halg : alg.move = grMove) (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active)

include halg hm hRR in
/-- **From the shape of task T4/T5**: gathered on `g` within `k n` rounds. -/
theorem from_inv (h5 : 5 ≤ w.n) (t : ℕ) (g : ZMod w.n) (a b : ℤ) (hI : Inv (e.pos t) g a b) :
    ∀ t', t + alg.robots * w.n ≤ t' → ∀ j, e.pos t' j = g := by
  have hF : RingRRGather.FinalRule (alg.move w.n) := by rw [halg]; exact finalRule_gatherRing _ h5
  have hC : ContractRule (alg.move w.n) := by rw [halg]; exact contractRule_gatherRing _
  intro t' ht'
  apply contract_gathers e hm hRR hC g hF t a b hI t'
  obtain ⟨D, -, hSH, hn⟩ := hI
  have := hSH.ha; have := hSH.hb
  have : (a + b - 2).toNat + 1 ≤ w.n := by omega
  have := Nat.mul_le_mul_left alg.robots this
  omega

include halg hm hRR in
/-- **From two holes of one node** (`n ≥ 6`): the shape of task T4 within `3k + 1` rounds. -/
theorem from_twoOnes (h6 : 6 ≤ w.n) (t : ℕ) (hT : TwoOnesA (OccC (e.pos t))) :
    ∃ t', t ≤ t' ∧ t' ≤ t + 3 * alg.robots + 1 ∧ ∃ g a b, Inv (e.pos t') g a b := by
  haveI : NeZero w.n := ⟨by omega⟩
  have hk : 0 < alg.robots := by
    obtain ⟨x₁, l₁, -, -, h₁, -⟩ := hT
    obtain ⟨j, -⟩ := h₁.2.2.1
    exact Fin.pos j
  obtain ⟨b₀, D, l, r, d, hD, hTO, hn⟩ := to_of_twoOnes _ hk hT
  have hP : RingRRPair.PairRule (alg.move w.n) := by rw [halg]; exact pairRule_gatherRing _ (by omega)
  have hA : RingRRPair.AllTwoRule (alg.move w.n) := by rw [halg]; exact allTwoRule_gatherRing _
  have hS : RingRRFull.Hole6Rule (alg.move w.n) := by rw [halg]; exact hole6Rule_gatherRing _
  exact RingRRPair.twoOnes_exit e hm hRR h6 hP hA hS t b₀ D l r d hD hTO hn

include halg hm hRR in
/-- **From two holes of one node, given as offsets** (`n ≥ 6`). -/
theorem from_TO (h6 : 6 ≤ w.n) (t : ℕ) (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (l r d : ℤ)
    (hD : ∀ j, e.pos t j = b₀ + (D j : ZMod w.n)) (hT : RingRRPair.TO D l r d)
    (hn : r - l + 2 = (w.n : ℤ)) :
    ∃ t', t ≤ t' ∧ t' ≤ t + 3 * alg.robots + 1 ∧ ∃ g a b, Inv (e.pos t') g a b := by
  have hP : RingRRPair.PairRule (alg.move w.n) := by rw [halg]; exact pairRule_gatherRing _ (by omega)
  have hA : RingRRPair.AllTwoRule (alg.move w.n) := by rw [halg]; exact allTwoRule_gatherRing _
  have hS : RingRRFull.Hole6Rule (alg.move w.n) := by rw [halg]; exact hole6Rule_gatherRing _
  exact RingRRPair.twoOnes_exit e hm hRR h6 hP hA hS t b₀ D l r d hD hT hn

/-- **Handled**: the shape of task T4/T5, or two holes of one node. -/
def Handled {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  (∃ g a b, Inv c g a b) ∨ ∃ (b₀ : ZMod n) (D : Fin k → ℤ) (l r d : ℤ),
    (∀ j, c j = b₀ + (D j : ZMod n)) ∧ RingRRPair.TO D l r d ∧ r - l + 2 = (n : ℤ)

include halg hm hRR in
/-- **From a handled shape**: gathered within `k (n + 3) + 1` rounds. -/
theorem from_handled (h6 : 6 ≤ w.n) (t : ℕ) (hH : Handled (e.pos t)) :
    ∃ x, ∀ t', t + alg.robots * (w.n + 3) + 1 ≤ t' → ∀ j, e.pos t' j = x := by
  rcases hH with ⟨g, a, b, hI⟩ | ⟨b₀, D, l, r, d, hD, hT, hn⟩
  · refine ⟨g, fun t' ht' => from_inv e halg hm hRR (by omega) t g a b hI t' ?_⟩
    have := Nat.mul_le_mul_left alg.robots (show w.n ≤ w.n + 3 by omega); omega
  · obtain ⟨t₁, h1, h2, g, a, b, hI⟩ := from_TO e halg hm hRR h6 t b₀ D l r d hD hT hn
    refine ⟨g, fun t' ht' => from_inv e halg hm hRR (by omega) t₁ g a b hI t' ?_⟩
    rw [Nat.mul_add] at ht'; omega

include halg hm hRR in
/-- **From one island with a hole of one to four nodes** (`n ≥ 7`, at least four nodes). -/
theorem from_T2 (h7 : 7 ≤ w.n) (t : ℕ) (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (l r : ℤ)
    (hD : ∀ j, e.pos t j = b₀ + (D j : ZMod w.n)) (hIs : RingRRIsland.IslI D l r)
    (h3 : l + 3 ≤ r) (h2 : r - l + 2 ≤ (w.n : ℤ)) (h5 : (w.n : ℤ) ≤ r - l + 5) :
    ∃ t', t ≤ t' ∧ t' ≤ t + alg.robots ∧ Handled (e.pos t') := by
  have hH : RingRRSplit.HoleRule (alg.move w.n) := by rw [halg]; exact holeRule_gatherRing _
  obtain ⟨t', a1, a2, a3⟩ := RingRRSplit.t2_exit e hm hRR hH (by omega) t b₀ D l r hD hIs h3 h2 h5
    (Or.inl h7)
  refine ⟨t', a1, a2, ?_⟩
  rcases a3 with h | h
  · exact Or.inl h
  · right
    obtain ⟨b₀', D', l', r', d', h1, hT, hn⟩ := (RingRRPair.twoOnes_iff _).1 h
    exact ⟨b₀', D', l', r', d', h1, hT, hn⟩

include halg hm hRR in
/-- **From one island with a hole of at least five nodes** (task T3). -/
theorem from_T3 (t : ℕ) (b₀ : ZMod w.n) (l r : ℤ) (h3 : RingRRIsland.T3 (e.pos t) b₀ l r) :
    ∃ t', t ≤ t' ∧ t' ≤ t + alg.robots * (w.n + 2) ∧ Handled (e.pos t') := by
  obtain ⟨D, hD, hIs, hlr, hn⟩ := h3
  have h9 : 9 ≤ w.n := by omega
  have hI : RingRRIsland.IslandRule (alg.move w.n) := by rw [halg]; exact islandRule_gatherRing _
  obtain ⟨t₁, a1, a2, a3⟩ := RingRRIsland.t3_exit e hm hRR hI w.n t b₀ l r ⟨D, hD, hIs, hlr, hn⟩
    (by omega)
  rcases a3 with ⟨g, a, b, hInv⟩ | ⟨b₁, D₁, l₁, r₁, hD₁, hIs₁, hh⟩
  · refine ⟨t₁, a1, ?_, Or.inl ⟨g, a, b, hInv⟩⟩
    have := Nat.mul_le_mul_left alg.robots (show w.n + 1 ≤ w.n + 2 by omega); omega
  · obtain ⟨t₂, b1, b2, b3⟩ := from_T2 e halg hm hRR (by omega) t₁ b₁ D₁ l₁ r₁ hD₁ hIs₁
      (by omega) (by omega) (by omega)
    refine ⟨t₂, by omega, ?_, b3⟩
    rw [Nat.mul_add] at a2 ⊢; omega

end phases

/-! ## 3. Gathered, and two robots side by side -/

section small

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  (halg : alg.move = grMove) (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active)

include halg hm in
/-- **A gathered configuration stays gathered.** -/
theorem gathered_stays (t : ℕ) (x : ZMod w.n) (hx : ∀ j, e.pos t j = x) :
    ∀ t', t ≤ t' → ∀ j, e.pos t' j = x := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => exact hx
  | succ t' _ ih =>
    intro j
    by_cases hj : j ∈ e.active t'
    · have := e.step_active t' j hj
      unfold dest at this; rw [hm, halg] at this
      have hO : O1A (occV (view .none (e.pos t') (e.pos t' j) (e.orient t' j))) := by
        rw [occV_view, o1_iff]
        exact ⟨x, fun y => ⟨fun ⟨i, hi⟩ => by rw [← hi, ih i], fun hy => ⟨j, by rw [ih j, hy]⟩⟩⟩
      rw [this, show grMove w.n (view .none (e.pos t') (e.pos t' j) (e.orient t' j)) = .stay by
        unfold grMove; dsimp only; rw [if_pos hO]]
      simp [Move.delta, ih j]
    · rw [e.step_idle t' j hj, ih j]

include halg hm hRR in
/-- **Two robots on two adjacent nodes** gather in one round. -/
theorem from_o2 (h3 : 3 ≤ w.n) (hk : alg.robots = 2) (t : ℕ) (hO : O2A (OccC (e.pos t))) :
    ∃ x, ∀ t', t + 1 ≤ t' → ∀ j, e.pos t' j = x := by
  obtain ⟨π, hπ⟩ := hRR
  have hk0 : 0 < alg.robots := by omega
  set j := π ⟨t % alg.robots, Nat.mod_lt _ hk0⟩
  have hj : e.active t = {j} := hπ t _ rfl
  obtain ⟨y, hy⟩ := hO
  -- the other robot
  have h2 : ∀ i : Fin alg.robots, i = j ∨ i ≠ j := fun i => em _
  obtain ⟨i, hij⟩ : ∃ i : Fin alg.robots, i ≠ j := by
    by_cases hj0 : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at hj0; simp at hj0⟩
    · exact ⟨⟨0, by omega⟩, fun h => by rw [← h] at hj0; simp at hj0⟩
  have hall : ∀ l : Fin alg.robots, l = i ∨ l = j := by
    intro l
    have := l.isLt; have := i.isLt; have := j.isLt
    by_contra hc; push Not at hc
    have : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have : l.val ≠ i.val := fun h => hc.1 (Fin.ext h)
    have : l.val ≠ j.val := fun h => hc.2 (Fin.ext h)
    omega
  -- the two robots are on two adjacent nodes: the occupied nodes are `y`, `y + 1`, both
  have hy0 := (hy y).2 (Or.inl rfl)
  have hy1 := (hy (y + 1)).2 (Or.inr rfl)
  have hne : y ≠ y + 1 := by
    intro h
    have : ((1 : ℕ) : ZMod w.n) = 0 := by push_cast; linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hpj : e.pos t j = y ∨ e.pos t j = y + 1 := (hy _).1 ⟨j, rfl⟩
  have hpi : e.pos t i = (if e.pos t j = y then y + 1 else y) := by
    obtain ⟨l₀, hl₀⟩ := hy0
    obtain ⟨l₁, hl₁⟩ := hy1
    rcases hpj with h | h
    · rw [if_pos h]
      rcases hall l₁ with rfl | rfl
      · exact hl₁
      · exact absurd (h.symm.trans hl₁) hne
    · rw [if_neg (fun h' => hne (h'.symm.trans h))]
      rcases hall l₀ with rfl | rfl
      · exact hl₀
      · exact absurd (hl₀.symm.trans h) hne
  -- the move of `j`
  have hmove : e.pos (t + 1) j = e.pos t i := by
    have := e.step_active t j (by rw [hj]; rfl)
    unfold dest at this; rw [hm, halg] at this
    rw [this]
    have hO2 : O2A (occV (view .none (e.pos t) (e.pos t j) (e.orient t j))) := by
      rw [occV_view, o2_iff]; exact ⟨y, hy⟩
    have hO1 : ¬ O1A (occV (view .none (e.pos t) (e.pos t j) (e.orient t j))) := by
      rw [occV_view, o1_iff]
      rintro ⟨x, hx⟩
      exact hne (((hx _).1 hy0).trans ((hx _).1 hy1).symm)
    unfold grMove; dsimp only
    rw [if_neg hO1, if_pos hO2, occV_view]
    beta_reduce
    obtain ⟨spT, spF, smT, smF⟩ := sign_pm (e.pos t j)
    have occ1 : ∀ z, OccC (e.pos t) z ↔ (z = y ∨ z = y + 1) := hy
    have c1 : (1 : ZMod w.n) ≠ 0 := by
      exact_mod_cast RingRRFull.natCast_ne_zero_of_lt (n := w.n) (d := 1) (by norm_num) (by omega)
    have c2 : (2 : ZMod w.n) ≠ 0 := by
      exact_mod_cast RingRRFull.natCast_ne_zero_of_lt (n := w.n) (d := 2) (by norm_num) (by omega)
    have nm : ¬ OccC (e.pos t) (y - 1) := by
      rw [occ1]; rintro (h' | h')
      · exact c1 (by linear_combination -h')
      · exact c2 (by linear_combination -h')
    have np : ¬ OccC (e.pos t) (y + 1 + 1) := by
      rw [occ1]; rintro (h' | h')
      · exact c2 (by linear_combination h')
      · exact c1 (by linear_combination h')
    rcases hpj with h | h
    · rw [hpi, if_pos h]
      cases ho : e.orient t j
      · rw [spF, h, if_neg nm]
        simp only [Move.delta, sign, Bool.false_eq_true, ite_false]; ring
      · rw [spT, h, if_pos ((occ1 _).2 (Or.inr rfl))]
        simp only [Move.delta, sign, ite_true]; ring
    · rw [hpi, if_neg (show ¬ e.pos t j = y from fun h' => hne (h'.symm.trans h))]
      cases ho : e.orient t j
      · rw [spF, h, if_pos ((occ1 _).2 (Or.inl (by ring)))]
        simp only [Move.delta, sign, Bool.false_eq_true, ite_false]; ring
      · rw [spT, h, if_neg np]
        simp only [Move.delta, sign, ite_true]; ring
  refine ⟨e.pos t i, gathered_stays e halg hm (t + 1) (e.pos t i) ?_⟩
  intro l
  rcases hall l with rfl | rfl
  · rw [e.step_idle t _ (by rw [hj]; exact hij)]
  · exact hmove

end small

/-! ## 4. Any configuration, `n ≥ 7` -/

/-- An island of at most three nodes is a shape `o1`, `o2` or `o3`. -/
theorem small_island {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (b₀ : ZMod n) (D : Fin k → ℤ) (r : ℤ)
    (hD : ∀ i, c i = b₀ + (D i : ZMod n)) (hIs : RingRRIsland.IslI D 0 r) (hr : r ≤ 2) (h0 : 0 ≤ r) :
    O1A (OccC c) ∨ O2A (OccC c) ∨ O3A (OccC c) := by
  have occ : ∀ y, OccC c y ↔ ∃ d : ℤ, 0 ≤ d ∧ d ≤ r ∧ y = b₀ + (d : ZMod n) := by
    intro y; constructor
    · rintro ⟨i, rfl⟩; exact ⟨D i, (hIs.mem i).1, (hIs.mem i).2, hD i⟩
    · rintro ⟨d, h1, h2, rfl⟩; obtain ⟨i, hi⟩ := hIs.cover d h1 h2; exact ⟨i, by rw [hD i, hi]⟩
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl | rfl | rfl
  · left; refine ⟨b₀, fun y => ?_⟩; rw [occ]
    constructor
    · rintro ⟨d, h1, h2, rfl⟩; rw [show d = 0 by omega]; simp
    · rintro rfl; exact ⟨0, le_rfl, le_rfl, by simp⟩
  · right; left; refine ⟨b₀, fun y => ?_⟩; rw [occ]
    constructor
    · rintro ⟨d, h1, h2, rfl⟩
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · left; simp
      · right; simp
    · rintro (rfl | rfl)
      · exact ⟨0, le_rfl, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, le_rfl, by simp⟩
  · right; right; refine ⟨b₀ + 1, fun y => ?_⟩; rw [occ]
    constructor
    · rintro ⟨d, h1, h2, rfl⟩
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
      · left; simp
      · right; left; simp
      · right; right; push_cast; ring
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, le_rfl, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by norm_num, by push_cast; ring⟩
      · exact ⟨2, by norm_num, le_rfl, by push_cast; ring⟩

section main

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  (halg : alg.move = grMove) (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active)

include halg hm hRR in
/-- **From the full dispersed ring** (`n ≥ 7`). -/
theorem from_full (h7 : 7 ≤ w.n) (t : ℕ) (hsurj : ∀ x, ∃ i, e.pos t i = x)
    (hinj : Function.Injective (e.pos t)) :
    ∃ t', t ≤ t' ∧ t' ≤ t + 1 + alg.robots ∧ Handled (e.pos t') := by
  have hF : RingRRFull.FullRule (alg.move w.n) := by rw [halg]; exact fullRule_gatherRing _ h7
  have hH : RingRRSplit.HoleRule (alg.move w.n) := by rw [halg]; exact holeRule_gatherRing _
  obtain ⟨t', a1, a2, a3⟩ := RingRRFull.full_exit e hm hRR hF hH h7 t hsurj hinj
  refine ⟨t', by omega, a2, ?_⟩
  rcases a3 with h | h
  · exact Or.inl h
  · right
    obtain ⟨b₀', D', l', r', d', h1, hT, hn⟩ := (RingRRPair.twoOnes_iff _).1 h
    exact ⟨b₀', D', l', r', d', h1, hT, hn⟩

include halg hm hRR in
/-- **GATHERRING gathers every acceptable configuration, `n ≥ 7`**, given `V1Hyp`: within
`k (7n + 12) + 2` rounds every robot is on one node, for good. -/
theorem gathers_ge7 (H : V1Hyp) (h7 : 7 ≤ w.n) (t₀ : ℕ) (hk : 0 < alg.robots)
    (hO3 : ¬ O3A (OccC (e.pos t₀))) (hO2 : O2A (OccC (e.pos t₀)) → alg.robots = 2)
    (hfull : NoHoleA (OccC (e.pos t₀)) → Function.Injective (e.pos t₀)) :
    ∃ x, ∀ t', t₀ + alg.robots * (7 * w.n + 12) + 2 ≤ t' → ∀ j, e.pos t' j = x := by
  haveI : NeZero w.n := ⟨by omega⟩
  classical
  set A := OccC (e.pos t₀)
  have h6 : 6 ≤ w.n := by omega
  -- finishing from a handled shape at `t₁ ≤ t₀ + k (n + 9) + 1`
  have fin : ∀ t₁, t₁ ≤ t₀ + alg.robots * (6 * w.n + 9) + 1 → Handled (e.pos t₁) →
      ∃ x, ∀ t', t₀ + alg.robots * (7 * w.n + 12) + 2 ≤ t' → ∀ j, e.pos t' j = x := by
    intro t₁ h1 hH
    obtain ⟨x, hx⟩ := from_handled e halg hm hRR h6 t₁ hH
    refine ⟨x, fun t' ht' => hx t' ?_⟩
    have : alg.robots * (6 * w.n + 9) + alg.robots * (w.n + 3) = alg.robots * (7 * w.n + 12) := by ring
    omega
  have k1 : alg.robots ≤ alg.robots * (w.n + 9) := Nat.le_mul_of_pos_right _ (by omega)
  have kk : alg.robots * (w.n + 9) ≤ alg.robots * (6 * w.n + 9) :=
    Nat.mul_le_mul_left _ (by omega)
  by_cases hO1 : O1A A
  · obtain ⟨x, hx⟩ := hO1
    exact ⟨x, fun t' ht' => gathered_stays e halg hm t₀ x (fun j => (hx _).1 ⟨j, rfl⟩) t' (by omega)⟩
  by_cases hO2' : O2A A
  · obtain ⟨x, hx⟩ := from_o2 e halg hm hRR (by omega) (hO2 hO2') t₀ hO2'
    exact ⟨x, fun t' ht' => hx t' (by omega)⟩
  by_cases hP : PA A
  · obtain ⟨g, hI⟩ := inv_of_P (by omega) _ hP
    exact fin t₀ (by omega) (Or.inl ⟨g, 1, 1, hI⟩)
  by_cases hT4 : TwoHolesA A (fun l₁ l₂ => l₁ = 1 ∧ 2 ≤ l₂)
  · exact fin t₀ (by omega) (Or.inl (inv_of_twoHoles _ hk hT4))
  -- one hole: one island
  have isl : ∀ (Q : ℕ → Prop), OneHoleA A Q → ∃ (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (h : ℕ),
      Q h ∧ 1 ≤ h ∧ h < w.n ∧ (∀ i, e.pos t₀ i = b₀ + (D i : ZMod w.n)) ∧
      RingRRIsland.IslI D 0 ((w.n : ℤ) - h - 1) ∧ 4 ≤ w.n - h := by
    rintro Q ⟨x, h, hx, hQ, hu⟩
    obtain ⟨D, hD, hIs⟩ := island_of_oneHole _ hk x h hx hu
    refine ⟨_, D, h, hQ, hx.1, hx.2.1, hD, hIs, ?_⟩
    by_contra hc
    have hlt := hx.2.1
    rcases small_island _ _ D _ hD hIs (by omega) (by omega) with h' | h' | h'
    · exact hO1 h'
    · exact hO2' h'
    · exact hO3 h'
  by_cases hT3 : OneHoleA A (fun l => 5 ≤ l)
  · obtain ⟨b₀, D, h, hQ, h1, h2, hD, hIs, h4⟩ := isl _ hT3
    obtain ⟨t₁, a1, a2, a3⟩ := from_T3 e halg hm hRR t₀ b₀ 0 ((w.n : ℤ) - h - 1)
      ⟨D, hD, hIs, by omega, by omega⟩
    refine fin t₁ ?_ a3
    have := Nat.mul_le_mul_left alg.robots (show w.n + 2 ≤ w.n + 9 by omega); omega
  by_cases hN : NoHoleA A
  · have hsurj : ∀ x, ∃ i, e.pos t₀ i = x := by
      intro x
      by_contra hx
      push Not at hx
      obtain ⟨y, l, hh, -⟩ := empty_in_hole A (e.pos t₀ ⟨0, hk⟩) ⟨_, rfl⟩ x
        (fun ⟨i, hi⟩ => hx i hi)
      exact hN y l hh
    obtain ⟨t₁, a1, a2, a3⟩ := from_full e halg hm hRR h7 t₀ hsurj (hfull hN)
    exact fin t₁ (by omega) a3
  by_cases hT2 : OneHoleA A (fun l => l ≤ 4)
  · obtain ⟨b₀, D, h, hQ, h1, h2, hD, hIs, h4⟩ := isl _ hT2
    obtain ⟨t₁, a1, a2, a3⟩ := from_T2 e halg hm hRR h7 t₀ b₀ D 0 ((w.n : ℤ) - h - 1) hD hIs
      (by omega) (by omega) (by omega)
    exact fin t₁ (by omega) a3
  -- task T1
  have hT1 : InT1 A := ⟨hO1, hO2', hO3, hP, hT4, hT3, hN, hT2⟩
  by_cases hTO : TwoOnesA A
  · obtain ⟨b₀, D, l, r, d, hD, hT, hn⟩ := to_of_twoOnes _ hk hTO
    exact fin t₀ (by omega) (Or.inr ⟨b₀, D, l, r, d, hD, hT, hn⟩)
  · obtain ⟨t₁, a1, a2, a3⟩ := H axes w alg e halg hm hRR h6 t₀ hT1 hTO
    refine fin t₁ (by have := Nat.mul_le_mul_left alg.robots (show 6 * w.n + 4 ≤ 6 * w.n + 9 by omega); omega) ?_
    rcases a3 with h | h | ⟨h, -⟩
    · exact Or.inl h
    · obtain ⟨b₀, D, l, r, d, hD, hT, hn⟩ := to_of_twoOnes _ hk h
      exact Or.inr ⟨b₀, D, l, r, d, hD, hT, hn⟩
    · omega

end main

/-! ## 5. The 6-ring -/

section six

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  (halg : alg.move = grMove) (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active)

include halg hm hRR in
/-- **From one hole of one node on the 6-ring.** -/
theorem from_islI6 (h6 : w.n = 6) (t : ℕ) (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (l : ℤ)
    (hD : ∀ i, e.pos t i = b₀ + (D i : ZMod w.n)) (hIs : RingRRIsland.IslI D l (l + 4)) :
    ∃ t', t ≤ t' ∧ t' ≤ t + alg.robots ∧ Handled (e.pos t') := by
  have hS : RingRRFull.Hole6Rule (alg.move w.n) := by rw [halg]; exact hole6Rule_gatherRing _
  obtain ⟨t', a1, a2, a3⟩ := RingRRFull.six_exit e hm hRR hS h6 t b₀ D l hD hIs
  obtain ⟨b₂, D₂, l₂, r₂, d₂, h1, h2, h3, h4⟩ := RingRRPair.twoOnesN_TO a3
  exact ⟨t', a1, a2, Or.inr ⟨b₂, D₂, l₂, r₂, d₂, h1, h2, h3⟩⟩

include halg hm hRR in
/-- **From the full dispersed 6-ring.** -/
theorem from_full6 (h6 : w.n = 6) (t : ℕ) (hsurj : ∀ x, ∃ i, e.pos t i = x)
    (hinj : Function.Injective (e.pos t)) :
    ∃ t', t ≤ t' ∧ t' ≤ t + 1 + alg.robots ∧ Handled (e.pos t') := by
  haveI : NeZero w.n := ⟨by omega⟩
  obtain ⟨π, hπ⟩ := hRR
  obtain ⟨j0, -⟩ := hsurj 0
  have hk : 0 < alg.robots := Fin.pos j0
  set j := π ⟨t % alg.robots, Nat.mod_lt _ hk⟩
  have hj : e.active t = {j} := hπ t _ rfl
  have hF : RingRRFull.FullRule (alg.move w.n) := by
    rw [halg]
    -- on the 6-ring every node occupied is task T2 with no hole: a step to either side
    intro k c hsurj' j' o
    have hall : ∀ x, OccC c x := hsurj'
    have hno : ∀ y len, ¬ HoleA (OccC c) y len := fun y len h =>
      h.2.2.2.2 0 h.1 (by simpa using hall _)
    obtain ⟨hNo, hOne, hTwo⟩ := none_char (OccC c) hno
    have dne : ∀ u v : ℤ, 0 ≤ u → u < w.n → 0 ≤ v → v < w.n → u ≠ v →
        (0 : ZMod w.n) + (u : ZMod w.n) ≠ 0 + (v : ZMod w.n) := fun u v h1 h3 h4 h5 huv he =>
      huv (eq_win (0 : ZMod w.n) 0 u v h1 (by omega) h4 (by omega) he)
    have oc := fun (u : ℤ) => hall ((0 : ZMod w.n) + (u : ZMod w.n))
    have nO1 := notO1_of _ (oc 0) (oc 1) (dne 0 1 (by omega) (by omega) (by omega) (by omega) (by omega))
    have nO2 := notO2_of _ (oc 0) (oc 1) (oc 2)
      (dne 0 1 (by omega) (by omega) (by omega) (by omega) (by omega))
      (dne 0 2 (by omega) (by omega) (by omega) (by omega) (by omega))
      (dne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega))
    have nP := notP_of _ (oc 0) (oc 1) (oc 2)
      (dne 0 1 (by omega) (by omega) (by omega) (by omega) (by omega))
      (dne 0 2 (by omega) (by omega) (by omega) (by omega) (by omega))
      (dne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega))
    have nO3 := notO3_four _ (oc 0) (oc 1) (oc 2) (oc 3)
      (dne 0 1 (by omega) (by omega) (by omega) (by omega) (by omega))
      (dne 0 2 (by omega) (by omega) (by omega) (by omega) (by omega))
      (dne 0 3 (by omega) (by omega) (by omega) (by omega) (by omega))
      (dne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega))
      (dne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega))
      (dne 2 3 (by omega) (by omega) (by omega) (by omega) (by omega))
    unfold grMove
    dsimp only
    rw [occV_view, if_neg (by rw [o1_iff]; exact nO1), if_neg (by rw [o2_iff]; exact nO2),
      if_neg (by rw [o3_iff]; exact nO3), if_neg (by rw [p_iff]; exact nP),
      if_neg (by rw [twoHoles_iff]; exact hTwo _),
      if_neg (by rw [oneHole_iff]; exact hOne _),
      if_pos (Or.inl (by rw [noHole_iff]; exact hNo))]
    unfold mT2
    dsimp only
    rw [if_pos ⟨hall _, hall _⟩, if_pos (by rw [noHole_iff]; exact hNo)]
    refine ⟨if o then 1 else -1, by cases o <;> simp, ?_⟩
    cases o <;> simp [sign, Move.delta]
  obtain ⟨δ, hδ, hmv⟩ := hF _ (e.pos t) hsurj j (e.orient t j)
  have hmove : e.pos (t + 1) j = e.pos t j + (δ : ZMod w.n) := by
    have := e.step_active t j (by rw [hj]; rfl)
    unfold dest at this; rw [hm] at this; rw [this, hmv]
  obtain ⟨D, hD, hIs⟩ := RingRRFull.full_step (by omega) (e.pos t) (e.pos (t + 1))
    hsurj hinj j δ hδ hmove (fun i hi => e.step_idle t i (by rw [hj]; exact hi))
  have hr : ((w.n : ℤ) - 2) = 0 + 4 := by rw [h6]; norm_num
  rw [hr] at hIs
  obtain ⟨t', a1, a2, a3⟩ := from_islI6 e halg hm ⟨π, hπ⟩ h6 (t + 1) _ D 0 hD hIs
  exact ⟨t', by omega, by omega, a3⟩

include halg hm hRR in
/-- **GATHERRING gathers every acceptable configuration of the 6-ring**, given `V1Hyp`. -/
theorem gathers_six (H : V1Hyp) (h6 : w.n = 6) (t₀ : ℕ) (hk : 0 < alg.robots)
    (hO3 : ¬ O3A (OccC (e.pos t₀))) (hO2 : O2A (OccC (e.pos t₀)) → alg.robots = 2)
    (hfull : NoHoleA (OccC (e.pos t₀)) → Function.Injective (e.pos t₀)) :
    ∃ x, ∀ t', t₀ + alg.robots * (7 * w.n + 12) + 2 ≤ t' → ∀ j, e.pos t' j = x := by
  haveI : NeZero w.n := ⟨by omega⟩
  classical
  set A := OccC (e.pos t₀)
  have hge : 6 ≤ w.n := by omega
  have fin : ∀ t₁, t₁ ≤ t₀ + alg.robots * (6 * w.n + 9) + 1 → Handled (e.pos t₁) →
      ∃ x, ∀ t', t₀ + alg.robots * (7 * w.n + 12) + 2 ≤ t' → ∀ j, e.pos t' j = x := by
    intro t₁ h1 hH
    obtain ⟨x, hx⟩ := from_handled e halg hm hRR hge t₁ hH
    refine ⟨x, fun t' ht' => hx t' ?_⟩
    have : alg.robots * (6 * w.n + 9) + alg.robots * (w.n + 3) = alg.robots * (7 * w.n + 12) := by ring
    omega
  have k1 : alg.robots ≤ alg.robots * (w.n + 9) := Nat.le_mul_of_pos_right _ (by omega)
  have kk : alg.robots * (w.n + 9) ≤ alg.robots * (6 * w.n + 9) :=
    Nat.mul_le_mul_left _ (by omega)
  by_cases hO1 : O1A A
  · obtain ⟨x, hx⟩ := hO1
    exact ⟨x, fun t' ht' => gathered_stays e halg hm t₀ x (fun j => (hx _).1 ⟨j, rfl⟩) t' (by omega)⟩
  by_cases hO2' : O2A A
  · obtain ⟨x, hx⟩ := from_o2 e halg hm hRR (by omega) (hO2 hO2') t₀ hO2'
    exact ⟨x, fun t' ht' => hx t' (by omega)⟩
  by_cases hP : PA A
  · obtain ⟨g, hI⟩ := inv_of_P (by omega) _ hP
    exact fin t₀ (by omega) (Or.inl ⟨g, 1, 1, hI⟩)
  by_cases hT4 : TwoHolesA A (fun l₁ l₂ => l₁ = 1 ∧ 2 ≤ l₂)
  · exact fin t₀ (by omega) (Or.inl (inv_of_twoHoles _ hk hT4))
  have isl : ∀ (Q : ℕ → Prop), OneHoleA A Q → ∃ (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (h : ℕ),
      Q h ∧ 1 ≤ h ∧ h < w.n ∧ (∀ i, e.pos t₀ i = b₀ + (D i : ZMod w.n)) ∧
      RingRRIsland.IslI D 0 ((w.n : ℤ) - h - 1) ∧ 4 ≤ w.n - h := by
    rintro Q ⟨x, h, hx, hQ, hu⟩
    obtain ⟨D, hD, hIs⟩ := island_of_oneHole _ hk x h hx hu
    refine ⟨_, D, h, hQ, hx.1, hx.2.1, hD, hIs, ?_⟩
    by_contra hc
    have hlt := hx.2.1
    rcases small_island _ _ D _ hD hIs (by omega) (by omega) with h' | h' | h'
    · exact hO1 h'
    · exact hO2' h'
    · exact hO3 h'
  by_cases hT3 : OneHoleA A (fun l => 5 ≤ l)
  · obtain ⟨b₀, D, h, hQ, h1, h2, hD, hIs, h4⟩ := isl _ hT3
    omega
  by_cases hN : NoHoleA A
  · have hsurj : ∀ x, ∃ i, e.pos t₀ i = x := by
      intro x
      by_contra hx
      push Not at hx
      obtain ⟨y, l, hh, -⟩ := empty_in_hole A (e.pos t₀ ⟨0, hk⟩) ⟨_, rfl⟩ x
        (fun ⟨i, hi⟩ => hx i hi)
      exact hN y l hh
    obtain ⟨t₁, a1, a2, a3⟩ := from_full6 e halg hm hRR h6 t₀ hsurj (hfull hN)
    exact fin t₁ (by omega) a3
  by_cases hT2 : OneHoleA A (fun l => l ≤ 4)
  · obtain ⟨b₀, D, h, hQ, h1, h2, hD, hIs, h4⟩ := isl _ hT2
    by_cases hh1 : h = 1
    · subst hh1
      have hr : ((w.n : ℤ) - ((1 : ℕ) : ℤ) - 1) = 0 + 4 := by rw [h6]; norm_num
      rw [hr] at hIs
      obtain ⟨t₁, a1, a2, a3⟩ := from_islI6 e halg hm hRR h6 t₀ b₀ D 0 hD hIs
      exact fin t₁ (by omega) a3
    · have hH : RingRRSplit.HoleRule (alg.move w.n) := by rw [halg]; exact holeRule_gatherRing _
      obtain ⟨t₁, a1, a2, a3⟩ := RingRRSplit.t2_exit e hm hRR hH hge t₀ b₀ D 0
        ((w.n : ℤ) - h - 1) hD hIs (by omega) (by omega) (by omega) (Or.inr (by omega))
      refine fin t₁ (by omega) ?_
      rcases a3 with h' | h'
      · exact Or.inl h'
      · right
        obtain ⟨b₀', D', l', r', d', h1', hT, hn⟩ := (RingRRPair.twoOnes_iff _).1 h'
        exact ⟨b₀', D', l', r', d', h1', hT, hn⟩
  have hT1 : InT1 A := ⟨hO1, hO2', hO3, hP, hT4, hT3, hN, hT2⟩
  by_cases hTO : TwoOnesA A
  · obtain ⟨b₀, D, l, r, d, hD, hT, hn⟩ := to_of_twoOnes _ hk hTO
    exact fin t₀ (by omega) (Or.inr ⟨b₀, D, l, r, d, hD, hT, hn⟩)
  · obtain ⟨t₁, a1, a2, a3⟩ := H axes w alg e halg hm hRR hge t₀ hT1 hTO
    rcases a3 with h | h | ⟨-, b₀, D, l, hD, hIs⟩
    · exact fin t₁ (by have := Nat.mul_le_mul_left alg.robots (show 6 * w.n + 4 ≤ 6 * w.n + 9 by omega); omega)
        (Or.inl h)
    · obtain ⟨b₀, D, l, r, d, hD, hT, hn⟩ := to_of_twoOnes _ hk h
      exact fin t₁ (by have := Nat.mul_le_mul_left alg.robots (show 6 * w.n + 4 ≤ 6 * w.n + 9 by omega); omega)
        (Or.inr ⟨b₀, D, l, r, d, hD, hT, hn⟩)
    · obtain ⟨t₂, b1, b2, b3⟩ := from_islI6 e halg hm hRR h6 t₁ b₀ D l hD hIs
      refine fin t₂ ?_ b3
      have := Nat.mul_le_mul_left alg.robots (show 6 * w.n + 5 ≤ 6 * w.n + 9 by omega)
      rw [Nat.mul_add] at this ⊢; nlinarith

end six

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRAssemble
