module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRSplit

@[expose] public section

/-!
# GATHERRING on rings under round robin, part 3b′: no hole, and the 6-ring (12 Nov 2026)

[Navarra2025Oblivious] task T2, the two cases left out of part 3b.

* **No hole** (the dispersed start with every node occupied): move `m2` sends an activated robot
  to either neighbour (`FullRule`).  The first activated robot is alone on its node, which
  empties: one island with a hole of one node (`full_step`), and part 3b applies (`full_exit`,
  `n ≥ 7`).
* **The 6-ring with a hole of one node**: the source's special case of move `m2` — the robots
  next to the middle of the island `[l, l + 4]` step onto the middle (`sixZ`, `Hole6Rule`).
  Nobody steps onto `l + 1`, so it empties within `k` rounds unless `l + 3` empties first; either
  way the configuration has two holes of one node (`six_exit`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRFull

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRGather
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRContract
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRIsland
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRSplit

/-! ## 1. No hole -/

/-- **The rule answers as GATHERRING with every node occupied**: a step to either side. -/
def FullRule {n : ℕ} (mv : (ZMod n → ℕ) → Move) : Prop :=
  ∀ (k : ℕ) (c : Fin k → ZMod n), (∀ x, ∃ j, c j = x) →
    ∀ j o, ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
      c j + sign o * (mv (view .none c (c j) o)).delta = c j + (δ : ZMod n)

theorem natCast_ne_zero_of_lt {n d : ℕ} (h1 : 0 < d) (h2 : d < n) : ((d : ℕ) : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; exact absurd (Nat.le_of_dvd h1 h) (by omega)

/-- **After the first move from the full ring**: one island `[0, n − 2]` from the node after the
emptied one. -/
theorem full_step {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (c c' : Fin k → ZMod n)
    (hsurj : ∀ x, ∃ i, c i = x) (hinj : Function.Injective c) (j : Fin k) (δ : ℤ)
    (hδ : δ = 1 ∨ δ = -1) (hj : c' j = c j + (δ : ZMod n)) (hi : ∀ i, i ≠ j → c' i = c i) :
    ∃ D : Fin k → ℤ, (∀ i, c' i = (c j + 1) + (D i : ZMod n)) ∧ IslI D 0 ((n : ℤ) - 2) := by
  set b₀ := c j + 1
  have hne : ∀ i, c' i ≠ c j := by
    intro i h
    by_cases hij : i = j
    · subst hij; rw [hj] at h
      have : ((δ : ℤ) : ZMod n) = 0 := by linear_combination h
      rcases hδ with rfl | rfl
      · exact natCast_ne_zero_of_lt (n := n) (d := 1) (by norm_num) (by omega) (by exact_mod_cast this)
      · exact natCast_ne_zero_of_lt (n := n) (d := 1) (by norm_num) (by omega)
          (by have := congrArg Neg.neg this; push_cast at this; simpa using this)
    · rw [hi i hij] at h; exact hij (hinj h)
  have hval : ∀ x : ZMod n, x ≠ c j → (x - b₀).val ≤ n - 2 := by
    intro x hx
    have hlt := ZMod.val_lt (x - b₀)
    by_contra h
    have hv : (x - b₀).val = n - 1 := by omega
    have : x - b₀ = ((n - 1 : ℕ) : ZMod n) := by rw [← hv, ZMod.natCast_zmod_val]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self] at this
    exact hx (by simp only [b₀] at this; linear_combination this)
  refine ⟨fun i => ((c' i - b₀).val : ℤ), fun i => ?_, ⟨fun i => ?_, fun d h1 h2 => ?_⟩⟩
  · push_cast; rw [ZMod.natCast_zmod_val]; ring
  · have := hval (c' i) (hne i); constructor <;> omega
  · obtain ⟨i, hci⟩ := hsurj (b₀ + ((d.toNat : ℕ) : ZMod n))
    have hij : i ≠ j := by
      intro hij; subst hij
      have : (((d.toNat + 1 : ℕ)) : ZMod n) = 0 := by
        push_cast; simp only [b₀] at hci; linear_combination -hci
      exact natCast_ne_zero_of_lt (by omega) (by omega) this
    refine ⟨i, ?_⟩
    show (((c' i - b₀).val : ℕ) : ℤ) = d
    rw [hi i hij, hci, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega

section exec

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active)

include hm hRR in
/-- **From the full dispersed ring, task T2 ends within `k + 1` rounds** (`n ≥ 7`). -/
theorem full_exit (hF : FullRule (alg.move w.n)) (hH : HoleRule (alg.move w.n)) (h7 : 7 ≤ w.n)
    (t1 : ℕ) (hsurj : ∀ x, ∃ i, e.pos t1 i = x) (hinj : Function.Injective (e.pos t1)) :
    ∃ t, t1 + 1 ≤ t ∧ t ≤ t1 + 1 + alg.robots ∧ T2Exit (e.pos t) := by
  obtain ⟨π, hπ⟩ := hRR
  obtain ⟨j0, -⟩ := hsurj 0
  have hk : 0 < alg.robots := Fin.pos j0
  set j := π ⟨t1 % alg.robots, Nat.mod_lt _ hk⟩
  have hj : e.active t1 = {j} := hπ t1 _ rfl
  obtain ⟨δ, hδ, hmv⟩ := hF _ (e.pos t1) hsurj j (e.orient t1 j)
  have hmove : e.pos (t1 + 1) j = e.pos t1 j + (δ : ZMod w.n) := by
    have := e.step_active t1 j (by rw [hj]; rfl)
    unfold dest at this; rw [hm] at this; rw [this, hmv]
  obtain ⟨D, hD, hIs⟩ := full_step (by have := w.three_le; omega) (e.pos t1) (e.pos (t1 + 1))
    hsurj hinj j δ hδ hmove (fun i hi => e.step_idle t1 i (by rw [hj]; exact hi))
  obtain ⟨t, a1, a2, a3⟩ := t2_exit e hm ⟨π, hπ⟩ hH (by omega) (t1 + 1) _ D 0 ((w.n : ℤ) - 2) hD hIs
    (by omega) (by omega) (by omega) (Or.inl h7)
  exact ⟨t, a1, a2, a3⟩

end exec

/-! ## 2. The 6-ring with a hole of one node -/

/-- Two holes of one node, **not** both islands of two nodes (the form `RingRRPair.pair_exit`
takes). -/
def TwoOnesN {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ (b₀ : ZMod n) (D : Fin k → ℤ) (l r d : ℤ), (∀ j, c j = b₀ + (D j : ZMod n)) ∧
    l < d ∧ d < r ∧ r - l + 2 = (n : ℤ) ∧ (∀ j, l ≤ D j ∧ D j ≤ r ∧ D j ≠ d) ∧
    (∀ x, l ≤ x → x ≤ r → x ≠ d → ∃ j, D j = x) ∧ ¬ (d = l + 2 ∧ r = d + 2)

/-- **Move `m2` on the 6-ring with a hole of one node**, on offsets of the island `[l, l + 4]`:
the robots on `l + 1` and `l + 3` step onto `l + 2`; the others stay. -/
def sixZ (l d : ℤ) : ℤ := if d = l + 1 then 1 else if d = l + 3 then -1 else 0

/-- **The rule answers as GATHERRING on the 6-ring with a hole of one node.** -/
def Hole6Rule {n : ℕ} (mv : (ZMod n → ℕ) → Move) : Prop :=
  n = 6 → ∀ (k : ℕ) (c : Fin k → ZMod n) (b₀ : ZMod n) (D : Fin k → ℤ) (l : ℤ),
    (∀ j, c j = b₀ + (D j : ZMod n)) → IslI D l (l + 4) →
    ∀ j o, c j + sign o * (mv (view .none c (c j) o)).delta =
      b₀ + ((D j + sixZ l (D j) : ℤ) : ZMod n)

section exec6

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active)
  (hS : Hole6Rule (alg.move w.n)) (h6 : w.n = 6)

include hm hS h6 in
theorem six_step (t : ℕ) (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (l : ℤ)
    (hD : ∀ j, e.pos t j = b₀ + (D j : ZMod w.n)) (hIs : IslI D l (l + 4)) (j : Fin alg.robots)
    (hj : e.active t = {j}) :
    (TwoOnesN (e.pos (t + 1)) ∨
      ∃ D', (∀ i, e.pos (t + 1) i = b₀ + (D' i : ZMod w.n)) ∧ IslI D' l (l + 4)) ∧
      e.pos (t + 1) j = b₀ + ((D j + sixZ l (D j) : ℤ) : ZMod w.n) := by
  have hmove : e.pos (t + 1) j = b₀ + ((D j + sixZ l (D j) : ℤ) : ZMod w.n) := by
    have := e.step_active t j (by rw [hj]; rfl)
    unfold dest at this; rw [hm] at this; rw [this]
    exact hS h6 _ (e.pos t) b₀ D l hD hIs j (e.orient t j)
  refine ⟨?_, hmove⟩
  have hnew : ∀ i, e.pos (t + 1) i =
      b₀ + (Function.update D j (D j + sixZ l (D j)) i : ZMod w.n) := by
    intro i
    by_cases hi : i = j
    · subst hi; rw [hmove]; simp
    · rw [e.step_idle t i (by rw [hj]; exact hi), Function.update_of_ne hi]; exact hD i
  have hmj := hIs.mem j
  set δ := sixZ l (D j) with hδdef
  have hδ : (D j = l + 1 ∧ δ = 1) ∨ (D j = l + 3 ∧ δ = -1) ∨
      (D j ≠ l + 1 ∧ D j ≠ l + 3 ∧ δ = 0) := by
    simp only [hδdef, sixZ]; split_ifs <;> omega
  by_cases hstay : δ = 0
  · right
    refine ⟨_, hnew, fun i => ?_, fun d h1 h2 => ?_⟩
    · by_cases hi : i = j
      · subst hi; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hi]; exact hIs.mem i
    · obtain ⟨i, hi⟩ := hIs.cover d h1 h2
      by_cases hij : i = j
      · subst hij; exact ⟨i, by simp [hstay, hi]⟩
      · exact ⟨i, by simp only [Function.update_of_ne hij]; exact hi⟩
  · by_cases hother : ∃ i, i ≠ j ∧ D i = D j
    · right
      obtain ⟨i₀, hi₀, hd₀⟩ := hother
      refine ⟨_, hnew, fun i => ?_, fun d h1 h2 => ?_⟩
      · by_cases hi : i = j
        · subst hi; simp only [Function.update_self]; omega
        · simp only [Function.update_of_ne hi]; exact hIs.mem i
      · by_cases hdj : d = D j
        · exact ⟨i₀, by simp only [Function.update_of_ne hi₀]; omega⟩
        · obtain ⟨i, hi⟩ := hIs.cover d h1 h2
          have hij : i ≠ j := fun hij => hdj (by rw [← hi, hij])
          exact ⟨i, by simp only [Function.update_of_ne hij]; exact hi⟩
    · push Not at hother
      left
      refine ⟨b₀, _, l, l + 4, D j, hnew, by omega, by omega, by omega, fun i => ?_,
        fun x h1 h2 hx => ?_, by omega⟩
      · by_cases hi : i = j
        · subst hi; simp only [Function.update_self]; omega
        · simp only [Function.update_of_ne hi]
          have := hIs.mem i; have := hother i hi; omega
      · by_cases hxj : x = D j + δ
        · exact ⟨j, by simp [hxj]⟩
        · obtain ⟨i, hi⟩ := hIs.cover x h1 h2
          have hij : i ≠ j := fun hij => hx (by rw [← hi, hij])
          exact ⟨i, by simp only [Function.update_of_ne hij]; exact hi⟩

include hm hRR hS h6 in
/-- **On the 6-ring, a hole of one node becomes two within `k` rounds.** -/
theorem six_exit (t1 : ℕ) (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (l : ℤ)
    (hD : ∀ j, e.pos t1 j = b₀ + (D j : ZMod w.n)) (hIs : IslI D l (l + 4)) :
    ∃ t, t1 ≤ t ∧ t ≤ t1 + alg.robots ∧ TwoOnesN (e.pos t) := by
  obtain ⟨π, hπ⟩ := hRR
  obtain ⟨j0, -⟩ := hIs.cover l le_rfl (by omega)
  have hk : 0 < alg.robots := Fin.pos j0
  have hact : ∀ t, e.active t = {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩} := fun t => hπ t _ rfl
  let Q : ℕ → Prop := fun t => (∃ t', t1 ≤ t' ∧ t' ≤ t ∧ TwoOnesN (e.pos t')) ∨
    ∃ D', (∀ i, e.pos t i = b₀ + (D' i : ZMod w.n)) ∧ IslI D' l (l + 4)
  have hQ : ∀ t, t1 ≤ t → Q t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inr ⟨D, hD, hIs⟩
    | succ t ht ih =>
      rcases ih with ⟨t', a1, a2, a3⟩ | ⟨D', hD', hIs'⟩
      · exact Or.inl ⟨t', a1, by omega, a3⟩
      · rcases (six_step e hm hS h6 t b₀ D' l hD' hIs' _ (hact t)).1 with hx | hx
        · exact Or.inl ⟨t + 1, by omega, le_rfl, hx⟩
        · exact Or.inr hx
  by_cases hdone : ∃ t', t1 ≤ t' ∧ t' ≤ t1 + alg.robots ∧ TwoOnesN (e.pos t')
  · exact hdone
  · exfalso
    push Not at hdone
    have hin : ∀ t, t1 ≤ t → t ≤ t1 + alg.robots →
        ∃ D', (∀ i, e.pos t i = b₀ + (D' i : ZMod w.n)) ∧ IslI D' l (l + 4) := fun t a1 a2 => by
      rcases hQ t a1 with ⟨t', b1, b2, b3⟩ | h
      · exact absurd b3 (hdone t' b1 (by omega))
      · exact h
    have hn : ((w.n : ℕ) : ℤ) = 6 := by rw [h6]; rfl
    have hempty := empties e ⟨π, hπ⟩ hk t1 (b₀ + ((l + 1 : ℤ) : ZMod w.n)) (by
      intro t a1 a2 j hj heq
      obtain ⟨D', hD', hIs'⟩ := hin t a1 (by omega)
      have hj' : e.active t = {j} := by
        rw [hact t] at hj ⊢; rw [Set.mem_singleton_iff] at hj; rw [hj]
      have hmv := (six_step e hm hS h6 t b₀ D' l hD' hIs' j hj').2
      rw [hmv] at heq
      have hmj := hIs'.mem j
      have hd := off_unique b₀ _ _ (-l) (l + 4) (by omega) (by unfold sixZ; split_ifs <;> omega)
        (by unfold sixZ; split_ifs <;> omega) (by omega) (by omega) heq
      unfold sixZ at hd; split_ifs at hd <;> omega)
    obtain ⟨D', hD', hIs'⟩ := hin (t1 + alg.robots) (by omega) le_rfl
    obtain ⟨j, hj⟩ := hIs'.cover (l + 1) (by omega) (by omega)
    exact hempty j (by rw [hD' j, hj])

end exec6

#print axioms full_exit
#print axioms six_exit

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRFull
