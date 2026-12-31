module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRIsland

@[expose] public section

/-!
# GATHERRING on rings under round robin, part 3b: one small hole (task T2, `n ≥ 7`) (12 Nov 2026)

[Navarra2025Oblivious] task T2 with a hole: the robots occupy one island `[l, r]` and the hole has
`1` to `4` nodes.  Move `m2` (for `n ≠ 6`): a robot with both neighbours occupied steps toward the
hole along the shorter way (either way when both are equally long); the ends stay
(`dirOK`, `HoleRule`).

* While no node empties, the occupied nodes stay exactly `[l, r]` (`t2_step`).
* Nobody steps onto the middle node `⌊(l + r)/2⌋`: its neighbours step away from it, toward their
  nearer end (`land_ne_mid`).  So within `k` rounds the middle node empties
  (`RingRRContract.empties`) — unless a node emptied before.
* The first node to empty leaves a hole of size `1` inside the island: with the old hole of at
  least two nodes that is the shape of task T4 (`RingRRContract.Inv`); with the old hole of one
  node it is two holes of size `1` (`TwoOnes`, task T1, case (ii)) (`t2_exit`).

The 6-ring with a hole of one node (the source's special case of move `m2`) and the ring with no
hole are not covered here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRSplit

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRGather
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRContract
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRIsland

/-! ## 1. The move, and the shapes -/

/-- **Move `m2`**, on offsets: the ends stay; an inner robot steps toward its nearer end, either
way at the middle. -/
def dirOK (l r d δ : ℤ) : Prop :=
  ((d = l ∨ d = r) ∧ δ = 0) ∨
    (l < d ∧ d < r ∧ (2 * d < l + r → δ = -1) ∧ (l + r < 2 * d → δ = 1) ∧ (δ = 1 ∨ δ = -1))

/-- **The rule answers as GATHERRING at the configurations of task T2 with a hole**, `n ≥ 7`, or
`n = 6` with a hole of at least two nodes (the 6-ring with a hole of one node is the source's
special case, `RingRRFull.Hole6Rule`), with an island of at least four nodes (an island of three
is task T6 for the source). -/
def HoleRule {n : ℕ} (mv : (ZMod n → ℕ) → Move) : Prop :=
  6 ≤ n → ∀ (k : ℕ) (c : Fin k → ZMod n) (b₀ : ZMod n) (D : Fin k → ℤ) (l r : ℤ),
    (∀ j, c j = b₀ + (D j : ZMod n)) → IslI D l r → l + 3 ≤ r → r - l + 2 ≤ (n : ℤ) →
    (n : ℤ) ≤ r - l + 5 → (7 ≤ n ∨ r - l + 3 ≤ (n : ℤ)) →
    ∀ j o, ∃ δ, dirOK l r (D j) δ ∧
      c j + sign o * (mv (view .none c (c j) o)).delta = b₀ + ((D j + δ : ℤ) : ZMod n)

/-- Two holes of one node each: the island `[l, r]` without its inner node `d`, and the hole of
the node outside (`r − l + 2 = n`). -/
def TwoOnes {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ (b₀ : ZMod n) (D : Fin k → ℤ) (l r d : ℤ), (∀ j, c j = b₀ + (D j : ZMod n)) ∧
    l < d ∧ d < r ∧ r - l + 2 = (n : ℤ) ∧ (∀ j, l ≤ D j ∧ D j ≤ r ∧ D j ≠ d) ∧
    ∀ x, l ≤ x → x ≤ r → x ≠ d → ∃ j, D j = x

/-- Task T2 is over. -/
def T2Exit {n k : ℕ} (c : Fin k → ZMod n) : Prop := (∃ g a b, Inv c g a b) ∨ TwoOnes c

/-- **Nobody lands on the middle node.** -/
theorem land_ne_mid (l r d δ : ℤ) (h : dirOK l r d δ) (hd : l ≤ d ∧ d ≤ r) (hlr : l + 2 ≤ r) :
    d + δ ≠ (l + r) / 2 := by
  unfold dirOK at h
  rcases h with ⟨h1 | h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> omega

theorem dirOK_range (l r d δ : ℤ) (hlr : l ≤ r) (h : dirOK l r d δ) : l ≤ d + δ ∧ d + δ ≤ r := by
  unfold dirOK at h; omega

/-! ## 2. One round -/

section exec

variable {axes : GatherAxes} {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg)
  (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active)
  (hH : HoleRule (alg.move w.n)) (h7 : 6 ≤ w.n)

include hm hH h7 in
/-- **One round of task T2**: task T2 ends, or the occupied nodes are still exactly `[l, r]`;
the activated robot lands within `[l, r]`, never on the middle node. -/
theorem t2_step (t : ℕ) (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (l r : ℤ)
    (hD : ∀ j, e.pos t j = b₀ + (D j : ZMod w.n)) (hIs : IslI D l r) (h3 : l + 3 ≤ r)
    (h2 : r - l + 2 ≤ (w.n : ℤ))
    (h5 : (w.n : ℤ) ≤ r - l + 5) (hsp : 7 ≤ w.n ∨ r - l + 3 ≤ (w.n : ℤ)) (j : Fin alg.robots)
    (hj : e.active t = {j}) :
    (T2Exit (e.pos (t + 1)) ∨ ∃ D', (∀ i, e.pos (t + 1) i = b₀ + (D' i : ZMod w.n)) ∧ IslI D' l r)
      ∧ ∃ δ, dirOK l r (D j) δ ∧ e.pos (t + 1) j = b₀ + ((D j + δ : ℤ) : ZMod w.n) := by
  obtain ⟨δ, hδ, hmv⟩ := hH h7 _ (e.pos t) b₀ D l r hD hIs h3 h2 h5 hsp j (e.orient t j)
  have hmove : e.pos (t + 1) j = b₀ + ((D j + δ : ℤ) : ZMod w.n) := by
    have := e.step_active t j (by rw [hj]; rfl)
    unfold dest at this; rw [hm] at this; rw [this, hmv]
  refine ⟨?_, δ, hδ, hmove⟩
  have hidle : ∀ i, i ≠ j → e.pos (t + 1) i = e.pos t i := fun i hi =>
    e.step_idle t i (by rw [hj]; exact hi)
  have hnew : ∀ i, e.pos (t + 1) i = b₀ + (Function.update D j (D j + δ) i : ZMod w.n) := by
    intro i
    by_cases hi : i = j
    · subst hi; rw [hmove]; simp
    · rw [hidle i hi, Function.update_of_ne hi]; exact hD i
  have hrange := dirOK_range l r (D j) δ (by have := hIs.mem j; omega) hδ
  have hmj := hIs.mem j
  by_cases hstay : δ = 0
  · right
    refine ⟨Function.update D j (D j + δ), hnew, fun i => ?_, fun d h1 h2' => ?_⟩
    · by_cases hi : i = j
      · subst hi; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hi]; exact hIs.mem i
    · obtain ⟨i, hi⟩ := hIs.cover d h1 h2'
      by_cases hij : i = j
      · subst hij; exact ⟨i, by simp [hstay, hi]⟩
      · exact ⟨i, by simp only [Function.update_of_ne hij]; exact hi⟩
  · have hinner : l < D j ∧ D j < r := by unfold dirOK at hδ; omega
    by_cases hother : ∃ i, i ≠ j ∧ D i = D j
    · right
      obtain ⟨i₀, hi₀, hd₀⟩ := hother
      refine ⟨Function.update D j (D j + δ), hnew, fun i => ?_, fun d h1 h2' => ?_⟩
      · by_cases hi : i = j
        · subst hi; simp only [Function.update_self]; omega
        · simp only [Function.update_of_ne hi]; exact hIs.mem i
      · by_cases hdj : d = D j
        · exact ⟨i₀, by simp only [Function.update_of_ne hi₀]; omega⟩
        · obtain ⟨i, hi⟩ := hIs.cover d h1 h2'
          have hij : i ≠ j := fun hij => hdj (by rw [← hi, hij])
          exact ⟨i, by simp only [Function.update_of_ne hij]; exact hi⟩
    · push Not at hother
      left
      by_cases hbig : r - l + 3 ≤ (w.n : ℤ)
      · -- the shape of task T4 around the emptied node
        left
        refine ⟨b₀ + ((D j : ℤ) : ZMod w.n), D j - l, r - D j,
          fun i => Function.update D j (D j + δ) i - D j, fun i => ?_, ⟨by omega, by omega,
          fun i => ?_, fun d hd => ?_⟩, by omega⟩
        · rw [hnew i]; push_cast; ring
        · unfold InShape
          by_cases hi : i = j
          · subst hi; simp only [Function.update_self]; omega
          · simp only [Function.update_of_ne hi]
            have := hIs.mem i; have := hother i hi; omega
        · unfold InShape at hd
          by_cases hd' : d = δ
          · exact ⟨j, by simp only [Function.update_self]; omega⟩
          · obtain ⟨i, hi⟩ := hIs.cover (D j + d) (by omega) (by omega)
            have hij : i ≠ j := fun hij => by rw [hij] at hi; omega
            exact ⟨i, by simp only [Function.update_of_ne hij]; omega⟩
      · -- two holes of one node
        right
        refine ⟨b₀, Function.update D j (D j + δ), l, r, D j, hnew, hinner.1, hinner.2, by omega,
          fun i => ?_, fun x h1 h2' hx => ?_⟩
        · by_cases hi : i = j
          · subst hi; simp only [Function.update_self]
            unfold dirOK at hδ; omega
          · simp only [Function.update_of_ne hi]
            have := hIs.mem i; have := hother i hi; omega
        · by_cases hxj : x = D j + δ
          · exact ⟨j, by simp [hxj]⟩
          · obtain ⟨i, hi⟩ := hIs.cover x h1 h2'
            have hij : i ≠ j := fun hij => hx (by rw [← hi, hij])
            exact ⟨i, by simp only [Function.update_of_ne hij]; exact hi⟩

include hm hRR hH h7 in
/-- **Task T2 ends within `k` rounds** (`n ≥ 7`, a hole of one to four nodes): in the shape of
task T4, or with two holes of one node. -/
theorem t2_exit (t1 : ℕ) (b₀ : ZMod w.n) (D : Fin alg.robots → ℤ) (l r : ℤ)
    (hD : ∀ j, e.pos t1 j = b₀ + (D j : ZMod w.n)) (hIs : IslI D l r) (h3 : l + 3 ≤ r)
    (h2 : r - l + 2 ≤ (w.n : ℤ)) (h5 : (w.n : ℤ) ≤ r - l + 5)
    (hsp : 7 ≤ w.n ∨ r - l + 3 ≤ (w.n : ℤ)) :
    ∃ t, t1 ≤ t ∧ t ≤ t1 + alg.robots ∧ T2Exit (e.pos t) := by
  obtain ⟨π, hπ⟩ := hRR
  have hlr : l + 2 ≤ r := by omega
  obtain ⟨j0, -⟩ := hIs.cover l le_rfl (by omega)
  have hk : 0 < alg.robots := Fin.pos j0
  have hact : ∀ t, e.active t = {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩} := fun t => hπ t _ rfl
  let Q : ℕ → Prop := fun t => (∃ t', t1 ≤ t' ∧ t' ≤ t ∧ T2Exit (e.pos t')) ∨
    ∃ D', (∀ i, e.pos t i = b₀ + (D' i : ZMod w.n)) ∧ IslI D' l r
  have hQ : ∀ t, t1 ≤ t → Q t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inr ⟨D, hD, hIs⟩
    | succ t ht ih =>
      rcases ih with ⟨t', a1, a2, a3⟩ | ⟨D', hD', hIs'⟩
      · exact Or.inl ⟨t', a1, by omega, a3⟩
      · rcases ( t2_step e hm hH h7 t b₀ D' l r hD' hIs' h3 h2 h5 hsp _ (hact t)).1 with hx | hx
        · exact Or.inl ⟨t + 1, by omega, le_rfl, hx⟩
        · exact Or.inr hx
  by_cases hdone : ∃ t', t1 ≤ t' ∧ t' ≤ t1 + alg.robots ∧ T2Exit (e.pos t')
  · exact hdone
  · exfalso
    push Not at hdone
    have hin : ∀ t, t1 ≤ t → t ≤ t1 + alg.robots →
        ∃ D', (∀ i, e.pos t i = b₀ + (D' i : ZMod w.n)) ∧ IslI D' l r := fun t a1 a2 => by
      rcases hQ t a1 with ⟨t', b1, b2, b3⟩ | h
      · exact absurd b3 (hdone t' b1 (by omega))
      · exact h
    have hempty := empties e ⟨π, hπ⟩ hk t1 (b₀ + (((l + r) / 2 : ℤ) : ZMod w.n)) (by
      intro t a1 a2 j hj heq
      obtain ⟨D', hD', hIs'⟩ := hin t a1 (by omega)
      have hj' : e.active t = {j} := by
        rw [hact t] at hj ⊢; rw [Set.mem_singleton_iff] at hj; rw [hj]
      obtain ⟨δ, hδ, hmv⟩ := ( t2_step e hm hH h7 t b₀ D' l r hD' hIs' h3 h2 h5 hsp j hj').2
      rw [hmv] at heq
      have hr := dirOK_range l r (D' j) δ (by omega) hδ
      exact land_ne_mid l r (D' j) δ hδ (hIs'.mem j) hlr
        (off_unique b₀ _ _ (-l) r (by omega) (by omega) hr.2 (by omega) (by omega) heq))
    obtain ⟨D', hD', hIs'⟩ := hin (t1 + alg.robots) (by omega) le_rfl
    obtain ⟨j, hj⟩ := hIs'.cover ((l + r) / 2) (by omega) (by omega)
    exact hempty j (by rw [hD' j, hj])

end exec

#print axioms t2_exit

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRSplit
