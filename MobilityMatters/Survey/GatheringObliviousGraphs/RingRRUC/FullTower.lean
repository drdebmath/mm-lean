module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Every node occupied with more robots than nodes

Subtask of hub task 268 (row `obligation_lb_Navarra2025Oblivious_ring_rr_0`, per start on
`Models.unsolvableStart_ring_rr`).  [Navarra2025Oblivious] Theorem III.2 iii) (p.4, proof for k = n + 1, extended to k > n + 1).  Stated for every axes with no multiplicity detection and a
sequential round-robin scheduler, so that it serves `ring-rr` and `ring-rr-distinct` alike: for the given
program and start, the adversary has an execution (a round-robin order and orientations) that never gathers.

**The adversary.**  With every node occupied and no multiplicity detection, every robot sees the
all-ones view, in both orientations; let `f` be the program's answer.  The adversary orients every
robot so that a move goes to `+1` (or nothing moves, if `f` is `stay`).  It picks a node `x₀` with two
robots (`k > n`), and the round-robin order: one robot `r₀` of `x₀`, then the robots of `x₀ + 1`,
`x₀ + 2`, …, `x₀ - 1`, then the rest of `x₀` (the robots sorted by the key `key`).  Robot `j` has then
moved `t / k + [rank j < t % k]` times by round `t` (`mv_succ`), and the configuration stays full
(`cover`): every node keeps a robot, so the robots never gather.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The number of activations of the robot of rank `r` before round `t`, under round robin of `k`
robots, steps by one exactly in the round of rank `r`. -/
theorem mv_succ (k t r : ℕ) (hk : 0 < k) (hr : r < k) :
    (t + 1) / k + (if r < (t + 1) % k then 1 else 0) =
      (t / k + if r < t % k then 1 else 0) + if r = t % k then 1 else 0 := by
  obtain ⟨q, i, hi, rfl⟩ : ∃ q i, i < k ∧ t = i + k * q :=
    ⟨t / k, t % k, Nat.mod_lt _ hk, (Nat.mod_add_div t k).symm⟩
  have e1 : (i + k * q) / k = q := by
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hi, zero_add]
  have e2 : (i + k * q) % k = i := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  rw [show i + k * q + 1 = (i + 1) + k * q by ring, Nat.add_mul_div_left _ _ hk,
    Nat.add_mul_mod_self_left, e1, e2]
  rcases Nat.lt_or_ge (i + 1) k with h | h
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · have h' : i + 1 = k := by omega
    rw [h', Nat.div_self hk, Nat.mod_self]
    split_ifs <;> omega

/-- The sorting key of the adversary's order (positions `δ` relative to `x₀`): the robot `r₀`
first, then the robots of `x₀ + 1, …, x₀ - 1` in this order, then the other robots of `x₀`. -/
def key {n k : ℕ} (δ : Fin k → ZMod n) (r₀ : Fin k) (j : Fin k) : ℕ :=
  if j = r₀ then 0 else if δ j = 0 then n else (δ j).val

/-- **The configuration stays full**: if the robots are sorted by `key` (a robot of smaller key has a
smaller rank) and the robots of rank below `i` have moved one step forward, every node is occupied. -/
theorem cover {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (δ : Fin k → ZMod n) (hfull : ∀ y, ∃ j, δ j = y)
    (r₀ b : Fin k) (hrb : r₀ ≠ b) (hr₀ : δ r₀ = 0) (hb : δ b = 0) (ρ : Fin k → ℕ)
    (hmono : ∀ j l, key δ r₀ j < key δ r₀ l → ρ j < ρ l) (i : ℕ) (y : ZMod n) :
    ∃ j, δ j + (if ρ j < i then 1 else 0) = y := by
  have : Fact (1 < n) := ⟨by omega⟩
  by_cases h : ∃ j, δ j = y ∧ ¬ ρ j < i
  · obtain ⟨j, hj, hji⟩ := h
    exact ⟨j, by simp [hj, hji]⟩
  push Not at h
  by_cases hy : y = 0
  · subst hy
    have hm1 : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    obtain ⟨l, hl⟩ := hfull (-1)
    have hl0 : l ≠ r₀ := by
      rintro rfl
      rw [hr₀] at hl
      exact hm1 hl.symm
    have hkey : key δ r₀ l < key δ r₀ b := by
      simp [key, hl0, Ne.symm hrb, hb, hl, hm1, ZMod.val_lt]
    have hlt : ρ l < i := lt_trans (hmono l b hkey) (h b hb)
    exact ⟨l, by simp [hl, hlt]⟩
  · obtain ⟨j, hj⟩ := hfull y
    have hji := h j hj
    have hj0 : j ≠ r₀ := by
      rintro rfl
      rw [hr₀] at hj
      exact hy hj.symm
    have hyv : 0 < y.val := Nat.pos_of_ne_zero (by rwa [Ne, ZMod.val_eq_zero])
    by_cases hy1 : y - 1 = 0
    · have hkey : key δ r₀ r₀ < key δ r₀ j := by
        simp [key, hj0, hj, hy, hyv]
      have hlt : ρ r₀ < i := lt_trans (hmono r₀ j hkey) hji
      refine ⟨r₀, ?_⟩
      simp only [hlt, ↓reduceIte, hr₀, zero_add]
      exact (sub_eq_zero.mp hy1).symm
    · obtain ⟨l, hl⟩ := hfull (y - 1)
      have hl0 : l ≠ r₀ := by
        rintro rfl
        rw [hr₀] at hl
        exact hy1 hl.symm
      have hval : (y - 1).val = y.val - 1 := by
        have hy' : y - 1 = ((y.val - 1 : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_zmod_val]
        rw [hy', ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt y; omega)]
      have hkey : key δ r₀ l < key δ r₀ j := by
        simp only [key, hl0, hj0, hl, hj, hy1, hy, hval, ↓reduceIte]
        omega
      have hlt : ρ l < i := lt_trans (hmono l j hkey) hji
      exact ⟨l, by simp only [hlt, ↓reduceIte, hl, sub_add_cancel]⟩

/-- **Every node occupied with more robots than nodes** ([Navarra2025Oblivious] Theorem III.2 iii) (p.4, proof for k = n + 1, extended to k > n + 1)). -/
theorem fullTower_never (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (hlt : w.n < alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : Models.everyNodeOccupied (w.start alg.robots)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  -- `hng` is implied: a full configuration of `n ≥ 3` nodes is never gathered (`hnot` below)
  have _ := hng
  have h3 := w.three_le
  have : NeZero w.n := ⟨by omega⟩
  have : Fact (1 < w.n) := ⟨by omega⟩
  have hk : 0 < alg.robots := by omega
  let s := w.start alg.robots
  -- two robots share a node `x₀ = s r₀`
  obtain ⟨r₀, b, hrb, hsrb⟩ := Fintype.exists_ne_map_eq_of_card_lt s
    (by rw [ZMod.card, Fintype.card_fin]; exact hlt)
  let δ : Fin alg.robots → ZMod w.n := fun j => s j - s r₀
  let κ : Fin alg.robots → ℕ := key δ r₀
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin alg.robots), Monotone (κ ∘ π) :=
    ⟨_, Tuple.monotone_sort κ⟩
  let ρ : Fin alg.robots → ℕ := fun j => (π.symm j).val
  have hmono : ∀ j l, κ j < κ l → ρ j < ρ l := by
    intro j l h
    by_contra hc'
    push Not at hc'
    have := hπ (show π.symm l ≤ π.symm j from Fin.le_def.mpr hc')
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    omega
  -- the orientation: a move goes to `+1`
  obtain ⟨o, hd⟩ : ∃ o : Bool, sign o * (alg.move w.n (fun _ => 1)).delta = (0 : ZMod w.n) ∨
      sign o * (alg.move w.n (fun _ => 1)).delta = (1 : ZMod w.n) := by
    cases alg.move w.n (fun _ => 1) with
    | stay => exact ⟨true, Or.inl (by simp [sign, Move.delta])⟩
    | fwd => exact ⟨true, Or.inr (by simp [sign, Move.delta])⟩
    | bwd => exact ⟨false, Or.inr (by simp [sign, Move.delta])⟩
  set d : ZMod w.n := sign o * (alg.move w.n (fun _ => 1)).delta with hdd
  let mv : ℕ → Fin alg.robots → ℕ := fun t j => t / alg.robots + if ρ j < t % alg.robots then 1 else 0
  let P : ℕ → Fin alg.robots → ZMod w.n := fun t j => s j + (mv t j : ZMod w.n) * d
  have hfull : ∀ t x, ∃ j, P t j = x := by
    intro t x
    rcases hd with hd | hd
    · obtain ⟨j, hj⟩ := hc x
      exact ⟨j, by simp only [P, hd, mul_zero, add_zero]; exact hj⟩
    · obtain ⟨j, hj⟩ := cover h3 δ (fun y => by
          obtain ⟨j, hj⟩ := hc (y + s r₀)
          exact ⟨j, by show w.start alg.robots j - s r₀ = y; rw [hj]; ring⟩)
        r₀ b hrb (by simp [δ]) (by simp only [δ]; rw [hsrb, sub_self]) ρ hmono
        (t % alg.robots) (x - s r₀ - ((t / alg.robots : ℕ) : ZMod w.n))
      refine ⟨j, ?_⟩
      simp only [δ] at hj
      simp only [P, mv, hd, mul_one]
      split_ifs at hj ⊢ <;> push_cast <;> linear_combination hj
  have hnot : ∀ t, ¬ Gathered (P t) := by
    intro t hg
    obtain ⟨j0, h0⟩ := hfull t 0
    obtain ⟨j1, h1⟩ := hfull t 1
    have := hg j0 j1
    rw [h0, h1] at this
    exact zero_ne_one this
  have hview : ∀ t j (o' : Bool),
      view Common.Multiplicity.none (P t) (P t j) o' = fun _ => 1 := by
    intro t j o'
    funext z
    simp only [view, cap]
    obtain ⟨l, hl⟩ := hfull t (P t j + sign o' * z)
    have : 0 < count (P t) (P t j + sign o' * z) :=
      Finset.card_pos.mpr ⟨l, by simp [hl]⟩
    omega
  let σ : MobilityMatters.Schedule.RoundSchedule (Fin alg.robots) := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩}
  have hmem : ∀ t j, j ∈ σ t ↔ ρ j = t % alg.robots := by
    intro t j
    simp only [σ, Set.mem_singleton_iff, ρ]
    constructor
    · rintro rfl
      simp
    · intro h
      rw [← Equiv.apply_symm_apply π j]
      congr 1
      exact Fin.ext h
  have hmv : ∀ t j, mv (t + 1) j = mv t j + if ρ j = t % alg.robots then 1 else 0 := by
    intro t j
    exact mv_succ alg.robots t (ρ j) hk (π.symm j).isLt
  refine ⟨Execution.mk P σ (fun _ _ => o) ?_ ?_ ?_ ?_, ?_⟩
  · funext j
    simp [P, mv, s]
  · intro t j hj
    rw [hmem] at hj
    simp only [dest, hm, hview]
    show P (t + 1) j = P t j + d
    simp only [P]
    rw [hmv]
    simp only [hj, ↓reduceIte]
    push_cast
    ring
  · intro t j hj
    rw [hmem] at hj
    simp only [P]
    rw [hmv]
    simp only [hj, ↓reduceIte, add_zero]
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, ⟨π, fun t j htj => ?_⟩⟩
    · intro a t
      obtain ⟨t', ht', h'⟩ := rrSchedule_fair alg.robots hk (π.symm a) t
      refine ⟨t', ht', ?_⟩
      rw [hmem]
      simp only [rrSchedule, Set.mem_singleton_iff] at h'
      simp only [ρ, h']
    · have : (⟨t % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = j := Fin.ext htj
      simp only [σ, this]
  · exact not_gathers_of_forall hnot

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
