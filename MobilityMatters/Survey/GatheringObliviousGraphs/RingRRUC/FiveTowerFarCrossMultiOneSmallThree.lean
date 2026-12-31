module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
# Five-ring far crossing, small-tower case MultiOneSmallThree

| Source | Lean name | Status |
|---|---|---|
| Navarra2025Oblivious, Thm III.3, p. 5 | `farCrossSmall_multiOneSmallThree` | PROVED |

Hub task 2164 (one count branch of #1542 / #1436 under #1641, split from #2035).  The start
occupies `0, 1, 3` with `a ≥ 3` robots on `0`, `b ≥ 2` on `1` and exactly two on `3`.

**Construction.**  Distinguish `c₀, c₁` (on `3`), `a₀, a₁` (on `0`) and `b₀` (on `1`); the
other robots of `1` form the block `SB` (`b - 1 ≥ 1` robots) and the other robots of `0` the
block `SA` (`a - 2 ≥ 1` robots).  The adversary fixes, from round `0`, the round-robin order
that sorts the robots by the key `c₀, a₀, SB, c₁, b₀, a₁, SA` (`Tuple.sort`, `cv_place_lt`).
Seen unit by unit (a block as one unit), the run is periodic with period four rounds
(`mot_Q`: the node of each unit after `0, 1, 2, 3` of its activations).  Every activation
sees a three-node view (pair robot or isolated robot, `h1`, `h2`, `h3`) or a four-node view
(far robot `hF2`, `hF3`, or hole neighbour whose orientation shows the staying adjacent view
of `hadj`); the isolated robot's unknown direction is absorbed by its orientation.  A block
moves only onto an already occupied node (`mot_block`), so every robot of a block sees the
same view while the block is being activated (`mot_occ`).  No configuration of the period is
gathered (`mot_spread`).  The finite facts are checked by `decide`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The node of each unit (`c₀, a₀, SB, c₁, b₀, a₁, SA`) after `0, 1, 2, 3` of its
activations (the period is four rounds). -/
def mot_Q : Fin 7 → Fin 4 → ZMod 5 :=
  ![![3, 2, 2, 2], ![0, 0, 0, 1], ![1, 2, 2, 1], ![3, 3, 4, 3], ![1, 2, 1, 1], ![0, 4, 4, 4],
    ![0, 0, 1, 1]]

/-- The configuration of the units when unit `u` is activated in round `rr` (mod 4). -/
def mot_C (rr : Fin 4) (u v : Fin 7) : ZMod 5 :=
  mot_Q v (if v < u then rr + 1 else rr)

/-- For each unit `v : Fin 7`, the indicator of the offsets seen in its view: `mot_view v z` is `1` when the offset `z : ZMod 5` is occupied in that view and `0` otherwise. The occupied offset sets are `{0, 1, 3}` for `v = 0`, `{0, 2, 4}` for `v = 1`, `{0, 2, 3}` for `v = 2`, `{0, 2, 3, 4}` for `v = 3`, `{0, 1, 2, 3}` for `v = 4`, `{0, 1, 3, 4}` for `v = 5`, and `{0, 1, 2, 4}` for `v = 6`. -/
def mot_view : Fin 7 → ZMod 5 → ℕ :=
  ![fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0]

/-- The adjacent view whose move is not known (the other one stays). -/
def mot_other (flip : Bool) : Fin 7 := if flip then 3 else 4

/-- The move prescribed for unit `v : Fin 7`, given whether the isolated unit moves back (`isoBack`). Units `0` and `6` move forward, units `1` and `5` move backward, units `3` and `4` stay, and unit `2` moves backward when `isoBack` is true and forward otherwise. -/
def mot_act (isoBack : Bool) : Fin 7 → Move :=
  ![.fwd, .bwd, if isoBack then .bwd else .fwd, .stay, .stay, .bwd, .fwd]

/-- For the choice of staying adjacent view `flip`, the isolated unit's direction `isoBack`, round phase `rr : Fin 4` and unit `u : Fin 7`, some orientation `o : Bool` and some view index `v : Fin 7` other than `mot_other flip` witness the activation: for every offset `z : ZMod 5`, a unit `l` lies at `mot_C rr u u + sign o * z` exactly when `mot_view v z = 1`, and the next period position `mot_Q u (rr + 1)` equals `mot_C rr u u + sign o * (mot_act isoBack v).delta`. -/
private theorem mot_check (flip isoBack : Bool) (rr : Fin 4) (u : Fin 7) :
    ∃ o : Bool, ∃ v : Fin 7, v ≠ mot_other flip ∧
      (∀ z : ZMod 5, (∃ l : Fin 7, mot_C rr u l = mot_C rr u u + sign o * z) ↔
        mot_view v z = 1) ∧
      mot_Q u (rr + 1) = mot_C rr u u + sign o * (mot_act isoBack v).delta := by
  revert flip isoBack rr u
  decide +kernel

/-- No period configuration is gathered: for every round phase `rr : Fin 4` and activated unit `u : Fin 7`, the configuration `mot_C rr u` places two distinct units `l` and `m` at different nodes, so `mot_C rr u l ≠ mot_C rr u m`. -/
private theorem mot_spread (rr : Fin 4) (u : Fin 7) : ∃ l m : Fin 7, mot_C rr u l ≠ mot_C rr u m := by
  revert rr u
  decide +kernel

/-- A block unit moves only onto an already occupied node. Under the hypothesis `hu : u = 2 ∨ u = 6`, which selects the two block units, some unit `l` already stands at the block's next period position: `mot_C rr u l = mot_Q u (rr + 1)`. -/
private theorem mot_block (rr : Fin 4) (u : Fin 7) (hu : u = 2 ∨ u = 6) :
    ∃ l : Fin 7, mot_C rr u l = mot_Q u (rr + 1) := by
  revert rr u
  decide +kernel

/-- Every value of `mot_view` is `0` or `1`: for all `v : Fin 7` and `z : ZMod 5`, `mot_view v z = 0 ∨ mot_view v z = 1`. -/
private theorem mot_binary : ∀ v z, mot_view v z = 0 ∨ mot_view v z = 1 := by
  decide +kernel

/-- The phase of round `m : ℕ` in the four-round period: `mot_ph m` is `m % 4` as a `Fin 4`. -/
def mot_ph (m : ℕ) : Fin 4 := ⟨m % 4, Nat.mod_lt _ (by decide)⟩

/-- Successor rounds advance the phase by one: `mot_ph (m + 1) = mot_ph m + 1`, with the addition taken cyclically in `Fin 4`. -/
private theorem mot_ph_succ (m : ℕ) : mot_ph (m + 1) = mot_ph m + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  show (m + 1) % 4 = (m % 4 + 1) % 4
  omega

/-- The node of robot `j` before activation `t`: its unit has been activated `t / k` times,
once more if `j` has already been activated in the current round. -/
def mot_pos {k : ℕ} (key : Fin k → Fin 7) (sl : Fin k → ℕ) (t : ℕ) (j : Fin k) : ZMod 5 :=
  mot_Q (key j) (mot_ph (t / k + if sl j < t % k then 1 else 0))

/-- How the activation count of a robot with slot `sj` changes from time `t` to `t + 1`, assuming `hk : 0 < k` and `hsj : sj < k`. The count `t / k + (if sj < t % k then 1 else 0)` counts completed rounds plus the activation already taken in the current round; the count at `t + 1` is the same except that it increases by one exactly when `sj = t % k`, i.e. when that robot is the one activated at time `t`. -/
private theorem mot_tick {k : ℕ} (hk : 0 < k) (t sj : ℕ) (hsj : sj < k) :
    (t + 1) / k + (if sj < (t + 1) % k then 1 else 0) =
      t / k + (if sj < t % k then 1 else 0) + (if sj = t % k then 1 else 0) := by
  have hlt := Nat.mod_lt t hk
  have ht : (t % k + 1) + k * (t / k) = t + 1 := by
    rw [add_right_comm, Nat.mod_add_div]
  rw [← ht, Nat.add_mul_div_left _ _ hk, Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (t % k + 1) k with hs | hs
  · rw [Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs]
    generalize t % k = s at *
    generalize t / k = q at *
    split_ifs <;> omega
  · have he : t % k + 1 = k := by omega
    rw [he, Nat.div_self hk, Nat.mod_self]
    generalize t % k = s at *
    generalize t / k = q at *
    split_ifs <;> omega

/-- Occupancy of a node `x` at time `t` is read off from the period configuration of the robot that is activated at `t`. The hypotheses are: `hsl`, the activation order `sl` respects the unit order `key`; `hinh`, every unit `v : Fin 7` has at least one robot; `hsing`, a unit other than the blocks `2` and `6` has at most one robot; and `hj0`, the robot `j0` is activated at `t`, i.e. `sl j0 = t % k`. Then some robot `l` satisfies `mot_pos key sl t l = x` if and only if some unit `v` satisfies `mot_C (mot_ph (t / k)) (key j0) v = x`. -/
private theorem mot_occ {k : ℕ} (key : Fin k → Fin 7) (sl : Fin k → ℕ)
    (hsl : ∀ i j, (key i).val < (key j).val → sl i < sl j)
    (hinh : ∀ v, ∃ j, key j = v)
    (hsing : ∀ i j, key i = key j → key i ≠ 2 → key i ≠ 6 → i = j)
    (t : ℕ) (j0 : Fin k) (hj0 : sl j0 = t % k) (x : ZMod 5) :
    (∃ l, mot_pos key sl t l = x) ↔ ∃ v, mot_C (mot_ph (t / k)) (key j0) v = x := by
  constructor
  · rintro ⟨l, rfl⟩
    unfold mot_pos
    by_cases hl : sl l < t % k
    · rw [ite_eq_left hl, mot_ph_succ]
      have hle : (key l).val ≤ (key j0).val := by
        by_contra hc
        have := hsl j0 l (by omega)
        omega
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact ⟨key l, by unfold mot_C; rw [ite_eq_left (show key l < key j0 from hlt)]⟩
      · have hkeq : key l = key j0 := Fin.ext heq
        have hu : key j0 = 2 ∨ key j0 = 6 := by
          by_contra hc
          push Not at hc
          have hlj := hsing l j0 hkeq (by rw [hkeq]; exact hc.1) (by rw [hkeq]; exact hc.2)
          rw [hlj] at hl
          omega
        obtain ⟨v, hv⟩ := mot_block (mot_ph (t / k)) (key j0) hu
        exact ⟨v, by rw [hv, hkeq]⟩
    · rw [ite_eq_right hl, add_zero]
      refine ⟨key l, ?_⟩
      unfold mot_C
      rw [ite_eq_right]
      intro hlt
      have := hsl l j0 hlt
      omega
  · rintro ⟨v, rfl⟩
    by_cases hv : v = key j0
    · subst hv
      refine ⟨j0, ?_⟩
      unfold mot_pos mot_C
      rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _), add_zero]
    · obtain ⟨l, rfl⟩ := hinh v
      refine ⟨l, ?_⟩
      unfold mot_pos mot_C
      by_cases hlt : key l < key j0
      · have := hsl l j0 hlt
        rw [ite_eq_left hlt, ite_eq_left (by omega), mot_ph_succ]
      · have h1 : (key l).val ≠ (key j0).val := fun h => hv (Fin.ext h)
        have h2 : ¬ (key l).val < (key j0).val := hlt
        have hgt : (key j0).val < (key l).val := by omega
        have := hsl j0 l hgt
        rw [ite_eq_right hlt, ite_eq_right (by omega), add_zero]

/-- The configuration at time `t` is not gathered. The hypotheses are the same as for `mot_occ`: `hsl` (the activation order respects `key`), `hinh` (every unit has a robot), `hsing` (non-block units have at most one robot), and `hj0 : sl j0 = t % k`, saying `j0` is the robot activated at `t`. The conclusion is `¬ Gathered (mot_pos key sl t)`, from `mot_spread` and the occupancy equivalence `mot_occ`. -/
private theorem mot_notGathered {k : ℕ} (key : Fin k → Fin 7) (sl : Fin k → ℕ)
    (hsl : ∀ i j, (key i).val < (key j).val → sl i < sl j)
    (hinh : ∀ v, ∃ j, key j = v)
    (hsing : ∀ i j, key i = key j → key i ≠ 2 → key i ≠ 6 → i = j)
    (t : ℕ) (j0 : Fin k) (hj0 : sl j0 = t % k) : ¬ Gathered (mot_pos key sl t) := by
  intro hg
  obtain ⟨l, m, hlm⟩ := mot_spread (mot_ph (t / k)) (key j0)
  obtain ⟨l', hl'⟩ := (mot_occ key sl hsl hinh hsing t j0 hj0 _).2 ⟨l, rfl⟩
  obtain ⟨m', hm'⟩ := (mot_occ key sl hsl hinh hsing t j0 hj0 _).2 ⟨m, rfl⟩
  exact hlm (hl'.symm.trans ((hg l' m').trans hm'))

/-- A robot that is not activated at time `t` does not move. Under `hk : 0 < k`, the bound `hslk : ∀ j, sl j < k`, and `hj : sl j ≠ t % k` (robot `j` is not the one activated at `t`), its position is unchanged: `mot_pos key sl (t + 1) j = mot_pos key sl t j`. -/
private theorem mot_idle {k : ℕ} (hk : 0 < k) (key : Fin k → Fin 7) (sl : Fin k → ℕ)
    (hslk : ∀ j, sl j < k) (t : ℕ) (j : Fin k) (hj : sl j ≠ t % k) :
    mot_pos key sl (t + 1) j = mot_pos key sl t j := by
  unfold mot_pos
  rw [mot_tick hk t (sl j) (hslk j), ite_eq_right hj, add_zero]

private theorem mot_active (alg : RingProgram) (flip isoBack : Bool)
    (hmove : ∀ v, v ≠ mot_other flip → alg.move 5 (mot_view v) = mot_act isoBack v)
    (oT : Fin 4 → Fin 7 → Bool) (vT : Fin 4 → Fin 7 → Fin 7)
    (hne : ∀ rr u, vT rr u ≠ mot_other flip)
    (hview : ∀ rr u, ∀ z : ZMod 5, (∃ l : Fin 7, mot_C rr u l = mot_C rr u u + sign (oT rr u) * z) ↔
      mot_view (vT rr u) z = 1)
    (hmv : ∀ rr u, mot_Q u (rr + 1) =
      mot_C rr u u + sign (oT rr u) * (mot_act isoBack (vT rr u)).delta)
    (hk : 0 < alg.robots) (key : Fin alg.robots → Fin 7) (sl : Fin alg.robots → ℕ)
    (hslk : ∀ j, sl j < alg.robots)
    (hsl : ∀ i j, (key i).val < (key j).val → sl i < sl j)
    (hinh : ∀ v, ∃ j, key j = v)
    (hsing : ∀ i j, key i = key j → key i ≠ 2 → key i ≠ 6 → i = j)
    (t : ℕ) (j : Fin alg.robots) (hj : sl j = t % alg.robots) :
    mot_pos key sl (t + 1) j =
      dest .none alg (mot_pos key sl t) (oT (mot_ph (t / alg.robots)) (key j)) j := by
  have hpt : mot_pos key sl t j = mot_C (mot_ph (t / alg.robots)) (key j) (key j) := by
    unfold mot_pos mot_C
    rw [ite_eq_right (by rw [hj]; exact lt_irrefl _), ite_eq_right (lt_irrefl _), add_zero]
  have hnext : mot_pos key sl (t + 1) j = mot_Q (key j) (mot_ph (t / alg.robots) + 1) := by
    unfold mot_pos
    rw [mot_tick hk t (sl j) (hslk j), ite_eq_right (by rw [hj]; exact lt_irrefl _), ite_eq_left hj,
      add_zero, mot_ph_succ]
  have hV : view .none (mot_pos key sl t) (mot_pos key sl t j)
      (oT (mot_ph (t / alg.robots)) (key j)) = mot_view (vT (mot_ph (t / alg.robots)) (key j)) := by
    refine (cv_view_of _ _ _ (fun z => mot_view (vT (mot_ph (t / alg.robots)) (key j)) z = 1)
      (fun z => ?_)).trans ?_
    · rw [mot_occ key sl hsl hinh hsing t j hj, hpt]
      exact hview _ _ z
    · funext z
      rcases mot_binary (vT (mot_ph (t / alg.robots)) (key j)) z with h | h <;> simp [h]
  unfold dest
  rw [hV, hmove _ (hne _ _), hnext, hpt]
  exact hmv _ _

def mot_keyOf {k : ℕ} (s : Fin k → ZMod 5) (c0 a0 c1 b0 a1 : Fin k) (j : Fin k) : Fin 7 :=
  if j = c0 then 0 else if j = a0 then 1 else if j = c1 then 3 else if j = b0 then 4
  else if j = a1 then 5 else if s j = 1 then 2 else 6

private theorem mot_key {k : ℕ} (s : Fin k → ZMod 5)
    (hs : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3)
    (ha2 : ∃ i j, i ≠ j ∧ s i = 0 ∧ s j = 0) (hb1 : ∃ j, s j = 1)
    (hc2 : ∃ i j, i ≠ j ∧ s i = 3 ∧ s j = 3)
    (ha : 3 ≤ count s 0) (hb : 2 ≤ count s 1) (hcs : count s 3 = 2) :
    ∃ key : Fin k → Fin 7, (∀ j, s j = mot_Q (key j) 0) ∧ (∀ v, ∃ j, key j = v) ∧
      (∀ i j, key i = key j → key i ≠ 2 → key i ≠ 6 → i = j) := by
  obtain ⟨a0, a1, ha01, ha0, ha1⟩ := ha2
  obtain ⟨b0, hb0⟩ := hb1
  obtain ⟨c0, c1, hc01, hc0, hc1⟩ := hc2
  have hA : ∃ j, s j = 0 ∧ j ≠ a0 ∧ j ≠ a1 := by
    by_contra hcon
    push Not at hcon
    have hsub : Finset.univ.filter (fun j => s j = 0) ⊆ {a0, a1} := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h0 : j = a0
      · exact Or.inl h0
      · exact Or.inr (hcon j hj.2 h0)
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    unfold count at ha
    omega
  have hB : ∃ j, s j = 1 ∧ j ≠ b0 := by
    by_contra hcon
    push Not at hcon
    have hsub : Finset.univ.filter (fun j => s j = 1) ⊆ {b0} := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_singleton]
      exact hcon j hj.2
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    unfold count at hb
    omega
  have hC : ∀ j, s j = 3 → j = c0 ∨ j = c1 := by
    intro j hj
    by_contra hcon
    push Not at hcon
    have hsub : ({j, c0, c1} : Finset (Fin k)) ⊆ Finset.univ.filter (fun j => s j = 3) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl | rfl
      exacts [⟨Finset.mem_univ _, hj⟩, ⟨Finset.mem_univ _, hc0⟩, ⟨Finset.mem_univ _, hc1⟩]
    have h3 : ({j, c0, c1} : Finset (Fin k)).card = 3 :=
      Finset.card_eq_three.mpr ⟨j, c0, c1, hcon.1, hcon.2, hc01, rfl⟩
    have := Finset.card_le_card hsub
    unfold count at hcs
    omega
  obtain ⟨jA, hjA, hjA0, hjA1⟩ := hA
  obtain ⟨jB, hjB, hjB0⟩ := hB
  have hne : ∀ i j : Fin k, s i ≠ s j → i ≠ j := fun i j h e => h (congrArg s e)
  have n_a0c0 : a0 ≠ c0 := hne _ _ (by rw [ha0, hc0]; decide)
  have n_c1a0 : c1 ≠ a0 := hne _ _ (by rw [hc1, ha0]; decide)
  have n_b0c0 : b0 ≠ c0 := hne _ _ (by rw [hb0, hc0]; decide)
  have n_b0a0 : b0 ≠ a0 := hne _ _ (by rw [hb0, ha0]; decide)
  have n_b0c1 : b0 ≠ c1 := hne _ _ (by rw [hb0, hc1]; decide)
  have n_a1c0 : a1 ≠ c0 := hne _ _ (by rw [ha1, hc0]; decide)
  have n_a1c1 : a1 ≠ c1 := hne _ _ (by rw [ha1, hc1]; decide)
  have n_a1b0 : a1 ≠ b0 := hne _ _ (by rw [ha1, hb0]; decide)
  have n_Bc0 : jB ≠ c0 := hne _ _ (by rw [hjB, hc0]; decide)
  have n_Ba0 : jB ≠ a0 := hne _ _ (by rw [hjB, ha0]; decide)
  have n_Bc1 : jB ≠ c1 := hne _ _ (by rw [hjB, hc1]; decide)
  have n_Ba1 : jB ≠ a1 := hne _ _ (by rw [hjB, ha1]; decide)
  have n_Ac0 : jA ≠ c0 := hne _ _ (by rw [hjA, hc0]; decide)
  have n_Ac1 : jA ≠ c1 := hne _ _ (by rw [hjA, hc1]; decide)
  have n_Ab0 : jA ≠ b0 := hne _ _ (by rw [hjA, hb0]; decide)
  have n_A1 : s jA ≠ 1 := by rw [hjA]; decide
  refine ⟨mot_keyOf s c0 a0 c1 b0 a1, ?_, ?_, ?_⟩
  · intro j
    unfold mot_keyOf
    split_ifs with h1 h2 h3 h4 h5 h6
    · rw [h1, hc0]; rfl
    · rw [h2, ha0]; rfl
    · rw [h3, hc1]; rfl
    · rw [h4, hb0]; rfl
    · rw [h5, ha1]; rfl
    · rw [h6]; rfl
    · rcases hs j with h | h | h
      · rw [h]; rfl
      · exact absurd h h6
      · rcases hC j h with h' | h'
        · exact absurd h' h1
        · exact absurd h' h3
  · have k0 : mot_keyOf s c0 a0 c1 b0 a1 c0 = 0 := by simp [mot_keyOf]
    have k1 : mot_keyOf s c0 a0 c1 b0 a1 a0 = 1 := by simp [mot_keyOf, n_a0c0]
    have k2 : mot_keyOf s c0 a0 c1 b0 a1 jB = 2 := by
      simp [mot_keyOf, n_Bc0, n_Ba0, n_Bc1, hjB0, n_Ba1, hjB]
    have k3 : mot_keyOf s c0 a0 c1 b0 a1 c1 = 3 := by simp [mot_keyOf, hc01.symm, n_c1a0]
    have k4 : mot_keyOf s c0 a0 c1 b0 a1 b0 = 4 := by simp [mot_keyOf, n_b0c0, n_b0a0, n_b0c1]
    have k5 : mot_keyOf s c0 a0 c1 b0 a1 a1 = 5 := by
      simp [mot_keyOf, n_a1c0, ha01.symm, n_a1c1, n_a1b0]
    have k6 : mot_keyOf s c0 a0 c1 b0 a1 jA = 6 := by
      simp [mot_keyOf, n_Ac0, hjA0, n_Ac1, n_Ab0, hjA1, n_A1]
    intro v
    fin_cases v
    exacts [⟨c0, k0⟩, ⟨a0, k1⟩, ⟨jB, k2⟩, ⟨c1, k3⟩, ⟨b0, k4⟩, ⟨a1, k5⟩, ⟨jA, k6⟩]
  · have hback : ∀ x, mot_keyOf s c0 a0 c1 b0 a1 x ≠ 2 → mot_keyOf s c0 a0 c1 b0 a1 x ≠ 6 →
        x = (![c0, a0, jB, c1, b0, a1, jA] : Fin 7 → Fin k) (mot_keyOf s c0 a0 c1 b0 a1 x) := by
      intro x hx2 hx6
      unfold mot_keyOf at hx2 hx6 ⊢
      split_ifs at hx2 hx6 ⊢ with h1 h2 h3 h4 h5 h6
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact absurd rfl hx2
      · exact absurd rfl hx6
    intro i j hij h2 h6
    have e1 := hback i h2 h6
    have e2 := hback j (by rw [← hij]; exact h2) (by rw [← hij]; exact h6)
    exact e1.trans ((congrArg _ hij).trans e2.symm)

theorem farCrossSmall_multiOneSmallThree (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hadj : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay))
    (hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hF3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (ha : 3 ≤ (count (w.start alg.robots) 0))
    (hb : 2 ≤ (count (w.start alg.robots) 1))
    (hcSmall : (count (w.start alg.robots) 3) = 2) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hnSize, start⟩
  change n = 5 at h5
  subst n
  obtain ⟨key, hkey0, hinh, hsing⟩ :=
    mot_key (start alg.robots) hn.1 hn.2.1 hn.2.2.1 hc ha hb hcSmall
  have hkpos : 0 < alg.robots := by
    obtain ⟨j, _⟩ := hn.2.2.1
    exact Fin.pos j
  have hchoice : ∃ flip : Bool, alg.move 5 (mot_view (if flip then 4 else 3)) = .stay := by
    rcases hadj with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨flip, hstay⟩ := hchoice
  have hiso : ∃ isoBack : Bool, alg.move 5 (mot_view 2) =
      (if isoBack then Move.bwd else Move.fwd) := by
    have h : alg.move 5 (mot_view 2) ≠ .stay := h3
    cases e : alg.move 5 (mot_view 2)
    · exact (h e).elim
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  obtain ⟨isoBack, hiso⟩ := hiso
  have hmove (v : Fin 7) (hv : v ≠ mot_other flip) :
      alg.move 5 (mot_view v) = mot_act isoBack v := by
    cases flip <;> fin_cases v
    all_goals first | exact h1 | exact h2 | exact hiso | exact hstay | exact hF2 | exact hF3 |
      exact (hv rfl).elim
  choose oT vT hne hview hmv using mot_check flip isoBack
  obtain ⟨π, hsl⟩ : ∃ π : Equiv.Perm (Fin alg.robots),
      ∀ i j, (key i).val < (key j).val → (π.symm i).val < (π.symm j).val :=
    ⟨_, cv_place_lt (fun j => (key j).val)⟩
  refine ⟨{ pos := mot_pos key (fun j => (π.symm j).val)
            active := cv_sched alg.robots hkpos π
            orient := fun t j => oT (mot_ph (t / alg.robots)) (key j)
            start := ?_
            step_active := ?_
            step_idle := ?_
            sched := by rw [hs, ho]; exact cv_sched_ok alg.robots hkpos π },
    not_gathers_of_forall ?_⟩
  · funext j
    show mot_pos key (fun j => (π.symm j).val) 0 j = start alg.robots j
    unfold mot_pos
    simp only [Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, ite_false, add_zero]
    exact (hkey0 j).symm
  · intro t j hj
    have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hkpos⟩ := Set.mem_singleton_iff.mp hj
    have hsj : (π.symm j).val = t % alg.robots := by rw [hj', Equiv.symm_apply_apply]
    rw [hm]
    exact mot_active alg flip isoBack hmove oT vT hne hview hmv hkpos key _
      (fun j => (π.symm j).isLt) hsl hinh hsing t j hsj
  · intro t j hj
    have hsj : (π.symm j).val ≠ t % alg.robots := by
      intro h
      exact hj ((π.apply_symm_apply j).symm.trans (congrArg π (Fin.ext h)))
    exact mot_idle hkpos key _ (fun j => (π.symm j).isLt) t j hsj
  · intro t
    exact mot_notGathered key _ hsl hinh hsing t (π ⟨t % alg.robots, Nat.mod_lt _ hkpos⟩)
      (congrArg Fin.val (π.symm_apply_apply _))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
