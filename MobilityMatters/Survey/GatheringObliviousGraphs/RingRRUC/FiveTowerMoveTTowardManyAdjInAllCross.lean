module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FacIdx
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FacView

@[expose] public section

/-!
# The 5-ring tower start, pair robots only toward, two or more robots on 3, hole-neighbours always move and can step in: case AllCross

Piece of hub task 1539 (`RingRRUC.fiveTower_moveT_towardManyAdjIn`, via 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Pair robots only move toward the partner (`move V1 = fwd`, `move V2 = bwd`); the robot on `3` (`V3 = {0,2,3}`) moves.  Four-node views: `M1 = {0,2,3,4}` / `M4 = {0,1,2,3}` (robot next to the hole; here never stay, and `M1 = fwd` or `M4 = bwd`, so the adversary can make it step INTO the hole), `M2 = {0,1,3,4}` / `M3 = {0,1,2,4}` (robot two steps from the hole: `M2`/`fwd`, `M3`/`bwd` step toward the hole, `M2`/`bwd`, `M3`/`fwd` cross).  Full view `F = {0,1,2,3,4}` (symmetric: the adversary picks the side of a move).

Case of this file: every robot moves in every configuration with four or five occupied nodes; far robots (two steps from the hole) always CROSS to the other far node (`M2 = bwd`, `M3 = fwd`), hole-neighbours can be sent into the hole, robots in the full configuration to either side.  A far robot alone on its node empties it (three occupied nodes: unknown three-node views), and with five robots the full configuration has only singletons.  HARD (unbounded team): split further by the views reached, with an explicit adversary per case.  Check small teams first (`ownscratch/lane1/search.py`, `ownscratch/lane3/s1403/tree2.py`).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjInAllCross` | PROVED |

Proof (hub task 2031): one adversary for every team, a rotating run in which every robot
steps once by `+1` per round (found by an exhaustive search over the round-robin orders of
five robots plus three groups of extra robots, `ownscratch/lane2/s2031/search.py`).  Groups:
`0` the robots on `0` but one (`A2`); `1` one robot `C1` on `3`; `2` one robot `B1` on `1`;
`3` the other robots on `1` and on `3` except `C2`; `4` one robot `C2` on `3`; `5` the robot
`A2`.  The round-robin order lists the groups in this order (`Tuple.sort`).  In round `r`
(offset `x = r`) the start shape is groups `0`, `5` on `x`, groups `2`, `3` (part) on `x + 1`,
groups `1`, `3` (part), `4` on `x + 3`:
group `0` sees `V1` and steps to `x + 1`; `C1` sees `V3` and is sent to `x + 4` (hole `x + 2`);
`B1` is next to the hole and is sent into it (`M1 = fwd` or `M4 = bwd`): all five nodes are
occupied; group `3` and `C2` see the full view and are sent by `+1`; `C2` empties `x + 3`
(hole `x + 3`); `A2` is far from the hole and crosses (`M3 = fwd`) to `x + 1`, emptying `x`.
The configuration is the start shape rotated by `+1`, and `A2`, `C2` are never on one node.
Used: `h1`, `h3`, `hin`, `hF`, `hf3` (`h2`, `hb2`, `hA1`, `hA4`, `hn`'s extra facts only fix the case).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## The run: every robot steps once by `+1` per round -/

/-- The number of moves made by robot `j` before round `t`, under the order `π`. -/
def facM (k : ℕ) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) : ℕ :=
  t / k + if (π.symm j).val < t % k then 1 else 0

/-- The positions of the run. -/
def facPos {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    ZMod n :=
  s j + (facM k π t j : ZMod n)

/-- The position relative to the round offset, by start node and done flag. -/
def facE (sj : ZMod 5) (δ : Bool) : ZMod 5 := if δ then sj + 1 else sj

/-- The orientation given to a robot of group `gj`. -/
def facO (bV bI bF : Bool) (gj : ℕ) : Bool :=
  if gj = 1 then bV else if gj = 2 then bI else if gj = 3 ∨ gj = 4 then bF else true

/-- With `hk : 0 < k`, one round-robin step increases the move count `facM k π t j` by `1` exactly when `j` is the robot activated at round `t`, namely `π ⟨t % k, Nat.mod_lt _ hk⟩`; for every other robot `j` the count is unchanged. -/
theorem facM_succ {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    facM k π (t + 1) j = facM k π t j + if j = π ⟨t % k, Nat.mod_lt _ hk⟩ then 1 else 0 := by
  have hiff : j = π ⟨t % k, Nat.mod_lt _ hk⟩ ↔ (π.symm j).val = t % k := by
    rw [← Equiv.symm_apply_eq, Fin.ext_iff]
  rw [if_congr hiff rfl rfl]
  unfold facM
  have hj := (π.symm j).isLt
  generalize (π.symm j).val = v at hj ⊢
  obtain ⟨i, r, hi, rfl⟩ : ∃ i r, i < k ∧ t = i + k * r :=
    ⟨t % k, t / k, Nat.mod_lt _ hk, (Nat.mod_add_div t k).symm⟩
  have e0 : (i + k * r) / k = r := by
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hi, zero_add]
  have e1 : (i + k * r) % k = i := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  rw [e0, e1]
  by_cases h : i + 1 < k
  · have e2 : (i + k * r + 1) / k = r := by
      rw [show i + k * r + 1 = (i + 1) + k * r by ring, Nat.add_mul_div_left _ _ hk,
        Nat.div_eq_of_lt h, zero_add]
    have e3 : (i + k * r + 1) % k = i + 1 := by
      rw [show i + k * r + 1 = (i + 1) + k * r by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h]
    rw [e2, e3]
    split_ifs <;> omega
  · have hk' : i + 1 = k := by omega
    have e4 : i + k * r + 1 = 0 + k * (r + 1) := by rw [← hk']; ring
    have e2 : (i + k * r + 1) / k = r + 1 := by
      rw [e4, Nat.add_mul_div_left _ _ hk, Nat.zero_div, zero_add]
    have e3 : (i + k * r + 1) % k = 0 := by rw [e4, Nat.add_mul_mod_self_left, Nat.zero_mod]
    rw [e2, e3]
    split_ifs <;> omega

/-- Before any round, the run position `facPos s π 0` is the start position `s`: no robot has moved at round `0`. -/
theorem facPos_zero {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) :
    facPos s π 0 = s := by
  funext j
  simp [facPos, facM]

/-- With `hk : 0 < k` and `hj` saying `j` is not the robot activated at round `t`, the idle robot `j` stays put from round `t` to round `t + 1`: `facPos s π (t + 1) j = facPos s π t j`. -/
theorem facPos_idle {n k : ℕ} (hk : 0 < k) (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) (hj : j ≠ π ⟨t % k, Nat.mod_lt _ hk⟩) :
    facPos s π (t + 1) j = facPos s π t j := by
  unfold facPos
  rw [facM_succ hk, if_neg hj, add_zero]

/-- With `hk : 0 < k`, the robot activated at round `t`, namely `π ⟨t % k, Nat.mod_lt _ hk⟩`, steps by `+1` in `ZMod n` from round `t` to round `t + 1`. -/
theorem facPos_act {n k : ℕ} (hk : 0 < k) (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k))
    (t : ℕ) : facPos s π (t + 1) (π ⟨t % k, Nat.mod_lt _ hk⟩) =
      facPos s π t (π ⟨t % k, Nat.mod_lt _ hk⟩) + 1 := by
  unfold facPos
  rw [facM_succ hk, if_pos rfl]
  push_cast
  ring

/-- If the group function `g` is monotone along the order `π` (`hmono : Monotone (g ∘ π)`), then a smaller group than the activated robot's group implies its `π`-rank `(π.symm j).val` has already passed `t % k`, and a larger group implies it has not: the two implications compare `g j` with `g (π ⟨t % k, Nat.mod_lt _ hk⟩)` against whether `j` has already been activated in this round. -/
theorem fac_idx {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (g : Fin k → ℕ)
    (hmono : Monotone (g ∘ π)) (t : ℕ) (j : Fin k) :
    (g j < g (π ⟨t % k, Nat.mod_lt _ hk⟩) → (π.symm j).val < t % k) ∧
    (g (π ⟨t % k, Nat.mod_lt _ hk⟩) < g j → ¬ (π.symm j).val < t % k) :=
  Shared.perm_idx_cmp hk π g hmono t j

/-- The position `facPos s π t j` is the whole-round offset `(t / k : ZMod 5)` plus the within-round displacement `facE (s j) (decide ((π.symm j).val < t % k))`: the robot has stepped by `+1` from its start `s j` exactly when its `π`-rank is below `t % k`, and not otherwise. -/
theorem fac_rel {k : ℕ} (s : Fin k → ZMod 5) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    facPos s π t j = ((t / k : ℕ) : ZMod 5) + facE (s j) (decide ((π.symm j).val < t % k)) := by
  unfold facPos facM facE
  by_cases h : (π.symm j).val < t % k
  · rw [if_pos h, decide_eq_true h, if_pos rfl]
    push_cast
    ring
  · rw [if_neg h, decide_eq_false h, if_neg (by decide)]
    push_cast
    ring

/-- If every robot of `c` lies on `x + A` (`hall`) and every offset `e ∈ A` is occupied by some robot (`hex`), then the view from `x + d` in orientation `o` reports `1` exactly at offsets `z` with `d + sign o * z ∈ A`, and `0` elsewhere; the view depends on the configuration only through the occupied offset set `A`. -/
theorem fac_view {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) (A : Finset (ZMod 5))
    (hall : ∀ j, ∃ e ∈ A, c j = x + e) (hex : ∀ e ∈ A, ∃ j, c j = x + e) (d : ZMod 5)
    (o : Bool) : view .none c (x + d) o = fun z => if d + sign o * z ∈ A then 1 else 0 := by
  exact Shared.view_none_zmod5 c x A hall hex d o

/-- One activation: the robot at `x + d` is sent by `+1` when its move, read in the frame `o`
of the configuration `x + A`, is `m` with `d + sign o * m.delta = d + 1`. -/
theorem fac_dest (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (x d : ZMod 5)
    (A : Finset (ZMod 5)) (a : Fin alg.robots) (o : Bool)
    (hall : ∀ j, ∃ e ∈ A, c j = x + e) (hex : ∀ e ∈ A, ∃ j, c j = x + e) (ha : c a = x + d)
    (P : ZMod 5 → Prop) [DecidablePred P] (m : Move) (hP : ∀ z, (d + sign o * z ∈ A) ↔ P z)
    (hm : alg.move 5 (fun z => if P z then 1 else 0) = m) (hd : d + sign o * m.delta = d + 1) :
    c a + 1 = dest .none alg c o a := by
  show c a + 1 = c a + sign o * (alg.move 5 (view .none c (c a) o)).delta
  rw [ha, fac_view c x A hall hex d o,
    show (fun z => if d + sign o * z ∈ A then 1 else 0) = (fun z => if P z then (1 : ℕ) else 0)
      from funext fun z => if_congr (hP z) rfl rfl, hm]
  linear_combination (-1 : ZMod 5) * hd

/-- For a group `gj < 6` whose start `sj` matches the table case in the hypothesis (group `0` at `0`, `1` at `3`, `2` at `1`, `3` at `1` or `3`, `4` at `3`, `5` at `0`), with `δ = false` whenever `0 < gj`, the displaced start `facE sj δ` lies in `{0, 1, 3}`: only group `0` may have stepped, and its step from `0` lands on `1`. -/
theorem fac_tab0 : ∀ gj, gj < 6 → ∀ (sj : ZMod 5) (δ : Bool),
    ((gj = 0 ∧ sj = 0) ∨ (gj = 1 ∧ sj = 3) ∨ (gj = 2 ∧ sj = 1) ∨ (gj = 3 ∧ (sj = 1 ∨ sj = 3)) ∨
      (gj = 4 ∧ sj = 3) ∨ (gj = 5 ∧ sj = 0)) →
    (0 < gj → δ = false) → facE sj δ ∈ ({0, 1, 3} : Finset (ZMod 5)) := by
  intro gj _ sj δ hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    revert δ <;> decide

/-- For a group `gj < 6` whose start `sj` matches the table case in the hypothesis, with `δ = true` exactly for `gj < 1` (group `0` has stepped) and `δ = false` for `1 ≤ gj`, the displaced start `facE sj δ` lies in `{0, 1, 3}`: the step of group `0` from `0` to `1` does not leave the three start nodes. -/
theorem fac_tab1 : ∀ gj, gj < 6 → ∀ (sj : ZMod 5) (δ : Bool),
    ((gj = 0 ∧ sj = 0) ∨ (gj = 1 ∧ sj = 3) ∨ (gj = 2 ∧ sj = 1) ∨ (gj = 3 ∧ (sj = 1 ∨ sj = 3)) ∨
      (gj = 4 ∧ sj = 3) ∨ (gj = 5 ∧ sj = 0)) →
    (gj < 1 → δ = true) → (1 ≤ gj → δ = false) →
    facE sj δ ∈ ({0, 1, 3} : Finset (ZMod 5)) := by
  intro gj _ sj δ hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    revert δ <;> decide

/-- For a group `gj < 6` whose start `sj` matches the table case in the hypothesis, with `δ = true` exactly for `gj < 2` (groups `0` and `1` have stepped) and `δ = false` for `2 ≤ gj`, the displaced start `facE sj δ` lies in `{0, 1, 3, 4}`: group `0` steps `0 → 1` and group `1` steps `3 → 4`, the other groups stay on their start nodes. -/
theorem fac_tab2 : ∀ gj, gj < 6 → ∀ (sj : ZMod 5) (δ : Bool),
    ((gj = 0 ∧ sj = 0) ∨ (gj = 1 ∧ sj = 3) ∨ (gj = 2 ∧ sj = 1) ∨ (gj = 3 ∧ (sj = 1 ∨ sj = 3)) ∨
      (gj = 4 ∧ sj = 3) ∨ (gj = 5 ∧ sj = 0)) →
    (gj < 2 → δ = true) → (2 ≤ gj → δ = false) →
    facE sj δ ∈ ({0, 1, 3, 4} : Finset (ZMod 5)) := by
  intro gj _ sj δ hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    revert δ <;> decide

/-- For a group `gj < 6` whose start `sj` matches the table case in the hypothesis, with `δ = true` exactly for `gj < 5` (every group except `5` has stepped) and `δ = false` for `5 ≤ gj`, the displaced start `facE sj δ` lies in `{0, 1, 2, 4}`: groups `0`, `1`, `2`, `3` and `4` step by `+1` (`0 → 1`, `3 → 4`, `1 → 2`, `1 → 2` or `3 → 4`), while group `5` stays at `0`. -/
theorem fac_tab5 : ∀ gj, gj < 6 → ∀ (sj : ZMod 5) (δ : Bool),
    ((gj = 0 ∧ sj = 0) ∨ (gj = 1 ∧ sj = 3) ∨ (gj = 2 ∧ sj = 1) ∨ (gj = 3 ∧ (sj = 1 ∨ sj = 3)) ∨
      (gj = 4 ∧ sj = 3) ∨ (gj = 5 ∧ sj = 0)) →
    (gj < 5 → δ = true) → (5 ≤ gj → δ = false) →
    facE sj δ ∈ ({0, 1, 2, 4} : Finset (ZMod 5)) := by
  intro gj _ sj δ hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    revert δ <;> decide

/-- Every node `y : ZMod 5` lies in the full occupied set `{0, 1, 2, 3, 4}`. -/
theorem fac_full (y : ZMod 5) : y ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 5)) := by
  revert y
  decide

theorem fac_sep : ∀ δ1 δ2 : Bool, (δ1 = true → δ2 = true) → facE 0 δ1 ≠ facE 3 δ2 := by
  decide

theorem fac_core {n : ℕ} (h5 : n = 5) (alg : RingProgram) (hk : 0 < alg.robots)
    (s : Fin alg.robots → ZMod n) (g : Fin alg.robots → ℕ) (π : Equiv.Perm (Fin alg.robots))
    (hmono : Monotone (g ∘ π))
    (hg : ∀ j, (g j = 0 ∧ s j = 0) ∨ (g j = 1 ∧ s j = 3) ∨ (g j = 2 ∧ s j = 1) ∨
      (g j = 3 ∧ (s j = 1 ∨ s j = 3)) ∨ (g j = 4 ∧ s j = 3) ∨ (g j = 5 ∧ s j = 0))
    (hu : ∀ i j, g i = g j → (g i = 1 ∨ g i = 2 ∨ g i = 4 ∨ g i = 5) → i = j)
    (a0 c1 b1 c2 a2 : Fin alg.robots) (ha0 : g a0 = 0) (hc1 : g c1 = 1) (hb1 : g b1 = 2)
    (hc2 : g c2 = 4) (ha2 : g a2 = 5) (hsa0 : s a0 = 0) (hsc1 : s c1 = 3) (hsb1 : s b1 = 1)
    (hsc2 : s c2 = 3) (hsa2 : s a2 = 0)
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hin : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd)
    (hF : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hf3 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ orient : ℕ → Fin alg.robots → Bool,
      (∀ t, facPos s π (t + 1) (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) =
        dest .none alg (facPos s π t) (orient t (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩))
          (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩)) ∧
      ∀ t, ¬ Gathered (facPos s π t) := by
  subst h5
  obtain ⟨bV, hV1, hV2⟩ : ∃ b : Bool,
      (b = true → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) ∧
      (b = false → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd) := by
    rcases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with _ | _ | _
    · exact absurd hmv h3
    · exact ⟨true, fun _ => rfl, fun h => absurd h (by decide)⟩
    · exact ⟨false, fun h => absurd h (by decide), fun _ => rfl⟩
  obtain ⟨bI, hI1, hI4⟩ : ∃ b : Bool,
      (b = true → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) ∧
      (b = false → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd) := by
    rcases hin with h | h
    · exact ⟨true, fun _ => h, fun h' => absurd h' (by decide)⟩
    · exact ⟨false, fun h' => absurd h' (by decide), fun _ => h⟩
  obtain ⟨bF, hF1, hF2⟩ : ∃ b : Bool,
      (b = true →
        alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) ∧
      (b = false →
        alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) := by
    rcases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0)
      with _ | _ | _
    · exact absurd hmv hF
    · exact ⟨true, fun _ => rfl, fun h => absurd h (by decide)⟩
    · exact ⟨false, fun h => absurd h (by decide), fun _ => rfl⟩
  have relt := fac_rel s π
  have hgj : ∀ j, g j < 6 := fun j => by
    rcases hg j with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  refine ⟨fun _ j => facO bV bI bF (g j), fun t => ?_, fun t hgat => ?_⟩
  · have hidx := fac_idx hk π g hmono t
    have hai : (π.symm (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩)).val = t % alg.robots := by simp
    rw [facPos_act hk s π t]
    have relj := relt t
    generalize ha : π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ = a at hidx hai ⊢
    have hD : decide ((π.symm a).val < t % alg.robots) = false := decide_eq_false (by omega)
    have relA := relj a
    rw [hD] at relA
    have hlt : ∀ j, g j < g a → decide ((π.symm j).val < t % alg.robots) = true :=
      fun j h => decide_eq_true ((hidx j).1 h)
    have hgt : ∀ j, g a < g j → decide ((π.symm j).val < t % alg.robots) = false :=
      fun j h => decide_eq_false ((hidx j).2 h)
    have hsame : ∀ j, g j = g a → (g a = 1 ∨ g a = 2 ∨ g a = 4 ∨ g a = 5) →
        decide ((π.symm j).val < t % alg.robots) = false := fun j h hs => by
      rw [hu j a h (by rw [h]; exact hs)]
      exact hD
    have hle : ∀ j, g a ≤ g j → (g a = 1 ∨ g a = 2 ∨ g a = 4 ∨ g a = 5) →
        decide ((π.symm j).val < t % alg.robots) = false := fun j h hs => by
      rcases Nat.lt_or_eq_of_le h with h' | h'
      · exact hgt j h'
      · exact hsame j h'.symm hs
    generalize hx : ((t / alg.robots : ℕ) : ZMod 5) = x at relj relA
    beta_reduce
    rcases hg a with ⟨hG, hS⟩ | ⟨hG, hS⟩ | ⟨hG, hS⟩ | ⟨hG, hS⟩ | ⟨hG, hS⟩ | ⟨hG, hS⟩
    · -- group 0: the pair robots on `x`, `V1`, toward the partner on `x + 1`
      rw [hG, show facO bV bI bF 0 = true from rfl]
      refine fac_dest alg _ x 0 {0, 1, 3} a true (fun j => ⟨_, fac_tab0 (g j) (hgj j) (s j) _
        (hg j) (fun h => hgt j (by omega)), relj j⟩) ?_ (by rw [relA, hS]; rfl)
        (fun z => z = 0 ∨ z = 1 ∨ z = 3) .fwd (by decide) h1 (by decide)
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨a2, by rw [relj a2, hsa2, hgt a2 (by omega)]; rfl⟩
      · exact ⟨b1, by rw [relj b1, hsb1, hgt b1 (by omega)]; rfl⟩
      · exact ⟨c2, by rw [relj c2, hsc2, hgt c2 (by omega)]; rfl⟩
    · -- group 1: `C1` on `x + 3`, `V3`, sent to `x + 4`
      rw [hG, show facO bV bI bF 1 = bV from rfl]
      have hall : ∀ j, ∃ e ∈ ({0, 1, 3} : Finset (ZMod 5)), facPos s π t j = x + e :=
        fun j => ⟨_, fac_tab1 (g j) (hgj j) (s j) _ (hg j) (fun h => hlt j (by omega))
          (fun h => hle j (by omega) (by omega)), relj j⟩
      have hex : ∀ e ∈ ({0, 1, 3} : Finset (ZMod 5)), ∃ j, facPos s π t j = x + e := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨a2, by rw [relj a2, hsa2, hgt a2 (by omega)]; rfl⟩
        · exact ⟨b1, by rw [relj b1, hsb1, hgt b1 (by omega)]; rfl⟩
        · exact ⟨c2, by rw [relj c2, hsc2, hgt c2 (by omega)]; rfl⟩
      cases bV
      · exact fac_dest alg _ x 3 _ a false hall hex (by rw [relA, hS]; rfl)
          (fun z => z = 0 ∨ z = 2 ∨ z = 3) .bwd (by decide) (hV2 rfl) (by decide)
      · exact fac_dest alg _ x 3 _ a true hall hex (by rw [relA, hS]; rfl)
          (fun z => z = 0 ∨ z = 2 ∨ z = 3) .fwd (by decide) (hV1 rfl) (by decide)
    · -- group 2: `B1` on `x + 1`, next to the hole `x + 2`, sent into it
      rw [hG, show facO bV bI bF 2 = bI from rfl]
      have hall : ∀ j, ∃ e ∈ ({0, 1, 3, 4} : Finset (ZMod 5)), facPos s π t j = x + e :=
        fun j => ⟨_, fac_tab2 (g j) (hgj j) (s j) _ (hg j) (fun h => hlt j (by omega))
          (fun h => hle j (by omega) (by omega)), relj j⟩
      have hex : ∀ e ∈ ({0, 1, 3, 4} : Finset (ZMod 5)), ∃ j, facPos s π t j = x + e := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨a2, by rw [relj a2, hsa2, hgt a2 (by omega)]; rfl⟩
        · exact ⟨a0, by rw [relj a0, hsa0, hlt a0 (by omega)]; rfl⟩
        · exact ⟨c2, by rw [relj c2, hsc2, hgt c2 (by omega)]; rfl⟩
        · exact ⟨c1, by rw [relj c1, hsc1, hlt c1 (by omega)]; rfl⟩
      cases bI
      · exact fac_dest alg _ x 1 _ a false hall hex (by rw [relA, hS]; rfl)
          (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) .bwd (by decide) (hI4 rfl) (by decide)
      · exact fac_dest alg _ x 1 _ a true hall hex (by rw [relA, hS]; rfl)
          (fun z => z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4) .fwd (by decide) (hI1 rfl) (by decide)
    · -- group 3: the other robots on `x + 1` and `x + 3`, full view, sent by `+1`
      rw [hG, show facO bV bI bF 3 = bF from rfl]
      have hall : ∀ j, ∃ e ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 5)), facPos s π t j = x + e :=
        fun j => ⟨_, fac_full _, relj j⟩
      have hex : ∀ e ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 5)), ∃ j, facPos s π t j = x + e := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact ⟨a2, by rw [relj a2, hsa2, hgt a2 (by omega)]; rfl⟩
        · exact ⟨a0, by rw [relj a0, hsa0, hlt a0 (by omega)]; rfl⟩
        · exact ⟨b1, by rw [relj b1, hsb1, hlt b1 (by omega)]; rfl⟩
        · exact ⟨c2, by rw [relj c2, hsc2, hgt c2 (by omega)]; rfl⟩
        · exact ⟨c1, by rw [relj c1, hsc1, hlt c1 (by omega)]; rfl⟩
      rcases hS with hS | hS <;> cases bF
      · exact fac_dest alg _ x 1 _ a false hall hex (by rw [relA, hS]; rfl)
          (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) .bwd (by decide) (hF2 rfl) (by decide)
      · exact fac_dest alg _ x 1 _ a true hall hex (by rw [relA, hS]; rfl)
          (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) .fwd (by decide) (hF1 rfl) (by decide)
      · exact fac_dest alg _ x 3 _ a false hall hex (by rw [relA, hS]; rfl)
          (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) .bwd (by decide) (hF2 rfl) (by decide)
      · exact fac_dest alg _ x 3 _ a true hall hex (by rw [relA, hS]; rfl)
          (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) .fwd (by decide) (hF1 rfl) (by decide)
    · -- group 4: `C2`, the last robot on `x + 3`, full view, sent to `x + 4`
      rw [hG, show facO bV bI bF 4 = bF from rfl]
      have hall : ∀ j, ∃ e ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 5)), facPos s π t j = x + e :=
        fun j => ⟨_, fac_full _, relj j⟩
      have hex : ∀ e ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 5)), ∃ j, facPos s π t j = x + e := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact ⟨a2, by rw [relj a2, hsa2, hgt a2 (by omega)]; rfl⟩
        · exact ⟨a0, by rw [relj a0, hsa0, hlt a0 (by omega)]; rfl⟩
        · exact ⟨b1, by rw [relj b1, hsb1, hlt b1 (by omega)]; rfl⟩
        · exact ⟨a, by rw [relA, hS]; rfl⟩
        · exact ⟨c1, by rw [relj c1, hsc1, hlt c1 (by omega)]; rfl⟩
      cases bF
      · exact fac_dest alg _ x 3 _ a false hall hex (by rw [relA, hS]; rfl)
          (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) .bwd (by decide) (hF2 rfl) (by decide)
      · exact fac_dest alg _ x 3 _ a true hall hex (by rw [relA, hS]; rfl)
          (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) .fwd (by decide) (hF1 rfl) (by decide)
    · -- group 5: `A2`, alone on `x`, far from the hole `x + 3`: crosses to `x + 1`
      rw [hG, show facO bV bI bF 5 = true from rfl]
      refine fac_dest alg _ x 0 {0, 1, 2, 4} a true (fun j => ⟨_, fac_tab5 (g j) (hgj j) (s j) _
        (hg j) (fun h => hlt j (by omega)) (fun h => hle j (by omega) (by omega)), relj j⟩) ?_
        (by rw [relA, hS]; rfl)
        (fun z => z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4) .fwd (by decide) hf3 (by decide)
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨a, by rw [relA, hS]; rfl⟩
      · exact ⟨a0, by rw [relj a0, hsa0, hlt a0 (by omega)]; rfl⟩
      · exact ⟨b1, by rw [relj b1, hsb1, hlt b1 (by omega)]; rfl⟩
      · exact ⟨c1, by rw [relj c1, hsc1, hlt c1 (by omega)]; rfl⟩
  · have e := hgat a2 c2
    rw [relt t a2, relt t c2, hsa2, hsc2] at e
    have e' := add_left_cancel e
    have hcp : (π.symm c2).val < (π.symm a2).val := by
      by_contra h
      push_neg at h
      have := hmono (Fin.le_iff_val_le_val.mpr h : π.symm a2 ≤ π.symm c2)
      simp only [Function.comp, Equiv.apply_symm_apply] at this
      omega
    have himp : decide ((π.symm a2).val < t % alg.robots) = true →
        decide ((π.symm c2).val < t % alg.robots) = true := by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      omega
    exact fac_sep _ _ himp e'

theorem fiveTower_moveT_towardManyAdjInAllCross (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hin : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd)
    (hF : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay) (hb2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) (hf3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨a0, a2, ha02, hsa0, hsa2⟩, ⟨b1, hsb1⟩, -⟩ := hn
  obtain ⟨c1, c2, hc12, hsc1, hsc2⟩ := hc
  have hk : 0 < alg.robots := Fin.pos c1
  have hne : ∀ m : ℕ, m = 5 → (3 : ZMod m) ≠ 0 ∧ (3 : ZMod m) ≠ 1 ∧ (1 : ZMod m) ≠ 0 := by
    rintro m rfl
    decide
  obtain ⟨h30, h31, h10⟩ := hne w.n h5
  let s := w.start alg.robots
  have ne_of : ∀ i j : Fin alg.robots, s i ≠ s j → i ≠ j := fun i j h e => h (by rw [e])
  have hc2a2 : c2 ≠ a2 := ne_of _ _ (by simp only [s]; rw [hsc2, hsa2]; exact h30)
  have hc1a2 : c1 ≠ a2 := ne_of _ _ (by simp only [s]; rw [hsc1, hsa2]; exact h30)
  have hb1a2 : b1 ≠ a2 := ne_of _ _ (by simp only [s]; rw [hsb1, hsa2]; exact h10)
  have hb1c2 : b1 ≠ c2 := ne_of _ _ (by simp only [s]; rw [hsb1, hsc2]; exact Ne.symm h31)
  have hb1c1 : b1 ≠ c1 := ne_of _ _ (by simp only [s]; rw [hsb1, hsc1]; exact Ne.symm h31)
  have ha0c2 : a0 ≠ c2 := ne_of _ _ (by simp only [s]; rw [hsa0, hsc2]; exact Ne.symm h30)
  have ha0c1 : a0 ≠ c1 := ne_of _ _ (by simp only [s]; rw [hsa0, hsc1]; exact Ne.symm h30)
  have ha0b1 : a0 ≠ b1 := ne_of _ _ (by simp only [s]; rw [hsa0, hsb1]; exact Ne.symm h10)
  let g : Fin alg.robots → ℕ := fun j =>
    if j = a2 then 5 else if j = c2 then 4 else if j = c1 then 1 else if j = b1 then 2
    else if s j = 0 then 0 else 3
  have hg : ∀ j, (g j = 0 ∧ s j = 0) ∨ (g j = 1 ∧ s j = 3) ∨ (g j = 2 ∧ s j = 1) ∨
      (g j = 3 ∧ (s j = 1 ∨ s j = 3)) ∨ (g j = 4 ∧ s j = 3) ∨ (g j = 5 ∧ s j = 0) := by
    intro j
    by_cases e1 : j = a2
    · subst e1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [g], hsa2⟩))))
    by_cases e2 : j = c2
    · subst e2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [g, hc2a2], hsc2⟩))))
    by_cases e3 : j = c1
    · subst e3
      exact Or.inr (Or.inl ⟨by simp [g, hc1a2, hc12], hsc1⟩)
    by_cases e4 : j = b1
    · subst e4
      exact Or.inr (Or.inr (Or.inl ⟨by simp [g, hb1a2, hb1c2, hb1c1], hsb1⟩))
    rcases hall j with h | h | h
    · exact Or.inl ⟨by simp [g, e1, e2, e3, e4, s, h], h⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [g, e1, e2, e3, e4, s, h, h10], Or.inl h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [g, e1, e2, e3, e4, s, h, h30], Or.inr h⟩)))
  have hG1 : ∀ l, g l = 1 → l = c1 := by
    intro l hl
    simp only [g] at hl
    split_ifs at hl <;> first | assumption | omega
  have hG2 : ∀ l, g l = 2 → l = b1 := by
    intro l hl
    simp only [g] at hl
    split_ifs at hl <;> first | assumption | omega
  have hG4 : ∀ l, g l = 4 → l = c2 := by
    intro l hl
    simp only [g] at hl
    split_ifs at hl <;> first | assumption | omega
  have hG5 : ∀ l, g l = 5 → l = a2 := by
    intro l hl
    simp only [g] at hl
    split_ifs at hl <;> first | assumption | omega
  have hu : ∀ i j, g i = g j → (g i = 1 ∨ g i = 2 ∨ g i = 4 ∨ g i = 5) → i = j := by
    intro i j hij hs
    rcases hs with h | h | h | h
    · exact (hG1 i h).trans (hG1 j (by omega)).symm
    · exact (hG2 i h).trans (hG2 j (by omega)).symm
    · exact (hG4 i h).trans (hG4 j (by omega)).symm
    · exact (hG5 i h).trans (hG5 j (by omega)).symm
  have ga0 : g a0 = 0 := by simp [g, ha02, ha0c2, ha0c1, ha0b1, s, hsa0]
  have gc1 : g c1 = 1 := by simp [g, hc1a2, hc12]
  have gb1 : g b1 = 2 := by simp [g, hb1a2, hb1c2, hb1c1]
  have gc2 : g c2 = 4 := by simp [g, hc2a2]
  have ga2 : g a2 = 5 := by simp [g]
  let π := Tuple.sort g
  obtain ⟨orient, hstep, hng⟩ := fac_core h5 alg hk s g π (Tuple.monotone_sort g) hg hu
    a0 c1 b1 c2 a2 ga0 gc1 gb1 gc2 ga2 hsa0 hsc1 hsb1 hsc2 hsa2 h3 h1 hin hF hf3
  refine ⟨{ pos := facPos s π
            active := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩}
            orient := orient
            start := facPos_zero s π
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := hj
    rw [hm, hj']
    exact hstep t
  · exact facPos_idle hk s π t j (fun h => hj (Set.mem_singleton_iff.mpr h))
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, fun a t => ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩⟩,
      ⟨π, fun t j htj => ?_⟩⟩
    · have := Nat.le_mul_of_pos_left t hk
      omega
    · have hfin : (⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk⟩ :
          Fin alg.robots) = π.symm a :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (π.symm a).isLt])
      show a = π ⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk⟩
      rw [hfin]
      exact (π.apply_symm_apply a).symm
    · show ({π ⟨t % alg.robots, Nat.mod_lt _ hk⟩} : Set (Fin alg.robots)) = {π j}
      rw [show (⟨t % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = j from Fin.ext htj]
  · exact not_gathers_of_forall hng

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
