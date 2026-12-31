module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
# Five-ring far crossing, small-tower case OneSmallThree

| Source | Lean name | Status |
|---|---|---|
| Navarra2025Oblivious, Thm III.3, p. 5 | `farCrossSmall_oneSmallThree` | PROVED (CONDITIONAL: FarCross move and tower-count hypotheses) |

The fixed round-robin permutation activates six blocks, in this order: one robot on
node 3, one on node 0, the second on node 3, the surplus of node 0 (bulk), the robot on
node 1, the second on node 0. The five singleton blocks exist since node 0 holds at
least two robots, node 1 exactly one and node 3 exactly two. The bulk block may be
empty: before every activation its node is also held by a singleton block, so it never
changes the occupied set, and it moves only onto an occupied node. The epoch positions
repeat with period four from the start (`303010 → 203024 → 204414 → 213414 → 303010`),
and every activation sees two or more occupied nodes.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The nodes of the eight blocks at the start of each of the four epochs of the period. -/
def ms3_nodes : Fin 4 → Fin 6 → ZMod 5 :=
  ![![3, 0, 3, 0, 1, 0],
    ![2, 0, 3, 0, 2, 4],
    ![2, 0, 4, 4, 1, 4],
    ![2, 1, 3, 4, 1, 4]]

/-- The epoch index of step `m`: `m % 4` as an element of `Fin 4`, so the phase repeats with period four. -/
def ms3_phase (m : ℕ) : Fin 4 := ⟨m % 4, Nat.mod_lt _ (by decide)⟩

/-- The epoch following `r`: the phase of `r.val + 1`, wrapping from `3` back to `0`. -/
def ms3_next (r : Fin 4) : Fin 4 := ms3_phase (r.val + 1)

/-- For every `m : ℕ`, advancing the step by one advances the phase by one: `ms3_phase (m + 1)` is `ms3_next (ms3_phase m)`. -/
private theorem ms3_phase_succ (m : ℕ) : ms3_phase (m + 1) = ms3_next (ms3_phase m) := by
  apply Fin.ext
  change (m + 1) % 4 = (m % 4 + 1) % 4
  omega

/-- The table of view identifiers, indexed by epoch `r : Fin 4` and block `g : Fin 6`, giving the `Fin 7` index into `ms3_view` for that block in that epoch. -/
def ms3_view_id : Fin 4 → Fin 6 → Fin 7 :=
  ![![2, 3, 3, 3, 6, 2],
    ![3, 3, 6, 1, 2, 3],
    ![3, 6, 2, 3, 3, 3],
    ![6, 2, 3, 6, 3, 6]]

/-- The table of base orientations, indexed by epoch `r : Fin 4` and block `g : Fin 6`, before the adjustments in `ms3_orient` for a stay flip and for `isoBack` on view `2`. -/
def ms3_base_orient : Fin 4 → Fin 6 → Bool :=
  ![![false, false, true, false, true, false],
    ![false, true, true, true, false, false],
    ![true, true, false, true, false, true],
    ![true, false, false, true, true, true]]

/-- The occupancy indicator for view `v : Fin 7` at offset `z : ZMod 5`: `1` when `z` lies in the set listed for `v` in the table and `0` otherwise. -/
def ms3_view : Fin 7 → ZMod 5 → ℕ :=
  ![fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0]

/-- Every value of `ms3_view v z` is `0` or `1`, for all `v : Fin 7` and `z : ZMod 5`. -/
private theorem ms3_binary : ∀ v z, ms3_view v z = 0 ∨ ms3_view v z = 1 := by decide +kernel

/-- The move prescribed for view `v : Fin 7`: `.fwd` for `v = 0` and `v = 6`, `.bwd` for `v = 1` and `v = 5`, `.stay` for `v = 3` and `v = 4`, and for `v = 2` it is `.bwd` when `isoBack` is `true` and `.fwd` otherwise. -/
def ms3_action (isoBack : Bool) (v : Fin 7) : Move :=
  ![.fwd, .bwd, if isoBack then .bwd else .fwd, .stay, .stay, .bwd, .fwd] v

/-- `true` exactly when `v = 3` and `right = true`, or when `v = 4` and `right = false`; `false` for every other pair `(right, v)`. -/
def ms3_stay_flip (right : Bool) (v : Fin 7) : Bool :=
  decide ((v = 3 ∧ right = true) ∨ (v = 4 ∧ right = false))

/-- The view identifier for block `g` in epoch `r`, starting from `ms3_view_id r g`: when `ms3_stay_flip right` holds for that identifier, `3` and `4` are interchanged; otherwise the identifier is unchanged. -/
def ms3_pattern (right : Bool) (r : Fin 4) (g : Fin 6) : Fin 7 :=
  let v := ms3_view_id r g
  if ms3_stay_flip right v then (if v = 3 then 4 else 3) else v

/-- The orientation for block `g` in epoch `r`: the base orientation `ms3_base_orient r g` is flipped when `ms3_stay_flip right` holds for `ms3_view_id r g`, and flipped again when that view identifier is `2` and `isoBack` is `true`. -/
def ms3_orient (isoBack right : Bool) (r : Fin 4) (g : Fin 6) : Bool :=
  let v := ms3_view_id r g
  (ms3_base_orient r g != ms3_stay_flip right v) != (v == 2 && isoBack)

/-- The bulk block: the surplus robots of node 0. -/
abbrev ms3_bulk (g : Fin 6) : Prop := g = 3

/-- The node of block `b` while block `g` is active in epoch `r`. -/
def ms3_cur (r : Fin 4) (g b : Fin 6) : ZMod 5 :=
  if b < g then ms3_nodes (ms3_next r) b else ms3_nodes r b

/-- The nodes held by the singleton blocks while block `g` is active in epoch `r`. -/
abbrev ms3_occ (r : Fin 4) (g : Fin 6) (x : ZMod 5) : Prop :=
  ∃ b : Fin 6, ¬ ms3_bulk b ∧ x = ms3_cur r g b

/-- For all epochs `r : Fin 4`, the fixed data `isoBack`, `right` and active block `g` satisfy four facts: the occupied nodes seen from block `g` under `ms3_orient isoBack right r g` are exactly the `1`-entries of `ms3_view (ms3_pattern right r g)`; the node of block `g` in the next epoch `ms3_next r` is its current node moved by `sign` of that orientation times the `delta` of `ms3_action isoBack (ms3_pattern right r g)`; every bulk block `b` currently sits on a node occupied by a singleton block, and when `b = g` its next-epoch node is also occupied by a singleton block; and there are at least two distinct nodes occupied by singleton blocks. -/
private theorem ms3_check (isoBack right : Bool) (g : Fin 6) :
    ∀ r : Fin 4,
    (∀ z : ZMod 5,
      ms3_occ r g (ms3_nodes r g + sign (ms3_orient isoBack right r g) * z) ↔
        ms3_view (ms3_pattern right r g) z = 1) ∧
    ms3_nodes (ms3_next r) g =
      ms3_nodes r g + sign (ms3_orient isoBack right r g) *
        (ms3_action isoBack (ms3_pattern right r g)).delta ∧
    (∀ b : Fin 6, ms3_bulk b → ms3_occ r g (ms3_cur r g b) ∧
      (b = g → ms3_occ r g (ms3_nodes (ms3_next r) b))) ∧
    (∃ x y, x ≠ y ∧ ms3_occ r g x ∧ ms3_occ r g y) := by
  cases isoBack <;> cases right <;> fin_cases g <;> decide +kernel

private theorem ms3_pattern_stay (right : Bool) (r : Fin 4) (g : Fin 6) :
    ms3_pattern right r g ≠ if right then 3 else 4 := by
  revert r g
  cases right <;> decide +kernel

set_option maxHeartbeats 600000 in
theorem farCrossSmall_oneSmallThree (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hb : (count (w.start alg.robots) 1) = 1)
    (hcSmall : (count (w.start alg.robots) 3) = 2) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hnSize, start⟩
  change n = 5 at h5
  subst n
  have hadj' : ∃ right : Bool, alg.move 5 (ms3_view (if right then 4 else 3)) = .stay := by
    rcases hadj with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨right, hstay⟩ := hadj'
  have hiso : ∃ isoBack : Bool, alg.move 5 (ms3_view 2) = ms3_action isoBack 2 := by
    have h : alg.move 5 (ms3_view 2) ≠ .stay := h3
    cases e : alg.move 5 (ms3_view 2) with
    | stay => exact (h e).elim
    | fwd => exact ⟨false, rfl⟩
    | bwd => exact ⟨true, rfl⟩
  obtain ⟨isoBack, hiso⟩ := hiso
  have hmove (v : Fin 7) (h : v ≠ if right then 3 else 4) :
      alg.move 5 (ms3_view v) = ms3_action isoBack v := by
    cases right <;> fin_cases v
    all_goals first | exact h1 | exact h2 | exact hiso | exact hstay | exact hF2 | exact hF3 | exact (h rfl).elim
  let s := start alg.robots
  obtain ⟨c₁, c₂, hc12, hC⟩ := Finset.card_eq_two.mp hcSmall
  have hC' (j : Fin alg.robots) : s j = 3 ↔ j = c₁ ∨ j = c₂ := by
    simpa using Iff.of_eq (congrArg (fun S : Finset (Fin alg.robots) => j ∈ S) hC)
  have hc₁ : s c₁ = 3 := (hC' c₁).2 (Or.inl rfl)
  have hc₂ : s c₂ = 3 := (hC' c₂).2 (Or.inr rfl)
  obtain ⟨b, hB⟩ := Finset.card_eq_one.mp hb
  have hB' (j : Fin alg.robots) : s j = 1 ↔ j = b := by
    simpa using Iff.of_eq (congrArg (fun S : Finset (Fin alg.robots) => j ∈ S) hB)
  have hb₁ : s b = 1 := (hB' b).2 rfl
  obtain ⟨a₁, a₂, ha12, ha₁, ha₂⟩ := hn.2.1
  change s a₁ = 0 at ha₁
  change s a₂ = 0 at ha₂
  have hdiff {i j : Fin alg.robots} {x y : ZMod 5}
      (hi : s i = x) (hj : s j = y) (hxy : x ≠ y) : i ≠ j := by
    intro he
    exact hxy (hi.symm.trans (he ▸ hj))
  let grp : Fin alg.robots → Fin 6 := fun j =>
    if j = c₁ then 0 else if j = a₁ then 1 else if j = c₂ then 2 else if s j = 1 then 4
    else if j = a₂ then 5 else 3
  have hgrp0 (j : Fin alg.robots) : ms3_nodes 0 (grp j) = s j := by
    unfold grp
    split_ifs with e1 e2 e3 e4 e5
    · rw [e1, hc₁]; rfl
    · rw [e2, ha₁]; rfl
    · rw [e3, hc₂]; rfl
    · rw [e4]; rfl
    · rw [e5, ha₂]; rfl
    · rcases hn.1 j with h | h | h
      · change (0 : ZMod 5) = s j
        exact h.symm
      · exact (e4 h).elim
      · rcases (hC' j).1 h with h' | h'
        · exact (e1 h').elim
        · exact (e3 h').elim
  have g0 (l : Fin alg.robots) (hl : grp l = 0) : l = c₁ := by
    unfold grp at hl
    split_ifs at hl <;> first | assumption | exact absurd hl (by decide)
  have g1 (l : Fin alg.robots) (hl : grp l = 1) : l = a₁ := by
    unfold grp at hl
    split_ifs at hl <;> first | assumption | exact absurd hl (by decide)
  have g2 (l : Fin alg.robots) (hl : grp l = 2) : l = c₂ := by
    unfold grp at hl
    split_ifs at hl <;> first | assumption | exact absurd hl (by decide)
  have g4 (l : Fin alg.robots) (hl : grp l = 4) : l = b := by
    unfold grp at hl
    split_ifs at hl with e1 e2 e3 e4 <;>
      first | exact (hB' l).1 e4 | exact absurd hl (by decide)
  have g5 (l : Fin alg.robots) (hl : grp l = 5) : l = a₂ := by
    unfold grp at hl
    split_ifs at hl <;> first | assumption | exact absurd hl (by decide)
  have hsingle (i j : Fin alg.robots) (he : grp i = grp j)
      (h : ¬ ms3_bulk (grp j)) : i = j := by
    have hg : grp j = 0 ∨ grp j = 1 ∨ grp j = 2 ∨ grp j = 4 ∨ grp j = 5 :=
      (show ∀ g : Fin 6, ¬ ms3_bulk g →
        g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 4 ∨ g = 5 by decide) _ h
    rcases hg with e | e | e | e | e
    · exact (g0 i (he.trans e)).trans (g0 j e).symm
    · exact (g1 i (he.trans e)).trans (g1 j e).symm
    · exact (g2 i (he.trans e)).trans (g2 j e).symm
    · exact (g4 i (he.trans e)).trans (g4 j e).symm
    · exact (g5 i (he.trans e)).trans (g5 j e).symm
  have h03 : (0 : ZMod 5) ≠ 3 := by decide
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  have h13 : (1 : ZMod 5) ≠ 3 := by decide
  have hwit : ∀ g : Fin 6, ¬ ms3_bulk g → ∃ j, grp j = g := by
    have w0 : grp c₁ = 0 := by simp [grp]
    have w1 : grp a₁ = 1 := by simp [grp, hdiff ha₁ hc₁ h03]
    have w2 : grp c₂ = 2 := by
      simp [grp, hc12.symm, hdiff hc₂ ha₁ (Ne.symm h03)]
    have w4 : grp b = 4 := by
      simp [grp, hdiff hb₁ hc₁ h13, hdiff hb₁ ha₁ (Ne.symm h01), hdiff hb₁ hc₂ h13, hb₁]
    have hsa₂ : ¬ s a₂ = 1 := by rw [ha₂]; exact h01
    have w5 : grp a₂ = 5 := by
      simp [grp, ha12.symm, hdiff ha₂ hc₁ h03, hdiff ha₂ hc₂ h03, hsa₂]
    intro g hg
    fin_cases g
    · exact ⟨c₁, w0⟩
    · exact ⟨a₁, w1⟩
    · exact ⟨c₂, w2⟩
    · exact (hg rfl).elim
    · exact ⟨b, w4⟩
    · exact ⟨a₂, w5⟩
  have hk1 : 1 < alg.robots := by
    have := a₁.isLt
    have := a₂.isLt
    have : a₁.val ≠ a₂.val := fun h => ha12 (Fin.ext h)
    omega
  have hkpos : 0 < alg.robots := by omega
  let key : Fin alg.robots → ℕ := fun j => (grp j).val
  let π := Tuple.sort key
  let rank (j : Fin alg.robots) : ℕ := (π.symm j).val
  let act (t : ℕ) : Fin alg.robots := π ⟨t % alg.robots, Nat.mod_lt _ hkpos⟩
  let f (t : ℕ) (j : Fin alg.robots) : ℕ := cv_flips alg.robots (rank j) t
  have rank_act (t : ℕ) : rank (act t) = t % alg.robots := by simp [rank, act]
  have f_lt (t : ℕ) (j : Fin alg.robots) (h : grp j < grp (act t)) :
      f t j = t / alg.robots + 1 := by
    have hr : rank j < t % alg.robots := by
      rw [← rank_act t]
      exact cv_place_lt key j (act t) h
    simp [f, cv_flips, hr]
  have f_gt (t : ℕ) (j : Fin alg.robots) (h : grp (act t) < grp j) :
      f t j = t / alg.robots := by
    have hr : ¬ rank j < t % alg.robots := by
      rw [← rank_act t]
      exact Nat.lt_asymm (cv_place_lt key (act t) j h)
    simp [f, cv_flips, hr]
  have f_self (t : ℕ) : f t (act t) = t / alg.robots := by
    simp [f, cv_flips, rank_act]
  have f_cases (t : ℕ) (j : Fin alg.robots) :
      f t j = t / alg.robots ∨ f t j = t / alg.robots + 1 := by
    unfold f cv_flips
    split_ifs <;> simp
  have f_next (t : ℕ) : f (t + 1) (act t) = f t (act t) + 1 := by
    simpa only [f, rank_act] using cv_flips_self alg.robots t hk1
  have f_idle (t : ℕ) (j : Fin alg.robots) (h : j ≠ act t) : f (t + 1) j = f t j := by
    apply cv_flips_other _ _ _ hk1 (π.symm j).isLt
    intro he
    apply h
    apply π.symm.injective
    apply Fin.ext
    exact he.trans (rank_act t).symm
  let phase (t : ℕ) := ms3_phase (t / alg.robots)
  let pos (t : ℕ) (j : Fin alg.robots) := ms3_nodes (ms3_phase (f t j)) (grp j)
  let orient (t : ℕ) (j : Fin alg.robots) := ms3_orient isoBack right (phase t) (grp j)
  have hcur (t : ℕ) : pos t (act t) = ms3_nodes (phase t) (grp (act t)) := by
    simp only [pos, phase, f_self]
  have hposcur (t : ℕ) (j : Fin alg.robots)
      (hd : grp j ≠ grp (act t) ∨ f t j = t / alg.robots) :
      pos t j = ms3_cur (phase t) (grp (act t)) (grp j) := by
    rcases lt_trichotomy (grp j) (grp (act t)) with h | h | h
    · simp only [pos, phase, ms3_cur, f_lt t j h, ms3_phase_succ, h, ↓reduceIte]
    · have hf : f t j = t / alg.robots := by
        rcases hd with hd | hd
        · exact (hd h).elim
        · exact hd
      have hn : ¬ grp j < grp (act t) := by rw [h]; exact lt_irrefl _
      simp only [pos, phase, ms3_cur, hf, hn, ↓reduceIte]
    · have hn : ¬ grp j < grp (act t) := not_lt.mpr h.le
      simp only [pos, phase, ms3_cur, f_gt t j h, hn, ↓reduceIte]
  have hocc (t : ℕ) (x : ZMod 5) :
      (∃ j, pos t j = x) ↔ ms3_occ (phase t) (grp (act t)) x := by
    have hchk := ms3_check isoBack right (grp (act t)) (phase t)
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hsp : grp j = grp (act t) ∧ f t j = t / alg.robots + 1
      · by_cases hbk : ms3_bulk (grp j)
        · have hp : pos t j = ms3_nodes (ms3_next (phase t)) (grp j) := by
            simp only [pos, phase, hsp.2, ms3_phase_succ]
          rw [hp]
          exact (hchk.2.2.1 (grp j) hbk).2 hsp.1
        · exfalso
          have he := hsingle j (act t) hsp.1 (hsp.1 ▸ hbk)
          have h2 := hsp.2
          rw [he, f_self] at h2
          omega
      · have hd : grp j ≠ grp (act t) ∨ f t j = t / alg.robots := by
          by_cases hg : grp j = grp (act t)
          · right
            rcases f_cases t j with hf | hf
            · exact hf
            · exact (hsp ⟨hg, hf⟩).elim
          · exact Or.inl hg
        rw [hposcur t j hd]
        by_cases hbk : ms3_bulk (grp j)
        · exact (hchk.2.2.1 (grp j) hbk).1
        · exact ⟨grp j, hbk, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨j, hj⟩ := hwit b hb
      refine ⟨j, ?_⟩
      have hd : grp j ≠ grp (act t) ∨ f t j = t / alg.robots := by
        by_cases hg : grp j = grp (act t)
        · right
          have he := hsingle j (act t) hg (hg ▸ hj ▸ hb)
          rw [he, f_self]
        · exact Or.inl hg
      rw [hposcur t j hd, hj]
  refine ⟨{ pos := pos
            active := cv_sched alg.robots hkpos π
            orient := orient
            start := ?_
            step_active := ?_
            step_idle := ?_
            sched := by rw [hs, ho]; exact cv_sched_ok alg.robots hkpos π },
    not_gathers_of_forall ?_⟩
  · funext j
    have hf : f 0 j = 0 := by simp [f, cv_flips]
    have hz : ms3_phase 0 = 0 := by decide
    simpa only [pos, hf, hz, s] using hgrp0 j
  · intro t j hj
    have hj' : j = act t := Set.mem_singleton_iff.mp hj
    subst j
    rw [hm]
    let r := phase t
    let g := grp (act t)
    let v := ms3_pattern right r g
    have hchk := ms3_check isoBack right g r
    have hv : view .none (pos t) (ms3_nodes r g) (orient t (act t)) = ms3_view v := by
      refine (cv_view_of _ _ _ (fun z => ms3_view v z = 1) (fun z =>
        (hocc t _).trans (hchk.1 z))).trans ?_
      funext z
      rcases ms3_binary v z with h | h <;> simp [h]
    unfold dest
    rw [hcur t, hv, hmove v (ms3_pattern_stay right r g)]
    change ms3_nodes (ms3_phase (f (t + 1) (act t))) g = _
    rw [f_next, f_self, ms3_phase_succ]
    exact hchk.2.1
  · intro t j hj
    have hj' : j ≠ act t := fun he => hj (Set.mem_singleton_iff.mpr he)
    simp only [pos, f_idle t j hj']
  · intro t hg
    obtain ⟨x, y, hxy, hx, hy⟩ := (ms3_check isoBack right (grp (act t)) (phase t)).2.2.2
    obtain ⟨j, hj⟩ := (hocc t x).2 hx
    obtain ⟨l, hl⟩ := (hocc t y).2 hy
    exact hxy (hj.symm.trans ((hg j l).trans hl))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
