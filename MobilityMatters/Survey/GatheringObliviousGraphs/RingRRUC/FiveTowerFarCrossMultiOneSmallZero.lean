module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
# Five-ring far crossing, small-tower case MultiOneSmallZero

| Source | Lean name | Status |
|---|---|---|
| Navarra2025Oblivious, Thm III.3, p. 5 | `farCrossSmall_multiOneSmallZero` | PROVED (CONDITIONAL: FarCross move and tower-count hypotheses) |

The fixed round-robin permutation activates eight blocks, in this order: one robot on
node 0, one on node 3, one on node 1, a second on node 3, the second on node 0, the
surplus of node 3 (bulk), a second on node 1, the surplus of node 1 (bulk). The six
singleton blocks exist since node 0 holds exactly two robots and nodes 1 and 3 hold at
least two each. The two bulk blocks may be empty: before every activation their node is
also held by a singleton block, so they never change the occupied set, and a bulk block
moves only onto an occupied node. The epoch positions repeat with period four from the
start, and every activation sees two or more occupied nodes.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The nodes of the eight blocks at the start of each of the four epochs of the period. -/
def mz_nodes_FiveTowerFarCrossMultiOneSmallZero : Fin 4 → Fin 8 → ZMod 5 :=
  ![![0, 3, 1, 3, 0, 3, 1, 1],
    ![1, 4, 1, 3, 4, 4, 2, 1],
    ![1, 4, 1, 2, 0, 4, 2, 0],
    ![0, 4, 0, 3, 0, 3, 2, 0]]

/-- The epoch position `mz_phase m` of the natural number `m`: its residue `m % 4` as an element of `Fin 4`, so the epoch positions repeat with period four. -/
def mz_phase_FiveTowerFarCrossMultiOneSmallZero (m : ℕ) : Fin 4 := ⟨m % 4, Nat.mod_lt _ (by decide)⟩

/-- The epoch position that follows `r : Fin 4`: `mz_phase (r.val + 1)`, i.e. `r + 1` modulo four. -/
def mz_next_FiveTowerFarCrossMultiOneSmallZero (r : Fin 4) : Fin 4 := mz_phase_FiveTowerFarCrossMultiOneSmallZero (r.val + 1)

/-- For every `m`, `mz_phase (m + 1) = mz_next (mz_phase m)`: advancing the epoch counter by one advances the epoch position by `mz_next`. Proved by comparing `(m + 1) % 4` with `(m % 4 + 1) % 4` using `omega`. -/
private theorem mz_phase_succ (m : ℕ) : mz_phase_FiveTowerFarCrossMultiOneSmallZero (m + 1) = mz_next_FiveTowerFarCrossMultiOneSmallZero (mz_phase_FiveTowerFarCrossMultiOneSmallZero m) := by
  apply Fin.ext
  change (m + 1) % 4 = (m % 4 + 1) % 4
  omega

/-- The view identifier (an element of `Fin 7`, an index into `mz_view`) seen by block `g : Fin 8` when it is activated in epoch `r : Fin 4`, before `mz_pattern` swaps the two stay views. -/
def mz_view_id_FiveTowerFarCrossMultiOneSmallZero : Fin 4 → Fin 8 → Fin 7 :=
  ![![0, 2, 3, 3, 5, 0, 2, 3],
    ![3, 3, 3, 5, 2, 3, 3, 5],
    ![5, 3, 5, 2, 3, 5, 3, 3],
    ![3, 5, 2, 3, 3, 3, 5, 0]]

/-- The base orientation (a `Bool`) of block `g : Fin 8` when it is activated in epoch `r : Fin 4`; `mz_orient` corrects it for the stay-view swap and for the isolated view with `isoBack`. -/
def mz_base_orient_FiveTowerFarCrossMultiOneSmallZero : Fin 4 → Fin 8 → Bool :=
  ![![true, true, true, false, true, true, true, false],
    ![false, true, false, true, true, false, true, true],
    ![true, false, true, true, true, true, false, true],
    ![true, true, true, true, false, true, true, true]]

/-- The seven views on the five-node ring, indexed by `Fin 7`. Entry `v` is the 0/1 occupancy function `z ↦ 1` if the node at offset `z : ZMod 5` is in the listed set and `0` otherwise. Each set contains offset `0`, the node of the observing robot, and the sets are the arguments of `alg.move` in the hypotheses `h1`, `h2`, `h3`, `hadj`, `hF2`, `hF3` of the main theorem. No multiplicity is seen. -/
def mz_view_FiveTowerFarCrossMultiOneSmallZero : Fin 7 → ZMod 5 → ℕ :=
  ![fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0]

/-- Every view `mz_view v` takes only the values `0` and `1` at every offset `z`, so it is a multiplicity-free occupancy view. Proved by `decide +kernel`. -/
private theorem mz_binary : ∀ v z, mz_view_FiveTowerFarCrossMultiOneSmallZero v z = 0 ∨ mz_view_FiveTowerFarCrossMultiOneSmallZero v z = 1 := by decide +kernel

/-- The move prescribed to view `v : Fin 7`, as a `Move`: `.fwd`, `.bwd`, `.stay`, `.stay`, `.bwd`, `.fwd` for views `0, 1, 3, 4, 5, 6`, and for view `2` it is `.bwd` if `isoBack` is `true` and `.fwd` otherwise. For views `0, 1, 2, 5, 6` these are the moves the hypotheses force on `alg`; of the two `.stay` entries only the one for the view on which `alg` stays (view `4` if `right = true`, view `3` if `right = false`) is forced, and `mz_pattern` never shows the other. -/
def mz_action_FiveTowerFarCrossMultiOneSmallZero (isoBack : Bool) (v : Fin 7) : Move :=
  ![.fwd, .bwd, if isoBack then .bwd else .fwd, .stay, .stay, .bwd, .fwd] v

/-- Whether the stay views must be swapped: `true` exactly when `v = 3` and `right = true`, or `v = 4` and `right = false`. Here `right = true` means `alg` stays on view `4` and `right = false` means it stays on view `3` (the two adjacent views of `hadj`), so the flip replaces the view whose move is not pinned down by the one on which `alg` stays. -/
def mz_stay_flip_FiveTowerFarCrossMultiOneSmallZero (right : Bool) (v : Fin 7) : Bool :=
  decide ((v = 3 ∧ right = true) ∨ (v = 4 ∧ right = false))

/-- The view actually shown to block `g` in epoch `r`: the view `mz_view_id r g`, except that when `mz_stay_flip right` holds for it, view `3` and view `4` are exchanged. By `mz_pattern_stay` the result is never view `3` when `right = true`, nor view `4` when `right = false`: never the adjacent view whose move is not pinned down by the stay hypothesis. -/
def mz_pattern_FiveTowerFarCrossMultiOneSmallZero (right : Bool) (r : Fin 4) (g : Fin 8) : Fin 7 :=
  let v := mz_view_id_FiveTowerFarCrossMultiOneSmallZero r g
  if mz_stay_flip_FiveTowerFarCrossMultiOneSmallZero right v then (if v = 3 then 4 else 3) else v

/-- The orientation of block `g` in epoch `r` (a `Bool`, read through `sign`): `mz_base_orient r g`, negated when `mz_stay_flip right` holds for its view, and negated again when the view is `2` and `isoBack` is `true`. It makes the view seen by the block equal to `mz_pattern right r g`. -/
def mz_orient_FiveTowerFarCrossMultiOneSmallZero (isoBack right : Bool) (r : Fin 4) (g : Fin 8) : Bool :=
  let v := mz_view_id_FiveTowerFarCrossMultiOneSmallZero r g
  (mz_base_orient_FiveTowerFarCrossMultiOneSmallZero r g != mz_stay_flip_FiveTowerFarCrossMultiOneSmallZero right v) != (v == 2 && isoBack)

/-- The bulk blocks: the surplus robots of nodes 3 and 1. -/
abbrev mz_bulk_FiveTowerFarCrossMultiOneSmallZero (g : Fin 8) : Prop := g = 5 ∨ g = 7

/-- The node of block `b` while block `g` is active in epoch `r`. -/
def mz_cur_FiveTowerFarCrossMultiOneSmallZero (r : Fin 4) (g b : Fin 8) : ZMod 5 :=
  if b < g then mz_nodes_FiveTowerFarCrossMultiOneSmallZero (mz_next_FiveTowerFarCrossMultiOneSmallZero r) b else mz_nodes_FiveTowerFarCrossMultiOneSmallZero r b

/-- The nodes held by the singleton blocks while block `g` is active in epoch `r`. -/
abbrev mz_occ_FiveTowerFarCrossMultiOneSmallZero (r : Fin 4) (g : Fin 8) (x : ZMod 5) : Prop :=
  ∃ b : Fin 8, ¬ mz_bulk_FiveTowerFarCrossMultiOneSmallZero b ∧ x = mz_cur_FiveTowerFarCrossMultiOneSmallZero r g b

/-- Finite check of the construction, for all `isoBack`, `right`, block `g` and epoch `r`, in four parts. (1) For every offset `z`, a node is occupied by a singleton block (`mz_occ`) exactly when `mz_view (mz_pattern right r g) z = 1`, read from `mz_nodes r g` in orientation `mz_orient isoBack right r g`. (2) The next node of block `g`, `mz_nodes (mz_next r) g`, is its current node moved by `mz_action isoBack (mz_pattern right r g)`. (3) Each bulk block `b` sits on an occupied node (`mz_occ r g (mz_cur r g b)`), and if `b = g` its destination is occupied too. (4) At least two distinct nodes are occupied. Proved by case split and `decide +kernel`. -/
private theorem mz_check (isoBack right : Bool) (g : Fin 8) :
    ∀ r : Fin 4,
    (∀ z : ZMod 5,
      mz_occ_FiveTowerFarCrossMultiOneSmallZero r g (mz_nodes_FiveTowerFarCrossMultiOneSmallZero r g + sign (mz_orient_FiveTowerFarCrossMultiOneSmallZero isoBack right r g) * z) ↔
        mz_view_FiveTowerFarCrossMultiOneSmallZero (mz_pattern_FiveTowerFarCrossMultiOneSmallZero right r g) z = 1) ∧
    mz_nodes_FiveTowerFarCrossMultiOneSmallZero (mz_next_FiveTowerFarCrossMultiOneSmallZero r) g =
      mz_nodes_FiveTowerFarCrossMultiOneSmallZero r g + sign (mz_orient_FiveTowerFarCrossMultiOneSmallZero isoBack right r g) *
        (mz_action_FiveTowerFarCrossMultiOneSmallZero isoBack (mz_pattern_FiveTowerFarCrossMultiOneSmallZero right r g)).delta ∧
    (∀ b : Fin 8, mz_bulk_FiveTowerFarCrossMultiOneSmallZero b → mz_occ_FiveTowerFarCrossMultiOneSmallZero r g (mz_cur_FiveTowerFarCrossMultiOneSmallZero r g b) ∧
      (b = g → mz_occ_FiveTowerFarCrossMultiOneSmallZero r g (mz_nodes_FiveTowerFarCrossMultiOneSmallZero (mz_next_FiveTowerFarCrossMultiOneSmallZero r) b))) ∧
    (∃ x y, x ≠ y ∧ mz_occ_FiveTowerFarCrossMultiOneSmallZero r g x ∧ mz_occ_FiveTowerFarCrossMultiOneSmallZero r g y) := by
  cases isoBack <;> cases right <;> fin_cases g <;> decide +kernel

private theorem mz_pattern_stay (right : Bool) (r : Fin 4) (g : Fin 8) :
    mz_pattern_FiveTowerFarCrossMultiOneSmallZero right r g ≠ if right then 3 else 4 := by
  revert r g
  cases right <;> decide +kernel

set_option maxHeartbeats 600000 in
theorem farCrossSmall_multiOneSmallZero (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (ha : (count (w.start alg.robots) 0) = 2)
    (hb : 2 ≤ (count (w.start alg.robots) 1)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hnSize, start⟩
  change n = 5 at h5
  subst n
  have hadj' : ∃ right : Bool, alg.move 5 (mz_view_FiveTowerFarCrossMultiOneSmallZero (if right then 4 else 3)) = .stay := by
    rcases hadj with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨right, hstay⟩ := hadj'
  have hiso : ∃ isoBack : Bool, alg.move 5 (mz_view_FiveTowerFarCrossMultiOneSmallZero 2) = mz_action_FiveTowerFarCrossMultiOneSmallZero isoBack 2 := by
    have h : alg.move 5 (mz_view_FiveTowerFarCrossMultiOneSmallZero 2) ≠ .stay := h3
    cases e : alg.move 5 (mz_view_FiveTowerFarCrossMultiOneSmallZero 2) with
    | stay => exact (h e).elim
    | fwd => exact ⟨false, rfl⟩
    | bwd => exact ⟨true, rfl⟩
  obtain ⟨isoBack, hiso⟩ := hiso
  have hmove (v : Fin 7) (h : v ≠ if right then 3 else 4) :
      alg.move 5 (mz_view_FiveTowerFarCrossMultiOneSmallZero v) = mz_action_FiveTowerFarCrossMultiOneSmallZero isoBack v := by
    cases right <;> fin_cases v
    all_goals first | exact h1 | exact h2 | exact hiso | exact hstay | exact hF2 | exact hF3 | exact (h rfl).elim
  let s := start alg.robots
  obtain ⟨a₁, a₂, ha12, hA⟩ := Finset.card_eq_two.mp ha
  have hA' (j : Fin alg.robots) : s j = 0 ↔ j = a₁ ∨ j = a₂ := by
    simpa using Iff.of_eq (congrArg (fun S : Finset (Fin alg.robots) => j ∈ S) hA)
  have ha₁ : s a₁ = 0 := (hA' a₁).2 (Or.inl rfl)
  have ha₂ : s a₂ = 0 := (hA' a₂).2 (Or.inr rfl)
  obtain ⟨b₁, hb₁S, b₂, hb₂S, hb12⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two hb)
  have hb₁ : s b₁ = 1 := (Finset.mem_filter.mp hb₁S).2
  have hb₂ : s b₂ = 1 := (Finset.mem_filter.mp hb₂S).2
  obtain ⟨c₁, c₂, hc12, hc₁, hc₂⟩ := hc
  change s c₁ = 3 at hc₁
  change s c₂ = 3 at hc₂
  have hdiff {i j : Fin alg.robots} {x y : ZMod 5}
      (hi : s i = x) (hj : s j = y) (hxy : x ≠ y) : i ≠ j := by
    intro he
    exact hxy (hi.symm.trans (he ▸ hj))
  let grp : Fin alg.robots → Fin 8 := fun j =>
    if j = a₁ then 0 else if j = c₁ then 1 else if j = b₁ then 2 else if j = c₂ then 3
    else if j = a₂ then 4 else if j = b₂ then 6 else if s j = 1 then 7 else 5
  have hgrp0 (j : Fin alg.robots) : mz_nodes_FiveTowerFarCrossMultiOneSmallZero 0 (grp j) = s j := by
    unfold grp
    split_ifs with e1 e2 e3 e4 e5 e6 e7
    · rw [e1, ha₁]; rfl
    · rw [e2, hc₁]; rfl
    · rw [e3, hb₁]; rfl
    · rw [e4, hc₂]; rfl
    · rw [e5, ha₂]; rfl
    · rw [e6, hb₂]; rfl
    · rw [e7]; rfl
    · rcases hn.1 j with h | h | h
      · rcases (hA' j).1 h with h' | h'
        · exact (e1 h').elim
        · exact (e5 h').elim
      · exact (e7 h).elim
      · change (3 : ZMod 5) = s j
        exact h.symm
  have g0 (l : Fin alg.robots) (hl : grp l = 0) : l = a₁ := by
    unfold grp at hl
    split_ifs at hl <;> first | assumption | exact absurd hl (by decide)
  have g1 (l : Fin alg.robots) (hl : grp l = 1) : l = c₁ := by
    unfold grp at hl
    split_ifs at hl <;> first | assumption | exact absurd hl (by decide)
  have g2 (l : Fin alg.robots) (hl : grp l = 2) : l = b₁ := by
    unfold grp at hl
    split_ifs at hl <;> first | assumption | exact absurd hl (by decide)
  have g3 (l : Fin alg.robots) (hl : grp l = 3) : l = c₂ := by
    unfold grp at hl
    split_ifs at hl <;> first | assumption | exact absurd hl (by decide)
  have g4 (l : Fin alg.robots) (hl : grp l = 4) : l = a₂ := by
    unfold grp at hl
    split_ifs at hl <;> first | assumption | exact absurd hl (by decide)
  have g6 (l : Fin alg.robots) (hl : grp l = 6) : l = b₂ := by
    unfold grp at hl
    split_ifs at hl <;> first | assumption | exact absurd hl (by decide)
  have hsingle (i j : Fin alg.robots) (he : grp i = grp j)
      (h : ¬ mz_bulk_FiveTowerFarCrossMultiOneSmallZero (grp j)) : i = j := by
    have hg : grp j = 0 ∨ grp j = 1 ∨ grp j = 2 ∨ grp j = 3 ∨ grp j = 4 ∨ grp j = 6 :=
      (show ∀ g : Fin 8, ¬ mz_bulk_FiveTowerFarCrossMultiOneSmallZero g →
        g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 6 by decide) _ h
    rcases hg with e | e | e | e | e | e
    · exact (g0 i (he.trans e)).trans (g0 j e).symm
    · exact (g1 i (he.trans e)).trans (g1 j e).symm
    · exact (g2 i (he.trans e)).trans (g2 j e).symm
    · exact (g3 i (he.trans e)).trans (g3 j e).symm
    · exact (g4 i (he.trans e)).trans (g4 j e).symm
    · exact (g6 i (he.trans e)).trans (g6 j e).symm
  have h03 : (0 : ZMod 5) ≠ 3 := by decide
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  have h13 : (1 : ZMod 5) ≠ 3 := by decide
  have hwit : ∀ g : Fin 8, ¬ mz_bulk_FiveTowerFarCrossMultiOneSmallZero g → ∃ j, grp j = g := by
    have w0 : grp a₁ = 0 := by simp [grp]
    have w1 : grp c₁ = 1 := by simp [grp, hdiff hc₁ ha₁ (Ne.symm h03)]
    have w2 : grp b₁ = 2 := by
      simp [grp, hdiff hb₁ ha₁ (Ne.symm h01), hdiff hb₁ hc₁ h13]
    have w3 : grp c₂ = 3 := by
      simp [grp, hdiff hc₂ ha₁ (Ne.symm h03), hc12.symm, hdiff hc₂ hb₁ (Ne.symm h13)]
    have w4 : grp a₂ = 4 := by
      simp [grp, ha12.symm, hdiff ha₂ hc₁ h03, hdiff ha₂ hb₁ h01, hdiff ha₂ hc₂ h03]
    have w6 : grp b₂ = 6 := by
      simp [grp, hdiff hb₂ ha₁ (Ne.symm h01), hdiff hb₂ hc₁ h13, hb12.symm,
        hdiff hb₂ hc₂ h13, hdiff hb₂ ha₂ (Ne.symm h01)]
    intro g hg
    fin_cases g
    · exact ⟨a₁, w0⟩
    · exact ⟨c₁, w1⟩
    · exact ⟨b₁, w2⟩
    · exact ⟨c₂, w3⟩
    · exact ⟨a₂, w4⟩
    · exact (hg (Or.inl rfl)).elim
    · exact ⟨b₂, w6⟩
    · exact (hg (Or.inr rfl)).elim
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
  let phase (t : ℕ) := mz_phase_FiveTowerFarCrossMultiOneSmallZero (t / alg.robots)
  let pos (t : ℕ) (j : Fin alg.robots) := mz_nodes_FiveTowerFarCrossMultiOneSmallZero (mz_phase_FiveTowerFarCrossMultiOneSmallZero (f t j)) (grp j)
  let orient (t : ℕ) (j : Fin alg.robots) := mz_orient_FiveTowerFarCrossMultiOneSmallZero isoBack right (phase t) (grp j)
  have hcur (t : ℕ) : pos t (act t) = mz_nodes_FiveTowerFarCrossMultiOneSmallZero (phase t) (grp (act t)) := by
    simp only [pos, phase, f_self]
  have hposcur (t : ℕ) (j : Fin alg.robots)
      (hd : grp j ≠ grp (act t) ∨ f t j = t / alg.robots) :
      pos t j = mz_cur_FiveTowerFarCrossMultiOneSmallZero (phase t) (grp (act t)) (grp j) := by
    rcases lt_trichotomy (grp j) (grp (act t)) with h | h | h
    · simp only [pos, phase, mz_cur_FiveTowerFarCrossMultiOneSmallZero, f_lt t j h, mz_phase_succ, h, ↓reduceIte]
    · have hf : f t j = t / alg.robots := by
        rcases hd with hd | hd
        · exact (hd h).elim
        · exact hd
      have hn : ¬ grp j < grp (act t) := by rw [h]; exact lt_irrefl _
      simp only [pos, phase, mz_cur_FiveTowerFarCrossMultiOneSmallZero, hf, hn, ↓reduceIte]
    · have hn : ¬ grp j < grp (act t) := not_lt.mpr h.le
      simp only [pos, phase, mz_cur_FiveTowerFarCrossMultiOneSmallZero, f_gt t j h, hn, ↓reduceIte]
  have hocc (t : ℕ) (x : ZMod 5) :
      (∃ j, pos t j = x) ↔ mz_occ_FiveTowerFarCrossMultiOneSmallZero (phase t) (grp (act t)) x := by
    have hchk := mz_check isoBack right (grp (act t)) (phase t)
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hsp : grp j = grp (act t) ∧ f t j = t / alg.robots + 1
      · by_cases hbk : mz_bulk_FiveTowerFarCrossMultiOneSmallZero (grp j)
        · have hp : pos t j = mz_nodes_FiveTowerFarCrossMultiOneSmallZero (mz_next_FiveTowerFarCrossMultiOneSmallZero (phase t)) (grp j) := by
            simp only [pos, phase, hsp.2, mz_phase_succ]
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
        by_cases hbk : mz_bulk_FiveTowerFarCrossMultiOneSmallZero (grp j)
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
    have hz : mz_phase_FiveTowerFarCrossMultiOneSmallZero 0 = 0 := by decide
    simpa only [pos, hf, hz, s] using hgrp0 j
  · intro t j hj
    have hj' : j = act t := Set.mem_singleton_iff.mp hj
    subst j
    rw [hm]
    let r := phase t
    let g := grp (act t)
    let v := mz_pattern_FiveTowerFarCrossMultiOneSmallZero right r g
    have hchk := mz_check isoBack right g r
    have hv : view .none (pos t) (mz_nodes_FiveTowerFarCrossMultiOneSmallZero r g) (orient t (act t)) = mz_view_FiveTowerFarCrossMultiOneSmallZero v := by
      refine (cv_view_of _ _ _ (fun z => mz_view_FiveTowerFarCrossMultiOneSmallZero v z = 1) (fun z =>
        (hocc t _).trans (hchk.1 z))).trans ?_
      funext z
      rcases mz_binary v z with h | h <;> simp [h]
    unfold dest
    rw [hcur t, hv, hmove v (mz_pattern_stay right r g)]
    change mz_nodes_FiveTowerFarCrossMultiOneSmallZero (mz_phase_FiveTowerFarCrossMultiOneSmallZero (f (t + 1) (act t))) g = _
    rw [f_next, f_self, mz_phase_succ]
    exact hchk.2.1
  · intro t j hj
    have hj' : j ≠ act t := fun he => hj (Set.mem_singleton_iff.mpr he)
    simp only [pos, f_idle t j hj']
  · intro t hg
    obtain ⟨x, y, hxy, hx, hy⟩ := (mz_check isoBack right (grp (act t)) (phase t)).2.2.2
    obtain ⟨j, hj⟩ := (hocc t x).2 hx
    obtain ⟨l, hl⟩ := (hocc t y).2 hy
    exact hxy (hj.symm.trans ((hg j l).trans hl))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
