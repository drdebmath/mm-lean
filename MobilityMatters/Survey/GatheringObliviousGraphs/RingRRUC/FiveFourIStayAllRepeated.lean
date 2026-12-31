module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
| Source | Lean theorem | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6), all four occupied nodes repeated | `fiveFour_iStayAllRepeated` | PROVED (CONDITIONAL: the stated rule profile) |

Use signed offsets from the hole. Select one robot at offset 1, one at offset 3, and
two at offset 4. Activate the residual block at 4, the residual block at 3, the
residual block at 1, the block at 2, then the four selected robots in that order.
The table extends the schedule for a singleton at offset 3 by activating its
residual block while those robots can stay. From epoch 3 every activation moves
one node in the signed direction. Each move by a block of arbitrary size enters
an occupied node, so these activations preserve the views within the block.
-/

/-!
Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_iStayAllRepeated` → PROVED (CONDITIONAL: the stated rule profile).
One hole of a 5-ring, no multiplicity detection, round-robin scheduling, case `I` stays.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Group offsets at the start of epochs 0 through 3. -/
def ar_table : Fin 8 → Fin 4 → ZMod 5 :=
  ![![4, 3, 3, 3], ![3, 3, 3, 3], ![1, 2, 3, 3], ![2, 2, 3, 3],
    ![1, 2, 3, 3], ![3, 3, 2, 3], ![4, 0, 4, 4], ![4, 4, 0, 1]]

/-- Orientation of the active robot of group `g : Fin 8` at schedule position `i : Fin 4`: `ar_orient g i : Bool` is the flag that `ar_check` pairs with `sign` to turn local view offsets into signed offsets from the hole. -/
def ar_orient : Fin 8 → Fin 4 → Bool :=
  ![![false, true, true, false], ![false, true, true, false], ![true, true, true, false],
    ![true, true, true, false], ![true, true, true, false], ![false, false, true, false],
    ![true, false, false, false], ![false, true, true, true]]

/-- View selector: `ar_viewIndex g i : Fin 6` is the index into `ar_view` (and `ar_move`) of the view seen by the active robot of group `g : Fin 8` at position `i : Fin 4`. -/
def ar_viewIndex : Fin 8 → Fin 4 → Fin 6 :=
  ![![0, 1, 1, 4], ![1, 1, 1, 4], ![0, 0, 1, 4], ![1, 0, 1, 4],
    ![0, 0, 1, 4], ![2, 3, 0, 4], ![3, 0, 2, 5], ![1, 3, 3, 3]]

/-- The six views used by the schedule: `ar_view e z : ℕ` is the multiplicity-free view `e : Fin 6` at the local offset `z : ZMod 5`, equal to `1` if a node is occupied there and `0` otherwise. They are the views that the rule hypotheses of `fiveFour_iStayAllRepeated` constrain. -/
def ar_view : Fin 6 → ZMod 5 → ℕ :=
  ![fun z => if z = -1 then 0 else 1,
    fun z => if z = -2 then 0 else 1,
    fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0,
    fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0,
    fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0,
    fun z => if z = 0 ∨ z = -2 then 1 else 0]

/-- The move prescribed to view `e : Fin 6`: `ar_move e : Move` lists, for each view of `ar_view`, the move forced by the stated rule profile (`.fwd`, `.stay` or `.bwd`). -/
def ar_move : Fin 6 → Move := ![.fwd, .stay, .stay, .fwd, .bwd, .bwd]

/-- Successor of a schedule position: `ar_next i : Fin 4` advances the epoch position `i`, moving `0 → 1 → 2 → 3` and staying at `3`. -/
def ar_next : Fin 4 → Fin 4 := ![1, 2, 3, 3]

/-- Rotation increment of a schedule position: `ar_turn i : ZMod 5` is `1` when `i = 3` (every activation from epoch 3 moves one node in the signed direction) and `0` otherwise. -/
def ar_turn (i : Fin 4) : ZMod 5 := if i = 3 then 1 else 0

/-- Schedule state after `m : ℕ` epochs: `ar_state m : Fin 4 × ZMod 5` is the pair of the epoch position and the accumulated rotation offset, starting at `(0, 0)` and updated with `ar_next` and `ar_turn`. -/
def ar_state : ℕ → Fin 4 × ZMod 5
  | 0 => (0, 0)
  | m + 1 => (ar_next (ar_state m).1, (ar_state m).2 + ar_turn (ar_state m).1)

/-- Offset of group `g : Fin 8` before its activation in state `s : Fin 4 × ZMod 5`: `ar_here g s` is `ar_table g s.1 + s.2`, the tabulated offset plus the accumulated rotation. -/
def ar_here (g : Fin 8) (s : Fin 4 × ZMod 5) : ZMod 5 :=
  ar_table g s.1 + s.2

/-- Offset of group `g : Fin 8` after its activation in state `s : Fin 4 × ZMod 5`: `ar_after g s` is `ar_table g (ar_next s.1) + (s.2 + ar_turn s.1)`, i.e. the offset `ar_here g` would have in the successor state. -/
def ar_after (g : Fin 8) (s : Fin 4 × ZMod 5) : ZMod 5 :=
  ar_table g (ar_next s.1) + (s.2 + ar_turn s.1)

/-- Offset of group `g : Fin 8` after `m : ℕ` of its own activations: `ar_val g m` is `ar_here g (ar_state m)`. -/
def ar_val (g : Fin 8) (m : ℕ) : ZMod 5 := ar_here g (ar_state m)

/-- One more activation of group `g : Fin 8` moves its offset from `ar_val g m` to `ar_after g (ar_state m)`, i.e. `ar_val g (m + 1) = ar_after g (ar_state m)`. It holds by `rfl`. -/
private theorem ar_val_succ (g : Fin 8) (m : ℕ) :
    ar_val g (m + 1) = ar_after g (ar_state m) := rfl

/-- Before any activation the offset of group `g : Fin 8` is the table entry: `ar_val g 0 = ar_table g 0`, since the rotation component of `ar_state 0` is `0`. -/
private theorem ar_val_zero (g : Fin 8) : ar_val g 0 = ar_table g 0 := add_zero _

/-- Group 0 can be empty. The current group is always represented by the active robot. -/
abbrev ar_occ (g : Fin 8) (s : Fin 4 × ZMod 5) (x : ZMod 5) : Prop :=
  x = ar_here g s ∨ ∃ j : Fin 8, j ≠ 0 ∧
    x = if j < g then ar_after j s else ar_here j s


set_option maxRecDepth 100000 in
/-- Check the local views, moves, and occupied targets of the blocks against the table. -/
private theorem ar_check : ∀ (g : Fin 8) (i : Fin 4) (a : ZMod 5),
    (∀ z, ar_occ g (i, a) (ar_here g (i, a) + sign (ar_orient g i) * z) ↔
      ar_view (ar_viewIndex g i) z = 1) ∧
    ar_after g (i, a) = ar_here g (i, a) + sign (ar_orient g i) * (ar_move (ar_viewIndex g i)).delta ∧
    (g.val < 4 → ar_occ g (i, a) (ar_after g (i, a))) ∧
    (g ≠ 0 → ar_occ g (i, a) (ar_after 0 (i, a))) ∧
    (∃ x x', x ≠ x' ∧ ar_occ g (i, a) x ∧ ar_occ g (i, a) x') := by
  decide +kernel

private theorem ar_binary : ∀ e z, ar_view e z = 0 ∨ ar_view e z = 1 := by decide +kernel

private theorem ar_singleton : ∀ g : Fin 8, ¬ g.val < 4 →
    g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by decide

/-- The four occupied nodes have all four nodes repeated. -/
theorem fiveFour_iStayAllRepeated (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots)
    (y : ZMod w.n) (b : Bool)
    (hh : ∀ j, w.start alg.robots j ≠ y)
    (hpop : ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd)
    (hT' : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)
    (hD : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (hD' : alg.move w.n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd)
    (hS : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hV : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd)
    (hV' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd)
    (hEf : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd)
    (hW : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hI : alg.move w.n (fun z => if z = -2 then 0 else 1) = .stay)
    (h1 : ¬ Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 1})
    (h2 : ¬ Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 2})
    (h3 : ¬ Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 3})
    (h4 : ¬ Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 4}) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨n, hn, start⟩ := w
  change n = 5 at h5
  subst n
  have hmove : ∀ e : Fin 6, alg.move 5 (ar_view e) = ar_move e := by
    intro e
    fin_cases e
    exacts [h0, hI, hS, hEf, hV', hD']
  have hkpos : 0 < alg.robots := by omega
  have hk1 : 1 < alg.robots := by omega
  have hsb : (sign b : ZMod 5) * sign b = 1 := sign_mul_self b
  let s : Fin alg.robots → ZMod 5 := fun j => sign b * (start alg.robots j - y)
  have hstart (j : Fin alg.robots) : start alg.robots j = y + sign b * s j := by
    show _ = y + sign b * (sign b * (start alg.robots j - y))
    linear_combination (y - start alg.robots j) * hsb
  have hs0 (j : Fin alg.robots) : s j ≠ 0 := by
    intro h
    apply hh j
    change start alg.robots j = y
    rw [hstart j, h, mul_zero, add_zero]
  have repeated (x : ZMod 5)
      (h : ¬ Set.Subsingleton {j : Fin alg.robots | start alg.robots j = y + sign b * x}) :
      ∃ i j : Fin alg.robots, i ≠ j ∧ s i = x ∧ s j = x := by
    simp only [Set.Subsingleton, not_forall] at h
    obtain ⟨i, hi, j, hj, hij⟩ := h
    have offset (r : Fin alg.robots) (hr : start alg.robots r = y + sign b * x) : s r = x := by
      change sign b * (start alg.robots r - y) = x
      rw [hr]
      linear_combination x * hsb
    exact ⟨i, j, hij, offset i hi, offset j hj⟩
  obtain ⟨a₁, a₂, ha, ha₁, ha₂⟩ := repeated 1 h1
  obtain ⟨jB, _, _, hjB, _⟩ := repeated 2 h2
  obtain ⟨c₁, c₂, hc, hc₁, hc₂⟩ := repeated 3 h3
  obtain ⟨d₁, d₂, hd, hd₁, hd₂⟩ := repeated 4 h4
  have nodes : ∀ p : ZMod 5, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by decide
  have hneq (i j : Fin alg.robots) (h : s i ≠ s j) : i ≠ j := fun e => h (by rw [e])
  let grp : Fin alg.robots → Fin 8 := fun j =>
    if j = a₂ then 4 else if j = c₂ then 5 else if j = d₁ then 6 else if j = d₂ then 7
    else if s j = 3 then 1 else if s j = 1 then 2 else if s j = 2 then 3 else 0
  have hgrp0 (j : Fin alg.robots) : ar_table (grp j) 0 = s j := by
    unfold grp
    split_ifs with e1 e2 e3 e4 e5 e6 e7
    · rw [e1, ha₂]
      rfl
    · rw [e2, hc₂]
      rfl
    · rw [e3, hd₁]
      rfl
    · rw [e4, hd₂]
      rfl
    · rw [e5]
      rfl
    · rw [e6]
      rfl
    · rw [e7]
      rfl
    · rcases nodes (s j) with h | h | h | h | h
      · exact absurd h (hs0 j)
      · exact absurd h e6
      · exact absurd h e7
      · exact absurd h e5
      · rw [h]
        rfl
  have hinj (i j : Fin alg.robots) (h : grp i = grp j) (hh : ¬ (grp j).val < 4) : i = j := by
    have only4 (r : Fin alg.robots) (hr : grp r = 4) : r = a₂ := by
      by_contra he
      unfold grp at hr
      split_ifs at hr <;> exact absurd hr (by decide)
    have only5 (r : Fin alg.robots) (hr : grp r = 5) : r = c₂ := by
      by_contra he
      unfold grp at hr
      split_ifs at hr <;> exact absurd hr (by decide)
    have only6 (r : Fin alg.robots) (hr : grp r = 6) : r = d₁ := by
      by_contra he
      unfold grp at hr
      split_ifs at hr <;> exact absurd hr (by decide)
    have only7 (r : Fin alg.robots) (hr : grp r = 7) : r = d₂ := by
      by_contra he
      unfold grp at hr
      split_ifs at hr <;> exact absurd hr (by decide)
    rcases ar_singleton _ hh with e | e | e | e
    · exact (only4 i (h.trans e)).trans (only4 j e).symm
    · exact (only5 i (h.trans e)).trans (only5 j e).symm
    · exact (only6 i (h.trans e)).trans (only6 j e).symm
    · exact (only7 i (h.trans e)).trans (only7 j e).symm
  have hwit : ∀ g : Fin 8, g ≠ 0 → ∃ j, grp j = g := by
    have g1 : grp c₁ = 1 := by
      unfold grp
      rw [ite_eq_right (hneq _ _ (by rw [hc₁, ha₂]; decide)), ite_eq_right hc,
        ite_eq_right (hneq _ _ (by rw [hc₁, hd₁]; decide)),
        ite_eq_right (hneq _ _ (by rw [hc₁, hd₂]; decide)), ite_eq_left hc₁]
    have g2 : grp a₁ = 2 := by
      unfold grp
      rw [ite_eq_right ha, ite_eq_right (hneq _ _ (by rw [ha₁, hc₂]; decide)),
        ite_eq_right (hneq _ _ (by rw [ha₁, hd₁]; decide)),
        ite_eq_right (hneq _ _ (by rw [ha₁, hd₂]; decide)), ite_eq_right (by rw [ha₁]; decide),
        ite_eq_left ha₁]
    have g3 : grp jB = 3 := by
      unfold grp
      rw [ite_eq_right (hneq _ _ (by rw [hjB, ha₂]; decide)),
        ite_eq_right (hneq _ _ (by rw [hjB, hc₂]; decide)),
        ite_eq_right (hneq _ _ (by rw [hjB, hd₁]; decide)),
        ite_eq_right (hneq _ _ (by rw [hjB, hd₂]; decide)), ite_eq_right (by rw [hjB]; decide),
        ite_eq_right (by rw [hjB]; decide), ite_eq_left hjB]
    have g4 : grp a₂ = 4 := by simp [grp]
    have g5 : grp c₂ = 5 := by
      unfold grp
      rw [ite_eq_right (hneq _ _ (by rw [hc₂, ha₂]; decide)), ite_eq_left rfl]
    have g6 : grp d₁ = 6 := by
      unfold grp
      rw [ite_eq_right (hneq _ _ (by rw [hd₁, ha₂]; decide)),
        ite_eq_right (hneq _ _ (by rw [hd₁, hc₂]; decide)), ite_eq_left rfl]
    have g7 : grp d₂ = 7 := by
      unfold grp
      rw [ite_eq_right (hneq _ _ (by rw [hd₂, ha₂]; decide)),
        ite_eq_right (hneq _ _ (by rw [hd₂, hc₂]; decide)), ite_eq_right hd.symm, ite_eq_left rfl]
    intro g hg
    have : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by
      revert g
      decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨c₁, g1⟩, ⟨a₁, g2⟩, ⟨jB, g3⟩, ⟨a₂, g4⟩, ⟨c₂, g5⟩, ⟨d₁, g6⟩, ⟨d₂, g7⟩]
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
  let q (t : ℕ) (j : Fin alg.robots) : ZMod 5 := ar_val (grp j) (f t j)
  let u (t : ℕ) (j : Fin alg.robots) : Bool := ar_orient (grp j) (ar_state (f t j)).1
  let pos (t : ℕ) (j : Fin alg.robots) : ZMod 5 := y + sign b * q t j
  let orient (t : ℕ) (j : Fin alg.robots) : Bool := b == u t j
  let state (t : ℕ) := ar_state (t / alg.robots)
  have hocc (t : ℕ) (x : ZMod 5) : (∃ j, q t j = x) ↔ ar_occ (grp (act t)) (state t) x := by
    have hchk := ar_check (grp (act t)) (state t).1 (state t).2
    constructor
    · rintro ⟨j, rfl⟩
      change ar_occ _ _ (ar_val (grp j) (f t j))
      rcases lt_trichotomy (grp j) (grp (act t)) with h | h | h
      · rw [f_lt t j h, ar_val_succ]
        by_cases hz : grp j = 0
        · rw [hz]
          exact hchk.2.2.2.1 (fun e => by rw [e] at h; exact absurd h (Fin.not_lt_zero _))
        · exact Or.inr ⟨grp j, hz, by rw [ite_eq_left h]⟩
      · rcases f_cases t j with hf | hf
        · rw [hf, h]
          exact Or.inl rfl
        · by_cases hlow : (grp (act t)).val < 4
          · rw [hf, ar_val_succ, h]
            exact hchk.2.2.1 hlow
          · rw [hinj j (act t) h hlow, f_self] at hf
            omega
      · rw [f_gt t j h]
        refine Or.inr ⟨grp j, fun e => ?_, by rw [ite_eq_right (lt_asymm h)]; rfl⟩
        rw [e] at h
        exact absurd h (Fin.not_lt_zero _)
    · rintro (hx | ⟨g, hg, hx⟩)
      · refine ⟨act t, ?_⟩
        change ar_val (grp (act t)) (f t (act t)) = x
        rw [f_self, hx]
        rfl
      · obtain ⟨j, hj⟩ := hwit g hg
        rcases lt_trichotomy g (grp (act t)) with h | h | h
        · refine ⟨j, ?_⟩
          change ar_val (grp j) (f t j) = x
          rw [f_lt t j (hj ▸ h), ar_val_succ, hj, hx, ite_eq_left h]
        · refine ⟨act t, ?_⟩
          change ar_val (grp (act t)) (f t (act t)) = x
          rw [f_self, hx, h, ite_eq_right (lt_irrefl _)]
          rfl
        · refine ⟨j, ?_⟩
          change ar_val (grp j) (f t j) = x
          rw [f_gt t j (hj ▸ h), hj, hx, ite_eq_right (lt_asymm h)]
          rfl
  have affine_eq (x z : ZMod 5) :
      y + sign b * x = y + sign b * z ↔ x = z := by
    constructor
    · intro he
      linear_combination (sign b : ZMod 5) * he - (x - z) * hsb
    · rintro rfl
      rfl
  have step (t : ℕ) (p : ZMod 5) (hp : q t (act t) = p) (uu : Bool) (hu : u t (act t) = uu)
      (V : ZMod 5 → ℕ) (mv : Move) (hmv : alg.move 5 V = mv)
      (hV01 : ∀ z, V z = 0 ∨ V z = 1)
      (hP : ∀ z, (∃ j, q t j = p + sign uu * z) ↔ V z = 1)
      (hnext : q (t + 1) (act t) = p + sign uu * mv.delta) :
      pos (t + 1) (act t) = dest .none alg (pos t) (orient t (act t)) (act t) := by
    have hpos : pos t (act t) = y + sign b * p := by
      change y + sign b * q t (act t) = _
      rw [hp]
    have hor : orient t (act t) = (b == uu) := congrArg (fun u => b == u) hu
    have hVeq : (fun z => if V z = 1 then 1 else 0) = V := by
      funext z
      rcases hV01 z with h | h <;> simp [h]
    have hv : view .none (pos t) (y + sign b * p) (b == uu) = V := by
      refine (cv_view_of (pos t) (y + sign b * p) (b == uu) (fun z => V z = 1) ?_).trans hVeq
      intro z
      change (∃ j, pos t j = y + sign b * p + sign (b == uu) * z) ↔ V z = 1
      rw [← hP z, sign_beq]
      have hcoord : y + sign b * p + sign b * sign uu * z = y + sign b * (p + sign uu * z) := by ring
      simp only [hcoord, pos, affine_eq]
    unfold dest
    rw [hor, hpos, hv, hmv, sign_beq]
    change y + sign b * q (t + 1) (act t) = _
    rw [hnext]
    ring
  refine ⟨{ pos := pos
            active := cv_sched alg.robots hkpos π
            orient := orient
            start := ?_
            step_active := ?_
            step_idle := ?_
            sched := by
              rw [hs, ho]
              exact cv_sched_ok alg.robots hkpos π },
    not_gathers_of_forall ?_⟩
  · funext j
    have hf : f 0 j = 0 := by simp [f, cv_flips]
    change y + sign b * ar_val (grp j) (f 0 j) = start alg.robots j
    rw [hf, ar_val_zero, hgrp0, hstart j]
  · intro t j hj
    have hj' : j = act t := Set.mem_singleton_iff.mp hj
    subst hj'
    rw [hm]
    have hchk := ar_check (grp (act t)) (state t).1 (state t).2
    exact step t _ (by change ar_val _ (f t (act t)) = _; rw [f_self]; rfl) _
      (by change ar_orient _ (ar_state (f t (act t))).1 = _; rw [f_self])
      _ _ (hmove _) (ar_binary _) (fun z => (hocc t _).trans (hchk.1 z))
      (by
        change ar_val _ (f (t + 1) (act t)) = _
        rw [f_next, f_self, ar_val_succ]
        exact hchk.2.1)
  · intro t j hj
    have hj' : j ≠ act t := fun he => hj (Set.mem_singleton_iff.mpr he)
    change y + sign b * ar_val (grp j) (f (t + 1) j) = y + sign b * ar_val (grp j) (f t j)
    rw [f_idle t j hj']
  · intro t hg
    have hchk := ar_check (grp (act t)) (state t).1 (state t).2
    obtain ⟨x, x', hxx, hx, hx'⟩ := hchk.2.2.2.2
    obtain ⟨j, hj⟩ := (hocc t x).2 hx
    obtain ⟨j', hj'⟩ := (hocc t x').2 hx'
    apply hxx
    rw [← hj, ← hj']
    exact (affine_eq _ _).mp (hg j j')

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
