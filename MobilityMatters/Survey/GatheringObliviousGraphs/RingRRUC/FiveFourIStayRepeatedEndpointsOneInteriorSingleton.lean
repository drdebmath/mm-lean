module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_iStayRepeatedEndpointsOneInteriorSingleton` → PROVED (CONDITIONAL: the rule hypotheses in the statement).
One hole of a 5-ring, no multiplicity detection, round-robin scheduling, case `I` stays.

| Source | Lean theorem | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6), specified profile and rule branches | `fiveFour_iStayRepeatedEndpointsOneInteriorSingleton` | PROVED (CONDITIONAL: the rule hypotheses in the statement) |

Pick one robot from offset 1 and two distinct robots from offset 4. The activation order
is the remaining robots at 4, those remaining at 1, the block at 2, the chosen robot at 1,
the singleton at 3, then the two chosen robots at 4. The table gives each block's offsets
through the first three passes of the permutation. After that every activation advances
one node in the signed direction. A block with several robots stays or enters an already
occupied node, so partial progress through such a block preserves the table's occupied
offsets.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Base offsets indexed by group `g : Fin 7` and phase `i : Fin 4`. For `i.val < 3` these are the offsets used directly by `rsi_V`; column `3` is the base from which `rsi_V` advances by `m - 3` in later passes. -/
def rsi_T : Fin 7 → Fin 4 → ZMod 5 :=
  ![![4, 3, 3, 3], ![1, 2, 3, 3], ![2, 2, 3, 3], ![1, 2, 3, 3], ![3, 3, 2, 3], ![4, 0, 4, 4],
    ![4, 4, 0, 1]]

/-- The offset of group `g` at phase `i` with parameter `m : ZMod 5`. If `i.val < 3` it is `rsi_T g i`; otherwise it is `rsi_T g 3 + m - 3`, advancing one node per later pass from the third-phase base. -/
def rsi_V (g : Fin 7) (i : Fin 4) (m : ZMod 5) : ZMod 5 :=
  if i.val < 3 then rsi_T g i else rsi_T g 3 + m - 3

/-- The phase after `i : Fin 4`, with value `min (i.val + 1) 3`, so the phase saturates at `3`. -/
def rsi_next (i : Fin 4) : Fin 4 := ⟨min (i.val + 1) 3, by omega⟩

/-- Table of Boolean sign flags indexed by group `g : Fin 7` and phase `i : Fin 4`. The flag is used through `sign (rsi_U g i)` to orient views and moves in `rsi_check`. -/
def rsi_U : Fin 7 → Fin 4 → Bool :=
  ![![false, true, true, false], ![true, true, true, false], ![true, true, true, false],
    ![true, true, true, false], ![false, false, true, false], ![false, false, false, false],
    ![false, false, false, false]]

/-- Table selecting, for group `g : Fin 7` and phase `i : Fin 4`, the index `e : Fin 7` of the local view pattern `rsi_pat e` and move `rsi_move e` used at that activation. -/
def rsi_H : Fin 7 → Fin 4 → Fin 7 :=
  ![![0, 1, 1, 5], ![0, 0, 1, 5], ![1, 0, 1, 5], ![0, 0, 1, 5], ![2, 3, 0, 5], ![4, 0, 2, 6],
    ![1, 4, 4, 4]]

/-- Local view pattern for index `e : Fin 7`: a function `ZMod 5 → ℕ` giving `1` when the relative offset `z` is occupied in that view and `0` otherwise. -/
def rsi_pat : Fin 7 → ZMod 5 → ℕ :=
  ![fun z => if z = -1 then 0 else 1,
    fun z => if z = -2 then 0 else 1,
    fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0,
    fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0,
    fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0,
    fun z => if z = 0 ∨ z = -2 then 1 else 0]

/-- The move associated with view-pattern index `e : Fin 7`: `.fwd`, `.stay`, `.stay`, `.fwd`, `.bwd`, `.bwd`, `.bwd` in index order. -/
def rsi_move : Fin 7 → Move := ![.fwd, .stay, .stay, .fwd, .bwd, .bwd, .bwd]

/-- The occupied offsets at the activation of a robot in group `g`. The optional group 0
is omitted when it is inactive. The certificate accounts for its robots separately. -/
abbrev rsi_occ (g : Fin 7) (i : Fin 4) (m x : ZMod 5) : Prop :=
  x = rsi_V g i m ∨
    ∃ h : Fin 7, h ≠ 0 ∧ x = (if h < g then rsi_V h (rsi_next i) (m + 1) else rsi_V h i m)

/-- The phase index for activation count `m : ℕ`, as a `Fin 4` with value `min m 3`, saturating at `3`. -/
def rsi_phase (m : ℕ) : Fin 4 := ⟨min m 3, by omega⟩

/-- The offset of group `g : Fin 7` after `m : ℕ` activations: `rsi_V g (rsi_phase m) (m : ZMod 5)`. -/
def rsi_val (g : Fin 7) (m : ℕ) : ZMod 5 := rsi_V g (rsi_phase m) (m : ZMod 5)

/-- Successor step for `rsi_val`: `rsi_val g (m + 1)` is `rsi_V g (rsi_next (rsi_phase m)) ((m : ZMod 5) + 1)`. -/
private theorem rsi_val_succ (g : Fin 7) (m : ℕ) :
    rsi_val g (m + 1) = rsi_V g (rsi_next (rsi_phase m)) ((m : ZMod 5) + 1) := by
  have hp : rsi_phase (m + 1) = rsi_next (rsi_phase m) := by
    apply Fin.ext
    change min (m + 1) 3 = min (min m 3 + 1) 3
    omega
  simp only [rsi_val, hp, Nat.cast_add, Nat.cast_one]

/-- When `(rsi_phase m).val < 3`, the cast `(m : ZMod 5)` equals `((rsi_phase m).val : ZMod 5)`; in that case the phase value is `m` itself. -/
private theorem rsi_phase_cast (m : ℕ) (h : (rsi_phase m).val < 3) :
    (m : ZMod 5) = ((rsi_phase m).val : ZMod 5) := by
  change min m 3 < 3 at h
  change (m : ZMod 5) = ((min m 3 : ℕ) : ZMod 5)
  rw [Nat.min_eq_left (by omega)]


set_option maxRecDepth 100000 in
/-- The table checks the local view, move, and two distinct occupied nodes.
For the three possibly repeated groups, the new position is already occupied.
When group 0 is inactive its new position is already occupied as well. -/
private theorem rsi_check : ∀ g : Fin 7, ∀ i : Fin 4, ∀ m : ZMod 5,
    (i.val < 3 → m = (i.val : ZMod 5)) →
    (∀ z : ZMod 5, rsi_occ g i m (rsi_V g i m + sign (rsi_U g i) * z) ↔
        rsi_pat (rsi_H g i) z = 1) ∧
    rsi_V g (rsi_next i) (m + 1) =
        rsi_V g i m + sign (rsi_U g i) * (rsi_move (rsi_H g i)).delta ∧
    (g.val < 3 → rsi_occ g i m (rsi_V g (rsi_next i) (m + 1))) ∧
    (g ≠ 0 → rsi_occ g i m (rsi_V 0 (rsi_next i) (m + 1))) ∧
    (∃ x x', x ≠ x' ∧ rsi_occ g i m x ∧ rsi_occ g i m x') := by
  decide +kernel

/-- Every value of every view pattern `rsi_pat e` at every relative offset `z : ZMod 5` is `0` or `1`. -/
private theorem rsi_binary : ∀ e z, rsi_pat e z = 0 ∨ rsi_pat e z = 1 := by decide +kernel

private theorem rsi_singleton_groups : ∀ g : Fin 7, ¬ g.val < 3 →
    g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by decide

/-- The four occupied nodes have both endpoints repeated and one interior singleton. -/
theorem fiveFour_iStayRepeatedEndpointsOneInteriorSingleton (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (h3 : Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 3})
    (h4 : ¬ Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 4}) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  revert h1 h2 h3 h4
  intro hA _hB hC hDD
  rcases w with ⟨n, hn, start⟩
  change n = 5 at h5
  subst n
  have hmove : ∀ e : Fin 7, alg.move 5 (rsi_pat e) = rsi_move e := by
    intro e
    fin_cases e
    exacts [h0, hI, hS, hEf, h1, hV', hD']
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
  have hsx (j : Fin alg.robots) (x : ZMod 5) (hj : start alg.robots j = y + sign b * x) :
      s j = x := by
    show sign b * (start alg.robots j - y) = x
    rw [hj]
    linear_combination x * hsb
  have hsocc (x : ZMod 5) (hx : x ≠ 0) : ∃ j, s j = x := by
    have hne : y + sign b * x ≠ y := by
      intro he
      apply hx
      linear_combination (sign b : ZMod 5) * he - x * hsb
    obtain ⟨j, hj⟩ := hpop _ hne
    exact ⟨j, hsx j x hj⟩
  have repeated (x : ZMod 5)
      (h : ¬ Set.Subsingleton {j : Fin alg.robots | start alg.robots j = y + sign b * x}) :
      ∃ i j : Fin alg.robots, i ≠ j ∧ s i = x ∧ s j = x := by
    simp only [Set.Subsingleton, not_forall] at h
    obtain ⟨i, hi, j, hj, hij⟩ := h
    exact ⟨i, j, hij, hsx i x hi, hsx j x hj⟩
  obtain ⟨a₁, a₂, ha, ha₁, ha₂⟩ := repeated 1 hA
  obtain ⟨d₁, d₂, hd, hd₁, hd₂⟩ := repeated 4 hDD
  obtain ⟨jB, hjB⟩ := hsocc 2 (by decide)
  obtain ⟨jC, hjC⟩ := hsocc 3 (by decide)
  have hCu (i j : Fin alg.robots) (hi : s i = 3) (hj : s j = 3) : i = j :=
    hC (show start alg.robots i = y + sign b * 3 by rw [hstart, hi])
      (show start alg.robots j = y + sign b * 3 by rw [hstart, hj])
  have nodes : ∀ p : ZMod 5, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by decide
  have hneq (i j : Fin alg.robots) (h : s i ≠ s j) : i ≠ j := fun e => h (by rw [e])
  let grp : Fin alg.robots → Fin 7 := fun j =>
    if j = a₂ then 3 else if j = d₁ then 5 else if j = d₂ then 6 else if s j = 1 then 1
      else if s j = 2 then 2 else if s j = 3 then 4 else 0
  have hgrp0 (j : Fin alg.robots) : rsi_T (grp j) 0 = s j := by
    unfold grp
    split_ifs with e1 e2 e3 e4 e5 e6
    · rw [e1, ha₂]
      rfl
    · rw [e2, hd₁]
      rfl
    · rw [e3, hd₂]
      rfl
    · rw [e4]
      rfl
    · rw [e5]
      rfl
    · rw [e6]
      rfl
    · rcases nodes (s j) with h | h | h | h | h
      · exact absurd h (hs0 j)
      · exact absurd h e4
      · exact absurd h e5
      · exact absurd h e6
      · rw [h]
        rfl
  have hg3 (j : Fin alg.robots) (h : grp j = 3) : j = a₂ := by
    by_contra e
    unfold grp at h
    split_ifs at h <;> exact absurd h (by decide)
  have hg4 (j : Fin alg.robots) (h : grp j = 4) : s j = 3 := by
    have he := hgrp0 j
    rw [h] at he
    exact he.symm
  have hg5 (j : Fin alg.robots) (h : grp j = 5) : j = d₁ := by
    by_contra e
    unfold grp at h
    split_ifs at h <;> exact absurd h (by decide)
  have hg6 (j : Fin alg.robots) (h : grp j = 6) : j = d₂ := by
    by_contra e
    unfold grp at h
    split_ifs at h <;> exact absurd h (by decide)
  have hwit : ∀ g : Fin 7, g ≠ 0 → ∃ j, grp j = g := by
    have g1 : grp a₁ = 1 := by
      unfold grp
      rw [ite_eq_right ha, ite_eq_right (hneq _ _ (by rw [ha₁, hd₁]; decide)),
        ite_eq_right (hneq _ _ (by rw [ha₁, hd₂]; decide)), ite_eq_left ha₁]
    have g2 : grp jB = 2 := by
      unfold grp
      rw [ite_eq_right (hneq _ _ (by rw [hjB, ha₂]; decide)),
        ite_eq_right (hneq _ _ (by rw [hjB, hd₁]; decide)),
        ite_eq_right (hneq _ _ (by rw [hjB, hd₂]; decide)), ite_eq_right (by rw [hjB]; decide),
        ite_eq_left hjB]
    have g3 : grp a₂ = 3 := by simp [grp]
    have g4 : grp jC = 4 := by
      unfold grp
      rw [ite_eq_right (hneq _ _ (by rw [hjC, ha₂]; decide)),
        ite_eq_right (hneq _ _ (by rw [hjC, hd₁]; decide)),
        ite_eq_right (hneq _ _ (by rw [hjC, hd₂]; decide)), ite_eq_right (by rw [hjC]; decide),
        ite_eq_right (by rw [hjC]; decide), ite_eq_left hjC]
    have g5 : grp d₁ = 5 := by
      unfold grp
      rw [ite_eq_right (hneq _ _ (by rw [hd₁, ha₂]; decide)), ite_eq_left rfl]
    have g6 : grp d₂ = 6 := by
      unfold grp
      rw [ite_eq_right (hneq _ _ (by rw [hd₂, ha₂]; decide)), ite_eq_right hd.symm, ite_eq_left rfl]
    intro g hg
    have : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by revert g; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨a₁, g1⟩, ⟨jB, g2⟩, ⟨a₂, g3⟩, ⟨jC, g4⟩, ⟨d₁, g5⟩, ⟨d₂, g6⟩]
  -- Sort once by group, then use this permutation at every round.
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
  let q (t : ℕ) (j : Fin alg.robots) : ZMod 5 := rsi_val (grp j) (f t j)
  let u (t : ℕ) (j : Fin alg.robots) : Bool := rsi_U (grp j) (rsi_phase (f t j))
  let pos (t : ℕ) (j : Fin alg.robots) : ZMod 5 := y + sign b * q t j
  let orient (t : ℕ) (j : Fin alg.robots) : Bool := b == u t j
  have hocc (t : ℕ) (x : ZMod 5) : (∃ j, q t j = x) ↔
      rsi_occ (grp (act t)) (rsi_phase (t / alg.robots)) ((t / alg.robots : ℕ) : ZMod 5) x := by
    have hchk := rsi_check (grp (act t)) (rsi_phase (t / alg.robots)) _ (rsi_phase_cast _)
    constructor
    · rintro ⟨j, rfl⟩
      change rsi_occ _ _ _ (rsi_val (grp j) (f t j))
      rcases lt_trichotomy (grp j) (grp (act t)) with h | h | h
      · rw [f_lt t j h, rsi_val_succ]
        by_cases hz : grp j = 0
        · rw [hz]
          exact hchk.2.2.2.1 (fun e => by rw [e] at h; exact absurd h (Fin.not_lt_zero _))
        · exact Or.inr ⟨grp j, hz, by rw [ite_eq_left h]⟩
      · rcases f_cases t j with hf | hf
        · rw [hf, h]
          exact Or.inl rfl
        · by_cases hlow : (grp (act t)).val < 3
          · rw [hf, rsi_val_succ, h]
            exact hchk.2.2.1 hlow
          · exfalso
            have hja : j = act t := by
              rcases rsi_singleton_groups _ hlow with e | e | e | e
              · exact (hg3 j (h.trans e)).trans (hg3 _ e).symm
              · exact hCu j (act t) (hg4 j (h.trans e)) (hg4 _ e)
              · exact (hg5 j (h.trans e)).trans (hg5 _ e).symm
              · exact (hg6 j (h.trans e)).trans (hg6 _ e).symm
            rw [hja, f_self] at hf
            omega
      · rw [f_gt t j h]
        refine Or.inr ⟨grp j, fun e => ?_, by rw [ite_eq_right (lt_asymm h)]; rfl⟩
        rw [e] at h
        exact absurd h (Fin.not_lt_zero _)
    · rintro (hx | ⟨g, hg, hx⟩)
      · refine ⟨act t, ?_⟩
        change rsi_val (grp (act t)) (f t (act t)) = x
        rw [f_self, hx]
        rfl
      · obtain ⟨j, hj⟩ := hwit g hg
        rcases lt_trichotomy g (grp (act t)) with h | h | h
        · refine ⟨j, ?_⟩
          change rsi_val (grp j) (f t j) = x
          rw [f_lt t j (hj ▸ h), rsi_val_succ, hj, hx, ite_eq_left h]
        · refine ⟨act t, ?_⟩
          change rsi_val (grp (act t)) (f t (act t)) = x
          rw [f_self, hx, h, ite_eq_right (lt_irrefl _)]
          rfl
        · refine ⟨j, ?_⟩
          change rsi_val (grp j) (f t j) = x
          rw [f_gt t j (hj ▸ h), hj, hx, ite_eq_right (lt_asymm h)]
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
    have hor : orient t (act t) = (b == uu) := by
      change (b == u t (act t)) = _
      rw [hu]
    have hVeq : (fun z => if V z = 1 then 1 else 0) = V := by
      funext z
      rcases hV01 z with h | h <;> simp [h]
    have hv : view .none (pos t) (y + sign b * p) (b == uu) = V := by
      refine (cv_view_of (pos t) (y + sign b * p) (b == uu) (fun z => V z = 1) ?_).trans hVeq
      intro z
      change (∃ j, pos t j = y + sign b * p + sign (b == uu) * z) ↔ V z = 1
      rw [← hP z, sign_beq]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        change y + sign b * q t j = y + sign b * p + sign b * sign uu * z at hj
        linear_combination (sign b : ZMod 5) * hj - (q t j - p - sign uu * z) * hsb
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        change y + sign b * q t j = y + sign b * p + sign b * sign uu * z
        rw [hj]
        ring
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
    change y + sign b * rsi_val (grp j) (f 0 j) = start alg.robots j
    rw [hf]
    change y + sign b * rsi_T (grp j) 0 = _
    rw [hgrp0, hstart j]
  · intro t j hj
    have hj' : j = act t := Set.mem_singleton_iff.mp hj
    subst hj'
    rw [hm]
    have hchk := rsi_check (grp (act t)) (rsi_phase (t / alg.robots)) _ (rsi_phase_cast _)
    exact step t _ (by change rsi_val _ (f t (act t)) = _; rw [f_self]; rfl) _
      (by change rsi_U _ (rsi_phase (f t (act t))) = _; rw [f_self])
      _ _ (hmove _) (rsi_binary _) (fun z => (hocc t _).trans (hchk.1 z))
      (by
        change rsi_val _ (f (t + 1) (act t)) = _
        rw [f_next, f_self, rsi_val_succ]
        exact hchk.2.1)
  · intro t j hj
    have hj' : j ≠ act t := fun he => hj (Set.mem_singleton_iff.mpr he)
    change y + sign b * rsi_val (grp j) (f (t + 1) j) = y + sign b * rsi_val (grp j) (f t j)
    rw [f_idle t j hj']
  · intro t hg
    have hchk := rsi_check (grp (act t)) (rsi_phase (t / alg.robots)) _ (rsi_phase_cast _)
    obtain ⟨x, x', hxx, hx, hx'⟩ := hchk.2.2.2.2
    obtain ⟨j, hj⟩ := (hocc t x).2 hx
    obtain ⟨j', hj'⟩ := (hocc t x').2 hx'
    apply hxx
    have he : pos t j = pos t j' := hg j j'
    change y + sign b * q t j = y + sign b * q t j' at he
    rw [← hj, ← hj']
    linear_combination (sign b : ZMod 5) * he - (q t j - q t j') * hsb

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
