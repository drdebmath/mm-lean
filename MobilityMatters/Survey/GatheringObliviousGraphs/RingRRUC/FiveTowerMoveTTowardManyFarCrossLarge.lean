module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
# Five-ring far crossing with at least three on both towers

| Source | Lean name | Status |
|---|---|---|
| Navarra2025Oblivious, Theorem III.3, p. 5 (case of task 1542) | `fiveTower_moveT_towardManyFarCrossLarge` | PROVED (CONDITIONAL: FarCross move and tower-count hypotheses) |

The fixed permutation activates seven nonempty blocks. The first eight epochs end at
reflected starting nodes. Reflecting those moves gives a sixteen-epoch cycle with at least
two occupied nodes before every activation.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The starting nodes of the blocks in each of the eight epochs before reflection.
Columns follow the fixed activation order 5, 7, 1, 4, 2, 6, 3 from the brief. -/
def fc_nodes : Fin 8 → Fin 7 → ZMod 5 :=
  ![![3, 3, 0, 1, 0, 3, 0],
    ![2, 3, 0, 2, 1, 3, 0],
    ![1, 3, 0, 1, 0, 4, 4],
    ![1, 3, 4, 1, 4, 3, 3],
    ![2, 2, 4, 1, 4, 2, 2],
    ![1, 1, 0, 0, 4, 2, 2],
    ![0, 0, 4, 4, 0, 1, 2],
    ![1, 1, 4, 4, 1, 2, 1]]

/-- Reduces a natural activation count `m` to the 16-phase cycle by taking `m % 16`, returning the corresponding `Fin 16`. -/
def fc_phase (m : ℕ) : Fin 16 := ⟨m % 16, Nat.mod_lt _ (by decide)⟩

/-- Returns the unreflected table row for phase `r`: `r.val % 8`, so phases `8` through `15` reuse rows `0` through `7` of `fc_nodes`. -/
def fc_half (r : Fin 16) : Fin 8 := ⟨r.val % 8, Nat.mod_lt _ (by decide)⟩

/-- The position of block `g` at phase `r`: the entry `fc_nodes (fc_half r) g`, negated when `r.val ≥ 8` (the reflected half of the cycle) and unchanged when `r.val < 8`. -/
def fc_pos (r : Fin 16) (g : Fin 7) : ZMod 5 :=
  sign (decide (r.val < 8)) * fc_nodes (fc_half r) g

/-- The successor phase of `r`, namely `fc_phase (r.val + 1)`; phase `15` wraps to phase `0`. -/
def fc_next (r : Fin 16) : Fin 16 := fc_phase (r.val + 1)

/-- Advancing the phase of `m` by one is the same as taking the successor of `fc_phase m`: `fc_phase (m + 1) = fc_next (fc_phase m)`. -/
private theorem fc_phase_succ (m : ℕ) : fc_phase (m + 1) = fc_next (fc_phase m) := by
  apply Fin.ext
  change (m + 1) % 16 = (m % 16 + 1) % 16
  omega

/-- The raw view-pattern index for block `g` in unreflected table row `r : Fin 8`, as given by the fixed `8 × 7` table; `fc_pattern` and `fc_orient` derive the effective pattern and orientation from this entry. -/
def fc_view_id : Fin 8 → Fin 7 → Fin 7 :=
  ![![2, 3, 4, 6, 2, 3, 4],
    ![5, 3, 4, 5, 1, 2, 5],
    ![3, 4, 5, 3, 5, 1, 1],
    ![2, 5, 3, 4, 3, 5, 5],
    ![1, 1, 2, 5, 4, 3, 3],
    ![5, 5, 1, 1, 0, 2, 3],
    ![6, 6, 4, 4, 6, 0, 1],
    ![0, 0, 2, 4, 5, 3, 5]]

/-- At these isolated-robot turns the direction in the unreflected table is backwards. -/
def fc_iso_back : Fin 8 → Fin 7 → Bool :=
  fun r g => decide ((r = 0 ∧ g = 0) ∨ (r = 5 ∧ g = 5))

/-- The occupancy indicator for view pattern `v`, as a function of the offset `z : ZMod 5`: it is `1` exactly for `z ∈ {0, 1, 3}` when `v = 0`, `{0, 2, 4}` when `v = 1`, `{0, 2, 3}` when `v = 2`, `{0, 2, 3, 4}` when `v = 3`, `{0, 1, 2, 3}` when `v = 4`, `{0, 1, 3, 4}` when `v = 5`, and `{0, 1, 2, 4}` when `v = 6`, and `0` otherwise. -/
def fc_view : Fin 7 → ZMod 5 → ℕ :=
  ![fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0]

/-- Every value of the occupancy indicator `fc_view` is binary: for all `v : Fin 7` and `z : ZMod 5`, `fc_view v z = 0` or `fc_view v z = 1`. -/
private theorem fc_binary : ∀ v z, fc_view v z = 0 ∨ fc_view v z = 1 := by decide +kernel

/-- The prescribed move for view pattern `v` under the isolated-back flag `isoBack`: `.fwd` for `v = 0` and `v = 6`, `.bwd` for `v = 1` and `v = 5`, `.stay` for `v = 3` and `v = 4`, and for `v = 2` it is `.bwd` when `isoBack` is `true` and `.fwd` otherwise. -/
def fc_action (isoBack : Bool) (v : Fin 7) : Move :=
  ![.fwd, .bwd, if isoBack then .bwd else .fwd, .stay, .stay, .bwd, .fwd] v

/-- Whether the stay view pattern `v` must be swapped under the `right` choice: `true` exactly when `v = 3` and `right = true`, or when `v = 4` and `right = false`. -/
def fc_stay_flip (right : Bool) (v : Fin 7) : Bool :=
  decide ((v = 3 ∧ right = true) ∨ (v = 4 ∧ right = false))

/-- The effective view pattern for block `g` at phase `r` under the `right` choice: starting from `fc_view_id (fc_half r) g`, swap `3` and `4` when `fc_stay_flip right` holds for that pattern, and leave it unchanged otherwise. -/
def fc_pattern (right : Bool) (r : Fin 16) (g : Fin 7) : Fin 7 :=
  let v := fc_view_id (fc_half r) g
  if fc_stay_flip right v then (if v = 3 then 4 else 3) else v

/-- The orientation flag for block `g` at phase `r`: the XOR of the reflection test `decide (r.val < 8)` with `fc_stay_flip right` for the raw pattern `fc_view_id (fc_half r) g`, and the isolated-pattern correction, which flips the result exactly when that raw pattern is `2` and `isoBack` differs from `fc_iso_back (fc_half r) g`. -/
def fc_orient (isoBack right : Bool) (r : Fin 16) (g : Fin 7) : Bool :=
  let v := fc_view_id (fc_half r) g
  (decide (r.val < 8) != fc_stay_flip right v) !=
    (v == 2 && (isoBack != fc_iso_back (fc_half r) g))

abbrev fc_bulk (g : Fin 7) : Prop := g = 1 ∨ g = 3 ∨ g = 6

abbrev fc_occ (r : Fin 16) (g : Fin 7) (x : ZMod 5) : Prop :=
  ∃ b : Fin 7, x = (if b < g then fc_pos (fc_next r) b else fc_pos r b)

/-- The views and moves are checked at block boundaries. A bulk block's target is
already occupied, so the same view applies until the last robot of that block moves. -/
private theorem fc_check (isoBack right : Bool) (g : Fin 7) :
    ∀ r : Fin 16,
    (∀ z : ZMod 5,
      fc_occ r g (fc_pos r g + sign (fc_orient isoBack right r g) * z) ↔
        fc_view (fc_pattern right r g) z = 1) ∧
    fc_pos (fc_next r) g =
      fc_pos r g + sign (fc_orient isoBack right r g) *
        (fc_action isoBack (fc_pattern right r g)).delta ∧
    (fc_bulk g → fc_occ r g (fc_pos (fc_next r) g)) ∧
    (∃ x y, x ≠ y ∧ fc_occ r g x ∧ fc_occ r g y) := by
  cases isoBack <;> cases right <;> fin_cases g <;> decide +kernel

private theorem fc_pattern_stay (right : Bool) (r : Fin 16) (g : Fin 7) :
    fc_pattern right r g ≠ if right then 3 else 4 := by
  revert r g
  cases right <;> decide +kernel

private theorem fc_three {k : ℕ} (s : Fin k → ZMod 5) (x : ZMod 5)
    (h : 3 ≤ count s x) :
    ∃ a b c, s a = x ∧ s b = x ∧ s c = x ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let S := Finset.univ.filter (fun j => s j = x)
  have hS : 3 ≤ S.card := h
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hE := Finset.card_erase_of_mem ha
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp
    (show 1 < (S.erase a).card by omega)
  obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hb
  obtain ⟨hca, hcS⟩ := Finset.mem_erase.mp hc
  exact ⟨a, b, c, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hbS).2,
    (Finset.mem_filter.mp hcS).2, hba.symm, hca.symm, hbc⟩

theorem fiveTower_moveT_towardManyFarCrossLarge (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hcLarge : 3 ≤ (count (w.start alg.robots) 3)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hnSize, start⟩
  change n = 5 at h5
  subst n
  have hadj' : ∃ right : Bool, alg.move 5 (fc_view (if right then 4 else 3)) = .stay := by
    rcases hadj with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨right, hstay⟩ := hadj'
  have hiso : ∃ isoBack : Bool, alg.move 5 (fc_view 2) = fc_action isoBack 2 := by
    have h : alg.move 5 (fc_view 2) ≠ .stay := h3
    cases e : alg.move 5 (fc_view 2) with
    | stay => exact (h e).elim
    | fwd => exact ⟨false, rfl⟩
    | bwd => exact ⟨true, rfl⟩
  obtain ⟨isoBack, hiso⟩ := hiso
  have hmove (v : Fin 7) (h : v ≠ if right then 3 else 4) :
      alg.move 5 (fc_view v) = fc_action isoBack v := by
    cases right <;> fin_cases v
    all_goals first | exact h1 | exact h2 | exact hiso | exact hstay | exact hF2 | exact hF3 | exact (h rfl).elim
  let s := start alg.robots
  obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, ha12, ha13, ha23⟩ := fc_three s 0 ha
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hc12, hc13, hc23⟩ := fc_three s 3 hcLarge
  obtain ⟨b, hb⟩ := hn.2.2.1
  change s b = 1 at hb
  have hdiff {i j : Fin alg.robots} {x y : ZMod 5}
      (hi : s i = x) (hj : s j = y) (hxy : x ≠ y) : i ≠ j := by
    intro he
    exact hxy (hi.symm.trans (he ▸ hj))
  let grp : Fin alg.robots → Fin 7 := fun j =>
    if j = c₁ then 0 else if j = c₂ then 5 else if j = a₁ then 2 else if j = a₂ then 4
    else if s j = 3 then 1 else if s j = 1 then 3 else 6
  have hgrp0 (j : Fin alg.robots) : fc_pos 0 (grp j) = s j := by
    unfold grp
    split_ifs with e1 e2 e3 e4 e5 e6
    · rw [e1, hc₁]
      rfl
    · rw [e2, hc₂]
      rfl
    · rw [e3, ha₁]
      rfl
    · rw [e4, ha₂]
      rfl
    · rw [e5]
      rfl
    · rw [e6]
      rfl
    · rcases hn.1 j with h | h | h
      · change s j = 0 at h
        rw [h]
        rfl
      · exact (e6 h).elim
      · exact (e5 h).elim
  have hsingle (i j : Fin alg.robots) (he : grp i = grp j)
      (h : ¬ fc_bulk (grp j)) : i = j := by
    have hg : grp j = 0 ∨ grp j = 2 ∨ grp j = 4 ∨ grp j = 5 := by
      exact (show ∀ g : Fin 7, ¬ fc_bulk g → g = 0 ∨ g = 2 ∨ g = 4 ∨ g = 5 by decide) _ h
    have h0 (l : Fin alg.robots) (hl : grp l = 0) : l = c₁ := by
      unfold grp at hl
      split_ifs at hl with e <;> first | exact e | exact (absurd hl (by decide))
    have h2' (l : Fin alg.robots) (hl : grp l = 2) : l = a₁ := by
      unfold grp at hl
      split_ifs at hl with e₁ e₂ e₃ <;> first | exact e₃ | exact (absurd hl (by decide))
    have h4 (l : Fin alg.robots) (hl : grp l = 4) : l = a₂ := by
      unfold grp at hl
      split_ifs at hl with e₁ e₂ e₃ e₄ <;> first | exact e₄ | exact (absurd hl (by decide))
    have h5' (l : Fin alg.robots) (hl : grp l = 5) : l = c₂ := by
      unfold grp at hl
      split_ifs at hl with e₁ e₂ <;> first | exact e₂ | exact (absurd hl (by decide))
    rcases hg with e | e | e | e
    · exact (h0 i (he.trans e)).trans (h0 j e).symm
    · exact (h2' i (he.trans e)).trans (h2' j e).symm
    · exact (h4 i (he.trans e)).trans (h4 j e).symm
    · exact (h5' i (he.trans e)).trans (h5' j e).symm
  have hwit : ∀ g : Fin 7, ∃ j, grp j = g := by
    have h03 : (0 : ZMod 5) ≠ 3 := by decide
    have h13 : (1 : ZMod 5) ≠ 3 := by decide
    have h10 : (1 : ZMod 5) ≠ 0 := by decide
    have g0 : grp c₁ = 0 := by simp [grp]
    have g1 : grp c₃ = 1 := by
      simp [grp, hc13.symm, hc23.symm, hdiff hc₃ ha₁ (Ne.symm h03),
        hdiff hc₃ ha₂ (Ne.symm h03), hc₃]
    have g2 : grp a₁ = 2 := by
      simp [grp, hdiff ha₁ hc₁ h03, hdiff ha₁ hc₂ h03]
    have g3 : grp b = 3 := by
      simp [grp, hdiff hb hc₁ h13, hdiff hb hc₂ h13, hdiff hb ha₁ h10,
        hdiff hb ha₂ h10, hb, h13]
    have g4 : grp a₂ = 4 := by
      simp [grp, hdiff ha₂ hc₁ h03, hdiff ha₂ hc₂ h03, ha12.symm]
    have g5 : grp c₂ = 5 := by simp [grp, hc12.symm]
    have g6 : grp a₃ = 6 := by
      simp [grp, hdiff ha₃ hc₁ h03, hdiff ha₃ hc₂ h03, ha13.symm, ha23.symm,
        ha₃, h03, Ne.symm h10]
    intro g
    fin_cases g
    exacts [⟨c₁, g0⟩, ⟨c₃, g1⟩, ⟨a₁, g2⟩, ⟨b, g3⟩, ⟨a₂, g4⟩, ⟨c₂, g5⟩, ⟨a₃, g6⟩]
  have hk1 : 1 < alg.robots := by
    have hcard := Finset.card_le_card
      (Finset.filter_subset (fun j => s j = 0) Finset.univ)
    change count s 0 ≤ (Finset.univ : Finset (Fin alg.robots)).card at hcard
    simp at hcard
    change 3 ≤ count s 0 at ha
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
  let phase (t : ℕ) := fc_phase (t / alg.robots)
  let pos (t : ℕ) (j : Fin alg.robots) := fc_pos (fc_phase (f t j)) (grp j)
  let orient (t : ℕ) (j : Fin alg.robots) := fc_orient isoBack right (phase t) (grp j)
  have hcur (t : ℕ) : pos t (act t) = fc_pos (phase t) (grp (act t)) := by
    simp only [pos, phase, f_self]
  have hocc (t : ℕ) (x : ZMod 5) :
      (∃ j, pos t j = x) ↔ fc_occ (phase t) (grp (act t)) x := by
    have hchk := fc_check isoBack right (grp (act t)) (phase t)
    constructor
    · rintro ⟨j, rfl⟩
      change fc_occ _ _ (fc_pos (fc_phase (f t j)) (grp j))
      rcases lt_trichotomy (grp j) (grp (act t)) with h | h | h
      · exact ⟨grp j, by rw [f_lt t j h, fc_phase_succ, ite_eq_left h]⟩
      · rcases f_cases t j with hf | hf
        · exact ⟨grp j, by rw [hf, ite_eq_right (show ¬ grp j < grp (act t) by rw [h]; exact lt_irrefl _)]⟩
        · by_cases hb' : fc_bulk (grp (act t))
          · rw [hf, fc_phase_succ, h]
            exact hchk.2.2.1 hb'
          · exfalso
            have he := hsingle j (act t) h hb'
            rw [he, f_self] at hf
            omega
      · exact ⟨grp j, by rw [f_gt t j h, ite_eq_right (lt_asymm h)]⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨j, hj⟩ := hwit g
      rcases lt_trichotomy g (grp (act t)) with h | h | h
      · exact ⟨j, by simp only [pos, f_lt t j (hj ▸ h), fc_phase_succ, hj, ite_eq_left h, phase]⟩
      · exact ⟨act t, by rw [hcur, h, ite_eq_right (lt_irrefl _)]⟩
      · exact ⟨j, by simp only [pos, f_gt t j (hj ▸ h), hj, ite_eq_right (lt_asymm h), phase]⟩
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
    have hz : fc_phase 0 = 0 := by decide
    simpa only [pos, hf, hz, s] using hgrp0 j
  · intro t j hj
    have hj' : j = act t := Set.mem_singleton_iff.mp hj
    subst j
    rw [hm]
    let r := phase t
    let g := grp (act t)
    let v := fc_pattern right r g
    have hchk := fc_check isoBack right g r
    have hv : view .none (pos t) (fc_pos r g) (orient t (act t)) = fc_view v := by
      refine (cv_view_of _ _ _ (fun z => fc_view v z = 1) (fun z =>
        (hocc t _).trans (hchk.1 z))).trans ?_
      funext z
      rcases fc_binary v z with h | h <;> simp [h]
    unfold dest
    rw [hcur t, hv, hmove v (fc_pattern_stay right r g)]
    change fc_pos (fc_phase (f (t + 1) (act t))) g = _
    rw [f_next, f_self, fc_phase_succ]
    exact hchk.2.1
  · intro t j hj
    have hj' : j ≠ act t := fun he => hj (Set.mem_singleton_iff.mpr he)
    simp only [pos, f_idle t j hj']
  · intro t hg
    obtain ⟨x, y, hxy, hx, hy⟩ := (fc_check isoBack right (grp (act t)) (phase t)).2.2.2
    obtain ⟨j, hj⟩ := (hocc t x).2 hx
    obtain ⟨l, hl⟩ := (hocc t y).2 hy
    exact hxy (hj.symm.trans ((hg j l).trans hl))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
