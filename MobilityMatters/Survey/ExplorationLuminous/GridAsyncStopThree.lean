module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoRobotsAsync

@[expose] public section

/-!
# Terminating exploration with `φ = 1` under fair SSYNC rounds fails on a line of `172` nodes

Hub task 1166 (follow-up of #767/#768, family exploration-luminous).  The brief asked for a
three-robot, three-colour, `φ = 1` program that explores every admitted grid (`a, b ≥ 1`, engine
finding GR4) under every fair round schedule, *or*, if none exists on some admitted grid, a Lean
counterexample.  This file is the counterexample: **no program of at most six robots, with any
number of colours, explores the `172 × 1` grid** in the egocentric grid engine with `φ = 1`
(`line_counter`).  The run it builds is a fair SSYNC round schedule whose frames are all
rotations, so it refutes the upper rows of both variants `grid_async_stop` (six robots) and
`grid_async_stop_chirality` (three robots), see `Rows/GridAsyncStop.lean` and
`Rows/GridAsyncStopChirality.lean`.

| Source | Lean name | Status |
|---|---|---|
| (engine) every program of `≤ 6` robots, one state, any colours, fails on the `172 × 1` grid under a fair SSYNC schedule with rotation frames | `line_counter` | PROVED |
| the counting invariant on the line (left and right groups) | `LInv`, `linv_step` | PROVED |
| one round of the adversary: towers move as one, directed moves | `round_facts` | PROVED |
| a robot with empty neighbours inside the line sees the same in the half-turn frame | `view_flip` | PROVED |

**Why the line defeats every program (GR-self, GR4).**  The adversary activates, in round `t`,
every robot on the node of robot `t mod k` (`schedL`, `mover`): a fair SSYNC schedule.  The robots
on one node have the same view in the same frame (the engine gives no own light, engine finding
GR-self) and one internal state (memory `lights`), so they compute the same action and *a tower
never splits*.  A robot inside the line whose two neighbour nodes are empty sees the same view in
the identity frame and in the half turn (`view_flip`), so the adversary chooses the direction of
its step (`frm3`): towards the west for a robot of the *left group*, towards the east for one of
the *right group*.  Hence a robot of the left group steps east onto an empty node only when it
stands on the west end (`0 → 1`) or when the west neighbour node holds a robot, and then it lands
two nodes east of that robot.  Counting robots (`cle`, `cge`): a robot of the left group at `x`
satisfies `x ≤ A + 2 (#{robots at ≤ x} - 1)` (`Lf`), one of the right group
`A + 24 ≤ x + 2 (#{robots at ≥ x} - 1)` (`Rg`); this is kept by every round (`linv_step`), so the
left group stays at `≤ A + 10`, the right group at `≥ A + 14`, and the node `A + 12` is never
visited.  The window `A` is chosen from the designated start (`exists_window`, seven windows,
at most six robots), so the start the program prescribes (it may read `a`, `b`, GR3) does not help.

This is not a statement about the source's model: there a robot reads its own colour inside a
tower ([Nagahama2022Grid] §2.2.2, p. 77), so towers can split; and the source's algorithms are
stated for `m, n ≥ 2` or `≥ 3` (p. 95–96), not for the `1 × n` grids the model admits (GR4).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopThree

open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.GridEgo MobilityMatters.Common
open MobilityMatters.Survey.ExplorationLuminous.GridTwoRobotsAsync

/-! ## A. Counting on the line -/

section count

variable {k : ℕ}

/-- The number of robots at most at `q`. -/
def cle (x : Fin k → ℕ) (q : ℕ) : ℕ := (Finset.univ.filter (fun j => x j ≤ q)).card

/-- The number of robots at least at `q`. -/
def cge (x : Fin k → ℕ) (q : ℕ) : ℕ := (Finset.univ.filter (fun j => q ≤ x j)).card

/-- The robot `i` is in the **left group**. -/
def Lf (A : ℕ) (x : Fin k → ℕ) (i : Fin k) : Prop := x i ≤ A + 2 * (cle x (x i) - 1)

/-- The robot `i` is in the **right group** (`B = A + 24`). -/
def Rg (B : ℕ) (x : Fin k → ℕ) (i : Fin k) : Prop := B ≤ x i + 2 * (cge x (x i) - 1)

/-- **The invariant**: every robot is in the left or in the right group. -/
def LInv (A : ℕ) (x : Fin k → ℕ) : Prop := ∀ i, Lf A x i ∨ Rg (A + 24) x i

theorem cle_le (x : Fin k → ℕ) (q : ℕ) : cle x q ≤ k := by
  unfold cle
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem cge_le (x : Fin k → ℕ) (q : ℕ) : cge x q ≤ k := by
  unfold cge
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem cle_pos (x : Fin k → ℕ) (i : Fin k) {q : ℕ} (h : x i ≤ q) : 1 ≤ cle x q := by
  unfold cle
  exact Finset.card_pos.mpr ⟨i, by simp [h]⟩

theorem cge_pos (x : Fin k → ℕ) (i : Fin k) {q : ℕ} (h : q ≤ x i) : 1 ≤ cge x q := by
  unfold cge
  exact Finset.card_pos.mpr ⟨i, by simp [h]⟩

theorem cle_mono {x x' : Fin k → ℕ} {q q' : ℕ} (h : ∀ j, x j ≤ q → x' j ≤ q') :
    cle x q ≤ cle x' q' := by
  unfold cle
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact h j hj

theorem cge_mono {x x' : Fin k → ℕ} {q q' : ℕ} (h : ∀ j, q ≤ x j → q' ≤ x' j) :
    cge x q ≤ cge x' q' := by
  unfold cge
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact h j hj

theorem cle_lt {x : Fin k → ℕ} {q : ℕ} (i : Fin k) (hi : x i = q + 1) :
    cle x q < cle x (q + 1) := by
  unfold cle
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨i, ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  · simp [hi]
  · simp [hi]

theorem cge_lt {x : Fin k → ℕ} {q : ℕ} (i : Fin k) (hi : x i = q) :
    cge x (q + 1) < cge x q := by
  unfold cge
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨i, ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  · simp [hi]
  · simp [hi]

theorem lf_bound (hk : k ≤ 6) {A : ℕ} {x : Fin k → ℕ} {i : Fin k} (h : Lf A x i) :
    x i ≤ A + 10 := by
  have := cle_le x (x i)
  unfold Lf at h
  omega

theorem rg_bound (hk : k ≤ 6) {B : ℕ} {x : Fin k → ℕ} {i : Fin k} (h : Rg B x i) :
    B ≤ x i + 10 := by
  have := cge_le x (x i)
  unfold Rg at h
  omega

theorem lf_congr {A : ℕ} {x : Fin k → ℕ} {i j : Fin k} (h : x i = x j) : Lf A x i ↔ Lf A x j := by
  unfold Lf
  rw [h]

/-- **One round keeps the invariant**: the robots on the node `p` all go to `q` (one of `p`,
`p ± 1`), the others stay; a robot of the left group steps east onto an empty node only from the
west end or next to a robot west of it, a robot of the right group steps west onto an empty node
only from the east end or next to a robot east of it. -/
theorem linv_step (hk : k ≤ 6) {A a : ℕ} (hA : 1 ≤ A) (hBa : A + 26 ≤ a)
    (x x' : Fin k → ℕ) (p q : ℕ) (hI : LInv A x)
    (h1 : ∀ j, x j ≠ p → x' j = x j) (h2 : ∀ j, x j = p → x' j = q)
    (hq : q = p ∨ q = p + 1 ∨ q + 1 = p)
    (hE : ∀ i, x i = p → Lf A x i → q = p + 1 →
      p = 0 ∨ (∃ j, x j + 1 = p) ∨ (∃ j, x j = p + 1))
    (hW : ∀ i, x i = p → ¬ Lf A x i → q + 1 = p →
      p + 1 = a ∨ (∃ j, x j = p + 1) ∨ (∃ j, x j + 1 = p)) :
    LInv A x' := by
  intro r
  by_cases hr : x r = p
  · have hxr : x' r = q := h2 r hr
    rcases hq with hq | hq | hq
    · have : x' = x := funext fun j => by
        by_cases hj : x j = p
        · rw [h2 j hj, hj, hq]
        · exact h1 j hj
      rw [this]; exact hI r
    · subst hq
      by_cases hl : Lf A x r
      · rcases hE r hr hl rfl with h0 | ⟨j, hj⟩ | ⟨j, hj⟩
        · left; unfold Lf; rw [hxr]; omega
        · rcases hI j with hlj | hgj
          · left
            have c1 : cle x (x j) < cle x (x j + 1) := cle_lt r (by omega)
            have c2 : cle x p ≤ cle x' (p + 1) := cle_mono (fun j' hj' => by
              by_cases h : x j' = p
              · rw [h2 j' h]
              · rw [h1 j' h]; omega)
            have c3 := cle_pos x j (le_refl (x j))
            unfold Lf at hlj ⊢
            rw [hxr]
            rw [show x j + 1 = p by omega] at c1
            omega
          · exfalso
            have := lf_bound hk hl
            have := rg_bound hk hgj
            omega
        · rcases hI j with hlj | hgj
          · left
            have c2 : cle x (p + 1) ≤ cle x' (p + 1) := cle_mono (fun j' hj' => by
              by_cases h : x j' = p
              · rw [h2 j' h]
              · rw [h1 j' h]; omega)
            have c3 := cle_pos x j (le_of_eq hj)
            unfold Lf at hlj ⊢
            rw [hxr]
            rw [hj] at hlj
            omega
          · exfalso
            have := lf_bound hk hl
            have := rg_bound hk hgj
            omega
      · rcases hI r with hl' | hg
        · exact absurd hl' hl
        · right
          have c2 : cge x p ≤ cge x' (p + 1) := cge_mono (fun j' hj' => by
            by_cases h : x j' = p
            · rw [h2 j' h]
            · rw [h1 j' h]; omega)
          have c3 := cge_pos x r (le_of_eq hr.symm)
          unfold Rg at hg ⊢
          rw [hxr]
          rw [hr] at hg
          omega
    · subst hq
      by_cases hl : Lf A x r
      · left
        have c2 : cle x (q + 1) ≤ cle x' q := cle_mono (fun j' hj' => by
          by_cases h : x j' = (q + 1)
          · rw [h2 j' h]
          · rw [h1 j' h]; omega)
        have c3 := cle_pos x r (le_of_eq hr)
        unfold Lf at hl ⊢
        rw [hxr]
        rw [hr] at hl
        omega
      · have hg : Rg (A + 24) x r := (hI r).resolve_left hl
        rcases hW r hr hl rfl with ha' | ⟨j, hj⟩ | ⟨j, hj⟩
        · right; unfold Rg; rw [hxr]; omega
        · rcases hI j with hlj | hgj
          · exfalso
            have := lf_bound hk hlj
            have := rg_bound hk hg
            omega
          · right
            have c1 : cge x ((q + 1) + 1) < cge x (q + 1) := cge_lt r hr
            have c2 : cge x (q + 1) ≤ cge x' q := cge_mono (fun j' hj' => by
              by_cases h : x j' = (q + 1)
              · rw [h2 j' h]
              · rw [h1 j' h]; omega)
            have c3 := cge_pos x j (le_of_eq hj.symm)
            unfold Rg at hgj ⊢
            rw [hxr]
            rw [hj] at hgj
            omega
        · rcases hI j with hlj | hgj
          · exfalso
            have := lf_bound hk hlj
            have := rg_bound hk hg
            omega
          · right
            have c2 : cge x q ≤ cge x' q := cge_mono (fun j' hj' => by
              by_cases h : x j' = (q + 1)
              · rw [h2 j' h]
              · rw [h1 j' h]; omega)
            have c3 := cge_pos x j (le_refl (x j))
            unfold Rg at hgj ⊢
            rw [hxr]
            rw [show x j = q by omega] at hgj
            omega
  · have hxr : x' r = x r := h1 r hr
    rcases hI r with hl | hg
    · left
      have c2 : cle x (x r) ≤ cle x' (x r) := cle_mono (fun j' hj' => by
        by_cases h : x j' = p
        · rw [h2 j' h]; omega
        · rw [h1 j' h]; exact hj')
      unfold Lf at hl ⊢
      rw [hxr]
      omega
    · right
      have c2 : cge x (x r) ≤ cge x' (x r) := cge_mono (fun j' hj' => by
        by_cases h : x j' = p
        · rw [h2 j' h]; omega
        · rw [h1 j' h]; exact hj')
      unfold Rg at hg ⊢
      rw [hxr]
      omega

/-- **The window**: at most six robots on `172` nodes leave seven windows, one of them empty. -/
theorem exists_window (x : Fin k → ℕ) (hk : k ≤ 6) :
    ∃ A, 1 ≤ A ∧ A + 26 ≤ 172 ∧ ∀ i, x i ≤ A ∨ A + 24 ≤ x i := by
  by_contra h
  push Not at h
  have h' : ∀ j : Fin 7, ∃ i, 1 + 24 * j.val < x i ∧ x i < 1 + 24 * j.val + 24 := fun j =>
    h (1 + 24 * j.val) (by omega) (by have := j.isLt; omega)
  choose σ hσ using h'
  have hinj : Function.Injective σ := by
    intro j j' hjj
    have h1 := hσ j
    have h2 := hσ j'
    rw [hjj] at h1
    exact Fin.ext (by omega)
  have := Fintype.card_le_of_injective σ hinj
  simp only [Fintype.card_fin] at this
  omega

end count

/-! ## B. The line, frames, views, moves -/

/-- The half turn. -/
def halfF : GFrame := ⟨2, false⟩

theorem halfF_fwd (v : ℤ × ℤ) : halfF.fwd v = -v := by
  obtain ⟨v1, v2⟩ := v
  simp [halfF, GFrame.fwd, qRot]

theorem line_eq {a b : ℕ} (hb : b = 1) (u v : Fin a × Fin b) : u = v ↔ u.1.val = v.1.val := by
  constructor
  · rintro rfl; rfl
  · intro h
    exact Prod.ext (Fin.ext h) (Fin.ext (by have := u.2.isLt; have := v.2.isLt; omega))

theorem dst_line {a b : ℕ} (hb : b = 1) (u v : Fin a × Fin b) :
    dst u v = ((v.1.val : ℤ) - u.1.val).natAbs := by
  rw [dst_eq]
  have := u.2.isLt; have := v.2.isLt
  omega

theorem view_congr {a b φ k : ℕ} {C : Type*} (adv adv' : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i j : Fin k) (hp : (c i).1 = (c j).1)
    (hf : adv i = adv' j) : egoView a b φ adv c i = egoView a b φ adv' c j := by
  unfold egoView
  rw [hp, hf]

theorem move_congr {a b φ k : ℕ} {C : Type*} (adv adv' : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i j : Fin k) (hp : (c i).1 = (c j).1)
    (hf : adv i = adv' j) (act : MobilityMatters.Graphs.RobotAct (ℤ × ℤ)) :
    (egoSystem a b φ C k).move adv c i act = (egoSystem a b φ C k).move adv' c j act := by
  cases act with
  | stay => exact hp
  | step δ =>
    show (if h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) = 1 ∧
          (adv i).fwd (gAx w - gAx (c i).1) = δ then Classical.choose h else (c i).1) =
      (if h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c j).1) = 1 ∧
          (adv' j).fwd (gAx w - gAx (c j).1) = δ then Classical.choose h else (c j).1)
    rw [hp, hf]

theorem move_fwd {a b k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (δ : ℤ × ℤ)
    (h : (egoSystem a b 1 C k).move adv c i (.step δ) ≠ (c i).1) :
    (adv i).fwd (gAx ((egoSystem a b 1 C k).move adv c i (.step δ)) - gAx (c i).1) = δ := by
  revert h
  show (if h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) = 1 ∧
          (adv i).fwd (gAx w - gAx (c i).1) = δ then Classical.choose h else (c i).1) ≠ _ →
    (adv i).fwd (gAx (if h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) = 1 ∧
          (adv i).fwd (gAx w - gAx (c i).1) = δ then Classical.choose h else (c i).1) -
        gAx (c i).1) = δ
  split_ifs with hx
  · intro _; exact (Classical.choose_spec hx).2
  · intro h'; exact absurd rfl h'

theorem move_line {a b k : ℕ} {C : Type*} (hb : b = 1) (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (act : MobilityMatters.Graphs.RobotAct (ℤ × ℤ)) :
    ((egoSystem a b 1 C k).move adv c i act).1.val = (c i).1.1.val ∨
      ((egoSystem a b 1 C k).move adv c i act).1.val = (c i).1.1.val + 1 ∨
      ((egoSystem a b 1 C k).move adv c i act).1.val + 1 = (c i).1.1.val := by
  rcases move_cases adv c i act with h | h
  · left; rw [h]
  · right
    unfold dst mNorm gAx at h
    simp only [Prod.fst_sub, Prod.snd_sub] at h
    have := (c i).1.2.isLt
    have := ((egoSystem a b 1 C k).move adv c i act).2.isLt
    omega

/-- **A robot inside the line whose neighbour nodes are empty sees the same view in the half
turn as in the identity frame.** -/
theorem view_flip {a b k : ℕ} {C : Type*} (hb : b = 1) (c : Fin k → (Fin a × Fin b) × C)
    (i : Fin k) (h1 : 1 ≤ (c i).1.1.val) (h2 : (c i).1.1.val + 1 < a)
    (hj : ∀ j, (c j).1 = (c i).1 ∨ 2 ≤ dst (c i).1 (c j).1) :
    egoView a b 1 (fun _ => halfF) c i = egoView a b 1 (fun _ => idF) c i := by
  refine HopView.ext' ?_ ?_ rfl
  · ext δ
    simp only [egoView, Set.mem_ofPred_eq, halfF_fwd, idF_fwd]
    have hc2 : (c i).1.2.val = 0 := by have := (c i).1.2.isLt; omega
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw2 : w.2.val = 0 := by have := w.2.isLt; omega
      refine ⟨(⟨2 * (c i).1.1.val - w.1.val, by
        simp only [mNorm, gAx, Prod.fst_sub, Prod.snd_sub] at hw; omega⟩, w.2), ?_, ?_⟩
      · simp only [mNorm, gAx, Prod.fst_sub, Prod.snd_sub] at hw ⊢
        omega
      · simp only [mNorm, gAx, Prod.fst_sub, Prod.snd_sub] at hw
        refine Prod.ext ?_ ?_
        · simp only [gAx, Prod.fst_sub, Prod.fst_neg]
          push_cast [Nat.cast_sub (show w.1.val ≤ 2 * (c i).1.1.val by omega)]
          ring
        · simp only [gAx, Prod.snd_sub, Prod.snd_neg]
          omega
    · rintro ⟨w, hw, rfl⟩
      have hw2 : w.2.val = 0 := by have := w.2.isLt; omega
      refine ⟨(⟨2 * (c i).1.1.val - w.1.val, by
        simp only [mNorm, gAx, Prod.fst_sub, Prod.snd_sub] at hw; omega⟩, w.2), ?_, ?_⟩
      · simp only [mNorm, gAx, Prod.fst_sub, Prod.snd_sub] at hw ⊢
        omega
      · simp only [mNorm, gAx, Prod.fst_sub, Prod.snd_sub] at hw
        refine Prod.ext ?_ ?_
        · simp only [gAx, Prod.fst_sub, Prod.fst_neg]
          push_cast [Nat.cast_sub (show w.1.val ≤ 2 * (c i).1.1.val by omega)]
          ring
        · simp only [gAx, Prod.snd_sub, Prod.snd_neg]
          omega
  · funext δ
    simp only [egoView]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj j with h | h
    · rw [h, sub_self]
      simp only [GFrame.fwd_zero]
    · have : ¬ mNorm (gAx (c j).1 - gAx (c i).1) ≤ 1 := by
        have : 2 ≤ mNorm (gAx (c j).1 - gAx (c i).1) := h
        omega
      simp [this]

/-! ## C. The adversary on the line -/

/-- **The line of `172` nodes** (one column). -/
def lineW : GridRobotInstance := ⟨172, 1, by norm_num, by norm_num, fun _ _ => (0, 0)⟩

section run

variable {c K : ℕ}

/-- The positions along the line. -/
def xs {p : EgoProgram c K} (cfg : Configuration (Sys p lineW) (Fin K)) (j : Fin p.robots) : ℕ :=
  (cfg j).1.1.1.val

/-- Where the robot goes in the identity frame. -/
noncomputable def tgtId (p : EgoProgram c K) (cfg : Configuration (Sys p lineW) (Fin K))
    (i : Fin p.robots) : Fin lineW.a × Fin lineW.b :=
  (Sys p lineW).move (fun _ => idF) (fun j => (cfg j).1) i (idAct p lineW cfg i)

/-- In the identity frame the robot would step the wrong way: east in the left group, west in the
right group. -/
def Wrong (A : ℕ) (p : EgoProgram c K) (cfg : Configuration (Sys p lineW) (Fin K))
    (i : Fin p.robots) : Prop :=
  (Lf A (xs cfg) i ∧ xs cfg i < (tgtId p cfg i).1.val) ∨
    (¬ Lf A (xs cfg) i ∧ (tgtId p cfg i).1.val < xs cfg i)

open Classical in
/-- **The adversary's frames**: the half turn when it does not change the view and the identity
frame sends the robot the wrong way; else the identity. -/
noncomputable def frm3 (A : ℕ) (p : EgoProgram c K) (cfg : Configuration (Sys p lineW) (Fin K))
    (i : Fin p.robots) : GFrame :=
  if egoView lineW.a lineW.b 1 (fun _ => halfF) (fun j => (cfg j).1) i =
      egoView lineW.a lineW.b 1 (fun _ => idF) (fun j => (cfg j).1) i ∧ Wrong A p cfg i
  then halfF else idF

/-- **The schedule**: every robot on the node of the robot `m`. -/
def schedL {p : EgoProgram c K} (cfg : Configuration (Sys p lineW) (Fin K)) (m : Fin p.robots) :
    Set (Fin p.robots) :=
  {j | (cfg j).1.1 = (cfg m).1.1}

/-- **The adversary's run.** -/
noncomputable def runL (A : ℕ) (p : EgoProgram c K) (hk : 1 ≤ p.robots) :
    ℕ → Configuration (Sys p lineW) (Fin K)
  | 0 => Assumptions.Model.Topology.GridEgo.startConfig
      Assumptions.Engine.Start.Designated.meaning p lineW 1
  | t + 1 => step (Sys p lineW) (Alg p lineW) (schedL (runL A p hk t) (mover hk t))
      (frm3 A p (runL A p hk t)) (runL A p hk t)

theorem lineW_b : lineW.b = 1 := rfl

theorem same_frm (hK : K = 1) (A : ℕ) (p : EgoProgram c K)
    (cfg : Configuration (Sys p lineW) (Fin K)) (i j : Fin p.robots)
    (h : (cfg i).1.1 = (cfg j).1.1) : frm3 A p cfg i = frm3 A p cfg j := by
  have hs : (cfg i).2 = (cfg j).2 :=
    Fin.ext (by have := (cfg i).2.isLt; have := (cfg j).2.isLt; omega)
  have hv : ∀ f : GFrame, egoView lineW.a lineW.b 1 (fun _ => f) (fun l => (cfg l).1) i =
      egoView lineW.a lineW.b 1 (fun _ => f) (fun l => (cfg l).1) j :=
    fun f => view_congr _ _ _ i j h rfl
  have ha : idAct p lineW cfg i = idAct p lineW cfg j := by
    unfold idAct
    rw [hs]
    exact congrArg (fun v => ((Alg p lineW).compute (cfg j).2 v).2.2) (hv idF)
  have ht : tgtId p cfg i = tgtId p cfg j := by
    unfold tgtId
    rw [ha]
    exact move_congr _ _ _ i j h rfl _
  have hx : xs cfg i = xs cfg j := by unfold xs; rw [h]
  have hw : Wrong A p cfg i ↔ Wrong A p cfg j := by
    unfold Wrong
    rw [lf_congr hx, ht, hx]
  unfold frm3
  rw [hv halfF, hv idF]
  by_cases hc : egoView lineW.a lineW.b 1 (fun _ => halfF) (fun l => (cfg l).1) j =
      egoView lineW.a lineW.b 1 (fun _ => idF) (fun l => (cfg l).1) j ∧ Wrong A p cfg i
  · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hw.mp hc.2⟩]
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.1, hw.mpr h'.2⟩)]

/-- The action of a robot in its frame `frm3` is its action in the identity frame. -/
theorem act_eq (A : ℕ) (p : EgoProgram c K) (cfg : Configuration (Sys p lineW) (Fin K))
    (m : Fin p.robots) :
    ((Alg p lineW).compute (cfg m).2
      ((Sys p lineW).look (frm3 A p cfg) (fun j => (cfg j).1) m)).2.2 = idAct p lineW cfg m := by
  unfold idAct
  by_cases hc : egoView lineW.a lineW.b 1 (fun _ => halfF) (fun j => (cfg j).1) m =
      egoView lineW.a lineW.b 1 (fun _ => idF) (fun j => (cfg j).1) m ∧ Wrong A p cfg m
  · have hf : frm3 A p cfg m = halfF := by unfold frm3; rw [ite_eq_left hc]
    have := view_congr (φ := 1) (frm3 A p cfg) (fun _ => halfF) (fun j => (cfg j).1) m m rfl hf
    exact congrArg (fun v => ((Alg p lineW).compute (cfg m).2 v).2.2) (this.trans hc.1)
  · have hf : frm3 A p cfg m = idF := by unfold frm3; rw [ite_eq_right hc]
    have := view_congr (φ := 1) (frm3 A p cfg) (fun _ => idF) (fun j => (cfg j).1) m m rfl hf
    exact congrArg (fun v => ((Alg p lineW).compute (cfg m).2 v).2.2) this

/-- **The direction of a step**: either the frame is the identity and the robot goes where the
identity frame sends it, which is then the wrong way only if the half turn changes its view; or
the frame is the half turn, the identity frame sends it the wrong way, and it steps the other way. -/
theorem moved_cases (A : ℕ) (p : EgoProgram c K) (cfg : Configuration (Sys p lineW) (Fin K))
    (m : Fin p.robots)
    (hq : (Sys p lineW).move (frm3 A p cfg) (fun j => (cfg j).1) m (idAct p lineW cfg m) ≠
      (cfg m).1.1) :
    ((Sys p lineW).move (frm3 A p cfg) (fun j => (cfg j).1) m (idAct p lineW cfg m) =
        tgtId p cfg m ∧
      ¬ (egoView lineW.a lineW.b 1 (fun _ => halfF) (fun j => (cfg j).1) m =
        egoView lineW.a lineW.b 1 (fun _ => idF) (fun j => (cfg j).1) m ∧ Wrong A p cfg m)) ∨
    (Wrong A p cfg m ∧
      (((Sys p lineW).move (frm3 A p cfg) (fun j => (cfg j).1) m
        (idAct p lineW cfg m)).1.val : ℤ) - xs cfg m = -(((tgtId p cfg m).1.val : ℤ) - xs cfg m)) := by
  by_cases hc : egoView lineW.a lineW.b 1 (fun _ => halfF) (fun j => (cfg j).1) m =
      egoView lineW.a lineW.b 1 (fun _ => idF) (fun j => (cfg j).1) m ∧ Wrong A p cfg m
  · right
    refine ⟨hc.2, ?_⟩
    have hf : frm3 A p cfg m = halfF := by unfold frm3; rw [ite_eq_left hc]
    have hne : tgtId p cfg m ≠ (cfg m).1.1 := by
      intro h
      rcases hc.2 with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h] at h' <;> unfold xs at h' <;> omega
    cases hact : idAct p lineW cfg m with
    | stay => rw [hact] at hq; exact absurd rfl hq
    | step δ =>
      rw [hact] at hq
      have e1 : (frm3 A p cfg m).fwd
          (gAx ((Sys p lineW).move (frm3 A p cfg) (fun j => (cfg j).1) m (.step δ)) -
            gAx (cfg m).1.1) = δ := move_fwd (frm3 A p cfg) (fun j => (cfg j).1) m δ hq
      have hne' : (Sys p lineW).move (fun _ => idF) (fun j => (cfg j).1) m (.step δ) ≠
          (cfg m).1.1 := by
        unfold tgtId at hne; rw [hact] at hne; exact hne
      have e2 : idF.fwd
          (gAx ((Sys p lineW).move (fun _ => idF) (fun j => (cfg j).1) m (.step δ)) -
            gAx (cfg m).1.1) = δ := move_fwd (fun _ => idF) (fun j => (cfg j).1) m δ hne'
      rw [hf, halfF_fwd] at e1
      rw [idF_fwd] at e2
      have e3 := congrArg Prod.fst (e1.trans e2.symm)
      simp only [Prod.fst_neg, Prod.fst_sub, gAx] at e3
      unfold tgtId xs
      rw [hact]
      omega
  · left
    refine ⟨?_, hc⟩
    unfold tgtId
    exact move_congr _ _ _ m m rfl (by unfold frm3; rw [ite_eq_right hc]) _

/-- A robot whose half-turn view differs from its identity view stands at an end of the line or
next to another robot. -/
theorem not_flip (p : EgoProgram c K) (cfg : Configuration (Sys p lineW) (Fin K))
    (m : Fin p.robots)
    (h : ¬ egoView lineW.a lineW.b 1 (fun _ => halfF) (fun j => (cfg j).1) m =
      egoView lineW.a lineW.b 1 (fun _ => idF) (fun j => (cfg j).1) m) :
    xs cfg m = 0 ∨ 172 ≤ xs cfg m + 1 ∨ (∃ j, xs cfg j + 1 = xs cfg m) ∨
      (∃ j, xs cfg j = xs cfg m + 1) := by
  by_contra hn
  push Not at hn
  obtain ⟨h0, h172, hw, he⟩ := hn
  apply h
  refine view_flip lineW_b (fun j => (cfg j).1) m (by unfold xs at h0; omega)
    (by unfold xs at h172; exact h172) (fun j => ?_)
  by_cases hj : (cfg j).1.1 = (cfg m).1.1
  · exact Or.inl hj
  · right
    have hx : xs cfg j ≠ xs cfg m := fun h' => hj ((line_eq lineW_b _ _).mpr h')
    have := hw j
    have := he j
    show 2 ≤ dst (cfg m).1.1 (cfg j).1.1
    have e := dst_line lineW_b (cfg m).1.1 (cfg j).1.1
    unfold xs at *
    omega

/-! ## D. The rounds of the adversary -/

theorem same_act (hK : K = 1) (p : EgoProgram c K) (cfg : Configuration (Sys p lineW) (Fin K))
    (i j : Fin p.robots) (h : (cfg i).1.1 = (cfg j).1.1) :
    idAct p lineW cfg i = idAct p lineW cfg j := by
  have hs : (cfg i).2 = (cfg j).2 :=
    Fin.ext (by have := (cfg i).2.isLt; have := (cfg j).2.isLt; omega)
  unfold idAct
  rw [hs]
  exact congrArg (fun v => ((Alg p lineW).compute (cfg j).2 v).2.2)
    (view_congr (φ := 1) (fun _ => idF) (fun _ => idF) (fun l => (cfg l).1) i j h rfl)

theorem lineW_a : lineW.a = 172 := rfl

/-- **One round of the adversary**: the robots off the mover's node stay, the robots on it all
go to one node next to it or stay, and the steps that leave a group's side are directed. -/
theorem round_facts (hK : K = 1) (A : ℕ) (p : EgoProgram c K)
    (cfg : Configuration (Sys p lineW) (Fin K)) (m : Fin p.robots) :
    let cfg' := step (Sys p lineW) (Alg p lineW) (schedL cfg m) (frm3 A p cfg) cfg
    (∀ j, xs cfg j ≠ xs cfg m → xs cfg' j = xs cfg j) ∧
    (∀ j, xs cfg j = xs cfg m → xs cfg' j = xs cfg' m) ∧
    (xs cfg' m = xs cfg m ∨ xs cfg' m = xs cfg m + 1 ∨ xs cfg' m + 1 = xs cfg m) ∧
    (Lf A (xs cfg) m → xs cfg' m = xs cfg m + 1 →
      xs cfg m = 0 ∨ (∃ j, xs cfg j + 1 = xs cfg m) ∨ (∃ j, xs cfg j = xs cfg m + 1)) ∧
    (¬ Lf A (xs cfg) m → xs cfg' m + 1 = xs cfg m →
      xs cfg m + 1 = 172 ∨ (∃ j, xs cfg j = xs cfg m + 1) ∨ (∃ j, xs cfg j + 1 = xs cfg m)) := by
  intro cfg'
  have hpos : ∀ j, (cfg j).1.1 = (cfg m).1.1 ↔ xs cfg j = xs cfg m :=
    fun j => line_eq lineW_b _ _
  have hact : ∀ j, (cfg j).1.1 = (cfg m).1.1 → (cfg' j).1.1 =
      (Sys p lineW).move (frm3 A p cfg) (fun l => (cfg l).1) m (idAct p lineW cfg m) := by
    intro j hj
    have e := step_active_position (Sys p lineW) (Alg p lineW) (schedL cfg m) (frm3 A p cfg) cfg
      (i := j) hj
    rw [act_eq, same_act hK p cfg j m hj] at e
    exact e.trans (move_congr _ _ _ j m hj (same_frm hK A p cfg j m hj) _)
  have hm : xs cfg' m =
      ((Sys p lineW).move (frm3 A p cfg) (fun l => (cfg l).1) m (idAct p lineW cfg m)).1.val :=
    congrArg (fun z : Fin lineW.a × Fin lineW.b => z.1.val) (hact m rfl)
  have hl : ((Sys p lineW).move (frm3 A p cfg) (fun l => (cfg l).1) m
        (idAct p lineW cfg m)).1.val = xs cfg m ∨
      ((Sys p lineW).move (frm3 A p cfg) (fun l => (cfg l).1) m
        (idAct p lineW cfg m)).1.val = xs cfg m + 1 ∨
      ((Sys p lineW).move (frm3 A p cfg) (fun l => (cfg l).1) m
        (idAct p lineW cfg m)).1.val + 1 = xs cfg m :=
    move_line lineW_b (frm3 A p cfg) (fun l => (cfg l).1) m _
  have hlt : ((Sys p lineW).move (frm3 A p cfg) (fun l => (cfg l).1) m
        (idAct p lineW cfg m)).1.val < 172 :=
    ((Sys p lineW).move (frm3 A p cfg) (fun l => (cfg l).1) m (idAct p lineW cfg m)).1.isLt
  have hlt' : (tgtId p cfg m).1.val < 172 := (tgtId p cfg m).1.isLt
  have hne : ∀ h : ((Sys p lineW).move (frm3 A p cfg) (fun l => (cfg l).1) m
        (idAct p lineW cfg m)).1.val ≠ xs cfg m,
      (Sys p lineW).move (frm3 A p cfg) (fun l => (cfg l).1) m (idAct p lineW cfg m) ≠
        (cfg m).1.1 := by
    intro h e
    exact h (congrArg (fun z : Fin lineW.a × Fin lineW.b => z.1.val) e)
  refine ⟨fun j hj => ?_, fun j hj => ?_, by rw [hm]; exact hl, fun hL hq => ?_, fun hL hq => ?_⟩
  · have hj' : j ∉ schedL cfg m := fun h => hj ((hpos j).mp h)
    exact congrArg (fun z : (Sys p lineW).Pos × (Sys p lineW).Light => z.1.1.val)
      (congrArg Prod.fst (step_inactive (Sys p lineW) (Alg p lineW) (schedL cfg m)
        (frm3 A p cfg) cfg hj'))
  · rw [hm]
    exact congrArg (fun z : Fin lineW.a × Fin lineW.b => z.1.val) (hact j ((hpos j).mpr hj))
  · rw [hm] at hq
    rcases moved_cases A p cfg m (hne (by omega)) with ⟨ht, hc⟩ | ⟨hw, he⟩
    · have hw : Wrong A p cfg m := Or.inl ⟨hL, by rw [← ht]; omega⟩
      have hv : ¬ egoView lineW.a lineW.b 1 (fun _ => halfF) (fun j => (cfg j).1) m =
          egoView lineW.a lineW.b 1 (fun _ => idF) (fun j => (cfg j).1) m := fun h => hc ⟨h, hw⟩
      rcases not_flip p cfg m hv with h | h | h | h
      · exact Or.inl h
      · omega
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases hw with ⟨-, hw⟩ | ⟨hw, -⟩
      · omega
      · exact absurd hL hw
  · rw [hm] at hq
    rcases moved_cases A p cfg m (hne (by omega)) with ⟨ht, hc⟩ | ⟨hw, he⟩
    · have hw : Wrong A p cfg m := Or.inr ⟨hL, by rw [← ht]; omega⟩
      have hv : ¬ egoView lineW.a lineW.b 1 (fun _ => halfF) (fun j => (cfg j).1) m =
          egoView lineW.a lineW.b 1 (fun _ => idF) (fun j => (cfg j).1) m := fun h => hc ⟨h, hw⟩
      rcases not_flip p cfg m hv with h | h | h | h
      · omega
      · have : xs cfg m < 172 := (cfg m).1.1.1.isLt
        omega
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rcases hw with ⟨hw, -⟩ | ⟨-, hw⟩
      · exact absurd hw hL
      · omega

/-- **The invariant along the adversary's run.** -/
theorem run_linv (hK : K = 1) (A : ℕ) (hA : 1 ≤ A) (hA2 : A + 26 ≤ 172) (p : EgoProgram c K)
    (hk1 : 1 ≤ p.robots) (hk : p.robots ≤ 6) (h0 : LInv A (xs (runL A p hk1 0))) :
    ∀ t, LInv A (xs (runL A p hk1 t))
  | 0 => h0
  | t + 1 => by
    obtain ⟨f1, f2, f3, f4, f5⟩ := round_facts hK A p (runL A p hk1 t) (mover hk1 t)
    exact linv_step hk hA hA2 _ _ _ _ (run_linv hK A hA hA2 p hk1 hk h0 t) f1 f2 f3
      (fun i hi hl hq => f4 ((lf_congr hi).mp hl) hq)
      (fun i hi hl hq => f5 (fun h => hl ((lf_congr hi).mpr h)) hq)

/-- **The counterexample**: for every program of one to six robots with one state (any number
of colours), a fair SSYNC run on the `172 × 1` grid from the designated start, with rotation
frames only, in which some node is never visited. -/
theorem line_counter (p : EgoProgram c K) (hK : K = 1) (hk1 : 1 ≤ p.robots)
    (hk : p.robots ≤ 6) :
    ∃ e : EgoProgram.Run p lineW.a lineW.b 1,
      e.conf 0 = Assumptions.Model.Topology.GridEgo.startConfig
        Assumptions.Engine.Start.Designated.meaning p lineW 1 ∧
      (∀ t i, (e.adv t i).Oriented) ∧ (∀ t i, e.FollowsStep t i) ∧ e.sched.Fair ∧
      ∃ D : Fin lineW.a × Fin lineW.b, ∀ t r, (e.conf t r).1.1 ≠ D := by
  obtain ⟨A, hA1, hA2, hA⟩ := exists_window (xs (runL 0 p hk1 0)) hk
  have hA' : ∀ i, xs (runL A p hk1 0) i ≤ A ∨ A + 24 ≤ xs (runL A p hk1 0) i := hA
  have h0 : LInv A (xs (runL A p hk1 0)) := fun i => by
    have hc := cle_pos (xs (runL A p hk1 0)) i (le_refl _)
    have hd := cge_pos (xs (runL A p hk1 0)) i (le_refl _)
    rcases hA' i with h | h
    · left; unfold Lf; omega
    · right; unfold Rg; omega
  have hinv := run_linv hK A hA1 hA2 p hk1 hk h0
  let e : EgoProgram.Run p lineW.a lineW.b 1 :=
    { conf := runL A p hk1
      sched := fun t => schedL (runL A p hk1 t) (mover hk1 t)
      adv := fun t => frm3 A p (runL A p hk1 t) }
  refine ⟨e, rfl, ?_, fun _ _ => rfl, ?_,
    (⟨A + 12, by show A + 12 < 172; omega⟩, ⟨0, by show 0 < 1; omega⟩), ?_⟩
  · intro t i
    show (frm3 A p (runL A p hk1 t) i).Oriented
    unfold frm3
    split_ifs <;> rfl
  · intro r t
    refine ⟨p.robots * t + r.val, by nlinarith [r.isLt], ?_⟩
    have hm : mover hk1 (p.robots * t + r.val) = r := by
      apply Fin.ext
      show (p.robots * t + r.val) % p.robots = r.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    show r ∈ schedL (runL A p hk1 (p.robots * t + r.val)) (mover hk1 (p.robots * t + r.val))
    rw [hm]
    show (runL A p hk1 _ r).1.1 = (runL A p hk1 _ r).1.1
    rfl
  · intro t r hr
    have hx := congrArg (fun z : Fin lineW.a × Fin lineW.b => z.1.val) hr
    simp only at hx
    have hx' : xs (runL A p hk1 t) r = A + 12 := hx
    rcases hinv t r with h | h
    · have := lf_bound hk h; omega
    · have := rg_bound hk h; omega

end run

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopThree
