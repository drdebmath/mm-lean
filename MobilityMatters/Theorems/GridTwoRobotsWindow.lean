module

public import MobilityMatters.Theorems.GridTwoRobotsCentre

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# The window of Lemma 6 (two-robot grid impossibility), abstractly

**Linkage to the survey (artifact audit, hub task 329).**  Class: a supporting lemma file of the
chain to `GridTwoRobotsTheorem` (row `open_grid_fsync_stop_exploration_luminous_0`); imported by
`GridTwoRobotsStripNF`.  Proves no row itself.  Reachable (root import).

The combinatorial core of Lemma 6 of `proof/grid-two-robots.md` §4.1, for an abstract system.

* The **normal forms** `z_t = Φ^[t] z0` evolve deterministically (in the grid: the
  configuration modulo the translations and the reflections in vertical lines).
* The column `y_t` of robot 0 moves by `± e z_t`, the sign being the orientation; the
  orientation flips by `fl z_t`.
* At a **symmetric** normal form (`sym`: both robots in one column) the orientation is free:
  the **mirror bit** of the adversary.  It is chosen by look-ahead (`greedy`): the next
  symmetric configuration is at `y_t ± A z_t`, and the adversary takes the side nearer the
  reference `r`.

**Theorem** (`window`): if the asymmetric normal forms of the orbit lie in a finite set `B`,
every symmetric configuration of the run has its column within `card B + 1` of the start
column `r` (`|e| ≤ 1`).  The proof is a pigeonhole on `B` (`nsym_le`: the next symmetric
normal form comes within `card B + 1` rounds, or never) and the greedy bound
`min (|u - a|, |u + a|) ≤ max (|u|, |a|)` (`greedy_ok`).
-/

namespace MobilityMatters.Theorems.GridTwoRobotsWindow

section Abstract
variable {Z : Type*} (Φ : Z → Z) (sym : Z → Prop) [DecidablePred sym] (e : Z → ℤ) (fl : Z → Bool)

/-- The sign of an orientation. -/
def sg (o : Bool) : ℤ := if o then -1 else 1

/-- The sign is multiplicative in the orientation: flipping `a` by `b` (`xor`) multiplies the
signs.  Used in `traj_between` to combine the orientation after `u` rounds. -/
lemma sg_xor (a b : Bool) : sg (xor a b) = sg a * sg b := by
  cases a <;> cases b <;> simp [sg]

/-- Displacement and orientation after `n` rounds from `z`, from the orientation `false`,
without bits. -/
def rel (z : Z) : ℕ → ℤ × Bool
  | 0 => (0, false)
  | n + 1 => ((rel z n).1 + sg (rel z n).2 * e (Φ^[n] z), xor (rel z n).2 (fl (Φ^[n] z)))

/-- Some later normal form is symmetric. -/
def HasSym (z : Z) : Prop := ∃ n, 0 < n ∧ sym (Φ^[n] z)

open Classical in
/-- The number of rounds to the next symmetric normal form. -/
noncomputable def nsym (z : Z) : ℕ := if h : HasSym Φ sym z then Nat.find h else 0

/-- The displacement to the next symmetric normal form, from the orientation `false`. -/
noncomputable def A (z : Z) : ℤ := (rel Φ e fl z (nsym Φ sym z)).1

/-- **The mirror bit**: the orientation that brings the next symmetric configuration nearer
to `r`. -/
noncomputable def greedy (r y : ℤ) (z : Z) : Bool :=
  decide (|y + sg true * A Φ sym e fl z - r| < |y + sg false * A Φ sym e fl z - r|)

/-- The run: the column of robot 0 and the orientation; the mirror bits are greedy. -/
noncomputable def traj (z0 : Z) (r : ℤ) : ℕ → ℤ × Bool
  | 0 => (r, false)
  | t + 1 =>
    let o' := if sym (Φ^[t] z0) then greedy Φ sym e fl r (traj z0 r t).1 (Φ^[t] z0)
      else (traj z0 r t).2
    ((traj z0 r t).1 + sg o' * e (Φ^[t] z0), xor o' (fl (Φ^[t] z0)))

/-- The orientation used in round `t`. -/
noncomputable def oe (z0 : Z) (r : ℤ) (t : ℕ) : Bool :=
  if sym (Φ^[t] z0) then greedy Φ sym e fl r (traj Φ sym e fl z0 r t).1 (Φ^[t] z0)
  else (traj Φ sym e fl z0 r t).2

variable (he : ∀ z, |e z| ≤ 1)

include he in
/-- If `|e z| ≤ 1` for every normal form `z`, the displacement of `rel` after `n` rounds has
absolute value at most `n` (each round moves the column by at most one).  Used in `window`
to bound `A`, the displacement to the next symmetric normal form. -/
lemma rel_bound (z : Z) : ∀ n, |(rel Φ e fl z n).1| ≤ n := by
  intro n
  induction n with
  | zero => simp [rel]
  | succ n ih =>
    simp only [rel]
    have h1 := he (Φ^[n] z)
    have h2 : |sg (rel Φ e fl z n).2 * e (Φ^[n] z)| ≤ 1 := by
      rw [abs_mul]; unfold sg; split <;> simp <;> exact h1
    calc |(rel Φ e fl z n).1 + sg (rel Φ e fl z n).2 * e (Φ^[n] z)|
        ≤ |(rel Φ e fl z n).1| + |sg (rel Φ e fl z n).2 * e (Φ^[n] z)| := abs_add_le _ _
      _ ≤ n + 1 := by linarith
      _ = ((n + 1 : ℕ) : ℤ) := by push_cast; ring

/-- **Between two symmetric normal forms**, the run follows `rel`. -/
lemma traj_between (z0 : Z) (r : ℤ) (t : ℕ) :
    ∀ u, 0 < u → (∀ v, 0 < v → v < u → ¬ sym (Φ^[t + v] z0)) →
      (traj Φ sym e fl z0 r (t + u)).1 = (traj Φ sym e fl z0 r t).1 +
        sg (oe Φ sym e fl z0 r t) * (rel Φ e fl (Φ^[t] z0) u).1 ∧
      (traj Φ sym e fl z0 r (t + u)).2 = xor (oe Φ sym e fl z0 r t) (rel Φ e fl (Φ^[t] z0) u).2 := by
  intro u hu
  induction u with
  | zero => omega
  | succ u ih =>
    intro hns
    rcases Nat.eq_zero_or_pos u with rfl | hu'
    · simp only [Nat.add_zero, traj, rel, Function.iterate_zero, id, sg, Bool.false_eq_true,
        ↓reduceIte, one_mul, zero_add, Bool.false_xor]
      unfold oe
      constructor <;> rfl
    · obtain ⟨h1, h2⟩ := ih hu' (fun v hv hvu => hns v hv (by omega))
      have hnsu : ¬ sym (Φ^[t + u] z0) := hns u hu' (by omega)
      have hit : Φ^[t + u] z0 = Φ^[u] (Φ^[t] z0) := by
        rw [Nat.add_comm, Function.iterate_add_apply]
      rw [← Nat.add_assoc]
      simp only [traj, hnsu, ↓reduceIte, rel]
      rw [h1, h2, hit, sg_xor]
      constructor
      · ring
      · cases oe Φ sym e fl z0 r t <;> cases (rel Φ e fl (Φ^[t] z0) u).2 <;>
          cases fl (Φ^[u] (Φ^[t] z0)) <;> rfl

/-- The greedy choice: `min (|u - a|, |u + a|) ≤ max (|u|, |a|)`. -/
lemma greedy_ok (r y : ℤ) (z : Z) :
    |y + sg (greedy Φ sym e fl r y z) * A Φ sym e fl z - r| ≤
      max |y - r| |A Φ sym e fl z| := by
  set a := A Φ sym e fl z
  have key : min |y + sg true * a - r| |y + sg false * a - r| ≤ max |y - r| |a| := by
    simp only [sg, ↓reduceIte, Bool.false_eq_true]
    rcases le_total 0 (y - r) with h1 | h1 <;> rcases le_total 0 a with h2 | h2
    · apply min_le_of_left_le
      rw [abs_le]; constructor
      · have := le_max_left |y - r| |a|; have := le_max_right |y - r| |a|
        rw [abs_of_nonneg h1] at *; rw [abs_of_nonneg h2] at *; linarith
      · have := le_max_left |y - r| |a|; have := le_max_right |y - r| |a|
        rw [abs_of_nonneg h1] at *; rw [abs_of_nonneg h2] at *; linarith
    · apply min_le_of_right_le
      rw [abs_le]; constructor
      · have := le_max_left |y - r| |a|; have := le_max_right |y - r| |a|
        rw [abs_of_nonneg h1] at *; rw [abs_of_nonpos h2] at *; linarith
      · have := le_max_left |y - r| |a|; have := le_max_right |y - r| |a|
        rw [abs_of_nonneg h1] at *; rw [abs_of_nonpos h2] at *; linarith
    · apply min_le_of_right_le
      rw [abs_le]; constructor
      · have := le_max_left |y - r| |a|; have := le_max_right |y - r| |a|
        rw [abs_of_nonpos h1] at *; rw [abs_of_nonneg h2] at *; linarith
      · have := le_max_left |y - r| |a|; have := le_max_right |y - r| |a|
        rw [abs_of_nonpos h1] at *; rw [abs_of_nonneg h2] at *; linarith
    · apply min_le_of_left_le
      rw [abs_le]; constructor
      · have := le_max_left |y - r| |a|; have := le_max_right |y - r| |a|
        rw [abs_of_nonpos h1] at *; rw [abs_of_nonpos h2] at *; linarith
      · have := le_max_left |y - r| |a|; have := le_max_right |y - r| |a|
        rw [abs_of_nonpos h1] at *; rw [abs_of_nonpos h2] at *; linarith
  unfold greedy
  by_cases hlt : |y + sg true * a - r| < |y + sg false * a - r|
  · rw [decide_eq_true hlt]
    exact le_trans (le_of_eq (min_eq_left (le_of_lt hlt)).symm) key
  · rw [decide_eq_false hlt]
    push Not at hlt
    exact le_trans (le_of_eq (min_eq_right hlt).symm) key

/-! ### The pigeonhole -/

/-- Periodicity of an orbit: if `Φ^[a] w = Φ^[b] w` with `a < b`, then every later iterate
`Φ^[m] w` (`m ≥ a`) equals some iterate `Φ^[m1] w` with `a ≤ m1 < b`.  Used in `nsym_le`. -/
lemma iter_period {w : Z} {a b : ℕ} (hab : a < b) (h : Φ^[a] w = Φ^[b] w) :
    ∀ m, a ≤ m → ∃ m', a ≤ m' ∧ m' < b ∧ Φ^[m] w = Φ^[m'] w := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ham
    by_cases hmb : m < b
    · exact ⟨m, ham, hmb, rfl⟩
    · obtain ⟨m', h1, h2, h3⟩ := ih (m - (b - a)) (by omega) (by omega)
      refine ⟨m', h1, h2, ?_⟩
      rw [← h3]
      have e1 : m = (m - b) + b := by omega
      have e2 : m - (b - a) = (m - b) + a := by omega
      rw [e2]
      conv_lhs => rw [e1]
      rw [Function.iterate_add_apply, Function.iterate_add_apply, h]

/-- **The next symmetric normal form comes within `card B + 1` rounds**, if the asymmetric
normal forms are in `B`. -/
lemma nsym_le (B : Finset Z) (z : Z) (hB : ∀ n, 0 < n → ¬ sym (Φ^[n] z) → Φ^[n] z ∈ B)
    (hs : HasSym Φ sym z) : nsym Φ sym z ≤ B.card + 1 ∧ 0 < nsym Φ sym z ∧
      sym (Φ^[nsym Φ sym z] z) ∧ ∀ n, 0 < n → n < nsym Φ sym z → ¬ sym (Φ^[n] z) := by
  classical
  have hn : nsym Φ sym z = Nat.find hs := by unfold nsym; rw [dif_pos hs]
  have hspec := Nat.find_spec hs
  have hmin : ∀ n, 0 < n → n < Nat.find hs → ¬ sym (Φ^[n] z) := by
    intro n hn0 hlt hsn
    exact Nat.find_min hs hlt ⟨hn0, hsn⟩
  rw [hn]
  refine ⟨?_, hspec.1, hspec.2, hmin⟩
  by_contra hbig
  push Not at hbig
  have hmaps : ∀ i ∈ Finset.range (B.card + 1), Φ^[i + 1] z ∈ B :=
    fun i hi => hB (i + 1) (by omega)
      (hmin (i + 1) (by omega) (by simp at hi; omega))
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmaps
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨m', h1, h2, h3⟩ := iter_period Φ (by omega : i + 1 < j + 1) heq (Nat.find hs)
      (by omega)
    exact hmin m' (by omega) (by omega) (h3 ▸ hspec.2)
  · obtain ⟨m', h1, h2, h3⟩ := iter_period Φ (by omega : j + 1 < i + 1) heq.symm (Nat.find hs)
      (by omega)
    exact hmin m' (by omega) (by omega) (h3 ▸ hspec.2)

/-- If some `s < t` satisfies `P`, there is a last one: an `s < t` with `P s` and no `P s1`
for `s < s1 < t`.  Used in `window` to find the last symmetric round before `t`. -/
lemma exists_last (P : ℕ → Prop) : ∀ t, (∃ s, s < t ∧ P s) →
    ∃ s, s < t ∧ P s ∧ ∀ s', s < s' → s' < t → ¬ P s' := by
  intro t
  induction t with
  | zero => rintro ⟨s, hs, -⟩; omega
  | succ t ih =>
    intro h
    by_cases hp : P t
    · exact ⟨t, by omega, hp, fun s' h1 h2 => by omega⟩
    · obtain ⟨s, hs, hps⟩ := h
      obtain ⟨s0, h0, hp0, hl⟩ := ih ⟨s, by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
        · exact h
        · subst h; exact absurd hps hp, hps⟩
      refine ⟨s0, by omega, hp0, fun s' h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
      · exact hl s' h1 h
      · subst h; exact hp

include he in
/-- **The window (Lemma 6)**: if the asymmetric normal forms of the orbit lie in `B`, every
symmetric configuration of the greedy run has its column within `card B + 1` of the start. -/
theorem window (B : Finset Z) (z0 : Z) (r : ℤ)
    (hB : ∀ t, ¬ sym (Φ^[t] z0) → Φ^[t] z0 ∈ B) :
    ∀ t, sym (Φ^[t] z0) → |(traj Φ sym e fl z0 r t).1 - r| ≤ B.card + 1 := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro hst
    by_cases hprev : ∃ s, s < t ∧ sym (Φ^[s] z0)
    · -- the last symmetric round before `t`
      obtain ⟨t0, ht0t, hst0, hlast⟩ := exists_last (fun s => sym (Φ^[s] z0)) t hprev
      have hgap : ∀ v, 0 < v → v < t - t0 → ¬ sym (Φ^[t0 + v] z0) :=
        fun v hv hvt => hlast (t0 + v) (by omega) (by omega)
      set w := Φ^[t0] z0 with hw
      have hit : ∀ n, Φ^[n] w = Φ^[t0 + n] z0 := by
        intro n; rw [hw, ← Function.iterate_add_apply, Nat.add_comm]
      have hhas : HasSym Φ sym w := ⟨t - t0, by omega, by rw [hit, show t0 + (t - t0) = t by omega]; exact hst⟩
      obtain ⟨hle, hpos, hsym, hmin⟩ := nsym_le Φ sym B w
        (fun n hn hns => by rw [hit] at hns ⊢; exact hB _ hns) hhas
      have hnt : nsym Φ sym w = t - t0 := by
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with h | h
        · exact hgap _ hpos h (by rw [← hit]; exact hsym)
        · exact hmin (t - t0) (by omega) h (by rw [hit, show t0 + (t - t0) = t by omega]; exact hst)
      obtain ⟨h1, -⟩ := traj_between Φ sym e fl z0 r t0 (t - t0) (by omega) hgap
      rw [show t0 + (t - t0) = t by omega] at h1
      have hoe : oe Φ sym e fl z0 r t0 = greedy Φ sym e fl r (traj Φ sym e fl z0 r t0).1 w := by
        unfold oe; rw [if_pos hst0]
      have hA : (rel Φ e fl w (t - t0)).1 = A Φ sym e fl w := by unfold A; rw [hnt]
      rw [h1, hoe, ← hw, hA]
      have hg := greedy_ok Φ sym e fl r (traj Φ sym e fl z0 r t0).1 w
      have hih := ih t0 ht0t hst0
      have hAb : |A Φ sym e fl w| ≤ B.card + 1 := by
        unfold A
        have := rel_bound Φ e fl he w (nsym Φ sym w)
        have h2 : ((nsym Φ sym w : ℕ) : ℤ) ≤ B.card + 1 := by exact_mod_cast hle
        linarith
      calc _ ≤ max |(traj Φ sym e fl z0 r t0).1 - r| |A Φ sym e fl w| := hg
        _ ≤ B.card + 1 := max_le hih hAb
    · -- the first symmetric round
      push Not at hprev
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · simp only [traj, sub_self, abs_zero]; positivity
      · have hns0 : ¬ sym (Φ^[0] z0) := hprev 0 htp
        have hhas : HasSym Φ sym z0 := ⟨t, htp, hst⟩
        obtain ⟨hle, hpos, hsym, hmin⟩ := nsym_le Φ sym B z0
          (fun n hn hns => hB n hns) hhas
        have hnt : nsym Φ sym z0 = t := by
          by_contra hne'
          rcases lt_or_gt_of_ne hne' with h | h
          · exact hprev _ h hsym
          · exact hmin t htp h hst
        obtain ⟨h1, -⟩ := traj_between Φ sym e fl z0 r 0 t htp
          (fun v hv hvt => by rw [Nat.zero_add]; exact hprev v hvt)
        rw [Nat.zero_add] at h1
        rw [h1]
        have hb := rel_bound Φ e fl he (Φ^[0] z0) t
        have hsg : |sg (oe Φ sym e fl z0 r 0)| = 1 := by unfold sg; split <;> simp
        have : (traj Φ sym e fl z0 r 0).1 = r := rfl
        rw [this, add_sub_cancel_left, abs_mul, hsg, one_mul]
        have h2 : ((t : ℕ) : ℤ) ≤ B.card + 1 := by rw [← hnt]; exact_mod_cast hle
        linarith

end Abstract

end MobilityMatters.Theorems.GridTwoRobotsWindow

#print axioms MobilityMatters.Theorems.GridTwoRobotsWindow.window
