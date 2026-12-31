module

public import MobilityMatters.Survey.Separation.Async.Program
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# P4 of `separation/async`: the signals and the rows can be decoded

Hub task 6873, on the program of task 6852 (`Async/Program.lean`).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", p. 188 (SIGNAL, LAST SIGNAL).  The rules are
SEPARATELINES **with corrections**; the test `Final` and the rows at `k + 1/2` are ours (repair D5), so
the results on them are not claims of the paper.  Everything here is geometry of one view in grid units;
no run occurs.  The conditions in the table are hypotheses on that one view.

| source | Lean name | status |
|---|---|---|
| P4 of `Program.lean`; p. 188, the signal tells the robot and the row | `P4_decode`, `p4_decode` | PROVED |
| the same for the rule `Signals` on a grid | `signals_decode`, `activeAt_unique`, `obey_dest_unique` | PROVED (followers on columns; `obey_dest_unique`: one leader position per base) |
| a leader that stopped on its way finds its signal again | `onRay_decode` | PROVED |
| a leader in its half disc is read with one `Ξ` only | `sideOK_unique` | PROVED (CONDITIONAL: the leader serves a follower in the view) |
| the same against a signal with another `Ξ` | `signals_sideOK` | PROVED (CONDITIONAL: the same leader serves a second follower) |
| D5: a robot on its signalled row reads the last phase only with the true `Ξ` and the signalled colour, and only if all other followers are on their rows | `served_reading` | PROVED (CONDITIONAL: every other follower is `Good`, i.e. on `Ξ` or on its row, and there is one; the robot is on its row exactly) |
| D5: during the service a final pattern has the true `Ξ`, or all followers are on `Ξ` with one colour | `pattern_of_good` | PROVED (CONDITIONAL: every follower is `Good`) |
| in this ambiguous case a waiting follower does not move | `waiting_stays` | PROVED (CONDITIONAL: every other follower is `Good`; a leader in the column of its base is on `Ξ`) |
| last phase: a follower finds its own colour | `own_colour_of_pattern` | PROVED (CONDITIONAL: all followers, the robot included, are within `1/4` of their rows, and there is another follower) |
| last phase: the reading `Final` is the true `Ξ` | `pattern_unique`, `final_iff` | PROVED (CONDITIONAL: `n ≥ 5`; `Full`, `Pattern` and `Legit` at the true `Ξ`; for even `n` a leader near its base) |
| a follower has at most one destination in the three cases of the statement | `followerStep_dest_unique` | PROVED (CONDITIONAL: every other follower is `Good`, i.e. on `Ξ` or on its row; case 2 needs the served robot on its row exactly, case 3 needs everybody within `1/4`) |
| views with a follower between `Ξ` and its row | - | NOT STATED |
| the ambiguous reading of `Final`, for the leaders | - | NOT STATED |
| invalid starts | - | NOT STATED |
| the reading `Final` for `n = 3, 4` | - | NOT STATED (P6, task 6874) |

**Not covered.**
* *Robots in transit.*  Moves are non-rigid and Looks may be stale, so a follower can be seen, or can
  stop, strictly between `Ξ` and its row.  It is then not `Good`, and `pattern_of_good`,
  `served_reading`, `waiting_stays` and cases 1 and 2 of `followerStep_dest_unique` say nothing about such a
  view; case 3 applies only if everybody is within `1/4` of the rows.  No invariant of the runs can
  supply `Good` for a robot in transit.  P2 is refuted for this program (task 6871) and the program is
  being revised; the views in transit belong to that revision (task 6886).
* *The ambiguous reading.*  If all followers are on `Ξ` and have one colour, `Final` can hold for a false
  `Ξ'` that has `Ξ` as a row (second case of `pattern_of_good`).  `waiting_stays` shows that a waiting
  follower then stays; that a leader does not act on the false `Ξ'` is not shown.
* *Invalid starts*: grids that are neither in the service nor in the last phase.
* *Small teams*: `pattern_unique` and `final_iff` say nothing for `n = 3, 4`, and `signals_sideOK` nothing
  for a leader with only one follower (each leader for `n = 4`).
-/

namespace MobilityMatters.Survey.Separation.Async

noncomputable section

open scoped Classical

/-! ## The signal points -/

/-- P4, as stated in `Program.lean`: a signal point determines `Ξ`, the side, the column and the rank. -/
def P4_decode : Prop := ∀ (n κ : ℕ) (b Ξ Ξ' : ℝ) (i i' k k' : ℕ) (s s' : ℝ),
  1 ≤ i → 1 ≤ i' → 2 * i < n → 2 * i' < n → 1 ≤ k → k ≤ κ → 1 ≤ k' → k' ≤ κ →
  (s = 1 ∨ s = -1) → (s' = 1 ∨ s' = -1) →
  sig n κ b Ξ (b + s * i) k = sig n κ b Ξ' (b + s' * i') k' →
    Ξ = Ξ' ∧ s = s' ∧ i = i' ∧ k = k'

/-- The signal angle of the column at distance `i` and the rank `k`. -/
def theta (n κ i k : ℕ) : ℝ := (((i : ℝ) - 1) * κ + k) * (Real.pi / (n * κ))

theorem sig_eval (n κ : ℕ) (b Ξ : ℝ) {i : ℕ} (k : ℕ) {s : ℝ} (hi : 1 ≤ i) (hs : s = 1 ∨ s = -1) :
    sig n κ b Ξ (b + s * i) k =
      (b + s * (Real.cos (theta n κ i k) / 3), Ξ - Real.sin (theta n κ i k) / 3) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have e : b + s * i - b = s * i := by ring
  have ha : |s * (i : ℝ)| = i := by
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_pos hi']
    · rw [neg_one_mul, abs_neg, abs_of_pos hi']
  have hg : Real.sign (s * (i : ℝ)) = s := by
    rcases hs with rfl | rfl
    · rw [one_mul, Real.sign_of_pos hi']
    · rw [neg_one_mul, Real.sign_of_neg (by linarith)]
  unfold sig ang theta
  rw [e, ha, hg]

/-- The signal angles are strictly between `0` and `π / 2`. -/
theorem theta_mem {n κ i k : ℕ} (hi : 1 ≤ i) (hn : 2 * i < n) (hk : 1 ≤ k) (hκ : k ≤ κ) :
    0 < theta n κ i k ∧ theta n κ i k < Real.pi / 2 := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hκ' : (k : ℝ) ≤ κ := by exact_mod_cast hκ
  have hn' : 2 * (i : ℝ) < n := by exact_mod_cast hn
  have hκ0 : (0 : ℝ) < κ := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hu : 0 < Real.pi / (n * κ) := div_pos Real.pi_pos (mul_pos hn0 hκ0)
  have h0 : 0 ≤ ((i : ℝ) - 1) * κ := mul_nonneg (by linarith) hκ0.le
  refine ⟨mul_pos (by linarith) hu, ?_⟩
  have h1 : (((i : ℝ) - 1) * κ + k) < n * κ / 2 := by nlinarith
  calc theta n κ i k < n * κ / 2 * (Real.pi / (n * κ)) := mul_lt_mul_of_pos_right h1 hu
    _ = Real.pi / 2 := by field_simp

theorem theta_inj {n κ i i' k k' : ℕ} (hi : 1 ≤ i) (hi' : 1 ≤ i') (hn : 0 < n) (hk : 1 ≤ k)
    (hκ : k ≤ κ) (hk' : 1 ≤ k') (hκ' : k' ≤ κ) (h : theta n κ i k = theta n κ i' k') :
    i = i' ∧ k = k' := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hu : Real.pi / (n * κ) ≠ 0 := (div_pos Real.pi_pos (mul_pos hn0 hκ0)).ne'
  have h1 := mul_right_cancel₀ hu h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' hi'
  have h2 : a * κ + k = a' * κ + k' := by
    push_cast at h1
    have : (a : ℝ) * κ + k = a' * κ + k' := by linarith
    exact_mod_cast this
  have key : a = a' := by
    rcases lt_trichotomy a a' with hl | hl | hl
    · have := Nat.mul_le_mul_right κ (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this; omega
    · exact hl
    · have := Nat.mul_le_mul_right κ (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this; omega
  subst key
  exact ⟨rfl, by omega⟩

/-- **P4** (p. 188): the signals can be decoded. -/
theorem p4_decode : P4_decode := by
  intro n κ b Ξ Ξ' i i' k k' s s' hi hi' hn hn' hk hκ hk' hκ' hs hs' h
  rw [sig_eval n κ b Ξ k hi hs, sig_eval n κ b Ξ' k' hi' hs', Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨p, q⟩ := theta_mem hi hn hk hκ
  obtain ⟨p', q'⟩ := theta_mem hi' hn' hk' hκ'
  have c := Real.cos_pos_of_mem_Ioo ⟨by linarith, q⟩
  have c' := Real.cos_pos_of_mem_Ioo ⟨by linarith, q'⟩
  have hss : s = s' := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | (exfalso; linarith)
  subst hss
  have hc : Real.cos (theta n κ i k) = Real.cos (theta n κ i' k') := by
    rcases hs with rfl | rfl <;> linarith
  have ht := Real.injOn_cos ⟨p.le, by linarith⟩ ⟨p'.le, by linarith⟩ hc
  obtain ⟨e1, e2⟩ := theta_inj hi hi' (by omega) hk hκ hk' hκ' ht
  rw [ht] at h2
  exact ⟨by linarith, rfl, e1, e2⟩

/-! ## Columns and bases -/

/-- The abscissa `u` is a column of the grid of `n` robots. -/
def OnCol (n : ℕ) (u : ℝ) : Prop := ∃ j : ℕ, j < n ∧ u = j - half n

theorem base_odd {n : ℕ} (h : Odd n) {b : ℝ} : Base n b ↔ b = 0 := by unfold Base; rw [ite_eq_left h]

theorem base_even {n : ℕ} (h : ¬ Odd n) {b : ℝ} : Base n b ↔ b = half n ∨ b = -half n := by
  unfold Base; rw [ite_eq_right h]

/-- A follower served from the base `b` is `i` columns away from it, `1 ≤ i < n / 2`. -/
theorem col_offset {n : ℕ} {b u : ℝ} (hb : Base n b) (hu : OnCol n u) (ho : Own b u)
    (hf : Foll n u) : ∃ (i : ℕ) (s : ℝ), 1 ≤ i ∧ 2 * i < n ∧ (s = 1 ∨ s = -1) ∧ u = b + s * i := by
  obtain ⟨j, hj, rfl⟩ := hu
  have hne : (j : ℝ) - half n ≠ b := fun h => hf b hb (by unfold Near; rw [h]; norm_num)
  by_cases hn : Odd n
  · obtain ⟨p, rfl⟩ := hn
    have e : half (2 * p + 1) = p := by unfold half; push_cast; ring
    rw [base_odd ⟨p, rfl⟩] at hb
    subst hb
    rw [e] at hne ⊢
    have hjp : j ≠ p := fun h => hne (by rw [h]; ring)
    rcases lt_or_gt_of_ne hjp with h | h
    · refine ⟨p - j, -1, by omega, by omega, Or.inr rfl, ?_⟩
      rw [Nat.cast_sub h.le]; ring
    · refine ⟨j - p, 1, by omega, by omega, Or.inl rfl, ?_⟩
      rw [Nat.cast_sub h.le]; ring
  · obtain ⟨p, hp⟩ := Nat.not_odd_iff_even.1 hn
    have e : half n = p - 1 / 2 := by unfold half; rw [hp]; push_cast; ring
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    unfold Own at ho
    rcases (base_even hn).1 hb with rfl | rfl
    · rw [e] at hne ho ⊢
      have h1 : (0 : ℝ) ≤ j - (p - 1 / 2) := nonneg_of_mul_nonneg_left ho (by linarith)
      have h2 : p ≤ j := by
        by_contra hc
        have : (j : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : j + 1 ≤ p)
        linarith
      have h3 : j ≠ n - 1 := fun h => hne (by
        have : (j : ℝ) + 1 = p + p := by exact_mod_cast (by omega : j + 1 = p + p)
        linarith)
      refine ⟨n - 1 - j, -1, by omega, by omega, Or.inr rfl, ?_⟩
      have : ((n - 1 - j : ℕ) : ℝ) + j + 1 = p + p := by
        exact_mod_cast (by omega : n - 1 - j + j + 1 = p + p)
      linarith
    · rw [e] at hne ho ⊢
      have h1 : (j : ℝ) - (p - 1 / 2) ≤ 0 := by nlinarith
      have h2 : j < p := by
        by_contra hc
        have : (p : ℝ) ≤ j := by exact_mod_cast (by omega : p ≤ j)
        linarith
      have h3 : j ≠ 0 := fun h => hne (by rw [h]; push_cast; ring)
      exact ⟨j, 1, by omega, by omega, Or.inl rfl, by ring⟩

/-- A column belongs to one leader. -/
theorem own_unique {n : ℕ} {b b' u : ℝ} (hb : Base n b) (hb' : Base n b') (hu : OnCol n u)
    (ho : Own b u) (ho' : Own b' u) : b = b' := by
  by_cases hn : Odd n
  · rw [(base_odd hn).1 hb, (base_odd hn).1 hb']
  · obtain ⟨j, hj, rfl⟩ := hu
    obtain ⟨p, hp⟩ := Nat.not_odd_iff_even.1 hn
    have e : half n = p - 1 / 2 := by unfold half; rw [hp]; push_cast; ring
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    have key : 0 ≤ ((j : ℝ) - half n) * half n → 0 ≤ ((j : ℝ) - half n) * -half n → False := by
      intro h1 h2
      rw [e] at h1 h2
      have h3 : (0 : ℝ) ≤ j - (p - 1 / 2) := nonneg_of_mul_nonneg_left h1 (by linarith)
      have h4 : (j : ℝ) - (p - 1 / 2) ≤ 0 := by nlinarith
      have h5 : ((2 * j + 1 : ℕ) : ℝ) = (2 * p : ℕ) := by push_cast; linarith
      have h6 : 2 * j + 1 = 2 * p := by exact_mod_cast h5
      omega
    unfold Own at ho ho'
    rcases (base_even hn).1 hb with rfl | rfl <;> rcases (base_even hn).1 hb' with rfl | rfl
    · rfl
    · exact (key ho ho').elim
    · exact (key ho' ho).elim
    · rfl

variable {m : ℕ}

/-- **P4 on the grid**: one position of a leader is a signal for one column, one rank and one `Ξ`. -/
theorem signals_decode {n : ℕ} {K : Finset (Fin m)} {Q Q' : GridView m} {b Ξ Ξ' : ℝ}
    {l T T' : ℝ × ℝ} {k k' : ℕ} (hb : Base n b) (hT : OnCol n T.1) (hT' : OnCol n T'.1)
    (h : Signals n K Q b l Ξ T k) (h' : Signals n K Q' b l Ξ' T' k') :
    Ξ = Ξ' ∧ T.1 = T'.1 ∧ k = k' := by
  obtain ⟨e, h1, h2, ho, hf, -⟩ := h
  obtain ⟨e', h1', h2', ho', hf', -⟩ := h'
  obtain ⟨i, s, hi, hin, hs, hu⟩ := col_offset hb hT ho hf
  obtain ⟨i', s', hi', hin', hs', hu'⟩ := col_offset hb hT' ho' hf'
  rw [e, hu, hu'] at e'
  obtain ⟨r1, r2, r3, r4⟩ :=
    p4_decode n K.card b Ξ Ξ' i i' k k' s s' hi hi' hin hin' h1 h2 h1' h2' hs hs' e'
  exact ⟨r1, by rw [hu, hu', r2, r3], r4⟩

/-- An active signal has one `Ξ`. -/
theorem activeAt_unique {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {b Ξ Ξ' : ℝ} {l : ℝ × ℝ}
    (hb : Base n b) (hQ : ∀ q ∈ Q, Foll n q.1.1 → OnCol n q.1.1)
    (h : ActiveAt n K Q b l Ξ) (h' : ActiveAt n K Q b l Ξ') : Ξ = Ξ' := by
  obtain ⟨q, hq, k, hs, -⟩ := h
  obtain ⟨q', hq', k', hs', -⟩ := h'
  exact (signals_decode hb (hQ q hq hs.2.2.2.2.1) (hQ q' hq' hs'.2.2.2.2.1) hs hs').1

/-- Rule G1 gives at most one destination. -/
theorem obey_dest_unique {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u : ℝ} {t t' : ℝ × ℝ}
    (hu : OnCol n u)
    (hl : ∀ b, Base n b → ∀ l ∈ Q, ∀ l' ∈ Q, Near l.1.1 b → Near l'.1.1 b → l.1 = l'.1)
    (h : Obey n K Q u t) (h' : Obey n K Q u t') : t = t' := by
  obtain ⟨b, hb, l, hlQ, hn, Ξ, k, hs, rfl⟩ := h
  obtain ⟨b', hb', l', hlQ', hn', Ξ', k', hs', rfl⟩ := h'
  obtain rfl := own_unique hb hb' hu hs.2.2.2.1 hs'.2.2.2.1
  rw [← hl b hb l hlQ l' hlQ' hn hn'] at hs'
  obtain ⟨rfl, -, rfl⟩ := signals_decode hb hu hu hs hs'
  rfl

/-! ## Ranks -/

theorem rk_le (K : Finset (Fin m)) (c : Fin m) : rk K c ≤ K.card := Finset.card_filter_le _ _

theorem rk_pos {K : Finset (Fin m)} {c : Fin m} (h : c ∈ K) : 1 ≤ rk K c :=
  Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨h, le_rfl⟩⟩

theorem rk_lt {K : Finset (Fin m)} {c c' : Fin m} (h' : c' ∈ K) (hl : c < c') : rk K c < rk K c' := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨c', ?_, ?_⟩)
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hl.le⟩
  · exact Finset.mem_filter.2 ⟨h', le_rfl⟩
  · intro hx
    exact absurd (Finset.mem_filter.1 hx).2 (not_le.2 hl)

/-- Two present colours have two ranks. -/
theorem rk_eq_of_mem {K : Finset (Fin m)} {c c' : Fin m} (h : c ∈ K) (h' : c' ∈ K)
    (e : rk K c = rk K c') : c = c' := by
  rcases lt_trichotomy c c' with hl | hl | hl
  · exact absurd e (rk_lt h' hl).ne
  · exact hl
  · exact absurd e (rk_lt h hl).ne'

/-- A leader that has stopped on its way to a signal point recognises the column and the rank. -/
theorem onRay_decode {n : ℕ} {K : Finset (Fin m)} {b u Ξ : ℝ} {q q' : (ℝ × ℝ) × Fin m}
    (hb : Base n b) (hq : OnCol n q.1.1) (hq' : OnCol n q'.1.1) (ho : Own b q.1.1)
    (ho' : Own b q'.1.1) (hf : Foll n q.1.1) (hf' : Foll n q'.1.1) (hc : q.2 ∈ K) (hc' : q'.2 ∈ K)
    (h : OnRay n K b u Ξ q) (h' : OnRay n K b u Ξ q') : q.1.1 = q'.1.1 ∧ q.2 = q'.2 := by
  obtain ⟨i, s, hi, hin, hs, hu⟩ := col_offset hb hq ho hf
  obtain ⟨i', s', hi', hin', hs', hu'⟩ := col_offset hb hq' ho' hf'
  obtain ⟨r, hr, h1, h2⟩ := h
  obtain ⟨r', hr', h1', h2'⟩ := h'
  have unit3 : ∀ (i k : ℕ) (s : ℝ), 1 ≤ i → (s = 1 ∨ s = -1) →
      ((sig n K.card b Ξ (b + s * i) k).1 - b) ^ 2 + ((sig n K.card b Ξ (b + s * i) k).2 - Ξ) ^ 2 =
        1 / 9 := by
    intro i k s hi hs
    rw [sig_eval n K.card b Ξ k hi hs]
    have := Real.sin_sq_add_cos_sq (theta n K.card i k)
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    calc _ = (s ^ 2 * Real.cos (theta n K.card i k) ^ 2 + Real.sin (theta n K.card i k) ^ 2) / 9 := by
          ring
      _ = 1 / 9 := by rw [hs2, one_mul, add_comm, this]
  have a := unit3 i (rk K q.2) s hi hs
  have a' := unit3 i' (rk K q'.2) s' hi' hs'
  unfold sigOf at h1 h2 h1' h2'
  rw [hu] at h1 h2
  rw [hu'] at h1' h2'
  have hrr : r = r' := by
    have e1 : (u - b) ^ 2 + (0 - Ξ) ^ 2 = r ^ 2 * (1 / 9) := by rw [← a, h1, h2]; ring
    have e2 : (u - b) ^ 2 + (0 - Ξ) ^ 2 = r' ^ 2 * (1 / 9) := by rw [← a', h1', h2']; ring
    have e3 : r ^ 2 = r' ^ 2 := by linarith
    exact (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 e3
  subst hrr
  have e1 := mul_left_cancel₀ hr.ne' (h1.symm.trans h1')
  have e2 := mul_left_cancel₀ hr.ne' (h2.symm.trans h2')
  obtain ⟨-, r2, r3, r4⟩ := p4_decode n K.card b Ξ Ξ i i' _ _ s s' hi hi' hin hin' (rk_pos hc)
    (rk_le K _) (rk_pos hc') (rk_le K _) hs hs' (Prod.ext (by linarith) (by linarith))
  exact ⟨by rw [hu, hu', r2, r3], rk_eq_of_mem hc hc' r4⟩

/-! ## One reading of `Ξ` during the service -/

/-- Two readings under which one robot is good are equal or at least `3/2` apart. -/
theorem good_unique {K : Finset (Fin m)} {Ξ Ξ' : ℝ} {q : (ℝ × ℝ) × Fin m} (hc : q.2 ∈ K)
    (h : Good K Ξ q) (h' : Good K Ξ' q) (hd : |Ξ - Ξ'| < 3 / 2) : Ξ = Ξ' := by
  have hr : (1 : ℝ) ≤ rk K q.2 := by exact_mod_cast rk_pos hc
  obtain ⟨d1, d2⟩ := abs_lt.1 hd
  unfold Good Right row at h h'
  rcases h with h | h <;> rcases h' with h' | h' <;> linarith

theorem sideOK_height {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {b Ξ : ℝ} {l : ℝ × ℝ}
    (h : SideOK n K Q b l Ξ) : 0 ≤ Ξ - l.2 ∧ Ξ - l.2 ≤ 1 / 3 := by
  obtain ⟨-, h1, h2, -⟩ := h
  have h3 := sq_nonneg |l.1 - b|
  exact ⟨by linarith, by nlinarith⟩

/-- A leader in its half disc is read with one `Ξ`, as soon as it serves some follower. -/
theorem sideOK_unique {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {b Ξ Ξ' : ℝ} {l : ℝ × ℝ}
    {q : (ℝ × ℝ) × Fin m} (hq : q ∈ Q) (hc : q.2 ∈ K) (hf : Foll n q.1.1) (ho : Own b q.1.1)
    (h : SideOK n K Q b l Ξ) (h' : SideOK n K Q b l Ξ') : Ξ = Ξ' := by
  obtain ⟨a1, a2⟩ := sideOK_height h
  obtain ⟨b1, b2⟩ := sideOK_height h'
  exact good_unique hc (h.1 q hq hf ho) (h'.1 q hq hf ho) (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- A leader on its way in the half disc under `Ξ` gives no signal with another `Ξ'`: a robot that
stopped early is not misread, if its leader serves a second follower. -/
theorem signals_sideOK {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {b Ξ Ξ' : ℝ} {l T : ℝ × ℝ}
    {k : ℕ} {q : (ℝ × ℝ) × Fin m} (hq : q ∈ Q) (hc : q.2 ∈ K) (hf : Foll n q.1.1)
    (ho : Own b q.1.1) (hT : q.1 ≠ T) (h : SideOK n K Q b l Ξ) (h' : Signals n K Q b l Ξ' T k) :
    Ξ' = Ξ := by
  obtain ⟨a1, a2⟩ := sideOK_height h
  obtain ⟨e, -, -, -, -, hg⟩ := h'
  have e2 : l.2 = Ξ' - Real.sin (ang n K.card b T.1 k) / 3 := by rw [e]; rfl
  have s1 := Real.sin_le_one (ang n K.card b T.1 k)
  have s2 := Real.neg_one_le_sin (ang n K.card b T.1 k)
  exact good_unique hc (hg q hq hf ho hT) (h.1 q hq hf ho) (abs_lt.2 ⟨by linarith, by linarith⟩)

/-! ## The test `Final` during the service -/

theorem nat_close {a b : ℕ} (h : |(a : ℝ) - b| < 1) : a = b := by
  have h1 : |((a : ℤ) - b : ℤ)| < 1 := by
    have : ((|((a : ℤ) - b : ℤ)| : ℤ) : ℝ) < 1 := by push_cast; exact h
    exact_mod_cast this
  have := Int.abs_lt_one_iff.1 h1
  omega

/-- If all followers are good for `Ξ`, a final pattern has the same `Ξ`, or all followers are on `Ξ`
and have one colour, whose row in the pattern is `Ξ`. -/
theorem pattern_of_good {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {Ξ Ξ' : ℝ}
    (hQ : ∀ q ∈ Q, Foll n q.1.1 → Good K Ξ q) (hP : Pattern n K Q Ξ') :
    (Ξ' = Ξ ∧ ∀ q ∈ Q, Foll n q.1.1 → Right K Ξ q) ∨
      ∃ r : ℕ, Ξ = row Ξ' r ∧ ∀ q ∈ Q, Foll n q.1.1 → q.1.2 = Ξ ∧ rk K q.2 = r := by
  obtain ⟨⟨w, hw, hwf, hwr⟩, hoff, -⟩ := hP
  rcases hQ w hw hwf with h | h
  · right
    refine ⟨rk K w.2, h ▸ hwr, fun q hq hf => ?_⟩
    have ho := (hoff q hq hf).1
    rcases hQ q hq hf with hg | hg
    · refine ⟨hg, nat_close (lt_of_le_of_lt ?_ (by norm_num : (1 : ℝ) / 4 < 1))⟩
      have e : off K Ξ' q = (rk K q.2 : ℝ) - rk K w.2 := by
        unfold Right row at hwr; unfold off row; rw [hg, ← h, hwr]; ring
      rwa [e] at ho
    · exfalso
      have hx := rows_not_confused (h ▸ hwr : Ξ = row Ξ' (rk K w.2)) (rk K q.2) (rk K q.2)
      unfold Right at hg
      unfold off at ho
      rw [hg] at ho
      linarith
  · left
    have e : Ξ' = Ξ := by unfold Right row at h hwr; linarith
    refine ⟨e, fun q hq hf => ?_⟩
    rcases hQ q hq hf with hg | hg
    · exfalso
      have ho := (abs_le.1 (hoff q hq hf).1).2
      have : (0 : ℝ) ≤ rk K q.2 := Nat.cast_nonneg _
      unfold off row at ho
      linarith
    · exact hg

/-- **D5 for the served robot.**  It is on the row `k` of its signal, the other followers are good.
Whatever colour `c` it tries for itself, a final pattern has the true `Ξ`, `c` is the colour of the
signal, and all other followers are on their rows. -/
theorem served_reading {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {Ξ Ξ' u : ℝ} {c : Fin m} {k : ℕ}
    (hQ : ∀ q ∈ Q, Foll n q.1.1 → Good K Ξ q) (hne : ∃ q ∈ Q, Foll n q.1.1) (hu : Foll n u)
    (hT : 0 = row Ξ k) (hP : Pattern n K (insert ((u, 0), c) Q) Ξ') :
    Ξ' = Ξ ∧ rk K c = k ∧ ∀ q ∈ Q, Foll n q.1.1 → Right K Ξ q := by
  obtain ⟨⟨w, hw, hwf, hwr⟩, hoff, -⟩ := hP
  have hoT := (hoff _ (Finset.mem_insert_self _ _) hu).1
  have hoQ := fun q hq hf => (hoff q (Finset.mem_insert_of_mem hq) hf).1
  have e : Ξ' = Ξ := by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · obtain ⟨q, hq, hf⟩ := hne
      have ho := hoQ q hq hf
      have hz : Ξ' - Ξ = (rk K c : ℝ) - k := by
        unfold Right row at hwr; unfold row at hT
        simp only at hwr; linarith
      rcases hQ q hq hf with hg | hg
      · exfalso
        have hx : off K Ξ' q = ((rk K q.2 + k : ℕ) : ℤ) - (rk K c : ℤ) + 1 / 2 := by
          unfold off row; rw [hg]; push_cast; linarith
        rw [hx] at ho
        obtain ⟨o1, o2⟩ := abs_le.1 ho
        rcases le_or_gt (rk K c) (rk K q.2 + k) with hl | hl
        · have : (rk K c : ℝ) ≤ ((rk K q.2 + k : ℕ) : ℝ) := by exact_mod_cast hl
          push_cast at this o1 o2; linarith
        · have : ((rk K q.2 + k : ℕ) : ℝ) + 1 ≤ rk K c := by exact_mod_cast hl
          push_cast at this o1 o2; linarith
      · have hx : off K Ξ' q = (k : ℝ) - rk K c := by
          unfold Right at hg; unfold off; rw [hg]; unfold row; linarith
        rw [hx] at ho
        have := nat_close (lt_of_le_of_lt ho (by norm_num))
        rw [this] at hz; linarith
    · rcases hQ w hw hwf with h | h
      · exfalso
        have hx := rows_not_confused (h ▸ hwr : Ξ = row Ξ' (rk K w.2)) k (rk K c)
        unfold off at hoT
        simp only at hoT
        rw [← hT] at hx
        linarith
      · unfold Right row at h hwr; linarith
  subst e
  refine ⟨rfl, ?_, fun q hq hf => ?_⟩
  · refine nat_close (lt_of_le_of_lt ?_ (by norm_num : (1 : ℝ) / 4 < 1))
    have hx : off K Ξ' ((u, 0), c) = (rk K c : ℝ) - k := by
      unfold off; simp only; rw [hT]; unfold row; ring
    rwa [hx] at hoT
  · rcases hQ q hq hf with hg | hg
    · exfalso
      have ho := (abs_le.1 (hoQ q hq hf)).2
      have : (0 : ℝ) ≤ rk K q.2 := Nat.cast_nonneg _
      unfold off row at ho
      linarith
    · exact hg

/-- The ambiguous case does no harm: a follower that waits on `Ξ` (height `0`), while all other
followers are good and every leader in the column of its base is on `Ξ`, stays where it is. -/
theorem waiting_stays {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {Ξ' u : ℝ} {c : Fin m}
    {t : ℝ × ℝ} (hQ : ∀ q ∈ Q, Foll n q.1.1 → Good K 0 q) (hu : Foll n u)
    (hl : ∀ b, Base n b → ∀ l ∈ Q, l.1.1 = b → l.1.2 = 0)
    (h : LastAs n K (insert ((u, 0), c) Q) u c Ξ' t) : t = (u, 0) := by
  obtain ⟨hF, -, hS⟩ := h
  have hQ' : ∀ q ∈ insert (((u, 0) : ℝ × ℝ), c) Q, Foll n q.1.1 → Good K 0 q := by
    intro q hq hf
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact Or.inl rfl
    · exact hQ q hq hf
  have hr : row Ξ' (rk K c) = 0 := by
    rcases pattern_of_good hQ' hF.1 with ⟨-, h⟩ | ⟨r, h, h'⟩
    · have h1 := h _ (Finset.mem_insert_self _ _) hu
      have : (0 : ℝ) ≤ rk K c := Nat.cast_nonneg _
      unfold Right row at h1
      simp only at h1
      linarith
    · rw [(h' _ (Finset.mem_insert_self _ _) hu).2]; exact h.symm
  have hno : ∀ b, ¬ Needs n K (insert ((u, 0), c) Q) Ξ' u c b := by
    rintro b ⟨hb, -, l, hlQ, h1, -, h2⟩
    refine h2 ?_
    rw [hr]
    rcases Finset.mem_insert.1 hlQ with rfl | hlQ
    · rfl
    · exact hl b hb l hlQ h1
  rcases hS with ⟨⟨b, hb, -⟩, -⟩ | ⟨-, ⟨⟨b, hb⟩, -⟩ | ⟨-, ht⟩⟩
  · exact (hno b hb).elim
  · exact (hno b hb).elim
  · rw [ht, hr]

/-! ## The last phase -/

/-- **A follower finds its own colour in the last phase.**  All followers are within `1/4` of their
rows under `Ξ`, the robot itself within `1/4` of the row `k`.  Whatever colour `c` it tries, a final
pattern is within `1/4` of `Ξ`, and `c` has rank `k`. -/
theorem own_colour_of_pattern {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {Ξ Ξ' u : ℝ} {c : Fin m}
    {k : ℕ} (hQ : ∀ q ∈ Q, Foll n q.1.1 → |off K Ξ q| ≤ 1 / 4) (hne : ∃ q ∈ Q, Foll n q.1.1)
    (hu : Foll n u) (hT : |0 - row Ξ k| ≤ 1 / 4) (hP : Pattern n K (insert ((u, 0), c) Q) Ξ') :
    |Ξ' - Ξ| ≤ 1 / 4 ∧ rk K c = k := by
  obtain ⟨⟨w, hw, hwf, hwr⟩, hoff, -⟩ := hP
  have hoT := (hoff _ (Finset.mem_insert_self _ _) hu).1
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  obtain ⟨o1, o2⟩ := abs_le.1 hoT
  unfold off row at o1 o2
  unfold row at t1 t2
  simp only at o1 o2
  rcases Finset.mem_insert.1 hw with rfl | hw
  · obtain ⟨q, hq, hf⟩ := hne
    obtain ⟨a1, a2⟩ := abs_le.1 (hQ q hq hf)
    obtain ⟨b1, b2⟩ := abs_le.1 (hoff q (Finset.mem_insert_of_mem hq) hf).1
    unfold off row at a1 a2 b1 b2
    unfold Right row at hwr
    simp only at hwr
    have hk : rk K c = k := nat_close (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [hk] at hwr
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, hk⟩
  · obtain ⟨a1, a2⟩ := abs_le.1 (hQ w hw hwf)
    unfold off row at a1 a2
    unfold Right row at hwr
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, nat_close (abs_lt.2 ⟨by linarith, by linarith⟩)⟩

/-- Every follower column is occupied in `Q`. -/
def Full (n : ℕ) (Q : GridView m) : Prop :=
  ∀ j : ℕ, j < n → Foll n (j - half n) → ∃ q ∈ Q, q.1.1 = j - half n

theorem off_shift (K : Finset (Fin m)) (Ξ Ξ' : ℝ) (q : (ℝ × ℝ) × Fin m) :
    off K Ξ' q = off K Ξ q - (Ξ' - Ξ) := by unfold off row; ring

/-- For odd `n` a pattern has no follower above its row. -/
theorem off_nonpos {n : ℕ} (hn : Odd n) {K : Finset (Fin m)} {Q : GridView m} {Ξ : ℝ}
    (hP : Pattern n K Q Ξ) {q : (ℝ × ℝ) × Fin m} (hq : q ∈ Q) (hf : Foll n q.1.1) :
    off K Ξ q ≤ 0 := by
  by_contra hc
  obtain ⟨b, hb, -, ⟨h, -⟩ | ⟨-, h⟩⟩ := (hP.2.1 q hq hf).2 (fun h => hc h.le)
  · exact hc h.le
  · exact h (by unfold Own; rw [(base_odd hn).1 hb, mul_zero])

/-- For odd `n` the followers on the first two columns right of the middle are not both below their
rows. -/
theorem odd_not_both {n : ℕ} (hn : Odd n) {K : Finset (Fin m)} {Q : GridView m} {Ξ : ℝ}
    (hP : Pattern n K Q Ξ) {q q' : (ℝ × ℝ) × Fin m} (hq : q ∈ Q) (hq' : q' ∈ Q)
    (hf : Foll n q.1.1) (hf' : Foll n q'.1.1) (e : q.1.1 = 1) (e' : q'.1.1 = 2)
    (h : off K Ξ q < 0) (h' : off K Ξ q' < 0) : False := by
  obtain ⟨b, hb⟩ := (hP.2.1 q hq hf).2 h.ne
  obtain ⟨b', hb'⟩ := (hP.2.1 q' hq' hf').2 h'.ne
  have z := (base_odd hn).1 hb.1
  have z' := (base_odd hn).1 hb'.1
  subst z z'
  have hc := hP.2.2 q hq q' hq' hf hf' 0 hb hb'
  have := hb'.2.1 q hq hf hc
  rw [e, e'] at this
  norm_num at this

/-- For even `n` a follower below its row calls its own leader, one above it the other leader. -/
theorem even_calls {n : ℕ} (hn : ¬ Odd n) {K : Finset (Fin m)} {Q : GridView m} {Ξ b : ℝ}
    (hb : Base n b) (hP : Pattern n K Q Ξ) {q : (ℝ × ℝ) × Fin m} (hq : q ∈ Q) (hf : Foll n q.1.1)
    (ho : 0 < q.1.1 * b) :
    (off K Ξ q < 0 → Calls n K Q Ξ q b) ∧ (0 < off K Ξ q → Calls n K Q Ξ q (-b)) := by
  have hbb : ∀ b', Base n b' → b' = b ∨ b' = -b := by
    intro b' hb'
    rcases (base_even hn).1 hb with rfl | rfl <;> rcases (base_even hn).1 hb' with rfl | rfl <;> simp
  constructor
  · intro h
    obtain ⟨b', hc⟩ := (hP.2.1 q hq hf).2 h.ne
    rcases hbb b' hc.1 with rfl | rfl
    · exact hc
    · exfalso
      rcases hc.2.2 with ⟨-, h1⟩ | ⟨h1, -⟩
      · unfold Own at h1; linarith
      · linarith
  · intro h
    obtain ⟨b', hc⟩ := (hP.2.1 q hq hf).2 h.ne'
    rcases hbb b' hc.1 with rfl | rfl
    · exfalso
      rcases hc.2.2 with ⟨h1, -⟩ | ⟨-, h1⟩
      · linarith
      · exact h1 ho.le
    · exact hc

/-- For even `n ≥ 6`: the followers one and two columns from the base `b`. -/
theorem even_pair {n : ℕ} (hn : ¬ Odd n) (h5 : 5 ≤ n) {Q : GridView m} (hF : Full n Q) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    (∃ q ∈ Q, Foll n q.1.1 ∧ q.1.1 = σ * (half n - 1)) ∧
      ∃ q ∈ Q, Foll n q.1.1 ∧ q.1.1 = σ * (half n - 2) := by
  have h6 : 6 ≤ n := by
    rcases Nat.lt_or_ge n 6 with h | h
    · exact absurd (by rw [show n = 5 by omega]; decide) hn
    · exact h
  have h6' : (6 : ℝ) ≤ n := by exact_mod_cast h6
  have hh : 5 / 2 ≤ half n := by unfold half; linarith
  have fol : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → Foll n (σ * (half n - x)) := by
    intro x h1 h2 b hb hc
    unfold Near at hc
    obtain ⟨c1, c2⟩ := abs_lt.1 hc
    rcases (base_even hn).1 hb with rfl | rfl <;> rcases hσ with rfl | rfl <;> linarith
  have main : ∀ x : ℕ, 1 ≤ x → x ≤ 2 → ∃ q ∈ Q, Foll n q.1.1 ∧ q.1.1 = σ * (half n - x) := by
    intro x h1 h2
    have hf := fol x (by exact_mod_cast h1) (by exact_mod_cast h2)
    have hj : ∃ j : ℕ, j < n ∧ σ * (half n - x) = j - half n := by
      rcases hσ with rfl | rfl
      · refine ⟨n - 1 - x, by omega, ?_⟩
        have : ((n - 1 - x : ℕ) : ℝ) + 1 + x = n := by exact_mod_cast (by omega : n - 1 - x + 1 + x = n)
        unfold half; linarith
      · exact ⟨x, by omega, by ring⟩
    obtain ⟨j, hjn, e⟩ := hj
    obtain ⟨q, hq, hq1⟩ := hF j hjn (e ▸ hf)
    exact ⟨q, hq, by rw [hq1, ← e]; exact hf, by rw [hq1, e]⟩
  exact ⟨by simpa using main 1 le_rfl (by norm_num), by simpa using main 2 (by norm_num) le_rfl⟩

/-- In the last phase the half of one leader has a follower on or below its row in the lower reading
and one above it, if there is a second, higher reading. -/
theorem even_half {n : ℕ} (hn : ¬ Odd n) (h5 : 5 ≤ n) {K : Finset (Fin m)} {Q : GridView m}
    {Ξ Ξ' σ : ℝ} (hF : Full n Q) (hσ : σ = 1 ∨ σ = -1) (hP : Pattern n K Q Ξ)
    (hP' : Pattern n K Q Ξ') (hlt : Ξ < Ξ') :
    (∃ q ∈ Q, Foll n q.1.1 ∧ |q.1.1 - σ * half n| ≤ 2 ∧ Calls n K Q Ξ' q (σ * half n)) ∧
      ∃ q ∈ Q, Foll n q.1.1 ∧ |q.1.1 - σ * half n| ≤ 2 ∧ Calls n K Q Ξ q (-(σ * half n)) := by
  obtain ⟨⟨q, hq, hf, e⟩, q', hq', hf', e'⟩ := even_pair hn h5 hF hσ
  have h5' : (5 : ℝ) ≤ n := by exact_mod_cast h5
  have hh : 2 ≤ half n := by unfold half; linarith
  have h6 : 5 / 2 ≤ half n := by
    have : 6 ≤ n := by
      rcases Nat.lt_or_ge n 6 with h | h
      · exact absurd (by rw [show n = 5 by omega]; decide) hn
      · exact h
    have : (6 : ℝ) ≤ n := by exact_mod_cast this
    unfold half; linarith
  have hb : Base n (σ * half n) := by
    rw [base_even hn]; rcases hσ with rfl | rfl <;> simp
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ho : 0 < q.1.1 * (σ * half n) := by
    have : q.1.1 * (σ * half n) = σ * σ * ((half n - 1) * half n) := by rw [e]; ring
    rw [this, hσ2, one_mul]; exact mul_pos (by linarith) (by linarith)
  have ho' : 0 < q'.1.1 * (σ * half n) := by
    have : q'.1.1 * (σ * half n) = σ * σ * ((half n - 2) * half n) := by rw [e']; ring
    rw [this, hσ2, one_mul]; exact mul_pos (by linarith) (by linarith)
  have aσ : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have d : |q.1.1 - σ * half n| = 1 := by
    rw [e, show σ * (half n - 1) - σ * half n = -σ by ring, abs_neg, aσ]
  have d' : |q'.1.1 - σ * half n| = 2 := by
    rw [e', show σ * (half n - 2) - σ * half n = -(σ * 2) by ring, abs_neg, abs_mul, aσ]; norm_num
  have f : |q.1.1 - -(σ * half n)| = 2 * half n - 1 := by
    rw [e, show σ * (half n - 1) - -(σ * half n) = σ * (2 * half n - 1) by ring, abs_mul, aσ,
      one_mul, abs_of_pos (by linarith)]
  have f' : |q'.1.1 - -(σ * half n)| = 2 * half n - 2 := by
    rw [e', show σ * (half n - 2) - -(σ * half n) = σ * (2 * half n - 2) by ring, abs_mul, aσ,
      one_mul, abs_of_pos (by linarith)]
  have c := even_calls hn hb hP hq hf ho
  have c' := even_calls hn hb hP hq' hf' ho'
  have g := even_calls hn hb hP' hq hf ho
  have g' := even_calls hn hb hP' hq' hf' ho'
  have s := off_shift K Ξ Ξ' q
  have s' := off_shift K Ξ Ξ' q'
  rcases le_or_gt (off K Ξ q) 0 with h | h <;> rcases le_or_gt (off K Ξ q') 0 with h' | h'
  · exfalso
    have k := g.1 (by linarith)
    have k' := g'.1 (by linarith)
    have := k'.2.1 q hq hf (hP'.2.2 q hq q' hq' hf hf' _ k k')
    rw [d, d'] at this; norm_num at this
  · exact ⟨⟨q, hq, hf, by rw [d]; norm_num, g.1 (by linarith)⟩, q', hq', hf', d'.le, c'.2 h'⟩
  · exact ⟨⟨q', hq', hf', d'.le, g'.1 (by linarith)⟩, q, hq, hf, by rw [d]; norm_num, c.2 h⟩
  · exfalso
    have k := c.2 h
    have k' := c'.2 h'
    have := k.2.1 q' hq' hf' (hP.2.2 q' hq' q hq hf' hf _ k' k)
    rw [f, f'] at this; linarith

theorem pattern_not_lt {n : ℕ} (h5 : 5 ≤ n) {K : Finset (Fin m)} {Q : GridView m} {Ξ Ξ' : ℝ}
    (hF : Full n Q) (hl : Odd n ∨ ∃ b, Base n b ∧ ∃ l ∈ Q, Near l.1.1 b)
    (hP : Pattern n K Q Ξ) (hL : Legit n K Q Ξ) (hP' : Pattern n K Q Ξ') (hL' : Legit n K Q Ξ') :
    ¬ Ξ < Ξ' := by
  intro hlt
  by_cases hn : Odd n
  · obtain ⟨p, hp⟩ := id hn
    have e : half n = p := by unfold half; rw [hp]; push_cast; ring
    have fol : ∀ x : ℕ, 1 ≤ x → x ≤ 2 → ∃ q ∈ Q, Foll n q.1.1 ∧ q.1.1 = x := by
      intro x h1 h2
      have hx : (((p + x : ℕ) : ℝ) - half n) = x := by rw [e]; push_cast; ring
      have hf : Foll n (x : ℝ) := by
        intro b hb hc
        rw [(base_odd hn).1 hb] at hc
        have : (1 : ℝ) ≤ x := by exact_mod_cast h1
        have := (abs_lt.1 hc).2
        linarith
      obtain ⟨q, hq, hq1⟩ := hF (p + x) (by omega) (by rw [hx]; exact hf)
      rw [hx] at hq1
      exact ⟨q, hq, hq1 ▸ hf, hq1⟩
    obtain ⟨q, hq, hf, e1⟩ := fol 1 le_rfl (by norm_num)
    obtain ⟨q', hq', hf', e2⟩ := fol 2 (by norm_num) le_rfl
    have a := off_nonpos hn hP hq hf
    have a' := off_nonpos hn hP hq' hf'
    have s := off_shift K Ξ Ξ' q
    have s' := off_shift K Ξ Ξ' q'
    exact odd_not_both hn hP' hq hq' hf hf' (by simpa using e1) (by simpa using e2)
      (by linarith) (by linarith)
  · obtain ⟨b, hb, l, hlQ, hlb⟩ := hl.resolve_left hn
    obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ b = σ * half n := by
      rcases (base_even hn).1 hb with rfl | rfl
      · exact ⟨1, Or.inl rfl, by ring⟩
      · exact ⟨-1, Or.inr rfl, by ring⟩
    obtain ⟨⟨q, hq, hf, d, c⟩, -⟩ := even_half hn h5 hF hσ hP hP' hlt
    obtain ⟨-, r, hr, hrf, dr, cr⟩ := even_half (σ := -σ) hn h5 hF
      (by rcases hσ with rfl | rfl <;> simp) hP hP' hlt
    rw [show -(-σ * half n) = σ * half n by ring] at cr
    have e1 := hL' q hq hf _ c l hlQ hlb
    have e2 := hL r hr hrf _ cr l hlQ hlb
    have h1 := cr.2.1 q hq hf (e1.symm.trans e2)
    have h6 : 5 / 2 ≤ half n := by
      have : 6 ≤ n := by
        rcases Nat.lt_or_ge n 6 with h | h
        · exact absurd (by rw [show n = 5 by omega]; decide) hn
        · exact h
      have : (6 : ℝ) ≤ n := by exact_mod_cast this
      unfold half; linarith
    obtain ⟨u1, u2⟩ := abs_le.1 dr
    have h2 := h1.trans d
    obtain ⟨v1, v2⟩ := abs_le.1 h2
    rcases hσ with rfl | rfl <;> linarith

/-- **The last phase has one reading** (`n ≥ 5`): two legitimate patterns on a full grid have the same
`Ξ`.  For even `n` one leader has to be in sight, which is the case for every robot. -/
theorem pattern_unique {n : ℕ} (h5 : 5 ≤ n) {K : Finset (Fin m)} {Q : GridView m} {Ξ Ξ' : ℝ}
    (hF : Full n Q) (hl : Odd n ∨ ∃ b, Base n b ∧ ∃ l ∈ Q, Near l.1.1 b)
    (hP : Pattern n K Q Ξ) (hL : Legit n K Q Ξ) (hP' : Pattern n K Q Ξ') (hL' : Legit n K Q Ξ') :
    Ξ' = Ξ :=
  le_antisymm (not_lt.1 (pattern_not_lt h5 hF hl hP hL hP' hL'))
    (not_lt.1 (pattern_not_lt h5 hF hl hP' hL' hP hL))

/-- The test `Final` reads the true `Ξ`, whenever the last signals under way are legitimate. -/
theorem final_iff {n : ℕ} (h5 : 5 ≤ n) {K : Finset (Fin m)} {Q : GridView m} {Ξ Ξ' : ℝ}
    (hF : Full n Q) (hl : Odd n ∨ ∃ b, Base n b ∧ ∃ l ∈ Q, Near l.1.1 b)
    (hP : Pattern n K Q Ξ) (hL : Legit n K Q Ξ) : Final n K Q Ξ' ↔ Ξ' = Ξ := by
  constructor
  · rintro ⟨h1, h2, -⟩
    exact pattern_unique h5 hF hl hP hL h1 (h2.resolve_right fun h => h Ξ hP hL)
  · rintro rfl
    exact ⟨hP, Or.inl hL, fun Ξ' h h' => (pattern_unique h5 hF hl hP hL h (h' hL)).le⟩

/-- At rest, with every follower on its row, the pattern holds and is legitimate. -/
theorem pattern_rest {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {Ξ : ℝ}
    (hne : ∃ q ∈ Q, Foll n q.1.1) (hQ : ∀ q ∈ Q, Foll n q.1.1 → Right K Ξ q) :
    Pattern n K Q Ξ ∧ Legit n K Q Ξ := by
  have h0 : ∀ q ∈ Q, Foll n q.1.1 → off K Ξ q = 0 := fun q hq hf => sub_eq_zero.2 (hQ q hq hf)
  have hc : ∀ q ∈ Q, Foll n q.1.1 → ∀ b, ¬ Calls n K Q Ξ q b := by
    rintro q hq hf b ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> rw [h0 q hq hf] at h <;> exact lt_irrefl _ h
  obtain ⟨q, hq, hf⟩ := hne
  refine ⟨⟨⟨q, hq, hf, hQ q hq hf⟩, fun q hq hf => ⟨?_, fun h => (h (h0 q hq hf)).elim⟩,
    fun q hq _ _ hf _ b h => (hc q hq hf b h).elim⟩, fun q hq hf b h => (hc q hq hf b h).elim⟩
  rw [h0 q hq hf]; norm_num

/-! ## One destination for a follower -/

/-- The test `Final` has at most one reading. -/
theorem final_reading_unique {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {Ξ Ξ' : ℝ}
    (h : Final n K Q Ξ) (h' : Final n K Q Ξ') : Ξ = Ξ' := by
  obtain ⟨p, l, u⟩ := h
  obtain ⟨p', l', u'⟩ := h'
  by_cases hL : Legit n K Q Ξ
  · have hL' := l'.resolve_right fun h => h Ξ p hL
    exact le_antisymm (u' Ξ p fun _ => hL) (u Ξ' p' fun _ => hL')
  · have hL' := l.resolve_left hL Ξ' p'
    exact le_antisymm (u' Ξ p fun h => (hL' h).elim) (u Ξ' p' fun h => (hL h).elim)

theorem sel_eq {A : Prop} {X Y : ℝ × ℝ → Prop} {t t' : ℝ × ℝ} (hX : X t → X t' → t = t')
    (hY : Y t → Y t' → t = t') (h : Sel A (X t) (Y t)) (h' : Sel A (X t') (Y t')) : t = t' := by
  rcases h with ⟨a, h⟩ | ⟨a, h⟩ <;> rcases h' with ⟨a', h'⟩ | ⟨a', h'⟩
  · exact hX h h'
  · exact (a' a).elim
  · exact (a a').elim
  · exact hY h h'

/-- Rule G2 gives at most one destination for each colour that the robot tries. -/
theorem lastAs_unique {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u Ξ Ξ' : ℝ} {c : Fin m}
    {t t' : ℝ × ℝ} (h : LastAs n K Q u c Ξ t) (h' : LastAs n K Q u c Ξ' t') : t = t' := by
  obtain ⟨hF, -, hS⟩ := h
  obtain ⟨hF', -, hS'⟩ := h'
  obtain rfl := final_reading_unique hF hF'
  exact sel_eq (X := fun t => t = _) (Y := fun t => Sel _ (t = _) (t = _))
    (fun a b => a.trans b.symm)
    (sel_eq (X := fun t => t = _) (Y := fun t => t = _) (fun a b => a.trans b.symm)
      fun a b => a.trans b.symm) hS hS'

/-- **A follower has at most one destination** in the service and in the last phase: it waits on `Ξ`
(first case), it is on the row of its signal while the others are good (second case), or all followers
are within `1/4` of their rows (third case). -/
theorem followerStep_dest_unique {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u Ξ : ℝ} {k : ℕ}
    {t t' : ℝ × ℝ} (hu : OnCol n u) (hf : Foll n u)
    (hl : ∀ b, Base n b → ∀ l ∈ Q, ∀ l' ∈ Q, Near l.1.1 b → Near l'.1.1 b → l.1 = l'.1)
    (hS : (Ξ = 0 ∧ (∀ q ∈ Q, Foll n q.1.1 → Good K Ξ q) ∧
        ∀ b, Base n b → ∀ l ∈ Q, l.1.1 = b → l.1.2 = 0) ∨
      ((∃ q ∈ Q, Foll n q.1.1) ∧ 0 = row Ξ k ∧ ∀ q ∈ Q, Foll n q.1.1 → Good K Ξ q) ∨
      ((∃ q ∈ Q, Foll n q.1.1) ∧ |0 - row Ξ k| ≤ 1 / 4 ∧
        ∀ q ∈ Q, Foll n q.1.1 → |off K Ξ q| ≤ 1 / 4))
    (h : FollowerStep n K Q u t) (h' : FollowerStep n K Q u t') : t = t' := by
  refine sel_eq (X := Obey n K Q u)
    (Y := fun t => ∃ c ∈ K, ∃ Ξ, LastAs n K (insert ((u, 0), c) Q) u c Ξ t) (obey_dest_unique hu hl) ?_ h h'
  rintro ⟨c, hc, Ξ1, h1⟩ ⟨c', hc', Ξ2, h2⟩
  rcases hS with ⟨rfl, hQ, hb⟩ | ⟨hne, hT, hQ⟩ | ⟨hne, hT, hQ⟩
  · rw [waiting_stays hQ hf hb h1, waiting_stays hQ hf hb h2]
  · obtain rfl : c = c' := rk_eq_of_mem hc hc'
      ((served_reading hQ hne hf hT h1.1.1).2.1.trans (served_reading hQ hne hf hT h2.1.1).2.1.symm)
    exact lastAs_unique h1 h2
  · obtain rfl : c = c' := rk_eq_of_mem hc hc'
      ((own_colour_of_pattern hQ hne hf hT h1.1.1).2.trans
        (own_colour_of_pattern hQ hne hf hT h2.1.1).2.symm)
    exact lastAs_unique h1 h2

end

end MobilityMatters.Survey.Separation.Async
