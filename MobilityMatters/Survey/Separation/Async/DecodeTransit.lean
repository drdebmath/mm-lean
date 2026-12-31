module

public import MobilityMatters.Survey.Separation.Async.Revised
public import MobilityMatters.Survey.Separation.Async.Decode

@[expose] public section

/-!
# P4 of the revised program for `separation/async`: the signals, with followers in transit

Hub task 6893, on the revised program of task 6886 (`Async/Revised.lean`).  Source:
[Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", p. 187 (the bases
of the leaders) and p. 188 (SIGNAL, LAST SIGNAL).  The rules are SEPARATELINES **with corrections**; the
rows at `k + 1/2` (repair D5) and the frame rules are ours, so the results are not claims of the paper.
Everything here is geometry of one view in grid units; no run occurs.

| source | Lean name | status |
|---|---|---|
| `P4_transit` of `Revised.lean`; p. 188: a follower stays or goes to its own row, a leader's destination is in its closed lower half disc | `p4_transit` | PROVED (as stated there: for every view with `Serving`, `σ = ±1` and the robot not in `Q`; the last two are not used) |
| the part for a follower | `Serving.follower_dest` | PROVED (CONDITIONAL: `Serving` for `Q` with the robot; the robot is a follower, `Foll n u`; `t` is a destination by `FollowerStep`) |
| the part for a leader | `Serving.leader_dest` | PROVED (CONDITIONAL: `Serving` for `Q` with the robot; `b` is a base and the robot is near it; `t` is a destination by `LeaderStep`, for any `σ`) |
| p. 188: a signal in the view has the true `Ξ` | `Serving.signal_height` | PROVED (CONDITIONAL: `Serving` for `R`; `b` is a base and `l` a leader of `R` near `b`; `T` is on a column, `OnCol n T.1`; `hQ`: `Q` contains every robot of `R` that is not at `T`; `l` signals to `T` with the height `Ξ'`, as read in `Q`) |
| a signal point is in the closed lower half disc: height at most `Ξ`, squared distance from `(b, Ξ)` at most `(1/3)^2` | `sig_disc` | PROVED (CONDITIONAL: `b` is a base; the abscissa `v` is a column, `OnCol n v`, of a follower, `Foll n v`, that `b` serves, `Own b v`; the rank is in `1, …, κ`) |
| D5: no height `Ξ'` gives a `Pattern` in which the robot has a wrong own colour | `Serving.no_wrong_colour` | PROVED (CONDITIONAL: `Serving` for `Q` with the robot; the robot is a follower on its row and is served by the base `b`; the rank of the tried colour `c'` is not its own; `hgb`: every follower of `Q` in the half of `b`, outside the column of `q`, is `Good`; `hgo`: every follower of `Q` in the other half is `Good`; refuted is `hP`: `Pattern` for `Q` with the robot coloured `c'`. Of `q` only `Own b q.1.1` is assumed: it is the exception in `hgb`, neither in transit nor in the view by hypothesis) |
| every reachable view of the signalling phase satisfies `Serving` | - | NOT SHOWN here (tasks 6875 and 6876) |

**What `Serving` asks** (`Revised.lean`): `n ≥ 5`; one robot in each column, the followers exactly on
their columns; at least two colours, none of them with one robot only; every leader at its base or off its
column in the closed lower half disc; every follower on `Ξ`, on its row, or strictly between the two
while a leader shows its signal; every signal shown is a right one; some follower is not on its row.
Leaders stopped on their way to a signal point are included.

**Not covered.** That the reachable views satisfy `Serving` is not shown: it belongs to tasks 6875 and
6876.  The last phase and invalid grids are other cases.  No survey row is proved here.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised

noncomputable section

open scoped Classical

variable {m : ℕ}

/-! ## Columns and signal points -/

/-- Every base serves two columns of followers. -/
theorem two_columns {n : ℕ} (hn : 5 ≤ n) {b : ℝ} (hb : Base n b) :
    ∃ i < n, ∃ j < n, i ≠ j ∧ (¬ Base n ((i : ℝ) - half n) ∧ Own b ((i : ℝ) - half n)) ∧
      ¬ Base n ((j : ℝ) - half n) ∧ Own b ((j : ℝ) - half n) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases ho : Odd n
  · have hb0 := (base_odd ho).1 hb
    subst hb0
    refine ⟨0, by omega, 1, by omega, by omega, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [base_odd ho]; unfold half; push_cast; intro e; linarith
    · unfold Own; rw [mul_zero]
    · rw [base_odd ho]; unfold half; push_cast; intro e; linarith
    · unfold Own; rw [mul_zero]
  · rcases (base_even ho).1 hb with rfl | rfl
    · have e2 : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      have e3 : ((n - 3 : ℕ) : ℝ) = n - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
      refine ⟨n - 2, by omega, n - 3, by omega, by omega, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [base_even ho, e2]; unfold half; rintro (e | e) <;> linarith
      · rw [e2]; unfold Own half; exact mul_nonneg (by linarith) (by linarith)
      · rw [base_even ho, e3]; unfold half; rintro (e | e) <;> linarith
      · rw [e3]; unfold Own half; exact mul_nonneg (by linarith) (by linarith)
    · refine ⟨1, by omega, 2, by omega, by omega, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [base_even ho]; unfold half; push_cast; rintro (e | e) <;> linarith
      · unfold Own half; push_cast
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · rw [base_even ho]; unfold half; push_cast; rintro (e | e) <;> linarith
      · unfold Own half; push_cast
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- There are at most two bases. -/
theorem base_third {n : ℕ} {b b₁ b₂ : ℝ} (hb : Base n b) (h₁ : Base n b₁) (h₂ : Base n b₂)
    (n₁ : b₁ ≠ b) (n₂ : b₂ ≠ b) : b₁ = b₂ := by
  by_cases ho : Odd n
  · rw [(base_odd ho).1 h₁, (base_odd ho).1 h₂]
  · rcases (base_even ho).1 hb with rfl | rfl <;> rcases (base_even ho).1 h₁ with rfl | rfl <;>
      rcases (base_even ho).1 h₂ with rfl | rfl <;>
      first | rfl | exact absurd rfl n₁ | exact absurd rfl n₂

/-- A signal point is in the closed lower half disc of its base: its height is at most `Ξ`, and its
squared distance from `(b, Ξ)` is at most `(1/3)^2`. -/
theorem sig_disc {n κ k : ℕ} {b Ξ v : ℝ} (hb : Base n b) (hv : OnCol n v) (ho : Own b v)
    (hf : Foll n v) (h1 : 1 ≤ k) (h2 : k ≤ κ) :
    (sig n κ b Ξ v k).2 ≤ Ξ ∧
      |(sig n κ b Ξ v k).1 - b| ^ 2 + ((sig n κ b Ξ v k).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 := by
  obtain ⟨i, s, hi, hin, hs, rfl⟩ := col_offset hb hv ho hf
  obtain ⟨p, q⟩ := theta_mem hi hin h1 h2
  have hsin := Real.sin_pos_of_pos_of_lt_pi p (by linarith [Real.pi_pos])
  have hc := Real.sin_sq_add_cos_sq (theta n κ i k)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [sig_eval n κ b Ξ k hi hs]
  refine ⟨by show Ξ - _ ≤ Ξ; linarith, le_of_eq ?_⟩
  show |b + s * (Real.cos (theta n κ i k) / 3) - b| ^ 2 +
    (Ξ - Real.sin (theta n κ i k) / 3 - Ξ) ^ 2 = _
  rw [sq_abs]
  calc _ = (s ^ 2 * Real.cos (theta n κ i k) ^ 2 + Real.sin (theta n κ i k) ^ 2) / 9 := by ring
    _ = (1 / 3) ^ 2 := by rw [hs2, one_mul, add_comm, hc]; norm_num

namespace Serving

variable {n : ℕ} {K : Finset (Fin m)} {R Q : GridView m} {Ξ u b : ℝ} {c : Fin m}

/-! ## The robots of a view in the signalling phase -/

theorem mem_colour (h : Serving n K R Ξ) {q : (ℝ × ℝ) × Fin m} (hq : q ∈ R) : q.2 ∈ K := by
  have := Finset.mem_image_of_mem Prod.snd hq
  rwa [h.colours] at this

theorem onCol (h : Serving n K R Ξ) {q : (ℝ × ℝ) × Fin m} (hq : q ∈ R) (hf : Foll n q.1.1) :
    OnCol n q.1.1 := by
  obtain ⟨i, hi, hc⟩ := h.col q hq
  exact ⟨i, hi, (hc.foll hf).1⟩

theorem leader_unique (h : Serving n K R Ξ) (hb : Base n b) {l l' : (ℝ × ℝ) × Fin m} (hl : l ∈ R)
    (hl' : l' ∈ R) (h1 : Near l.1.1 b) (h2 : Near l'.1.1 b) : l = l' := by
  obtain ⟨j, -, rfl⟩ := base_index (by have := h.n5; omega) hb
  exact h.inj l hl l' hl' j (.inl ⟨hb, h1⟩) (.inl ⟨hb, h2⟩)

theorem near_of_wide (h : Serving n K R Ξ) (hb : Base n b) {q : (ℝ × ℝ) × Fin m} (hq : q ∈ R)
    (hw : Wide q.1.1 b) : Near q.1.1 b := by
  obtain ⟨i, -, hi⟩ := h.col q hq
  rcases hi with ⟨hbi, hc⟩ | ⟨hbi, hc⟩
  · rwa [wide_unique h.n5 hb hbi hw (wide_of_near hc)]
  · exact (inner_of_fcol h.n5 hbi (.inr ⟨hbi, hc⟩) b hb hw).elim

/-- The robot in a column of the followers. -/
theorem follower_at (h : Serving n K R Ξ) {i : ℕ} (hi : i < n) (hb : ¬ Base n ((i : ℝ) - half n)) :
    ∃ q ∈ R, Foll n q.1.1 ∧ q.1.1 = (i : ℝ) - half n := by
  obtain ⟨q, hq, hc⟩ := h.full i hi
  have hf := foll_of_col (by have := h.n5; omega) hb hc
  exact ⟨q, hq, hf, (hc.foll hf).1⟩

/-- Every base serves a follower outside the column `x`. -/
theorem served_ne (h : Serving n K R Ξ) (hb : Base n b) (x : ℝ) :
    ∃ q ∈ R, Foll n q.1.1 ∧ Own b q.1.1 ∧ q.1.1 ≠ x := by
  obtain ⟨i, hi, j, hj, hij, ⟨bi, oi⟩, bj, oj⟩ := two_columns h.n5 hb
  obtain ⟨q, hq, hf, e⟩ := h.follower_at hi bi
  obtain ⟨q', hq', hf', e'⟩ := h.follower_at hj bj
  by_cases hx : q.1.1 = x
  · refine ⟨q', hq', hf', e' ▸ oj, fun hx' => hij ?_⟩
    have : (i : ℝ) = j := by linarith
    exact_mod_cast this
  · exact ⟨q, hq, hf, e ▸ oi, hx⟩

/-- A follower that is neither on `Ξ` nor on its row is in transit, and its own leader shows its
signal. -/
theorem transit (h : Serving n K R Ξ) {q : (ℝ × ℝ) × Fin m} (hq : q ∈ R) (hf : Foll n q.1.1)
    (hg : ¬ Good K Ξ q) : ∃ b, Base n b ∧ Own b q.1.1 ∧ ∃ l ∈ R, Near l.1.1 b ∧
      Signals n K R b l.1 Ξ q.1 (rk K q.2) ∧ q.1.2 ≠ row Ξ (rk K q.2) := by
  obtain ⟨-, -, b, hb, l, hl, hln, hs⟩ := (h.place q hq hf).resolve_left hg
  exact ⟨b, hb, hs.2.2.2.1, l, hl, hln, hs, fun e => hg (.inr e)⟩

/-- **A signal in the view has the true `Ξ`**, also if another follower is in transit.  The leader `l`
of `R` is near the base `b` and signals to `T`, a point on a column, with the height `Ξ'`.  The signal is
read in `Q`, which contains every robot of `R` that is not at `T` (`hQ`). -/
theorem signal_height (h : Serving n K R Ξ) (hb : Base n b) {l : (ℝ × ℝ) × Fin m} (hl : l ∈ R)
    (hln : Near l.1.1 b) {T : ℝ × ℝ} {Ξ' : ℝ} {k : ℕ} (hT : OnCol n T.1)
    (hQ : ∀ q ∈ R, q.1 ≠ T → q ∈ Q) (hs : Signals n K Q b l.1 Ξ' T k) : Ξ' = Ξ := by
  obtain ⟨q, hq, hf, ho, hne⟩ := h.served_ne hb T.1
  have hqT : q.1 ≠ T := fun e => hne (by rw [e])
  have hg' := hs.2.2.2.2.2 q (hQ q hq hqT) hf ho hqT
  by_cases hg : Good K Ξ q
  · obtain ⟨d1, d2, -⟩ := h.disc l hl b hb hln
    have e2 : l.1.2 = Ξ' - Real.sin (ang n K.card b T.1 k) / 3 := by rw [hs.1]; rfl
    have s1 := Real.sin_le_one (ang n K.card b T.1 k)
    have s2 := Real.neg_one_le_sin (ang n K.card b T.1 k)
    have d3 := sq_nonneg |l.1.1 - b|
    have d4 : Ξ - l.1.2 ≤ 1 / 3 := by nlinarith
    exact good_unique (h.mem_colour hq) hg' hg (abs_lt.2 ⟨by linarith, by linarith⟩)
  · obtain ⟨b₁, hb₁, ho₁, l₁, hl₁, hn₁, hs₁, -⟩ := h.transit hq hf hg
    obtain rfl := own_unique hb hb₁ (h.onCol hq hf) ho ho₁
    obtain rfl := h.leader_unique hb hl hl₁ hln hn₁
    exact (signals_decode hb hT (h.onCol hq hf) hs hs₁).1

/-! ## The followers -/

/-- **A wrong own colour gives no pattern.**  The robot is a follower on its row, in the half of the base
`b`.  Every follower of `Q` in this half is `Good`, except possibly in the column of `q` (`hgb`), and every
follower of `Q` in the other half is `Good` (`hgo`).  Then no colour `c'` whose rank is not that of its own
colour gives a pattern (`hP` is refuted), for any height `Ξ'`.  Here `q` is only the exception in `hgb`:
it is not assumed to be in transit or in the view.  For odd `n` the only base serves all followers, and
`hgo` is empty. -/
theorem no_wrong_colour (h : Serving n K (insert ((u, 0), c) Q) Ξ) (hf : Foll n u)
    (hT : 0 = row Ξ (rk K c)) {c' : Fin m} (hc' : rk K c' ≠ rk K c) (hb : Base n b) (hbu : Own b u)
    {q : (ℝ × ℝ) × Fin m} (hqb : Own b q.1.1)
    (hgb : ∀ r ∈ Q, Foll n r.1.1 → Own b r.1.1 → r.1.1 ≠ q.1.1 → Good K Ξ r)
    (hgo : ∀ r ∈ Q, Foll n r.1.1 → ¬ Own b r.1.1 → Good K Ξ r) {Ξ' : ℝ}
    (hP : Pattern n K (insert ((u, 0), c') Q) Ξ') : False := by
  have hself := Finset.mem_insert_self (((u, 0) : ℝ × ℝ), c') Q
  have hoT := abs_le.1 (hP.2.1 _ hself hf).1
  have eT : off K Ξ' ((u, 0), c') = (rk K c' : ℝ) - rk K c + (Ξ - Ξ') := by
    unfold off; rw [hT]; unfold row; ring
  -- the numbers: another good follower is on `Ξ`, `1/4` off its row, opposite to the robot itself
  have num : ∀ r ∈ Q, Foll n r.1.1 → Good K Ξ r → r.1.2 = Ξ ∧
      ((off K Ξ' r = 1 / 4 ∧ off K Ξ' ((u, 0), c') = -(1 / 4)) ∨
        (off K Ξ' r = -(1 / 4) ∧ off K Ξ' ((u, 0), c') = 1 / 4)) := by
    intro r hr hrf hg
    have ho := abs_le.1 (hP.2.1 r (Finset.mem_insert_of_mem hr) hrf).1
    rcases hg with hg | hg
    · refine ⟨hg, ?_⟩
      have er : off K Ξ' r = (rk K r.2 : ℝ) + 1 / 2 + (Ξ - Ξ') := by
        unfold off; rw [hg]; unfold row; ring
      rw [er] at ho ⊢
      rw [eT] at hoT ⊢
      rcases Nat.lt_or_ge (rk K r.2 + rk K c) (rk K c') with hz | hz
      · have : (rk K r.2 : ℝ) + rk K c + 1 ≤ rk K c' := by exact_mod_cast hz
        exact .inr ⟨by linarith [ho.1, hoT.2], by linarith [ho.1, hoT.2]⟩
      · have : (rk K c' : ℝ) ≤ rk K r.2 + rk K c := by exact_mod_cast hz
        exact .inl ⟨by linarith [ho.2, hoT.1], by linarith [ho.2, hoT.1]⟩
    · exfalso
      have er : off K Ξ' r = Ξ - Ξ' := by
        unfold Right at hg; unfold off; rw [hg]; unfold row; ring
      rw [er] at ho
      rw [eT] at hoT
      exact hc' (nat_close (abs_lt.2 ⟨by linarith [ho.2, hoT.1], by linarith [ho.1, hoT.2]⟩))
  have toQ : ∀ r ∈ insert (((u, 0) : ℝ × ℝ), c) Q, r.1.1 ≠ u → r ∈ Q := fun r hr hne =>
    (Finset.mem_insert.1 hr).resolve_left fun e => hne (by rw [e])
  by_cases hn : Odd n
  · -- odd `n`: nobody is above its row
    have hb0 := (base_odd hn).1 hb
    have own0 : ∀ x, Own b x := fun x => by unfold Own; rw [hb0, mul_zero]
    have r0 : ∃ r ∈ Q, Foll n r.1.1 ∧ r.1.1 ≠ q.1.1 := by
      have h5 := h.n5
      have hr : (5 : ℝ) ≤ n := by exact_mod_cast h5
      have nb : ∀ i : ℕ, i < 2 ∨ i = n - 1 → ¬ Base n ((i : ℝ) - half n) := by
        intro i hi
        rw [base_odd hn]
        rcases hi with hi | rfl
        · have : (i : ℝ) + 1 ≤ 2 := by exact_mod_cast hi
          unfold half; intro e; linarith
        · rw [Nat.cast_sub (by omega)]; unfold half; push_cast; intro e; linarith
      obtain ⟨r₁, m₁, f₁, e₁⟩ := h.follower_at (i := 0) (by omega) (nb _ (by omega))
      obtain ⟨r₂, m₂, f₂, e₂⟩ := h.follower_at (i := 1) (by omega) (nb _ (by omega))
      obtain ⟨r₃, m₃, f₃, e₃⟩ := h.follower_at (i := n - 1) (by omega) (nb _ (by omega))
      rw [Nat.cast_sub (by omega)] at e₃
      push_cast at e₁ e₂ e₃
      have n12 : r₁.1.1 ≠ r₂.1.1 := by rw [e₁, e₂]; intro e; linarith
      have n13 : r₁.1.1 ≠ r₃.1.1 := by rw [e₁, e₃]; intro e; linarith
      have n23 : r₂.1.1 ≠ r₃.1.1 := by rw [e₂, e₃]; intro e; linarith
      by_cases a1 : r₁.1.1 ≠ u ∧ r₁.1.1 ≠ q.1.1
      · exact ⟨r₁, toQ _ m₁ a1.1, f₁, a1.2⟩
      by_cases a2 : r₂.1.1 ≠ u ∧ r₂.1.1 ≠ q.1.1
      · exact ⟨r₂, toQ _ m₂ a2.1, f₂, a2.2⟩
      refine ⟨r₃, toQ _ m₃ fun e => ?_, f₃, fun e => ?_⟩
      · rw [← e] at a1 a2
        exact n12 ((not_not.1 fun x => a1 ⟨n13, x⟩).trans (not_not.1 fun x => a2 ⟨n23, x⟩).symm)
      · rw [← e] at a1 a2
        exact n12 ((not_not.1 fun x => a1 ⟨x, n13⟩).trans (not_not.1 fun x => a2 ⟨x, n23⟩).symm)
    obtain ⟨r, hr, hrf, hrq⟩ := r0
    have o1 := off_nonpos hn hP (Finset.mem_insert_of_mem hr) hrf
    have o2 := off_nonpos hn hP hself hf
    rcases (num r hr hrf (hgb r hr hrf (own0 _) hrq)).2 with ⟨e, -⟩ | ⟨-, e⟩ <;> linarith
  · -- even `n`: two followers of the other half have one colour and call one leader
    have h5 : (5 : ℝ) ≤ n := by exact_mod_cast h.n5
    have hh : 0 < half n := by unfold half; linarith
    have hb' : Base n (-b) := (base_neg n b).2 hb
    have hbne : -b ≠ b := by
      rcases (base_even hn).1 hb with rfl | rfl <;> intro e <;> linarith
    obtain ⟨i, hi, j, hj, hij, ⟨bi, oi⟩, bj, oj⟩ := two_columns h.n5 hb'
    have side : ∀ i : ℕ, i < n → Own (-b) ((i : ℝ) - half n) → ¬ Own b ((i : ℝ) - half n) :=
      fun i hi o o' => hbne (own_unique hb' hb ⟨i, hi, rfl⟩ o o')
    obtain ⟨r, mr, fr, er⟩ := h.follower_at hi bi
    obtain ⟨s, ms, fs, es⟩ := h.follower_at hj bj
    have sr : ¬ Own b r.1.1 := by rw [er]; exact side i hi oi
    have ss : ¬ Own b s.1.1 := by rw [es]; exact side j hj oj
    have qr : r ∈ Q := toQ r mr fun e => sr (e ▸ hbu)
    have qs : s ∈ Q := toQ s ms fun e => ss (e ▸ hbu)
    obtain ⟨hr1, hr2⟩ := num r qr fr (hgo r qr fr sr)
    obtain ⟨hs1, hs2⟩ := num s qs fs (hgo s qs fs ss)
    have hoff : off K Ξ' r = off K Ξ' s := by
      rcases hr2 with ⟨e, f⟩ | ⟨e, f⟩ <;> rcases hs2 with ⟨e', f'⟩ | ⟨e', f'⟩ <;> linarith
    have hcol : r.2 = s.2 := by
      refine rk_eq_of_mem (h.mem_colour mr) (h.mem_colour ms) ?_
      have : (rk K r.2 : ℝ) = rk K s.2 := by
        unfold off row at hoff; rw [hr1, hs1] at hoff; linarith
      exact_mod_cast this
    have pr : 0 < r.1.1 * -b := by unfold Own at sr; linarith [not_le.1 sr]
    have ps : 0 < s.1.1 * -b := by unfold Own at ss; linarith [not_le.1 ss]
    have ir := Finset.mem_insert_of_mem (b := (((u, 0) : ℝ × ℝ), c')) qr
    have is := Finset.mem_insert_of_mem (b := (((u, 0) : ℝ × ℝ), c')) qs
    have cr := even_calls hn hb' hP ir fr pr
    have cs := even_calls hn hb' hP is fs ps
    have fin : ∀ x, Calls n K (insert ((u, 0), c') Q) Ξ' r x →
        Calls n K (insert ((u, 0), c') Q) Ξ' s x → False := by
      intro x h1 h2
      have e := le_antisymm (h1.2.1 s is fs hcol.symm) (h2.2.1 r ir fr hcol)
      rw [er, es] at e
      have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      apply hij
      have : (i : ℝ) = j := by
        rcases abs_eq_abs.1 e with e | e
        · linarith
        · rcases (base_even hn).1 h1.1 with rfl | rfl <;> unfold half at e <;> linarith
      exact_mod_cast this
    rcases hr2 with ⟨e, -⟩ | ⟨e, -⟩
    · exact fin _ (cr.2 (by rw [e]; norm_num)) (cs.2 (by rw [← hoff, e]; norm_num))
    · exact fin _ (cr.1 (by rw [e]; norm_num)) (cs.1 (by rw [← hoff, e]; norm_num))

/-- **A follower stays or goes to its own row**, whoever is in transit. -/
theorem follower_dest (h : Serving n K (insert ((u, 0), c) Q) Ξ) (hf : Foll n u) {t : ℝ × ℝ}
    (ht : FollowerStep n K Q u t) : t = (u, 0) ∨ t = (u, row Ξ (rk K c)) := by
  have hself := Finset.mem_insert_self (((u, 0) : ℝ × ℝ), c) Q
  have hin : ∀ q ∈ Q, q ∈ insert (((u, 0) : ℝ × ℝ), c) Q := fun q hq => Finset.mem_insert_of_mem hq
  have hucol : OnCol n u := h.onCol hself hf
  have lead : ∀ b, Base n b → ∀ l ∈ insert (((u, 0) : ℝ × ℝ), c) Q, Near l.1.1 b → l ∈ Q :=
    fun b hb l hl hn => (Finset.mem_insert.1 hl).resolve_left fun e => hf b hb (by rw [e] at hn; exact hn)
  rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨-, ho⟩ | ⟨hno, ⟨-, rfl⟩ | ⟨-, c', hc', Ξ', hL⟩⟩⟩
  · exact .inl rfl
  · -- a signal
    obtain ⟨b, hb, l, hl, hln, Ξ', k, hs, rfl⟩ := ho
    obtain rfl : Ξ' = Ξ := h.signal_height hb (hin l hl) hln (T := (u, 0)) hucol
      (fun q hq hne => (Finset.mem_insert.1 hq).resolve_left fun e => hne (by rw [e])) hs
    have hk := h.right l (hin l hl) b hb hln _ hself k
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun q hq hqf hqo hne =>
        hs.2.2.2.2.2 q ((Finset.mem_insert.1 hq).resolve_left fun e => hne (by rw [e])) hqf hqo hne⟩
    exact .inr (by rw [hk])
  · exact .inl rfl
  · -- the last signals
    have hgself : Good K Ξ ((u, 0), c) := by
      by_contra hg
      obtain ⟨b, hb, -, l, hl, hln, hs, -⟩ := h.transit hself hf hg
      exact hno ⟨_, b, hb, l, lead b hb l hl hln, hln, Ξ, _,
        ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
          fun q hq => hs.2.2.2.2.2 q (hin q hq)⟩, rfl⟩
    -- a follower in transit is seen as such, unless the tried colour is wrong
    have seen : ∀ q ∈ Q, Foll n q.1.1 → ¬ Good K Ξ q → ∃ b, Base n b ∧ Own b q.1.1 ∧ Own b u ∧
        ¬ Good K Ξ ((u, 0), c') ∧
        ∀ r ∈ Q, Foll n r.1.1 → Own b r.1.1 → r.1.1 ≠ q.1.1 → Good K Ξ r := by
      intro q hq hqf hg
      obtain ⟨b, hb, hqo, l, hl, hln, hs, hne⟩ := h.transit (hin q hq) hqf hg
      have key : ¬ (Own b u → Good K Ξ ((u, 0), c')) := by
        intro hx
        refine hL.2.1 b hb l (Finset.mem_insert_of_mem (lead b hb l hl hln)) hln Ξ
          ⟨q, Finset.mem_insert_of_mem hq, _, ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
            fun r hr hrf hro hrne => ?_⟩, hne⟩
        rcases Finset.mem_insert.1 hr with rfl | hr
        · exact hx hro
        · exact hs.2.2.2.2.2 r (hin r hr) hrf hro hrne
      rw [Classical.not_imp] at key
      exact ⟨b, hb, hqo, key.1, key.2, fun r hr hrf hro hrne =>
        hs.2.2.2.2.2 r (hin r hr) hrf hro fun e => hrne (by rw [e])⟩
    rcases hgself with h0 | h0
    · -- the robot waits on `Ξ`
      have h0' : 0 = Ξ := h0
      subst h0'
      refine .inl (waiting_stays (fun q hq hqf => ?_) hf (fun b hb l hl e => ?_) hL)
      · by_contra hg
        obtain ⟨-, -, -, -, hx, -⟩ := seen q hq hqf hg
        exact hx (.inl rfl)
      · exact (h.disc l (hin l hl) b hb (by unfold Near; rw [e]; norm_num)).2.2 e
    · -- the robot is on its row
      have hT : 0 = row Ξ (rk K c) := h0
      exfalso
      by_cases hall : ∀ q ∈ Q, Foll n q.1.1 → Good K Ξ q
      · obtain ⟨j, hj⟩ : ∃ b, Base n b := by
          by_cases hn : Odd n
          · exact ⟨0, (base_odd hn).2 rfl⟩
          · exact ⟨half n, (base_even hn).2 (.inl rfl)⟩
        obtain ⟨r, hr, hrf, -, hne⟩ := h.served_ne hj u
        have hrQ := (Finset.mem_insert.1 hr).resolve_left fun e => hne (by rw [e])
        have hR := (served_reading hall ⟨r, hrQ, hrf⟩ hf hT hL.1.1).2.2
        obtain ⟨q, hq, hqf, hq'⟩ := h.todo
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact hq' h0
        · exact hq' (hR q hq hqf)
      · push Not at hall
        obtain ⟨q, hq, hqf, hg⟩ := hall
        obtain ⟨b, hb, hqo, huo, hx, hgb⟩ := seen q hq hqf hg
        refine h.no_wrong_colour hf hT (fun e => hx (.inr ?_)) hb huo hqo hgb (fun r hr hrf hro => ?_)
          hL.1.1
        · show (0 : ℝ) = row Ξ (rk K c')
          rw [e]; exact hT
        · by_contra hg'
          obtain ⟨b', hb', hro', huo', -, -⟩ := seen r hr hrf hg'
          exact hro (own_unique hb hb' hucol huo huo' ▸ hro')

/-! ## The leaders -/

/-- **A leader's destination is in its closed lower half disc**, whoever is in transit. -/
theorem leader_dest {σ : ℝ} (h : Serving n K (insert ((u, 0), c) Q) Ξ) (hb : Base n b)
    (hu : Near u b) {t : ℝ × ℝ} (ht : LeaderStep σ n K Q b u t) :
    t.2 ≤ Ξ ∧ |t.1 - b| ^ 2 + (t.2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 := by
  have hself := Finset.mem_insert_self (((u, 0) : ℝ × ℝ), c) Q
  have hin : ∀ q ∈ Q, q ∈ insert (((u, 0) : ℝ × ℝ), c) Q := fun q hq => Finset.mem_insert_of_mem hq
  obtain ⟨d1, d2, d3⟩ : 0 ≤ Ξ ∧ |u - b| ^ 2 + (0 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 ∧ (u = b → 0 = Ξ) :=
    h.disc _ hself b hb hu
  have foQ : ∀ q ∈ insert (((u, 0) : ℝ × ℝ), c) Q, Foll n q.1.1 → q ∈ Q := fun q hq hf =>
    (Finset.mem_insert.1 hq).resolve_left fun e => hf b hb (by rw [e]; exact hu)
  have hstay : ((u, 0) : ℝ × ℝ).2 ≤ Ξ ∧
      |((u, 0) : ℝ × ℝ).1 - b| ^ 2 + (((u, 0) : ℝ × ℝ).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 := ⟨d1, d2⟩
  have hbase : ((b, Ξ) : ℝ × ℝ).2 ≤ Ξ ∧
      |((b, Ξ) : ℝ × ℝ).1 - b| ^ 2 + (((b, Ξ) : ℝ × ℝ).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 :=
    ⟨le_rfl, by simp only [sub_self, abs_zero]; norm_num⟩
  have mem_pts : ∀ p ∈ pts Q u, ∃ q ∈ insert (((u, 0) : ℝ × ℝ), c) Q, q.1 = p := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨_, hself, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨q, hin q hq, rfl⟩
  have tight : Tight n (pts Q u) := by
    intro p hp b' hb' hw
    obtain ⟨q, hq, rfl⟩ := mem_pts p hp
    exact h.near_of_wide hb' hq hw
  -- a follower in transit has an active signal of its leader
  have act : ∀ q ∈ Q, Foll n q.1.1 → ¬ Good K Ξ q → ∃ b', Base n b' ∧ Own b' q.1.1 ∧
      ∃ l ∈ insert (((u, 0) : ℝ × ℝ), c) Q, Near l.1.1 b' ∧ ActiveAt n K Q b' l.1 Ξ ∧
        ∀ r ∈ Q, Foll n r.1.1 → Own b' r.1.1 → r.1 ≠ q.1 → Good K Ξ r := by
    intro q hq hqf hg
    obtain ⟨b', hb', ho, l, hl, hln, hs, hne⟩ := h.transit (hin q hq) hqf hg
    exact ⟨b', hb', ho, l, hl, hln, ⟨q, hq, _, ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      fun r hr => hs.2.2.2.2.2 r (hin r hr)⟩, hne⟩, fun r hr => hs.2.2.2.2.2 r (hin r hr)⟩
  rcases ht with ⟨-, rfl⟩ | ⟨ha, ht⟩
  · exact hstay
  have served : ∀ q ∈ Q, Foll n q.1.1 → Own b q.1.1 → Good K Ξ q := by
    intro q hq hqf ho
    by_contra hg
    obtain ⟨b', hb', ho', l, hl, hln, hact, -⟩ := act q hq hqf hg
    obtain rfl := own_unique hb hb' (h.onCol (hin q hq) hqf) ho ho'
    obtain rfl := h.leader_unique hb hl hself hln hu
    exact ha ⟨tight, Ξ, hact⟩
  have side : SideOK n K Q b (u, 0) Ξ := ⟨served, d1, d2, d3⟩
  rcases ht with ⟨⟨hub, p, hp, p', hp', hne, hi, hi', e, e'⟩, rfl⟩ | ⟨-, ⟨-, rfl⟩ |
    ⟨-, ⟨hnt, -⟩ | ⟨-, ht⟩⟩⟩
  · -- two followers at the height of the leader: this height is `Ξ`
    have hΞ : Ξ = 0 := by
      have d4 : Ξ ≤ 1 / 3 := by nlinarith [sq_nonneg |u - b|]
      have hgood : ∀ q : (ℝ × ℝ) × Fin m, q.1.2 = 0 → Good K Ξ q → Ξ = 0 := by
        rintro q h0 (hg | hg)
        · rw [← hg, h0]
        · unfold Right row at hg
          have : (0 : ℝ) ≤ rk K q.2 := Nat.cast_nonneg _
          linarith
      obtain ⟨q, hq, rfl⟩ := mem_pts p hp
      obtain ⟨q', hq', rfl⟩ := mem_pts p' hp'
      have hqQ := foQ q hq hi.foll
      have hqQ' := foQ q' hq' hi'.foll
      by_contra hΞ
      obtain ⟨b₁, hb₁, o₁, l₁, hl₁, n₁, -, g₁⟩ := act q hqQ hi.foll fun hg => hΞ (hgood q e hg)
      obtain ⟨b₂, hb₂, o₂, -⟩ := act q' hqQ' hi'.foll fun hg => hΞ (hgood q' e' hg)
      have x₁ : b₁ ≠ b := by
        rintro rfl; exact hΞ (hgood q e (served q hqQ hi.foll o₁))
      have x₂ : b₂ ≠ b := by
        rintro rfl; exact hΞ (hgood q' e' (served q' hqQ' hi'.foll o₂))
      obtain rfl := base_third hb hb₁ hb₂ x₁ x₂
      exact hΞ (hgood q' e' (g₁ q' hqQ' hi'.foll o₂ hne.symm))
    subst hΞ
    rw [sq_abs] at d2
    refine ⟨by show -(1 / 4 : ℝ) ≤ 0; norm_num, ?_⟩
    show |(u + b) / 2 - b| ^ 2 + (-(1 / 4) - 0) ^ 2 ≤ (1 / 3 : ℝ) ^ 2
    rw [sq_abs]
    nlinarith
  · exact hstay
  · exact (hnt tight).elim
  -- without an active signal of the other leader the rule for the service applies
  have serv : (¬ ∃ Ξ, OtherActive n K Q b Ξ) → Service n K Q b u Ξ := by
    intro hno
    refine ⟨side, .inr ⟨hno, fun b' hb' hne l hl hln => ⟨fun q hq hqf ho => ?_,
      h.disc l (hin l hl) b' hb' hln⟩, ?_⟩⟩
    · by_contra hg
      obtain ⟨b₁, hb₁, o₁, l₁, hl₁, n₁, hact, -⟩ := act q hq hqf hg
      obtain rfl := own_unique hb' hb₁ (h.onCol (hin q hq) hqf) ho o₁
      obtain rfl := h.leader_unique hb' (hin l hl) hl₁ hln n₁
      exact hno ⟨Ξ, b', hb', hne, l, hl, hln, hact⟩
    · obtain ⟨q, hq, hqf, hr⟩ := h.todo
      exact ⟨q, foQ q hq hqf, hqf, hr⟩
  rcases ht with ⟨-, Ξ₁, hs, ht⟩ | ⟨hns, ⟨-, rfl⟩ | ⟨hno, -⟩⟩
  · obtain ⟨r, hr, hrf, hro, -⟩ := h.served_ne hb 0
    obtain rfl : Ξ = Ξ₁ := sideOK_unique (foQ r hr hrf) (h.mem_colour hr) hrf hro side hs.1
    have hsig : ∀ q ∈ Q, Todo n K b Ξ q → (sigOf n K b Ξ q).2 ≤ Ξ ∧
        |(sigOf n K b Ξ q).1 - b| ^ 2 + ((sigOf n K b Ξ q).2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 :=
      fun q hq ht => sig_disc hb (h.onCol (hin q hq) ht.1) ht.2.1 ht.1
        (rk_pos (h.mem_colour (hin q hq))) (rk_le K _)
    rcases ht with ⟨-, ⟨-, q, hq, hqt, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, q, hq, hqt, -, rfl⟩ | ⟨-, rfl⟩⟩
    · exact hsig q hq hqt
    · exact hstay
    · exact hsig q hq hqt
    · exact hbase
  · exact hstay
  · exact (hns ⟨Ξ, serv hno⟩).elim

end Serving

/-- **P4 for the revised program** (p. 188): in every view that satisfies `Serving`, also with followers
in transit and leaders stopped on their way, a follower stays or goes to its own row and a leader's
destination is in its closed lower half disc. -/
theorem p4_transit : P4_transit := by
  intro m n σ K Q u c Ξ t _ _ h ht
  have hself := Finset.mem_insert_self (((u, 0) : ℝ × ℝ), c) Q
  refine ⟨fun hf => ?_, fun b hb hu => ?_⟩
  · rcases ht with ⟨-, ht⟩ | ⟨-, b, hb, hw, -⟩
    · exact h.follower_dest hf ht
    · exact (hf b hb (h.near_of_wide hb hself hw)).elim
  · rcases ht with ⟨hi, -⟩ | ⟨-, b', hb', hw, ht⟩
    · exact (hi b hb (wide_of_near hu)).elim
    · obtain rfl := wide_unique h.n5 hb hb' (wide_of_near hu) hw
      exact h.leader_dest hb hu ht

end

end MobilityMatters.Survey.Separation.Async.Revised
