module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.DiLuna2017Mutual.Run
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.ViewExt

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid ([DiLuna2017Mutual]): the view and the configuration

Hub task #1862.  A robot hides only robots behind it on the same ray, so the hull predicates of the
rules have the same value on the view of a robot and on the whole configuration; and what fairness
gives on an abstract run.

| source | Lean name | status |
|---|---|---|
| [DiLuna2017Mutual] sect. 2.3 p. 10: half-planes, lines, boundary, corners in view and configuration | `half_view`, `lined_view`, `onBdry_view`, `isExt_view` | PROVED |
| a supporting line can be turned until it meets a second robot | `exists_touch` | PROVED |
| fairness: a decision is carried out, a move ends | `decided_resolves`, `moving_resolves`, `exists_look` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program (IsExt)

/-- The inner product in coordinates. -/
theorem inn (x y : P) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The normal `n` turned by a right angle. -/
noncomputable def perp (n : P) : P := !₂[-(n 1), n 0]

@[simp] theorem perp0 (n : P) : perp n 0 = -(n 1) := by simp [perp]
@[simp] theorem perp1 (n : P) : perp n 1 = n 0 := by simp [perp]

theorem pext {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem ne_zero_iff (n : P) : n ≠ 0 ↔ 0 < n 0 * n 0 + n 1 * n 1 := by
  constructor
  · intro h
    rcases lt_or_eq_of_le (add_nonneg (mul_self_nonneg (n 0)) (mul_self_nonneg (n 1))) with h1 | h1
    · exact h1
    · exact absurd (pext (by simpa using (mul_self_add_mul_self_eq_zero.1 h1.symm).1)
        (by simpa using (mul_self_add_mul_self_eq_zero.1 h1.symm).2)) h
  · rintro h rfl
    simp at h

variable {k : ℕ} {c : Config k} {l : Fin k → Fin 3} {i : Fin k}

theorem mem_view {x : P × Fin 3} :
    x ∈ view c l i ↔ ∃ j, (j = i ∨ SeesOpaque c i j) ∧ x = (c j, l j) := by
  classical
  unfold view
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]

theorem mem_seen {y : P} :
    y ∈ seen (view c l i) ↔ ∃ j, (j = i ∨ SeesOpaque c i j) ∧ y = c j := by
  unfold seen
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := mem_view.1 hx
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, mem_view.2 ⟨j, hj, rfl⟩, rfl⟩

theorem mem_others (hc : Function.Injective c) {y : P} :
    y ∈ others (c i) (view c l i) ↔ ∃ j, j ≠ i ∧ SeesOpaque c i j ∧ y = c j := by
  unfold others
  rw [Finset.mem_erase, mem_seen]
  constructor
  · rintro ⟨h, j, hj, rfl⟩
    have hji : j ≠ i := fun h1 => h (by rw [h1])
    exact ⟨j, hji, hj.resolve_left hji, rfl⟩
  · rintro ⟨j, hj, hs, rfl⟩
    exact ⟨fun h => hj (hc h), j, Or.inr hs, rfl⟩

/-- Every robot is seen, or hidden behind a seen robot on the same ray. -/
theorem first (hc : Function.Injective c) {j : Fin k} (hj : j ≠ i) :
    ∃ m, m ≠ i ∧ SeesOpaque c i m ∧ ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ c m - c i = μ • (c j - c i) :=
  MobilityMatters.Survey.MutualVisibility.Shared.seen_first_common k c hc i j hj

theorem others_nonempty (hc : Function.Injective c) {j : Fin k} (hj : j ≠ i) :
    (others (c i) (view c l i)).Nonempty := by
  obtain ⟨m, hm, hs, -⟩ := first hc hj
  exact ⟨_, (mem_others hc).2 ⟨m, hm, hs, rfl⟩⟩

/-- A half-plane through the robot holds the view iff it holds all robots. -/
theorem half_view (hc : Function.Injective c) (n : P) :
    (∀ x ∈ seen (view c l i), inner ℝ (x - c i) n ≤ 0) ↔ ∀ j, inner ℝ (c j - c i) n ≤ 0 := by
  constructor
  · intro h j
    by_cases hj : j = i
    · rw [hj, sub_self, inner_zero_left]
    · obtain ⟨m, -, hs, μ, hμ, -, he⟩ := first hc hj
      have h1 := h _ (mem_seen.2 ⟨m, Or.inr hs, rfl⟩)
      rw [he, real_inner_smul_left] at h1
      by_contra h2
      linarith [mul_pos hμ (not_le.1 h2)]
  · intro h x hx
    obtain ⟨j, -, rfl⟩ := mem_seen.1 hx
    exact h j

theorem lined_view (hc : Function.Injective c) :
    Lined (c i) (seen (view c l i)) ↔ ∃ n : P, n ≠ 0 ∧ ∀ j, inner ℝ (c j - c i) n = 0 := by
  unfold Lined
  refine exists_congr fun n => and_congr Iff.rfl ⟨fun h j => ?_, fun h x hx => ?_⟩
  · by_cases hj : j = i
    · rw [hj, sub_self, inner_zero_left]
    · obtain ⟨m, -, hs, μ, hμ, -, he⟩ := first hc hj
      have h1 := h _ (mem_seen.2 ⟨m, Or.inr hs, rfl⟩)
      rw [he, real_inner_smul_left] at h1
      exact (mul_eq_zero.1 h1).resolve_left hμ.ne'
  · obtain ⟨j, -, rfl⟩ := mem_seen.1 hx
    exact h j

/-- Robot `i` is on a supporting line of the configuration. -/
def Supp (c : Config k) (i : Fin k) : Prop := ∃ n : P, n ≠ 0 ∧ ∀ j, inner ℝ (c j - c i) n ≤ 0

/-- **A supporting line can be turned** about its robot until it meets a second robot. -/
theorem exists_touch {j₀ : Fin k} (hj₀ : j₀ ≠ i) (h : Supp c i) :
    ∃ n : P, n ≠ 0 ∧ (∀ j, inner ℝ (c j - c i) n ≤ 0) ∧ ∃ a, a ≠ i ∧ inner ℝ (c a - c i) n = 0 := by
  classical
  obtain ⟨n, hn, hs⟩ := h
  by_cases h0 : ∃ a, a ≠ i ∧ inner ℝ (c a - c i) n = 0
  · exact ⟨n, hn, hs, h0⟩
  have hlt : ∀ j, j ≠ i → inner ℝ (c j - c i) n < 0 := fun j hj =>
    lt_of_le_of_ne (hs j) fun h1 => h0 ⟨j, hj, h1⟩
  obtain ⟨a, ha, hmax⟩ := (Finset.univ.filter (· ≠ i)).exists_max_image
    (fun j => inner ℝ (c j - c i) (perp n) / -inner ℝ (c j - c i) n) ⟨j₀, by simp [hj₀]⟩
  have ha' : a ≠ i := (Finset.mem_filter.1 ha).2
  set s := inner ℝ (c a - c i) (perp n) / -inner ℝ (c a - c i) n with hs1
  have hv : ∀ x : P, inner ℝ x (perp n + s • n) = inner ℝ x (perp n) + s * inner ℝ x n := by
    intro x; rw [inner_add_right, real_inner_smul_right]
  refine ⟨perp n + s • n, ?_, fun j => ?_, a, ha', ?_⟩
  · intro h1
    have h2 : inner ℝ (perp n) (perp n + s • n) = 0 := by rw [h1, inner_zero_right]
    rw [hv, inn, inn] at h2
    simp only [perp0, perp1] at h2
    have := (ne_zero_iff n).1 hn
    nlinarith
  · by_cases hj : j = i
    · rw [hj, sub_self, inner_zero_left]
    · have h1 := hmax j (by simp [hj])
      have h2 := hlt j hj
      rw [div_le_iff₀ (by linarith)] at h1
      rw [hv]; linarith
  · have h2 := hlt a ha'
    rw [hv, hs1, div_neg, neg_mul, div_mul_cancel₀ _ h2.ne, add_neg_cancel]

theorem onBdry_view (hc : Function.Injective c) {j₀ : Fin k} (hj₀ : j₀ ≠ i) :
    OnBdry (c i) (seen (view c l i)) ↔ Supp c i := by
  constructor
  · rintro ⟨a, -, -, n, hn, -, h⟩
    exact ⟨n, hn, (half_view hc n).1 h⟩
  · intro h
    obtain ⟨n, hn, hs, a, ha, h0⟩ := exists_touch hj₀ h
    obtain ⟨m, hm, hsee, μ, hμ, -, he⟩ := first hc ha
    refine ⟨c m, mem_seen.2 ⟨m, Or.inr hsee, rfl⟩, fun h1 => hm (hc h1), n, hn, ?_,
      (half_view hc n).2 hs⟩
    rw [he, real_inner_smul_left, h0, mul_zero]

theorem isExt_view (hc : Function.Injective c) :
    IsExt (c i) (seen (view c l i)) ↔ c i ∉ convexHull ℝ (c '' {j | j ≠ i}) := by
  have hmem : ∀ y, y ∈ (((seen (view c l i)).erase (c i) : Finset P) : Set P) ↔
      ∃ j, j ≠ i ∧ SeesOpaque c i j ∧ y = c j := fun y => mem_others hc
  unfold IsExt
  constructor
  · intro hV
    refine MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.ViewExt.not_mem_hull_of_rays
      (Finset.finite_toSet _) hV ?_
    rintro a ⟨j, hj, rfl⟩
    obtain ⟨m, hm, hs, μ, hμ, -, he⟩ := first hc hj
    exact ⟨c m, (hmem _).2 ⟨m, hm, hs, rfl⟩, μ, hμ, he⟩
  · intro hE hV
    refine hE (convexHull_mono ?_ hV)
    intro y hy
    obtain ⟨j, hj, -, rfl⟩ := (hmem y).1 hy
    exact ⟨j, hj, rfl⟩

/-- A robot that sees only one other robot sees a line. -/
theorem lined_of_card_one {p : P} {O : Finset (P × Fin 3)} (h : (others p O).card = 1) :
    Lined p (seen O) := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h
  have hq' : q ∈ others p O := by rw [hq]; exact Finset.mem_singleton_self q
  have hne : q ≠ p := (Finset.mem_erase.1 hq').1
  refine ⟨perp (q - p), ?_, fun x hx => ?_⟩
  · rw [ne_zero_iff]
    have := (ne_zero_iff (q - p)).1 (sub_ne_zero.2 hne)
    simp only [perp0, perp1]; linarith
  · by_cases hxp : x = p
    · rw [hxp, sub_self, inner_zero_left]
    · have : x ∈ others p O := Finset.mem_erase.2 ⟨hxp, hx⟩
      rw [hq, Finset.mem_singleton] at this
      rw [this, inn]; simp only [perp0, perp1]; ring

/-- Off a line, no breaking rule applies. -/
theorem not_breaks {p : P} {col : Fin 3} {O : Finset (P × Fin 3)} (h : ¬ Lined p (seen O)) :
    ¬ Breaks p col O := by
  rintro (h1 | h1)
  · exact h (lined_of_card_one h1.1)
  · exact h h1.2.1

/-! ## What fairness gives -/

section Fair

variable {start : Config k} {g : ℕ → GS k} (hR : IsRun start g)
include hR

/-- A halted robot keeps its phase, its point and its light. -/
theorem done_step {t : ℕ} (h : (g t).ph i = .done) : (g (t + 1)).ph i = .done ∧
    (g (t + 1)).pos i = (g t).pos i ∧ (g (t + 1)).lt i = (g t).lt i := by
  have hs := hR.step t
  generalize g (t + 1) = g' at hs
  cases hs with
  | stay => exact ⟨h, rfl, rfl⟩
  | look j out fin hj ha hf =>
    have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
    exact ⟨by simp [Function.update_of_ne hij, h], rfl, rfl⟩
  | compute j out hj =>
    have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
    exact ⟨by simp [Function.update_of_ne hij, h], rfl, by simp [Function.update_of_ne hij]⟩
  | finish j out hj =>
    have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
    exact ⟨by simp [Function.update_of_ne hij, h], rfl, by simp [Function.update_of_ne hij]⟩
  | progress j y q hj hq =>
    have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
    exact ⟨h, by simp [Function.update_of_ne hij], rfl⟩
  | arrive j y hj =>
    have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
    exact ⟨by simp [Function.update_of_ne hij, h], by simp [Function.update_of_ne hij], rfl⟩

theorem done_from {t : ℕ} (h : (g t).ph i = .done) : ∀ t' ≥ t, (g t').ph i = .done := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact (done_step hR ih).1

/-- A robot that is not halted at `T` or later becomes idle again, or halts. -/
theorem fair_from (i : Fin k) (T : ℕ) : (∃ t ≥ T, (g t).ph i = .done) ∨
    ∃ t ≥ T, (g t).ph i = .idle ∧ ∃ out fin, (g (t + 1)).ph i = .decided out fin := by
  rcases hR.fair i T with ⟨t, h⟩ | h
  · exact Or.inl ⟨max t T, le_max_right _ _, done_from hR h _ (le_max_left _ _)⟩
  · exact Or.inr h

/-- One step of a robot that holds a decision. -/
theorem decided_step {t : ℕ} {out : Fin 3 × P} {fin : Bool} (h : (g t).ph i = .decided out fin) :
    ((g (t + 1)).ph i = .decided out fin) ∨ ((g (t + 1)).lt i = out.1 ∧
      (g (t + 1)).pos i = (g t).pos i ∧ (g (t + 1)).ph i = if fin then .done else .moving out.2) := by
  have hs := hR.step t
  generalize g (t + 1) = g' at hs
  cases hs with
  | stay => exact Or.inl h
  | look j out' fin' hj ha hf =>
    have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
    exact Or.inl (by simp [Function.update_of_ne hij, h])
  | compute j out' hj =>
    by_cases hij : i = j
    · subst hij; rw [h] at hj; cases hj
      exact Or.inr (by simp)
    · exact Or.inl (by simp [Function.update_of_ne hij, h])
  | finish j out' hj =>
    by_cases hij : i = j
    · subst hij; rw [h] at hj; cases hj
      exact Or.inr (by simp)
    · exact Or.inl (by simp [Function.update_of_ne hij, h])
  | progress j y q hj hq => exact Or.inl h
  | arrive j y hj =>
    have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
    exact Or.inl (by simp [Function.update_of_ne hij, h])

/-- **A decision is carried out.** -/
theorem decided_resolves {t : ℕ} {out : Fin 3 × P} {fin : Bool}
    (h : (g t).ph i = .decided out fin) :
    ∃ t' ≥ t, (g t').ph i = .decided out fin ∧ (g (t' + 1)).lt i = out.1 ∧
      (g (t' + 1)).ph i = if fin then .done else .moving out.2 := by
  by_contra hno
  push Not at hno
  have hall : ∀ t' ≥ t, (g t').ph i = .decided out fin := by
    intro t' ht'
    induction t', ht' using Nat.le_induction with
    | base => exact h
    | succ n hn ih =>
      rcases decided_step hR ih with h1 | ⟨h1, -, h2⟩
      · exact h1
      · exact absurd h2 (hno n hn ih h1)
  rcases fair_from hR i t with ⟨t', ht', h1⟩ | ⟨t', ht', h1, -⟩ <;>
    rw [hall t' ht'] at h1 <;> cases h1

/-- One step of a moving robot. -/
theorem moving_step {t : ℕ} {y : P} (h : (g t).ph i = .moving y) :
    ((g (t + 1)).ph i = .moving y ∧ (g (t + 1)).pos i ∈ segment ℝ ((g t).pos i) y ∧
      (g (t + 1)).lt i = (g t).lt i) ∨
    ((g (t + 1)).ph i = .idle ∧ (g (t + 1)).pos i = y ∧ (g (t + 1)).lt i = (g t).lt i) := by
  have hs := hR.step t
  generalize g (t + 1) = g' at hs
  cases hs with
  | stay => exact Or.inl ⟨h, left_mem_segment ℝ _ _, rfl⟩
  | look j out' fin' hj ha hf =>
    have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
    exact Or.inl ⟨by simp [Function.update_of_ne hij, h], left_mem_segment ℝ _ _, rfl⟩
  | compute j out' hj =>
    have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
    exact Or.inl ⟨by simp [Function.update_of_ne hij, h], left_mem_segment ℝ _ _,
      by simp [Function.update_of_ne hij]⟩
  | finish j out' hj =>
    have hij : i ≠ j := by rintro rfl; rw [h] at hj; cases hj
    exact Or.inl ⟨by simp [Function.update_of_ne hij, h], left_mem_segment ℝ _ _,
      by simp [Function.update_of_ne hij]⟩
  | progress j y' q hj hq =>
    by_cases hij : i = j
    · subst hij; rw [h] at hj; cases hj
      exact Or.inl ⟨h, by simpa using hq, rfl⟩
    · exact Or.inl ⟨h, by simp [Function.update_of_ne hij, left_mem_segment], rfl⟩
  | arrive j y' hj =>
    by_cases hij : i = j
    · subst hij; rw [h] at hj; cases hj
      exact Or.inr (by simp)
    · exact Or.inl ⟨by simp [Function.update_of_ne hij, h],
        by simp [Function.update_of_ne hij, left_mem_segment], rfl⟩

/-- **A move ends** at its target. -/
theorem moving_resolves {t : ℕ} {y : P} (h : (g t).ph i = .moving y) :
    ∃ t' ≥ t, (g t').ph i = .moving y ∧ (g (t' + 1)).pos i = y ∧ (g (t' + 1)).ph i = .idle := by
  by_contra hno
  push Not at hno
  have hall : ∀ t' ≥ t, (g t').ph i = .moving y := by
    intro t' ht'
    induction t', ht' using Nat.le_induction with
    | base => exact h
    | succ n hn ih =>
      rcases moving_step hR ih with ⟨h1, -⟩ | ⟨h2, h1, -⟩
      · exact h1
      · exact absurd h2 (hno n hn ih h1)
  rcases fair_from hR i t with ⟨t', ht', h1⟩ | ⟨t', ht', h1, -⟩ <;>
    rw [hall t' ht'] at h1 <;> cases h1

/-- What a *Look* decides. -/
theorem look_step {t : ℕ} {out : Fin 3 × P} {fin : Bool} (h : (g t).ph i = .idle)
    (h' : (g (t + 1)).ph i = .decided out fin) :
    (g (t + 1)).pos = (g t).pos ∧ (g (t + 1)).lt = (g t).lt ∧
    Allowed ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i) out ∧
      (fin = true ↔ Halts ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i)) := by
  have hs := hR.step t
  generalize g (t + 1) = g' at hs h'
  cases hs with
  | stay => rw [h] at h'; cases h'
  | look j out' fin' hj ha hf =>
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self] at h'
      cases h'
      exact ⟨rfl, rfl, ha, hf⟩
    · simp only [Function.update_of_ne hij] at h'; rw [h] at h'; cases h'
  | compute j out' hj =>
    by_cases hij : i = j
    · subst hij; rw [h] at hj; cases hj
    · simp only [Function.update_of_ne hij] at h'; rw [h] at h'; cases h'
  | finish j out' hj =>
    by_cases hij : i = j
    · subst hij; rw [h] at hj; cases hj
    · simp only [Function.update_of_ne hij] at h'; rw [h] at h'; cases h'
  | progress j y' q hj hq => rw [h] at h'; cases h'
  | arrive j y' hj =>
    by_cases hij : i = j
    · subst hij; rw [h] at hj; cases hj
    · simp only [Function.update_of_ne hij] at h'; rw [h] at h'; cases h'

/-- **A robot that never halts looks again**, and its decision is carried out. -/
theorem exists_look (hd : ∀ t, (g t).ph i ≠ .done) (T : ℕ) :
    ∃ t ≥ T, (g t).ph i = .idle ∧ ∃ out, (g (t + 1)).ph i = .decided out false ∧
      Allowed ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i) out ∧
      ¬ Halts ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i) ∧
      ∃ t' > t, (g (t' + 1)).lt i = out.1 ∧ (g (t' + 1)).ph i = .moving out.2 := by
  rcases fair_from hR i T with ⟨t, -, h⟩ | ⟨t, ht, h1, out, fin, h2⟩
  · exact absurd h (hd t)
  obtain ⟨-, -, ha, hf⟩ := look_step hR h1 h2
  obtain ⟨t', ht', -, h3, h4⟩ := decided_resolves hR h2
  cases fin with
  | true => rw [ite_eq_left rfl] at h4; exact absurd h4 (hd _)
  | false =>
    exact ⟨t, ht, h1, out, h2, ha, fun h => Bool.false_ne_true (hf.2 h), t', ht', h3, by simpa using h4⟩

end Fair

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
