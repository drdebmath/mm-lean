module

public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.BlindArrival

@[expose] public section

/-! Hard trees: delay from absence of long blind runs. [Dereniowski2015Fast] Thm 4.1 (ii), pp. 47–48. -/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree

/-- The level of an agent never exceeds the round number. -/
theorem HCtx.bp_lv_le_time (H : HCtx) (q : ℕ → Fin H.Δ)
    (a : Fin (H.u.runProgram H.k).agents) : ∀ s, H.lv q s a ≤ s := by
  intro s
  induction s with
  | zero => rw [H.lv_zero]
  | succ s ih =>
    have := (H.lv_step q s a).1
    omega

/-- An agent above level `m ≥ 1` was on the heavy node of level `m` strictly earlier. -/
theorem HCtx.bp_step_down (H : HCtx) (q : ℕ → Fin H.Δ)
    (a : Fin (H.u.runProgram H.k).agents) {s m : ℕ} (hm : 1 ≤ m)
    (h : m + 1 ≤ H.lv q s a) :
    ∃ r, r < s ∧ H.lv q r a = m ∧ H.pos q r a = nodeAt H.Δ m (q m).val := by
  classical
  have hex : ∃ r, m + 1 ≤ H.lv q r a := ⟨s, h⟩
  have hle : Nat.find hex ≤ s := Nat.find_min' hex h
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    have hs := Nat.find_spec hex
    rw [h0, H.lv_zero] at hs
    omega
  obtain ⟨r', hr'⟩ : ∃ r', Nat.find hex = r' + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hcur := Nat.find_spec hex
  rw [hr'] at hcur
  have hprev : ¬ (m + 1 ≤ H.lv q r' a) := Nat.find_min hex (by omega)
  have hstep := (H.lv_step q r' a).1
  obtain ⟨h1, h2⟩ := H.enter q (i := m) hm (j := a) (t := r') (by omega) (by omega)
  exact ⟨r', by omega, h1, h2⟩

/-- Iterating `bp_step_down`: the heavy node of level `m` was visited `d + 1` rounds earlier. -/
theorem HCtx.bp_chain (H : HCtx) (q : ℕ → Fin H.Δ)
    (a : Fin (H.u.runProgram H.k).agents) : ∀ d s m, 1 ≤ m → m + d + 1 ≤ H.lv q s a →
      ∃ r, r + d < s ∧ H.pos q r a = nodeAt H.Δ m (q m).val := by
  intro d
  induction d with
  | zero =>
    intro s m hm h
    obtain ⟨r, hr, -, hp⟩ := H.bp_step_down q a hm (by omega)
    exact ⟨r, by omega, hp⟩
  | succ d ih =>
    intro s m hm h
    obtain ⟨r1, hr1, hl1, -⟩ := H.bp_step_down q a (m := m + d + 1) (by omega) (by omega)
    obtain ⟨r, hr, hp⟩ := ih r1 m hm (by omega)
    exact ⟨r, by omega, hp⟩

/-- The robot on the heavy node of level `i` had its first arrival at every heavy ancestor `m`
at least `i - m` rounds earlier. -/
theorem HCtx.bp_first_arr (H : HCtx) (q : ℕ → Fin H.Δ)
    (a : Fin (H.u.runProgram H.k).agents) {s i m : ℕ} (hm : 1 ≤ m) (hmi : m ≤ i)
    (hiD : i ≤ H.D) (hs : H.pos q s a = nodeAt H.Δ i (q i).val) :
    ∃ r, r + (i - m) ≤ s ∧ H.pos q r a = nodeAt H.Δ m (q m).val ∧
      ∀ r' < r, H.pos q r' a ≠ nodeAt H.Δ m (q m).val := by
  classical
  have hvis : ∃ r, r + (i - m) ≤ s ∧ H.pos q r a = nodeAt H.Δ m (q m).val := by
    by_cases hmi' : m = i
    · subst hmi'
      exact ⟨s, by omega, hs⟩
    · have hlv : H.lv q s a = i := by
        unfold HCtx.lv
        rw [hs]
        exact hLev_nodeAt H.hΔ (by omega) hiD (q i).isLt
      obtain ⟨r, hr, hp⟩ := H.bp_chain q a (i - m - 1) s m hm (by omega)
      exact ⟨r, by omega, hp⟩
  obtain ⟨r, hr, hp⟩ := hvis
  have h : ∃ r, H.pos q r a = nodeAt H.Δ m (q m).val := ⟨r, hp⟩
  have hle := Nat.find_min' h hp
  exact ⟨Nat.find h, by omega, Nat.find_spec h, fun r' hr' => Nat.find_min h hr'⟩

/-- The heavy-level bound, by strong induction on the level and on the round. -/
theorem HCtx.bp_heavy_bound (H : HCtx) (q : ℕ → Fin H.Δ) {T b : ℕ}
    (havoid : ∀ j, j + (b + 1) < H.D → ∀ a : Fin (H.u.runProgram H.k).agents,
      ∀ τ : Fin (b + 1) → Fin (T + 1),
      ¬ (∀ l : Fin (b + 1), H.BlindFirst q (j + l.val + 1) a (τ l).val)) :
    ∀ i, 1 ≤ i → i < H.D → ∀ s ≤ T, ∀ a : Fin (H.u.runProgram H.k).agents,
      H.pos q s a = nodeAt H.Δ i (q i).val → i ≤ s ∧ 2 * i ≤ b * (s - i + 2) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ihi =>
  intro hi hiD s
  induction s using Nat.strong_induction_on with
  | _ s ihs =>
  intro hsT a hs
  have hlv : H.lv q s a = i := by
    unfold HCtx.lv
    rw [hs]
    exact hLev_nodeAt H.hΔ hi (by omega) (q i).isLt
  have his : i ≤ s := by
    have := H.bp_lv_le_time q a s
    omega
  refine ⟨his, ?_⟩
  by_cases hprev : ∃ s' < s, ∃ a', H.pos q s' a' = nodeAt H.Δ i (q i).val
  · obtain ⟨s', hs', a', hp⟩ := hprev
    obtain ⟨h1, h2⟩ := ihs s' hs' (by omega) a' hp
    have := Nat.mul_le_mul_left b (show s' - i + 2 ≤ s - i + 2 by omega)
    omega
  · push Not at hprev
    by_cases hib : i ≤ b
    · have := Nat.mul_le_mul_left b (show 2 ≤ s - i + 2 by omega)
      omega
    · have hex : ∀ l : Fin (b + 1), ∃ r, r + (i - (i - b - 1 + l.val + 1)) ≤ s ∧
          H.pos q r a = nodeAt H.Δ (i - b - 1 + l.val + 1) (q (i - b - 1 + l.val + 1)).val ∧
          ∀ r' < r, H.pos q r' a ≠
            nodeAt H.Δ (i - b - 1 + l.val + 1) (q (i - b - 1 + l.val + 1)).val := by
        intro l
        have := l.isLt
        exact H.bp_first_arr q a (by omega) (by omega) (by omega) hs
      choose τ hτ using hex
      have hτT : ∀ l, τ l < T + 1 := fun l => by
        have := (hτ l).1
        have := l.isLt
        omega
      have hav := havoid (i - b - 1) (by omega) a (fun l => ⟨τ l, hτT l⟩)
      obtain ⟨l, hl⟩ : ∃ l : Fin (b + 1),
          ¬ H.BlindFirst q (i - b - 1 + l.val + 1) a (τ l) := by
        by_contra hc
        push Not at hc
        exact hav hc
      obtain ⟨hτs, hτp, hτf⟩ := hτ l
      have hnb : ∃ r, r + 1 < τ l ∧ ∃ a',
          H.pos q r a' = nodeAt H.Δ (i - b - 1 + l.val + 1) (q (i - b - 1 + l.val + 1)).val := by
        by_contra hc
        push Not at hc
        exact hl ⟨hτp, hτf, hc⟩
      obtain ⟨r, hr, a', hpr⟩ := hnb
      have hl' := l.isLt
      generalize hm : i - b - 1 + l.val + 1 = m at hτs hpr
      by_cases hmi : m = i
      · rw [hmi] at hpr
        exact absurd hpr (hprev r (by omega) a')
      · obtain ⟨hmr, hbm⟩ := ihi m (by omega) (by omega) (by omega) r (by omega) a' hpr
        have key := Nat.mul_le_mul_left b (show r - m + 2 + 2 ≤ s - i + 2 by omega)
        rw [Nat.mul_add b (r - m + 2) 2] at key
        omega

theorem HCtx.delay_of_avoid_blind (H : HCtx) (q : ℕ → Fin H.Δ) {T b : ℕ}
    (hb : 1 ≤ b)
    (havoid : ∀ j, j + (b + 1) < H.D → ∀ a : Fin (H.u.runProgram H.k).agents,
      ∀ τ : Fin (b + 1) → Fin (T + 1),
      ¬ (∀ l : Fin (b + 1), H.BlindFirst q (j + l.val + 1) a (τ l).val))
    {t : ℕ} (ht : t ≤ T) (a : Fin (H.u.runProgram H.k).agents)
    (ha : H.lv q t a = H.D) :
    H.D ≤ t ∧ 2 * (H.D - 1) ≤ b * (t - H.D + 2) := by
  -- `hb` is part of the fixed contract; the bound holds for every `b`.
  have _hb1 : 1 ≤ b := hb
  have hD := H.hD
  by_cases hD1 : H.D = 1
  · have ht0 : t ≠ 0 := by
      rintro rfl
      rw [H.lv_zero] at ha
      omega
    refine ⟨by omega, ?_⟩
    rw [hD1]
    norm_num
  · obtain ⟨r, hr, -, hpr⟩ := H.bp_step_down q a (s := t) (m := H.D - 1) (by omega) (by omega)
    obtain ⟨h1, h2⟩ := H.bp_heavy_bound q havoid (H.D - 1) (by omega) (by omega) r (by omega) a hpr
    have := Nat.mul_le_mul_left b (show r - (H.D - 1) + 2 ≤ t - H.D + 2 by omega)
    exact ⟨by omega, by omega⟩

end MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree
