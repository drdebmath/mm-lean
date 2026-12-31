module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Defs
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Symmetry
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Left
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.UTurn
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Right
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Corner

@[expose] public section

/-! Bramas2026AsyncGrid §4.1, proof of Theorem 4 (synchronous-sequential part): the four sweeps
repeat up to the quarter turn, every configuration of the run has a unique enabled robot, and
every node is visited infinitely often. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

namespace A1W

open MobilityMatters.Assemble.GridEgo

/-- The run from `C` occupies `v` at some time. -/
def Seen (a b : ℕ) (C : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : Prop := ∃ m, v ∈ run a b C m

theorem cyc_run_add (a b : ℕ) (C : Finset (ℤ × ℤ)) (m n : ℕ) :
    run a b C (n + m) = run a b (run a b C m) n := by
  simp only [run, Function.iterate_add_apply]

theorem cyc_seen_of_mem {a b : ℕ} {C : Finset (ℤ × ℤ)} {v : ℤ × ℤ} (h : v ∈ C) :
    Seen a b C v :=
  ⟨0, h⟩

theorem cyc_seen_trans {a b : ℕ} {C C1 : Finset (ℤ × ℤ)} {m : ℕ} {v : ℤ × ℤ}
    (hm : run a b C m = C1) (h : Seen a b C1 v) : Seen a b C v := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + m, by rw [cyc_run_add, hm]; exact hn⟩

theorem cyc_reach_zero {a b : ℕ} (C : Finset (ℤ × ℤ)) : Reach a b C 0 C :=
  ⟨fun m hm => absurd hm (Nat.not_lt_zero m), rfl⟩

theorem cyc_reach_trans {a b : ℕ} {C C1 C2 : Finset (ℤ × ℤ)} {m n : ℕ}
    (h1 : Reach a b C m C1) (h2 : Reach a b C1 n C2) : Reach a b C (m + n) C2 := by
  refine ⟨fun k hk => ?_, ?_⟩
  · by_cases hkm : k < m
    · exact h1.1 k hkm
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + m := ⟨k - m, by omega⟩
      rw [cyc_run_add, h1.2]
      exact h2.1 j (by omega)
  · rw [add_comm, cyc_run_add, h1.2, h2.2]

/-- Iterated translation toward the left wall. -/
theorem cyc_transL_iter (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs : 3 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) :
    ∀ k : ℕ, ∀ x : ℤ, 0 ≤ x → x + k + 4 ≤ (a : ℤ) →
      Reach a b (cfgEL a s (x + k)) (3 * k) (cfgEL a s x) ∧
        ∀ y : ℤ, x ≤ y → y ≤ x + k → ∀ v ∈ cfgEL a s y, Seen a b (cfgEL a s (x + k)) v := by
  intro k
  induction k with
  | zero =>
    intro x hx hxa
    simp only [Nat.cast_zero, add_zero, mul_zero]
    refine ⟨cyc_reach_zero _, fun y hy1 hy2 v hv => ?_⟩
    have hyx : y = x := by omega
    rw [hyx] at hv
    exact cyc_seen_of_mem hv
  | succ k ih =>
    intro x hx hxa
    have e : x + ((k + 1 : ℕ) : ℤ) = (x + k) + 1 := by push_cast; ring
    rw [e]
    have hT := a1_transL a b s ha hs hsb (x + k) (by omega) (by push_cast at hxa; omega)
    obtain ⟨hR, hV⟩ := ih x hx (by push_cast at hxa; omega)
    refine ⟨?_, fun y hy1 hy2 v hv => ?_⟩
    · have := cyc_reach_trans hT hR
      rwa [show 3 + 3 * k = 3 * (k + 1) by ring] at this
    · by_cases hy : y = x + k + 1
      · rw [hy] at hv; exact cyc_seen_of_mem hv
      · exact cyc_seen_trans hT.2 (hV y hy1 (by omega) v hv)

/-- Iterated translation back toward the sentinel. -/
theorem cyc_transR_iter (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs : 3 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) :
    ∀ k : ℕ, ∀ x : ℤ, 1 ≤ x → x + k + 3 ≤ (a : ℤ) →
      Reach a b (cfgER a s x) (3 * k) (cfgER a s (x + k)) ∧
        ∀ y : ℤ, x ≤ y → y ≤ x + k → ∀ v ∈ cfgER a s y, Seen a b (cfgER a s x) v := by
  intro k
  induction k with
  | zero =>
    intro x hx hxa
    simp only [Nat.cast_zero, add_zero, mul_zero]
    refine ⟨cyc_reach_zero _, fun y hy1 hy2 v hv => ?_⟩
    have hyx : y = x := by omega
    rw [hyx] at hv
    exact cyc_seen_of_mem hv
  | succ k ih =>
    intro x hx hxa
    have hT := a1_transR a b s ha hs hsb x hx (by push_cast at hxa; omega)
    obtain ⟨hR, hV⟩ := ih (x + 1) (by omega) (by push_cast at hxa; omega)
    have e : x + 1 + (k : ℤ) = x + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at hR hV
    refine ⟨?_, fun y hy1 hy2 v hv => ?_⟩
    · have := cyc_reach_trans hT hR
      rwa [show 3 + 3 * k = 3 * (k + 1) by ring] at this
    · by_cases hy : y = x
      · rw [hy] at hv; exact cyc_seen_of_mem hv
      · exact cyc_seen_trans hT.2 (hV y (by omega) hy2 v hv)

/-- A lap up to the return of the formation next to the sentinel: rows `s`, `s - 1`, `s - 2`
are visited except `(a - 1, s - 1)` and `(a - 1, s - 2)`. -/
theorem cyc_lap_body (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs : 3 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) :
    ∃ n, Reach a b (cfgL a s) n (cfgER a s ((a : ℤ) - 3)) ∧
      ∀ v : ℤ × ℤ, inG a b v → s - 2 ≤ v.2 → v.2 ≤ s → v ≠ ((a : ℤ) - 1, s - 1) →
        v ≠ ((a : ℤ) - 1, s - 2) → Seen a b (cfgL a s) v := by
  have hI := a1_init a b s ha hs hsb
  obtain ⟨hL, hLv⟩ := cyc_transL_iter a b s ha hs hsb (a - 4) 0 le_rfl (by omega)
  have hU := a1_uturn a b s ha hs hsb
  obtain ⟨hR, hRv⟩ := cyc_transR_iter a b s ha hs hsb (a - 4) 1 le_rfl (by omega)
  have e1 : (0 : ℤ) + ((a - 4 : ℕ) : ℤ) = (a : ℤ) - 4 := by omega
  have e2 : (1 : ℤ) + ((a - 4 : ℕ) : ℤ) = (a : ℤ) - 3 := by omega
  rw [e1] at hL hLv
  rw [e2] at hR hRv
  have h1 := cyc_reach_trans hI hL
  have h2 := cyc_reach_trans h1 hU.1
  have h3 := cyc_reach_trans h2 hR
  refine ⟨_, h3, fun v hv hv1 hv2 hn1 hn2 => ?_⟩
  have sEL : ∀ y : ℤ, 0 ≤ y → y ≤ (a : ℤ) - 4 → ∀ w ∈ cfgEL a s y, Seen a b (cfgL a s) w :=
    fun y hy1 hy2 w hw => cyc_seen_trans hI.2 (hLv y hy1 (by omega) w hw)
  have sER : ∀ y : ℤ, 1 ≤ y → y ≤ (a : ℤ) - 3 → ∀ w ∈ cfgER a s y, Seen a b (cfgL a s) w :=
    fun y hy1 hy2 w hw => cyc_seen_trans h2.2 (hRv y hy1 (by omega) w hw)
  obtain ⟨x, y⟩ := v
  obtain ⟨hx0, hxa, hy0, hyb⟩ := hv
  simp only [ne_eq, Prod.mk.injEq] at hn1 hn2 hv1 hv2
  rcases (show y = s ∨ y = s - 1 ∨ y = s - 2 by omega) with rfl | rfl | rfl
  · by_cases hx : x ≤ (a : ℤ) - 4
    · exact sEL x hx0 hx _ (by
        simp only [cfgEL, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          true_or, true_and, and_true])
    · exact cyc_seen_of_mem (by
        simp only [cfgL, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          and_true]; omega)
  · by_cases hx : x ≤ (a : ℤ) - 4
    · exact sEL x hx0 hx _ (by
        simp only [cfgEL, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          true_or, or_true, true_and, and_true])
    · by_cases hx' : x = (a : ℤ) - 3
      · exact cyc_seen_of_mem (by
          simp only [cfgL, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          and_true]; omega)
      · exact sER ((a : ℤ) - 3) (by omega) le_rfl _ (by
          simp only [cfgER, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          and_true]; omega)
  · by_cases hx : x = 0
    · subst hx; exact cyc_seen_trans h1.2 ⟨1, hU.2.1⟩
    · by_cases hx' : x = 1
      · subst hx'; exact cyc_seen_trans h1.2 ⟨3, hU.2.2⟩
      · exact sER (x - 1) (by omega) (by omega) _ (by
          simp only [cfgER, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          and_true]; omega)

/-- A lap with the sentinel on row `s ≥ 4`: the L moves one row down, rows `s - 2 .. s` are
visited. -/
theorem cyc_lap_mid (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs4 : 4 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) :
    ∃ n, Reach a b (cfgL a s) n (cfgL a (s - 1)) ∧
      ∀ v : ℤ × ℤ, inG a b v → s - 2 ≤ v.2 → v.2 ≤ s → Seen a b (cfgL a s) v := by
  obtain ⟨n, hB, hBv⟩ := cyc_lap_body a b s ha (by omega) hsb
  have hS := a1_shift a b s ha (by omega) hsb hs4
  have hT := cyc_reach_trans hB hS.1
  refine ⟨_, hT, fun v hv h1 h2 => ?_⟩
  by_cases e1 : v = ((a : ℤ) - 1, s - 1)
  · subst e1
    exact cyc_seen_trans hT.2 (cyc_seen_of_mem (by
      simp only [cfgL, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          true_or, or_true, and_true]))
  by_cases e2 : v = ((a : ℤ) - 1, s - 2)
  · subst e2; exact cyc_seen_trans hB.2 ⟨1, hS.2⟩
  exact hBv v hv h1 h2 e1 e2

/-- The last lap (sentinel on row 3) and the switch to the column phase. -/
theorem cyc_lap_last (a b : ℕ) (ha : 5 ≤ a) (hb : 5 ≤ b) :
    ∃ n, 10 ≤ n ∧ Reach a b (cfgL a 3) n ((cfgL b ((a : ℤ) - 2)).image (rho b)) ∧
      ∀ v : ℤ × ℤ, inG a b v → (1 ≤ v.2 ∧ v.2 ≤ 3 ∨ v = ((a : ℤ) - 1, 0)) →
        Seen a b (cfgL a 3) v := by
  obtain ⟨n, hB, hBv⟩ := cyc_lap_body a b 3 ha le_rfl (by omega)
  have hS := a1_switch a b ha hb
  refine ⟨n + 10, by omega, cyc_reach_trans hB hS.1, fun v hv h => ?_⟩
  obtain ⟨x, y⟩ := v
  by_cases e1 : x = (a : ℤ) - 1 ∧ y = 2
  · obtain ⟨rfl, rfl⟩ := e1; exact cyc_seen_trans hB.2 ⟨2, hS.2.2.1⟩
  by_cases e2 : x = (a : ℤ) - 1 ∧ y = 1
  · obtain ⟨rfl, rfl⟩ := e2; exact cyc_seen_trans hB.2 ⟨1, hS.2.1⟩
  by_cases e3 : x = (a : ℤ) - 1 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := e3; exact cyc_seen_trans hB.2 ⟨9, hS.2.2.2⟩
  simp only [Prod.mk.injEq] at h
  refine hBv (x, y) hv (by dsimp only; omega) (by dsimp only; omega) ?_ ?_
  · simp only [ne_eq, Prod.mk.injEq]; omega
  · simp only [ne_eq, Prod.mk.injEq]; omega

theorem cyc_quarter_aux (a b : ℕ) (ha : 5 ≤ a) (hb : 5 ≤ b) :
    ∀ t : ℕ, (3 + t : ℤ) + 2 ≤ (b : ℤ) →
      ∃ n, 10 ≤ n ∧ Reach a b (cfgL a (3 + t)) n ((cfgL b ((a : ℤ) - 2)).image (rho b)) ∧
        ∀ v : ℤ × ℤ, inG a b v → (1 ≤ v.2 ∧ v.2 ≤ 3 + t ∨ v = ((a : ℤ) - 1, 0)) →
          Seen a b (cfgL a (3 + t)) v := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.cast_zero, add_zero]
    exact cyc_lap_last a b ha hb
  | succ t ih =>
    intro ht
    have e : ((3 : ℤ) + ((t + 1 : ℕ) : ℤ)) - 1 = 3 + t := by push_cast; ring
    obtain ⟨n, hn, hR, hV⟩ := ih (by push_cast at ht; omega)
    obtain ⟨m, hL, hLv⟩ := cyc_lap_mid a b (3 + ((t + 1 : ℕ) : ℤ)) ha (by push_cast; omega) ht
    rw [e] at hL
    refine ⟨m + n, by omega, cyc_reach_trans hL hR, fun v hv h => ?_⟩
    rcases h with h | rfl
    · by_cases hv2 : (3 : ℤ) + t - 1 ≤ v.2
      · exact hLv v hv (by push_cast; omega) (by push_cast at h; omega)
      · exact cyc_seen_trans hL.2 (hV v hv (Or.inl ⟨h.1, by omega⟩))
    · exact cyc_seen_trans hL.2 (hV _ hv (Or.inr rfl))

/-- One quarter: the row phase from the designated start to the start of the column phase. -/
theorem cyc_quarter (a b : ℕ) (ha : 5 ≤ a) (hb : 5 ≤ b) :
    ∃ n, 10 ≤ n ∧ Reach a b (cfgL a ((b : ℤ) - 2)) n ((cfgL b ((a : ℤ) - 2)).image (rho b)) ∧
      ∀ v : ℤ × ℤ, inG a b v → (1 ≤ v.2 ∧ v.2 ≤ (b : ℤ) - 2 ∨ v = ((a : ℤ) - 1, 0)) →
        Seen a b (cfgL a ((b : ℤ) - 2)) v := by
  have e : (3 : ℤ) + ((b - 5 : ℕ) : ℤ) = (b : ℤ) - 2 := by omega
  have := cyc_quarter_aux a b ha hb (b - 5) (by omega)
  rw [e] at this
  exact this

theorem cyc_run_rho (a b : ℕ) (C : Finset (ℤ × ℤ)) (n : ℕ) :
    run b a (C.image (rho a)) n = (run a b C n).image (rho a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, nxt_rho]

theorem cyc_seen_rho {a b : ℕ} {C : Finset (ℤ × ℤ)} {v : ℤ × ℤ} (h : Seen a b C v) :
    Seen b a (C.image (rho a)) (rho a v) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [cyc_run_rho]; exact Finset.mem_image_of_mem _ hm⟩

theorem cyc_rho4 (a b : ℕ) (v : ℤ × ℤ) : rho b (rho a (rho b (rho a v))) = v := by
  obtain ⟨x, y⟩ := v
  ext <;> simp only [rho] <;> ring

theorem cyc_half_half (a b : ℕ) (C : Finset (ℤ × ℤ)) :
    (((C.image (rho a)).image (rho b)).image (rho a)).image (rho b) = C := by
  ext v
  simp only [Finset.mem_image, exists_exists_and_eq_and, cyc_rho4, exists_eq_right]

/-- **The abstract run of A1 from the designated start.** -/
theorem a1_cycle (a b : ℕ) (ha : 5 ≤ a) (hb : 5 ≤ b) :
    (∀ n, Good a b (run a b (cfgL a ((b : ℤ) - 2)) n)) ∧
      ∀ v : ℤ × ℤ, inG a b v → ∀ N, ∃ n ≥ N, v ∈ run a b (cfgL a ((b : ℤ) - 2)) n := by
  obtain ⟨n1, hn1, hQ1, hV1⟩ := cyc_quarter a b ha hb
  obtain ⟨n2, hn2, hQ2, hV2⟩ := cyc_quarter b a hb ha
  have hH := cyc_reach_trans hQ1 (reach_rho b a _ n2 _ hQ2)
  have hH2 := reach_rho b a _ _ _ (reach_rho a b _ _ _ hH)
  rw [cyc_half_half] at hH2
  have hP := cyc_reach_trans hH hH2
  obtain ⟨P, hPdef⟩ : ∃ P, P = n1 + n2 + (n1 + n2) := ⟨_, rfl⟩
  rw [← hPdef] at hP
  have hPpos : 1 ≤ P := by omega
  have hper : ∀ k r, run a b (cfgL a ((b : ℤ) - 2)) (r + k * P) =
      run a b (cfgL a ((b : ℤ) - 2)) r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [show r + (k + 1) * P = (r + k * P) + P by ring, cyc_run_add, hP.2, ih]
  refine ⟨fun n => ?_, fun v hv N => ?_⟩
  · have h1 := hper (n / P) (n % P)
    rw [Nat.mod_add_div'] at h1
    rw [h1]
    exact hP.1 _ (Nat.mod_lt _ (by omega))
  · have hS : Seen a b (cfgL a ((b : ℤ) - 2)) v := by
      have S00 : Seen a b (cfgL a ((b : ℤ) - 2)) (0, 0) := by
        have h2 := cyc_seen_rho (hV2 ((b : ℤ) - 1, 0)
          (show inG b a ((b : ℤ) - 1, 0) by simp only [inG]; omega) (Or.inr rfl))
        have e : rho b ((b : ℤ) - 1, 0) = (0, 0) := by ext <;> simp only [rho]; ring
        rw [e] at h2
        exact cyc_seen_trans hQ1.2 h2
      have half : ∀ w, Seen a b (cfgL a ((b : ℤ) - 2)) w →
          Seen a b (cfgL a ((b : ℤ) - 2)) (rho b (rho a w)) :=
        fun w hw => cyc_seen_trans hH.2 (cyc_seen_rho (cyc_seen_rho hw))
      obtain ⟨x, y⟩ := v
      obtain ⟨hx0, hxa, hy0, hyb⟩ := hv
      by_cases hrow : 1 ≤ y ∧ y ≤ (b : ℤ) - 2
      · exact hV1 _ ⟨hx0, hxa, hy0, hyb⟩ (Or.inl hrow)
      by_cases hcol : 1 ≤ x ∧ x ≤ (a : ℤ) - 2
      · have h2 := cyc_seen_rho (hV2 ((b : ℤ) - 1 - y, x)
          (show inG b a ((b : ℤ) - 1 - y, x) by simp only [inG]; omega) (Or.inl hcol))
        have e : rho b ((b : ℤ) - 1 - y, x) = (x, y) := by ext <;> simp only [rho]; ring
        rw [e] at h2
        exact cyc_seen_trans hQ1.2 h2
      rcases (show x = 0 ∨ x = (a : ℤ) - 1 by omega) with rfl | rfl <;>
        rcases (show y = 0 ∨ y = (b : ℤ) - 1 by omega) with rfl | rfl
      · exact S00
      · have h2 := half _ (hV1 ((a : ℤ) - 1, 0)
          (show inG a b ((a : ℤ) - 1, 0) by simp only [inG]; omega) (Or.inr rfl))
        have e : rho b (rho a ((a : ℤ) - 1, 0)) = (0, (b : ℤ) - 1) := by
          ext <;> simp only [rho] <;> ring
        rwa [e] at h2
      · exact hV1 _ ⟨hx0, hxa, hy0, hyb⟩ (Or.inr rfl)
      · have h2 := half _ S00
        have e : rho b (rho a (0, 0)) = ((a : ℤ) - 1, (b : ℤ) - 1) := by
          ext <;> simp only [rho] <;> ring
        rwa [e] at h2
    obtain ⟨m, hm⟩ := hS
    refine ⟨m + N * P, by nlinarith, ?_⟩
    rw [hper]
    exact hm

end A1W

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
