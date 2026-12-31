module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Defs

@[expose] public section

/-! Bramas2026AsyncGrid §4.1, Figs. 7–10: the sentinel shift to the next row, and the switch from rows to columns after the last lap. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

namespace A1W

open MobilityMatters.Assemble.GridEgo

/-!
## Contents and status

Bramas2026AsyncGrid §4.1, Figs. 7–10 (PDF pp. 9–11), for the abstract run of `A1Wide/Defs.lean`
(the rule file `a1Table` of the authors' simulator, footnote 4).

| Source | Lean name | Status |
|---|---|---|
| Figs. 7–8: sentinel shift to the next row (6 moves), visit of `(a-1, s-2)` | `A1W.a1_shift` | PROVED |
| Figs. 9–10: switch from rows to columns (10 moves), visits of `(a-1,1)`, `(a-1,2)`, `(a-1,0)` | `A1W.a1_switch` | PROVED |

Method. The run near the right wall depends on the grid only through the walls the robots see
(distance at most two). Every configuration of both runs is a translate, by `(a - 5, s - 4)`
(shift) or `(a - 5, 0)` (switch), of a configuration on a small grid with 5 columns and 6 or 7
rows (shift) or 5 or 6 rows (switch). `hits_translate` shows that the enabled directions agree
when the walls in every robot's view agree (`TrOK`); the walls are compared by `omega`
(`trOK_shift`, `trOK_switch`), and the small runs (ten configurations at most, four robots each)
are evaluated by `decide`.
-/

/-- Every offset at distance at most two is one of the 13 cells of `ball2`. -/
theorem corner_mem_ball2 {d : ℤ × ℤ} (hd : mNorm d ≤ 2) : d ∈ ball2 := by
  obtain ⟨x, y⟩ := d
  simp only [mNorm] at hd
  have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hd; decide) | decide

/-- Translating the configuration and the robot, with the same walls in view, leaves the window
unchanged. -/
theorem win_translate {a b a' b' : ℕ} (C : Finset (ℤ × ℤ)) (t p d : ℤ × ℤ)
    (h : inG a b (p + t + d) ↔ inG a' b' (p + d)) :
    win a b (C.image (· + t)) (p + t) d = win a' b' C p d := by
  have e : p + t + d = (p + d) + t := by abel
  have hm : p + t + d ∈ C.image (· + t) ↔ p + d ∈ C := by
    rw [e]; exact (add_left_injective t).mem_finset_image
  unfold win
  by_cases h1 : p + d ∈ C
  · rw [ite_eq_left (hm.2 h1), ite_eq_left h1]
  · rw [ite_eq_right (mt hm.1 h1), ite_eq_right h1]
    by_cases h2 : inG a' b' (p + d)
    · rw [ite_eq_left (h.2 h2), ite_eq_left h2]
    · rw [ite_eq_right (mt h.1 h2), ite_eq_right h2]

/-- The walls in view of every robot of `C` agree for the grid `a × b` translated by `t` and the
grid `a' × b'`. -/
def TrOK (a b a' b' : ℕ) (t : ℤ × ℤ) (C : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ C, ∀ d ∈ ball2, (inG a b (p + t + d) ↔ inG a' b' (p + d))

theorem hits_translate {a b a' b' : ℕ} {C : Finset (ℤ × ℤ)} {t p : ℤ × ℤ}
    (h : ∀ d ∈ ball2, (inG a b (p + t + d) ↔ inG a' b' (p + d))) :
    hits a b (C.image (· + t)) (p + t) = hits a' b' C p := by
  unfold hits
  refine List.filter_congr (fun u _ => ruleHit_congr _ _ (fun d hd => ?_) u)
  exact win_translate C t p d (h d (corner_mem_ball2 hd))

theorem nxt_translate {a b a' b' : ℕ} {C : Finset (ℤ × ℤ)} {t : ℤ × ℤ}
    (hT : TrOK a b a' b' t C) :
    nxt a b (C.image (· + t)) = (nxt a' b' C).image (· + t) := by
  unfold nxt
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro p hp
  simp only [Function.comp_apply, step1]
  rw [hits_translate (hT p hp)]
  generalize hits a' b' C p = L
  rcases L with _ | ⟨u, _ | ⟨v, l⟩⟩
  · rfl
  · show p + t + u = p + u + t
    abel
  · rfl

/-- `Good` with the direction taken from `dirs4`, so that it can be decided. -/
def GoodD (a b : ℕ) (C : Finset (ℤ × ℤ)) : Prop :=
  C.card = 4 ∧ (∀ p ∈ C, inG a b p) ∧
    ∃ p ∈ C, (∃ u ∈ dirs4, hits a b C p = [u] ∧ inG a b (p + u) ∧ p + u ∉ C) ∧
      ∀ q ∈ C, q ≠ p → hits a b C q = []

theorem good_translate {a b a' b' : ℕ} {C : Finset (ℤ × ℤ)} {t : ℤ × ℤ}
    (hT : TrOK a b a' b' t C) (hG : GoodD a' b' C) : Good a b (C.image (· + t)) := by
  obtain ⟨hc, hin, p, hp, ⟨u, hu4, hu, hpu, hnot⟩, hq⟩ := hG
  have hub : u ∈ ball2 := by
    simp only [dirs4, List.mem_cons, List.mem_nil_iff, or_false] at hu4
    rcases hu4 with rfl | rfl | rfl | rfl <;> decide
  have h0 : (0 : ℤ × ℤ) ∈ ball2 := by decide
  refine ⟨?_, ?_, p + t, Finset.mem_image_of_mem _ hp, u, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective t), hc]
  · intro q hq
    simp only [Finset.mem_image] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    have := (hT q0 hq0 0 h0).2 (by simpa using hin q0 hq0)
    simpa using this
  · rw [hits_translate (hT p hp), hu]
  · exact (hT p hp u hub).2 hpu
  · intro hm
    rw [show p + t + u = (p + u) + t by abel, (add_left_injective t).mem_finset_image] at hm
    exact hnot hm
  · intro q hq hne
    simp only [Finset.mem_image] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    rw [hits_translate (hT q0 hq0)]
    exact hq q0 hq0 (fun h => hne (by rw [h]))

/-- One move of a small run, translated. -/
theorem step_translate {a b a' b' : ℕ} {C C1 : Finset (ℤ × ℤ)} {t : ℤ × ℤ}
    (hT : TrOK a b a' b' t C) (hG : GoodD a' b' C) (hN : nxt a' b' C = C1) :
    Good a b (C.image (· + t)) ∧ nxt a b (C.image (· + t)) = C1.image (· + t) :=
  ⟨good_translate hT hG, by rw [nxt_translate hT, hN]⟩

/-- `n + 1` moves: a `Good` first move, then `n` moves. -/
theorem corner_reach_succ {a b : ℕ} {C C1 C' : Finset (ℤ × ℤ)} {n : ℕ}
    (h : Good a b C ∧ nxt a b C = C1) (hR : Reach a b C1 n C') : Reach a b C (n + 1) C' := by
  obtain ⟨hG, hN⟩ := h
  refine ⟨fun m hm => ?_, ?_⟩
  · cases m with
    | zero => simpa [run] using hG
    | succ m =>
      have := hR.1 m (by omega)
      simpa [run, Function.iterate_succ_apply, hN] using this
  · have := hR.2
    simpa [run, Function.iterate_succ_apply, hN] using this

theorem corner_reach_zero {a b : ℕ} (C : Finset (ℤ × ℤ)) : Reach a b C 0 C :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

/-! ## The shift (Figs. 7–8), on the grid with 5 columns and `s = 4` -/

/-- The seven configurations of the shift on the small grid. -/
def shK : ℕ → Finset (ℤ × ℤ)
  | 0 => {(2, 3), (3, 3), (3, 2), (4, 4)}
  | 1 => {(2, 3), (3, 3), (4, 2), (4, 4)}
  | 2 => {(2, 3), (3, 3), (4, 3), (4, 4)}
  | 3 => {(2, 3), (3, 3), (4, 3), (3, 4)}
  | 4 => {(2, 3), (3, 2), (4, 3), (3, 4)}
  | 5 => {(2, 3), (3, 2), (4, 3), (3, 3)}
  | _ => {(2, 3), (2, 2), (4, 3), (3, 3)}

theorem trOK_shift (a b : ℕ) (s : ℤ) (b' : ℕ) (ha : 5 ≤ a) (hs : 4 ≤ s)
    (hb : ((b : ℤ) = s + 2 ∧ b' = 6) ∨ (s + 3 ≤ (b : ℤ) ∧ b' = 7)) (C : Finset (ℤ × ℤ))
    (hC : ∀ p ∈ C, 2 ≤ p.1 ∧ p.1 ≤ 4 ∧ 2 ≤ p.2 ∧ p.2 ≤ 4) :
    TrOK a b 5 b' ((a : ℤ) - 5, s - 4) C := by
  intro p hp d hd
  obtain ⟨h1, h2, h3, h4⟩ := hC p hp
  obtain ⟨x, y⟩ := p
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  simp only at h1 h2 h3 h4
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [inG, Prod.mk_add_mk] <;> omega

theorem shK_box (i : ℕ) (hi : i ≤ 6) : ∀ p ∈ shK i, 2 ≤ p.1 ∧ p.1 ≤ 4 ∧ 2 ≤ p.2 ∧ p.2 ≤ 4 := by
  interval_cases i <;> decide

theorem shift_small_6 :
    (∀ i < 6, GoodD 5 6 (shK i) ∧ nxt 5 6 (shK i) = shK (i + 1)) := by
  intro i hi
  interval_cases i <;> (unfold GoodD; decide)

theorem shift_small_7 :
    (∀ i < 6, GoodD 5 7 (shK i) ∧ nxt 5 7 (shK i) = shK (i + 1)) := by
  intro i hi
  interval_cases i <;> (unfold GoodD; decide)

/-! ## The switch (Figs. 9–10), on the grid with 5 columns and `s = 3` -/

/-- The eleven configurations of the switch on the small grid. -/
def swK : ℕ → Finset (ℤ × ℤ)
  | 0 => {(2, 2), (3, 2), (3, 1), (4, 3)}
  | 1 => {(2, 2), (3, 2), (4, 1), (4, 3)}
  | 2 => {(2, 2), (3, 2), (4, 2), (4, 3)}
  | 3 => {(2, 2), (3, 2), (4, 2), (3, 3)}
  | 4 => {(2, 2), (3, 1), (4, 2), (3, 3)}
  | 5 => {(2, 2), (3, 1), (4, 2), (3, 2)}
  | 6 => {(2, 2), (4, 1), (4, 2), (3, 2)}
  | 7 => {(2, 2), (4, 1), (4, 2), (3, 1)}
  | 8 => {(2, 2), (4, 1), (3, 2), (3, 1)}
  | 9 => {(2, 2), (4, 0), (3, 2), (3, 1)}
  | _ => {(2, 2), (3, 0), (3, 2), (3, 1)}

theorem trOK_switch (a b : ℕ) (b' : ℕ) (ha : 5 ≤ a)
    (hb : (b = 5 ∧ b' = 5) ∨ (6 ≤ b ∧ b' = 6)) (C : Finset (ℤ × ℤ))
    (hC : ∀ p ∈ C, 2 ≤ p.1 ∧ p.1 ≤ 4 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3) :
    TrOK a b 5 b' ((a : ℤ) - 5, 0) C := by
  intro p hp d hd
  obtain ⟨h1, h2, h3, h4⟩ := hC p hp
  obtain ⟨x, y⟩ := p
  simp only [ball2, List.mem_cons, List.mem_nil_iff, or_false] at hd
  simp only at h1 h2 h3 h4
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [inG, Prod.mk_add_mk] <;> omega

theorem swK_box (i : ℕ) (hi : i ≤ 10) : ∀ p ∈ swK i, 2 ≤ p.1 ∧ p.1 ≤ 4 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 := by
  interval_cases i <;> decide

theorem switch_small_5 :
    (∀ i < 10, GoodD 5 5 (swK i) ∧ nxt 5 5 (swK i) = swK (i + 1)) := by
  intro i hi
  interval_cases i <;> (unfold GoodD; decide)

theorem switch_small_6 :
    (∀ i < 10, GoodD 5 6 (swK i) ∧ nxt 5 6 (swK i) = swK (i + 1)) := by
  intro i hi
  interval_cases i <;> (unfold GoodD; decide)

/-! ## The translated runs -/

/-- A small run of `n` steps, translated: every prefix is reached in the big grid. -/
theorem reach_translate {a b a' b' : ℕ} {t : ℤ × ℤ} (K : ℕ → Finset (ℤ × ℤ)) (n : ℕ)
    (hT : ∀ i < n, TrOK a b a' b' t (K i))
    (hS : ∀ i < n, GoodD a' b' (K i) ∧ nxt a' b' (K i) = K (i + 1)) :
    ∀ j ≤ n, ∀ i, i + j = n → Reach a b ((K i).image (· + t)) j ((K n).image (· + t)) := by
  intro j
  induction j with
  | zero =>
    intro _ i hi
    simp only [add_zero] at hi
    subst hi
    exact corner_reach_zero _
  | succ j ih =>
    intro hj i hi
    have hin : i < n := by omega
    exact corner_reach_succ (step_translate (hT i hin) (hS i hin).1 (hS i hin).2)
      (ih (by omega) (i + 1) (by omega))

/-- Figs. 7–8: six moves re-form the L one row lower; on the way a robot visits `(a - 1, s - 2)`. -/
theorem a1_shift (a b : ℕ) (s : ℤ) (ha : 5 ≤ a) (hs : 3 ≤ s) (hsb : s + 2 ≤ (b : ℤ)) (hs4 : 4 ≤ s) :
    Reach a b (cfgER a s (a - 3)) 6 (cfgL a (s - 1)) ∧
      ((a : ℤ) - 1, s - 2) ∈ run a b (cfgER a s (a - 3)) 1 := by
  -- `3 ≤ s` follows from `4 ≤ s`
  have _ := hs
  set t : ℤ × ℤ := ((a : ℤ) - 5, s - 4) with ht
  obtain ⟨b', hb, hS⟩ : ∃ b' : ℕ, (((b : ℤ) = s + 2 ∧ b' = 6) ∨ (s + 3 ≤ (b : ℤ) ∧ b' = 7)) ∧
      ∀ i < 6, GoodD 5 b' (shK i) ∧ nxt 5 b' (shK i) = shK (i + 1) := by
    rcases (show (b : ℤ) = s + 2 ∨ s + 3 ≤ (b : ℤ) by omega) with h | h
    · exact ⟨6, Or.inl ⟨h, rfl⟩, shift_small_6⟩
    · exact ⟨7, Or.inr ⟨h, rfl⟩, shift_small_7⟩
  have hT : ∀ i < 6, TrOK a b 5 b' t (shK i) := fun i hi =>
    trOK_shift a b s b' ha hs4 hb _ (shK_box i (by omega))
  have R := reach_translate (t := t) shK 6 hT hS
  have e0 : cfgER a s (a - 3) = (shK 0).image (· + t) := by
    ext ⟨i, j⟩
    simp only [cfgER, shK, ht, Finset.image_insert, Finset.image_singleton, Prod.mk_add_mk,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have e6 : cfgL a (s - 1) = (shK 6).image (· + t) := by
    ext ⟨i, j⟩
    simp only [cfgL, shK, ht, Finset.image_insert, Finset.image_singleton, Prod.mk_add_mk,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  refine ⟨by rw [e0, e6]; exact R 6 le_rfl 0 rfl, ?_⟩
  have r1 : run a b (cfgER a s (a - 3)) 1 = (shK 1).image (· + t) := by
    rw [e0]
    exact (corner_reach_succ (step_translate (hT 0 (by omega)) (hS 0 (by omega)).1
      (hS 0 (by omega)).2) (corner_reach_zero _)).2
  rw [r1, show ((a : ℤ) - 1, s - 2) = (4, 2) + t by rw [ht, Prod.mk_add_mk]; congr 1 <;> ring]
  exact Finset.mem_image_of_mem _ (by decide)

/-- Figs. 9–10: after the lap with the sentinel on row 3, ten moves form the L of the column
phase: the start of the grid with `b` columns and `a` rows, turned by `rho b`. On the way the
robots visit `(a - 1, 1)`, `(a - 1, 2)` and the corner `(a - 1, 0)`. -/
theorem a1_switch (a b : ℕ) (ha : 5 ≤ a) (hb : 5 ≤ b) :
    Reach a b (cfgER a 3 (a - 3)) 10 ((cfgL b ((a : ℤ) - 2)).image (rho b)) ∧
      ((a : ℤ) - 1, 1) ∈ run a b (cfgER a 3 (a - 3)) 1 ∧
      ((a : ℤ) - 1, 2) ∈ run a b (cfgER a 3 (a - 3)) 2 ∧
      ((a : ℤ) - 1, 0) ∈ run a b (cfgER a 3 (a - 3)) 9 := by
  set t : ℤ × ℤ := ((a : ℤ) - 5, 0) with ht
  obtain ⟨b', hb', hS⟩ : ∃ b' : ℕ, ((b = 5 ∧ b' = 5) ∨ (6 ≤ b ∧ b' = 6)) ∧
      ∀ i < 10, GoodD 5 b' (swK i) ∧ nxt 5 b' (swK i) = swK (i + 1) := by
    rcases (show b = 5 ∨ 6 ≤ b by omega) with h | h
    · exact ⟨5, Or.inl ⟨h, rfl⟩, switch_small_5⟩
    · exact ⟨6, Or.inr ⟨h, rfl⟩, switch_small_6⟩
  have hT : ∀ i < 10, TrOK a b 5 b' t (swK i) := fun i hi =>
    trOK_switch a b b' ha hb' _ (swK_box i (by omega))
  have R := reach_translate (t := t) swK 10 hT hS
  have e0 : cfgER a 3 (a - 3) = (swK 0).image (· + t) := by
    ext ⟨i, j⟩
    simp only [cfgER, swK, ht, Finset.image_insert, Finset.image_singleton, Prod.mk_add_mk,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have e10 : (cfgL b ((a : ℤ) - 2)).image (rho b) = (swK 10).image (· + t) := by
    ext ⟨i, j⟩
    simp only [cfgL, swK, rho, ht, Finset.image_insert, Finset.image_singleton, Prod.mk_add_mk,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  -- the run after `m` moves, read from the prefixes
  have hrun : ∀ m ≤ 10, run a b (cfgER a 3 (a - 3)) m = (swK m).image (· + t) := by
    intro m hm
    have h2 : Reach a b ((swK 0).image (· + t)) m ((swK m).image (· + t)) := by
      have key : ∀ j ≤ m, ∀ i, i + j = m →
          Reach a b ((swK i).image (· + t)) j ((swK m).image (· + t)) := by
        intro j
        induction j with
        | zero =>
          intro _ i hi
          simp only [add_zero] at hi
          subst hi
          exact corner_reach_zero _
        | succ j ih =>
          intro hj i hi
          have hin : i < 10 := by omega
          exact corner_reach_succ (step_translate (hT i hin) (hS i hin).1 (hS i hin).2)
            (ih (by omega) (i + 1) (by omega))
      exact key m le_rfl 0 (by omega)
    rw [e0]; exact h2.2
  have hpt : ∀ y : ℤ, ((a : ℤ) - 1, y) = (4, y) + t := by
    intro y; rw [ht, Prod.mk_add_mk]; congr 1 <;> ring
  refine ⟨by rw [e0, e10]; exact R 10 le_rfl 0 rfl, ?_, ?_, ?_⟩
  · rw [hrun 1 (by omega), hpt]; exact Finset.mem_image_of_mem _ (by decide)
  · rw [hrun 2 (by omega), hpt]; exact Finset.mem_image_of_mem _ (by decide)
  · rw [hrun 9 (by omega), hpt]; exact Finset.mem_image_of_mem _ (by decide)

end A1W

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
