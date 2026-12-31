module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LWalk
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LSep
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LGath

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], selection phase: Count (hub task #3436 split)

For the learner `KnowsKT5LProtocol.lAlg G C` from a gathered-phase protocol with `GOk G C`:
the state count: walk states `wSt` (`walk_inv`), done states, gathered states `gSt` with `G`'s state in the set `S` of `GOk` for `T = Tsw`; product bound, `n < 2 ^ (log₂ n + 1)`. Use the case split `KnowsKT5LWalk.walk_dichotomy` with `walk_inv`, `KnowsKT5LSep.sep_final`
and `KnowsKT5LGath.gath_run`.

Every state of a run at a round `t ≤ Tsw C n` lies in the finite set
`walkSet ∪ decSet ∪ doneSet ∪ gSet` (`mem_cands`): walk states (home, round `≤ 3n`, moves
`≤ 3n`), decisions after the tour (home, moves `≤ 3n`), done states (`δ < n`, moves `≤ 3n`,
rank `< k`), gathered states (round, zc, zcc `≤ Tsw`, moves `≤ 3n`, rank `< k`, pending move
`≤ 2`, `G`'s state in the set `S` of `GOk` for `T = Tsw C n`). Its size is at most
`8 M^(C+5) 2^(C k log₂ n + C)` with `M = Tsw C n + 1 ≤ 2^(C + 2 log₂ n + 8)` (`cands_card_le`).

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Lemma 3, proof of Theorem 5 (pp. 12-15) | `learner_count` | PROVED (with `D = (C+5)(C+8) + 3C + 13`) |
| helper: every state up to `Tsw` is a candidate | `mem_cands` | PROVED (by `walk_dichotomy`, `walk_inv`, `sep_final`, `gath_run`) |
| helper: the number of candidates | `cands_card_le` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LCount

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Models
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol

/-- Candidate walk states: home, round `≤ 3n`, clockwise moves `≤ 3n`. -/
noncomputable def walkSet (w : UInstance) : Finset ℕ :=
  ((HsN w) ×ˢ (Finset.range (3 * w.n + 1) ×ˢ Finset.range (3 * w.n + 1))).image
    fun q => (wSt w.n w.k (HsN w) q.1 q.2.1 q.2.2).enc

/-- Candidate decisions after the tour: home, clockwise moves `≤ 3n`. -/
noncomputable def decSet (w : UInstance) : Finset ℕ :=
  ((HsN w) ×ˢ Finset.range (3 * w.n + 1)).image
    fun q => (decideOf w.n ((tokOffs w.n (HsN w) q.1 q.2).take w.k) q.2).enc

/-- Candidate done states of the gathered case: `δ < n`, moves `≤ 3n`, rank `< k`. -/
noncomputable def doneSet (w : UInstance) : Finset ℕ :=
  (Finset.range w.n ×ˢ (Finset.range (3 * w.n + 1) ×ˢ Finset.range w.k)).image
    fun q => (doneSt w.n q.1 q.2.1 q.2.2).enc

/-- Candidate gathered states, `G`'s state in `S`. -/
noncomputable def gSet (w : UInstance) (T : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (T + 1) ×ˢ (Finset.range (3 * w.n + 1) ×ˢ (Finset.range w.k ×ˢ (S ×ˢ
    (Finset.range (T + 1) ×ˢ (Finset.range (T + 1) ×ˢ Finset.range 3)))))).image
    fun q => (gSt q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2).enc

/-- All candidates. -/
noncomputable def cands (w : UInstance) (T : ℕ) (S : Finset ℕ) : Finset ℕ :=
  walkSet w ∪ decSet w ∪ doneSet w ∪ gSet w T S

/-- **Every state up to the switch round is a candidate.** -/
theorem mem_cands (G : GProto) (C : ℕ) (hG : GOk G C) (w : UInstance) (hw : InstanceOk w)
    (hk : 4 ≤ w.k) (S : Finset ℕ)
    (hS : ∀ (x : ZMod w.n) (rk m : Fin w.k → ℕ) (bl : Fin w.k → Bool)
      (e : ℕ → Option (ZMod w.n)), GStartOk w.n w.k w.start x rk m → ∀ t ≤ Tsw C w.n, ∀ i,
        (runG G w.n w.k w.start e (gStart G w.n w.k x rk m bl) t).st i ∈ S)
    (sch : USchedule w.k) (adv : KAdversary w.n w.k) (hsync : ∀ t i, sch t i = true)
    (t : ℕ) (ht : t ≤ Tsw C w.n) (i : Fin w.k) :
    (rN G C w sch adv t).st i ∈ cands w (Tsw C w.n) S := by
  have hkpos : 0 < w.k := by omega
  have hTn : 3 * w.n + 2 ≤ Tsw C w.n := by unfold Tsw; omega
  have hwalk : ∀ t ≤ 3 * w.n, (∀ t' < t, ¬ Gath (rN G C w sch adv t')) →
      (rN G C w sch adv t).st i ∈ cands w (Tsw C w.n) S := by
    intro t ht hG'
    rw [(KnowsKT5LWalk.walk_inv G C w hw hk sch adv hsync t ht hG' i).1]
    have hp := DynamicSolver.progress_le (edN G C w sch adv) (w.start i) (t - 1)
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
    refine Finset.mem_image.mpr ⟨(w.start i, t, DynamicSelection.progress (edN G C w sch adv) (w.start i) (t - 1)),
      ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨KnowsKT5LWalk.start_mem w i, by omega, by omega⟩
  rcases KnowsKT5LWalk.walk_dichotomy G C w hw hk sch adv hsync with
    ⟨g, hg, hgg, hfirst⟩ | ⟨hsep, -⟩
  · by_cases htg : t ≤ g
    · exact hwalk t (by omega) (fun t' h' => hfirst t' (by omega))
    · obtain ⟨x, hst, -, hrun, -, hdone⟩ :=
        KnowsKT5LGath.gath_run G C hG w hw hk sch adv hsync g hg hgg hfirst
      have hp := DynamicSolver.progress_le (edN G C w sch adv) (w.start i) g
      have hr : rkOf w i (DynamicSelection.progress (edN G C w sch adv) (w.start i) g) < w.k :=
        Nat.mod_lt _ hkpos
      by_cases htT : Tsw C w.n ≤ t
      · obtain ⟨δ, hδ, -, he⟩ := hdone t htT i
        rw [he]
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_image.mpr ⟨(δ, DynamicSelection.progress (edN G C w sch adv) (w.start i) g,
          rkOf w i (DynamicSelection.progress (edN G C w sch adv) (w.start i) g)), ?_, rfl⟩
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨hδ, by omega, hr⟩
      · obtain ⟨s, rfl⟩ : ∃ s, t = g + 1 + s := ⟨t - (g + 1), by omega⟩
        obtain ⟨-, zc, zcc, pd, hzc, hzcc, hpd, he⟩ := hrun s (by omega) i
        rw [he]
        refine Finset.mem_union_right _ ?_
        refine Finset.mem_image.mpr ⟨(g + 1 + s, DynamicSelection.progress (edN G C w sch adv) (w.start i) g,
          rkOf w i (DynamicSelection.progress (edN G C w sch adv) (w.start i) g), _, zc, zcc, pd), ?_, rfl⟩
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨by omega, by omega, hr, hS _ _ _ _ _ hst s (by omega) i, by omega, by omega,
          by omega⟩
  · by_cases h3 : t ≤ 3 * w.n
    · exact hwalk t h3 (fun t' _ => hsep t' (by omega))
    · rw [(KnowsKT5LSep.sep_final G C w hw hk sch adv hsync hsep t (by omega) i).1]
      have hp := DynamicSolver.progress_le (edN G C w sch adv) (w.start i) (3 * w.n)
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      refine Finset.mem_image.mpr ⟨(w.start i, DynamicSelection.progress (edN G C w sch adv) (w.start i)
        (3 * w.n)), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨KnowsKT5LWalk.start_mem w i, by omega⟩

/-- The arithmetic of the exponent. -/
theorem exp_le (C L X : ℕ) (hLk : L ≤ X) :
    3 + (C + 2 * L + 8) * (C + 5) + (C * X + C) ≤
      ((C + 5) * (C + 8) + 3 * C + 13) * X + ((C + 5) * (C + 8) + 3 * C + 13) := by
  have hD : 3 * C + 10 ≤ (C + 5) * (C + 8) + 3 * C + 13 := by nlinarith [Nat.zero_le (C * C)]
  nlinarith [Nat.mul_le_mul_left (2 * (C + 5)) hLk, Nat.mul_le_mul_right X hD]

/-- The switch round is polynomial in `n`. -/
theorem tsw_le (C n : ℕ) : Tsw C n + 1 ≤ (C + 6) * ((n + 1) * (n + 1)) := by
  unfold Tsw; nlinarith [Nat.zero_le (C * n), Nat.zero_le (n * n)]

/-- **The number of candidates.** -/
theorem cands_card_le (C : ℕ) (w : UInstance) (hw : InstanceOk w) (S : Finset ℕ)
    (hScard : S.card ≤ (Tsw C w.n + 1) ^ C * 2 ^ (C * (w.k * Nat.log2 w.n) + C)) :
    (cands w (Tsw C w.n) S).card ≤
      2 ^ (((C + 5) * (C + 8) + 3 * C + 13) * (w.k * Nat.log2 w.n) +
        ((C + 5) * (C + 8) + 3 * C + 13)) := by
  have hc : (HsN w).card = w.k := KnowsKT5LWalk.HsN_card w hw
  have c1 : (walkSet w).card ≤ w.k * ((3 * w.n + 1) * (3 * w.n + 1)) := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_product, Finset.card_range, hc]
  have c2 : (decSet w).card ≤ w.k * (3 * w.n + 1) := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_range, hc]
  have c3 : (doneSet w).card ≤ w.n * ((3 * w.n + 1) * w.k) := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      Finset.card_range]
  have c4 : (gSet w (Tsw C w.n) S).card ≤ (Tsw C w.n + 1) * ((3 * w.n + 1) *
      (w.k * (S.card * ((Tsw C w.n + 1) * ((Tsw C w.n + 1) * 3))))) := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    simp only [Finset.card_product, Finset.card_range]
  have hcu : (cands w (Tsw C w.n) S).card ≤ (walkSet w).card + (decSet w).card +
      (doneSet w).card + (gSet w (Tsw C w.n) S).card := by
    unfold cands
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact Finset.card_union_le _ _
  have hTs := tsw_le C w.n
  have hTn : 3 * w.n + 2 ≤ Tsw C w.n := by unfold Tsw; omega
  have hn1 : w.n + 1 ≤ 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
  obtain ⟨hn3, hk1, hkn, -⟩ := hw
  clear hc
  generalize (cands w (Tsw C w.n) S).card = cc at *
  generalize (walkSet w).card = a1 at *
  generalize (decSet w).card = a2 at *
  generalize (doneSet w).card = a3 at *
  generalize (gSet w (Tsw C w.n) S).card = a4 at *
  generalize S.card = sc at *
  generalize Tsw C w.n = T at *
  generalize Nat.log2 w.n = L at *
  generalize w.n = n at *
  generalize w.k = k at *
  have ha : 3 * n + 1 ≤ T + 1 := by omega
  have hkM : k ≤ T + 1 := by omega
  have hnM : n ≤ T + 1 := by omega
  have hM1 : 1 ≤ T + 1 := by omega
  have hQ1 : 1 ≤ 2 ^ (C * (k * L) + C) := Nat.one_le_two_pow
  have d1 : k * ((3 * n + 1) * (3 * n + 1)) ≤ (T + 1) * ((T + 1) * (T + 1)) := by gcongr
  have d2 : k * (3 * n + 1) ≤ (T + 1) * (T + 1) := by gcongr
  have d3 : n * ((3 * n + 1) * k) ≤ (T + 1) * ((T + 1) * (T + 1)) := by gcongr
  have d4 : (T + 1) * ((3 * n + 1) * (k * (sc * ((T + 1) * ((T + 1) * 3))))) ≤
      (T + 1) * ((T + 1) * ((T + 1) * (((T + 1) ^ C * 2 ^ (C * (k * L) + C)) *
        ((T + 1) * ((T + 1) * 3))))) := by gcongr
  have e3 : (T + 1) * ((T + 1) * (T + 1)) ≤ (T + 1) ^ (C + 5) * 2 ^ (C * (k * L) + C) := by
    calc (T + 1) * ((T + 1) * (T + 1)) = (T + 1) ^ 3 := by ring
      _ ≤ (T + 1) ^ (C + 5) := Nat.pow_le_pow_right hM1 (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hQ1
  have e2 : (T + 1) * (T + 1) ≤ (T + 1) * ((T + 1) * (T + 1)) := Nat.le_mul_of_pos_left _ hM1
  have e4 : (T + 1) * ((T + 1) * ((T + 1) * (((T + 1) ^ C * 2 ^ (C * (k * L) + C)) *
        ((T + 1) * ((T + 1) * 3))))) = 3 * ((T + 1) ^ (C + 5) * 2 ^ (C * (k * L) + C)) := by
    ring
  have hMb : T + 1 ≤ 2 ^ (C + 2 * L + 8) := by
    have hC6 : C + 6 ≤ 2 ^ (C + 6) := Nat.lt_two_pow_self.le
    calc T + 1 ≤ (C + 6) * ((n + 1) * (n + 1)) := hTs
      _ ≤ 2 ^ (C + 6) * (2 ^ (L + 1) * 2 ^ (L + 1)) := by gcongr
      _ = 2 ^ (C + 2 * L + 8) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hMp : (T + 1) ^ (C + 5) ≤ 2 ^ ((C + 2 * L + 8) * (C + 5)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hMb _
  have hLk : L ≤ k * L := Nat.le_mul_of_pos_left _ (by omega)
  have hpow : 2 ^ 3 * (2 ^ ((C + 2 * L + 8) * (C + 5)) * 2 ^ (C * (k * L) + C)) =
      2 ^ (3 + (C + 2 * L + 8) * (C + 5) + (C * (k * L) + C)) := by
    rw [← pow_add, ← pow_add, ← add_assoc]
  generalize (T + 1) ^ (C + 5) = P at *
  generalize 2 ^ (C * (k * L) + C) = Q at *
  calc cc ≤ 8 * (P * Q) := by omega
    _ ≤ 2 ^ 3 * (2 ^ ((C + 2 * L + 8) * (C + 5)) * Q) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hMp)
    _ = 2 ^ (3 + (C + 2 * L + 8) * (C + 5) + (C * (k * L) + C)) := hpow
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (exp_le C L (k * L) hLk)

/-- **The states up to the switch round**: finitely many, at most `2 ^ (D k log₂ n + D)`. -/
theorem learner_count (G : GProto) (C : ℕ) (hG : GOk G C) : ∃ D : ℕ,
    ∀ w : UInstance, InstanceOk w → 4 ≤ w.k →
      {s | ∃ (sch : USchedule w.k) (adv : KAdversary w.n w.k),
        SchedOk axes_dynamic_ring_almost sch ∧ AdvOkN axes_dynamic_ring_almost adv ∧
        ∃ t ≤ Tsw C w.n, ∃ i,
          (runN (lAlg G C) axes_dynamic_ring_almost.direction w sch adv t).st i = s}.Finite ∧
      {s | ∃ (sch : USchedule w.k) (adv : KAdversary w.n w.k),
        SchedOk axes_dynamic_ring_almost sch ∧ AdvOkN axes_dynamic_ring_almost adv ∧
        ∃ t ≤ Tsw C w.n, ∃ i,
          (runN (lAlg G C) axes_dynamic_ring_almost.direction w sch adv t).st i = s}.ncard ≤
        2 ^ (D * (w.k * Nat.log2 w.n) + D) := by
  refine ⟨(C + 5) * (C + 8) + 3 * C + 13, fun w hw hk => ?_⟩
  obtain ⟨S, hScard, hS⟩ := hG.2 w.n w.k w.start (Tsw C w.n)
  have hsub : {s | ∃ (sch : USchedule w.k) (adv : KAdversary w.n w.k),
        SchedOk axes_dynamic_ring_almost sch ∧ AdvOkN axes_dynamic_ring_almost adv ∧
        ∃ t ≤ Tsw C w.n, ∃ i,
          (runN (lAlg G C) axes_dynamic_ring_almost.direction w sch adv t).st i = s} ⊆
      ↑(cands w (Tsw C w.n) S) := by
    rintro s ⟨sch, adv, hsch, -, t, ht, i, rfl⟩
    exact mem_cands G C hG w hw hk S (fun x rk m bl e h => hS x rk m bl e h) sch adv hsch t ht i
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact cands_card_le C w hw S hScard

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LCount
