module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide

@[expose] public section

/-!
# A1 with a tower-guarded second rule, on grids with both sides at least five (hub task #3117)

`withTowers r` runs the rule `r` when the robot sees a tower (a node of its view holding at least
two robots) and A1 (`A1W.a1Rule`, hub task #600) otherwise. From the designated start of A1 the
wide run never forms a tower (`A1W.Good` keeps four distinct nodes), so every robot runs A1 and
the certificate `a1Wide` carries over.

| Source | Lean name | Status |
| --- | --- | --- |
| Bramas2026AsyncGrid §4.1, Theorem 4 (A1, both sides ≥ 5), the rule guarded by towers | `A1U.a1Wide_withTowers` | PROVED (fair atomic rounds, GR-async, as `a1Wide`) |
| no tower is seen when the robots occupy distinct nodes | `A1U.no_tower` | PROVED (helper) |
| one round of `withTowers r` = one round of A1 on such configurations | `A1U.step_withTowers` | PROVED (helper) |

The proof is the proof of `a1Wide` (GridAsyncPhi2/A1Wide.lean): along the run every
configuration is an iterate of `a1Move` from the start, hence `A1W.Good` (`A1W.a1_cycle`), hence
injective (`good_indexed`); with injective positions `towerSeen` fails for every robot
(`no_tower`), so the round of `withTowers r` is the round of A1 (`step_withTowers`) and
`A1W.step_bridge` applies. The scheduler is the hub model's fair atomic rounds, not the paper's
ASYNC (see the status note of A1Wide.lean).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

namespace A1U

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-- Some node of the view holds at least two robots (a tower). -/
def towerSeen (v : HopView (ℤ × ℤ) (Fin 1)) : Prop :=
  ∃ δ, 2 ≤ Multiset.card (v.colours δ)

open Classical in
/-- Run `r` when a tower is in view, A1 otherwise. -/
noncomputable def withTowers (r : Rule 1) : Rule 1 := fun v =>
  if towerSeen v then r v else A1W.a1Rule v

/-- With the robots on distinct nodes, no robot sees a tower. -/
theorem no_tower {a b : ℕ} (adv : Fin 4 → GFrame) (c : Fin 4 → (Fin a × Fin b) × Fin 1)
    (i : Fin 4) (hinj : Function.Injective fun j => gAx (c j).1) :
    ¬ towerSeen (egoView a b 2 adv c i) := by
  classical
  rintro ⟨δ, hδ⟩
  simp only [egoView, Multiset.card_map, Finset.card_val] at hδ
  obtain ⟨j1, h1, j2, h2, hne⟩ := Finset.one_lt_card.1 (Nat.lt_of_lt_of_le Nat.one_lt_two hδ)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  apply hne
  apply hinj
  have h := (adv i).fwd_injective (h1.2.trans h2.2.symm)
  simpa using h

/-- Two algorithms whose computations agree on the current views make the same round. -/
theorem step_congr_compute {ι S : Type*} {sys : System ι} (alg alg' : Algorithm sys S)
    (A : Set ι) (adv : sys.Adv) (c : Configuration sys S)
    (h : ∀ i, alg.compute (c i).2 (sys.look adv (fun j => (c j).1) i) =
      alg'.compute (c i).2 (sys.look adv (fun j => (c j).1) i)) :
    step sys alg A adv c = step sys alg' A adv c := by
  funext i
  simp only [step, h i]

/-- On a configuration with the robots on distinct nodes, a round of `withTowers r` is a round
of A1. -/
theorem step_withTowers (r : Rule 1) {a b : ℕ}
    (c : Configuration (egoSystem a b 2 (Fin 1) 4) (Fin 1)) (A : Set (Fin 4))
    (adv : Fin 4 → GFrame) (hinj : Function.Injective fun j => gAx (c j).1.1) :
    step (egoSystem a b 2 (Fin 1) 4)
        { init := (0 : Fin 1), initLight := (0 : Fin 1),
          compute := fun _ v => (0, withTowers r v) } A adv c =
      step (egoSystem a b 2 (Fin 1) 4)
        { init := (0 : Fin 1), initLight := (0 : Fin 1),
          compute := fun _ v => (0, A1W.a1Rule v) } A adv c := by
  apply step_congr_compute
  intro i
  have hnt := no_tower adv (fun j => (c j).1) i hinj
  show ((0 : Fin 1), withTowers r (egoView a b 2 adv (fun j => (c j).1) i)) =
    ((0 : Fin 1), A1W.a1Rule (egoView a b 2 adv (fun j => (c j).1) i))
  unfold withTowers
  -- `split_ifs` closes the tower branch from `hnt`
  split_ifs
  rfl

/-- **The tower-guarded rule explores every grid with both sides at least five** from the
designated start of A1, whatever the rule `r` run next to a tower. -/
theorem a1Wide_withTowers (r : Rule 1) (a b : ℕ) (ha : 5 ≤ a) (hb : 5 ≤ b) :
    Explores (fun _ => 0) 0 (a1WStart a b ha hb) (withTowers r) := by
  classical
  intro e h0 hfair hor v T
  obtain ⟨hgood, hcov⟩ := A1W.a1_cycle a b ha hb
  set P : ℕ → Fin 4 → ℤ × ℤ := fun t j => gAx (e.conf t j).1.1 with hPdef
  have hP0 : Finset.univ.image (P 0) = A1W.cfgL a ((b : ℤ) - 2) := by
    rw [← a1WStart_image a b ha hb]
    simp only [hPdef, h0]
  -- one round: the enabled robot moves if it is active, nobody else moves
  have hstep : ∀ t m, P t = (a1Move a b)^[m] (P 0) →
      P (t + 1) = if a1En a b (P t) ∈ e.sched t then a1Move a b (P t) else P t := by
    intro t m hm
    have hg : A1W.Good a b (Finset.univ.image (P t)) := by
      rw [hm, image_iterate_a1Move, hP0]; exact hgood m
    obtain ⟨hinj, k, u, hu, hin, hj, hen, hmove⟩ := good_indexed a b (P t) hg
    have hbr := A1W.step_bridge (e.conf t) (e.sched t) (e.adv t) (hor t) hinj k u hu hj hin
    rw [hen]
    funext j
    have := hbr j
    rw [← step_withTowers r (e.conf t) (e.sched t) (e.adv t) hinj, ← e.step_eq t] at this
    change P (t + 1) j = _ at this
    rw [this]
    by_cases hk : k ∈ e.sched t
    · rw [ite_eq_left hk, hmove j]
      by_cases hjk : j = k
      · rw [ite_eq_left ⟨hjk, hk⟩, ite_eq_left hjk]
      · rw [ite_eq_right (fun h => hjk h.1), ite_eq_right hjk]
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.2)]
  have hinv : ∀ t, ∃ m, P t = (a1Move a b)^[m] (P 0) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ t ih =>
      obtain ⟨m, hm⟩ := ih
      rw [hstep t m hm]
      split_ifs
      · exact ⟨m + 1, by rw [hm, Function.iterate_succ_apply']⟩
      · exact ⟨m, hm⟩
  have hX : ∀ t, P (t + 1) = if a1En a b (P t) ∈ e.sched t then a1Move a b (P t) else P t :=
    fun t => hstep t _ (hinv t).choose_spec
  obtain ⟨m, hm⟩ := hinv T
  have hvG : A1W.inG a b (gAx v) := by
    simp only [A1W.inG, gAx]
    have := v.1.isLt; have := v.2.isLt
    omega
  obtain ⟨n, hn, hvn⟩ := hcov _ hvG m
  obtain ⟨t, ht, hPt⟩ := a1w_iterate_reach P e.sched hfair (a1En a b) (a1Move a b) hX (n - m) T
  have hPt' : P t = (a1Move a b)^[n] (P 0) := by
    rw [hPt, hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hn]
  rw [← hP0, ← image_iterate_a1Move, ← hPt'] at hvn
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hvn
  exact ⟨t, ht, i, gAx_injective a b hi⟩

end A1U

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
