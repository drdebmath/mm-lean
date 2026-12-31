module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveAEndAwayStayDistIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, EndAway: StayDistIn

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_awayStay_endAway_StayDistIn` → PROVED.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

theorem fiveTower_awayStay_endAway_StayDistIn
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceStay : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay))
    (hctrMoves : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hdistIn : (alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 then 1 else 0) = .bwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  have _unused := And.intro h3 h2
  obtain ⟨hall, ⟨r, i0, hri, hr, hi0⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hk2 : 2 ≤ alg.robots := by
    rcases Nat.lt_or_ge alg.robots 2 with h | h
    · exact absurd (Fin.ext (by have := r.isLt; have := i0.isLt; omega)) hri
    · exact h
  let π : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk⟩ r
  have hπ0 : siAct alg.robots hk π 0 = r := by
    simp [siAct, π]
  obtain ⟨n01, n03, hfirst⟩ := si_f_start w.n h5
  have hP0 : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, w.start alg.robots j = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨r, hr⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩]
    · rintro ⟨j, rfl⟩
      exact hall j
  have hd : dest .none alg (w.start alg.robots) true r = 4 :=
    (tower5_dest_of alg _ _ hP0 r 0 hr true _ (tower5_f_v1 w.n h5) _ h1).trans hfirst
  have hi0r : i0 ≠ r := fun h => hri h.symm
  have hb1r : b1 ≠ r := fun h => n01 (by rw [← hr, ← hb1, h])
  have hc3r : c3 ≠ r := fun h => n03 (by rw [← hr, ← hc3, h])
  have key : ∀ t, SiInv (siPos alg (w.start alg.robots) hk π (t + 1))
      (siAct alg.robots hk π (t + 1)) := by
    intro t
    induction t with
    | zero =>
      rw [siPos_succ]
      apply siCh_spec
      rw [hπ0]
      refine ⟨true, ?_⟩
      show SiInv (Function.update (w.start alg.robots) r
        (dest .none alg (w.start alg.robots) true r)) _
      rw [hd]
      refine ⟨3, Or.inr (Or.inl fun x => (si_f_four3 w.n h5 x).trans ⟨?_, ?_⟩)⟩
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨i0, (Function.update_of_ne hi0r _ _).trans hi0⟩
        · exact ⟨b1, (Function.update_of_ne hb1r _ _).trans hb1⟩
        · exact ⟨c3, (Function.update_of_ne hc3r _ _).trans hc3⟩
        · exact ⟨r, by rw [Function.update_self]⟩
      · rintro ⟨i, rfl⟩
        rcases eq_or_ne i r with rfl | hir
        · rw [Function.update_self]
          exact Or.inr (Or.inr (Or.inr rfl))
        · rw [Function.update_of_ne hir]
          rcases hall i with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
    | succ t ih =>
      rw [siPos_succ alg _ hk π (t + 1)]
      exact siCh_spec alg _ _ _ (si_step alg h5 hE1 hE2 hIs hceStay hctrMoves hdistIn _ _ _
        (siAct_succ_ne _ hk hk2 π (t + 1)) ih)
  refine si_run axes hm hs ho alg w hk π (fun t => ?_)
  rcases t with _ | t
  · intro hg
    exact n01 (hr.symm.trans ((hg r b1).trans hb1))
  exact si_ng h5 _ _ (key t)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
