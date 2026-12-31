module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerHoleSinglePrefix
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerHoleManyPrefix
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerHoleSweep

@[expose] public section

/-!
# Five-ring tower start: three-consecutive ends go outward and four-node ends can fill the hole

Navarra2025Oblivious, Theorem III.3, p.5 (proof case omitted in the paper) →
`fiveTowerMoveS_manyFwd_rest_endAwayHole` → PROVED (one case lemma of the proof, not the theorem).
The fixed-order construction combines #2568 (`FiveTowerHoleSinglePrefix`), #2569
(`FiveTowerHoleManyPrefix`) and #2570 (`FiveTowerHoleSweep`) through the interface `FiveTowerHoleRun`.
This branch uses the no-multiplicity sequential round-robin model and the normalized tower start.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open TowerHole in
/-- The capped view from robot `j` at `c j`, in orientation `o`, is the indicator of `P` over offsets `z`: the view at `z` is `1` when `P z` holds and `0` otherwise. The hypothesis `h` says exactly that the node `c j + sign o * z` is occupied in `c` iff `P z` holds, so the capped count is `1` in the occupied case and `0` in the empty case. -/
private theorem towerHole_view (alg : RingProgram) (c : Config alg) (j : Fin alg.robots)
    (o : Bool) (P : ZMod 5 → Prop) [DecidablePred P]
    (h : ∀ z, Occupied c (c j + sign o * z) ↔ P z) :
    view .none c (c j) o = fun z => if P z then 1 else 0 := by
  funext z
  simp only [view, cap]
  by_cases hz : P z
  · obtain ⟨i, hi⟩ := (h z).2 hz
    have hc : 0 < count c (c j + sign o * z) :=
      Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    simpa only [hz, ite_true] using Nat.min_eq_right hc
  · have hc : count c (c j + sign o * z) = 0 := by
      simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_univ, true_implies]
      intro i hi
      exact hz ((h z).1 ⟨i, hi⟩)
    simp [hz, hc]

open TowerHole in
/-- When `c` is surjective, every node of the five-ring is occupied, so the capped view from any robot `j` at `c j` in any orientation `o` is constantly `1`. -/
private theorem towerHole_fullView (alg : RingProgram) (c : Config alg)
    (hc : Function.Surjective c) (j : Fin alg.robots) (o : Bool) :
    view .none c (c j) o = fun _ => 1 := by
  simpa using towerHole_view alg c j o (fun _ => True) (fun z =>
    iff_true_intro (hc (c j + sign o * z)))

open TowerHole in
/-- If every orientation `o` gives robot `j` the same view `v`, the program does not stay on that view (`hm`), and `d` is a neighbour of `c j`, namely `c j + 1` or `c j - 1`, then the move to `d` is `Legal alg c j d`: the orientation matching the direction of the move makes `alg.move 5 v` land on `d`. -/
private theorem towerHole_aim (alg : RingProgram) (c : Config alg) (j : Fin alg.robots)
    (v : ZMod 5 → ℕ) (hv : ∀ o, view .none c (c j) o = v) (hm : alg.move 5 v ≠ .stay)
    (d : ZMod 5) (hd : d = c j + 1 ∨ d = c j - 1) : Legal alg c j d := by
  cases he : alg.move 5 v with
  | stay => exact (hm he).elim
  | fwd =>
    rcases hd with rfl | rfl
    · exact ⟨true, by simp [dest, hv, he, sign, Move.delta]⟩
    · exact ⟨false, by simp [dest, hv, he, sign, Move.delta, sub_eq_add_neg]⟩
  | bwd =>
    rcases hd with rfl | rfl
    · exact ⟨false, by simp [dest, hv, he, sign, Move.delta]⟩
    · exact ⟨true, by simp [dest, hv, he, sign, Move.delta, sub_eq_add_neg]⟩

open TowerHole in
/-- Assembles `TowerHole.Moves alg (alg.move 5 (fun _ => 1) ≠ .stay)` from four answers of `alg` on five-ring views. `h3` gives the first move from node `3` to `2` in a three-node configuration; `hOut` gives the outward move from node `1` to `0`; `hF1` and `hHole` give both neighbour moves when `c` has a single hole next to robot `j`; and the full-occupancy case follows from `towerHole_aim` under the `moving` hypothesis. -/
private theorem towerHole_moves (alg : RingProgram)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hOut : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hF1 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd)
    (hHole : alg.move 5 (fun z => if z = 1 then 0 else 1) = .fwd) :
    Moves alg (alg.move 5 (fun _ => 1) ≠ .stay) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c j hs hj
    refine towerHole_aim alg c j _ ?_ h3 2 ?_
    · intro o
      apply towerHole_view
      intro z
      rw [hs, hj]
      exact (show ∀ o : Bool, ∀ z : ZMod 5,
        (3 + sign o * z = 0 ∨ 3 + sign o * z = 1 ∨ 3 + sign o * z = 3) ↔
          z = 0 ∨ z = 2 ∨ z = 3 by decide) o z
    · right
      rw [hj]
      decide
  · intro c j hs hj
    have hv : view .none c (c j) true = fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 := by
      apply towerHole_view
      intro z
      rw [hs, hj]
      exact (show ∀ z : ZMod 5,
        (1 + sign true * z = 1 ∨ 1 + sign true * z = 2 ∨ 1 + sign true * z = 3) ↔
          z = 0 ∨ z = 1 ∨ z = 2 by decide) z
    refine ⟨true, ?_⟩
    rw [dest, hv, hOut, hj]
    decide
  · intro c j h hs hh d hd
    have forward (v : ZMod 5 → ℕ) (hv : view .none c (c j) true = v)
        (hm : alg.move 5 v = .fwd) : Legal alg c j (c j + 1) :=
      ⟨true, by simp [dest, hv, hm, sign, Move.delta]⟩
    have backward (v : ZMod 5 → ℕ) (hv : view .none c (c j) false = v)
        (hm : alg.move 5 v = .fwd) : Legal alg c j (c j - 1) :=
      ⟨false, by simp [dest, hv, hm, sign, Move.delta, sub_eq_add_neg]⟩
    rcases hh with rfl | rfl <;> rcases hd with rfl | rfl
    · apply forward _ _ hHole
      have hh' : view .none c (c j) true = fun z => if z ≠ 1 then 1 else 0 := by
        apply towerHole_view
        intro z
        rw [hs]
        exact (show ∀ p z : ZMod 5, p + sign true * z ≠ p + 1 ↔ z ≠ 1 by decide) _ _
      simpa only [ite_not] using hh'
    · apply backward _ _ hF1
      have hh' : view .none c (c j) false = fun z => if z ≠ -1 then 1 else 0 := by
        apply towerHole_view
        intro z
        rw [hs]
        exact (show ∀ p z : ZMod 5, p + sign false * z ≠ p + 1 ↔ z ≠ -1 by decide) _ _
      simpa only [ite_not] using hh'
    · apply forward _ _ hF1
      have hh' : view .none c (c j) true = fun z => if z ≠ -1 then 1 else 0 := by
        apply towerHole_view
        intro z
        rw [hs]
        exact (show ∀ p z : ZMod 5, p + sign true * z ≠ p - 1 ↔ z ≠ -1 by decide) _ _
      simpa only [ite_not] using hh'
    · apply backward _ _ hHole
      have hh' : view .none c (c j) false = fun z => if z ≠ 1 then 1 else 0 := by
        apply towerHole_view
        intro z
        rw [hs]
        exact (show ∀ p z : ZMod 5, p + sign false * z ≠ p - 1 ↔ z ≠ 1 by decide) _ _
      simpa only [ite_not] using hh'
  · intro hm c hc j d hd
    exact towerHole_aim alg c j _ (towerHole_fullView alg c hc j) hm d hd

open TowerHole in
/-- A frozen `TowerHole.Suffix` that keeps the surjective configuration `c` unchanged forever. The order is `π`, activations keep phase `T`, and `hm` says the full view stays, so every activated robot stays put. The suffix is safe because surjectivity puts robots on nodes `0` and `1`, so `c` is never gathered. -/
def towerHole_freeze (alg : RingProgram) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots)) (T : ℕ) (c : Config alg)
    (hc : Function.Surjective c) (hm : alg.move 5 (fun _ => 1) = .stay) :
    Suffix alg hk π T c where
  pos := fun _ => c
  start_eq := rfl
  step t := by
    refine ⟨c (active hk π (T + t)), ⟨true, ?_⟩, ?_⟩
    · rw [dest, towerHole_fullView alg c hc, hm]
      simp [Move.delta]
    · simp
  safe _ hg := by
    obtain ⟨i, hi⟩ := hc 0
    obtain ⟨j, hj⟩ := hc 1
    have hij := hg i j
    rw [hi, hj] at hij
    exact (by decide : (0 : ZMod 5) ≠ 1) hij

open TowerHole in
/-- Glues a `TowerHole.Prefix` `p` and a `TowerHole.Suffix` `q` starting at `p.pos p.stop` into an `Execution` for the five-ring instance `⟨5, by decide, s⟩` under axes with no multiplicity, sequential scheduling and round-robin order. The execution follows `p` before `p.stop` and `q` afterwards, and is never gathered: `p.safe` before the junction and `q.safe` after it. -/
private theorem towerHole_join (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (s : ∀ k, Fin k → ZMod 5) (hk : 0 < alg.robots) (moving : Prop)
    (p : Prefix alg moving hk (s alg.robots))
    (q : Suffix alg hk p.order p.stop (p.pos p.stop)) :
    ∃ e : Execution axes ⟨5, by decide, s⟩ alg, ¬ Gathers e.pos := by
  classical
  let pos (t : ℕ) := if t < p.stop then p.pos t else q.pos (t - p.stop)
  have before (t : ℕ) (ht : t ≤ p.stop) : pos t = p.pos t := by
    rcases lt_or_eq_of_le ht with h | rfl
    · simp [pos, h]
    · simp [pos, q.start_eq]
  have after (t : ℕ) : pos (p.stop + t) = q.pos t := by simp [pos]
  have step (t : ℕ) : ∃ o, pos (t + 1) =
      Function.update (pos t) (active hk p.order t)
        (dest .none alg (pos t) o (active hk p.order t)) := by
    by_cases ht : t < p.stop
    · obtain ⟨d, ⟨o, hd⟩, he⟩ := p.step t ht
      refine ⟨o, ?_⟩
      rw [before _ (by omega), before _ (by omega), hd, he]
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt ht)
      obtain ⟨d, ⟨o, hd⟩, he⟩ := q.step u
      refine ⟨o, ?_⟩
      rw [Nat.add_assoc, after, after, hd, he]
  refine ⟨{ pos := pos
            active := fun t => {active hk p.order t}
            orient := fun t _ => Classical.choose (step t)
            start := (before 0 (Nat.zero_le _)).trans p.start_eq
            step_active := ?_
            step_idle := ?_
            sched := ?_ }, ?_⟩
  · intro t j hj
    have hj' : j = active hk p.order t := Set.mem_singleton_iff.mp hj
    subst j
    rw [hm]
    simpa only [Function.update_self] using congrFun (Classical.choose_spec (step t)) (active hk p.order t)
  · intro t j hj
    have hj' : j ≠ active hk p.order t := fun h => hj (Set.mem_singleton_iff.mpr h)
    rw [Classical.choose_spec (step t), Function.update_of_ne hj']
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, fun j t => ?_⟩, ⟨p.order, fun t i hi => ?_⟩⟩
    · refine ⟨(p.order.symm j).val + t * alg.robots, ?_, ?_⟩
      · have h := Nat.le_mul_of_pos_right t hk
        omega
      · have he : ((p.order.symm j).val + t * alg.robots) % alg.robots =
            (p.order.symm j).val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (p.order.symm j).isLt]
        change j ∈ ({active hk p.order _} : Set (Fin alg.robots))
        rw [Set.mem_singleton_iff, active, show (⟨_, Nat.mod_lt _ hk⟩ : Fin alg.robots) = p.order.symm j from Fin.ext he,
          Equiv.apply_symm_apply]
    · change {active hk p.order t} = {p.order i}
      rw [active, show (⟨_, Nat.mod_lt _ hk⟩ : Fin alg.robots) = i from Fin.ext hi]
  · apply not_gathers_of_forall
    intro t
    change ¬ Gathered (pos t)
    by_cases ht : t ≤ p.stop
    · rw [before t ht]
      exact p.safe t ht
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (by omega : p.stop ≤ t)
      rw [after]
      exact q.safe u

/-- The fixed-order adversary for this branch of the five-ring tower start. -/
theorem fiveTowerMoveS_manyFwd_rest_endAwayHole (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (hnE : alg.move w.n (fun z => if z = -2 then 0 else 1) ≠ .bwd ∧ alg.move w.n (fun z => if z = 2 then 0 else 1) ≠ .fwd) (hnS : alg.move w.n (fun z => if z = 1 then 0 else 1) ≠ .stay)
    (hnH : alg.move w.n (fun z => if z = 1 then 0 else 1) = .fwd → alg.move w.n (fun z => if z = -2 then 0 else 1) ≠ .stay ∧ alg.move w.n (fun z => if z = 2 then 0 else 1) ≠ .stay)
    (hNoIn : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .fwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .bwd)
    (hCenter : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) ≠ .stay)
    (hNoStay : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .stay ∧
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hHole : alg.move w.n (fun z => if z = 1 then 0 else 1) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  cases w with
  | mk n hN s =>
    change n = 5 at h5
    subst n
    have hOut : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd := by
      have hi := hNoIn.1
      have ht := hNoStay.1
      cases h : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0)
      · exact (ht h).elim
      · exact (hi h).elim
      · rfl
    let moving := alg.move 5 (fun _ => 1) ≠ .stay
    have moves : TowerHole.Moves alg moving := towerHole_moves alg h3 hOut hF1 hHole
    have hStart : TowerHole.Start (alg := alg) (s alg.robots) := by
      refine ⟨?_, hn.2.1, hc2⟩
      intro p
      constructor
      · rintro ⟨j, rfl⟩
        exact hn.1 j
      · rintro (rfl | rfl | rfl)
        · obtain ⟨i, j, hij, hi, hj⟩ := hn.2.1
          exact ⟨i, hi⟩
        · exact hn.2.2.1
        · exact hn.2.2.2
    obtain ⟨j, hj⟩ := hn.2.2.1
    have hk : 0 < alg.robots := Nat.zero_lt_of_lt j.isLt
    have hp : Nonempty (TowerHole.Prefix alg moving hk (s alg.robots)) := by
      by_cases hB : ∃ i j, i ≠ j ∧ s alg.robots i = 1 ∧ s alg.robots j = 1
      · exact TowerHole.manyPrefix alg moving moves hk _ hStart hB
      · refine TowerHole.singlePrefix alg moving moves hk _ hStart ⟨j, hj, ?_⟩
        intro i hi
        by_contra hij
        exact hB ⟨i, j, hij, hi, hj⟩
    obtain ⟨p⟩ := hp
    by_cases hMove : moving
    · obtain ⟨q⟩ := TowerHole.sweep alg moving moves hMove hk p.order p.stop _ (p.ready hMove)
      exact towerHole_join axes hm hs ho alg s hk moving p q
    · have hStay : alg.move 5 (fun _ => 1) = .stay := not_not.mp hMove
      exact towerHole_join axes hm hs ho alg s hk moving p
        (towerHole_freeze alg hk p.order p.stop _ p.full hStay)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
