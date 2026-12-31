module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyStayFwd
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyFwdRestEndIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyFwdRestEndStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyFwdRestEndAwayHole
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyFwdRestEndAwayIn

@[expose] public section

/-!
# The 5-ring tower start, V3 moves, a pair robot may stay, ManyFwd: sub-case Rest

Piece of hub task 1432 (`RingRRUC.fiveTowerMoveS_manyFwd`, [Navarra2025Oblivious] Theorem III.3,
p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at
least one on `1`, at least two on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run; orientation free per activation).  Start views: `V1 = {0,1,3}`, `V2 = {0,2,4}`
(pair robots, one of them stays: `hS`), `V3 = {0,2,3}` (robot on `3`, moves: `h3`, either side).
Views of a four-node state (hole `h`, no multiplicity), in the frame of the robot: `F1 = {z ≠ -1}`
(hole right behind), `F1' = {z ≠ 1}` (hole right ahead), `F2 = {z ≠ -2}`, `F2' = {z ≠ 2}`.  A robot
next to the hole (an *end*, `h ± 1`) sees `F1` or `F1'`; a robot at distance two (*inner*, `h ± 2`) sees
`F2` or `F2'` (the adversary picks the orientation).  `hF1`: an end robot can always be sent inward.

Sub-case: no inner robot can reach its end, no end robot can stay, and if an end robot can enter the hole then no inner robot can stay.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The occupied nodes, expressed relative to the active robot. -/
def mfr_rel {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k) : Finset (ZMod 5) :=
  Finset.univ.image (fun j => c j - c r)

/-- The six ways to place two other occupied nodes relative to the active robot. -/
theorem mfr_shapes : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a ≠ b →
    ({0, a, b} : Finset (ZMod 5)) = {0, 1, 2} ∨
    ({0, a, b} : Finset (ZMod 5)) = {0, 4, 3} ∨
    ({0, a, b} : Finset (ZMod 5)) = {0, 1, 4} ∨
    ({0, a, b} : Finset (ZMod 5)) = {0, 1, 3} ∨
    ({0, a, b} : Finset (ZMod 5)) = {0, 2, 4} ∨
    ({0, a, b} : Finset (ZMod 5)) = {0, 2, 3} := by decide

/-- If the occupied nodes seen from robot `r` (`mfr_rel c r`) form exactly three nodes, they are one of the six three-node sets containing `0`: `{0,1,2}`, `{0,4,3}`, `{0,1,4}`, `{0,1,3}`, `{0,2,4}` or `{0,2,3}`. Follows from `mfr_shapes` applied to the two nonzero elements. -/
theorem mfr_rel_shapes {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k)
    (hcard : (mfr_rel c r).card = 3) :
    mfr_rel c r = {0, 1, 2} ∨ mfr_rel c r = {0, 4, 3} ∨
    mfr_rel c r = {0, 1, 4} ∨ mfr_rel c r = {0, 1, 3} ∨
    mfr_rel c r = {0, 2, 4} ∨ mfr_rel c r = {0, 2, 3} := by
  exact mfes_rel_shapes c r hcard

/-- Computes the view of robot `r` with orientation `o` (no multiplicity detection) from the relative occupied set. If `mfr_rel c r = T` and `P z` holds exactly when `sign o * z ∈ T`, then the view is `fun z => if P z then 1 else 0`. -/
theorem mfr_view_rel {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k) (o : Bool)
    (T : Finset (ZMod 5)) (P : ZMod 5 → Prop) [DecidablePred P]
    (hT : mfr_rel c r = T) (hP : ∀ z, sign o * z ∈ T ↔ P z) :
    view .none c (c r) o = fun z => if P z then 1 else 0 := by
  apply view_eq_ite_of_iff
  intro z
  rw [← hP, ← hT]
  change (∃ l, c l = c r + sign o * z) ↔ sign o * z ∈ Finset.univ.image (fun j => c j - c r)
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun j => by rw [sub_eq_iff_eq_add, add_comm]

/-- In these rule branches the adversary can keep every occupied node, or open a new one,
in any three-node configuration. -/
theorem mfr_center_stay_choice (alg : RingProgram)
    (hS : (alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hNoIn : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .fwd ∧
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .bwd)
    (hCenter : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots) (hcard : (mfr_rel c r).card = 3) :
    ∃ o, let d := sign o * (alg.move 5 (view .none c (c r) o)).delta
         d = (0 : ZMod 5) ∨ d ∉ mfr_rel c r := by
  rcases mfr_rel_shapes c r hcard with h | h | h | h | h | h
  · refine ⟨true, ?_⟩
    dsimp only
    rw [mfr_view_rel c r true _ (fun z => z = 0 ∨ z = 1 ∨ z = 2) h (by decide), h]
    have hn := hNoIn.1
    generalize alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = m at hn ⊢
    cases m
    · exact Or.inl (by decide)
    · exact (hn rfl).elim
    · exact Or.inr (by decide)
  · refine ⟨true, ?_⟩
    dsimp only
    rw [mfr_view_rel c r true _ (fun z => z = 0 ∨ z = -1 ∨ z = -2) h (by decide), h]
    have hn := hNoIn.2
    generalize alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = m at hn ⊢
    cases m
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
    · exact (hn rfl).elim
  · refine ⟨true, Or.inl ?_⟩
    rw [mfr_view_rel c r true _ (fun z => z = 0 ∨ z = 1 ∨ z = -1) h (by decide), hCenter]
    decide
  · rcases hS with hs | hs
    · refine ⟨true, Or.inl ?_⟩
      rw [mfr_view_rel c r true _ (fun z => z = 0 ∨ z = 1 ∨ z = 3) h (by decide), hs]
      decide
    · refine ⟨false, Or.inl ?_⟩
      rw [mfr_view_rel c r false _ (fun z => z = 0 ∨ z = 2 ∨ z = 4) h (by decide), hs]
      decide
  · rcases hS with hs | hs
    · refine ⟨false, Or.inl ?_⟩
      rw [mfr_view_rel c r false _ (fun z => z = 0 ∨ z = 1 ∨ z = 3) h (by decide), hs]
      decide
    · refine ⟨true, Or.inl ?_⟩
      rw [mfr_view_rel c r true _ (fun z => z = 0 ∨ z = 2 ∨ z = 4) h (by decide), hs]
      decide
  · refine ⟨true, ?_⟩
    dsimp only
    rw [h]
    cases alg.move 5 (view .none c (c r) true)
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)

/-- Seeing the occupied nodes relative to robot `r` (a translation by `c r`) does not change their number: `(mfr_rel c r).card` equals the number of occupied nodes `(Finset.univ.image c).card`. -/
theorem mfr_rel_card {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k) :
    (mfr_rel c r).card = (Finset.univ.image c).card := by
  change (Finset.univ.image (((· - c r) : ZMod 5 → ZMod 5) ∘ c)).card = _
  rw [← Finset.image_image]
  exact Finset.card_image_of_injective _ fun _ _ h => sub_left_inj.mp h

/-- If robot `r` moves to node `y`, every occupied node of `c` other than the old node `c r` is still occupied in `Function.update c r y`. -/
theorem mfr_erase_subset {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k) (y : ZMod 5) :
    (Finset.univ.image c).erase (c r) ⊆ Finset.univ.image (Function.update c r y) := by
  intro z hz
  obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz
  have hjr : j ≠ r := fun e => hne (e ▸ hj.symm)
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by rw [Function.update_of_ne hjr, hj]⟩

/-- For the center-stay branch, support size at least three is a step invariant. -/
theorem mfr_center_stay_step (alg : RingProgram)
    (hS : (alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hNoIn : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .fwd ∧
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .bwd)
    (hCenter : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots)
    (hc : 3 ≤ (Finset.univ.image c).card) :
    ∃ o, 3 ≤ (Finset.univ.image (msf_step alg c r o)).card := by
  let S := Finset.univ.image c
  have hr : c r ∈ S := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  have hcard : (S.erase (c r)).card = S.card - 1 := Finset.card_erase_of_mem hr
  by_cases h3 : S.card = 3
  · obtain ⟨o, hsafe⟩ := mfr_center_stay_choice alg hS hNoIn hCenter c r ((mfr_rel_card c r).trans h3)
    refine ⟨o, ?_⟩
    let y := dest .none alg c o r
    change 3 ≤ (Finset.univ.image (Function.update c r y)).card
    rcases hsafe with hsame | hfresh
    · have hy : y = c r := by change c r + _ = c r; rw [hsame, add_zero]
      rwa [hy, Function.update_eq_self]
    · have hnew : y ∉ S := by
        intro h
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
        apply hfresh
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by rw [hj]; unfold y dest; ring⟩
      have hsub : insert y (S.erase (c r)) ⊆ Finset.univ.image (Function.update c r y) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, Function.update_self _ _ _⟩
        · exact mfr_erase_subset c r y hz
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun hy => hnew (Finset.mem_of_mem_erase hy)), hcard, h3] at hle
      exact hle
  · refine ⟨true, ?_⟩
    have hle := Finset.card_le_card (mfr_erase_subset c r (dest .none alg c true r))
    change 3 ≤ (Finset.univ.image (Function.update c r (dest .none alg c true r))).card
    rw [hcard] at hle
    change 3 ≤ S.card at hc
    omega

/-- The center-stay branch of the normalized five-ring tower start. -/
theorem fiveTowerMoveS_manyFwd_rest_centerStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hCenter : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hle, c0⟩
  dsimp at h5
  subst n
  obtain ⟨i, hi⟩ := hn.2.2.1
  have hk : 0 < alg.robots := Nat.zero_lt_of_lt i.isLt
  refine msf_exec axes hm hs ho alg _ hk (Equiv.refl _)
    (fun _ c => 3 ≤ (Finset.univ.image c).card) ?_ (fun t c hc => ?_) (fun t c hc => ?_)
  · obtain ⟨a, b, hab, ha, hb⟩ := hn.2.1
    obtain ⟨j, hj⟩ := hn.2.2.2
    have hsub : ({0, 1, 3} : Finset (ZMod 5)) ⊆ Finset.univ.image (c0 alg.robots) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    exact (show 3 ≤ ({0, 1, 3} : Finset (ZMod 5)).card by decide).trans (Finset.card_le_card hsub)
  · exact mfr_center_stay_step alg hS hNoIn hCenter c _ hc
  · intro hg
    have hsub : Finset.univ.image c ⊆ {c i} := by
      intro z hz
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_singleton, ← hj]
      exact hg j i
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega

/-- **ManyFwd, sub-case Rest** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_manyFwd_rest (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (hnE : alg.move w.n (fun z => if z = -2 then 0 else 1) ≠ .bwd ∧ alg.move w.n (fun z => if z = 2 then 0 else 1) ≠ .fwd) (hnS : alg.move w.n (fun z => if z = 1 then 0 else 1) ≠ .stay)
    (hnH : alg.move w.n (fun z => if z = 1 then 0 else 1) = .fwd → alg.move w.n (fun z => if z = -2 then 0 else 1) ≠ .stay ∧ alg.move w.n (fun z => if z = 2 then 0 else 1) ≠ .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hIn : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd
  · exact fiveTowerMoveS_manyFwd_rest_endIn axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hnE hnS hnH hIn
  have hnIn := not_or.mp hIn
  by_cases hCenter : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) = .stay
  · exact fiveTowerMoveS_manyFwd_rest_centerStay axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hnE hnS hnH
      hnIn hCenter
  by_cases hStay : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay
  · exact fiveTowerMoveS_manyFwd_rest_endStay axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hnE hnS hnH
      hnIn hCenter hStay
  have hnStay := not_or.mp hStay
  by_cases hHole : alg.move w.n (fun z => if z = 1 then 0 else 1) = .fwd
  · exact fiveTowerMoveS_manyFwd_rest_endAwayHole axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hnE hnS hnH
      hnIn hCenter hnStay hHole
  have hInFour : alg.move w.n (fun z => if z = 1 then 0 else 1) = .bwd := by
    generalize alg.move w.n (fun z => if z = 1 then 0 else 1) = m at hnS hHole ⊢
    cases m <;> simp_all
  exact fiveTowerMoveS_manyFwd_rest_endAwayIn axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hnE hnS hnH
    hnIn hCenter hnStay hInFour

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
