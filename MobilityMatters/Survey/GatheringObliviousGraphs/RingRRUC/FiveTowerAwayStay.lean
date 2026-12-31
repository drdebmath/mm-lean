module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayInnerAcross
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayInnerNear
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayEndHole
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayEndAway
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayAllHoleAcross
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayAllHoleNear
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayAllAwayAcross
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayAllAwayNear
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start: the pair robots must step away, the robot on 3 stays

Piece of hub task 1375 (`RingRRUC.fiveTower_never`, [Navarra2025Oblivious] Theorem III.3, p.5;
k = 4 repaired by `RingRRFive.no_rule_gathers_five_four`).  Normalised start on the 5-ring: every
robot on `0`, `1` or `3`, at least two robots on `0` (the tower), at least one on `1` and on `3`
(`k ≥ 4`, any team).  No multiplicity detection.  Views (frame `z`, node `p + sign o * z`):
`V1 = {0,1,3}` (a robot of the pair `0, 1` whose partner is at `+1`), `V2 = {0,2,4}` (partner at
`-1`), `V3 = {0,2,3}` (the robot on `3`; symmetric, so the adversary picks the side of a move).
For a robot of the pair, `V1`/`fwd` and `V2`/`bwd` move toward the partner, `V1`/`bwd` and
`V2`/`fwd` move away (to the empty neighbour).
Hard case (unbounded team): the first move of a tower robot gives four occupied nodes.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Round robin in the order `π`. -/
def awsSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {π ⟨t % k, Nat.mod_lt t hk⟩}

theorem awsSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (awsSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [awsSched, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [awsSched, hj]

/-- Robot `r` moves first, and every robot subsequently has a frame in which it stays. -/
theorem aws_oneMove (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (r : Fin alg.robots) (o0 : Bool) (d : ZMod w.n)
    (hd : dest .none alg (w.start alg.robots) o0 r = d)
    (hfix : ∀ j, ∃ o, dest .none alg (Function.update (w.start alg.robots) r d) o j =
      Function.update (w.start alg.robots) r d j)
    (hng0 : ¬ Gathered (w.start alg.robots))
    (hng : ¬ Gathered (Function.update (w.start alg.robots) r d)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  choose of hof using hfix
  let π : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk⟩ r
  have hπ0 : π ⟨0 % alg.robots, Nat.mod_lt 0 hk⟩ = r := by
    simp [π]
  refine ⟨⟨fun t => if t = 0 then w.start alg.robots else Function.update (w.start alg.robots) r d,
    awsSched alg.robots hk π, fun t j => if t = 0 then o0 else of j, by simp, ?_, ?_,
    awsSched_allows axes hs ho _ hk π⟩, ?_⟩
  · intro t j hj
    simp only [awsSched, Set.mem_singleton_iff] at hj
    rw [hm]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hjr : j = r := hj.trans hπ0
      subst hjr
      simp [hd]
    · have h1 : t + 1 ≠ 0 := by omega
      have h2 : t ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      exact (hof j).symm
  · intro t j hj
    simp only [awsSched, Set.mem_singleton_iff] at hj
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hjr : j ≠ r := fun h => hj (h.trans hπ0.symm)
      simp [Function.update_of_ne hjr]
    · have h1 : t + 1 ≠ 0 := by omega
      have h2 : t ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
  · apply not_gathers_of_forall
    intro t
    by_cases ht : t = 0
    · simp only [ht, ↓reduceIte]
      exact hng0
    · simp only [ht, ↓reduceIte]
      exact hng

theorem aws_f_ne : ∀ m, m = 5 → ((0 : ZMod m) ≠ 1 ∧ (0 : ZMod m) ≠ 3 ∧ (0 : ZMod m) ≠ 4 ∧ (1 : ZMod m) ≠ 2 ∧
    (3 : ZMod m) ≠ 2 ∧ (4 : ZMod m) ≠ 2 ∧ (0 : ZMod m) ≠ 2 ∧
    (∀ x : ZMod m, x ≠ 2 → x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4) ∧
    (0 : ZMod m) + sign true * (Move.delta Move.bwd : ZMod m) = 4) := by
  rintro m rfl
  decide

/-- The views of the four-node configuration with hole `2`. -/
theorem aws_f_hole2 : ∀ m, m = 5 →
    (∀ z : ZMod m, (if (1 : ZMod m) + sign false * z ≠ 2 then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ∧
    (∀ z : ZMod m, (if (1 : ZMod m) + sign true * z ≠ 2 then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ∧
    (∀ z : ZMod m, (if (3 : ZMod m) + sign true * z ≠ 2 then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ∧
    (∀ z : ZMod m, (if (3 : ZMod m) + sign false * z ≠ 2 then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ∧
    (∀ z : ZMod m, (if (0 : ZMod m) + sign false * z ≠ 2 then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
    (∀ z : ZMod m, (if (0 : ZMod m) + sign true * z ≠ 2 then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ∧
    (∀ z : ZMod m, (if (4 : ZMod m) + sign true * z ≠ 2 then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
    (∀ z : ZMod m, (if (4 : ZMod m) + sign false * z ≠ 2 then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
  rintro m rfl
  decide

/-- When both end and inner robots can stay, the first tower move gives a frozen configuration. -/
theorem aws_freeze (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hEs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨hall, ⟨r, i0, hri, hr, hi0⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  obtain ⟨n01, n03, n04, n12, n32, n42, n02, hcov, hfirst⟩ := aws_f_ne w.n h5
  obtain ⟨g1f, g1t, g3t, g3f, g0f, g0t, g4t, g4f⟩ := aws_f_hole2 w.n h5
  have hP0 : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, w.start alg.robots j = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨r, hr⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩]
    · rintro ⟨j, rfl⟩
      exact hall j
  have hd : dest .none alg (w.start alg.robots) true r = 4 := by
    have hv : view .none (w.start alg.robots) (w.start alg.robots r) true =
        fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := by
      rw [tower5_view_indicator _ _ hP0, hr]
      funext z
      exact tower5_f_v1 w.n h5 z
    simp only [dest]
    rw [hv, h1, hr]
    exact hfirst
  have hi0r : i0 ≠ r := fun h => hri h.symm
  have hb1r : b1 ≠ r := fun h => n01 (by rw [← hr, ← hb1, h])
  have hc3r : c3 ≠ r := fun h => n03 (by rw [← hr, ← hc3, h])
  set c' := Function.update (w.start alg.robots) r 4 with hc'
  have hP : ∀ x, (x ≠ 2) ↔ ∃ j, c' j = x := by
    intro x
    constructor
    · intro hx
      rcases hcov x hx with rfl | rfl | rfl | rfl
      · exact ⟨i0, by rw [hc', Function.update_of_ne hi0r, hi0]⟩
      · exact ⟨b1, by rw [hc', Function.update_of_ne hb1r, hb1]⟩
      · exact ⟨c3, by rw [hc', Function.update_of_ne hc3r, hc3]⟩
      · exact ⟨r, by simp [hc']⟩
    · rintro ⟨j, rfl⟩
      by_cases hjr : j = r
      · subst hjr
        simpa [hc'] using n42
      · rw [hc', Function.update_of_ne hjr]
        rcases hall j with h | h | h <;> rw [h]
        exacts [n02, n12, n32]
  refine aws_oneMove axes hm hs ho alg w r true 4 hd (fun j => ?_) ?_ ?_
  · have hj : c' j ≠ 2 := (hP _).2 ⟨j, rfl⟩
    rcases hcov _ hj with hj | hj | hj | hj
    · rcases hIs with hI | hI
      · exact ⟨false, tower5_stay_of alg _ _ hP j 0 hj false _ g0f hI⟩
      · exact ⟨true, tower5_stay_of alg _ _ hP j 0 hj true _ g0t hI⟩
    · rcases hEs with hE | hE
      · exact ⟨false, tower5_stay_of alg _ _ hP j 1 hj false _ g1f hE⟩
      · exact ⟨true, tower5_stay_of alg _ _ hP j 1 hj true _ g1t hE⟩
    · rcases hEs with hE | hE
      · exact ⟨true, tower5_stay_of alg _ _ hP j 3 hj true _ g3t hE⟩
      · exact ⟨false, tower5_stay_of alg _ _ hP j 3 hj false _ g3f hE⟩
    · rcases hIs with hI | hI
      · exact ⟨true, tower5_stay_of alg _ _ hP j 4 hj true _ g4t hI⟩
      · exact ⟨false, tower5_stay_of alg _ _ hP j 4 hj false _ g4f hI⟩
  · intro hg
    exact n01 (by rw [← hr, ← hb1]; exact hg r b1)
  · intro hg
    have hri' := hg r i0
    rw [Function.update_self, Function.update_of_ne hi0r, hi0] at hri'
    exact n04 hri'.symm

/-- **The 5-ring tower start: the pair robots must step away, the robot on 3 stays** ([Navarra2025Oblivious] Theorem III.3). Pair robots only step away. -/
theorem fiveTower_awayStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hEs, hIs⟩ | ⟨hEs, hI1, hI2, hX⟩ | ⟨hEs, hI1, hI2⟩ | ⟨hE1, hE2, hH, hIs⟩ | ⟨hE1, hE2, hIs⟩ |
      ⟨hE1, hE2, hH, hI1, hI2, hX⟩ | ⟨hE1, hE2, hH, hI1, hI2⟩ | ⟨hE1, hE2, hI1, hI2, hX⟩ |
      ⟨hE1, hE2, hI1, hI2⟩ :
      ((alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) ∧ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)) ∨
      ((alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .stay ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay ∧ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)) ∨
      ((alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) ∨
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay ∧ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay ∧ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) ∧ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)) ∨
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd ∧ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd ∧ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)) ∨
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay ∧ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay ∧ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .stay ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay ∧ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)) ∨
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay ∧ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay ∧ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) ∨
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd ∧ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .stay ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay ∧ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)) ∨
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd ∧ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) := by
    generalize alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = a
    generalize alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = b
    generalize alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = c
    generalize alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · exact aws_freeze axes hm hs ho alg w h5 hn h1 hEs hIs
  · exact fiveTower_awayStay_innerAcross axes hm hs ho alg w h5 hn h3 h1 h2 hEs hI1 hI2 hX
  · exact fiveTower_awayStay_innerNear axes hm hs ho alg w h5 hn h3 h1 h2 hEs hI1 hI2
  · exact fiveTower_awayStay_endHole axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2 hH hIs
  · exact fiveTower_awayStay_endAway axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2 hIs
  · exact fiveTower_awayStay_allHoleAcross axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2 hH hI1 hI2 hX
  · exact fiveTower_awayStay_allHoleNear axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2 hH hI1 hI2
  · exact fiveTower_awayStay_allAwayAcross axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2 hI1 hI2 hX
  · exact fiveTower_awayStay_allAwayNear axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2 hI1 hI2

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
