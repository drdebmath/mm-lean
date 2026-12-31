module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.MvsFS3
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSOneSStayIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSOneSStayOut
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSOneSMoveStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSOneSMoveIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSOneSMoveOut
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyStayFwd
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyStayBwd
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyFwd
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyBwd
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start: the robot on 3 moves, a pair robot may stay

Piece of hub task 1375 (`RingRRUC.fiveTower_never`, [Navarra2025Oblivious] Theorem III.3, p.5;
k = 4 repaired by `RingRRFive.no_rule_gathers_five_four`).  Normalised start on the 5-ring: every
robot on `0`, `1` or `3`, at least two robots on `0` (the tower), at least one on `1` and on `3`
(`k ≥ 4`, any team).  No multiplicity detection.  Views (frame `z`, node `p + sign o * z`):
`V1 = {0,1,3}` (a robot of the pair `0, 1` whose partner is at `+1`), `V2 = {0,2,4}` (partner at
`-1`), `V3 = {0,2,3}` (the robot on `3`; symmetric, so the adversary picks the side of a move).
For a robot of the pair, `V1`/`fwd` and `V2`/`bwd` move toward the partner, `V1`/`bwd` and
`V2`/`fwd` move away (to the empty neighbour).
Hard case (unbounded team): a move from `3` gives three consecutive (one robot on `3`) or four
occupied nodes.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Round robin in the order `π`. -/
def mvsSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {π ⟨t % k, Nat.mod_lt t hk⟩}

/-- For axes with `axes.scheduler = .sequential` and `axes.order = .roundRobin`, and any positive team size `k` and permutation `π : Equiv.Perm (Fin k)`, the schedule `mvsSched k hk π` — the singleton schedule activating `π ⟨t % k, _⟩` at round `t` — is allowed by `axes.scheduler.allows axes.order`. -/
theorem mvsSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (mvsSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [mvsSched, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [mvsSched, hj]

/-- **One move, then frozen.**  Robot `r` moves first (orientation `o0`, to `d`); afterwards every
robot has a frame in which it stays.  The round-robin order starts with `r`. -/
theorem mvs_oneMove (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    mvsSched alg.robots hk π, fun t j => if t = 0 then o0 else of j, by simp, ?_, ?_,
    mvsSched_allows axes hs ho _ hk π⟩, ?_⟩
  · intro t j hj
    simp only [mvsSched, Set.mem_singleton_iff] at hj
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
    simp only [mvsSched, Set.mem_singleton_iff] at hj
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

/-! Finite facts on the ring of five nodes. -/

/-- On the 5-ring (`m = 5`), for every orientation `o` and offset `z`, the indicator that `3 + sign o * z` is `0`, `1` or `3` is `1` exactly when `z = 0 ∨ z = 2 ∨ z = 3`, and `0` otherwise. Used in `mvs_to4` to rewrite the view indicator of a robot on `3`. -/
theorem mvs_f_s3 : ∀ m, m = 5 → ∀ (o : Bool) (z : ZMod m),
    (if ((3 : ZMod m) + sign o * z = 0 ∨ (3 : ZMod m) + sign o * z = 1 ∨
      (3 : ZMod m) + sign o * z = 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
  mvsFS3_core

/-- On the 5-ring (`m = 5`), the occupancy indicators for the three consecutive nodes `4, 0, 1` reduce to conditions on `z` alone: at position `0` with orientation `true`, the indicator that `0 + sign true * z` is `4, 0` or `1` is `1` exactly for `z ∈ {-1, 0, 1}`; at `4` with `true`, exactly for `z ∈ {0, 1, 2}`; at `4` with `false`, exactly for `z ∈ {0, -1, -2}`; at `1` with `false`, exactly for `z ∈ {0, 1, 2}`; and at `1` with `true`, exactly for `z ∈ {0, -1, -2}`. Used in `mvs_freezeOne` after a robot moves to `4`. -/
theorem mvs_f_one : ∀ m, m = 5 → (∀ z : ZMod m,
      (if ((0 : ZMod m) + sign true * z = 4 ∨ (0 : ZMod m) + sign true * z = 0 ∨
        (0 : ZMod m) + sign true * z = 1) then 1 else 0 : ℕ) =
        if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((4 : ZMod m) + sign true * z = 4 ∨ (4 : ZMod m) + sign true * z = 0 ∨
        (4 : ZMod m) + sign true * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((4 : ZMod m) + sign false * z = 4 ∨ (4 : ZMod m) + sign false * z = 0 ∨
        (4 : ZMod m) + sign false * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((1 : ZMod m) + sign false * z = 4 ∨ (1 : ZMod m) + sign false * z = 0 ∨
        (1 : ZMod m) + sign false * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((1 : ZMod m) + sign true * z = 4 ∨ (1 : ZMod m) + sign true * z = 0 ∨
        (1 : ZMod m) + sign true * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) := by
  rintro m rfl
  decide

/-- On the 5-ring (`m = 5`), for each occupied position `p ∈ {0, 1, 3, 4}` and the orientation used in `mvs_freezeMany`, the indicator that `p + sign o * z ≠ 2` (the hole) is `0` for exactly one offset `z` — `z = -2` at `0` (orientation `false`) and at `4` (orientation `true`), and `z = -1` at `1` (orientation `false`) and at `3` (orientation `true`) — and `1` otherwise. -/
theorem mvs_f_many : ∀ m, m = 5 → (∀ z : ZMod m,
      (if (0 : ZMod m) + sign false * z ≠ 2 then 1 else 0 : ℕ) = if z = -2 then 0 else 1) ∧
    (∀ z : ZMod m,
      (if (1 : ZMod m) + sign false * z ≠ 2 then 1 else 0 : ℕ) = if z = -1 then 0 else 1) ∧
    (∀ z : ZMod m,
      (if (3 : ZMod m) + sign true * z ≠ 2 then 1 else 0 : ℕ) = if z = -1 then 0 else 1) ∧
    (∀ z : ZMod m,
      (if (4 : ZMod m) + sign true * z ≠ 2 then 1 else 0 : ℕ) = if z = -2 then 0 else 1) := by
  rintro m rfl
  decide

/-- On the 5-ring (`m = 5`), the literals `0, 1, 3, 4` are pairwise distinct in the stated pairs, none of `0, 1, 3, 4` equals `2`, and every `x : ZMod m` with `x ≠ 2` is one of `0, 1, 3, 4`. Used in `mvs_freezeOne` and `mvs_freezeMany`. -/
theorem mvs_f_ne : ∀ m, m = 5 → (0 : ZMod m) ≠ 3 ∧ (1 : ZMod m) ≠ 3 ∧ (0 : ZMod m) ≠ 1 ∧
    (4 : ZMod m) ≠ 0 ∧ (4 : ZMod m) ≠ 2 ∧ (0 : ZMod m) ≠ 2 ∧ (1 : ZMod m) ≠ 2 ∧
    (3 : ZMod m) ≠ 2 ∧ ∀ x : ZMod m, x ≠ 2 → x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 := by
  rintro m rfl
  decide

/-- The robot on `3` can be sent to `4`. -/
theorem mvs_to4 (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧
      (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (r : Fin alg.robots) (hr : w.start alg.robots r = 3) :
    ∃ o0, dest .none alg (w.start alg.robots) o0 r = 4 := by
  classical
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨b1, hb1⟩, -⟩ := hn
  have hP : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, w.start alg.robots j = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨i0, hi0⟩, ⟨b1, hb1⟩, ⟨r, hr⟩]
    · rintro ⟨j, rfl⟩
      exact hall j
  have hv : ∀ o, view .none (w.start alg.robots) (w.start alg.robots r) o =
      fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
    intro o
    rw [tower5_view_indicator _ _ hP, hr]
    funext z
    exact mvs_f_s3 w.n h5 o z
  cases hmv : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
  | stay => exact absurd hmv h3
  | fwd =>
    refine ⟨true, ?_⟩
    simp only [dest]
    rw [hv, hmv, hr]
    simp only [Move.delta, sign]
    norm_num
  | bwd =>
    refine ⟨false, ?_⟩
    simp only [dest]
    rw [hv, hmv, hr]
    simp only [Move.delta, sign]
    norm_num

/-- **One robot on `3`, the centre view and an end view stay**: after the robot on `3` moves to
`4`, the three consecutive nodes `4, 0, 1` are frozen. -/
theorem mvs_freezeOne (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧
      (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hc1 : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hSc : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hEs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨r, hr⟩ := hn.2.2.2
  obtain ⟨o0, hd⟩ := mvs_to4 alg w h5 hn h3 r hr
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨b1, hb1⟩, -⟩ := hn
  obtain ⟨n03, n13, n01, n40, -, -, -, -, -⟩ := mvs_f_ne w.n h5
  obtain ⟨fS, f4t, f4f, f1f, f1t⟩ := mvs_f_one w.n h5
  have hi0r : i0 ≠ r := fun h => n03 (by rw [← hi0, ← hr, h])
  have hb1r : b1 ≠ r := fun h => n13 (by rw [← hb1, ← hr, h])
  have hP : ∀ x, (x = 4 ∨ x = 0 ∨ x = 1) ↔ ∃ j, Function.update (w.start alg.robots) r 4 j = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨r, by simp⟩
      · exact ⟨i0, by rw [Function.update_of_ne hi0r, hi0]⟩
      · exact ⟨b1, by rw [Function.update_of_ne hb1r, hb1]⟩
    · rintro ⟨j, rfl⟩
      by_cases hjr : j = r
      · subst hjr
        simp
      · rw [Function.update_of_ne hjr]
        rcases hall j with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (hc1 j r h hr) hjr
  refine mvs_oneMove axes hm hs ho alg w r o0 4 hd (fun j => ?_) ?_ ?_
  · have hj : Function.update (w.start alg.robots) r 4 j = 4 ∨ Function.update (w.start alg.robots) r 4 j = 0 ∨
        Function.update (w.start alg.robots) r 4 j = 1 := (hP _).2 ⟨j, rfl⟩
    rcases hj with hj | hj | hj
    · rcases hEs with hE | hE
      · exact ⟨true, tower5_stay_of alg _ _ hP j 4 hj true _ f4t hE⟩
      · exact ⟨false, tower5_stay_of alg _ _ hP j 4 hj false _ f4f hE⟩
    · exact ⟨true, tower5_stay_of alg _ _ hP j 0 hj true _ fS hSc⟩
    · rcases hEs with hE | hE
      · exact ⟨false, tower5_stay_of alg _ _ hP j 1 hj false _ f1f hE⟩
      · exact ⟨true, tower5_stay_of alg _ _ hP j 1 hj true _ f1t hE⟩
  · intro hg
    exact n01 ((hi0.symm.trans (hg i0 b1)).trans hb1)
  · intro hg
    have h1 := hg r i0
    rw [Function.update_self, Function.update_of_ne hi0r, hi0] at h1
    exact n40 h1

/-- **Two or more robots on `3`, both four-node views stay**: after one robot of `3` moves to `4`,
the four occupied nodes (hole `2`) are frozen. -/
theorem mvs_freezeMany (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧
      (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (hF2 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨r, r', hrr', hr, hr'⟩ := hc2
  obtain ⟨o0, hd⟩ := mvs_to4 alg w h5 hn h3 r hr
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨b1, hb1⟩, -⟩ := hn
  obtain ⟨n03, n13, n01, n40, n42, n02, n12, n32, hcase⟩ := mvs_f_ne w.n h5
  obtain ⟨f0, f1, f3, f4⟩ := mvs_f_many w.n h5
  have hi0r : i0 ≠ r := fun h => n03 (by rw [← hi0, ← hr, h])
  have hb1r : b1 ≠ r := fun h => n13 (by rw [← hb1, ← hr, h])
  have hP : ∀ x, (x ≠ 2) ↔ ∃ j, Function.update (w.start alg.robots) r 4 j = x := by
    intro x
    constructor
    · intro hx
      rcases hcase x hx with rfl | rfl | rfl | rfl
      · exact ⟨i0, by rw [Function.update_of_ne hi0r, hi0]⟩
      · exact ⟨b1, by rw [Function.update_of_ne hb1r, hb1]⟩
      · exact ⟨r', by rw [Function.update_of_ne (Ne.symm hrr'), hr']⟩
      · exact ⟨r, by simp⟩
    · rintro ⟨j, rfl⟩
      by_cases hjr : j = r
      · subst hjr
        simpa using n42
      · rw [Function.update_of_ne hjr]
        rcases hall j with h | h | h <;> rw [h]
        exacts [n02, n12, n32]
  refine mvs_oneMove axes hm hs ho alg w r o0 4 hd (fun j => ?_) ?_ ?_
  · have hj : Function.update (w.start alg.robots) r 4 j ≠ 2 := (hP _).2 ⟨j, rfl⟩
    rcases hcase _ hj with hj | hj | hj | hj
    · exact ⟨false, tower5_stay_of alg _ _ hP j 0 hj false _ f0 hF2⟩
    · exact ⟨false, tower5_stay_of alg _ _ hP j 1 hj false _ f1 hF1⟩
    · exact ⟨true, tower5_stay_of alg _ _ hP j 3 hj true _ f3 hF1⟩
    · exact ⟨true, tower5_stay_of alg _ _ hP j 4 hj true _ f4 hF2⟩
  · intro hg
    exact n01 ((hi0.symm.trans (hg i0 b1)).trans hb1)
  · intro hg
    have h1 := hg r i0
    rw [Function.update_self, Function.update_of_ne hi0r, hi0] at h1
    exact n40 h1


/-!
## Status and proof plan (hub task 1402)

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, rule case `V3` moves, a pair robot may stay | `fiveTower_moveS` | PROVED (via the nine case pieces below, all proved) |
| one robot on `3`, `S` and an end view stay (frozen after one move) | `mvs_freezeOne` | PROVED |
| two or more on `3`, `F1` and `F2` stay (frozen after one move) | `mvs_freezeMany` | PROVED |
| one on `3`, `S` stays, ends never stay, inward possible | `fiveTowerMoveS_oneSStayIn` | PROVED (hub 1425) |
| one on `3`, `S` stays, ends only outward | `fiveTowerMoveS_oneSStayOut` | PROVED (hub 1426) |
| one on `3`, `S` moves, an end may stay | `fiveTowerMoveS_oneSMoveStay` | PROVED (hub 1427) |
| one on `3`, `S` moves, ends never stay, inward possible | `fiveTowerMoveS_oneSMoveIn` | PROVED (hub 1428) |
| one on `3`, `S` moves, ends only outward | `fiveTowerMoveS_oneSMoveOut` | PROVED (hub 1429) |
| two or more on `3`, `F1` stays, `F2` forward | `fiveTowerMoveS_manyStayFwd` | PROVED (hub 1430) |
| two or more on `3`, `F1` stays, `F2` backward | `fiveTowerMoveS_manyStayBwd` | PROVED (hub 1431) |
| two or more on `3`, `F1` forward | `fiveTowerMoveS_manyFwd` | PROVED (hub 1432) |
| two or more on `3`, `F1` backward | `fiveTowerMoveS_manyBwd` | PROVED (hub 1433) |

Views after the first move of a robot of `3` to `4`: one robot on `3` gives three consecutive
nodes `4, 0, 1` (centre view `S = {-1,0,1}`, end views `E = {0,1,2}`, `E' = {0,-1,-2}`); two or
more give four nodes with hole `2` (hole behind the robot at distance one, `F1`, or two, `F2`).
The frozen cases use `mvs_oneMove`: the round-robin order starts with the moving robot, after
which every robot has a frame whose view is a `stay` view.  The case split is exhaustive
(`fiveTower_moveS`) and holds for every team size; the source proves only `k = 5` by a sketch.
-/

/-- **The 5-ring tower start: the robot on 3 moves, a pair robot may stay** ([Navarra2025Oblivious] Theorem III.3). The robot on `3` moves. -/
theorem fiveTower_moveS (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3
  · cases hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) with
    | stay =>
      cases hF2 : alg.move w.n (fun z => if z = -2 then 0 else 1) with
      | stay => exact mvs_freezeMany axes hm hs ho alg w h5 hn h3 hc2 hF1 hF2
      | fwd => exact fiveTowerMoveS_manyStayFwd axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hF2
      | bwd => exact fiveTowerMoveS_manyStayBwd axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hF2
    | fwd => exact fiveTowerMoveS_manyFwd axes hm hs ho alg w h5 hn h3 hS hc2 hF1
    | bwd => exact fiveTowerMoveS_manyBwd axes hm hs ho alg w h5 hn h3 hS hc2 hF1
  have hc1 : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j := by
    intro i j hi hj
    by_contra hij
    exact hc2 ⟨i, j, hij, hi, hj⟩
  have hout : ∀ (a b : Move), ¬ (a = .stay ∨ b = .stay) → ¬ (a = .fwd ∨ b = .bwd) →
      a = .bwd ∧ b = .fwd := by
    intro a b
    cases a <;> cases b <;> decide
  by_cases hEs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay
  · by_cases hSc : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay
    · exact mvs_freezeOne axes hm hs ho alg w h5 hn h3 hc1 hSc hEs
    · exact fiveTowerMoveS_oneSMoveStay axes hm hs ho alg w h5 hn h3 hS hc1 hSc hEs
  have hE : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .stay :=
    fun h => hEs (Or.inl h)
  have hE' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .stay :=
    fun h => hEs (Or.inr h)
  by_cases hIn : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd
  · by_cases hSc : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay
    · exact fiveTowerMoveS_oneSStayIn axes hm hs ho alg w h5 hn h3 hS hc1 hSc hE hE' hIn
    · exact fiveTowerMoveS_oneSMoveIn axes hm hs ho alg w h5 hn h3 hS hc1 hSc hE hE' hIn
  obtain ⟨hEo, hE'o⟩ := hout _ _ hEs hIn
  by_cases hSc : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay
  · exact fiveTowerMoveS_oneSStayOut axes hm hs ho alg w h5 hn h3 hS hc1 hSc hEo hE'o
  · exact fiveTowerMoveS_oneSMoveOut axes hm hs ho alg w h5 hn h3 hS hc1 hSc hEo hE'o

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
