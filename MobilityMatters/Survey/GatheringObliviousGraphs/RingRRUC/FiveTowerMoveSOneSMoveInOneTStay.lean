module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.MvsFS3
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OtsFPairCommon

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case OneSMoveInOneTStay

Piece of hub task 1428 (`RingRRUC.fiveTowerMoveS_oneSMoveIn`, [Navarra2025Oblivious] Theorem III.3,
p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`,
at least one on `1` and exactly one on `3`; no multiplicity detection, sequential round robin (ONE
cyclic order for the whole run; orientation free per activation).  Views (frame `z`, node
`p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots; one of them stays, `hS`), `V3 = {0,2,3}`
(the robot on `3`, moves), centre `S = {-1,0,1}` (moves), ends `E = {0,1,2}`, `E' = {0,-1,-2}` (never
stay, can be sent inward), two adjacent `T = {0,1}`, `T' = {0,-1}`.

Case: exactly one robot on `1`, and the two-adjacent view `T = {{0,1}}` or `T' = {{0,-1}}` answers stay.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Round robin in the order `π`. -/
def otsSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {π ⟨t % k, Nat.mod_lt t hk⟩}

/-- The round-robin schedule `otsSched k hk π` is allowed by `axes` when `hs : axes.scheduler = .sequential` and `ho : axes.order = .roundRobin`. Here `k` is positive, `hk : 0 < k`, and `π : Equiv.Perm (Fin k)` is the cyclic order: at round `t` the schedule activates the singleton `{π ⟨t % k, Nat.mod_lt t hk⟩}`. -/
theorem otsSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (otsSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [otsSched, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [otsSched, hj]

/-- **Two moves, then frozen.**  Robot `r` moves first (orientation `o0`, to `d`), then robot `a`
(orientation `o1`, to `d'`); afterwards every robot has a frame in which it stays.  The
round-robin order starts with `r, a`. -/
theorem ots_twoMoves (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (r a : Fin alg.robots) (hra : r ≠ a)
    (o0 o1 : Bool) (d d' : ZMod w.n)
    (hd : dest .none alg (w.start alg.robots) o0 r = d)
    (hd' : dest .none alg (Function.update (w.start alg.robots) r d) o1 a = d')
    (hfix : ∀ j, ∃ o, dest .none alg
      (Function.update (Function.update (w.start alg.robots) r d) a d') o j =
      Function.update (Function.update (w.start alg.robots) r d) a d' j)
    (hng0 : ¬ Gathered (w.start alg.robots))
    (hng1 : ¬ Gathered (Function.update (w.start alg.robots) r d))
    (hng2 : ¬ Gathered (Function.update (Function.update (w.start alg.robots) r d) a d')) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hk2 : 1 < alg.robots := by
    rcases Nat.lt_or_ge 1 alg.robots with h | h
    · exact h
    · exfalso
      apply hra
      apply Fin.ext
      have := r.isLt
      have := a.isLt
      omega
  choose of hof using hfix
  let σ : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk⟩ r
  let x : Fin alg.robots := σ.symm a
  have hx0 : x ≠ ⟨0, hk⟩ := by
    intro h
    apply hra
    have : σ x = σ ⟨0, hk⟩ := by rw [h]
    simp only [x, Equiv.apply_symm_apply] at this
    rw [this]
    simp [σ]
  have h01 : (⟨0, hk⟩ : Fin alg.robots) ≠ ⟨1, hk2⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  let π : Equiv.Perm (Fin alg.robots) := (Equiv.swap ⟨1, hk2⟩ x).trans σ
  have hπ0 : π ⟨0 % alg.robots, Nat.mod_lt 0 hk⟩ = r := by
    have e0 : (⟨0 % alg.robots, Nat.mod_lt 0 hk⟩ : Fin alg.robots) = ⟨0, hk⟩ := by
      simp
    rw [e0]
    simp only [π, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hx0)]
    simp [σ]
  have hπ1 : π ⟨1 % alg.robots, Nat.mod_lt 1 hk⟩ = a := by
    have e1 : (⟨1 % alg.robots, Nat.mod_lt 1 hk⟩ : Fin alg.robots) = ⟨1, hk2⟩ := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt hk2]
    rw [e1]
    simp only [π, Equiv.trans_apply, Equiv.swap_apply_left]
    simp [x]
  refine ⟨⟨fun t => if t = 0 then w.start alg.robots else if t = 1 then
      Function.update (w.start alg.robots) r d else
      Function.update (Function.update (w.start alg.robots) r d) a d',
    otsSched alg.robots hk π, fun t j => if t = 0 then o0 else if t = 1 then o1 else of j,
    by simp, ?_, ?_, otsSched_allows axes hs ho _ hk π⟩, ?_⟩
  · intro t j hj
    simp only [otsSched, Set.mem_singleton_iff] at hj
    rw [hm]
    rcases Nat.lt_or_ge t 2 with ht | ht
    · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · have hjr : j = r := hj.trans hπ0
        subst hjr
        simp [hd]
      · have hja : j = a := hj.trans hπ1
        subst hja
        simp [hd']
    · have h1 : t + 1 ≠ 0 := by omega
      have h1' : t + 1 ≠ 1 := by omega
      have h2 : t ≠ 0 := by omega
      have h2' : t ≠ 1 := by omega
      simp only [h1, h1', h2, h2', ↓reduceIte]
      exact (hof j).symm
  · intro t j hj
    simp only [otsSched, Set.mem_singleton_iff] at hj
    rcases Nat.lt_or_ge t 2 with ht | ht
    · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · have hjr : j ≠ r := fun h => hj (h.trans hπ0.symm)
        simp [Function.update_of_ne hjr]
      · have hja : j ≠ a := fun h => hj (h.trans hπ1.symm)
        simp [Function.update_of_ne hja]
    · have h1 : t + 1 ≠ 0 := by omega
      have h1' : t + 1 ≠ 1 := by omega
      have h2 : t ≠ 0 := by omega
      have h2' : t ≠ 1 := by omega
      simp only [h1, h1', h2, h2', ↓reduceIte]
  · apply not_gathers_of_forall
    intro t
    by_cases ht : t = 0
    · simp only [ht, ↓reduceIte]
      exact hng0
    · by_cases ht1 : t = 1
      · simp only [ht1, one_ne_zero, ↓reduceIte]
        exact hng1
      · simp only [ht, ht1, ↓reduceIte]
        exact hng2

/-! Finite facts on the ring of five nodes. -/

/-- On the ring with `m = 5`, the view of a robot at node `3` is independent of the orientation `o : Bool`. For every frame `z : ZMod m`, the indicator that `3 + sign o * z` lies in `{0, 1, 3}` equals the indicator that `z = 0 ∨ z = 2 ∨ z = 3`. -/
theorem ots_f_s3 : ∀ m, m = 5 → ∀ (o : Bool) (z : ZMod m),
    (if ((3 : ZMod m) + sign o * z = 0 ∨ (3 : ZMod m) + sign o * z = 1 ∨
      (3 : ZMod m) + sign o * z = 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
  mvsFS3_core

/-- On the ring with `m = 5`, the end view from node `1` depends on the orientation. For `sign false`, the indicator that `1 + sign false * z` lies in `{4, 0, 1}` equals the indicator that `z = 0 ∨ z = 1 ∨ z = 2`; for `sign true`, the indicator that `1 + sign true * z` lies in `{4, 0, 1}` equals the indicator that `z = 0 ∨ z = -1 ∨ z = -2`. -/
theorem ots_f_end : ∀ m, m = 5 →
    (∀ z : ZMod m,
      (if ((1 : ZMod m) + sign false * z = 4 ∨ (1 : ZMod m) + sign false * z = 0 ∨
        (1 : ZMod m) + sign false * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((1 : ZMod m) + sign true * z = 4 ∨ (1 : ZMod m) + sign true * z = 0 ∨
        (1 : ZMod m) + sign true * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) :=
  otsFPairCommon_end

/-- On the ring with `m = 5`, the pair view from node `0` or `4` depends on the orientation. For node `0`, the indicator that `0 + sign false * z` lies in `{4, 0}` equals the indicator that `z = 0 ∨ z = 1`, and the same indicator with `sign true` equals the indicator that `z = 0 ∨ z = -1`. For node `4`, the indicator that `4 + sign true * z` lies in `{4, 0}` equals the indicator that `z = 0 ∨ z = 1`, and the same indicator with `sign false` equals the indicator that `z = 0 ∨ z = -1`. -/
theorem ots_f_pair : ∀ m, m = 5 →
    (∀ z : ZMod m,
      (if ((0 : ZMod m) + sign false * z = 4 ∨ (0 : ZMod m) + sign false * z = 0) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((0 : ZMod m) + sign true * z = 4 ∨ (0 : ZMod m) + sign true * z = 0) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((4 : ZMod m) + sign true * z = 4 ∨ (4 : ZMod m) + sign true * z = 0) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((4 : ZMod m) + sign false * z = 4 ∨ (4 : ZMod m) + sign false * z = 0) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 then 1 else 0) :=
  otsFPairCommon_pair

/-- On the ring with `m = 5`, the nodes `0`, `1`, `3` and `4` are pairwise distinct as elements of `ZMod m`: `(0 : ZMod m) ≠ 3`, `(1 : ZMod m) ≠ 3`, `(0 : ZMod m) ≠ 1`, `(4 : ZMod m) ≠ 0`, `(4 : ZMod m) ≠ 1`, and `(4 : ZMod m) ≠ 3`. -/
theorem ots_f_ne : ∀ m, m = 5 → (0 : ZMod m) ≠ 3 ∧ (1 : ZMod m) ≠ 3 ∧ (0 : ZMod m) ≠ 1 ∧
    (4 : ZMod m) ≠ 0 ∧ (4 : ZMod m) ≠ 1 ∧ (4 : ZMod m) ≠ 3 := by
  rintro m rfl
  decide

/-- **The 5-ring tower start, case OneSMoveInOneTStay** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_oneSMoveIn_oneTStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc1 : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hSm : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hE : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .stay) (hE' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hIn : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd)
    (hb1 : ∀ i j, w.start alg.robots i = 1 → w.start alg.robots j = 1 → i = j)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  -- the pair, centre and end hypotheses are not needed in this case
  have _unused := And.intro hS (And.intro hSm (And.intro hE hE'))
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨a, ha⟩, ⟨r, hr⟩⟩ := hn
  obtain ⟨n03, n13, n01, n40, n41, n43⟩ := ots_f_ne w.n h5
  obtain ⟨fE, fE'⟩ := ots_f_end w.n h5
  obtain ⟨f0f, f0t, f4t, f4f⟩ := ots_f_pair w.n h5
  have hi0r : i0 ≠ r := fun h => n03 (by rw [← hi0, ← hr, h])
  have har : a ≠ r := fun h => n13 (by rw [← ha, ← hr, h])
  have hra : r ≠ a := Ne.symm har
  -- the robot on `3` goes to `4`
  have hP0 : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, w.start alg.robots j = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨i0, hi0⟩, ⟨a, ha⟩, ⟨r, hr⟩]
    · rintro ⟨j, rfl⟩
      exact hall j
  have hd : ∃ o0, dest .none alg (w.start alg.robots) o0 r = 4 := by
    cases hmv : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
    | stay => exact absurd hmv h3
    | fwd =>
      refine ⟨true, ?_⟩
      rw [tower5_dest_of alg _ _ hP0 r 3 hr true _ (ots_f_s3 w.n h5 true) _ hmv]
      norm_num [Move.delta, sign]
    | bwd =>
      refine ⟨false, ?_⟩
      rw [tower5_dest_of alg _ _ hP0 r 3 hr false _ (ots_f_s3 w.n h5 false) _ hmv]
      norm_num [Move.delta, sign]
  obtain ⟨o0, hd⟩ := hd
  -- the robot on `1`, now an end of `4, 0, 1`, goes inward to `0`
  have hP1 : ∀ x, (x = 4 ∨ x = 0 ∨ x = 1) ↔
      ∃ j, Function.update (w.start alg.robots) r 4 j = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨r, by simp⟩
      · exact ⟨i0, by rw [Function.update_of_ne hi0r, hi0]⟩
      · exact ⟨a, by rw [Function.update_of_ne har, ha]⟩
    · rintro ⟨j, rfl⟩
      by_cases hjr : j = r
      · subst hjr
        simp
      · rw [Function.update_of_ne hjr]
        rcases hall j with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (hc1 j r h hr) hjr
  have hc1a : Function.update (w.start alg.robots) r 4 a = 1 := by
    rw [Function.update_of_ne har, ha]
  have hd' : ∃ o1, dest .none alg (Function.update (w.start alg.robots) r 4) o1 a = 0 := by
    rcases hIn with hmv | hmv
    · refine ⟨false, ?_⟩
      rw [tower5_dest_of alg _ _ hP1 a 1 hc1a false _ fE _ hmv]
      norm_num [Move.delta, sign]
    · refine ⟨true, ?_⟩
      rw [tower5_dest_of alg _ _ hP1 a 1 hc1a true _ fE' _ hmv]
      norm_num [Move.delta, sign]
  obtain ⟨o1, hd'⟩ := hd'
  -- the two adjacent nodes `4, 0`: every robot has a frame in which it stays
  have hc2r : Function.update (Function.update (w.start alg.robots) r 4) a 0 r = 4 := by
    rw [Function.update_of_ne hra]
    simp
  have hc2a : Function.update (Function.update (w.start alg.robots) r 4) a 0 a = 0 := by
    simp
  have hP2 : ∀ x, (x = 4 ∨ x = 0) ↔
      ∃ j, Function.update (Function.update (w.start alg.robots) r 4) a 0 j = x := by
    intro x
    constructor
    · rintro (rfl | rfl)
      · exact ⟨r, hc2r⟩
      · exact ⟨a, hc2a⟩
    · rintro ⟨j, rfl⟩
      by_cases hja : j = a
      · subst hja
        exact Or.inr hc2a
      · rw [Function.update_of_ne hja]
        by_cases hjr : j = r
        · subst hjr
          simp
        · rw [Function.update_of_ne hjr]
          rcases hall j with h | h | h
          · exact Or.inr h
          · exact absurd (hb1 j a h ha) hja
          · exact absurd (hc1 j r h hr) hjr
  refine ots_twoMoves axes hm hs ho alg w r a hra o0 o1 4 0 hd hd' (fun j => ?_) ?_ ?_ ?_
  · have hj : Function.update (Function.update (w.start alg.robots) r 4) a 0 j = 4 ∨
        Function.update (Function.update (w.start alg.robots) r 4) a 0 j = 0 := (hP2 _).2 ⟨j, rfl⟩
    rcases hj with hj | hj
    · rcases hT with hT | hT
      · exact ⟨true, tower5_stay_of alg _ _ hP2 j 4 hj true _ f4t hT⟩
      · exact ⟨false, tower5_stay_of alg _ _ hP2 j 4 hj false _ f4f hT⟩
    · rcases hT with hT | hT
      · exact ⟨false, tower5_stay_of alg _ _ hP2 j 0 hj false _ f0f hT⟩
      · exact ⟨true, tower5_stay_of alg _ _ hP2 j 0 hj true _ f0t hT⟩
  · intro hg
    exact n01 ((hi0.symm.trans (hg i0 a)).trans ha)
  · intro hg
    have h1 := hg r i0
    rw [Function.update_self, Function.update_of_ne hi0r, hi0] at h1
    exact n40 h1
  · intro hg
    have h1 := hg r a
    rw [hc2r, hc2a] at h1
    exact n40 h1

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
