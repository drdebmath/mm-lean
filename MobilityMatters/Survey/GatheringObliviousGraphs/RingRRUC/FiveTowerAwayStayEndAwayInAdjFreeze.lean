module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, EndAway: InAdjFreeze

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_awayStay_endAway_InAdjFreeze` → PROVED (CONDITIONAL: InAdjFreeze move profile, V3 stays).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- On the 5-ring, for a position `p` and orientation `o`, the offsets `z` whose viewed node `p + sign o * z` is `p` itself or one step forward in orientation `o` are exactly `z = 0` or `z = 1`. With the opposite orientation `!o`, the offsets whose viewed node is `p` itself or the node `p + sign o * 1` (still measured in orientation `o`) are exactly `z = 0` or `z = 4`. This converts the two-neighbour view indicators used in `aftFreeze_step` into the stated offset conditions. -/
private theorem aftFreeze_frames {n : ℕ} (h5 : n = 5)
    (p : ZMod n) (o : Bool) (z : ZMod n) :
    ((p + sign o * z = p ∨ p + sign o * z = p + sign o * 1) ↔
      z = 0 ∨ z = 1) ∧
    ((p + sign (!o) * z = p ∨ p + sign (!o) * z = p + sign o * 1) ↔
      z = 0 ∨ z = 4) := by
  subst n
  revert p o z
  decide

/-- Given a program `alg` on a 5-ring, `hadj` says `alg` stays on at least one of the two two-node indicator views supported on `{0, 1}` or on `{0, 4}`. For a not-yet-gathered configuration `c` and robot `j`, some orientation `o` leaves the configuration not gathered after moving `j` by `dest .none alg c o j`. The choice of orientation is made so that a move which would gather `c` is avoided, using the staying hypothesis on the relevant two-node view. -/
private theorem aftFreeze_step (alg : RingProgram) {n : ℕ} (h5 : n = 5)
    (hadj : (alg.move n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 4 then 1 else 0) = .stay))
    (c : Fin alg.robots → ZMod n) (j : Fin alg.robots) (hc : ¬ Gathered c) :
    ∃ o, ¬ Gathered (Function.update c j (dest .none alg c o j)) := by
  classical
  let p := c j
  let d := dest .none alg c true j
  by_cases hg : Gathered (Function.update c j d)
  · obtain ⟨l, hl⟩ : ∃ l, c l ≠ c j := by
      by_contra h
      have hall (i : Fin alg.robots) : c i = c j := by
        by_contra hi
        exact h ⟨i, hi⟩
      exact hc (fun a b => (hall a).trans (hall b).symm)
    have hlj : l ≠ j := fun h => hl (congrArg c h)
    have hother (i : Fin alg.robots) (hi : i ≠ j) : c i = d := by
      simpa only [Function.update_of_ne hi, Function.update_self] using hg i j
    have hdl : c l = d := hother l hlj
    have hdp : d ≠ p := fun he => hl (hdl.trans he)
    have hd : ∃ o : Bool, d = p + sign o * 1 := by
      cases hm : alg.move n (view .none c (c j) true) with
      | stay =>
        exact False.elim (hdp (by simp [d, p, dest, hm, Move.delta, sign]))
      | fwd =>
        exact ⟨true, by simp [d, p, dest, hm, Move.delta, sign]⟩
      | bwd =>
        exact ⟨false, by simp [d, p, dest, hm, Move.delta, sign]⟩
    obtain ⟨o, hdo⟩ := hd
    have hP (x : ZMod n) : (x = p ∨ x = d) ↔ ∃ i, c i = x := by
      constructor
      · rintro (rfl | rfl)
        · exact ⟨j, rfl⟩
        · exact ⟨l, hdl⟩
      · rintro ⟨i, hi⟩
        by_cases hij : i = j
        · exact Or.inl (hi.symm.trans (congrArg c hij))
        · exact Or.inr (hi.symm.trans (hother i hij))
    have hview (s : Bool) :
        view .none c p s = fun z =>
          if p + sign s * z = p ∨ p + sign s * z = d then 1 else 0 :=
      tower5_view_indicator c _ hP p s
    have hstay (s : Bool) (v : ZMod n → ℕ) (hv : view .none c p s = v)
        (hm : alg.move n v = .stay) :
        ¬ Gathered (Function.update c j (dest .none alg c s j)) := by
      have hv' : view .none c (c j) s = v := hv
      have he : dest .none alg c s j = c j := by
        simp [dest, hv', hm, Move.delta]
      intro h
      exact hl (by
        simpa only [Function.update_of_ne hlj, Function.update_self, he] using h l j)
    rcases hadj with hplus | hminus
    · refine ⟨o, hstay o _ ?_ hplus⟩
      rw [hview]
      funext z
      simp only [hdo, (aftFreeze_frames h5 p o z).1]
    · refine ⟨!o, hstay (!o) _ ?_ hminus⟩
      rw [hview]
      funext z
      simp only [hdo, (aftFreeze_frames h5 p o z).2]
  · exact ⟨true, hg⟩

/-- The active robot at time `t` in a team of `k` robots: `t % k`, as an element of `Fin k`. The hypothesis `hk : 0 < k` makes the remainder a valid index. -/
def aftFreeze_robot {k : ℕ} (hk : 0 < k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt t hk⟩

/-- For axes with a sequential scheduler and round-robin order, the singleton schedule that activates `aftFreeze_robot hk t` at each time `t` is allowed by `axes.scheduler`. In other words, the cyclic `t % k` activation pattern is a valid sequential round-robin schedule. -/
private theorem aftFreeze_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) {k : ℕ} (hk : 0 < k) :
    axes.scheduler.allows axes.order (fun t => {aftFreeze_robot hk t}) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, Equiv.refl _, fun t j htj => ?_⟩
  · intro a t
    refine ⟨k * t + a.val, ?_, ?_⟩
    · have hk1 : 1 ≤ k := hk
      have ht : t ≤ k * t := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right t hk1
      omega
    · have hmul : (k * t) % k = 0 := by simp
      have hmod : (k * t + a.val) % k = a.val := by
        rw [Nat.add_mod, hmul, zero_add, Nat.mod_eq_of_lt a.isLt,
          Nat.mod_eq_of_lt a.isLt]
      exact Set.mem_singleton_iff.mpr (Fin.ext hmod.symm)
  · have hj : aftFreeze_robot hk t = j := Fin.ext htj
    simp only [hj, Equiv.refl_apply]

/-- On a 5-ring with no multiplicity detection, a sequential round-robin scheduler, and a start configuration in which every robot starts at `0`, `1` or `3`, at least two distinct robots start at `0`, and at least one robot starts at each of `1` and `3`, the stated move profile of `alg` on the listed indicator views yields an execution that never gathers. The hypotheses `h3`, `h1`, `h2`, `hE1`, `hE2`, `hIs`, `hceIn` and `hadjStay` fix the moves (or a stay disjunction) on the corresponding views, and `hadjStay` in particular supplies the staying case used by `aftFreeze_step` at each step. -/
theorem fiveTower_awayStay_endAway_InAdjFreeze
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceIn : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd))
    (hadjStay : (alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 4 then 1 else 0) = .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨_, ⟨r, _, _, hr, _⟩, ⟨b, hb⟩, _⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have h01 : (0 : ZMod w.n) ≠ 1 := by
    rw [h5]
    decide
  let activeRobot := aftFreeze_robot hk
  let orient (c : Fin alg.robots → ZMod w.n) (j : Fin alg.robots) : Bool :=
    if h : ¬ Gathered c then Classical.choose (aftFreeze_step alg h5 hadjStay c j h)
    else true
  have horient (c : Fin alg.robots → ZMod w.n) (j : Fin alg.robots)
      (hc : ¬ Gathered c) :
      ¬ Gathered (Function.update c j (dest .none alg c (orient c j) j)) := by
    simpa only [orient, dif_pos hc] using
      Classical.choose_spec (aftFreeze_step alg h5 hadjStay c j hc)
  let pos : ℕ → Fin alg.robots → ZMod w.n :=
    Nat.rec (w.start alg.robots) fun t c =>
      Function.update c (activeRobot t)
        (dest .none alg c (orient c (activeRobot t)) (activeRobot t))
  have hpos (t : ℕ) : pos (t + 1) =
      Function.update (pos t) (activeRobot t)
        (dest .none alg (pos t) (orient (pos t) (activeRobot t)) (activeRobot t)) := rfl
  have hng (t : ℕ) : ¬ Gathered (pos t) := by
    induction t with
    | zero =>
      intro hg
      exact h01 (hr.symm.trans ((hg r b).trans hb))
    | succ t ih =>
      rw [hpos]
      exact horient (pos t) (activeRobot t) ih
  refine ⟨⟨pos, fun t => {activeRobot t}, fun t j => orient (pos t) j, rfl, ?_, ?_,
    aftFreeze_allows axes hs ho hk⟩, not_gathers_of_forall hng⟩
  · intro t j hj
    have he : j = activeRobot t := Set.mem_singleton_iff.mp hj
    subst j
    rw [hm, hpos, Function.update_self]
  · intro t j hj
    have hne : j ≠ activeRobot t := fun he => hj (Set.mem_singleton_iff.mpr he)
    rw [hpos, Function.update_of_ne hne]

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
