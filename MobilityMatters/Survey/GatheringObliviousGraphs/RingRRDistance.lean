module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.RingRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.RingRrDistinct
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.RingRrDistinct
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.RingRr

@[expose] public section

/-!
# Gathering on rings under round robin: the distance argument (12 Nov 2026)

`obligation_lb_Navarra2025Oblivious_ring_rr_1` and `…_ring_rr_distinct_1`: `Ω(n)` epochs on the
class of [Navarra2025Oblivious] Theorem V.1 (`NeedsOmegaTimeT M size instances`).

The instances: two robots at distance `⌊n/2⌋` on the ring of `n ≥ 6` nodes (robot `0` on node
`0`, robot `1` on node `⌊n/2⌋`): a start of both classes (`two_in_class`,
`two_in_class_distinct`).  Under round robin one robot moves per round, by at most one edge;
lifting the positions to `ℤ` (`lift`), the two robots are on different nodes in every round
before `⌊n/2⌋` (`apart`).  So in the execution with the order `0, 1` and any orientations, the
first round from which the robots are gathered is at least `⌊n/2⌋` (`gatherRound_ge`), which
holds `⌊n/4⌋` complete epochs (`epochs_ge`); the time of the rule is at least that
(`time_ge`), for **every** rule: `n ≤ 4 · time + 4`.

The bound holds for every rule; the rows ask it of the rules that meet the goal on the class,
so it says something once GATHERRING (a rule that does) is proved.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRDistance

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## 1. The instances -/

/-- The ring of `n` nodes with robot `1` on node `⌊n/2⌋` and every other robot on node `0`. -/
def ringD (n : ℕ) (hn : 3 ≤ n) : RingInstance :=
  ⟨n, hn, fun _ j => if j.val = 1 then ((n / 2 : ℕ) : ZMod n) else 0⟩

/-- For `n ≥ 4`, the natural number `⌊n/2⌋` is not zero in `ZMod n`: the two robots of `ringD` start on different nodes. -/
theorem half_ne_zero (n : ℕ) (hn : 4 ≤ n) : ((n / 2 : ℕ) : ZMod n) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  obtain ⟨q, hq⟩ := h
  rcases q with _ | q
  · omega
  · have : n * (q + 1) ≥ n := Nat.le_mul_of_pos_right n (by omega)
    omega

/-- `(a : ZMod n) = b` for naturals below `n` only when `a = b`. -/
theorem natCast_inj_lt {n a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = b) : a = b := by
  have hn : NeZero n := ⟨by omega⟩
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-! ## 2. One edge per round -/

/-- A move changes a position by at most one edge: for any orientation `o` and move `m`, the signed step `sign o * m.delta` in `ZMod n` is the cast of an integer `s` with `|s| ≤ 1`. -/
theorem step_lift {n : ℕ} (o : Bool) (m : Move) :
    ∃ s : ℤ, |s| ≤ 1 ∧ (sign o * m.delta : ZMod n) = (s : ZMod n) := by
  cases o <;> cases m
  · exact ⟨0, by norm_num, by simp [sign, Move.delta]⟩
  · exact ⟨-1, by norm_num, by simp [sign, Move.delta]⟩
  · exact ⟨1, by norm_num, by simp [sign, Move.delta]⟩
  · exact ⟨0, by norm_num, by simp [sign, Move.delta]⟩
  · exact ⟨1, by norm_num, by simp [sign, Move.delta]⟩
  · exact ⟨-1, by norm_num, by simp [sign, Move.delta]⟩

section run

variable (axes : GatherAxes) (u : UniformRingProgram) (n : ℕ)

/-- The rule run by two robots (`u.run 2`, unfolded). -/
abbrev prog2 : RingProgram := ⟨2, u.move⟩

/-- The robot of round `t`: the order `0, 1`. -/
def act2 (t : ℕ) : Fin 2 := ⟨t % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The positions: the robot of the round moves with the orientation `+`. -/
def pos2 : ℕ → Fin 2 → ZMod n
  | 0 => fun j => if j.val = 1 then ((n / 2 : ℕ) : ZMod n) else 0
  | t + 1 => Function.update (pos2 t) (act2 t)
      (dest (n := n) axes.multiplicity (prog2 u) (pos2 t) true (act2 t))

/-- **The lift**: integer positions whose difference moves by at most one per round. -/
theorem lift : ∀ t, ∃ X : Fin 2 → ℤ, (∀ j, pos2 axes u n t j = (X j : ZMod n)) ∧
    |X 0 - X 1 + (n / 2 : ℕ)| ≤ t
  | 0 => ⟨![0, ((n / 2 : ℕ) : ℤ)], fun j => by
      fin_cases j
      · simp [pos2]
      · show ((n / 2 : ℕ) : ZMod n) = (((n / 2 : ℕ) : ℤ) : ZMod n)
        exact (Int.cast_natCast _).symm, by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_sub, neg_add_cancel, abs_zero, Nat.cast_zero, le_refl]⟩
  | t + 1 => by
    obtain ⟨X, hX, hd⟩ := lift t
    obtain ⟨s, hs, hse⟩ := step_lift (n := n) true
      ((prog2 u).move n (view axes.multiplicity (pos2 axes u n t) (pos2 axes u n t (act2 t)) true))
    refine ⟨Function.update X (act2 t) (X (act2 t) + s), fun j => ?_, ?_⟩
    · by_cases hj : j = act2 t
      · subst hj
        simp only [pos2, Function.update_self, dest]
        rw [hse, hX]; push_cast; ring
      · simp only [pos2, Function.update_of_ne hj]; exact hX j
    · have h01 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j => by fin_cases j <;> simp
      rcases h01 (act2 t) with h | h
      · rw [h, Function.update_self, Function.update_of_ne (by decide)]
        have := abs_le.mp hs; have := abs_le.mp hd
        rw [abs_le, Nat.cast_succ]; constructor <;> linarith
      · rw [h, Function.update_self, Function.update_of_ne (by decide)]
        have := abs_le.mp hs; have := abs_le.mp hd
        rw [abs_le, Nat.cast_succ]; constructor <;> linarith

/-- **The two robots are apart before round `⌊n/2⌋`.** -/
theorem apart (t : ℕ) (ht : t < n / 2) : pos2 axes u n t 0 ≠ pos2 axes u n t 1 := by
  obtain ⟨X, hX, hd⟩ := lift axes u n t
  intro h
  rw [hX, hX, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have hb := abs_le.mp hd
  have hz : X 1 - X 0 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h
    rw [abs_lt]; constructor <;> push_cast at hb ⊢ <;> omega
  push_cast at hb
  omega

/-- **The execution**, order `0, 1`, orientation `+`. -/
def exec2 (hn : 6 ≤ n) (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin) :
    Execution axes (ringD n (by omega)) (prog2 u) where
  pos := pos2 axes u n
  active t := {act2 t}
  orient _ _ := true
  start := rfl
  step_active t j hj := by
    have hj' : j = act2 t := hj
    subst hj'
    show Function.update _ _ _ (act2 t) = _
    rw [Function.update_self]; rfl
  step_idle t j hj := by
    have hj' : j ≠ act2 t := hj
    exact Function.update_of_ne hj' _ _
  sched := by
    rw [hs, ho]
    refine ⟨⟨fun t => ⟨act2 t, rfl⟩, fun a t => ⟨2 * t + a.val, by omega, ?_⟩⟩,
      ⟨1, fun t j hj => ?_⟩⟩
    · show a ∈ ({act2 _} : Set (Fin 2))
      rw [Set.mem_singleton_iff]; apply Fin.ext; show a.val = (2 * t + a.val) % 2
      have : a.val < 2 := a.isLt
      omega
    · show ({act2 t} : Set (Fin 2)) = {(1 : Equiv.Perm (Fin 2)) j}
      rw [Equiv.Perm.one_apply]; congr 1; exact Fin.ext hj

/-! ## 3. Rounds and epochs -/

/-- For `n ≥ 6`, under the sequential round-robin scheduler, if the execution `exec2` gathers the two robots, then the first round from which they are gathered is at least `⌊n/2⌋`; this holds for every rule `u`. -/
theorem gatherRound_ge (hn : 6 ≤ n) (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (hg : Gathers (exec2 axes u n hn hs ho).pos) :
    n / 2 ≤ gatherRound (exec2 axes u n hn hs ho) := by
  obtain ⟨T, x, hT⟩ := hg
  have hne : {T | ∃ x, ∀ t, T ≤ t → ∀ j, (exec2 axes u n hn hs ho).pos t j = x}.Nonempty :=
    ⟨T, x, hT⟩
  obtain ⟨y, hy⟩ := Nat.sInf_mem hne
  by_contra hlt
  push Not at hlt
  exact apart axes u n _ hlt ((hy _ le_rfl 0).trans (hy _ le_rfl 1).symm)

/-- In the execution `exec2` (one robot per round, order `0, 1`), the first `T` rounds contain at least `⌊T/2⌋` complete epochs. -/
theorem epochs_ge (hn : 6 ≤ n) (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin) (T : ℕ) :
    T / 2 ≤ epochsWithin (exec2 axes u n hn hs ho).active T := by
  have hfit : EpochsFit (exec2 axes u n hn hs ho).active (T / 2) T := by
    refine ⟨fun i => 2 * i, rfl, fun i _ => ⟨by simp only; omega, fun a => ⟨2 * i + a.val,
      by simp only; omega, by have : a.val < 2 := a.isLt; simp only; omega, ?_⟩⟩,
      by simp only; omega⟩
    show a ∈ ({act2 _} : Set (Fin 2))
    rw [Set.mem_singleton_iff]; apply Fin.ext; show a.val = (2 * i + a.val) % 2
    have : a.val < 2 := a.isLt
    omega
  have hbdd : BddAbove {m | EpochsFit (exec2 axes u n hn hs ho).active m T} := by
    refine ⟨T, fun m ⟨b, hb0, hb, hbm⟩ => ?_⟩
    have : ∀ i ≤ m, i ≤ b i := fun i => by
      induction i with
      | zero => intro _; omega
      | succ i ih => intro hi; have := (hb i (by omega)).1; have := ih (by omega); omega
    have := this m le_rfl; omega
  exact le_csSup hbdd hfit

/-- **The time of every rule is at least `⌊n/4⌋` epochs** on the instance, when it is bounded. -/
theorem time_ge (hn : 6 ≤ n) (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (hb : ringTimeBounded axes (prog2 u) (ringD n (by omega))) :
    n ≤ 4 * ringTime axes (prog2 u) (ringD n (by omega)) + 4 := by
  obtain ⟨B, hB⟩ := hb
  have hne : {B | ∀ e : Execution axes (ringD n (by omega)) (prog2 u), Gathers e.pos ∧
      epochTime e ≤ B}.Nonempty := ⟨B, hB⟩
  have h1 : epochTime (exec2 axes u n hn hs ho) ≤ ringTime axes (prog2 u) (ringD n (by omega)) :=
    le_csInf hne fun B' hB' => (hB' _).2
  have h2 := gatherRound_ge axes u n hn hs ho (hB (exec2 axes u n hn hs ho)).1
  have h3 := epochs_ge axes u n hn hs ho (gatherRound (exec2 axes u n hn hs ho))
  have : n / 2 / 2 ≤ epochTime (exec2 axes u n hn hs ho) :=
    le_trans (Nat.div_le_div_right h2) h3
  omega

end run

/-! ## 4. The class -/

/-- For `n ≥ 3`, the nodes `x - 1`, `x` and `x + 1` of the ring `ZMod n` are pairwise distinct. -/
theorem three_distinct {n : ℕ} (hn : 3 ≤ n) (x : ZMod n) :
    x - 1 ≠ x ∧ x ≠ x + 1 ∧ x - 1 ≠ x + 1 := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro h
    have := natCast_inj_lt (n := n) (a := 2) (b := 0) (by omega) (by omega) (by exact_mod_cast h)
    omega
  refine ⟨fun h => h1 ?_, fun h => h1 ?_, fun h => h2 ?_⟩
  · linear_combination -h
  · linear_combination -h
  · linear_combination -h

/-- Two robots never occupy three consecutive nodes. -/
theorem not_three {n : ℕ} (hn : 3 ≤ n) (c : Fin 2 → ZMod n) : ¬ Models.onThreeConsecutive c := by
  rintro ⟨x, -, ⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩⟩
  obtain ⟨h1, h2, h3⟩ := three_distinct hn x
  have h01 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j => by fin_cases j <;> simp
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> rcases h01 d with rfl | rfl
  all_goals first
    | exact h1 (ha.symm.trans hb) | exact h2 (hb.symm.trans hd) | exact h3 (ha.symm.trans hd)

/-- The instance of the team of two on `n + 6` nodes. -/
abbrev wD (N : ℕ) : TeamRingInstance := ⟨ringD (N + 6) (by omega), 2, by norm_num⟩

/-- The start positions of `wD N`: robot `1` is on node `⌊(N+6)/2⌋`, robot `0` on node `0` (holds by `rfl`). -/
theorem wD_start (N : ℕ) (j : Fin 2) :
    (wD N).start j = if j.val = 1 then (((N + 6) / 2 : ℕ) : ZMod (N + 6)) else 0 := rfl

/-- The two robots of `wD N` start on different nodes. -/
theorem wD_apart (N : ℕ) : (wD N).start 0 ≠ (wD N).start 1 := by
  show (0 : ZMod (N + 6)) ≠ (((N + 6) / 2 : ℕ) : ZMod (N + 6))
  exact fun h => half_ne_zero (N + 6) (by omega) h.symm

/-- The start of `wD N` is not gathered. -/
theorem wD_not_gathered (N : ℕ) : ¬ Gathered (wD N).start := fun h => wD_apart N (h 0 1)

/-- The start of `wD N` has pairwise distinct nodes (the robots are distinct-start, as `ring-rr-distinct` requires). -/
theorem wD_injective (N : ℕ) : Function.Injective (wD N).start := by
  intro a b h
  have h01 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j => by fin_cases j <;> simp
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
  · rfl
  · exact absurd h (wD_apart N)
  · exact absurd h.symm (wD_apart N)
  · rfl

/-- The start of `wD N` does not occupy every node of the ring: node `1` is empty, since neither `0` nor `⌊(N+6)/2⌋` equals `1`. -/
theorem wD_not_every (N : ℕ) : ¬ Models.everyNodeOccupied (wD N).start := by
  intro h
  obtain ⟨j, hj⟩ := h 1
  have h01 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j => by fin_cases j <;> simp
  rcases h01 j with rfl | rfl
  · change (0 : ZMod (N + 6)) = 1 at hj
    have := natCast_inj_lt (n := N + 6) (a := 0) (b := 1) (by omega) (by omega) (by simpa using hj)
    omega
  · change (((N + 6) / 2 : ℕ) : ZMod (N + 6)) = 1 at hj
    have := natCast_inj_lt (n := N + 6) (a := (N + 6) / 2) (b := 1) (by omega) (by omega)
      (by simpa using hj)
    omega

/-- **The start is in the class of `ring-rr`.** -/
theorem two_in_class (N : ℕ) : Models.solvableStart_ring_rr (wD N) := by
  rintro (⟨h3, -⟩ | h | ⟨h, -⟩ | ⟨h5, -⟩)
  · exact absurd h3 (by show ¬ 3 ≤ 2; omega)
  · exact not_three (by show 3 ≤ N + 6; omega) _ h
  · exact wD_not_every N h
  · have : N + 6 = 5 := h5
    omega

/-- **The start is in the class of `ring-rr-distinct`.** -/
theorem two_in_class_distinct (N : ℕ) : Models.solvableStart_ring_rr_distinct (wD N) :=
  ⟨not_three (by show 3 ≤ N + 6; omega) _, fun h => by
    have : N + 6 = 4 ∨ N + 6 = 5 := h.1
    omega⟩

/-! ## 5. The rows -/

/-- **[Navarra2025Oblivious] `Ω(n)`, `ring-rr`**, on the class of Theorem V.1, exactly as
generated: for every rule, two robots at distance `⌊n/2⌋` need `⌊n/4⌋` epochs. -/
theorem obligation_lb_Navarra2025Oblivious_ring_rr_1 :
    Claims.gathering_oblivious_graphs.obligation_lb_Navarra2025Oblivious_ring_rr_1
      Models.model_ring_rr Models.model_ring_rr_assumptions Models.solvableStart_ring_rr := by
  intro u _
  refine ⟨4, by norm_num, fun N => ⟨wD N, ⟨⟨rfl, trivial⟩, wD_not_gathered N⟩, two_in_class N,
    show N ≤ N + 6 by omega, ?_⟩⟩
  by_cases hb : Models.model_ring_rr.timeBounded u (wD N)
  · exact Or.inr (time_ge Models.axes_ring_rr u (N + 6) (by omega) rfl rfl hb)
  · exact Or.inl hb

/-- **[Navarra2025Oblivious] `Ω(n)`, `ring-rr-distinct`**, on the class, exactly as generated. -/
theorem obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1 :
    Claims.gathering_oblivious_graphs.obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1
      Models.model_ring_rr_distinct Models.model_ring_rr_distinct_assumptions
      Models.solvableStart_ring_rr_distinct := by
  intro u _
  refine ⟨4, by norm_num, fun N => ⟨wD N, ⟨⟨rfl, wD_injective N⟩, wD_not_gathered N⟩,
    two_in_class_distinct N, show N ≤ N + 6 by omega, ?_⟩⟩
  by_cases hb : Models.model_ring_rr_distinct.timeBounded u (wD N)
  · exact Or.inr (time_ge Models.axes_ring_rr_distinct u (N + 6) (by omega) rfl rfl hb)
  · exact Or.inl hb

#print axioms obligation_lb_Navarra2025Oblivious_ring_rr_1
#print axioms obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRDistance
