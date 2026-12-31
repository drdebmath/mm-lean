module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRSmall
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRDistance

@[expose] public section

/-!
# GATHERRING, part 7: the class of Theorem V.1 and the rows (12 Nov 2026)

[Navarra2025Oblivious] Theorem V.1 on the generated models `model_ring_rr` and
`model_ring_rr_distinct`, on the classes `Models.solvableStart_ring_rr` and
`Models.solvableStart_ring_rr_distinct`:

* **rounds to epochs** (`covers_len`, `fit_mul_le`, `epochsWithin_le`): under round robin an
  epoch has at least `k` rounds, so `m` epochs fit in `T` rounds only if `m k ≤ T`;
* **the bridge** (`gathers_inst`): a start of either class satisfies the hypotheses of
  `RingRRV1.gathers_ge7'`, `RingRRV1.gathers_six'` and `RingRRSmall.gathers_small`, so every
  execution gathers within `k (7n + 12) + 2` rounds;
* **the time** (`time_le`): at most `7n + 14` epochs;
* **the rows**, exactly as generated: `ClaimTOn` (rows 1, 6), `ThetaBoundTimeTOn` (rows 4, 9),
  and the solver that makes the `Ω(n)` rows of `RingRRDistance` non-vacuous (rows 3, 8).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRClass

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCyc
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRRule

/-! ## 1. Rounds to epochs -/

/-- **An epoch has at least `k` rounds** under round robin. -/
theorem covers_len {k : ℕ} {σ : RoundSchedule (Fin k)} (hRR : RoundRobin σ) {s e : ℕ}
    (h : Covers σ s e) : k ≤ e - s := by
  obtain ⟨π, hπ⟩ := hRR
  choose f hf using h
  have hk : ∀ a, a = π ⟨f a % k, Nat.mod_lt _ (Fin.pos a)⟩ := fun a => by
    have := (hf a).2.2
    rw [hπ (f a) ⟨f a % k, Nat.mod_lt _ (Fin.pos a)⟩ rfl, Set.mem_singleton_iff] at this
    exact this
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin k)) := by
    intro a _ b _ hab
    rw [hk a, hk b]
    congr 2
    simp only [hab]
  have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := Finset.Ico s e)
    (fun a _ => by simp only [Finset.coe_Ico, Set.mem_Ico]; exact ⟨(hf a).1, (hf a).2.1⟩) hinj
  simpa using this

/-- **`m` epochs need `m k` rounds.** -/
theorem fit_mul_le {k : ℕ} {σ : RoundSchedule (Fin k)} (hRR : RoundRobin σ) {m T : ℕ}
    (h : EpochsFit σ m T) : m * k ≤ T := by
  obtain ⟨b, hb0, hb, hbT⟩ := h
  have : ∀ i, i ≤ m → i * k ≤ b i := by
    intro i
    induction i with
    | zero => intro _; simp [hb0]
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := hb i (by omega)
      have := covers_len hRR h2
      have := ih (by omega)
      rw [Nat.succ_mul]; omega
  exact le_trans (this m le_rfl) hbT

/-- **Epochs within `T` rounds**: under round robin of `k > 0` robots, at most `T / k` complete epochs fit in the first `T` rounds. Follows from `fit_mul_le`; used in `time_le`. -/
theorem epochsWithin_le {k : ℕ} {σ : RoundSchedule (Fin k)} (hRR : RoundRobin σ) (hk : 0 < k)
    (T : ℕ) : epochsWithin σ T ≤ T / k := by
  unfold epochsWithin
  apply csSup_le
  · exact ⟨0, fun _ => 0, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), Nat.zero_le _⟩
  · intro m hm
    exact (Nat.le_div_iff_mul_le hk).2 (fit_mul_le hRR hm)

/-! ## 2. The bridge from the classes -/

section bridge

variable {axes : GatherAxes} (hm : axes.multiplicity = .none)
  (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)

include hs ho in
/-- **A sequential round-robin execution has a round-robin activation schedule**: for axes with scheduler `.sequential` and order `.roundRobin`, `e.active` satisfies `RoundRobin`. Used in `gathers_inst` and `time_le`. -/
theorem rr_of_exec {w : RingInstance} {alg : RingProgram} (e : Execution axes w alg) :
    RoundRobin e.active := by
  have := e.sched
  rw [hs, ho] at this
  exact this.2

include hm hs ho in
/-- **GATHERRING gathers every start of the class**, within `k (7n + 12) + 2` rounds. -/
theorem gathers_inst (w : TeamRingInstance) (hng : ¬ Gathered w.start)
    (hO3 : ¬ Models.onThreeConsecutive w.start) (hO2 : Models.onTwoAdjacent w.start → w.k ≤ 2)
    (hfull : Models.everyNodeOccupied w.start → 6 ≤ w.ring.n ∧ Function.Injective w.start)
    (hfive : ¬ Models.fiveRingException w.start)
    (e : Execution axes w.ring (gatherRing.run w.k)) :
    ∃ x, ∀ t, w.k * (7 * w.ring.n + 12) + 2 ≤ t → ∀ j, e.pos t j = x := by
  have hRR := rr_of_exec hs ho e
  have halg : (gatherRing.run w.k).move = grMove := rfl
  have hk : 0 < (gatherRing.run w.k).robots := w.hk
  have h3 := w.ring.three_le
  haveI : NeZero w.ring.n := ⟨by omega⟩
  have hst : e.pos 0 = w.start := e.start
  -- the predicates of Table I at the start
  have hO1 : ¬ O1A (OccC (e.pos 0)) := by
    rintro ⟨x, hx⟩
    exact hng fun i j => by
      rw [← hst]; exact ((hx _).1 ⟨i, rfl⟩).trans ((hx _).1 ⟨j, rfl⟩).symm
  have hO3' : ¬ O3A (OccC (e.pos 0)) := by
    rintro ⟨x, hx⟩
    apply hO3
    rw [← hst]
    exact ⟨x, fun j => (hx _).1 ⟨j, rfl⟩, (hx _).2 (Or.inl rfl), (hx _).2 (Or.inr (Or.inl rfl)),
      (hx _).2 (Or.inr (Or.inr rfl))⟩
  have hO2' : O2A (OccC (e.pos 0)) → (gatherRing.run w.k).robots = 2 := by
    rintro ⟨x, hx⟩
    have hle := hO2 (by rw [← hst]; exact ⟨x, fun j => (hx _).1 ⟨j, rfl⟩⟩)
    obtain ⟨i, hi⟩ := (hx x).2 (Or.inl rfl)
    obtain ⟨j, hj⟩ := (hx (x + 1)).2 (Or.inr rfl)
    have hij : i ≠ j := fun h => by
      rw [h, hj] at hi
      exact (RingRRV1.cne (n := w.ring.n) (d := 1) (by norm_num) (by omega))
        (by push_cast; linear_combination hi)
    have : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have := i.isLt; have := j.isLt
    show w.k = 2
    simp only [run_robots] at *
    omega
  have hevery : NoHoleA (OccC (e.pos 0)) → Models.everyNodeOccupied w.start := by
    intro hN y
    by_contra hy
    push Not at hy
    obtain ⟨x, l, hh, -⟩ := RingRRShape.empty_in_hole (OccC (e.pos 0)) (e.pos 0 ⟨0, hk⟩) ⟨_, rfl⟩
      y (fun ⟨j, hj⟩ => hy j (by rw [← hst]; exact hj))
    exact hN x l hh
  by_cases h7 : 7 ≤ w.ring.n
  · obtain ⟨x, hx⟩ := RingRRV1.gathers_ge7' e halg hm hRR h7 0 hk hO3' hO2'
      (fun hN => by rw [hst]; exact (hfull (hevery hN)).2)
    exact ⟨x, fun t ht => hx t (by simpa using ht)⟩
  by_cases h6 : w.ring.n = 6
  · obtain ⟨x, hx⟩ := RingRRV1.gathers_six' e halg hm hRR h6 0 hk hO3' hO2'
      (fun hN => by rw [hst]; exact (hfull (hevery hN)).2)
    exact ⟨x, fun t ht => hx t (by simpa using ht)⟩
  · obtain ⟨x, hx⟩ := RingRRSmall.gathers_small e hm hRR halg h3 (by omega) 0 hk hO1 hO3' hO2'
      (fun hN => by have := (hfull (hevery hN)).1; omega) (by rw [hst]; exact hfive)
    refine ⟨x, fun t ht => hx t ?_⟩
    have : w.k * 7 ≤ w.k * (7 * w.ring.n + 12) := Nat.mul_le_mul_left _ (by omega)
    simp only [run_robots]
    omega

include hm hs ho in
/-- **The time of GATHERRING on the class**: at most `7n + 14` epochs, and it solves. -/
theorem time_le (w : TeamRingInstance) (hng : ¬ Gathered w.start)
    (hO3 : ¬ Models.onThreeConsecutive w.start) (hO2 : Models.onTwoAdjacent w.start → w.k ≤ 2)
    (hfull : Models.everyNodeOccupied w.start → 6 ≤ w.ring.n ∧ Function.Injective w.start)
    (hfive : ¬ Models.fiveRingException w.start) :
    (∀ e : Execution axes w.ring (gatherRing.run w.k),
      Gathers e.pos ∧ epochTime e ≤ 7 * w.ring.n + 14) ∧
    ringTimeBounded axes (gatherRing.run w.k) w.ring ∧
    ringTime axes (gatherRing.run w.k) w.ring ≤ 7 * w.ring.n + 14 := by
  have key : ∀ e : Execution axes w.ring (gatherRing.run w.k),
      Gathers e.pos ∧ epochTime e ≤ 7 * w.ring.n + 14 := by
    intro e
    obtain ⟨x, hx⟩ := gathers_inst hm hs ho w hng hO3 hO2 hfull hfive e
    refine ⟨⟨_, x, hx⟩, ?_⟩
    have hk : 0 < w.k := w.hk
    have hg : gatherRound e ≤ w.k * (7 * w.ring.n + 12) + 2 := Nat.sInf_le ⟨x, hx⟩
    have h1 : epochTime e ≤ gatherRound e / w.k :=
      epochsWithin_le (rr_of_exec hs ho e) hk (gatherRound e)
    have h2 : gatherRound e / w.k ≤ (w.k * (7 * w.ring.n + 12) + 2) / w.k := Nat.div_le_div_right hg
    have h3 : (w.k * (7 * w.ring.n + 12) + 2) / w.k ≤ 7 * w.ring.n + 14 := by
      apply Nat.div_le_of_le_mul
      have : 2 ≤ w.k * 2 := by omega
      nlinarith
    omega
  exact ⟨key, ⟨_, key⟩, Nat.sInf_le key⟩

end bridge

/-! ## 3. The classes -/

/-- **The class of `ring-rr` gives the hypotheses of the bridge.** -/
theorem class_ring_rr (w : TeamRingInstance) (h : Models.solvableStart_ring_rr w) :
    ¬ Models.onThreeConsecutive w.start ∧ (Models.onTwoAdjacent w.start → w.k ≤ 2) ∧
    (Models.everyNodeOccupied w.start → 6 ≤ w.ring.n ∧ Function.Injective w.start) ∧
    ¬ Models.fiveRingException w.start := by
  unfold Models.solvableStart_ring_rr Models.unsolvableStart_ring_rr at h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h2, fun h' => ?_, fun h' => ?_, h4⟩
  · by_contra hc
    exact h1 (by omega) h'
  · -- hub task 268: a fully occupied start of the class has `k ≤ n` and `n ≥ 6`, so it is a
    -- bijection (a surjection between sets of the same size)
    obtain ⟨hkn, h6⟩ := h3 h'
    have hn : 3 ≤ w.ring.n := w.ring.three_le
    have : NeZero w.ring.n := ⟨by omega⟩
    have hsurj : Function.Surjective w.start := h'
    have hcard : Fintype.card (Fin w.k) = Fintype.card (ZMod w.ring.n) := by
      have := Fintype.card_le_of_surjective _ hsurj
      simp only [Fintype.card_fin, ZMod.card] at this ⊢
      omega
    exact ⟨by omega, ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, hcard⟩).1⟩

/-- **The class of `ring-rr-distinct`, with the dispersed start, gives the hypotheses.** -/
theorem class_ring_rr_distinct (w : TeamRingInstance) (h : Models.solvableStart_ring_rr_distinct w)
    (hinj : Function.Injective w.start) :
    ¬ Models.onThreeConsecutive w.start ∧ (Models.onTwoAdjacent w.start → w.k ≤ 2) ∧
    (Models.everyNodeOccupied w.start → 6 ≤ w.ring.n ∧ Function.Injective w.start) ∧
    ¬ Models.fiveRingException w.start := by
  obtain ⟨h1, h2⟩ := h
  have h3 := w.ring.three_le
  refine ⟨h1, fun ⟨x, hx⟩ => ?_, fun he => ⟨?_, hinj⟩, ?_⟩
  · -- two nodes, one robot each
    by_contra hc
    have hk : 3 ≤ w.k := by omega
    have e01 := hx ⟨0, by omega⟩
    have e12 := hx ⟨1, by omega⟩
    have e2 := hx ⟨2, by omega⟩
    have n01 : w.start ⟨0, by omega⟩ ≠ w.start ⟨1, by omega⟩ := fun h => by
      have := hinj h; simp [Fin.ext_iff] at this
    have n02 : w.start ⟨0, by omega⟩ ≠ w.start ⟨2, by omega⟩ := fun h => by
      have := hinj h; simp [Fin.ext_iff] at this
    have n12 : w.start ⟨1, by omega⟩ ≠ w.start ⟨2, by omega⟩ := fun h => by
      have := hinj h; simp [Fin.ext_iff] at this
    rcases e01 with a | a <;> rcases e12 with b | b <;> rcases e2 with c | c <;>
      first
      | exact n01 (a.trans b.symm) | exact n02 (a.trans c.symm) | exact n12 (b.trans c.symm)
  · -- the full ring of at least six nodes
    by_contra hc
    have : w.ring.n = 3 ∨ w.ring.n = 4 ∨ w.ring.n = 5 := by omega
    rcases this with h | h | h
    · -- the full 3-ring is three consecutive nodes
      apply h1
      haveI : NeZero w.ring.n := ⟨by omega⟩
      have c3 : ((3 : ℕ) : ZMod w.ring.n) = 0 := by rw [ZMod.natCast_eq_zero_iff, h]
      push_cast at c3
      obtain ⟨j0, -⟩ := he 0
      refine ⟨0, fun j => ?_, he _, he _, he _⟩
      have hv := ZMod.val_lt (w.start j)
      have hval : (((w.start j).val : ℕ) : ZMod w.ring.n) = w.start j := ZMod.natCast_zmod_val _
      have : (w.start j).val = 0 ∨ (w.start j).val = 1 ∨ (w.start j).val = 2 := by omega
      rcases this with h0 | h0 | h0 <;> rw [h0] at hval <;> push_cast at hval
      · right; left; exact hval.symm
      · right; right; rw [← hval]; ring
      · left; rw [← hval]; linear_combination c3
    · exact h2 ⟨Or.inl h, he⟩
    · exact h2 ⟨Or.inr h, he⟩
  · rintro ⟨h5, (⟨hk5, y, hy, hall⟩ | ⟨hk4, y₁, y₂, hne, hy, hall, i, j, hij, heq, -⟩)⟩
    · -- four occupied nodes and at least five robots: two share a node
      haveI : NeZero w.ring.n := ⟨by omega⟩
      have := Fintype.card_le_of_injective (fun j : Fin w.k => (⟨w.start j, hy j⟩ :
        {x : ZMod w.ring.n // x ≠ y})) (fun a b h => hinj (congrArg Subtype.val h))
      simp [Fintype.card_subtype_compl, ZMod.card] at this
      omega
    · exact hij (hinj heq)

/-! ## 4. The rows -/

/-- **Admission in `model_ring_rr`**: `gatherRing` is admitted on `w` exactly when the start `w.start` is not already gathered. -/
theorem admits_rr (w : TeamRingInstance) :
    Models.model_ring_rr.admits gatherRing w ↔ ¬ Gathered w.start :=
  ⟨fun h => h.2, fun h => ⟨⟨rfl, trivial⟩, h⟩⟩

/-- **Admission in `model_ring_rr_distinct`**: `gatherRing` is admitted on `w` exactly when the start is injective (distinct nodes) and not already gathered. -/
theorem admits_rr_distinct (w : TeamRingInstance) :
    Models.model_ring_rr_distinct.admits gatherRing w ↔
      Function.Injective w.start ∧ ¬ Gathered w.start :=
  ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨rfl, h.1⟩, h.2⟩⟩

/-- **GATHERRING meets the goal on every admitted start of the class of `ring-rr`**: the solver
that makes the `Ω(n)` row of `RingRRDistance` non-vacuous. -/
theorem ring_rr_solves (w : TeamRingInstance) (ha : Models.model_ring_rr.admits gatherRing w)
    (hc : Models.solvableStart_ring_rr w) :
    Models.model_ring_rr.Solves gatherRing w ∧ Models.model_ring_rr.timeBounded gatherRing w ∧
      Models.model_ring_rr.time gatherRing w ≤ 7 * w.ring.n + 14 := by
  obtain ⟨h1, h2, h3, h4⟩ := class_ring_rr w hc
  obtain ⟨key, hb, ht⟩ := time_le (axes := Models.axes_ring_rr) rfl rfl rfl w ha.2 h1 h2 h3 h4
  exact ⟨⟨⟨rfl, ⟨trivial, fun e => (key e).1⟩⟩, ha.2⟩, hb, ht⟩

/-- **GATHERRING meets the goal on every admitted start of the class of `ring-rr-distinct`**: it solves, the time is bounded, and the time is at most `7n + 14` epochs. Uses `class_ring_rr_distinct` and `time_le`; the analogue of `ring_rr_solves`. -/
theorem ring_rr_distinct_solves (w : TeamRingInstance)
    (ha : Models.model_ring_rr_distinct.admits gatherRing w)
    (hc : Models.solvableStart_ring_rr_distinct w) :
    Models.model_ring_rr_distinct.Solves gatherRing w ∧
      Models.model_ring_rr_distinct.timeBounded gatherRing w ∧
      Models.model_ring_rr_distinct.time gatherRing w ≤ 7 * w.ring.n + 14 := by
  obtain ⟨h1, h2, h3, h4⟩ := class_ring_rr_distinct w hc ha.1.2
  obtain ⟨key, hb, ht⟩ := time_le (axes := Models.axes_ring_rr_distinct) rfl rfl rfl w ha.2 h1 h2 h3 h4
  exact ⟨⟨⟨rfl, ⟨ha.1.2, fun e => (key e).1⟩⟩, ha.2⟩, hb, ht⟩

/-- **[Navarra2025Oblivious] Theorem V.1, `ring-rr`**, exactly as generated: GATHERRING gathers
every admitted start of the class in `O(n)` epochs. -/
theorem obligation_Navarra2025Oblivious_ring_rr_0 :
    Claims.gathering_oblivious_graphs.obligation_Navarra2025Oblivious_ring_rr_0
      Models.model_ring_rr Models.model_ring_rr_assumptions Models.solvableStart_ring_rr := by
  refine ⟨gatherRing, 0, ⟨RingRRDistance.wD 0, ⟨⟨⟨rfl, trivial⟩, RingRRDistance.wD_not_gathered 0⟩,
    trivial⟩, RingRRDistance.two_in_class 0⟩, trivial, trivial, ⟨⟨14, fun w hw => ?_⟩,
    fun w hw => (ring_rr_solves w hw.1.1 hw.2).2.1⟩, fun w hw => (ring_rr_solves w hw.1.1 hw.2).1⟩
  have := (ring_rr_solves w hw.1.1 hw.2).2.2
  show Models.model_ring_rr.time gatherRing w ≤ 14 * w.ring.n + 14
  omega

/-- **[Navarra2025Oblivious] Theorem V.1, `ring-rr-distinct`**, exactly as generated. -/
theorem obligation_Navarra2025Oblivious_ring_rr_distinct_0 :
    Claims.gathering_oblivious_graphs.obligation_Navarra2025Oblivious_ring_rr_distinct_0
      Models.model_ring_rr_distinct Models.model_ring_rr_distinct_assumptions
      Models.solvableStart_ring_rr_distinct := by
  refine ⟨gatherRing, 0, ⟨RingRRDistance.wD 0, ⟨⟨⟨rfl, RingRRDistance.wD_injective 0⟩,
    RingRRDistance.wD_not_gathered 0⟩, trivial⟩, RingRRDistance.two_in_class_distinct 0⟩,
    trivial, trivial, ⟨⟨14, fun w hw => ?_⟩,
    fun w hw => (ring_rr_distinct_solves w hw.1.1 hw.2).2.1⟩,
    fun w hw => (ring_rr_distinct_solves w hw.1.1 hw.2).1⟩
  have := (ring_rr_distinct_solves w hw.1.1 hw.2).2.2
  show Models.model_ring_rr_distinct.time gatherRing w ≤ 14 * w.ring.n + 14
  omega

/-- **The time of `ring-rr` is tight**, exactly as generated: rows 1 and 3. -/
theorem obligation_optimal_time_ring_rr :
    Claims.gathering_oblivious_graphs.obligation_optimal_time_ring_rr
      Models.model_ring_rr Models.model_ring_rr_assumptions Models.solvableStart_ring_rr :=
  ⟨obligation_Navarra2025Oblivious_ring_rr_0,
    RingRRDistance.obligation_lb_Navarra2025Oblivious_ring_rr_1⟩

/-- **The time of `ring-rr-distinct` is tight**, exactly as generated: rows 6 and 8. -/
theorem obligation_optimal_time_ring_rr_distinct :
    Claims.gathering_oblivious_graphs.obligation_optimal_time_ring_rr_distinct
      Models.model_ring_rr_distinct Models.model_ring_rr_distinct_assumptions
      Models.solvableStart_ring_rr_distinct :=
  ⟨obligation_Navarra2025Oblivious_ring_rr_distinct_0,
    RingRRDistance.obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1⟩

/-- **Non-vacuity of the `Ω(n)` row of `ring-rr`**: a rule meets the goal on every admitted
instance of the class, and the class has an admitted instance. -/
theorem lb_ring_rr_1_nonvacuous :
    (∀ w, Models.model_ring_rr.admits gatherRing w → Models.solvableStart_ring_rr w →
      Models.model_ring_rr.Solves gatherRing w) ∧
    ∃ w, Models.model_ring_rr.admits gatherRing w ∧ Models.solvableStart_ring_rr w :=
  ⟨fun w ha hc => (ring_rr_solves w ha hc).1,
    ⟨RingRRDistance.wD 0, ⟨⟨rfl, trivial⟩, RingRRDistance.wD_not_gathered 0⟩,
      RingRRDistance.two_in_class 0⟩⟩

/-- **Non-vacuity of the `Ω(n)` row of `ring-rr-distinct`.** -/
theorem lb_ring_rr_distinct_1_nonvacuous :
    (∀ w, Models.model_ring_rr_distinct.admits gatherRing w →
      Models.solvableStart_ring_rr_distinct w → Models.model_ring_rr_distinct.Solves gatherRing w) ∧
    ∃ w, Models.model_ring_rr_distinct.admits gatherRing w ∧
      Models.solvableStart_ring_rr_distinct w :=
  ⟨fun w ha hc => (ring_rr_distinct_solves w ha hc).1,
    ⟨RingRRDistance.wD 0, ⟨⟨rfl, RingRRDistance.wD_injective 0⟩, RingRRDistance.wD_not_gathered 0⟩,
      RingRRDistance.two_in_class_distinct 0⟩⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRClass
