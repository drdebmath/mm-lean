module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, EndAway: StayFreeze

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_awayStay_endAway_StayFreeze` → PROVED (CONDITIONAL: StayFreeze move profile, V3 stays).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The occupancy mask of `nodes` at `z`: `1` when `z` occurs in `nodes`, and `0` otherwise. -/
def towerFreezeMask {n : ℕ} (nodes : List (ZMod n)) (z : ZMod n) : ℕ :=
  if z ∈ nodes then 1 else 0

/-- If membership in `nodes` is exactly the predicate `P` (via `hP`), then `towerFreezeMask nodes` is the function sending each `z` to `1` when `P z` holds and to `0` otherwise. -/
private theorem towerFreezeMask_eq {n : ℕ} (nodes : List (ZMod n))
    (P : ZMod n → Prop) [DecidablePred P] (hP : ∀ z, z ∈ nodes ↔ P z) :
    towerFreezeMask nodes = (fun z => if P z then 1 else 0) := by
  funext z
  by_cases hz : P z
  · have hmem := (hP z).2 hz
    simp only [towerFreezeMask, if_pos hmem, if_pos hz]
  · have hmem : z ∉ nodes := fun h => hz ((hP z).1 h)
    simp only [towerFreezeMask, if_neg hmem, if_neg hz]

/-- For the three-node list `[a, b, c]`, `towerFreezeMask` is the indicator of `z = a ∨ z = b ∨ z = c`. -/
private theorem towerFreezeMask_three {n : ℕ} (a b c : ZMod n) :
    towerFreezeMask [a, b, c] = (fun z => if z = a ∨ z = b ∨ z = c then 1 else 0) := by
  apply towerFreezeMask_eq
  intro z
  simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- For the four-node list `[a, b, c, d]`, `towerFreezeMask` is the indicator of `z = a ∨ z = b ∨ z = c ∨ z = d`. -/
private theorem towerFreezeMask_four {n : ℕ} (a b c d : ZMod n) :
    towerFreezeMask [a, b, c, d] =
      (fun z => if z = a ∨ z = b ∨ z = c ∨ z = d then 1 else 0) := by
  apply towerFreezeMask_eq
  intro z
  simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- Destination of robot `j` at `p` (`hp : c j = p`) under orientation `o`, when `nodes` is exactly the occupied nodes (`hNodes`), `seen` records precisely the offsets `z` with `p + sign o * z ∈ nodes` (`hSeen`), and `alg` answers `m` on the mask of `seen` (`hMove`): the destination is `p + sign o * m.delta`. -/
private theorem towerFreezeDest {n : ℕ} (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (nodes : List (ZMod n))
    (hNodes : ∀ x, x ∈ nodes ↔ ∃ i, c i = x)
    (j : Fin alg.robots) (p : ZMod n) (hp : c j = p) (o : Bool)
    (seen : List (ZMod n)) (m : Move)
    (hSeen : ∀ z, p + sign o * z ∈ nodes ↔ z ∈ seen)
    (hMove : alg.move n (towerFreezeMask seen) = m) :
    dest .none alg c o j = p + sign o * m.delta :=
  tower5_dest_of alg c (fun x => x ∈ nodes) hNodes j p hp o (towerFreezeMask seen)
    (fun z => by simp only [towerFreezeMask, hSeen]) m hMove

/-- The freeze invariant for distinguished robots `a` and `b` in configuration `c`: `c a = 0` and `c b = 4`, every robot is on `0`, `1`, `3` or `4`, and some robot is on `1` or `3`. -/
def towerFreezeInvariant {n k : ℕ} (a b : Fin k) (c : Fin k → ZMod n) : Prop :=
  c a = 0 ∧ c b = 4 ∧ (∀ j, c j = 0 ∨ c j = 1 ∨ c j = 3 ∨ c j = 4) ∧
    ∃ j, c j = 1 ∨ c j = 3

/-- On a ring of size `n = 5` (`h5`), a configuration satisfying `towerFreezeInvariant` is not gathered, since robots `a` and `b` are on `0` and `4` respectively. -/
private theorem towerFreezeSeparated {n k : ℕ} (h5 : n = 5)
    {a b : Fin k} {c : Fin k → ZMod n} (h : towerFreezeInvariant a b c) :
    ¬ Gathered c := by
  subst n
  intro hg
  exact (by decide : (0 : ZMod 5) ≠ 4) (h.1.symm.trans ((hg a b).trans h.2.1))

/-- Starting on the ring of size `5` (`h5`) from a configuration whose robots are only on `0`, `1` or `3`, with at least two robots on `0` and at least one robot on each of `1` and `3` (`hn`), and with `alg` answering `.bwd` on the mask of `[0, 1, 3]` (`hMove`), the start is not gathered, and activating a robot `r` on `0` with orientation `true` moves it to `4`, giving a configuration satisfying `towerFreezeInvariant` for the pair `r` and `a`, where `a` is the other robot on `0`. -/
private theorem towerFreezeFirst {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (c : Fin alg.robots → ZMod n)
    (hn : (∀ j, c j = 0 ∨ c j = 1 ∨ c j = 3) ∧
      (∃ i j, i ≠ j ∧ c i = 0 ∧ c j = 0) ∧ (∃ j, c j = 1) ∧ (∃ j, c j = 3))
    (hMove : alg.move n (towerFreezeMask [0, 1, 3]) = .bwd) :
    (¬ Gathered c) ∧ ∃ r a,
      towerFreezeInvariant a r (Function.update c r (dest .none alg c true r)) := by
  subst n
  obtain ⟨hall, ⟨r, a, hra, hr, ha⟩, ⟨l, hl⟩, ⟨s, hs⟩⟩ := hn
  have hNodes : ∀ x : ZMod 5, x ∈ [0, 1, 3] ↔ ∃ i, c i = x := by
    intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨r, hr⟩, ⟨l, hl⟩, ⟨s, hs⟩]
    · rintro ⟨i, rfl⟩
      exact hall i
  have hd : dest .none alg c true r = 4 :=
    (towerFreezeDest alg c _ hNodes r 0 hr true _ .bwd (by decide) hMove).trans
      (by decide)
  have hlr : l ≠ r := fun e =>
    (by decide : (1 : ZMod 5) ≠ 0) (hl.symm.trans ((congrArg c e).trans hr))
  refine ⟨?_, r, a, ?_⟩
  · intro hg
    exact (by decide : (0 : ZMod 5) ≠ 1) (hr.symm.trans ((hg r l).trans hl))
  · rw [hd]
    refine ⟨(Function.update_of_ne hra.symm _ _).trans ha, by simp, ?_, ?_⟩
    · intro i
      rcases eq_or_ne i r with rfl | hir
      · rw [Function.update_self]
        exact Or.inr (Or.inr (Or.inr rfl))
      · rw [Function.update_of_ne hir]
        have hi := hall i
        tauto
    · exact ⟨l, Or.inl ((Function.update_of_ne hlr _ _).trans hl)⟩

/-- For a configuration `c` on `ZMod 5` whose occupied nodes are exactly `[q - 1, q, q + 1]` (`hNodes`), if at least one of the end masks `[0, 1, 2]` or `[0, 3, 4]` is answered `.stay` (`hEnd`) and the centre mask `[0, 1, 4]` is answered `.stay` (`hCentre`), then every robot `j` has an orientation `o` under which its destination is its current node `c j`. -/
private theorem towerFreezeTriple (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (q : ZMod 5) (hNodes : ∀ x, x ∈ [q - 1, q, q + 1] ↔ ∃ i, c i = x)
    (hEnd : alg.move 5 (towerFreezeMask [0, 1, 2]) = .stay ∨
      alg.move 5 (towerFreezeMask [0, 3, 4]) = .stay)
    (hCentre : alg.move 5 (towerFreezeMask [0, 1, 4]) = .stay)
    (j : Fin alg.robots) : ∃ o, dest .none alg c o j = c j := by
  have frames : ∀ x z : ZMod 5,
      (x + sign true * z ∈ [x - 1, x, x + 1] ↔ z ∈ [0, 1, 4]) ∧
      (x - 1 + sign true * z ∈ [x - 1, x, x + 1] ↔ z ∈ [0, 1, 2]) ∧
      (x - 1 + sign false * z ∈ [x - 1, x, x + 1] ↔ z ∈ [0, 3, 4]) ∧
      (x + 1 + sign false * z ∈ [x - 1, x, x + 1] ↔ z ∈ [0, 1, 2]) ∧
      (x + 1 + sign true * z ∈ [x - 1, x, x + 1] ↔ z ∈ [0, 3, 4]) := by
    decide
  have stay (p : ZMod 5) (hp : c j = p) (o : Bool) (seen : List (ZMod 5))
      (hv : ∀ z, p + sign o * z ∈ [q - 1, q, q + 1] ↔ z ∈ seen)
      (hm : alg.move 5 (towerFreezeMask seen) = .stay) :
      ∃ o, dest .none alg c o j = c j := by
    refine ⟨o, (towerFreezeDest alg c _ hNodes j p hp o seen .stay hv hm).trans ?_⟩
    simp [Move.delta, hp]
  have hj := (hNodes (c j)).2 ⟨j, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with hj | hj | hj
  · rcases hEnd with h | h
    · exact stay (q - 1) hj true _ (fun z => (frames q z).2.1) h
    · exact stay (q - 1) hj false _ (fun z => (frames q z).2.2.1) h
  · exact stay q hj true _ (fun z => (frames q z).1) hCentre
  · rcases hEnd with h | h
    · exact stay (q + 1) hj false _ (fun z => (frames q z).2.2.2.1) h
    · exact stay (q + 1) hj true _ (fun z => (frames q z).2.2.2.2) h

/-- One freeze step on the ring of size `5` (`h5`): given the four-node mask `[0, 1, 2, 3]` answered `.fwd` (`hEnds`), at least one inner four-node mask `[0, 1, 2, 4]` or `[0, 1, 3, 4]` answered `.stay` (`hInner`), the end and centre hypotheses `hEnd` and `hCentre`, and a configuration satisfying `towerFreezeInvariant` (`hc`), every robot `j` has an orientation `o` under which updating `c` at `j` to its destination preserves `towerFreezeInvariant` for the same pair `a` and `b`. -/
private theorem towerFreezeStep {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (hEnds : alg.move n (towerFreezeMask [0, 1, 2, 3]) = .fwd)
    (hInner : alg.move n (towerFreezeMask [0, 1, 2, 4]) = .stay ∨
      alg.move n (towerFreezeMask [0, 1, 3, 4]) = .stay)
    (hEnd : alg.move n (towerFreezeMask [0, 1, 2]) = .stay ∨
      alg.move n (towerFreezeMask [0, 3, 4]) = .stay)
    (hCentre : alg.move n (towerFreezeMask [0, 1, 4]) = .stay)
    {a b : Fin alg.robots} {c : Fin alg.robots → ZMod n}
    (hc : towerFreezeInvariant a b c) (j : Fin alg.robots) :
    ∃ o, towerFreezeInvariant a b (Function.update c j (dest .none alg c o j)) := by
  subst n
  obtain ⟨ha, hb, hall, hend⟩ := hc
  have stay (o : Bool) (hd : dest .none alg c o j = c j) :
      ∃ o, towerFreezeInvariant a b (Function.update c j (dest .none alg c o j)) := by
    have hUpdate : Function.update c j (c j) = c := by
      funext i
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]
      · rw [Function.update_of_ne hij]
    exact ⟨o, by rw [hd, hUpdate]; exact ⟨ha, hb, hall, hend⟩⟩
  by_cases hLeft : ∃ i, c i = 1
  · obtain ⟨l, hl⟩ := hLeft
    by_cases hRight : ∃ i, c i = 3
    · obtain ⟨r, hr⟩ := hRight
      have hNodes : ∀ x : ZMod 5, x ∈ [0, 1, 3, 4] ↔ ∃ i, c i = x := by
        intro x
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          exacts [⟨a, ha⟩, ⟨l, hl⟩, ⟨r, hr⟩, ⟨b, hb⟩]
        · rintro ⟨i, rfl⟩
          exact hall i
      have inward (o : Bool) (d : ZMod 5) (hd : dest .none alg c o j = d)
          (hd' : d = 0 ∨ d = 4) (hna : c a ≠ c j) (hnb : c b ≠ c j)
          (i : Fin alg.robots) (hi : c i = 1 ∨ c i = 3) (hni : c i ≠ c j) :
          ∃ o, towerFreezeInvariant a b (Function.update c j (dest .none alg c o j)) := by
        have neIndex (s : Fin alg.robots) (h : c s ≠ c j) : s ≠ j :=
          fun e => h (congrArg c e)
        refine ⟨o, ?_⟩
        rw [hd]
        refine ⟨(Function.update_of_ne (neIndex a hna) _ _).trans ha,
          (Function.update_of_ne (neIndex b hnb) _ _).trans hb, ?_, ?_⟩
        · intro s
          rcases eq_or_ne s j with rfl | hsj
          · rw [Function.update_self]
            tauto
          · rw [Function.update_of_ne hsj]
            exact hall s
        · exact ⟨i, by rw [Function.update_of_ne (neIndex i hni)]; exact hi⟩
      rcases hall j with hj | hj | hj | hj
      · rcases hInner with h | h
        · refine stay false ((towerFreezeDest alg c _ hNodes j 0 hj false _ .stay
            (by decide) h).trans ?_)
          simp [Move.delta, hj]
        · refine stay true ((towerFreezeDest alg c _ hNodes j 0 hj true _ .stay
            (by decide) h).trans ?_)
          simp [Move.delta, hj]
      · have hd : dest .none alg c false j = 0 :=
          (towerFreezeDest alg c _ hNodes j 1 hj false _ .fwd (by decide) hEnds).trans
            (by decide)
        exact inward false 0 hd (Or.inl rfl) (by rw [ha, hj]; decide)
          (by rw [hb, hj]; decide) r (Or.inr hr) (by rw [hr, hj]; decide)
      · have hd : dest .none alg c true j = 4 :=
          (towerFreezeDest alg c _ hNodes j 3 hj true _ .fwd (by decide) hEnds).trans
            (by decide)
        exact inward true 4 hd (Or.inr rfl) (by rw [ha, hj]; decide)
          (by rw [hb, hj]; decide) l (Or.inl hl) (by rw [hl, hj]; decide)
      · rcases hInner with h | h
        · refine stay true ((towerFreezeDest alg c _ hNodes j 4 hj true _ .stay
            (by decide) h).trans ?_)
          simp [Move.delta, hj]
        · refine stay false ((towerFreezeDest alg c _ hNodes j 4 hj false _ .stay
            (by decide) h).trans ?_)
          simp [Move.delta, hj]
    · have hNodes : ∀ x : ZMod 5, x ∈ [0, 1, 4] ↔ ∃ i, c i = x := by
        intro x
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl)
          exacts [⟨a, ha⟩, ⟨l, hl⟩, ⟨b, hb⟩]
        · rintro ⟨i, rfl⟩
          have hi := hall i
          have hNotRight : c i ≠ 3 := fun e => hRight ⟨i, e⟩
          tauto
      have hList : ∀ x : ZMod 5, x ∈ [0 - 1, 0, 0 + 1] ↔ x ∈ [0, 1, 4] := by decide
      obtain ⟨o, ho⟩ :=
        towerFreezeTriple alg c 0 (fun x => (hList x).trans (hNodes x)) hEnd hCentre j
      exact stay o ho
  · obtain ⟨r, hr⟩ := hend
    have hr' : c r = 3 := hr.resolve_left (fun e => hLeft ⟨r, e⟩)
    have hNodes : ∀ x : ZMod 5, x ∈ [0, 3, 4] ↔ ∃ i, c i = x := by
      intro x
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl)
        exacts [⟨a, ha⟩, ⟨r, hr'⟩, ⟨b, hb⟩]
      · rintro ⟨i, rfl⟩
        have hi := hall i
        have hNotLeft : c i ≠ 1 := fun e => hLeft ⟨i, e⟩
        tauto
    have hList : ∀ x : ZMod 5, x ∈ [4 - 1, 4, 4 + 1] ↔ x ∈ [0, 3, 4] := by decide
    obtain ⟨o, ho⟩ :=
      towerFreezeTriple alg c 4 (fun x => (hList x).trans (hNodes x)) hEnd hCentre j
    exact stay o ho

/-- The robot activated at time `t` in the round-robin schedule: the `t % k`-th robot (well-defined since `0 < k`, via `hk`), permuted by `π`. -/
def towerFreezeActive (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

open MobilityMatters.Schedule in
/-- The round-robin schedule activating `towerFreezeActive k hk π t` at each time `t` is allowed by `axes` when `axes.scheduler` is `.sequential` (`hs`) and `axes.order` is `.roundRobin` (`ho`): every robot is activated fairly, via the permutation `π`. -/
private theorem towerFreezeSchedule (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (fun t => {towerFreezeActive k hk π t}) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [towerFreezeActive, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [towerFreezeActive, hj]

theorem fiveTower_awayStay_endAway_StayFreeze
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
    (hctrStay : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  clear h3 h2 hE2
  obtain ⟨hStart, r, a, hFirst⟩ :=
    towerFreezeFirst h5 alg (w.start alg.robots) hn
      (by simpa only [towerFreezeMask_three] using h1)
  have hStep {c : Fin alg.robots → ZMod w.n} (hc : towerFreezeInvariant a r c)
      (j : Fin alg.robots) :
      ∃ o, towerFreezeInvariant a r (Function.update c j (dest .none alg c o j)) :=
    towerFreezeStep h5 alg (by simpa only [towerFreezeMask_four] using hE1)
      (by simpa only [towerFreezeMask_four] using hIs)
      (by simpa only [towerFreezeMask_three] using hceStay)
      (by simpa only [towerFreezeMask_three] using hctrStay) hc j
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  let π : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk⟩ r
  let act := towerFreezeActive alg.robots hk π
  have hAct0 : act 0 = r := by simp [act, towerFreezeActive, π]
  let orient (t : ℕ) (c : Fin alg.robots → ZMod w.n) (j : Fin alg.robots) : Bool :=
    if t = 0 then true
    else if h : ∃ o, towerFreezeInvariant a r (Function.update c j (dest .none alg c o j)) then
      Classical.choose h
    else true
  let pos : ℕ → Fin alg.robots → ZMod w.n :=
    Nat.rec (w.start alg.robots) (fun t c =>
      Function.update c (act t) (dest .none alg c (orient t c (act t)) (act t)))
  have hPos (t : ℕ) : pos (t + 1) =
      Function.update (pos t) (act t) (dest .none alg (pos t) (orient t (pos t) (act t)) (act t)) :=
    rfl
  have hInv (t : ℕ) : towerFreezeInvariant a r (pos (t + 1)) := by
    induction t with
    | zero =>
      change towerFreezeInvariant a r
        (Function.update (w.start alg.robots) (act 0)
          (dest .none alg (w.start alg.robots)
            (orient 0 (w.start alg.robots) (act 0)) (act 0)))
      have hOrient : orient 0 (w.start alg.robots) (act 0) = true := by
        simp only [orient, if_pos (Eq.refl (0 : ℕ))]
      rw [hOrient, hAct0]
      exact hFirst
    | succ t ih =>
      have hChoice := hStep ih (act (t + 1))
      have hOrient : orient (t + 1) (pos (t + 1)) (act (t + 1)) =
          Classical.choose hChoice := by
        simp only [orient, if_neg (show t + 1 ≠ 0 by omega), dif_pos hChoice]
      change towerFreezeInvariant a r (pos ((t + 1) + 1))
      rw [hPos (t + 1), hOrient]
      exact Classical.choose_spec hChoice
  refine ⟨⟨pos, fun t => {act t}, fun t j => orient t (pos t) j, rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro t j hj
    have h : j = act t := Set.mem_singleton_iff.mp hj
    subst j
    rw [hm, hPos, Function.update_self]
  · intro t j hj
    have h : j ≠ act t := fun e => hj (Set.mem_singleton_iff.mpr e)
    rw [hPos, Function.update_of_ne h]
  · exact towerFreezeSchedule axes hs ho _ hk π
  · apply not_gathers_of_forall
    intro t
    cases t with
    | zero => exact hStart
    | succ t => exact towerFreezeSeparated h5 (hInv t)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
