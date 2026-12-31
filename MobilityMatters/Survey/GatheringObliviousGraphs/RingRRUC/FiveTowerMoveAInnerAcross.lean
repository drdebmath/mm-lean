module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, the pair robots step away: case InnerAcross

Piece of hub task 1404 (`RingRRUC.fiveTower_moveA`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` moves (the adversary picks the side).
Case: an end robot can stay; an inner robot must move and can move across (to the other inner node).
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! Proof (hub 1439, 26 Nov 2026), status table:

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5, case InnerAcross | `fiveTower_moveA_innerAcross` | PROVED |

The adversary's round-robin order lists the robots on `0` (the tower), then those on `3`, then
those on `1` (`mviaPi`, a sort by the start node).  Every activated robot is given the
orientation that moves it one node backwards (`-1`), so after `t` rounds a robot has moved back
once per activation (`mviaPos`, closed form).  The groups move as blocks: when a robot on `y` is
activated, the occupied nodes are `{y, y+1, y+3}` (it sees `V1`, `bwd`: step away) or
`{y-1, y, y+1, y+3}` (it is an inner robot of four nodes and moves across, by `hX`); see
`mvia_shape`, `mvia_step`.  The lone node `y+3` is never activated, so the configuration rotates
by one node per round and is never gathered.  Only `h1`, `hX` and one robot on each of `0`, `1`,
`3` are used. -/

/-- The views of a robot on `y` when the occupied nodes are `{y, y+1, y+3}` or
`{y-1, y, y+1, y+3}`, and the backward step. -/
theorem mvia_f : ∀ m, m = 5 → ∀ y : ZMod m,
    (∀ z : ZMod m, (if (y + sign true * z = y ∨ y + sign true * z = y + 1 ∨
      y + sign true * z = y + 3) then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ∧
    (∀ z : ZMod m, (if (y + sign true * z = y - 1 ∨ y + sign true * z = y ∨
      y + sign true * z = y + 1 ∨ y + sign true * z = y + 3) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ∧
    (∀ z : ZMod m, (if (y + sign false * z = y - 1 ∨ y + sign false * z = y ∨
      y + sign false * z = y + 1 ∨ y + sign false * z = y + 3) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
    y + sign true * (Move.delta Move.bwd : ZMod m) = y - 1 ∧
    y + sign false * (Move.delta Move.fwd : ZMod m) = y - 1 ∧ y + 1 ≠ y := by
  rintro m rfl
  decide

/-- **The step**: a robot on `y`, with robots on `y+1` and `y+3` and every robot on
`y-1, y, y+1, y+3`, has an orientation that moves it to `y - 1`. -/
theorem mvia_step (alg : RingProgram) {n : ℕ} (hn : n = 5)
    (h1 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hX : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (c : Fin alg.robots → ZMod n) (j0 : Fin alg.robots)
    (hall : ∀ j, c j = c j0 - 1 ∨ c j = c j0 ∨ c j = c j0 + 1 ∨ c j = c j0 + 3)
    (ha : ∃ j, c j = c j0 + 1) (hb : ∃ j, c j = c j0 + 3) :
    ∃ o, dest .none alg c o j0 = c j0 - 1 := by
  obtain ⟨fA, fB, fC, dB, dF, -⟩ := mvia_f n hn (c j0)
  obtain ⟨ja, hja⟩ := ha
  obtain ⟨jb, hjb⟩ := hb
  by_cases hm : ∃ j, c j = c j0 - 1
  · have hP : ∀ x, (x = c j0 - 1 ∨ x = c j0 ∨ x = c j0 + 1 ∨ x = c j0 + 3) ↔ ∃ j, c j = x := by
      intro x
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        exacts [hm, ⟨j0, rfl⟩, ⟨ja, hja⟩, ⟨jb, hjb⟩]
      · rintro ⟨j, rfl⟩
        exact hall j
    rcases hX with hI | hI
    · refine ⟨false, ?_⟩
      have hv : view .none c (c j0) false =
          fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
        rw [tower5_view_indicator c _ hP]
        funext z
        exact fC z
      unfold dest
      rw [hv, hI]
      exact dF
    · refine ⟨true, ?_⟩
      have hv : view .none c (c j0) true =
          fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
        rw [tower5_view_indicator c _ hP]
        funext z
        exact fB z
      unfold dest
      rw [hv, hI]
      exact dB
  · have hP : ∀ x, (x = c j0 ∨ x = c j0 + 1 ∨ x = c j0 + 3) ↔ ∃ j, c j = x := by
      intro x
      constructor
      · rintro (rfl | rfl | rfl)
        exacts [⟨j0, rfl⟩, ⟨ja, hja⟩, ⟨jb, hjb⟩]
      · rintro ⟨j, rfl⟩
        rcases hall j with h | h | h | h
        · exact absurd ⟨j, h⟩ hm
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    refine ⟨true, ?_⟩
    have hv : view .none c (c j0) true = fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := by
      rw [tower5_view_indicator c _ hP]
      funext z
      exact fA z
    unfold dest
    rw [hv, h1]
    exact dB

/-- The rank of a start node in the adversary's order: `0` (the tower) first, then `3`, then
`1`. -/
def mviaKey {n : ℕ} (x : ZMod n) : ℕ := if x = 0 then 0 else if x = 3 then 1 else 2

/-- The adversary's round-robin order: the robots sorted by `mviaKey` of their start node. -/
def mviaPi {n k : ℕ} (c : Fin k → ZMod n) : Equiv.Perm (Fin k) :=
  Tuple.sort (fun j => mviaKey (c j))

/-- The number of activations, before round `t`, of the robot of rank `ρ` (round robin on `k`). -/
def mviaN (k t ρ : ℕ) : ℕ := t / k + if ρ < t % k then 1 else 0

/-- Successor step for `mviaN`: the number of activations of the robot of rank `ρ` before round `t + 1` is that before round `t`, plus `1` exactly when `ρ = t % k`, i.e. when `ρ` is the rank activated in round `t`, and is unchanged otherwise. The hypotheses `hk : 0 < k` and `hρ : ρ < k` make the division and remainder in `mviaN` and the rank `ρ` meaningful. -/
theorem mviaN_succ (k t ρ : ℕ) (hk : 0 < k) (hρ : ρ < k) :
    mviaN k (t + 1) ρ = mviaN k t ρ + if ρ = t % k then 1 else 0 := by
  have hm := Nat.mod_lt t hk
  have hd := Nat.div_add_mod t k
  unfold mviaN
  by_cases hc : t % k + 1 < k
  · obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hk).2
      (⟨by omega, hc⟩ : t % k + 1 + k * (t / k) = t + 1 ∧ t % k + 1 < k)
    rw [h1, h2]
    split_ifs <;> omega
  · obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hk).2
      (⟨by rw [Nat.mul_add_one]; omega, hk⟩ : 0 + k * (t / k + 1) = t + 1 ∧ 0 < k)
    rw [h1, h2]
    split_ifs <;> omega

/-- The positions of the adversary's run: every activation moves a robot one node back. -/
def mviaPos {n k : ℕ} (c : Fin k → ZMod n) (t : ℕ) (j : Fin k) : ZMod n :=
  c j - ((mviaN k t ((mviaPi c).symm j).val : ℕ) : ZMod n)

/-- At round `0` no robot has been activated yet, so `mviaN k 0 ρ = 0` for every rank and the adversary position `mviaPos c 0` is the starting configuration `c` itself. -/
theorem mviaPos_zero {n k : ℕ} (c : Fin k → ZMod n) : mviaPos c 0 = c := by
  funext j
  simp [mviaPos, mviaN]

/-- One-step update of the adversary position: `mviaPos c (t + 1) j` is `mviaPos c t j - 1` when the rank of `j` under `mviaPi c`, namely `((mviaPi c).symm j).val`, equals `t % k`, i.e. when `j` is the robot activated in round `t`, and is `mviaPos c t j` otherwise. The hypothesis `hk : 0 < k` is needed for the successor step `mviaN_succ`. -/
theorem mviaPos_succ {n k : ℕ} (hk : 0 < k) (c : Fin k → ZMod n) (t : ℕ) (j : Fin k) :
    mviaPos c (t + 1) j =
      mviaPos c t j - if ((mviaPi c).symm j).val = t % k then 1 else 0 := by
  unfold mviaPos
  rw [mviaN_succ k t _ hk ((mviaPi c).symm j).isLt]
  push_cast
  ring

/-- Closed form for the adversary position: `mviaPos c t j` is the starting node `c j` minus `t / k` (one backward step per full round, for every robot) minus `1` more when the rank of `j` under `mviaPi c`, namely `((mviaPi c).symm j).val`, is `< t % k`, i.e. when `j` has already been activated in the current partial round. The counts are cast to `ZMod n`. -/
theorem mviaPos_eq {n k : ℕ} (c : Fin k → ZMod n) (t : ℕ) (j : Fin k) :
    mviaPos c t j = c j - ((t / k : ℕ) : ZMod n) -
      if ((mviaPi c).symm j).val < t % k then 1 else 0 := by
  unfold mviaPos mviaN
  push_cast
  ring

set_option synthInstance.maxSize 4096 in
/-- Finite fact: a robot keeps to `y-1, y, y+1, y+3` (`y` the mover's node). -/
theorem mvia_g : ∀ m, m = 5 → ∀ u a b : ZMod m, ∀ d : Bool,
    (a = 0 ∨ a = 1 ∨ a = 3) → (b = 0 ∨ b = 1 ∨ b = 3) →
    (mviaKey b < mviaKey a → d = true) → (mviaKey a < mviaKey b → d = false) →
    (b - u - (if d then 1 else 0) = a - u - 1 ∨ b - u - (if d then 1 else 0) = a - u ∨
      b - u - (if d then 1 else 0) = a - u + 1 ∨ b - u - (if d then 1 else 0) = a - u + 3) := by
  rintro m rfl
  decide

set_option synthInstance.maxSize 4096 in
/-- Finite fact: the nodes `y+1` and `y+3` are occupied by another group. -/
theorem mvia_e : ∀ m, m = 5 → ∀ u a : ZMod m, (a = 0 ∨ a = 1 ∨ a = 3) →
    ((mviaKey (0 : ZMod m) ≠ mviaKey a ∧
        (0 : ZMod m) - u - (if mviaKey (0 : ZMod m) < mviaKey a then 1 else 0) = a - u + 1) ∨
      (mviaKey (1 : ZMod m) ≠ mviaKey a ∧
        (1 : ZMod m) - u - (if mviaKey (1 : ZMod m) < mviaKey a then 1 else 0) = a - u + 1) ∨
      (mviaKey (3 : ZMod m) ≠ mviaKey a ∧
        (3 : ZMod m) - u - (if mviaKey (3 : ZMod m) < mviaKey a then 1 else 0) = a - u + 1)) ∧
    ((mviaKey (0 : ZMod m) ≠ mviaKey a ∧
        (0 : ZMod m) - u - (if mviaKey (0 : ZMod m) < mviaKey a then 1 else 0) = a - u + 3) ∨
      (mviaKey (1 : ZMod m) ≠ mviaKey a ∧
        (1 : ZMod m) - u - (if mviaKey (1 : ZMod m) < mviaKey a then 1 else 0) = a - u + 3) ∨
      (mviaKey (3 : ZMod m) ≠ mviaKey a ∧
        (3 : ZMod m) - u - (if mviaKey (3 : ZMod m) < mviaKey a then 1 else 0) = a - u + 3)) := by
  rintro m rfl
  decide

/-- **The shape**: when robot `j0` (rank `t mod k`) is activated in round `t`, every robot is
on `y-1, y, y+1, y+3` and `y+1`, `y+3` are occupied (`y` the node of `j0`). -/
theorem mvia_shape {n k : ℕ} (hn : n = 5) (hk : 0 < k) (c : Fin k → ZMod n)
    (hall : ∀ j, c j = 0 ∨ c j = 1 ∨ c j = 3) (r b1 c3 : Fin k) (hr : c r = 0) (hb1 : c b1 = 1)
    (hc3 : c c3 = 3) (t : ℕ) (j0 : Fin k) (hj0 : mviaPi c ⟨t % k, Nat.mod_lt t hk⟩ = j0) :
    (∀ j, mviaPos c t j = mviaPos c t j0 - 1 ∨ mviaPos c t j = mviaPos c t j0 ∨
      mviaPos c t j = mviaPos c t j0 + 1 ∨ mviaPos c t j = mviaPos c t j0 + 3) ∧
    (∃ j, mviaPos c t j = mviaPos c t j0 + 1) ∧ (∃ j, mviaPos c t j = mviaPos c t j0 + 3) := by
  have hρ0 : (mviaPi c).symm j0 = ⟨t % k, Nat.mod_lt t hk⟩ := by
    rw [← hj0, Equiv.symm_apply_apply]
  have hmono : Monotone ((fun j => mviaKey (c j)) ∘ mviaPi c) := Tuple.monotone_sort _
  have hlt : ∀ j, mviaKey (c j) < mviaKey (c j0) → ((mviaPi c).symm j).val < t % k := by
    intro j h
    by_contra hh
    have hle : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) ≤ (mviaPi c).symm j := by
      show t % k ≤ ((mviaPi c).symm j).val
      omega
    have := hmono hle
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hj0] at this
    omega
  have hgt : ∀ j, mviaKey (c j0) < mviaKey (c j) → ¬ ((mviaPi c).symm j).val < t % k := by
    intro j h hh
    have hle : (mviaPi c).symm j ≤ (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) := by
      show ((mviaPi c).symm j).val ≤ t % k
      omega
    have := hmono hle
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hj0] at this
    omega
  have hy : mviaPos c t j0 = c j0 - ((t / k : ℕ) : ZMod n) := by
    rw [mviaPos_eq, hρ0]
    simp
  have hd : ∀ j, ∃ d : Bool, mviaPos c t j = c j - ((t / k : ℕ) : ZMod n) - (if d then 1 else 0) ∧
      (mviaKey (c j) < mviaKey (c j0) → d = true) ∧
      (mviaKey (c j0) < mviaKey (c j) → d = false) := by
    intro j
    refine ⟨decide (((mviaPi c).symm j).val < t % k), ?_, ?_, ?_⟩
    · rw [mviaPos_eq]
      simp only [decide_eq_true_eq]
    · intro h
      exact decide_eq_true (hlt j h)
    · intro h
      exact decide_eq_false (hgt j h)
  have hne : ∀ j, mviaKey (c j) ≠ mviaKey (c j0) → mviaPos c t j =
      c j - ((t / k : ℕ) : ZMod n) - (if mviaKey (c j) < mviaKey (c j0) then 1 else 0) := by
    intro j hj
    obtain ⟨d, hpd, hd1, hd2⟩ := hd j
    rw [hpd]
    rcases Nat.lt_or_gt_of_ne hj with h | h
    · rw [hd1 h]
      simp [h]
    · rw [hd2 h]
      simp [Nat.not_lt.mpr h.le]
  refine ⟨fun j => ?_, ?_, ?_⟩
  · obtain ⟨d, hpd, hd1, hd2⟩ := hd j
    rw [hpd, hy]
    exact mvia_g n hn _ (c j0) (c j) d (hall j0) (hall j) hd1 hd2
  · obtain ⟨he, -⟩ := mvia_e n hn ((t / k : ℕ) : ZMod n) (c j0) (hall j0)
    rw [hy]
    rcases he with ⟨hk', he⟩ | ⟨hk', he⟩ | ⟨hk', he⟩
    · exact ⟨r, by rw [hne r (by rw [hr]; exact hk'), hr]; exact he⟩
    · exact ⟨b1, by rw [hne b1 (by rw [hb1]; exact hk'), hb1]; exact he⟩
    · exact ⟨c3, by rw [hne c3 (by rw [hc3]; exact hk'), hc3]; exact he⟩
  · obtain ⟨-, he⟩ := mvia_e n hn ((t / k : ℕ) : ZMod n) (c j0) (hall j0)
    rw [hy]
    rcases he with ⟨hk', he⟩ | ⟨hk', he⟩ | ⟨hk', he⟩
    · exact ⟨r, by rw [hne r (by rw [hr]; exact hk'), hr]; exact he⟩
    · exact ⟨b1, by rw [hne b1 (by rw [hb1]; exact hk'), hb1]; exact he⟩
    · exact ⟨c3, by rw [hne c3 (by rw [hc3]; exact hk'), hc3]; exact he⟩

/-- Round robin in the order `π`. -/
def mviaSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {π ⟨t % k, Nat.mod_lt t hk⟩}

/-- The round-robin schedule `mviaSched k hk π` is allowed under `axes` when `hs : axes.scheduler = .sequential` and `ho : axes.order = .roundRobin`: in each round `t` it activates exactly the single robot `π ⟨t % k, Nat.mod_lt t hk⟩`, and every robot occurs in this order, so the schedule is sequential, fair and round-robin. The hypothesis `hk : 0 < k` makes the residue `t % k` a valid index. -/
theorem mviaSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (mviaSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [mviaSched, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [mviaSched, hj]

/-- The adversary's orientation: one that moves the robot one node back. -/
noncomputable def mviaOr (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) : Bool :=
  Classical.epsilon (fun o => dest .none alg c o j = c j - 1)

/-- **The 5-ring tower start, the pair robots step away: InnerAcross** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_moveA_innerAcross
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hEs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hI1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .stay) (hI2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hX : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  -- `h3`, `h2`, `hEs`, `hI1`, `hI2` are not needed (see the proof note above).
  have _unused := And.intro h3 (And.intro h2 (And.intro hEs (And.intro hI1 hI2)))
  classical
  obtain ⟨hall, ⟨r, _i0, _hri, hr, _hi0⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  set c := w.start alg.robots with hc
  have hsh := fun t => mvia_shape h5 hk c hall r b1 c3 hr hb1 hc3 t _ rfl
  have hor : ∀ t, dest .none alg (mviaPos c t) (mviaOr alg (mviaPos c t)
      (mviaPi c ⟨t % alg.robots, Nat.mod_lt t hk⟩)) (mviaPi c ⟨t % alg.robots, Nat.mod_lt t hk⟩) =
      mviaPos c t (mviaPi c ⟨t % alg.robots, Nat.mod_lt t hk⟩) - 1 := fun t =>
    Classical.epsilon_spec (mvia_step alg h5 h1 hX (mviaPos c t) _ (hsh t).1 (hsh t).2.1 (hsh t).2.2)
  refine ⟨⟨mviaPos c, mviaSched alg.robots hk (mviaPi c), fun t j => mviaOr alg (mviaPos c t) j,
    mviaPos_zero c, ?_, ?_, mviaSched_allows axes hs ho _ hk _⟩, ?_⟩
  · intro t j hj
    simp only [mviaSched, Set.mem_singleton_iff] at hj
    subst hj
    rw [hm, hor t, mviaPos_succ hk, Equiv.symm_apply_apply]
    simp
  · intro t j hj
    simp only [mviaSched, Set.mem_singleton_iff] at hj
    have hne : ¬ ((mviaPi c).symm j).val = t % alg.robots := by
      intro h
      apply hj
      rw [← Equiv.apply_symm_apply (mviaPi c) j]
      exact congrArg _ (Fin.ext h)
    rw [mviaPos_succ hk]
    simp [hne]
  · apply not_gathers_of_forall
    intro t hg
    obtain ⟨j, hj⟩ := (hsh t).2.1
    have : mviaPos c t j = mviaPos c t (mviaPi c ⟨t % alg.robots, Nat.mod_lt t hk⟩) :=
      hg j (mviaPi c ⟨t % alg.robots, Nat.mod_lt t hk⟩)
    rw [hj] at this
    exact (mvia_f w.n h5 _).2.2.2.2.2 this

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
