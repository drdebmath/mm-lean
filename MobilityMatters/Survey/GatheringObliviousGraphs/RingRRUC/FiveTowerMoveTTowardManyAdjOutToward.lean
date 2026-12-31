module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start, pair robots toward, hole-neighbours step out: case Toward (far robots can step toward the hole)

Piece of hub task 1540 (`RingRRUC.fiveTower_moveT_towardManyAdjOut`, via 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Known rule values: `V1 = {0,1,3}` fwd and `V2 = {0,2,4}` bwd (pair robots on `0`, `1` always cross to the partner), `V3 = {0,2,3}` moves (the robot on `3` of `{0,1,3}` steps to `2` or `4`, adversary's choice), `M1 = {0,2,3,4}` bwd and `M4 = {0,1,2,3}` fwd (in a four-node configuration a robot next to the hole always steps OUT, to the far node beside it).  Further views: `M2 = {0,1,3,4}`, `M3 = {0,1,2,4}` (far robot, two steps from the hole: `M2`/fwd and `M3`/bwd step toward the hole); three consecutive nodes: middle view `{0,1,4}`, end views `{0,1,2}` and `{0,3,4}` (`{0,1,2}`/bwd and `{0,3,4}`/fwd step OUT of the block, `{0,1,2}`/fwd and `{0,3,4}`/bwd step IN, onto the middle node).

Case: a far robot (two steps from the hole of a four-node configuration) can step toward the hole (`move M2 = fwd` or `move M3 = bwd`).  EXPLICIT ADVERSARY (found by search, checked by hand for every team): every activated robot moves `+1` (one step forward on the ring) at every activation, so the configuration rotates by `+1` each round and is never gathered.  Order π: the `a-1` first robots on `0`, then one robot `T1` on `3`, then the last robot on `0`, then all `b` robots on `1`, then the other `c-1` robots on `3` (a, b, c the start counts).  Round 1 (views are translation invariant, so round `r` is round 1 shifted by `r`): (i) the `a-1` robots on `0` see `{0,1,3}` with orientation `true`, move fwd to `1`; (ii) `T1` on `3` of `{0,1,3}` sees symmetric `V3`, moves; pick the orientation that sends it to `4` (if `move V3 = fwd` take `true`, else `false`); configuration `{0,1,3,4}`, hole `2`; (iii) the last robot on `0` is a far robot (hole at `+2`): orientation `true` sees `M2`, if `move M2 = fwd` it goes to `1`; else orientation `false` sees `M3 = bwd` and goes to `1`; node `0` empties, configuration `{1,3,4}` ({x,x+1,x+3} type); (iv) the first robot on `1` sees symmetric `V3`, moves to `2` (orientation as in ii); then `{1,2,3,4}`, hole `0`, the other robots on `1` are hole-neighbours and step out to `2` (orientation `false`: view `M1` bwd, i.e. `+1`); (v) the `c-1` robots on `3` are far robots (hole at `+2`), go to `4` as in (iii).  End of round 1: `a` on `1`, `b` on `2`, `c` on `4` = the start shifted by `+1`.  Closed form: `pos t j = start j + (number of activations of j before t)`, never gathered (always at least three occupied nodes).  Search check: `python3 ownscratch/lane1/t1540/tr.py 0 -1 2,1,2 3,1,3 2,2,2` prints these cycles.  Patterns: `RingRRUC/FiveTowerMoveTTowardManyFarToward.lean` (helpers `ftwM`, `ftwPos`, `ftw_idx`, `ftw_view`, `ftw_dest`: RR execution with a monotone class order and closed-form positions; copy and adapt, do not import if it inflates the closure), `RingRRUC/FullTower.lean`.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutToward` | PROVED (case lemma) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The activation slot of step `t` in a cyclic order on `Fin k`: `t % k`, with `hk` supplying the positivity needed for `Fin` membership. -/
def ftAdjOutIndex {k : ℕ} (hk : 0 < k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt _ hk⟩

/-- How many times robot `j` has been activated before step `t` under the cyclic order `π`: one for each completed round (`t / k`), plus one more when `j`'s position `(π.symm j).val` in the order has already been reached in the current round (`(π.symm j).val < t % k`). -/
def ftAdjOutMoves {k : ℕ} (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) : ℕ :=
  t / k + if (π.symm j).val < t % k then 1 else 0

/-- Stepping from `t` to `t + 1` increases `ftAdjOutMoves π · j` by `1` exactly when `j` is the robot activated at step `t`, i.e. `j = π (ftAdjOutIndex hk t)`, and leaves it unchanged otherwise. -/
private theorem ftAdjOutMoves_succ {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) :
    ftAdjOutMoves π (t + 1) j =
      ftAdjOutMoves π t j + if j = π (ftAdjOutIndex hk t) then 1 else 0 := by
  have ht : t + 1 = (t % k + 1) + k * (t / k) := by
    have h := Nat.mod_add_div t k
    omega
  have hm : (t + 1) % k = (t % k + 1) % k := by
    rw [ht, Nat.add_mod]
    simp
  have hd : (t + 1) / k = (t % k + 1) / k + t / k := by
    rw [ht]
    rw [Nat.add_mul_div_left]
    exact hk
  have hj : j = π (ftAdjOutIndex hk t) ↔ (π.symm j).val = t % k := by
    constructor
    · rintro rfl
      simp [ftAdjOutIndex]
    · intro h
      have he : π.symm j = ftAdjOutIndex hk t := Fin.ext h
      rw [← he, π.apply_symm_apply]
  simp only [ftAdjOutMoves, hm, hd, hj]
  by_cases h : t % k + 1 < k
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · have he : t % k + 1 = k := by
      have := Nat.mod_lt t hk
      omega
    have hkk : k / k = 1 := Nat.div_self hk
    rw [he, Nat.mod_self, hkk]
    have hjk := (π.symm j).isLt
    split_ifs <;> omega

/-- The start node on the 5-ring of a robot in class `u : Fin 6`: `0` for classes `0` and `2`, `1` for classes `3` and `4`, and `3` for the remaining classes `1` and `5`. -/
def ftAdjOutOrigin (u : Fin 6) : ZMod 5 :=
  if u = 0 ∨ u = 2 then 0 else if u = 3 ∨ u = 4 then 1 else 3

/-- The set of occupied nodes, relative to the active robot, when the active robot belongs to class `u`: `{0, 1, 3}` for `u < 2`, `{0, 1, 3, 4}` for `u = 2`, `{1, 3, 4}` for `u = 3`, and `{1, 2, 3, 4}` for `u ≥ 4`. -/
def ftAdjOutNodes (u : Fin 6) : Finset (ZMod 5) :=
  if u < 2 then {0, 1, 3}
  else if u = 2 then {0, 1, 3, 4}
  else if u = 3 then {1, 3, 4}
  else {1, 2, 3, 4}

/-- Robot `j`'s position at the moment just before the activation indexed by `r`, relative to the round's starting configuration `s` and the cyclic order `π`: `s j`, shifted by `+1` if `j` has already been activated in this round (`π.symm j < r`). -/
def ftAdjOutRelative {k : ℕ} (s : Fin k → ZMod 5) (π : Equiv.Perm (Fin k))
    (r : Fin k) (j : Fin k) : ZMod 5 :=
  s j + if π.symm j < r then 1 else 0

/-- The relative position of a robot in class `v` is always among the occupied nodes of the active robot's class `u`. The three hypotheses say when the shift `done` is forced: a robot with `v < u` must already have moved (`done = true`), one with `u < v` must not yet have moved (`done = false`), and a robot in the same class as the active robot is unshifted when the class is `1`, `2` or `3` (the singleton classes). -/
private theorem ftAdjOutPossible :
    ∀ (u v : Fin 6) (done : Bool),
      (v < u → done = true) →
      (u < v → done = false) →
      (v = u → (v = 1 ∨ v = 2 ∨ v = 3) → done = false) →
      ftAdjOutOrigin v + (if done then 1 else 0) ∈ ftAdjOutNodes u := by
  decide

/-- Every node `z` in `ftAdjOutNodes u` is accounted for by one of four relative positions determined by `u`, or, when `u < 5`, by the node `3`: the active robot's own origin, the class-`2` robot's origin shifted by `1` if `2 < u`, the class-`3` robot's origin `1` shifted by `1` if `3 < u`, and the class-`1` robot's origin `3` shifted by `1` if `1 < u`. -/
private theorem ftAdjOutWitness :
    ∀ (u : Fin 6) (z : ZMod 5), z ∈ ftAdjOutNodes u →
      z = ftAdjOutOrigin u ∨
      z = (if 2 < u then 1 else 0) ∨
      z = 1 + (if 3 < u then 1 else 0) ∨
      z = 3 + (if 1 < u then 1 else 0) ∨
      (u < 5 ∧ z = 3) := by
  decide

/-- At activation `r` of the cyclic order `π`, the relative configuration `ftAdjOutRelative s π r` occupies exactly `ftAdjOutNodes (g (π r))`: every robot's relative position lies in that set, every node of that set is hit by some robot, and the active robot `π r` itself is still at its start `ftAdjOutOrigin (g (π r))`. The hypotheses are: `g` is monotone along `π` (`hmono`), `s` is the start determined by `g` (`hs`), classes `1`, `2` and `3` are singletons (`huniq`), and `A`, `B`, `C`, `D` are representatives of classes `2`, `3`, `1` and `5` respectively. -/
private theorem ftAdjOutSnapshot {k : ℕ} (s : Fin k → ZMod 5) (g : Fin k → Fin 6)
    (π : Equiv.Perm (Fin k)) (hmono : Monotone (g ∘ π))
    (hs : ∀ j, s j = ftAdjOutOrigin (g j))
    (huniq : ∀ i j, g i = g j → (g i = 1 ∨ g i = 2 ∨ g i = 3) → i = j)
    (A B C D : Fin k) (hA : g A = 2) (hB : g B = 3) (hC : g C = 1) (hD : g D = 5)
    (r : Fin k) :
    (∀ j, ftAdjOutRelative s π r j ∈ ftAdjOutNodes (g (π r))) ∧
    (∀ z ∈ ftAdjOutNodes (g (π r)), ∃ j, ftAdjOutRelative s π r j = z) ∧
    ftAdjOutRelative s π r (π r) = ftAdjOutOrigin (g (π r)) := by
  have hbefore (j : Fin k) (h : g j < g (π r)) : π.symm j < r := by
    by_contra hn
    have hh := hmono (le_of_not_gt hn : r ≤ π.symm j)
    simp only [Function.comp, Equiv.apply_symm_apply] at hh
    exact (not_lt_of_ge hh) h
  have hafter (j : Fin k) (h : g (π r) < g j) : ¬ π.symm j < r := by
    intro hj
    have hh := hmono (le_of_lt hj)
    simp only [Function.comp, Equiv.apply_symm_apply] at hh
    exact (not_lt_of_ge hh) h
  have hsame (j : Fin k) (h : g j = g (π r))
      (hj : g j = 1 ∨ g j = 2 ∨ g j = 3) : ¬ π.symm j < r := by
    rw [huniq j (π r) h hj, π.symm_apply_apply]
    exact lt_irrefl r
  have hfixed (j : Fin k) (hj : g j = 1 ∨ g j = 2 ∨ g j = 3) :
      ftAdjOutRelative s π r j =
        ftAdjOutOrigin (g j) + (if g j < g (π r) then 1 else 0) := by
    have hiff : π.symm j < r ↔ g j < g (π r) := by
      refine ⟨?_, hbefore j⟩
      intro h
      rcases lt_trichotomy (g j) (g (π r)) with hlt | he | hgt
      · exact hlt
      · exact (hsame j he hj h).elim
      · exact (hafter j hgt h).elim
    simp [ftAdjOutRelative, hs j, hiff]
  have hactive : ftAdjOutRelative s π r (π r) = ftAdjOutOrigin (g (π r)) := by
    simp [ftAdjOutRelative, hs (π r)]
  refine ⟨?_, ?_, hactive⟩
  · intro j
    by_cases hd : π.symm j < r
    · have hh := ftAdjOutPossible (g (π r)) (g j) true (fun _ => rfl)
          (fun h => (hafter j h hd).elim) (fun h hj => (hsame j h hj hd).elim)
      simpa [ftAdjOutRelative, hs j, hd] using hh
    · have hh := ftAdjOutPossible (g (π r)) (g j) false
          (fun h => (hd (hbefore j h)).elim) (fun _ => rfl) (fun _ _ => rfl)
      simpa [ftAdjOutRelative, hs j, hd] using hh
  · intro z hz
    rcases ftAdjOutWitness (g (π r)) z hz with h | h | h | h | ⟨hlt, h⟩
    · exact ⟨π r, hactive.trans h.symm⟩
    · refine ⟨A, ?_⟩
      rw [hfixed A (Or.inr (Or.inl hA)), hA]
      change (0 : ZMod 5) + (if (2 : Fin 6) < g (π r) then 1 else 0) = z
      simpa only [zero_add] using h.symm
    · refine ⟨B, ?_⟩
      rw [hfixed B (Or.inr (Or.inr hB)), hB]
      exact h.symm
    · refine ⟨C, ?_⟩
      rw [hfixed C (Or.inl hC), hC]
      exact h.symm
    · have hd : g (π r) < g D := by simpa only [hD] using hlt
      refine ⟨D, ?_⟩
      rw [ftAdjOutRelative, ite_eq_right (hafter D hd), hs D, hD, add_zero]
      exact h.symm

/-- For every class `u`, some orientation `o : Bool` makes the robot's move a step of `+1` in the `o`-frame: `sign o * (alg.move 5 …).delta = 1`, where the view is the occupancy of `ftAdjOutNodes u` seen from `ftAdjOutOrigin u` with orientation `o`. The hypotheses fix the rule values on the relevant views: `h1` (`{0,1,3}` goes forward), `h3` (`{0,2,3}` does not stay), `hA1` (`{0,2,3,4}` goes backward) and `htw` (one of the two far-robot views `{0,1,3,4}` forward or `{0,1,2,4}` backward). -/
private theorem ftAdjOutRule (alg : RingProgram) (u : Fin 6)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hA1 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (htw : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) :
    ∃ o : Bool, sign o *
      (alg.move 5 (fun z => if ftAdjOutOrigin u + sign o * z ∈ ftAdjOutNodes u then 1 else 0)).delta =
      (1 : ZMod 5) := by
  let v (o : Bool) (z : ZMod 5) : ℕ :=
    if ftAdjOutOrigin u + sign o * z ∈ ftAdjOutNodes u then 1 else 0
  change ∃ o : Bool, sign o * (alg.move 5 (v o)).delta = (1 : ZMod 5)
  have hu : u = 0 ∨ (u = 1 ∨ u = 3) ∨ (u = 2 ∨ u = 5) ∨ u = 4 :=
    (by decide : ∀ i : Fin 6, i = 0 ∨ (i = 1 ∨ i = 3) ∨ (i = 2 ∨ i = 5) ∨ i = 4) u
  rcases hu with hu | hu | hu | hu
  · have hv : v true = (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) := by
      unfold v
      rw [hu]
      exact funext (by decide)
    refine ⟨true, ?_⟩
    rw [hv, h1]
    decide
  · let V : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0
    have hv (o : Bool) : v o = V := by
      unfold v V
      rcases hu with h | h <;> rw [h] <;> cases o <;> exact funext (by decide)
    change alg.move 5 V ≠ .stay at h3
    cases hmove : alg.move 5 V with
    | stay => exact (h3 hmove).elim
    | fwd =>
        refine ⟨true, ?_⟩
        rw [hv true, hmove]
        decide
    | bwd =>
        refine ⟨false, ?_⟩
        rw [hv false, hmove]
        decide
  · rcases htw with hmove | hmove
    · have hv : v true = (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
        unfold v
        rcases hu with h | h <;> rw [h] <;> exact funext (by decide)
      refine ⟨true, ?_⟩
      rw [hv, hmove]
      decide
    · have hv : v false = (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
        unfold v
        rcases hu with h | h <;> rw [h] <;> exact funext (by decide)
      refine ⟨false, ?_⟩
      rw [hv, hmove]
      decide
  · have hv : v false = (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
      unfold v
      rw [hu]
      exact funext (by decide)
    refine ⟨false, ?_⟩
    rw [hv, hA1]
    decide

/-- Translating a relative configuration by `x` does not change the active robot's move: if every `q j` lies in `S` (`hall`), every `z ∈ S` is attained (`hex`), robot `a` sits at `d` (`ha : q a = d`), and the move from the view of `S` seen from `d` with orientation `o` is `+1` (`hmove`), then `dest` sends robot `a` from `x + q a` to `x + q a + 1`. -/
private theorem ftAdjOutDest (alg : RingProgram) (q : Fin alg.robots → ZMod 5)
    (x d : ZMod 5) (S : Finset (ZMod 5)) (a : Fin alg.robots) (o : Bool)
    (hall : ∀ j, q j ∈ S) (hex : ∀ z ∈ S, ∃ j, q j = z) (ha : q a = d)
    (hmove : sign o * (alg.move 5 (fun z => if d + sign o * z ∈ S then 1 else 0)).delta =
      (1 : ZMod 5)) :
    dest .none alg (fun j => x + q j) o a = x + q a + 1 := by
  have hv : view .none (fun j => x + q j) (x + d) o =
      fun z => if d + sign o * z ∈ S then 1 else 0 := by
    funext z
    show min (count (fun j => x + q j) (x + d + sign o * z)) 1 = _
    split_ifs with h
    · obtain ⟨j, hj⟩ := hex _ h
      have hp : 0 < count (fun j => x + q j) (x + d + sign o * z) :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change x + q j = x + d + sign o * z
          rw [hj, add_assoc]⟩⟩
      omega
    · have hz : count (fun j => x + q j) (x + d + sign o * z) = 0 := by
        unfold count
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hj
        change x + q j = x + d + sign o * z at hj
        have he : q j = d + sign o * z := by linear_combination hj
        exact h (he ▸ hall j)
      simp [hz]
  show x + q a + sign o * (alg.move 5 (view .none (fun j => x + q j) (x + q a) o)).delta =
    x + q a + 1
  rw [ha, hv, hmove]

/-- Case lemma for the 5-ring tower start: under no multiplicity detection, a sequential round-robin scheduler, and the stated start (every robot on `0`, `1` or `3`; at least two on `0` and at least two on `3`; at least one on `1`) on the 5-ring, together with the rule values `h1`, `h2`, `h3`, `hA1`, `hA4` and `htw` (in particular the far-robot case `htw`), there is an execution whose positions never gather: `¬ Gathers e.pos`. The execution is the rotating adversary in which every activated robot steps by `+1`. -/
theorem fiveTower_moveT_towardManyAdjOutToward (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (htw : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn₀, start⟩
  change n = 5 at h5
  subst n
  obtain ⟨hall, ⟨A, -, -, hAz, -⟩, ⟨B, hBz⟩, -⟩ := hn
  obtain ⟨C, D, hCD, hCz, hDz⟩ := hc
  let s := start alg.robots
  change ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3 at hall
  change s A = 0 at hAz
  change s B = 1 at hBz
  change s C = 3 at hCz
  change s D = 3 at hDz
  have hk : 0 < alg.robots := Fin.pos C
  have h30 : (3 : ZMod 5) ≠ 0 := by decide
  have h31 : (3 : ZMod 5) ≠ 1 := by decide
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  have hAC : A ≠ C := by
    intro h
    subst A
    exact h30 (hCz.symm.trans hAz)
  have hBC : B ≠ C := by
    intro h
    subst B
    exact h31 (hCz.symm.trans hBz)
  let g : Fin alg.robots → Fin 6 := fun j =>
    if j = C then 1 else if s j = 0 then (if j = A then 2 else 0)
    else if s j = 1 then (if j = B then 3 else 4) else 5
  have hAg : g A = 2 := by simp [g, hAC, hAz]
  have hBg : g B = 3 := by simp [g, hBC, hBz, h10]
  have hCg : g C = 1 := by simp [g]
  have hDg : g D = 5 := by simp [g, Ne.symm hCD, hDz, h30, h31]
  have hstart (j : Fin alg.robots) : s j = ftAdjOutOrigin (g j) := by
    by_cases hj : j = C
    · subst j
      rw [hCg]
      exact hCz
    · rcases hall j with hz | hz | hz
      · by_cases h : j = A
        · subst j
          rw [hAg]
          exact hAz
        · rw [show g j = 0 by simp [g, hj, hz, h]]
          exact hz
      · by_cases h : j = B
        · subst j
          rw [hBg]
          exact hBz
        · rw [show g j = 4 by simp [g, hj, hz, h10, h]]
          exact hz
      · rw [show g j = 5 by simp [g, hj, hz, h30, h31]]
        exact hz
  have hsingle (j : Fin alg.robots) :
      (g j = 1 → j = C) ∧ (g j = 2 → j = A) ∧ (g j = 3 → j = B) := by
    dsimp only [g]
    split_ifs <;> simp_all
  have huniq (i j : Fin alg.robots) (hij : g i = g j)
      (hi : g i = 1 ∨ g i = 2 ∨ g i = 3) : i = j := by
    rcases hi with hi | hi | hi
    · exact ((hsingle i).1 hi).trans ((hsingle j).1 (hij.symm.trans hi)).symm
    · exact ((hsingle i).2.1 hi).trans ((hsingle j).2.1 (hij.symm.trans hi)).symm
    · exact ((hsingle i).2.2 hi).trans ((hsingle j).2.2 (hij.symm.trans hi)).symm
  let π := Tuple.sort g
  let p (t : ℕ) (j : Fin alg.robots) : ZMod 5 := s j + (ftAdjOutMoves π t j : ZMod 5)
  have hp (t : ℕ) : p t = fun j =>
      ((t / alg.robots : ℕ) : ZMod 5) + ftAdjOutRelative s π (ftAdjOutIndex hk t) j := by
    funext j
    change s j + (((t / alg.robots) +
      (if (π.symm j).val < t % alg.robots then 1 else 0) : ℕ) : ZMod 5) =
      ((t / alg.robots : ℕ) : ZMod 5) +
        (s j + if (π.symm j).val < t % alg.robots then 1 else 0)
    rw [Nat.cast_add]
    split_ifs <;> simp <;> ring
  have hnext (t : ℕ) (j : Fin alg.robots) :
      p (t + 1) j = p t j + if j = π (ftAdjOutIndex hk t) then 1 else 0 := by
    dsimp only [p]
    rw [ftAdjOutMoves_succ hk π t j, Nat.cast_add, ← add_assoc]
    split_ifs <;> simp
  have hadv (t : ℕ) :
      ∃ o : Bool, dest .none alg (p t) o (π (ftAdjOutIndex hk t)) =
        p t (π (ftAdjOutIndex hk t)) + 1 := by
    let r := ftAdjOutIndex hk t
    obtain ⟨hsub, hcover, ha⟩ :=
      ftAdjOutSnapshot s g π (Tuple.monotone_sort g) hstart huniq A B C D hAg hBg hCg hDg r
    obtain ⟨o, hmove⟩ := ftAdjOutRule alg (g (π r)) h1 h3 hA1 htw
    refine ⟨o, ?_⟩
    rw [hp t]
    exact ftAdjOutDest alg (ftAdjOutRelative s π r) _ _ _ (π r) o hsub hcover ha hmove
  refine ⟨{ pos := p
            active := fun t => {π (ftAdjOutIndex hk t)}
            orient := fun t _ => Classical.choose (hadv t)
            start := ?_
            step_active := ?_
            step_idle := ?_
            sched := ?_ }, ?_⟩
  · funext j
    change s j + (ftAdjOutMoves π 0 j : ZMod 5) = s j
    simp [ftAdjOutMoves]
  · intro t j hj
    have hj' : j = π (ftAdjOutIndex hk t) := hj
    subst j
    rw [hm, hnext, ite_eq_left rfl]
    exact (Classical.choose_spec (hadv t)).symm
  · intro t j hj
    have hj' : j ≠ π (ftAdjOutIndex hk t) := fun h => hj (Set.mem_singleton_iff.mpr h)
    rw [hnext, ite_eq_right hj', add_zero]
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, fun a t => ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩⟩,
      ⟨π, fun t j htj => ?_⟩⟩
    · have := Nat.le_mul_of_pos_left t hk
      omega
    · have hi : ftAdjOutIndex hk (alg.robots * t + (π.symm a).val) = π.symm a :=
        Fin.ext (by simp [ftAdjOutIndex, Nat.mod_eq_of_lt (π.symm a).isLt])
      show a = π (ftAdjOutIndex hk (alg.robots * t + (π.symm a).val))
      rw [hi, π.apply_symm_apply]
    · show ({π (ftAdjOutIndex hk t)} : Set (Fin alg.robots)) = {π j}
      rw [show ftAdjOutIndex hk t = j from Fin.ext htj]
  · apply not_gathers_of_forall
    intro t hg
    have he : p t C = p t A := hg C A
    rw [hp t] at he
    have he' : ftAdjOutRelative s π (ftAdjOutIndex hk t) C =
        ftAdjOutRelative s π (ftAdjOutIndex hk t) A := add_left_cancel he
    rw [ftAdjOutRelative, ftAdjOutRelative, hCz, hAz] at he'
    split_ifs at he' <;> (revert he'; decide)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
