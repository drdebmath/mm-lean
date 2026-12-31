module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjOutEndOutFarStay
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# The 5-ring tower start, pair robots toward, hole-neighbours step out: case EndOut (no far robot steps toward, an end of three consecutive can step out)

Piece of hub task 1540 (`RingRRUC.fiveTower_moveT_towardManyAdjOut`, via 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Known rule values: `V1 = {0,1,3}` fwd and `V2 = {0,2,4}` bwd (pair robots on `0`, `1` always cross to the partner), `V3 = {0,2,3}` moves (the robot on `3` of `{0,1,3}` steps to `2` or `4`, adversary's choice), `M1 = {0,2,3,4}` bwd and `M4 = {0,1,2,3}` fwd (in a four-node configuration a robot next to the hole always steps OUT, to the far node beside it).  Further views: `M2 = {0,1,3,4}`, `M3 = {0,1,2,4}` (far robot, two steps from the hole: `M2`/fwd and `M3`/bwd step toward the hole); three consecutive nodes: middle view `{0,1,4}`, end views `{0,1,2}` and `{0,3,4}` (`{0,1,2}`/bwd and `{0,3,4}`/fwd step OUT of the block, `{0,1,2}`/fwd and `{0,3,4}`/bwd step IN, onto the middle node).

Case: far robots never step toward the hole (`move M2 ≠ fwd`, `move M3 ≠ bwd`) and an end robot of three consecutive occupied nodes can step out of the block (`move {0,1,2} = bwd` or `move {0,3,4} = fwd`).  Exhaustive search (`python3 ownscratch/lane1/t1540/t4.py`, starts (a,b,c) with k ≤ 7, every value of `M2`, `M3`, the middle view and the end views) finds a non-gathering run for every rule of this case WITHOUT any further view (no two-node or five-node view needed), with the order π = the `a-1` first robots on `0`, one robot on `1`, the last robot on `0`, the other robots on `1`, then all robots on `3` (patterns `01033`, `0010333`).  Round 1 then ends in three consecutive `{4,0,1}` (`b` on `0`, `a` on `1`, `c` on `4`: pair robots cross, the first robot on `3` goes to `4`, the others step out of the hole-neighbour node `3` to `4`); from there the end robots stepping out make four-node configurations again.  Trace a run: `python3 ownscratch/lane1/t1540/tr2.py "{13:0,11:0,9:0,3:-1,12:0}" any 2,1,2 3,1,3` (bit masks: `M2=13`, `M3=11`, middle `9`, end `{0,1,2}=3`, end `{0,3,4}=12`; values 1=fwd, -1=bwd, 0=stay).  If a single closed form does not cover the case, split further by the middle view and the remaining values of `M2`/`M3` (stay or cross), with an explicit adversary per case.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndOut` | PROVED |
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndOutCross` | PROVED |
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndOutFarStay` | PROVED (subtask #2818, in its own file) |

Proof (hub task 2432).  Split by the far views.

* **Case Cross** (`move M2 = bwd` or `move M3 = fwd`: a far robot can be made to cross, away
  from the hole): EXPLICIT ADVERSARY, every activated robot moves `-1`, so the configuration
  rotates by `-1` each round and is never gathered.  Order π (`Tuple.sort` of a class key): the
  robot `C` on `3`, the other robots on `3`, one robot `A` on `0`, the robots on `1`, the other
  robots on `0`.  Round 1: `C` sees `V3` (`{0,2,3}` both ways) and is sent to `2`; the other
  robots on `3` are hole-neighbours of `{0,1,2,3}` (hole `4`), view `M1` bwd, to `2`; now
  `{0,1,2}`: `A` is an end and steps out to `4` (`{0,1,2}`/bwd or `{0,3,4}`/fwd, `hout`); now
  `{4,0,1,2}` (hole `3`): the robots on `1` are far robots and cross to `0` (`M2`/bwd or
  `M3`/fwd); now `{4,0,2}`: the other robots on `0` are pair robots, view `V2` bwd, to `4`.
  End of round 1: the start shifted by `-1`.  Closed form `pos t j = start j - (activations of
  j before t)`; `C` and `A` are never together.  No middle or two-node view is used.
* **Case FarStay** (`move M2 = stay` and `move M3 = stay`): proved in subtask #2818.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The position in the cyclic activation order of the $t$-th activation, namely `t % k`. The hypothesis `hk : 0 < k` makes this value a valid index of `Fin k`. -/
def eoXIndex {k : ℕ} (hk : 0 < k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt _ hk⟩

/-- The number of activations of robot `j` among the first `t` activations, when activations follow the permutation `π` cyclically. It counts `t / k` complete rounds, plus one more when `j` occurs in the current partial round, i.e. when `(π.symm j).val < t % k`. -/
def eoXMoves {k : ℕ} (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) : ℕ :=
  t / k + if (π.symm j).val < t % k then 1 else 0

/-- Stepping from `t` to `t + 1` increases `eoXMoves π · j` by exactly one when `j` is the robot activated at time `t`, `π (eoXIndex hk t)`, and leaves it unchanged otherwise. -/
private theorem eoXMoves_succ {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) :
    eoXMoves π (t + 1) j =
      eoXMoves π t j + if j = π (eoXIndex hk t) then 1 else 0 := by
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
  have hj : j = π (eoXIndex hk t) ↔ (π.symm j).val = t % k := by
    constructor
    · rintro rfl
      simp [eoXIndex]
    · intro h
      have he : π.symm j = eoXIndex hk t := Fin.ext h
      rw [← he, π.apply_symm_apply]
  simp only [eoXMoves, hm, hd, hj]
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

/-- The starting node on the 5-ring assigned to class `u : Fin 5`: class `0` or `1` starts at `3`, class `3` starts at `1`, and classes `2` and `4` start at `0`. -/
def eoXOrigin (u : Fin 5) : ZMod 5 :=
  if u ≤ 1 then 3 else if u = 3 then 1 else 0

/-- The set of occupied nodes, relative to the active robot, for class `u`: `{0, 1, 3}` for `u = 0`, `{0, 1, 2, 3}` for `u = 1`, `{0, 1, 2}` for `u = 2`, `{4, 0, 1, 2}` for `u = 3`, and `{4, 0, 2}` otherwise (i.e. for `u = 4`). -/
def eoXNodes (u : Fin 5) : Finset (ZMod 5) :=
  if u = 0 then {0, 1, 3}
  else if u = 1 then {0, 1, 2, 3}
  else if u = 2 then {0, 1, 2}
  else if u = 3 then {4, 0, 1, 2}
  else {4, 0, 2}

/-- The position of robot `j` relative to the active robot at activation index `r`, in the current round: its starting position `s j`, shifted by `-1` when `π.symm j < r`, i.e. when `j` has already been activated earlier in this round under the order `π`. -/
def eoXRelative {k : ℕ} (s : Fin k → ZMod 5) (π : Equiv.Perm (Fin k))
    (r : Fin k) (j : Fin k) : ZMod 5 :=
  s j - if π.symm j < r then 1 else 0

/-- A finite check that a robot of class `v` whose relative position is `eoXOrigin v`, shifted by `-1` when `done` is true, lies in `eoXNodes u`. The hypotheses force `done` from the ordering of `u` and `v`: `v < u` gives `done = true`, `u < v` gives `done = false`, and when `v = u` and `v` is `0` or `2` (the singleton classes) `done` is false. -/
private theorem eoXPossible :
    ∀ (u v : Fin 5) (done : Bool),
      (v < u → done = true) →
      (u < v → done = false) →
      (v = u → (v = 0 ∨ v = 2) → done = false) →
      eoXOrigin v - (if done then 1 else 0) ∈ eoXNodes u := by
  decide

/-- A finite check that every node `z` in `eoXNodes u` is accounted for by a distinguished class: either `z` is the origin of the active class `u` itself, the shifted origin of class `0` or class `2`, or, when `u < 3` respectively `u < 4`, the origin of class `3` respectively class `4`. The shifts for classes `0` and `2` subtract `1` exactly when `0 < u` respectively `2 < u`. -/
private theorem eoXWitness :
    ∀ (u : Fin 5) (z : ZMod 5), z ∈ eoXNodes u →
      z = eoXOrigin u ∨
      z = eoXOrigin 0 - (if 0 < u then 1 else 0) ∨
      z = eoXOrigin 2 - (if 2 < u then 1 else 0) ∨
      (u < 3 ∧ z = eoXOrigin 3) ∨
      (u < 4 ∧ z = eoXOrigin 4) := by
  decide

/-- Snapshot of the current round for the robot `π r`. Given that `g` is monotone along `π`, that `s` is `eoXOrigin ∘ g`, that classes `0` and `2` each contain a single robot (`huniq`), and the distinguished robots `A`, `B`, `C`, `D` of classes `2`, `3`, `0`, `4` respectively, every relative position lies in `eoXNodes (g (π r))`, every node of that set is attained by some robot, and the active robot `π r` itself is at `eoXOrigin (g (π r))`. -/
private theorem eoXSnapshot {k : ℕ} (s : Fin k → ZMod 5) (g : Fin k → Fin 5)
    (π : Equiv.Perm (Fin k)) (hmono : Monotone (g ∘ π))
    (hs : ∀ j, s j = eoXOrigin (g j))
    (huniq : ∀ i j, g i = g j → (g i = 0 ∨ g i = 2) → i = j)
    (A B C D : Fin k) (hA : g A = 2) (hB : g B = 3) (hC : g C = 0) (hD : g D = 4)
    (r : Fin k) :
    (∀ j, eoXRelative s π r j ∈ eoXNodes (g (π r))) ∧
    (∀ z ∈ eoXNodes (g (π r)), ∃ j, eoXRelative s π r j = z) ∧
    eoXRelative s π r (π r) = eoXOrigin (g (π r)) := by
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
      (hj : g j = 0 ∨ g j = 2) : ¬ π.symm j < r := by
    rw [huniq j (π r) h hj, π.symm_apply_apply]
    exact lt_irrefl r
  have hfixed (j : Fin k) (hj : g j = 0 ∨ g j = 2) :
      eoXRelative s π r j =
        eoXOrigin (g j) - (if g j < g (π r) then 1 else 0) := by
    have hiff : π.symm j < r ↔ g j < g (π r) := by
      refine ⟨?_, hbefore j⟩
      intro h
      rcases lt_trichotomy (g j) (g (π r)) with hlt | he | hgt
      · exact hlt
      · exact (hsame j he hj h).elim
      · exact (hafter j hgt h).elim
    simp [eoXRelative, hs j, hiff]
  have hactive : eoXRelative s π r (π r) = eoXOrigin (g (π r)) := by
    simp [eoXRelative, hs (π r)]
  refine ⟨?_, ?_, hactive⟩
  · intro j
    by_cases hd : π.symm j < r
    · have hh := eoXPossible (g (π r)) (g j) true (fun _ => rfl)
          (fun h => (hafter j h hd).elim) (fun h hj => (hsame j h hj hd).elim)
      simpa [eoXRelative, hs j, hd] using hh
    · have hh := eoXPossible (g (π r)) (g j) false
          (fun h => (hd (hbefore j h)).elim) (fun _ => rfl) (fun _ _ => rfl)
      simpa [eoXRelative, hs j, hd] using hh
  · intro z hz
    rcases eoXWitness (g (π r)) z hz with h | h | h | ⟨hlt, h⟩ | ⟨hlt, h⟩
    · exact ⟨π r, hactive.trans h.symm⟩
    · refine ⟨C, ?_⟩
      rw [hfixed C (Or.inl hC), hC]
      exact h.symm
    · refine ⟨A, ?_⟩
      rw [hfixed A (Or.inr hA), hA]
      exact h.symm
    · have hd : g (π r) < g B := by simpa only [hB] using hlt
      refine ⟨B, ?_⟩
      rw [eoXRelative, if_neg (hafter B hd), hs B, hB, sub_zero]
      exact h.symm
    · have hd : g (π r) < g D := by simpa only [hD] using hlt
      refine ⟨D, ?_⟩
      rw [eoXRelative, if_neg (hafter D hd), hs D, hD, sub_zero]
      exact h.symm

/-- An orientation `o` making `alg` move the active robot one step backward (`-1` in `ZMod 5`) from every class `u`. The view is taken at `eoXOrigin u` over the occupied set `eoXNodes u`, with `sign o` the orientation. The hypotheses record the rule values used for the five cases: the three-node view `{0, 2, 3}` is not `.stay` (`h3`), the view `{0, 2, 4}` is `.bwd` (`h2`), the four-node view `{0, 2, 3, 4}` is `.bwd` (`hA1`), an end of three consecutive nodes steps out (`hout`: `{0, 1, 2}` is `.bwd` or `{0, 3, 4}` is `.fwd`), and a far robot can cross (`hcross`: `{0, 1, 3, 4}` is `.bwd` or `{0, 1, 2, 4}` is `.fwd`). -/
private theorem eoXRule (alg : RingProgram) (u : Fin 5)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hA1 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hout : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hcross : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ o : Bool, sign o *
      (alg.move 5 (fun z => if eoXOrigin u + sign o * z ∈ eoXNodes u then 1 else 0)).delta =
      (-1 : ZMod 5) := by
  let v (o : Bool) (z : ZMod 5) : ℕ :=
    if eoXOrigin u + sign o * z ∈ eoXNodes u then 1 else 0
  change ∃ o : Bool, sign o * (alg.move 5 (v o)).delta = (-1 : ZMod 5)
  have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 :=
    (by decide : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) u
  rcases hu with hu | hu | hu | hu | hu
  · let V : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0
    have hv (o : Bool) : v o = V := by
      unfold v V
      rw [hu]
      cases o <;> exact funext (by decide)
    change alg.move 5 V ≠ .stay at h3
    cases hmove : alg.move 5 V with
    | stay => exact (h3 hmove).elim
    | fwd =>
        refine ⟨false, ?_⟩
        rw [hv false, hmove] <;> decide
    | bwd =>
        refine ⟨true, ?_⟩
        rw [hv true, hmove] <;> decide
  · have hv : v true = (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
      unfold v
      rw [hu]
      exact funext (by decide)
    refine ⟨true, ?_⟩
    rw [hv, hA1] <;> decide
  · rcases hout with hmove | hmove
    · have hv : v true = (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) := by
        unfold v
        rw [hu]
        exact funext (by decide)
      refine ⟨true, ?_⟩
      rw [hv, hmove] <;> decide
    · have hv : v false = (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
        unfold v
        rw [hu]
        exact funext (by decide)
      refine ⟨false, ?_⟩
      rw [hv, hmove] <;> decide
  · rcases hcross with hmove | hmove
    · have hv : v true = (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
        unfold v
        rw [hu]
        exact funext (by decide)
      refine ⟨true, ?_⟩
      rw [hv, hmove] <;> decide
    · have hv : v false = (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
        unfold v
        rw [hu]
        exact funext (by decide)
      refine ⟨false, ?_⟩
      rw [hv, hmove] <;> decide
  · have hv : v true = (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
      unfold v
      rw [hu]
      exact funext (by decide)
    refine ⟨true, ?_⟩
    rw [hv, h2] <;> decide

/-- If every relative position `q j` lies in `S`, every node of `S` is attained by some robot (`hex`), the active robot `a` has `q a = d`, and the oriented move from `d` over `S` shifts by `-1` (`hmove`), then with no multiplicity detection the destination of `a` in the translated configuration `x + q ·` is `x + q a - 1`. The view seen by `a` is exactly the occupancy of `S` relative to `d` under orientation `o`. -/
private theorem eoXDest (alg : RingProgram) (q : Fin alg.robots → ZMod 5)
    (x d : ZMod 5) (S : Finset (ZMod 5)) (a : Fin alg.robots) (o : Bool)
    (hall : ∀ j, q j ∈ S) (hex : ∀ z ∈ S, ∃ j, q j = z) (ha : q a = d)
    (hmove : sign o * (alg.move 5 (fun z => if d + sign o * z ∈ S then 1 else 0)).delta =
      (-1 : ZMod 5)) :
    dest .none alg (fun j => x + q j) o a = x + q a - 1 := by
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
    x + q a - 1
  rw [ha, hv, hmove, ← sub_eq_add_neg]

/-- **Case Cross** (far robots can cross, `move M2 = bwd` or `move M3 = fwd`): every activated
robot moves `-1`, the configuration rotates by `-1` each round. -/
theorem fiveTower_moveT_towardManyAdjOutEndOutCross (axes : GatherAxes)
    (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hout : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hcross : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn₀, start⟩
  change n = 5 at h5
  subst n
  obtain ⟨hall, ⟨A, D, hAD, hAz, hDz⟩, ⟨B, hBz⟩, ⟨C, hCz⟩⟩ := hn
  let s := start alg.robots
  change ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3 at hall
  change s A = 0 at hAz
  change s D = 0 at hDz
  change s B = 1 at hBz
  change s C = 3 at hCz
  have hk : 0 < alg.robots := Fin.pos C
  have h30 : (3 : ZMod 5) ≠ 0 := by decide
  have h31 : (3 : ZMod 5) ≠ 1 := by decide
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  have hAC : A ≠ C := by
    intro h
    subst A
    exact h30 (hCz.symm.trans hAz)
  have hDC : D ≠ C := by
    intro h
    subst D
    exact h30 (hCz.symm.trans hDz)
  let g : Fin alg.robots → Fin 5 := fun j =>
    if j = C then 0 else if s j = 3 then 1 else if j = A then 2
    else if s j = 1 then 3 else 4
  have hAg : g A = 2 := by simp [g, hAC, hAz, Ne.symm h30]
  have hBg : g B = 3 := by
    have hBC : B ≠ C := by
      intro h
      subst B
      exact h31 (hCz.symm.trans hBz)
    have hBA : B ≠ A := by
      intro h
      subst B
      exact h10 (hBz.symm.trans hAz)
    simp [g, hBC, hBz, hBA, Ne.symm h31]
  have hCg : g C = 0 := by simp [g]
  have hDg : g D = 4 := by simp [g, hDC, hDz, Ne.symm h30, Ne.symm hAD, Ne.symm h10]
  have hstart (j : Fin alg.robots) : s j = eoXOrigin (g j) := by
    by_cases hj : j = C
    · subst j
      rw [hCg]
      exact hCz
    · rcases hall j with hz | hz | hz
      · by_cases h : j = A
        · subst h
          rw [hAg]
          exact hz
        · rw [show g j = 4 by simp [g, hj, hz, h, Ne.symm h30, Ne.symm h10]]
          exact hz
      · have hjA : j ≠ A := by
          intro h
          subst j
          exact h10 (hz.symm.trans hAz)
        rw [show g j = 3 by simp [g, hj, hz, hjA, Ne.symm h31]]
        exact hz
      · rw [show g j = 1 by simp [g, hj, hz]]
        exact hz
  have hsingle (j : Fin alg.robots) : (g j = 0 → j = C) ∧ (g j = 2 → j = A) := by
    dsimp only [g]
    split_ifs <;> simp_all
  have huniq (i j : Fin alg.robots) (hij : g i = g j)
      (hi : g i = 0 ∨ g i = 2) : i = j := by
    rcases hi with hi | hi
    · exact ((hsingle i).1 hi).trans ((hsingle j).1 (hij.symm.trans hi)).symm
    · exact ((hsingle i).2 hi).trans ((hsingle j).2 (hij.symm.trans hi)).symm
  let π := Tuple.sort g
  let p (t : ℕ) (j : Fin alg.robots) : ZMod 5 := s j - (eoXMoves π t j : ZMod 5)
  have hp (t : ℕ) : p t = fun j =>
      -((t / alg.robots : ℕ) : ZMod 5) + eoXRelative s π (eoXIndex hk t) j := by
    funext j
    change s j - (((t / alg.robots) +
      (if (π.symm j).val < t % alg.robots then 1 else 0) : ℕ) : ZMod 5) =
      -((t / alg.robots : ℕ) : ZMod 5) +
        (s j - if (π.symm j).val < t % alg.robots then 1 else 0)
    rw [Nat.cast_add]
    split_ifs <;> push_cast <;> ring
  have hnext (t : ℕ) (j : Fin alg.robots) :
      p (t + 1) j = p t j - if j = π (eoXIndex hk t) then 1 else 0 := by
    dsimp only [p]
    rw [eoXMoves_succ hk π t j, Nat.cast_add]
    split_ifs <;> push_cast <;> ring
  have hadv (t : ℕ) :
      ∃ o : Bool, dest .none alg (p t) o (π (eoXIndex hk t)) =
        p t (π (eoXIndex hk t)) - 1 := by
    let r := eoXIndex hk t
    obtain ⟨hsub, hcover, ha⟩ :=
      eoXSnapshot s g π (Tuple.monotone_sort g) hstart huniq A B C D hAg hBg hCg hDg r
    obtain ⟨o, hmove⟩ := eoXRule alg (g (π r)) h3 h2 hA1 hout hcross
    refine ⟨o, ?_⟩
    rw [hp t]
    exact eoXDest alg (eoXRelative s π r) _ _ _ (π r) o hsub hcover ha hmove
  refine ⟨{ pos := p
            active := fun t => {π (eoXIndex hk t)}
            orient := fun t _ => Classical.choose (hadv t)
            start := ?_
            step_active := ?_
            step_idle := ?_
            sched := ?_ }, ?_⟩
  · funext j
    change s j - (eoXMoves π 0 j : ZMod 5) = s j
    simp [eoXMoves]
  · intro t j hj
    have hj' : j = π (eoXIndex hk t) := hj
    subst j
    rw [hm, hnext, if_pos rfl]
    exact (Classical.choose_spec (hadv t)).symm
  · intro t j hj
    have hj' : j ≠ π (eoXIndex hk t) := fun h => hj (Set.mem_singleton_iff.mpr h)
    rw [hnext, if_neg hj', sub_zero]
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, fun a t => ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩⟩,
      ⟨π, fun t j htj => ?_⟩⟩
    · have := Nat.le_mul_of_pos_left t hk
      omega
    · have hi : eoXIndex hk (alg.robots * t + (π.symm a).val) = π.symm a :=
        Fin.ext (by simp [eoXIndex, Nat.mod_eq_of_lt (π.symm a).isLt])
      show a = π (eoXIndex hk (alg.robots * t + (π.symm a).val))
      rw [hi, π.apply_symm_apply]
    · show ({π (eoXIndex hk t)} : Set (Fin alg.robots)) = {π j}
      rw [show eoXIndex hk t = j from Fin.ext htj]
  · apply not_gathers_of_forall
    intro t hg
    have he : p t C = p t A := hg C A
    rw [hp t] at he
    have he' : eoXRelative s π (eoXIndex hk t) C =
        eoXRelative s π (eoXIndex hk t) A := add_left_cancel he
    rw [eoXRelative, eoXRelative, hCz, hAz] at he'
    split_ifs at he' <;> (revert he'; decide)

/-- EndOut case of the five-tower impossibility: on the 5-ring with no multiplicity detection, sequential round-robin scheduling and `w.n = 5`, a start occupying only `0`, `1` and `3` with at least two robots on `0`, at least one on `1` and at least two on `3` (`hn`, `hc`) is never gathered by `alg` when the three-node view `{0, 2, 3}` is not `.stay` (`h3`), the pair views `{0, 1, 3}` and `{0, 2, 4}` are `.fwd` and `.bwd` (`h1`, `h2`), the four-node hole-neighbour views `{0, 2, 3, 4}` and `{0, 1, 2, 3}` are `.bwd` and `.fwd` (`hA1`, `hA4`), the far views do not step toward the hole (`hM2`, `hM3`), and an end of three consecutive nodes can step out (`hout`). The proof splits on `hcross`: if a far robot can cross it uses the rotating adversary of `fiveTower_moveT_towardManyAdjOutEndOutCross`; otherwise `hM2` and `hM3` force both far views to be `.stay` and it delegates to `fiveTower_moveT_towardManyAdjOutEndOutFarStay`. -/
theorem fiveTower_moveT_towardManyAdjOutEndOut (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hM2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .fwd)
    (hM3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .bwd)
    (hout : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hcross : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd
  · exact fiveTower_moveT_towardManyAdjOutEndOutCross axes hm hs ho alg w h5 hn h3 h2 hA1 hout hcross
  have hM2s : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay := by
    cases h : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0)
    · rfl
    · exact (hM2 h).elim
    · exact (hcross (Or.inl h)).elim
  have hM3s : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay := by
    cases h : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0)
    · rfl
    · exact (hcross (Or.inr h)).elim
    · exact (hM3 h).elim
  exact fiveTower_moveT_towardManyAdjOutEndOutFarStay axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4
    hM2s hM3s hout

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
