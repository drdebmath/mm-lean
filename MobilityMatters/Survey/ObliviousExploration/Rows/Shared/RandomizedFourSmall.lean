module

public import MobilityMatters.Assemble.GraphRobots.RingRandomized
public import MobilityMatters.Survey.ObliviousExploration.Rows.Shared.OneBitRuns

@[expose] public section
/-!
# Four probabilistic robots explore the rings of 5 to 8 nodes

Lemma file of `ring-randomized-ssync`, shared by `Rows/RingRandomizedSsync.lean` and
`Rows/RingRandomizedSsync/Part2.lean` (hub task #6391); moved unchanged from the former, whose module
docstring has the declared deviations and the outline of the proof.

| Source | Lean | Status |
|---|---|---|
| [Devismes2010Small] Theorem 5, p. 5: four probabilistic robots explore every ring of `4 < n ≤ 8` nodes, with probability 1 | `RowsRingRandomizedSsync.four_robots_explore` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RowsRingRandomizedSsync

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.RingRandomized

/-! ## The rule, the invariant and the finite check -/

/-- From a list of robot counts, the occupied nodes as pairs (length of the hole before the
node, count); the last pair is (length of the last hole, `0`). -/
def scan : List ℕ → ℕ → List (ℕ × ℕ)
  | [], g => [(g, 0)]
  | 0 :: l, g => scan l (g + 1)
  | (m + 1) :: l, g => (g, m + 1) :: scan l 0

/-- The count of the robot's own node, and the `scan` of the other nodes. -/
def look : List ℕ → ℕ × List (ℕ × ℕ)
  | [] => (0, [])
  | m :: l => (m, scan l 0)

/-- **The rule**: from the counts read in one direction, does the robot try to move in this
direction?  With `a, b, c, d` the holes met on the way round, the lines are: the 4-segment (an inner
robot, towards the other one); the 3-segment (the isolated robot, through its smaller hole); the
unique 2-segment (an isolated robot next to it, towards it); two 2-segments (a neighbour of the
largest hole, into it); four isolated robots on eight nodes (either way); the arrow (the tail,
towards the head) and the tower halfway between two isolated robots (they move towards each other);
on eight nodes, one or two towers that are not adjacent to a robot (a tower robot, into the larger
hole). -/
def fwd (l : List ℕ) : Bool :=
  match look l with
  | (1, [(a, 1), (b, 1), (c, 1), (d, _)]) =>
      (a == 0 && b == 0 && d == 0) || (b == 0 && c == 0 && Nat.ble 1 a && Nat.ble a d) ||
      (b == 0 && Nat.ble 1 a && Nat.ble 1 c && Nat.ble 1 d) ||
      (b == 0 && d == 0 && Nat.ble 1 c && Nat.ble c a) ||
      (a == 1 && b == 1 && c == 1 && d == 1)
  | (1, [(a, 1), (b, 2), (c, _)]) =>
      Nat.ble 1 a && ((b == 0 && Nat.ble 1 c) || (b == 1 && c == 1))
  | (2, [(a, 1), (b, 1), (c, _)]) =>
      a + b + c == 5 && Nat.ble 1 c && Nat.ble 2 a && Nat.ble c a
  | (2, [(a, 2), (b, _)]) => a + b == 6 && Nat.ble b a
  | _ => false

/-- Configurations before the final phase, seen by one of their robots: no tower, or, on
eight nodes, towers that come from four isolated robots.  Every free node may be unvisited. -/
def early (l : List ℕ) : Bool :=
  match look l with
  | (1, [(_, 1), (_, 1), (_, 1), _]) => true
  | (2, [(a, 1), (b, 1), (c, _)]) => a + b + c == 5 && Nat.ble 1 a && Nat.ble 1 c
  | (2, [(a, 2), (b, _)]) => a + b == 6 && Nat.ble 1 a && Nat.ble 1 b
  | _ => false

/-- Configurations of the final phase, seen by one of their robots: an arrow (seen from its
tail) and, on six nodes, the configurations of Figure 2 of the paper.  Only the hole between two
isolated robots may be unvisited. -/
def late (l : List ℕ) : Bool :=
  match look l with
  | (1, [(a, 1), (b, 2), (c, _)]) =>
      (b == 0 && Nat.ble 1 c) || (a + b + c == 3 && Nat.ble 1 b && Nat.ble 1 c)
  | (2, [(a, 2), (b, _)]) => a == 2 && b == 2
  | _ => false

/-- The rank of a configuration, read by one of its robots (`0` when that robot does not
determine it). -/
def rk (l : List ℕ) : ℕ :=
  match look l with
  | (1, [(0, 1), (0, 1), (0, 1), (d, _)]) => d + 1
  | (1, [(0, 1), (0, 1), (c, 1), (d, _)]) => c + d + 1 + min c d
  | (1, [(0, 1), (b, 1), (c, 1), (d, _)]) =>
      if Nat.ble 1 b && Nat.ble 1 d then (if c == 0 then 9 else b + c + d + 1 + b + d) else 0
  | (1, [(a, 1), (b, 1), (c, 1), (d, _)]) =>
      if a == 1 && b == 1 && c == 1 && d == 1 then 9 else 0
  | (1, [(a, 1), (b, 2), (c, _)]) =>
      if b == 0 then a else if b == 1 && c == 1 then (if a == 3 then 11 else a) else 0
  | (2, [(a, 1), (b, 1), (c, _)]) =>
      if a + b + c == 5 && Nat.ble 1 c && Nat.ble 2 a && Nat.ble c a then 10 else 0
  | (2, [(a, 2), (b, _)]) => if a + b == 6 then 12 else 0
  | _ => 0

/-- The first occupied node of the list holds one robot. -/
def firstOne (l : List ℕ) : Bool :=
  match look l with
  | (_, (_, 1) :: _) => true
  | _ => false

/-- The number of robots of the list `P` on node `y`. -/
def cnt (P : List ℕ) (y : ℕ) : ℕ :=
  match P with
  | [] => 0
  | p :: l => bif Nat.beq p y then cnt l y + 1 else cnt l y

/-- The weak multiplicity: none, one or several. -/
def two : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | _ + 2 => 2

/-- The weak counts read from node `y` in direction `o`, for the robots at `P`. -/
def nv (n : ℕ) (P : List ℕ) (o : Bool) (y : ℕ) : List ℕ :=
  (List.range n).map fun j => two (cnt P ((y + bif o then j else n - j) % n))

/-- The lists read by the four robots in both directions. -/
def views (n : ℕ) (P : List ℕ) : List (List ℕ) :=
  P.flatMap fun p => [nv n P true p, nv n P false p]

/-- The configuration is `early`. -/
def isEarly (V : List (List ℕ)) : Bool := V.any early

/-- The invariant: the configuration is `early` or `late`. -/
def inv (V : List (List ℕ)) : Bool := isEarly V || V.any late

/-- The rank of a configuration. -/
def rank (V : List (List ℕ)) : ℕ := V.foldr (fun l r => max (rk l) r) 0

/-- May a node with the lists `f`, `b` be unvisited? -/
def unv (e : Bool) (f b : List ℕ) : Bool :=
  (f.headD 0 == 0) && (e || (firstOne f && firstOne b))

/-- The displacements (modulo `n`) an activated robot at `p` may make. -/
def opts (n : ℕ) (P : List ℕ) (p : ℕ) : List ℕ :=
  0 :: ((bif fwd (nv n P true p) then [1] else []) ++ (bif fwd (nv n P false p) then [n - 1] else []))

/-- May node `y` be unvisited? -/
def unvAt (n : ℕ) (P : List ℕ) (y : ℕ) : Bool :=
  unv (isEarly (views n P)) (nv n P true y) (nv n P false y)

/-- A round from `P` to `Q` keeps the invariant and accounts for the visited nodes. -/
def okStep (n : ℕ) (P Q : List ℕ) : Bool :=
  inv (views n Q) && (List.range n).all fun y => !(unvAt n P y) || !(cnt Q y == 0) || unvAt n Q y

/-- The check of the placement `0, x, y, z`: a start without towers is `early`; every round
(whatever subset moves) passes `okStep`; every move of a single robot lowers the rank; and when no
robot moves, every node is visited. -/
def okAt (n x y z : ℕ) : Bool :=
  let P := [0, x, y, z]
  (Nat.beq 0 x || Nat.beq 0 y || Nat.beq 0 z || Nat.beq x y || Nat.beq x z || Nat.beq y z ||
    isEarly (views n P)) &&
  (!(inv (views n P)) ||
  (Nat.ble (rank (views n P)) 12 &&
  ((opts n P 0).all fun a => (opts n P x).all fun b => (opts n P y).all fun c =>
    (opts n P z).all fun d => okStep n P [a % n, (x + b) % n, (y + c) % n, (z + d) % n]) &&
  ((opts n P 0).all fun a => a == 0 || Nat.blt (rank (views n [a % n, x, y, z])) (rank (views n P))) &&
  ((opts n P x).all fun a => a == 0 || Nat.blt (rank (views n [0, (x + a) % n, y, z])) (rank (views n P))) &&
  ((opts n P y).all fun a => a == 0 || Nat.blt (rank (views n [0, x, (y + a) % n, z])) (rank (views n P))) &&
  ((opts n P z).all fun a => a == 0 || Nat.blt (rank (views n [0, x, y, (z + a) % n])) (rank (views n P))) &&
  ((P.any fun p => fwd (nv n P true p) || fwd (nv n P false p)) ||
    (List.range n).all fun y => !(unvAt n P y))))

/-- The check of the placements `0, x, y, z` for all `y`, `z`. -/
def okRow (n x : ℕ) : Bool :=
  (List.range n).all fun y => (List.range n).all fun z => okAt n x y z


/-! ## From the finite check to the configurations of the ring -/

open MobilityMatters.Schedule MobilityMatters.Formalization

/-- Kernel evaluation of the finite check. -/
theorem checked5_0 : okRow 5 0 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked5_1 : okRow 5 1 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked5_2 : okRow 5 2 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked5_3 : okRow 5 3 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked5_4 : okRow 5 4 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked5 : (List.range 5).all (okRow 5) = true := by
  simp only [List.range, List.range.loop, List.all_cons, List.all_nil, Bool.and_true,
    checked5_0, checked5_1, checked5_2, checked5_3, checked5_4]

/-- Kernel evaluation of the finite check. -/
theorem checked6_0 : okRow 6 0 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked6_1 : okRow 6 1 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked6_2 : okRow 6 2 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked6_3 : okRow 6 3 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked6_4 : okRow 6 4 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked6_5 : okRow 6 5 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked6 : (List.range 6).all (okRow 6) = true := by
  simp only [List.range, List.range.loop, List.all_cons, List.all_nil, Bool.and_true,
    checked6_0, checked6_1, checked6_2, checked6_3, checked6_4, checked6_5]

/-- Kernel evaluation of the finite check. -/
theorem checked7_0 : okRow 7 0 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked7_1 : okRow 7 1 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked7_2 : okRow 7 2 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked7_3 : okRow 7 3 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked7_4 : okRow 7 4 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked7_5 : okRow 7 5 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked7_6 : okRow 7 6 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked7 : (List.range 7).all (okRow 7) = true := by
  simp only [List.range, List.range.loop, List.all_cons, List.all_nil, Bool.and_true,
    checked7_0, checked7_1, checked7_2, checked7_3, checked7_4, checked7_5, checked7_6]

/-- Kernel evaluation of the finite check. -/
theorem checked8_0 : okRow 8 0 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked8_1 : okRow 8 1 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked8_2 : okRow 8 2 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked8_3 : okRow 8 3 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked8_4 : okRow 8 4 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked8_5 : okRow 8 5 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked8_6 : okRow 8 6 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked8_7 : okRow 8 7 = true := by decide +kernel

/-- Kernel evaluation of the finite check. -/
theorem checked8 : (List.range 8).all (okRow 8) = true := by
  simp only [List.range, List.range.loop, List.all_cons, List.all_nil, Bool.and_true,
    checked8_0, checked8_1, checked8_2, checked8_3, checked8_4, checked8_5, checked8_6, checked8_7]


variable {n : ℕ}

/-- The weak counts read from node `y` in direction `o`. -/
def NV (c : Placement n 4) (o : Bool) (y : ZMod n) : List ℕ :=
  (List.range n).map fun j : ℕ => two (ringCount c (y + ringSign n o * (j : ZMod n)))

/-- The positions as numbers, read from node `a`. -/
def rel (c : Placement n 4) (a : ZMod n) : List ℕ :=
  [(c 0 - a).val, (c 1 - a).val, (c 2 - a).val, (c 3 - a).val]

/-- Counting on the numbers is counting on the ring. -/
theorem cnt_rel [NeZero n] (c : Placement n 4) (a y : ZMod n) :
    cnt (rel c a) (y - a).val = ringCount c y := by
  have h : ∀ u : ZMod n, Nat.beq (u - a).val (y - a).val = decide (u = y) := by
    intro u
    rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff,
      (ZMod.val_injective n).eq_iff, sub_left_inj]
  simp only [rel, cnt, h, ringCount, Finset.card_filter, Fin.sum_univ_four]
  by_cases h0 : c 0 = y <;> by_cases h1 : c 1 = y <;> by_cases h2 : c 2 = y <;>
    by_cases h3 : c 3 = y <;> simp [h0, h1, h2, h3]

/-- Adding on the numbers modulo `n` is adding on the ring. -/
theorem val_shift [NeZero n] (u : ZMod n) (m : ℕ) : (u.val + m) % n = (u + (m : ZMod n)).val := by
  rw [← ZMod.val_natCast]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- Lists read on the numbers are the lists read on the ring, whatever the origin `a`. -/
theorem nv_rel [NeZero n] (c : Placement n 4) (a y : ZMod n) (o : Bool) :
    nv n (rel c a) o (y - a).val = NV c o y := by
  refine List.map_congr_left fun j hj => ?_
  have hj : j ≤ n := (List.mem_range.mp hj).le
  rw [val_shift, ← cnt_rel c a]
  congr 3
  cases o
  · simp [ringSign, Nat.cast_sub hj]; ring
  · simp [ringSign]; ring

/-- The lists read by the four robots of a configuration. -/
def VV (c : Placement n 4) : List (List ℕ) :=
  [NV c true (c 0), NV c false (c 0), NV c true (c 1), NV c false (c 1),
   NV c true (c 2), NV c false (c 2), NV c true (c 3), NV c false (c 3)]

/-- `views` does not depend on the origin. -/
theorem views_rel [NeZero n] (c : Placement n 4) (a : ZMod n) : views n (rel c a) = VV c := by
  have h : ∀ i, [nv n (rel c a) true (c i - a).val, nv n (rel c a) false (c i - a).val] =
      [NV c true (c i), NV c false (c i)] := fun i => by rw [nv_rel, nv_rel]
  show [nv n (rel c a) true (c 0 - a).val, nv n (rel c a) false (c 0 - a).val] ++
    ([nv n (rel c a) true (c 1 - a).val, nv n (rel c a) false (c 1 - a).val] ++
    ([nv n (rel c a) true (c 2 - a).val, nv n (rel c a) false (c 2 - a).val] ++
    ([nv n (rel c a) true (c 3 - a).val, nv n (rel c a) false (c 3 - a).val] ++ []))) = _
  rw [h, h, h, h]
  rfl

/-- Node `y` may be unvisited. -/
def Unv (c : Placement n 4) (y : ZMod n) : Bool :=
  unv (isEarly (VV c)) (NV c true y) (NV c false y)

/-- `unvAt` does not depend on the origin. -/
theorem unvAt_rel [NeZero n] (c : Placement n 4) (a y : ZMod n) :
    unvAt n (rel c a) (y - a).val = Unv c y := by
  rw [unvAt, views_rel, nv_rel, nv_rel, Unv]

/-- Robot `i` tries to move when it is activated. -/
def Mover (c : Placement n 4) (i : Fin 4) : Prop :=
  fwd (NV c true (c i)) = true ∨ fwd (NV c false (c i)) = true

/-- The displacements robot `i` may make. -/
def O (c : Placement n 4) (i : Fin 4) : List ℕ :=
  0 :: ((bif fwd (NV c true (c i)) then [1] else []) ++
    (bif fwd (NV c false (c i)) then [n - 1] else []))

/-- `opts` does not depend on the origin. -/
theorem opts_rel [NeZero n] (c : Placement n 4) (a : ZMod n) (i : Fin 4) :
    opts n (rel c a) (c i - a).val = O c i := by
  rw [opts, nv_rel, nv_rel, O]

/-- Read from its first robot, a configuration is `0, x, y, z`. -/
theorem rel_self (c : Placement n 4) :
    rel c (c 0) = [0, (c 1 - c 0).val, (c 2 - c 0).val, (c 3 - c 0).val] := by
  simp [rel]

/-- The finite check applies to every configuration. -/
theorem okAt_rel [NeZero n] (hn : (List.range n).all (okRow n) = true) (c : Placement n 4) :
    okAt n (c 1 - c 0).val (c 2 - c 0).val (c 3 - c 0).val = true := by
  have h1 := List.all_eq_true.mp hn _ (List.mem_range.mpr (ZMod.val_lt (c 1 - c 0)))
  have h2 := List.all_eq_true.mp h1 _ (List.mem_range.mpr (ZMod.val_lt (c 2 - c 0)))
  exact List.all_eq_true.mp h2 _ (List.mem_range.mpr (ZMod.val_lt (c 3 - c 0)))

/-- what the finite check says about one configuration -/
theorem facts [NeZero n] (hn : (List.range n).all (okRow n) = true) (c : Placement n 4) :
    (Function.Injective c → isEarly (VV c) = true) ∧ (inv (VV c) = true →
      rank (VV c) ≤ 12 ∧
      (∀ e : Fin 4 → ℕ, (∀ i, e i ∈ O c i) →
        inv (VV fun i => c i + (e i : ZMod n)) = true ∧
        ∀ y, Unv c y = true → ringCount (fun i => c i + (e i : ZMod n)) y = 0 →
          Unv (fun i => c i + (e i : ZMod n)) y = true) ∧
      (∀ i, ∀ e ∈ O c i, e ≠ 0 →
        rank (VV (Function.update c i (c i + (e : ZMod n)))) < rank (VV c)) ∧
      ((∀ i, ¬ Mover c i) → ∀ y, Unv c y = false)) := by
  have h := okAt_rel hn c
  have hz : (c 0 - c 0).val = 0 := by simp
  have hrel : ∀ c' : Placement n 4, ∀ e : Fin 4 → ℕ, (∀ i, c' i = c i + (e i : ZMod n)) →
      rel c' (c 0) = [e 0 % n, ((c 1 - c 0).val + e 1) % n, ((c 2 - c 0).val + e 2) % n,
        ((c 3 - c 0).val + e 3) % n] := by
    intro c' e he
    simp only [rel, val_shift, he, add_sub_right_comm]
    simp
  simp only [okAt] at h
  rw [← rel_self] at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hs, h⟩ := h
  constructor
  · intro hc
    have hne : ∀ i j, i ≠ j → Nat.beq (c i - c 0).val (c j - c 0).val = false := by
      intro i j hij
      rw [← Bool.not_eq_true, Nat.beq_eq, (ZMod.val_injective n).eq_iff, sub_left_inj]
      exact fun h => hij (hc h)
    have h01 := hne 0 1 (by decide)
    have h02 := hne 0 2 (by decide)
    have h03 := hne 0 3 (by decide)
    rw [hz] at h01 h02 h03
    rw [h01, h02, h03, hne 1 2 (by decide), hne 1 3 (by decide), hne 2 3 (by decide),
      views_rel] at hs
    simpa using hs
  · intro hi
    rw [views_rel, hi] at h
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hr, hst⟩, h0⟩, h1⟩, h2⟩, h3⟩, ht⟩ := h
    have o0 := opts_rel c (c 0) 0
    rw [hz] at o0
    rw [o0] at hst h0
    rw [opts_rel] at h1 h2 h3
    refine ⟨Nat.le_of_ble_eq_true hr, ?_, ?_, ?_⟩
    · intro e he
      have hs := hst (e 0) (he 0) (e 1) (by rw [opts_rel]; exact he 1) (e 2)
        (by rw [opts_rel]; exact he 2) (e 3) (by rw [opts_rel]; exact he 3)
      rw [← hrel (fun i => c i + (e i : ZMod n)) e (fun _ => rfl)] at hs
      simp only [okStep, Bool.and_eq_true, List.all_eq_true, views_rel] at hs
      refine ⟨hs.1, fun y hy hy' => ?_⟩
      have := hs.2 _ (List.mem_range.mpr (ZMod.val_lt (y - c 0)))
      rw [unvAt_rel, unvAt_rel, cnt_rel, hy, hy'] at this
      simpa using this
    · have key : ∀ i, ∀ e : ℕ, rel (Function.update c i (c i + (e : ZMod n))) (c 0) =
          [(if i = 0 then e else 0) % n, ((c 1 - c 0).val + if i = 1 then e else 0) % n,
            ((c 2 - c 0).val + if i = 2 then e else 0) % n,
            ((c 3 - c 0).val + if i = 3 then e else 0) % n] := by
        intro i e
        refine hrel _ (fun j => if i = j then e else 0) fun j => ?_
        by_cases hij : j = i
        · subst hij; simp
        · simp [Function.update_of_ne hij, Ne.symm hij]
      have hm : ∀ i, (c i - c 0).val % n = (c i - c 0).val := fun i => Nat.mod_eq_of_lt (ZMod.val_lt _)
      intro i e he hne
      have hb : (e == 0) = false := by simpa using hne
      rw [← views_rel _ (c 0), key]
      fin_cases i
      · have := h0 e he
        rw [hb, Bool.false_or, Nat.blt_eq] at this
        simpa [hm] using this
      · have := h1 e he
        rw [hb, Bool.false_or, Nat.blt_eq] at this
        simpa [hm] using this
      · have := h2 e he
        rw [hb, Bool.false_or, Nat.blt_eq] at this
        simpa [hm] using this
      · have := h3 e he
        rw [hb, Bool.false_or, Nat.blt_eq] at this
        simpa [hm] using this
    · intro hno y
      have hany : ((rel c (c 0)).any fun p => fwd (nv n (rel c (c 0)) true p) ||
          fwd (nv n (rel c (c 0)) false p)) = false := by
        rw [← Bool.not_eq_true, List.any_eq_true]
        rintro ⟨p, hp, hf⟩
        have : ∃ i, p = (c i - c 0).val := by
          simp only [rel, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h | h | h
          exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
        obtain ⟨i, rfl⟩ := this
        rw [nv_rel, nv_rel, Bool.or_eq_true] at hf
        exact hno i hf
      rw [hany] at ht
      simp only [Bool.false_or, List.all_eq_true] at ht
      have := ht _ (List.mem_range.mpr (ZMod.val_lt (y - c 0)))
      rw [unvAt_rel] at this
      simpa using this

/-! ## The program and its runs -/

/-- The direction a robot tries, from its view: the rule in one direction, then in the other. -/
def act (n : ℕ) (v : RingView n) : RingStep :=
  if fwd ((List.range n).map fun j : ℕ => two (v (j : ZMod n))) then .forward
  else if fwd ((List.range n).map fun j : ℕ => two (v (-(j : ZMod n)))) then .backward
  else .stay

/-- **The program**: four robots; an activated robot computes its direction and moves there if
its random bit is `1` (*Try to move*).  It reads only the weak multiplicity. -/
abbrev program : RandRingProgram where
  robots := 4
  compute n v b := if b 0 then act n v else .stay
  measurableSet_compute n v s :=
    measurable_firstBit (MeasurableSet.of_discrete
      (s := {x : Bool | (if x then act n v else .stay) = s}))

/-- The program reads one bit per activation. -/
theorem oneBit : OneBit program := by
  intro n v b b' h
  show (if b 0 then act n v else .stay) = (if b' 0 then act n v else .stay)
  rw [h]

/-- The action in terms of the two lists of the robot, for both orientations. -/
theorem act_view (c : Placement n 4) (o : Bool) (i : Fin 4) :
    act n (view c o i) = if fwd (NV c o (c i)) then .forward
      else if fwd (NV c (!o) (c i)) then .backward else .stay := by
  have h : ((List.range n).map fun j : ℕ => two (view c o i (-(j : ZMod n)))) =
      NV c (!o) (c i) := by
    refine List.map_congr_left fun j _ => ?_
    simp only [view, ringSign_not, mul_neg, neg_mul]
  rw [act, h]
  rfl

/-- A tried move is one of the displacements `O`, and it is a real move for a `Mover`. -/
theorem move_opt (hn : 5 ≤ n) (c : Placement n 4) (o : Bool) (i : Fin 4) :
    (∃ e ∈ O c i, moveBy n o (c i) (act n (view c o i)) = c i + (e : ZMod n) ∧
      (Mover c i → e ≠ 0)) ∧
    (¬ Mover c i → moveBy n o (c i) (act n (view c o i)) = c i) := by
  have hc : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hn1 : n - 1 ≠ 0 := by omega
  rw [act_view]
  unfold Mover O
  cases o <;> cases h1 : fwd (NV c true (c i)) <;> cases h2 : fwd (NV c false (c i)) <;>
    simp [moveBy, ringSign, hc, hn1, h1, h2, sub_eq_add_neg]

/-- An activated robot in a round. -/
theorem round_mem (c : Placement n 4) (A : Set (Fin 4)) (o : Fin 4 → Bool) (b : Fin 4 → Bits)
    {i : Fin 4} (h : i ∈ A) : RingRandomized.round program n A o b c i =
      moveBy n (o i) (c i) (if b i 0 then act n (view c (o i) i) else .stay) := by
  unfold RingRandomized.round
  exact ite_eq_left h

/-- A robot that is not activated stays. -/
theorem round_not_mem (c : Placement n 4) (A : Set (Fin 4)) (o : Fin 4 → Bool)
    (b : Fin 4 → Bits) {i : Fin 4} (h : i ∉ A) : RingRandomized.round program n A o b c i = c i := by
  unfold RingRandomized.round
  exact ite_eq_right h

/-- One round of the program. -/
theorem round_opt (hn : 5 ≤ n) (c : Placement n 4) (A : Set (Fin 4)) (o g : Fin 4 → Bool) :
    ∃ e : Fin 4 → ℕ, (∀ i, e i ∈ O c i) ∧
      (∀ i, RingRandomized.round program n A o (fun i _ => g i) c i = c i + (e i : ZMod n)) ∧
      (∀ i, i ∉ A ∨ g i = false → e i = 0) ∧ (∀ i, i ∈ A → g i = true → Mover c i → e i ≠ 0) := by
  classical
  have h : ∀ i, ∃ e ∈ O c i,
      RingRandomized.round program n A o (fun i _ => g i) c i = c i + (e : ZMod n) ∧
      (i ∉ A ∨ g i = false → e = 0) ∧ (i ∈ A → g i = true → Mover c i → e ≠ 0) := by
    intro i
    by_cases hA : i ∈ A
    · cases hg : g i
      · refine ⟨0, by simp [O], ?_, by simp, by simp⟩
        refine (round_mem c A o _ hA).trans ?_; simp [hg, moveBy]
      · obtain ⟨⟨e, he, h1, h2⟩, -⟩ := move_opt hn c (o i) i
        refine ⟨e, he, ?_, by simp [hA], fun _ _ => h2⟩
        refine (round_mem c A o _ hA).trans ?_; rw [← h1]; simp [hg]
    · exact ⟨0, by simp [O], (round_not_mem c A o _ hA).trans (by simp), by simp, fun h => absurd h hA⟩
  choose e he using h
  exact ⟨e, fun i => (he i).1, fun i => (he i).2.1, fun i => (he i).2.2.1, fun i => (he i).2.2.2⟩

/-- A round that activates no `Mover` changes nothing. -/
theorem round_idle (hn : 5 ≤ n) (c : Placement n 4) (A : Set (Fin 4)) (o g : Fin 4 → Bool)
    (hA : ∀ i ∈ A, ¬ Mover c i) :
    RingRandomized.round program n A o (fun i _ => g i) c = c := by
  classical
  funext i
  by_cases hi : i ∈ A
  · cases hg : g i
    · refine (round_mem c A o _ hi).trans ?_; simp [hg, moveBy]
    · have := (move_opt hn c (o i) i).2 (hA i hi)
      refine (round_mem c A o _ hi).trans ?_; simpa [hg] using this
  · exact round_not_mem c A o _ hi

/-- The potential: a drop of the rank outweighs the fifteen other outcomes of the bits. -/
def W (c : Placement n 4) : ℕ := 16 ^ 12 - 16 ^ (12 - rank (VV c))

/-- The potential does not increase on average, and it drops when a `Mover` is activated. -/
theorem potential [NeZero n] (hn : 5 ≤ n) (hck : (List.range n).all (okRow n) = true)
    (c : Placement n 4) (hc : inv (VV c) = true) (A : Set (Fin 4)) (o : Fin 4 → Bool) :
    ((∃ i ∈ A, Mover c i) →
      ∑ g : Fin 4 → Bool, W (RingRandomized.round program n A o (fun i _ => g i) c) + 1 ≤
        2 ^ 4 * W c) ∧
    ∑ g : Fin 4 → Bool, W (RingRandomized.round program n A o (fun i _ => g i) c) ≤
      2 ^ 4 * W c := by
  classical
  have hcard : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by simp
  have main : (∃ i ∈ A, Mover c i) →
      ∑ g : Fin 4 → Bool, W (RingRandomized.round program n A o (fun i _ => g i) c) + 1 ≤
        2 ^ 4 * W c := by
    rintro ⟨i, hi, hm⟩
    obtain ⟨hr, -, hdec, -⟩ := (facts hck c).2 hc
    let g₀ : Fin 4 → Bool := fun j => decide (j = i)
    obtain ⟨e, he, h1, h2, h3⟩ := round_opt hn c A o g₀
    have hupd : RingRandomized.round program n A o (fun i _ => g₀ i) c =
        Function.update c i (c i + (e i : ZMod n)) := by
      funext j
      rw [h1]
      by_cases hj : j = i
      · subst hj; simp
      · rw [h2 j (Or.inr (by simp [g₀, hj])), Function.update_of_ne hj]; simp
    have hlt := hdec i (e i) (he i) (h3 i hi (by simp [g₀]) hm)
    rw [← hupd] at hlt
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)]
    have hrest : ∑ g ∈ Finset.univ.erase g₀,
        W (RingRandomized.round program n A o (fun i _ => g i) c) ≤ 15 * (16 ^ 12 - 1) := by
      refine (Finset.sum_le_card_nsmul _ _ (16 ^ 12 - 1) fun g _ => ?_).trans ?_
      · exact Nat.sub_le_sub_left (Nat.one_le_pow _ _ (by norm_num)) _
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard]; simp
    set d := RingRandomized.round program n A o (fun i _ => g₀ i) c
    have hp1 : 16 ^ (12 - rank (VV c)) * 16 ≤ 16 ^ (12 - rank (VV d)) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp2 : 16 ^ (12 - rank (VV d)) ≤ 16 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hWd : W d = 16 ^ 12 - 16 ^ (12 - rank (VV d)) := rfl
    have hWc : W c = 16 ^ 12 - 16 ^ (12 - rank (VV c)) := rfl
    rw [hWd, hWc]
    generalize 16 ^ (12 - rank (VV c)) = X at *
    generalize 16 ^ (12 - rank (VV d)) = Y at *
    norm_num at *
    omega
  refine ⟨main, ?_⟩
  by_cases h : ∃ i ∈ A, Mover c i
  · exact (Nat.le_succ _).trans (main h)
  · have : ∀ g : Fin 4 → Bool, W (RingRandomized.round program n A o (fun i _ => g i) c) = W c :=
      fun g => by rw [round_idle hn c A o g fun i hi hm => h ⟨i, hi, hm⟩]
    simp [this]

/-- A node with a robot is occupied. -/
theorem occupied_of_count (c : Placement n 4) (y : ZMod n) (h : ringCount c y ≠ 0) :
    ∃ i, c i = y := by
  obtain ⟨i, hi⟩ := Finset.card_ne_zero.mp h
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Before the final phase, a node that is surely visited is occupied. -/
theorem unv_early (hn : 5 ≤ n) (c : Placement n 4) (hc : isEarly (VV c) = true) (y : ZMod n)
    (h : Unv c y = false) : ringCount c y ≠ 0 := by
  intro h0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : (NV c true y).headD 0 = 0 := by
    simp [NV, List.range_succ_eq_map, h0, two]
  rw [Unv, unv, this, hc] at h
  exact absurd h (by simp)

/-- The finite check on the ring of `n ≥ 5` nodes gives exploration with probability 1. -/
theorem solves {w : ObliviousRingInstance} (hn : 5 ≤ w.n)
    (hck : (List.range w.n).all (okRow w.n) = true) : Solves program w := by
  intro c₀ hc₀ σ
  have : NeZero w.n := ⟨by omega⟩
  have hnext : ∀ ω t, pos program w.n σ c₀ ω (t + 1) =
      next program w.n σ t (trace program w.n σ c₀ ω t) (bitsAt ω t) := fun ω t =>
    congrArg Prod.fst (trace_succ_next oneBit w.n σ c₀ ω t)
  have hearly := (facts hck c₀).1 hc₀
  have hinv : ∀ ω t, inv (VV (pos program w.n σ c₀ ω t)) = true := by
    intro ω t
    induction t with
    | zero =>
      show inv (VV c₀) = true
      rw [inv, hearly, Bool.true_or]
    | succ t ih =>
      obtain ⟨e, he, h1, -, -⟩ := round_opt hn (pos program w.n σ c₀ ω t)
        (σ.act t (trace program w.n σ c₀ ω t).1 (trace program w.n σ c₀ ω t).2)
        (σ.orient t (trace program w.n σ c₀ ω t).1 (trace program w.n σ c₀ ω t).2) (bitsAt ω t)
      have := (((facts hck _).2 ih).2.1 e he).1
      rwa [← funext h1] at this
  have hcov : ∀ ω t y, Unv (pos program w.n σ c₀ ω t) y = false →
      ∃ s i, pos program w.n σ c₀ ω s i = y := by
    intro ω t
    induction t with
    | zero =>
      intro y hy
      obtain ⟨i, hi⟩ := occupied_of_count _ _ (unv_early hn c₀ hearly y hy)
      exact ⟨0, i, hi⟩
    | succ t ih =>
      intro y hy
      by_cases h0 : ringCount (pos program w.n σ c₀ ω (t + 1)) y = 0
      · apply ih
        obtain ⟨e, he, h1, -, -⟩ := round_opt hn (pos program w.n σ c₀ ω t)
          (σ.act t (trace program w.n σ c₀ ω t).1 (trace program w.n σ c₀ ω t).2)
          (σ.orient t (trace program w.n σ c₀ ω t).1 (trace program w.n σ c₀ ω t).2) (bitsAt ω t)
        have := (((facts hck _).2 (hinv ω t)).2.1 e he).2 y
        rw [← funext h1] at this
        by_contra hu
        have h2 := this (by simpa using hu) h0
        exact Bool.false_ne_true (hy.symm.trans h2)
      · obtain ⟨i, hi⟩ := occupied_of_count _ _ h0
        exact ⟨t + 1, i, hi⟩
  have hae := ae_eventually_not oneBit w.n σ c₀ W
    (fun t x => ∃ i ∈ σ.act t x.1 x.2, Mover x.1 i)
    (fun ω t => potential hn hck _ (hinv ω t) _ _)
  have hgood : ∀ᵐ ω ∂(coins program.robots),
      IsSSync (sched program w.n σ c₀ ω) → Explores (pos program w.n σ c₀ ω) := by
    filter_upwards [hae] with ω hω hs
    obtain ⟨T, hT⟩ := eventually_atTop.mp hω
    have hconst : ∀ d, pos program w.n σ c₀ ω (T + d) = pos program w.n σ c₀ ω T := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← add_assoc, hnext, ← ih]
        exact round_idle hn _ _ _ _ fun i hi hm => hT (T + d) (by omega) ⟨i, hi, hm⟩
    have hno : ∀ i, ¬ Mover (pos program w.n σ c₀ ω T) i := by
      intro i hm
      obtain ⟨t, ht, hi⟩ := hs.2 i T
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      refine hT (T + d) (by omega) ⟨i, hi, ?_⟩
      show Mover (pos program w.n σ c₀ ω (T + d)) i
      rwa [hconst d]
    refine ⟨fun y => hcov ω T y (((facts hck _).2 (hinv ω T)).2.2.2 hno y), T, fun t ht => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hconst d
  rw [measure_congr (eventuallyEqSet_univ.2 hgood), measure_univ]

/-- **[Devismes2010Small], Theorem 5 (p. 5)**: four probabilistic robots explore every ring of
`4 < n ≤ 8` nodes and stop, with probability 1. -/
theorem four_robots_explore (w : ObliviousRingInstance) (h : 4 < w.n ∧ w.n ≤ 8) :
    Solves program w := by
  have hck : (List.range w.n).all (okRow w.n) = true := by
    obtain ⟨h1, h2⟩ := h
    generalize w.n = n at *
    interval_cases n
    exacts [checked5, checked6, checked7, checked8]
  exact solves h.1 hck

end MobilityMatters.Survey.ObliviousExploration.RowsRingRandomizedSsync
