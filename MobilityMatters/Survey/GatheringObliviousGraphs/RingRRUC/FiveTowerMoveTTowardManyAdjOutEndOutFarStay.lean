module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# The 5-ring tower start, pair toward, hole-neighbours out, an end can step out: case FarStay (far robots stay)

Piece of hub task 2432 (`fiveTower_moveT_towardManyAdjOutEndOut`, via 1540, 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5). Same 5-ring tower start, model and known rule values as #2432 (`V1` fwd, `V2` bwd, `V3` moves, `M1` bwd, `M4` fwd; an end robot of three consecutive nodes can step out). Case FarStay: far robots of a four-node configuration stay in BOTH orientations (`move M2 = stay`, `move M3 = stay`). The other case of #2432 (`M2 = bwd` or `M3 = fwd`, far robots can cross) is proved in #2432's file by a rigid rotation by `-1` (order: robots on 3, one robot on 0, robots on 1, the other robots on 0); here the robots on 1 stay at that step, so it fails.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndOutFarStay` | proof obligation |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-!
## Proof (hub task 2818)

Split by the middle view `{0,1,4}` of three consecutive nodes (symmetric): it stays (case
MidStay), or it moves to the side of the adversary's choice (case MidMove).  In each case an
EXPLICIT ADVERSARY, found by search (`ownscratch/lane3/t2818b/strong.py`, `gen.py`).

The robots are put in eight classes: five single robots `a1`, `a2` (on `0`), `b1` (on `1`),
`c1`, `c2` (on `3`), and three blocks `A`, `B`, `C` (the other robots on `0`, `1`, `3`; any
size, possibly empty).  The round-robin order lists the classes in a fixed order (`Tuple.sort`
of the class).  A table gives the node of every class at the start of each round; the run
ends in a cycle of rows (MidMove: rows `1..9`, period 9; MidStay: rows `2..16`, period 15, a
three-round period that rotates the ring by `3`, unrolled).  Within a round a robot sits at
its class's node of the next row once it has been activated.

The run is arranged so that the occupied nodes are always the nodes of the five single
robots (the blocks only ever stand on, and move to, nodes that a single robot occupies), so
every robot of a block sees the same view.  `fsOK` checks, for every row and every active
class, that every class stands on such a node, that the move of the class is the move the
known rule values allow from that view (`fsLegal`), and that two nodes are occupied; it is
checked by `decide +kernel`.  `fsRun` turns a checked table into an execution.
-/

/-- The indicator of a list of nodes. -/
def fsV (l : List (ZMod 5)) (z : ZMod 5) : Bool := decide (z ∈ l)

/-- Two sets of nodes of the 5-ring (as indicators) agree. -/
def fsEqv (f g : ZMod 5 → Bool) : Bool :=
  f 0 == g 0 && (f 1 == g 1 && (f 2 == g 2 && (f 3 == g 3 && f 4 == g 4)))

/-- If `fsEqv f g = true`, i.e. `f` and `g` agree at `0, 1, 2, 3, 4`, then they agree at every `z : ZMod 5`. -/
private theorem fsEqv_spec {f g : ZMod 5 → Bool} (h : fsEqv f g = true) (z : ZMod 5) :
    f z = g z := by
  have hz : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  simp only [fsEqv, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  rcases hz z with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The occupied nodes seen from `p` with orientation `o`. -/
def fsRel (P : ZMod 5 → Bool) (p : ZMod 5) (o : Bool) (z : ZMod 5) : Bool :=
  P (p + sign o * z)

/-- The move by `d` from `p` in the configuration `P` is allowed by the known rule values,
with orientation `o`. -/
def fsLegalO (mid : Bool) (P : ZMod 5 → Bool) (p d : ZMod 5) (o : Bool) : Bool :=
  (fsEqv (fsRel P p o) (fsV [0, 1, 3]) && d == sign o) ||
  ((fsEqv (fsRel P p o) (fsV [0, 2, 4]) && d == -sign o) ||
  ((fsEqv (fsRel P p o) (fsV [0, 2, 3]) &&
      (fsEqv (fsRel P p (!o)) (fsV [0, 2, 3]) && d == sign o)) ||
  ((fsEqv (fsRel P p o) (fsV [0, 2, 3, 4]) && d == -sign o) ||
  ((fsEqv (fsRel P p o) (fsV [0, 1, 2, 3]) && d == sign o) ||
  ((fsEqv (fsRel P p o) (fsV [0, 1, 3, 4]) && d == 0) ||
  ((fsEqv (fsRel P p o) (fsV [0, 1, 2, 4]) && d == 0) ||
  ((fsEqv (fsRel P p o) (fsV [0, 1, 2]) &&
      (fsEqv (fsRel P p (!o)) (fsV [0, 3, 4]) && d == -sign o)) ||
  ((mid == false && (fsEqv (fsRel P p o) (fsV [0, 1, 4]) && d == 0)) ||
  (mid == true && (fsEqv (fsRel P p o) (fsV [0, 1, 4]) &&
      (fsEqv (fsRel P p (!o)) (fsV [0, 1, 4]) && d == sign o)))))))))))

/-- The move by `d` from `p` is allowed, for some orientation. -/
def fsLegal (mid : Bool) (P : ZMod 5 → Bool) (p d : ZMod 5) : Bool :=
  fsLegalO mid P p d true || fsLegalO mid P p d false

/-- If the occupied-node indicator `fsRel P p o` agrees with the indicator `fsV l` of the list `l` (via `fsEqv`), then the `1`/`0` view function at `p + sign o * z` is exactly the membership indicator of `l`. -/
private theorem fsView {P : ZMod 5 → Bool} {p : ZMod 5} {o : Bool} {l : List (ZMod 5)}
    (h : fsEqv (fsRel P p o) (fsV l) = true) :
    (fun z => if P (p + sign o * z) = true then 1 else 0) =
      fun z => if z ∈ l then 1 else 0 := by
  funext z
  have hz := fsEqv_spec h z
  simp only [fsRel, fsV] at hz
  rw [hz]
  simp

/-- Given the known rule values `h3` (`{0,2,3}` does not stay), `h1` (`{0,1,3}` moves `.fwd`), `h2` (`{0,2,4}` moves `.bwd`), `hA1` (`{0,2,3,4}` moves `.bwd`), `hA4` (`{0,1,2,3}` moves `.fwd`), `hM2s` (`{0,1,3,4}` stays) and `hM3s` (`{0,1,2,4}` stays), the end-step-out disjunction `hout`, and the middle-view hypotheses `hmidS`/`hmidM` selecting `.stay` or non-`.stay` for `{0,1,4}` according as `mid = false` or `mid = true`, any move accepted by `fsLegal mid P p d` is realised by some orientation `o`: `sign o * (alg.move 5 (fun z => if P (p + sign o * z) = true then 1 else 0)).delta = d`. -/
private theorem fsRule (alg : RingProgram) (mid : Bool)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (h2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hA1 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hA4 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hM2s : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hM3s : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (hout : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hmidS : mid = false → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay)
    (hmidM : mid = true → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (P : ZMod 5 → Bool) (p d : ZMod 5) (h : fsLegal mid P p d = true) :
    ∃ o : Bool, sign o *
      (alg.move 5 (fun z => if P (p + sign o * z) = true then 1 else 0)).delta = d := by
  have e3 (a b c : ZMod 5) : (fun z : ZMod 5 => if z = a ∨ z = b ∨ z = c then 1 else 0) =
      fun z => if z ∈ [a, b, c] then 1 else 0 := by
    funext z
    simp
  have e4 (a b c e : ZMod 5) :
      (fun z : ZMod 5 => if z = a ∨ z = b ∨ z = c ∨ z = e then 1 else 0) =
      fun z => if z ∈ [a, b, c, e] then 1 else 0 := by
    funext z
    simp
  rw [e3] at h3 h1 h2 hout hmidS hmidM
  rw [e3] at hout
  rw [e4] at hA1 hA4 hM2s hM3s
  obtain ⟨o, ho⟩ : ∃ o, fsLegalO mid P p d o = true := by
    simp only [fsLegal, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  simp only [fsLegalO, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
  rcases ho with ⟨hv, hd⟩ | ⟨hv, hd⟩ | ⟨hv, hv', hd⟩ | ⟨hv, hd⟩ | ⟨hv, hd⟩ | ⟨hv, hd⟩ |
      ⟨hv, hd⟩ | ⟨hv, hv', hd⟩ | ⟨hmid, hv, hd⟩ | ⟨hmid, hv, hv', hd⟩
  · exact ⟨o, by rw [fsView hv, h1, hd]; simp [Move.delta]⟩
  · exact ⟨o, by rw [fsView hv, h2, hd]; simp [Move.delta]⟩
  · cases hmv : alg.move 5 (fun z : ZMod 5 => if z ∈ ([0, 2, 3] : List (ZMod 5)) then 1 else 0) with
    | stay => exact (h3 hmv).elim
    | fwd => exact ⟨o, by rw [fsView hv, hmv, hd]; simp [Move.delta]⟩
    | bwd => exact ⟨!o, by rw [fsView hv', hmv, hd, sign_not]; simp [Move.delta]⟩
  · exact ⟨o, by rw [fsView hv, hA1, hd]; simp [Move.delta]⟩
  · exact ⟨o, by rw [fsView hv, hA4, hd]; simp [Move.delta]⟩
  · exact ⟨o, by rw [fsView hv, hM2s, hd]; simp [Move.delta]⟩
  · exact ⟨o, by rw [fsView hv, hM3s, hd]; simp [Move.delta]⟩
  · rcases hout with hmv | hmv
    · exact ⟨o, by rw [fsView hv, hmv, hd]; simp [Move.delta]⟩
    · exact ⟨!o, by rw [fsView hv', hmv, hd, sign_not]; simp [Move.delta]⟩
  · exact ⟨o, by rw [fsView hv, hmidS hmid, hd]; simp [Move.delta]⟩
  · cases hmv : alg.move 5 (fun z : ZMod 5 => if z ∈ ([0, 1, 4] : List (ZMod 5)) then 1 else 0) with
    | stay => exact (hmidM hmid hmv).elim
    | fwd => exact ⟨o, by rw [fsView hv, hmv, hd]; simp [Move.delta]⟩
    | bwd => exact ⟨!o, by rw [fsView hv', hmv, hd, sign_not]; simp [Move.delta]⟩

/-- If every robot position `q j` is occupied in `P` (`hall`) and every node with `P x = true` is occupied by some robot (`hex`), then the actual destination `dest .none alg q o a` equals the formula computed from `P`: `q a + sign o * (alg.move 5 (fun z => if P (q a + sign o * z) = true then 1 else 0)).delta`. -/
private theorem fsDest (alg : RingProgram) (q : Fin alg.robots → ZMod 5) (P : ZMod 5 → Bool)
    (hall : ∀ j, P (q j) = true) (hex : ∀ x, P x = true → ∃ j, q j = x)
    (a : Fin alg.robots) (o : Bool) :
    dest .none alg q o a =
      q a + sign o * (alg.move 5 (fun z => if P (q a + sign o * z) = true then 1 else 0)).delta := by
  have hv : view .none q (q a) o = fun z => if P (q a + sign o * z) = true then 1 else 0 := by
    funext z
    show min (count q (q a + sign o * z)) 1 = _
    split_ifs with h
    · obtain ⟨j, hj⟩ := hex _ h
      have hp : 0 < count q (q a + sign o * z) :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      omega
    · have hz : count q (q a + sign o * z) = 0 := by
        unfold count
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hj
        apply h
        rw [← hj]
        exact hall j
      simp [hz]
  show q a + sign o * (alg.move 5 (view .none q (q a) o)).delta = _
  rw [hv]

/-- The cyclic index `t % k` as a `Fin k`, requiring `0 < k`. -/
def fsIdx {k : ℕ} (hk : 0 < k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt _ hk⟩

/-- The division algorithm step for `t + 1` in base `k` (`0 < k`): either `t % k + 1 < k`, so the remainder increases by `1` and the quotient is unchanged, or `t % k + 1 = k`, so the remainder wraps to `0` and the quotient increases by `1`. -/
private theorem fs_divmod {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (t % k + 1 < k ∧ (t + 1) % k = t % k + 1 ∧ (t + 1) / k = t / k) ∨
    (t % k + 1 = k ∧ (t + 1) % k = 0 ∧ (t + 1) / k = t / k + 1) := by
  have ht : t + 1 = (t % k + 1) + k * (t / k) := by
    have h := Nat.mod_add_div t k
    omega
  have hlt := Nat.mod_lt t hk
  by_cases h : t % k + 1 < k
  · left
    refine ⟨h, ?_, ?_⟩
    · rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    · rw [ht, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt h, zero_add]
  · right
    have he : t % k + 1 = k := by omega
    refine ⟨he, ?_, ?_⟩
    · rw [ht, he, Nat.add_mul_mod_self_left, Nat.mod_self]
    · rw [ht, he, Nat.add_mul_div_left _ _ hk, Nat.div_self hk]
      omega

/-- The row of round `r`. -/
def fsRow {L : ℕ} (nx : Fin L → Fin L) (r0 : Fin L) : ℕ → Fin L
  | 0 => r0
  | r + 1 => nx (fsRow nx r0 r)

/-- The node `x` is occupied by a single robot when class `c` is active in row `ρ`. -/
def fsIn {m L : ℕ} (sg : Fin m → Bool) (nx : Fin L → Fin L)
    (tab : Fin L → Fin m → ZMod 5) (ρ : Fin L) (c : Fin m) (x : ZMod 5) : Bool :=
  (List.finRange m).any fun c' => sg c' && ((if c' < c then tab (nx ρ) c' else tab ρ c') == x)

/-- If `fsIn sg nx tab ρ c x = true`, then some class `c'` is a single robot (`sg c' = true`) and stands at `x` in row `ρ`, or in row `nx ρ` when `c' < c` (classes earlier than the active class `c` have already moved). -/
private theorem fsIn_spec {m L : ℕ} {sg : Fin m → Bool} {nx : Fin L → Fin L}
    {tab : Fin L → Fin m → ZMod 5} {ρ : Fin L} {c : Fin m} {x : ZMod 5}
    (h : fsIn sg nx tab ρ c x = true) :
    ∃ c', sg c' = true ∧ (if c' < c then tab (nx ρ) c' else tab ρ c') = x := by
  simp only [fsIn, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    beq_iff_eq] at h
  exact h

/-- The check of a table. -/
def fsOK (mid : Bool) {m L : ℕ} (sg : Fin m → Bool) (nx : Fin L → Fin L)
    (tab : Fin L → Fin m → ZMod 5) : Bool :=
  (List.finRange L).all fun ρ => (List.finRange m).all fun c =>
    ((List.finRange m).all fun c' =>
        fsIn sg nx tab ρ c (if c' < c then tab (nx ρ) c' else tab ρ c')) &&
    ((sg c || fsIn sg nx tab ρ c (tab (nx ρ) c)) &&
    (fsLegal mid (fsIn sg nx tab ρ c) (tab ρ c) (tab (nx ρ) c - tab ρ c) &&
    (([0, 1, 2, 3, 4] : List (ZMod 5)).any fun x => ([0, 1, 2, 3, 4] : List (ZMod 5)).any fun y =>
      fsIn sg nx tab ρ c x && (fsIn sg nx tab ρ c y && x != y))))

/-- If the whole table passes `fsOK mid sg nx tab`, then for every row `ρ` and class `c`: every class position (in row `nx ρ` if it precedes `c`, else row `ρ`) is occupied by a single robot (`fsIn … = true`); `c` is itself a single (`sg c = true`) or its destination `tab (nx ρ) c` is occupied; the move from `tab ρ c` to `tab (nx ρ) c` is allowed by `fsLegal mid (fsIn sg nx tab ρ c)`; and at least two distinct nodes `x ≠ y` are occupied. -/
private theorem fsOK_spec {mid : Bool} {m L : ℕ} {sg : Fin m → Bool} {nx : Fin L → Fin L}
    {tab : Fin L → Fin m → ZMod 5} (h : fsOK mid sg nx tab = true) (ρ : Fin L) (c : Fin m) :
    (∀ c', fsIn sg nx tab ρ c (if c' < c then tab (nx ρ) c' else tab ρ c') = true) ∧
    (sg c = true ∨ fsIn sg nx tab ρ c (tab (nx ρ) c) = true) ∧
    fsLegal mid (fsIn sg nx tab ρ c) (tab ρ c) (tab (nx ρ) c - tab ρ c) = true ∧
    (∃ x y, fsIn sg nx tab ρ c x = true ∧ fsIn sg nx tab ρ c y = true ∧ x ≠ y) := by
  simp only [fsOK, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h1, h2, h3, x, -, y, -, hx, hy, hxy⟩ := h ρ c
  exact ⟨h1, h2, h3, x, y, hx, hy, hxy⟩

/-- **A checked table gives a non-gathering execution.** -/
private theorem fsRun (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn₀ : 3 ≤ 5) (start : (k : ℕ) → Fin k → ZMod 5) (mid : Bool)
    (hR : ∀ P p d, fsLegal mid P p d = true → ∃ o : Bool, sign o *
      (alg.move 5 (fun z => if P (p + sign o * z) = true then 1 else 0)).delta = d)
    {m L : ℕ} (sg : Fin m → Bool) (nx : Fin L → Fin L) (tab : Fin L → Fin m → ZMod 5)
    (r0 : Fin L) (hok : fsOK mid sg nx tab = true)
    (g : Fin alg.robots → Fin m) (rep : Fin m → Fin alg.robots)
    (hrep : ∀ c, sg c = true → g (rep c) = c) (huniq : ∀ j, sg (g j) = true → j = rep (g j))
    (hstart : ∀ j, start alg.robots j = tab r0 (g j)) (hk : 0 < alg.robots) :
    ∃ e : Execution axes ⟨5, hn₀, start⟩ alg, ¬ Gathers e.pos := by
  classical
  let π := Tuple.sort g
  have hmono : Monotone (g ∘ π) := Tuple.monotone_sort g
  let R : ℕ → Fin L := fsRow nx r0
  have hR1 (r : ℕ) : R (r + 1) = nx (R r) := rfl
  let p : ℕ → Fin alg.robots → ZMod 5 := fun t j =>
    if (π.symm j).val < t % alg.robots then tab (nx (R (t / alg.robots))) (g j)
    else tab (R (t / alg.robots)) (g j)
  let act : ℕ → Fin alg.robots := fun t => π (fsIdx hk t)
  have hi (t : ℕ) : π.symm (act t) = fsIdx hk t := by simp [act]
  have hnext (t : ℕ) (j : Fin alg.robots) :
      p (t + 1) j = if j = act t then tab (nx (R (t / alg.robots))) (g j) else p t j := by
    have hj : j = act t ↔ (π.symm j).val = t % alg.robots := by
      constructor
      · rintro rfl
        rw [hi]
        rfl
      · intro h
        have he : π.symm j = fsIdx hk t := Fin.ext h
        show j = π (fsIdx hk t)
        rw [← he, π.apply_symm_apply]
    have hlt := (π.symm j).isLt
    rcases fs_divmod hk t with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [p, h2, h3, hj]
      split_ifs <;> first | rfl | omega
    · simp only [p, h2, h3, hj, hR1]
      split_ifs <;> first | rfl | omega
  have hbefore (t : ℕ) (j : Fin alg.robots) (h : (π.symm j).val < t % alg.robots) :
      g j ≤ g (act t) := by
    have hh := hmono (show π.symm j ≤ fsIdx hk t from Fin.le_def.mpr (le_of_lt h))
    simpa [Function.comp, act] using hh
  have hafter (t : ℕ) (j : Fin alg.robots) (h : ¬ (π.symm j).val < t % alg.robots) :
      g (act t) ≤ g j := by
    have hh := hmono (show fsIdx hk t ≤ π.symm j from Fin.le_def.mpr (not_lt.mp h))
    simpa [Function.comp, act] using hh
  have hsnap (t : ℕ) :
      (∀ j, fsIn sg nx tab (R (t / alg.robots)) (g (act t)) (p t j) = true) ∧
      (∀ x, fsIn sg nx tab (R (t / alg.robots)) (g (act t)) x = true → ∃ j, p t j = x) ∧
      p t (act t) = tab (R (t / alg.robots)) (g (act t)) := by
    obtain ⟨hA, hB, -, -⟩ := fsOK_spec hok (R (t / alg.robots)) (g (act t))
    have hna : ¬ (π.symm (act t)).val < t % alg.robots := by
      rw [hi]
      exact lt_irrefl _
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases hd : (π.symm j).val < t % alg.robots
      · rcases lt_or_eq_of_le (hbefore t j hd) with hlt | heq
        · have := hA (g j)
          rw [ite_eq_left hlt] at this
          simp only [p, ite_eq_left hd]
          exact this
        · rcases hB with hsg | hin
          · exfalso
            have hj := huniq j (by rw [heq]; exact hsg)
            have ha := huniq (act t) hsg
            rw [heq, ← ha] at hj
            subst hj
            exact hna hd
          · simp only [p, ite_eq_left hd]
            rw [heq]
            exact hin
      · have := hA (g j)
        rw [ite_eq_right (not_lt.mpr (hafter t j hd))] at this
        simp only [p, ite_eq_right hd]
        exact this
    · intro x hx
      obtain ⟨c', hsg, hc'⟩ := fsIn_spec hx
      have hg := hrep c' hsg
      refine ⟨rep c', ?_⟩
      by_cases hlt : c' < g (act t)
      · rw [ite_eq_left hlt] at hc'
        have hd : (π.symm (rep c')).val < t % alg.robots := by
          by_contra hn
          have := hafter t _ hn
          rw [hg] at this
          exact absurd hlt (not_lt.mpr this)
        simp only [p, ite_eq_left hd, hg]
        exact hc'
      · rw [ite_eq_right hlt] at hc'
        have hd : ¬ (π.symm (rep c')).val < t % alg.robots := by
          intro hd
          have hle := hbefore t _ hd
          rw [hg] at hle
          have heq : c' = g (act t) := le_antisymm hle (not_lt.mp hlt)
          have ha := huniq (act t) (by rw [← heq]; exact hsg)
          rw [← heq] at ha
          rw [← ha] at hd
          exact hna hd
        simp only [p, ite_eq_right hd, hg]
        exact hc'
    · simp only [p, ite_eq_right hna]
  have hadv (t : ℕ) : ∃ o : Bool,
      dest .none alg (p t) o (act t) = tab (nx (R (t / alg.robots))) (g (act t)) := by
    obtain ⟨hall, hex, hpa⟩ := hsnap t
    obtain ⟨-, -, hL, -⟩ := fsOK_spec hok (R (t / alg.robots)) (g (act t))
    obtain ⟨o, hmv⟩ := hR _ _ _ hL
    refine ⟨o, ?_⟩
    rw [fsDest alg (p t) _ hall hex, hpa, hmv]
    ring
  refine ⟨{ pos := p
            active := fun t => {act t}
            orient := fun t _ => Classical.choose (hadv t)
            start := ?_
            step_active := ?_
            step_idle := ?_
            sched := ?_ }, ?_⟩
  · funext j
    show p 0 j = start alg.robots j
    simp only [p, Nat.zero_mod, Nat.zero_div, Nat.not_lt_zero, ite_false]
    exact (hstart j).symm
  · intro t j hj
    have hj' : j = act t := hj
    subst hj'
    rw [hm, hnext, ite_eq_left rfl]
    exact (Classical.choose_spec (hadv t)).symm
  · intro t j hj
    have hj' : j ≠ act t := fun h => hj (Set.mem_singleton_iff.mpr h)
    rw [hnext, ite_eq_right hj']
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, fun a t => ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩⟩,
      ⟨π, fun t j htj => ?_⟩⟩
    · have := Nat.le_mul_of_pos_left t hk
      omega
    · have hi' : fsIdx hk (alg.robots * t + (π.symm a).val) = π.symm a :=
        Fin.ext (by simp [fsIdx, Nat.mod_eq_of_lt (π.symm a).isLt])
      show a = π (fsIdx hk (alg.robots * t + (π.symm a).val))
      rw [hi', π.apply_symm_apply]
    · show ({π (fsIdx hk t)} : Set (Fin alg.robots)) = {π j}
      rw [show fsIdx hk t = j from Fin.ext htj]
  · apply not_gathers_of_forall
    intro t hg
    obtain ⟨-, hex, -⟩ := hsnap t
    obtain ⟨-, -, -, x, y, hx, hy, hxy⟩ := fsOK_spec hok (R (t / alg.robots)) (g (act t))
    obtain ⟨i, hi⟩ := hex x hx
    obtain ⟨j, hj⟩ := hex y hy
    apply hxy
    rw [← hi, ← hj]
    exact hg i j

/-- **The classes of the start**: `a1`, `A`, `b1` are classes `0`, `1`, `2`; `B`, `c1` are
`3`, `4` in some order; `C`, `c2`, `a2` are `5`, `6`, `7`. -/
private theorem fsCase (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (mid : Bool)
    (hR : ∀ P p d, fsLegal mid P p d = true → ∃ o : Bool, sign o *
      (alg.move 5 (fun z => if P (p + sign o * z) = true then 1 else 0)).delta = d)
    {L : ℕ} (nx : Fin L → Fin L) (tab : Fin L → Fin 8 → ZMod 5) (r0 : Fin L)
    (sg : Fin 8 → Bool) (kB kc1 : Fin 8)
    (hkk : (kB = 3 ∧ kc1 = 4) ∨ (kB = 4 ∧ kc1 = 3))
    (hsg : ∀ c, sg c = true ↔ (c = 0 ∨ c = 2 ∨ c = kc1 ∨ c = 6 ∨ c = 7))
    (h0 : tab r0 0 = 0 ∧ tab r0 1 = 0 ∧ tab r0 2 = 1 ∧ tab r0 kB = 1 ∧ tab r0 kc1 = 3 ∧
      tab r0 5 = 3 ∧ tab r0 6 = 3 ∧ tab r0 7 = 0)
    (hok : fsOK mid sg nx tab = true) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn₀, start⟩
  change n = 5 at h5
  subst n
  obtain ⟨hall, ⟨i0, j0, hij0, hi0, hj0⟩, ⟨b, hb⟩, -⟩ := hn
  obtain ⟨i3, j3, hij3, hi3, hj3⟩ := hc
  obtain ⟨e0, e1, e2, eB, ec1, e5, e6, e7⟩ := h0
  let s := start alg.robots
  change ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3 at hall
  change s i0 = 0 at hi0
  change s j0 = 0 at hj0
  change s b = 1 at hb
  change s i3 = 3 at hi3
  change s j3 = 3 at hj3
  have hne {x y : Fin alg.robots} {u v : ZMod 5} (hx : s x = u) (hy : s y = v) (huv : u ≠ v) :
      x ≠ y := by
    intro h
    apply huv
    rw [← hx, ← hy, h]
  have d01 : (0 : ZMod 5) ≠ 1 := by decide
  have d03 : (0 : ZMod 5) ≠ 3 := by decide
  have d13 : (1 : ZMod 5) ≠ 3 := by decide
  have n1 : i0 ≠ b := hne hi0 hb d01
  have n2 : j0 ≠ b := hne hj0 hb d01
  have n3 : i0 ≠ i3 := hne hi0 hi3 d03
  have n4 : i0 ≠ j3 := hne hi0 hj3 d03
  have n5 : j0 ≠ i3 := hne hj0 hi3 d03
  have n6 : j0 ≠ j3 := hne hj0 hj3 d03
  have n7 : b ≠ i3 := hne hb hi3 d13
  have n8 : b ≠ j3 := hne hb hj3 d13
  let g : Fin alg.robots → Fin 8 := fun j =>
    if j = i0 then 0 else if j = j0 then 7 else if j = b then 2 else if j = i3 then kc1
    else if j = j3 then 6 else if s j = 0 then 1 else if s j = 1 then kB else 5
  let rep : Fin 8 → Fin alg.robots := fun c =>
    if c = 0 then i0 else if c = 7 then j0 else if c = 2 then b else if c = kc1 then i3 else j3
  have hk : 0 < alg.robots := Fin.pos i0
  refine fsRun axes hm hs ho alg hn₀ start mid hR sg nx tab r0 hok g rep ?_ ?_ ?_ hk
  · intro c hc
    rw [hsg] at hc
    rcases hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp [g, rep, hij0.symm, hij3.symm, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm,
      n7.symm, n8.symm]
  · intro j hj
    dsimp only [g] at hj ⊢
    rcases hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    split_ifs at hj ⊢ with h1 h2 h3 h4 h5 h6 h7 <;>
    first
      | (rw [hsg] at hj; exact absurd hj (by decide))
      | (subst_vars; simp [rep])
  · intro j
    show s j = tab r0 (g j)
    dsimp only [g]
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · rw [h1, hi0, e0]
    · rw [h2, hj0, e7]
    · rw [h3, hb, e2]
    · rw [h4, hi3, ec1]
    · rw [h5, hj3, e6]
    · rw [h6, e1]
    · rw [h7, eB]
    · rcases hall j with h | h | h
      · exact absurd h h6
      · exact absurd h h7
      · rw [h, e5]

/-- Case MidMove: the table (classes `a1, A, b1, B, c1, C, c2, a2`). -/
def fsTabM : Fin 10 → Fin 8 → ZMod 5 :=
  ![![0, 0, 1, 1, 3, 3, 3, 0],
    ![1, 1, 0, 0, 2, 2, 2, 4],
    ![1, 1, 0, 0, 1, 1, 1, 3],
    ![0, 0, 1, 1, 0, 0, 0, 2],
    ![4, 0, 1, 1, 0, 0, 0, 1],
    ![3, 1, 0, 0, 1, 1, 1, 0],
    ![2, 0, 4, 0, 1, 1, 1, 0],
    ![1, 1, 3, 1, 0, 0, 0, 1],
    ![0, 0, 2, 0, 4, 0, 0, 1],
    ![0, 0, 1, 1, 3, 1, 1, 0]]

/-- The next row in the MidMove table of `Fin 10` rows: row `9` wraps to row `1`, and every other row `ρ` goes to `ρ + 1` (the cycle `1, …, 9`). -/
def fsNxM (ρ : Fin 10) : Fin 10 := if ρ = 9 then 1 else ρ + 1

/-- Which classes are single robots in the MidMove table, in the class order `a1, A, b1, B, c1, C, c2, a2`: classes `0, 2, 4, 6, 7` are single robots and the blocks `1, 3, 5` are not. -/
def fsSgM : Fin 8 → Bool := ![true, false, true, false, true, false, true, true]

/-- Case MidStay: the table (classes `a1, A, b1, c1, B, C, c2, a2`). -/
def fsTabS : Fin 17 → Fin 8 → ZMod 5 :=
  ![![0, 0, 1, 3, 1, 3, 3, 0],
    ![1, 1, 0, 2, 1, 2, 2, 4],
    ![1, 1, 0, 1, 1, 1, 1, 3],
    ![0, 0, 1, 0, 0, 0, 0, 4],
    ![0, 0, 2, 4, 4, 4, 4, 0],
    ![4, 4, 3, 4, 4, 4, 4, 1],
    ![3, 3, 4, 3, 3, 3, 3, 2],
    ![3, 3, 0, 2, 2, 2, 2, 3],
    ![2, 2, 1, 2, 2, 2, 2, 4],
    ![1, 1, 2, 1, 1, 1, 1, 0],
    ![1, 1, 3, 0, 0, 0, 0, 1],
    ![0, 0, 4, 0, 0, 0, 0, 2],
    ![4, 4, 0, 4, 4, 4, 4, 3],
    ![4, 4, 1, 3, 3, 3, 3, 4],
    ![3, 3, 2, 3, 3, 3, 3, 0],
    ![2, 2, 3, 2, 2, 2, 2, 1],
    ![2, 2, 4, 1, 1, 1, 1, 2]]

/-- The next row in the MidStay table of `Fin 17` rows: row `16` wraps to row `2`, and every other row `ρ` goes to `ρ + 1` (the cycle `2, …, 16`). -/
def fsNxS (ρ : Fin 17) : Fin 17 := if ρ = 16 then 2 else ρ + 1

/-- Which classes are single robots in the MidStay table, in the class order `a1, A, b1, c1, B, C, c2, a2`: classes `0, 2, 3, 6, 7` are single robots and the blocks `1, 4, 5` are not. -/
def fsSgS : Fin 8 → Bool := ![true, false, true, true, false, false, true, true]

private theorem fsOKM : fsOK true fsSgM fsNxM fsTabM = true := by decide +kernel

private theorem fsOKS : fsOK false fsSgS fsNxS fsTabS = true := by decide +kernel

theorem fiveTower_moveT_towardManyAdjOutEndOutFarStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hM2s : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hM3s : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (hout : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  have h5' := h5
  rcases w with ⟨n, hn₀, start⟩
  change n = 5 at h5'
  subst h5'
  by_cases hMd : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay
  · exact fsCase axes hm hs ho alg _ h5 hn hc false
      (fsRule alg false h3 h1 h2 hA1 hA4 hM2s hM3s hout (fun _ => hMd)
        (fun h => absurd h (by decide)))
      fsNxS fsTabS 0 fsSgS 4 3 (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) fsOKS
  · exact fsCase axes hm hs ho alg _ h5 hn hc true
      (fsRule alg true h3 h1 h2 hA1 hA4 hM2s hM3s hout (fun h => absurd h (by decide))
        (fun _ => hMd))
      fsNxM fsTabM 0 fsSgM 3 4 (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) fsOKM

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
