module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Emmovemod
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Emmovegrouporder
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupEmmovecut

@[expose] public section

/-!
# The 5-ring tower start, pair robots toward, hole-neighbours step out: case MidMove (ends never step out and can stay, the middle robot moves)

Piece of hub task 1540 (`RingRRUC.fiveTower_moveT_towardManyAdjOut`, via 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Known rule values: `V1 = {0,1,3}` fwd and `V2 = {0,2,4}` bwd (pair robots on `0`, `1` always cross to the partner), `V3 = {0,2,3}` moves (the robot on `3` of `{0,1,3}` steps to `2` or `4`, adversary's choice), `M1 = {0,2,3,4}` bwd and `M4 = {0,1,2,3}` fwd (in a four-node configuration a robot next to the hole always steps OUT, to the far node beside it).  Further views: `M2 = {0,1,3,4}`, `M3 = {0,1,2,4}` (far robot, two steps from the hole: `M2`/fwd and `M3`/bwd step toward the hole); three consecutive nodes: middle view `{0,1,4}`, end views `{0,1,2}` and `{0,3,4}` (`{0,1,2}`/bwd and `{0,3,4}`/fwd step OUT of the block, `{0,1,2}`/fwd and `{0,3,4}`/bwd step IN, onto the middle node).

Case: far robots never step toward the hole, ends of three consecutive nodes never step out but can stay, and the middle robot of three consecutive nodes moves (`move {0,1,4} ≠ stay`, symmetric view: the adversary picks the side).  Exhaustive search (`python3 ownscratch/lane1/t1540/t4.py`, k ≤ 7): when one end view steps in (`{0,1,2} = fwd` or `{0,3,4} = bwd`) a run exists with no further view, order `01033` pattern (the `a-1` first robots on `0`, one on `1`, the last on `0`, the other robots on `1`, then all on `3`); when both end views stay the run uses the two-node view `{0,2}`/`{0,3}` (distance-two pair) and the order `00133` pattern (all robots on `0`, then those on `1`, then those on `3`).  Split further by those values if needed, with an explicit adversary per case.  Trace runs with `python3 ownscratch/lane1/t1540/tr2.py "{13:0,11:0,9:1,3:0,12:0,2:0,4:0}" any 2,1,2 3,1,3` (masks: middle `9`, end `3` and `12`, `{0,2}=2`, `{0,3}=4`).

The proof orders the robots by their start node and uses that fixed order in every round.
Depending on the distance-two pair view, the execution reaches a stationary pair,
maintains a single robot shuttling through the middle node, or repeats a sweep translated around the ring.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutMidMove` | PROVED (CONDITIONAL: stated start and move-rule hypotheses) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- A move rule on the 5-ring: it maps a view `ZMod 5 → ℕ` (the indicator, as 0 or 1, of which nodes at offset `z` are occupied, with no multiplicity detection) to a `Move` (`stay`, `fwd` or `bwd`). It is the type of `alg.move 5`. -/
abbrev MidMoveRule := (ZMod 5 → ℕ) → Move

/-- The set of occupied nodes of a configuration `c : Fin k → ZMod 5`, i.e. the image of `c` (the nodes carrying at least one of the `k` robots). -/
def midMoveOcc {k : ℕ} (c : Fin k → ZMod 5) : Finset (ZMod 5) :=
  Finset.univ.image c

/-- Membership in `midMoveOcc c`: a node `x` is occupied exactly when some robot `i` satisfies `c i = x`. -/
private theorem midMoveMem {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} :
    x ∈ midMoveOcc c ↔ ∃ i, c i = x := by
  simp [midMoveOcc]

/-- The view from node `x` with orientation `o` of a set `s` of occupied nodes: it returns `1` at offset `z` when the node `x + sign o * z` lies in `s`, else `0`. This is the view of a robot on `x` without multiplicity detection. -/
def midMoveView (s : Finset (ZMod 5)) (x : ZMod 5) (o : Bool) :
    ZMod 5 → ℕ :=
  fun z => if x + sign o * z ∈ s then 1 else 0

/-- The rule `r` allows a robot on node `x` to reach node `y` when the occupied set is `s`: for some orientation `o`, moving by `(r (midMoveView s x o)).delta` in direction `sign o` from `x` lands on `y` (the adversary chooses `o`). -/
def midMoveCan (r : MidMoveRule) (s : Finset (ZMod 5)) (x y : ZMod 5) : Prop :=
  ∃ o : Bool, x + sign o * (r (midMoveView s x o)).delta = y

/-- The engine's `view` with multiplicity `.none` on a configuration `c` at node `x` and orientation `o` equals `midMoveView` of the occupied set `midMoveOcc c`. Proof: compare pointwise, the engine value being `min` of the robot count and `1`. -/
private theorem midMoveEngineView {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5)
    (o : Bool) : view .none c x o = midMoveView (midMoveOcc c) x o := by
  funext z
  let y := x + sign o * z
  let s := Finset.univ.filter (fun j => c j = y)
  have he : s.Nonempty ↔ y ∈ midMoveOcc c := by
    simp [s, Finset.Nonempty, midMoveMem]
  change min s.card 1 = if y ∈ midMoveOcc c then 1 else 0
  by_cases h : y ∈ midMoveOcc c
  · rw [ite_eq_left h, min_eq_right (Finset.card_pos.mpr (he.mpr h))]
  · rw [ite_eq_right h, Finset.not_nonempty_iff_eq_empty.mp (mt he.mp h)]
    simp

/-- Symmetry of `midMoveCan`: if `r` allows `x → y` on occupied set `s`, then for every shift `a` and reflection sign `b`, the image map `z ↦ a + sign b * z` carries it to the allowed step `a + sign b * x → a + sign b * y` on the image set `s.image …` (the orientation is flipped when `b` is false). -/
private theorem midMoveSym {r : MidMoveRule} {s : Finset (ZMod 5)} {x y : ZMod 5}
    (a : ZMod 5) (b : Bool) (h : midMoveCan r s x y) :
    midMoveCan r (s.image (fun z => a + sign b * z))
      (a + sign b * x) (a + sign b * y) := by
  obtain ⟨o, ho⟩ := h
  let f : ZMod 5 → ZMod 5 := fun z => a + sign b * z
  let o' := if b then o else !o
  have hs : (sign o' : ZMod 5) = sign b * sign o := by
    cases b <;> cases o <;> decide
  have hf (z : ZMod 5) : f x + sign o' * z = f (x + sign o * z) := by
    dsimp [f]
    rw [hs]
    ring
  have hinj : Function.Injective f := by
    intro u v huv
    cases b <;> simpa [f, sign] using huv
  have hv : midMoveView (s.image f) (f x) o' = midMoveView s x o := by
    funext z
    unfold midMoveView
    rw [hf]
    simp [Finset.mem_image, hinj.eq_iff]
  change midMoveCan r (s.image f) (f x) (f y)
  exact ⟨o', by rw [hv, hf, ho]⟩

/-- For any labelling `l : Fin k → Fin 3` of robots by start group, there is a permutation `π` of the robots with `l ∘ π` monotone, i.e. the robots can be ordered so that the groups come in order. It is the library lemma `Shared.exists_perm_monotone_label3`. -/
private theorem midMoveGroupOrder {k : ℕ} (l : Fin k → Fin 3) :
    ∃ π : Equiv.Perm (Fin k), Monotone (l ∘ π) :=
  Shared.exists_perm_monotone_label3 l

/-- The configuration in which the first `n` robots (indices `j.val < n`) have already moved to the new group positions `q` and the others are still at the old positions `p`: robot `j` sits at `q (l j)` if `j.val < n`, else at `p (l j)`. Here `l` assigns each robot its group. -/
def midMoveSplice {k : ℕ} (l : Fin k → Fin 3) (p q : Fin 3 → ZMod 5)
    (n : ℕ) (j : Fin k) : ZMod 5 :=
  if j.val < n then q (l j) else p (l j)

/-- The occupied set seen while a robot of group `i` moves: groups `j < i` are already at `q j`, groups `j ≥ i` still at `p j`, and when `b` is true the node `q i` is added (an earlier robot of group `i` has already arrived). It is the abstract counterpart of `midMoveOcc (midMoveSplice …)`. -/
def midMoveBoard (p q : Fin 3 → ZMod 5) (i : Fin 3) (b : Bool) :
    Finset (ZMod 5) :=
  (Finset.univ.image fun j => if j < i then q j else p j) ∪
    (if b then {q i} else ∅)

/-- If `l` is monotone and surjective and `b` is true exactly when some earlier robot `j.val < i.val` has the same group `l j = l i`, then the occupied set of `midMoveSplice l p q i.val` equals `midMoveBoard p q (l i) b`. Hence the occupied set before robot `i` moves depends only on its group and on `b`. -/
private theorem midMoveSpliceBoard {k : ℕ} {l : Fin k → Fin 3}
    (hl : Monotone l) (hs : Function.Surjective l) (p q : Fin 3 → ZMod 5)
    (i : Fin k) (b : Bool)
    (hb : b = true ↔ ∃ j : Fin k, j.val < i.val ∧ l j = l i) :
    midMoveOcc (midMoveSplice l p q i.val) = midMoveBoard p q (l i) b := by
  ext x
  simp only [midMoveMem, midMoveBoard, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j.val < i.val
    · have hle : l j ≤ l i := hl (le_of_lt hji)
      rcases lt_or_eq_of_le hle with hlt | he
      · exact Or.inl ⟨l j, by simpa [midMoveSplice, hji, hlt] using hj⟩
      · have ht := hb.mpr ⟨j, hji, he⟩
        exact Or.inr (by simpa [ht, midMoveSplice, hji, he] using hj.symm)
    · have hn : ¬ l j < l i := not_lt_of_ge (hl (Nat.le_of_not_gt hji))
      exact Or.inl ⟨l j, by simpa [midMoveSplice, hji, hn] using hj⟩
  · rintro (⟨v, hv⟩ | hx)
    · obtain ⟨j, rfl⟩ := hs v
      rcases lt_trichotomy (l j) (l i) with hlt | he | hgt
      · have hji : j.val < i.val :=
          lt_of_not_ge fun h => (not_lt_of_ge (hl h)) hlt
        exact ⟨j, by simpa [midMoveSplice, hji, hlt] using hv⟩
      · exact ⟨i, by simpa [midMoveSplice, he] using hv⟩
      · have hji : ¬ j.val < i.val :=
          fun h => (not_lt_of_ge (hl (le_of_lt h))) hgt
        exact ⟨j, by simpa [midMoveSplice, hji, not_lt_of_ge hgt.le] using hv⟩
    · cases b with
      | false => simp at hx
      | true =>
        obtain ⟨j, hj, he⟩ := hb.mp rfl
        have hh : x = q (l i) := by simpa using hx
        exact ⟨j, by simpa [midMoveSplice, hj, he] using hh.symm⟩

/-- One sequential step of robot `i` from configuration `c` to `d` under rule `r`: robot `i` moves to a node permitted by `midMoveCan r (midMoveOcc c) (c i) (d i)`, and every other robot `j ≠ i` stays (`d j = c j`). -/
def midMoveStep {k : ℕ} (r : MidMoveRule) (i : Fin k)
    (c d : Fin k → ZMod 5) : Prop :=
  midMoveCan r (midMoveOcc c) (c i) (d i) ∧ ∀ j, j ≠ i → d j = c j

/-- If `r` allows robot `i` to move from `p (l i)` to `q (l i)` on the occupied set of `midMoveSplice l p q i.val`, then this is a `midMoveStep` of robot `i` from that splice configuration to `midMoveSplice l p q (i.val + 1)`: the other robots have not yet crossed the threshold `i.val + 1` exactly when they had not crossed `i.val`, so they stay. -/
private theorem midMoveSpliceStep {k : ℕ} {r : MidMoveRule} {l : Fin k → Fin 3}
    {p q : Fin 3 → ZMod 5} {i : Fin k}
    (h : midMoveCan r (midMoveOcc (midMoveSplice l p q i.val)) (p (l i)) (q (l i))) :
    midMoveStep r i (midMoveSplice l p q i.val) (midMoveSplice l p q (i.val + 1)) := by
  refine ⟨by simpa [midMoveSplice] using h, ?_⟩
  intro j hj
  have hv : j.val ≠ i.val := fun he => hj (Fin.ext he)
  have hi : j.val < i.val + 1 ↔ j.val < i.val := by omega
  simp [midMoveSplice, hi]

/-- The robot activated at time `t` in the cyclic order: the index `t % k`, packaged as a `Fin k` using `hk : 0 < k`. -/
def midMoveIndex {k : ℕ} (hk : 0 < k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt t hk⟩

/-- The two cases for the successor in the cyclic order modulo `k`: either `(t + 1) % k = 0` and `t % k + 1 = k` (the cycle wraps), or `(t + 1) % k = t % k + 1` and `t % k + 1 < k` (the cycle advances without wrapping). -/
private theorem midMoveMod {k : ℕ} (hk : 0 < k) (t : ℕ) :
    ((t + 1) % k = 0 ∧ t % k + 1 = k) ∨
      ((t + 1) % k = t % k + 1 ∧ t % k + 1 < k) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Emmovemod.succ_mod_cases hk t

/-- With at least two robots (`2 ≤ k`), consecutive activations are different robots: `midMoveIndex hk (t + 1) ≠ midMoveIndex hk t`. -/
private theorem midMoveIndexNe {k : ℕ} (hk : 0 < k) (hk' : 2 ≤ k) (t : ℕ) :
    midMoveIndex hk (t + 1) ≠ midMoveIndex hk t := by
  intro h
  have hv : (t + 1) % k = t % k := congrArg Fin.val h
  rcases midMoveMod hk t with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega

/-- The epoch number of time `t` for `k` robots: `0` at `t = 0`, and each successor increments the epoch exactly when `t % k + 1 = k`, i.e. when the last robot of a cycle has just been activated. -/
def midMoveEpoch (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => midMoveEpoch k t + if t % k + 1 = k then 1 else 0

/-- `p` moves well to `q` under the labelling `l` and rule `r` when, for every robot `i`, the occupied set of `midMoveSplice l p q i.val` has at least two nodes and `r` allows `i` to move from `p (l i)` to `q (l i)` on that occupied set. -/
def midMoveGood {k : ℕ} (r : MidMoveRule) (l : Fin k → Fin 3)
    (p q : Fin 3 → ZMod 5) : Prop :=
  ∀ i : Fin k, let s := midMoveOcc (midMoveSplice l p q i.val)
    2 ≤ s.card ∧ midMoveCan r s (p (l i)) (q (l i))

/-- Translating both group positions by the same `a` preserves goodness: if `midMoveGood r l p q` holds, then `midMoveGood r l (fun j => a + p j) (fun j => a + q j)` holds. The occupied set is shifted by `a`, its cardinality is unchanged, and the move is carried by `midMoveSym`. -/
private theorem midMoveGoodTranslate {k : ℕ} {r : MidMoveRule} {l : Fin k → Fin 3}
    {p q : Fin 3 → ZMod 5} (h : midMoveGood r l p q) (a : ZMod 5) :
    midMoveGood r l (fun j => a + p j) (fun j => a + q j) := by
  intro i
  have hpos : midMoveSplice l (fun j => a + p j) (fun j => a + q j) i.val =
      fun j => a + midMoveSplice l p q i.val j := by
    funext j
    unfold midMoveSplice
    split <;> rfl
  have hs : midMoveOcc (midMoveSplice l (fun j => a + p j) (fun j => a + q j) i.val) =
      (midMoveOcc (midMoveSplice l p q i.val)).image (fun z => a + z) := by
    simp [hpos, midMoveOcc, Finset.image_image, Function.comp_def]
  dsimp only
  rw [hs]
  constructor
  · rw [Finset.card_image_of_injective _ (fun _ _ hxy => add_left_cancel hxy)]
    exact (h i).1
  · simpa only [sign, ite_true, one_mul] using midMoveSym a true (h i).2

/-- From a sequence `p` of group positions in which every consecutive pair is good (`midMoveGood r l (p n) (p (n + 1))`), build a full run `c` starting at `p 0 ∘ l` in which time `t` activates `midMoveIndex hk t` by a `midMoveStep`, and every `c t` occupies at least two nodes. Within epoch `midMoveEpoch k t`, `c t` is the splice from `p` at that epoch to `p` at the next epoch, cut at `t % k`. -/
private theorem midMoveWholeRun {k : ℕ} (hk : 0 < k) {r : MidMoveRule}
    {l : Fin k → Fin 3} (p : ℕ → Fin 3 → ZMod 5)
    (hp : ∀ n, midMoveGood r l (p n) (p (n + 1))) :
    ∃ c : ℕ → Fin k → ZMod 5, c 0 = p 0 ∘ l ∧
      (∀ t, midMoveStep r (midMoveIndex hk t) (c t) (c (t + 1))) ∧
      (∀ t, 2 ≤ (midMoveOcc (c t)).card) := by
  let c (t : ℕ) := midMoveSplice l (p (midMoveEpoch k t))
    (p (midMoveEpoch k t + 1)) (t % k)
  refine ⟨c, by funext j; simp [c, midMoveEpoch, midMoveSplice], ?_, ?_⟩
  · intro t
    let n := midMoveEpoch k t
    let i := midMoveIndex hk t
    have hn : c (t + 1) = midMoveSplice l (p n) (p (n + 1)) (t % k + 1) := by
      rcases midMoveMod hk t with ⟨ht, he⟩ | ⟨ht, hlt⟩
      · funext j
        simp [c, n, midMoveEpoch, ht, he, midMoveSplice, j.isLt]
      · simp [c, n, midMoveEpoch, ht, ne_of_lt hlt]
    rw [hn]
    exact midMoveSpliceStep (i := i) (hp n i).2
  · intro t
    exact (hp (midMoveEpoch k t) (midMoveIndex hk t)).1

/-- A row of the finite check table for the away sweep: an occupied set of nodes, a source node and a target node. -/
abbrev MidMoveRow_FiveTowerMoveTTowardManyAdjOutMidMove := Finset (ZMod 5) × ZMod 5 × ZMod 5

/-- The explicit list of ten rows (occupied set, source, target) used to check the away sweep. `midMoveChecked` requires every board arising from the away positions to appear here with at least two occupied nodes, and `midMoveAwayGood` discharges the list from the move-rule hypotheses. -/
def midMoveAwayRows : List MidMoveRow_FiveTowerMoveTTowardManyAdjOutMidMove :=
  [({0,1,3}, 0, 1), ({0,1,3}, 1, 0), ({0,1,3}, 3, 2), ({0,1,2,3}, 3, 2),
    ({0,1,2}, 1, 0), ({1,3}, 1, 0), ({0,2}, 0, 4),
    ({4,0,2}, 0, 4), ({4,0,2}, 2, 1), ({4,0,1,2}, 2, 1)]

/-- The group positions `p` and `q` pass the finite check when, for every group `i : Fin 3` and flag `b : Bool`, the board `midMoveBoard p q i b` has at least two nodes and the triple `(midMoveBoard p q i b, p i, q i)` belongs to `midMoveAwayRows`. -/
def midMoveChecked (p q : Fin 3 → ZMod 5) : Prop :=
  ∀ i : Fin 3, ∀ b : Bool,
    2 ≤ (midMoveBoard p q i b).card ∧
      (midMoveBoard p q i b, p i, q i) ∈ midMoveAwayRows

/-- If `l` is monotone and surjective, every row of `midMoveAwayRows` is allowed by `r` (`midMoveCan r row.1 row.2.1 row.2.2`), and `p` and `q` pass `midMoveChecked`, then `midMoveGood r l p q` holds. The occupied set of a splice is rewritten by `midMoveSpliceBoard` to the corresponding board, whose cardinality and move are then read off the finite check. -/
private theorem midMoveCheckedGood {k : ℕ} {r : MidMoveRule} {l : Fin k → Fin 3}
    (hl : Monotone l) (hs : Function.Surjective l)
    (hr : ∀ row ∈ midMoveAwayRows, midMoveCan r row.1 row.2.1 row.2.2)
    {p q : Fin 3 → ZMod 5} (h : midMoveChecked p q) : midMoveGood r l p q := by
  classical
  intro i
  let b := decide (∃ j : Fin k, j.val < i.val ∧ l j = l i)
  have he := midMoveSpliceBoard hl hs p q i b (by simp [b])
  dsimp only
  rw [he]
  exact ⟨(h (l i) b).1, hr _ (h (l i) b).2⟩

private theorem midMoveAwayGood {k : ℕ} {r : MidMoveRule} {l : Fin k → Fin 3}
    (hl : Monotone l) (hs : Function.Surjective l)
    (h01 : midMoveCan r {0,1,3} 0 1) (h10 : midMoveCan r {0,1,3} 1 0)
    (h32 : midMoveCan r {0,1,3} 3 2) (h34 : midMoveCan r {0,1,3} 3 4)
    (hfour : midMoveCan r {0,1,2,3} 3 2) (hmid : midMoveCan r {0,1,2} 1 0)
    (haway : midMoveCan r {1,3} 1 0) :
    ∃ p : ℕ → Fin 3 → ZMod 5, p 0 = ![0,1,3] ∧
      ∀ n, midMoveGood r l (p n) (p (n + 1)) := by
  have h04 : midMoveCan r {0,2} 0 4 := by
    convert midMoveSym 4 true haway using 1 <;> decide
  have h04' : midMoveCan r {4,0,2} 0 4 := by
    convert midMoveSym 0 false h01 using 1 <;> decide
  have h21 : midMoveCan r {4,0,2} 2 1 := by
    convert midMoveSym 0 false h34 using 1 <;> decide
  have h21' : midMoveCan r {4,0,1,2} 2 1 := by
    convert midMoveSym 4 true hfour using 1 <;> decide
  have hr : ∀ row ∈ midMoveAwayRows, midMoveCan r row.1 row.2.1 row.2.2 := by
    intro row h
    simp only [midMoveAwayRows, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  have hfirst : midMoveChecked ![0,1,3] ![1,0,2] := by
    unfold midMoveChecked
    decide
  have hrepeat : midMoveChecked ![1,0,2] ![0,4,1] := by
    unfold midMoveChecked
    decide
  let p : ℕ → Fin 3 → ZMod 5
    | 0 => ![0,1,3]
    | n + 1 => fun j => -(n : ZMod 5) + (![1,0,2] : Fin 3 → ZMod 5) j
  refine ⟨p, rfl, ?_⟩
  intro n
  cases n with
  | zero =>
    simpa [p] using midMoveCheckedGood hl hs hr hfirst
  | succ n =>
    have hnext : p (n + 1 + 1) =
        fun j => -(n : ZMod 5) + (![0,4,1] : Fin 3 → ZMod 5) j := by
      funext j
      change -((n + 1 : ℕ) : ZMod 5) + (![1,0,2] : Fin 3 → ZMod 5) j =
        -(n : ZMod 5) + (![0,4,1] : Fin 3 → ZMod 5) j
      have hj : -1 + (![1,0,2] : Fin 3 → ZMod 5) j =
          (![0,4,1] : Fin 3 → ZMod 5) j := by
        fin_cases j <;> decide
      rw [Nat.cast_succ, ← hj]
      ring
    rw [hnext]
    exact midMoveGoodTranslate (midMoveCheckedGood hl hs hr hrepeat) (-(n : ZMod 5))

private theorem midMoveCut {k : ℕ} {l : Fin k → Fin 3}
    (hl : Monotone l) (hs : Function.Surjective l) :
    ∃ a : Fin k, l a = 1 ∧ ∀ i : Fin k, i.val < a.val ↔ l i = 0  :=
  Shared.cut_first_nonzero hl hs

private theorem midMoveSplicePrefix {k : ℕ} {r : MidMoveRule} {l : Fin k → Fin 3}
    (hl : Monotone l) (hs : Function.Surjective l)
    (h01 : midMoveCan r {0,1,3} 0 1) {i : Fin k} (hi : l i = 0) :
    midMoveStep r i (midMoveSplice l ![0,1,3] ![1,1,3] i.val)
      (midMoveSplice l ![0,1,3] ![1,1,3] (i.val + 1)) := by
  classical
  apply midMoveSpliceStep
  let b := decide (∃ j : Fin k, j.val < i.val ∧ l j = l i)
  rw [midMoveSpliceBoard hl hs _ _ i b (by simp [b]), hi]
  have hb : ∀ b : Bool, midMoveBoard ![0,1,3] ![1,1,3] 0 b = {0,1,3} := by
    intro b
    cases b <;> decide
  rw [hb]
  exact h01

private theorem midMoveStitch {k : ℕ} (hk : 0 < k) {r : MidMoveRule}
    {l : Fin k → Fin 3} {a : Fin k}
    (ha : ∀ i : Fin k, i.val < a.val ↔ l i = 0)
    (hl : Monotone l) (hs : Function.Surjective l) (h01 : midMoveCan r {0,1,3} 0 1)
    (tail : ℕ → Fin k → ZMod 5) (hzero : tail 0 = (![1,1,3] : Fin 3 → ZMod 5) ∘ l)
    (htail : ∀ t, midMoveStep r (midMoveIndex hk (a.val + t)) (tail t) (tail (t + 1)))
    (hsafe : ∀ t, 2 ≤ (midMoveOcc (tail t)).card) :
    ∃ c : ℕ → Fin k → ZMod 5, c 0 = (![0,1,3] : Fin 3 → ZMod 5) ∘ l ∧
      (∀ t, midMoveStep r (midMoveIndex hk t) (c t) (c (t + 1))) ∧
      ∀ T, ∃ t ≥ T, 2 ≤ (midMoveOcc (c t)).card := by
  let sweep := midMoveSplice l ![0,1,3] ![1,1,3]
  have hend : tail 0 = sweep a.val := by
    rw [hzero]
    funext j
    by_cases h : j.val < a.val
    · simp [sweep, midMoveSplice, h]
    · have hn : l j ≠ 0 := fun he => h ((ha j).mpr he)
      have hh : ∀ v : Fin 3, v ≠ 0 →
          (![1,1,3] : Fin 3 → ZMod 5) v = (![0,1,3] : Fin 3 → ZMod 5) v := by decide
      simpa [sweep, midMoveSplice, h, Function.comp_def] using hh (l j) hn
  let c (t : ℕ) := if t < a.val then sweep t else tail (t - a.val)
  have hpre (t : ℕ) (ht : t ≤ a.val) : c t = sweep t := by
    rcases lt_or_eq_of_le ht with h | rfl
    · simp [c, h]
    · simp [c, hend]
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [hpre 0 (Nat.zero_le _)]
    funext j
    simp [sweep, midMoveSplice]
  · intro t
    by_cases ht : t < a.val
    · let i := midMoveIndex hk t
      have hai := a.isLt
      have hi : i.val = t := Nat.mod_eq_of_lt (by omega)
      have hla := (ha i).mp (show i.val < a.val by rw [hi]; exact ht)
      rw [hpre t ht.le, hpre (t + 1) (by omega)]
      simpa only [sweep, hi] using midMoveSplicePrefix hl hs h01 hla
    · have h₁ : t = a.val + (t - a.val) := by omega
      have h₂ : t + 1 - a.val = t - a.val + 1 := by omega
      have h₃ : ¬ t + 1 < a.val := by omega
      simpa only [c, ite_eq_right ht, ite_eq_right h₃, h₂, ← h₁] using htail (t - a.val)
  · intro T
    refine ⟨a.val + T, by omega, ?_⟩
    have hn : ¬ a.val + T < a.val := by omega
    have he : a.val + T - a.val = T := by omega
    simpa [c, hn, he] using hsafe T

private theorem midMoveUpdateMem {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k}
    {x y : ZMod 5} :
    y ∈ midMoveOcc (Function.update c i x) ↔ y = x ∨ ∃ j, j ≠ i ∧ c j = y := by
  rw [midMoveMem]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · subst j
      exact Or.inl (by simpa using hj.symm)
    · exact Or.inr ⟨j, h, by simpa [Function.update_of_ne h] using hj⟩
  · rintro (rfl | ⟨j, h, hj⟩)
    · exact ⟨i, by simp⟩
    · exact ⟨j, by simpa [Function.update_of_ne h] using hj⟩

private theorem midMoveUpdateStep {k : ℕ} {r : MidMoveRule} {c : Fin k → ZMod 5}
    {i : Fin k} {x : ZMod 5} (h : midMoveCan r (midMoveOcc c) (c i) x) :
    midMoveStep r i c (Function.update c i x) := by
  exact ⟨by simpa using h, fun _ hj => Function.update_of_ne hj _ _⟩

def midMoveRelay {k : ℕ} (i : Fin k) (c : Fin k → ZMod 5) : Prop :=
  (midMoveOcc c = {1,3} ∧ ∃ j, j ≠ i ∧ c j = c i) ∨
  (midMoveOcc c = {1,2,3} ∧ ∃ j, c j = 2 ∧ ∀ v, c v = 2 → v = j)

private theorem midMoveRelayNext {k : ℕ} {r : MidMoveRule} {i j : Fin k}
    (hij : j ≠ i) {c : Fin k → ZMod 5} (hc : midMoveRelay i c)
    (htoward : ∀ x : ZMod 5, x = 1 ∨ x = 3 → midMoveCan r {1,3} x 2)
    (hstay : ∀ x : ZMod 5, x = 1 ∨ x = 3 → midMoveCan r {1,2,3} x x)
    (hmid : ∀ x : ZMod 5, x = 1 ∨ x = 3 → midMoveCan r {1,2,3} 2 x) :
    ∃ d, midMoveRelay j d ∧ midMoveStep r i c d := by
  have hmem (v : Fin k) : c v ∈ midMoveOcc c := midMoveMem.mpr ⟨v, rfl⟩
  rcases hc with ⟨hs, u, hui, hu⟩ | ⟨hs, u, hu, huniq⟩
  · have hends (v : Fin k) : c v = 1 ∨ c v = 3 := by
      simpa [hs] using hmem v
    have hw (x : ZMod 5) (hx : x = 1 ∨ x = 3) : ∃ v, v ≠ i ∧ c v = x := by
      have hm : x ∈ midMoveOcc c := by simpa [hs] using hx
      obtain ⟨v, hv⟩ := midMoveMem.mp hm
      by_cases he : v = i
      · subst v
        exact ⟨u, hui, hu.trans hv⟩
      · exact ⟨v, he, hv⟩
    let d := Function.update c i 2
    have hd : midMoveOcc d = {1,2,3} := by
      ext x
      change x ∈ midMoveOcc (Function.update c i 2) ↔ _
      rw [midMoveUpdateMem]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | ⟨v, _, rfl⟩)
        · exact Or.inr (Or.inl h)
        · rcases hends v with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (hw x (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (hw x (Or.inr h))
    refine ⟨d, Or.inr ⟨hd, i, by simp [d], ?_⟩, ?_⟩
    · intro v hv
      by_contra hvi
      have hcv : c v = 2 := by simpa [d, Function.update_of_ne hvi] using hv
      have hn : ¬ ((2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 3) := by decide
      exact hn (hcv ▸ hends v)
    · exact midMoveUpdateStep (by rw [hs]; exact htoward _ (hends i))
  · have hends (v : Fin k) (hv : v ≠ u) : c v = 1 ∨ c v = 3 := by
      have hm : c v = 1 ∨ c v = 2 ∨ c v = 3 := by simpa [hs] using hmem v
      rcases hm with he | he | he
      · exact Or.inl he
      · exact False.elim (hv (huniq v he))
      · exact Or.inr he
    by_cases hi : i = u
    · subst u
      let d := Function.update c i (c j)
      have hd : midMoveOcc d = {1,3} := by
        ext x
        change x ∈ midMoveOcc (Function.update c i (c j)) ↔ _
        rw [midMoveUpdateMem]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨v, hv, rfl⟩)
          · exact hends j hij
          · exact hends v hv
        · intro hx
          have hm : x ∈ midMoveOcc c := by
            rw [hs]
            rcases hx with rfl | rfl <;> decide
          obtain ⟨v, hv⟩ := midMoveMem.mp hm
          have hvi : v ≠ i := by
            intro he
            subst v
            have hn : ¬ ((2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 3) := by decide
            exact hn (hu ▸ hv.symm ▸ hx)
          exact Or.inr ⟨v, hvi, hv⟩
      refine ⟨d, Or.inl ⟨hd, i, Ne.symm hij, ?_⟩, ?_⟩
      · simp [d, Function.update_of_ne hij]
      · exact midMoveUpdateStep (by rw [hs, hu]; exact hmid _ (hends j hij))
    · exact ⟨c, Or.inr ⟨hs, u, hu, huniq⟩,
        ⟨by rw [hs]; exact hstay _ (hends i hi), fun _ _ => rfl⟩⟩

private theorem midMoveOrbit {α : Type*} (I : ℕ → α → Prop) (R : ℕ → α → α → Prop)
    (x : α) (hx : I 0 x) (h : ∀ t y, I t y → ∃ z, I (t + 1) z ∧ R t y z) :
    ∃ f : ℕ → α, f 0 = x ∧ (∀ t, I t (f t)) ∧ ∀ t, R t (f t) (f (t + 1))  :=
  Shared.orbit_of_step I R x hx h

private theorem midMoveRealize (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (h5n : 3 ≤ 5) (start : (k : ℕ) → Fin k → ZMod 5)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (c : ℕ → Fin alg.robots → ZMod 5)
    (hinit : ∀ j, c 0 j = start alg.robots (π j))
    (hstep : ∀ t, midMoveStep (alg.move 5) (midMoveIndex hk t) (c t) (c (t + 1)))
    (hsafe : ∀ T, ∃ t ≥ T, 2 ≤ (midMoveOcc (c t)).card) :
    ∃ e : Execution axes ⟨5, h5n, start⟩ alg, ¬ Gathers e.pos := by
  classical
  let pos (t : ℕ) (j : Fin alg.robots) := c t (π.symm j)
  let active : MobilityMatters.Schedule.RoundSchedule (Fin alg.robots) :=
    fun t => {π (midMoveIndex hk t)}
  let ori (t : ℕ) : Bool := Classical.choose (hstep t).1
  have hpos (t : ℕ) : midMoveOcc (pos t) = midMoveOcc (c t) := by
    ext x
    simp only [midMoveMem]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨π.symm j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨π j, by simpa [pos] using hj⟩
  have hsched : axes.scheduler.allows axes.order active := by
    rw [hs, ho]
    refine ⟨⟨fun t => ⟨π (midMoveIndex hk t), rfl⟩, ?_⟩, ⟨π, ?_⟩⟩
    · intro j t
      let u := t * alg.robots + (π.symm j).val
      have hmul := Nat.mul_le_mul_left t (show 1 ≤ alg.robots from hk)
      rw [Nat.mul_one] at hmul
      have hle : t ≤ u := by dsimp [u]; omega
      have hu : midMoveIndex hk u = π.symm j := by
        apply Fin.ext
        simp [midMoveIndex, u, Nat.add_mod, Nat.mod_eq_of_lt (π.symm j).isLt]
      exact ⟨u, hle, by simp [active, hu]⟩
    · intro t j hj
      have hix : midMoveIndex hk t = j := Fin.ext hj
      simp [active, hix]
  let e : Execution axes ⟨5, h5n, start⟩ alg :=
    { pos := pos
      active := active
      orient := fun t _ => ori t
      start := by funext j; simpa [pos] using hinit (π.symm j)
      step_active := by
        intro t j hj
        have he : j = π (midMoveIndex hk t) := by simpa [active] using hj
        subst j
        simp only [dest, hm, pos, Equiv.symm_apply_apply]
        rw [midMoveEngineView, hpos]
        exact (Classical.choose_spec (hstep t).1).symm
      step_idle := by
        intro t j hj
        have hne : π.symm j ≠ midMoveIndex hk t := by
          intro he
          apply hj
          have hh := congrArg π he
          simpa [active] using hh
        exact (hstep t).2 _ hne
      sched := hsched }
  refine ⟨e, ?_⟩
  rintro ⟨T, x, hx⟩
  obtain ⟨t, ht, hcard⟩ := hsafe T
  have hb : midMoveOcc (pos t) ⊆ {x} := by
    intro y hy
    obtain ⟨j, hj⟩ := midMoveMem.mp hy
    have hjx : pos t j = x := hx t ht j
    simp [← hj, hjx]
  have hle := Finset.card_le_card hb
  rw [hpos] at hle
  simp only [Finset.card_singleton] at hle
  omega

theorem fiveTower_moveT_towardManyAdjOutMidMove (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hE12 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .bwd)
    (hE34 : alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .fwd)
    (hst : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hmid : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, h5n, start⟩
  change n = 5 at h5
  subst n
  let r : MidMoveRule := alg.move 5
  let s := start alg.robots
  obtain ⟨a₀, a₁, hne, ha₀, ha₁⟩ := hn.2.1
  obtain ⟨b₀, hb₀⟩ := hn.2.2.1
  obtain ⟨c₀, hc₀⟩ := hn.2.2.2
  change s a₀ = 0 at ha₀
  change s a₁ = 0 at ha₁
  change s b₀ = 1 at hb₀
  change s c₀ = 3 at hc₀
  have hk₂ : 2 ≤ alg.robots := by
    have hval : a₀.val ≠ a₁.val := fun h => hne (Fin.ext h)
    have h₀ := a₀.isLt
    have h₁ := a₁.isLt
    omega
  have hk : 0 < alg.robots := by omega
  have nz₁ : (1 : ZMod 5) ≠ 0 := by decide
  have nz₃ : (3 : ZMod 5) ≠ 0 := by decide
  have no₃ : (3 : ZMod 5) ≠ 1 := by decide
  let lab (j : Fin alg.robots) : Fin 3 := if s j = 0 then 0 else if s j = 1 then 1 else 2
  have hlab : Function.Surjective lab := by
    intro v
    have hv : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
    rcases hv v with rfl | rfl | rfl
    · exact ⟨a₀, by simp [lab, ha₀]⟩
    · exact ⟨b₀, by simp [lab, hb₀, nz₁]⟩
    · exact ⟨c₀, by simp [lab, hc₀, nz₃, no₃]⟩
  obtain ⟨π, hπ⟩ := midMoveGroupOrder lab
  let l := lab ∘ π
  have hl : Monotone l := hπ
  have hlall : Function.Surjective l := hlab.comp π.surjective
  have hinit (j : Fin alg.robots) : (![0,1,3] : Fin 3 → ZMod 5) (l j) = s (π j) := by
    have h : s (π j) = 0 ∨ s (π j) = 1 ∨ s (π j) = 3 := hn.1 (π j)
    rcases h with h | h | h <;> simp [l, lab, h, nz₁, nz₃, no₃]
  have hv₁ : midMoveView {0,1,3} 0 true =
      (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) := by
    funext z
    change Fin 5 at z
    fin_cases z <;> decide
  have h01 : midMoveCan r {0,1,3} 0 1 := by
    have h : r (midMoveView {0,1,3} 0 true) = .fwd := hv₁ ▸ h1
    exact ⟨true, by rw [h]; decide⟩
  have h10 : midMoveCan r {0,1,3} 1 0 := by
    convert midMoveSym 1 false h01 using 1 <;> decide
  have hv₃ : midMoveView {0,1,3} 3 true =
      (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) := by
    funext z
    change Fin 5 at z
    fin_cases z <;> decide
  have hiso : midMoveCan r {0,1,3} 3 2 ∧ midMoveCan r {0,1,3} 3 4 := by
    have hn₃ : r (midMoveView {0,1,3} 3 true) ≠ .stay := hv₃ ▸ h3
    cases h : r (midMoveView {0,1,3} 3 true) with
    | stay => exact False.elim (hn₃ h)
    | fwd =>
      have h' : midMoveCan r {0,1,3} 3 4 := ⟨true, by rw [h]; decide⟩
      exact ⟨by convert midMoveSym 1 false h' using 1 <;> decide, h'⟩
    | bwd =>
      have h' : midMoveCan r {0,1,3} 3 2 := ⟨true, by rw [h]; decide⟩
      exact ⟨h', by convert midMoveSym 1 false h' using 1 <;> decide⟩
  have hvA : midMoveView {0,1,2,3} 3 true =
      (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
    funext z
    change Fin 5 at z
    fin_cases z <;> decide
  have hfour : midMoveCan r {0,1,2,3} 3 2 := by
    have h : r (midMoveView {0,1,2,3} 3 true) = .bwd := hvA ▸ hA1
    exact ⟨true, by rw [h]; decide⟩
  have hvMid : midMoveView {0,1,2} 1 true =
      (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) := by
    funext z
    change Fin 5 at z
    fin_cases z <;> decide
  have hcenter : midMoveCan r {0,1,2} 1 0 ∧ midMoveCan r {0,1,2} 1 2 := by
    have hnmid : r (midMoveView {0,1,2} 1 true) ≠ .stay := hvMid ▸ hmid
    cases h : r (midMoveView {0,1,2} 1 true) with
    | stay => exact False.elim (hnmid h)
    | fwd =>
      have h' : midMoveCan r {0,1,2} 1 2 := ⟨true, by rw [h]; decide⟩
      exact ⟨by convert midMoveSym 2 false h' using 1 <;> decide, h'⟩
    | bwd =>
      have h' : midMoveCan r {0,1,2} 1 0 := ⟨true, by rw [h]; decide⟩
      exact ⟨h', by convert midMoveSym 2 false h' using 1 <;> decide⟩
  have hresult (c : ℕ → Fin alg.robots → ZMod 5)
      (hstart : c 0 = (![0,1,3] : Fin 3 → ZMod 5) ∘ l)
      (hstep : ∀ t, midMoveStep r (midMoveIndex hk t) (c t) (c (t + 1)))
      (hsafe : ∀ T, ∃ t ≥ T, 2 ≤ (midMoveOcc (c t)).card) :
      ∃ e : Execution axes ⟨5, h5n, start⟩ alg, ¬ Gathers e.pos := by
    apply midMoveRealize axes hm hs ho alg h5n start hk π c _ hstep hsafe
    intro j
    rw [hstart]
    exact hinit j
  have hprefix (a : Fin alg.robots) (ha : ∀ i : Fin alg.robots, i.val < a.val ↔ l i = 0)
      (tail : ℕ → Fin alg.robots → ZMod 5)
      (hz : tail 0 = (![1,1,3] : Fin 3 → ZMod 5) ∘ l)
      (ht : ∀ t, midMoveStep r (midMoveIndex hk (a.val + t)) (tail t) (tail (t + 1)))
      (hf : ∀ t, 2 ≤ (midMoveOcc (tail t)).card) :
      ∃ e : Execution axes ⟨5, h5n, start⟩ alg, ¬ Gathers e.pos := by
    obtain ⟨c, hc, hstep, hsafe⟩ := midMoveStitch hk ha hl hlall h01 tail hz ht hf
    exact hresult c hc hstep hsafe
  obtain ⟨a, hla, ha⟩ := midMoveCut hl hlall
  let cgap : Fin alg.robots → ZMod 5 := (![1,1,3] : Fin 3 → ZMod 5) ∘ l
  have hgap : midMoveOcc cgap = {1,3} := by
    ext x
    rw [midMoveMem]
    constructor
    · rintro ⟨j, rfl⟩
      have h : ∀ v : Fin 3, (![1,1,3] : Fin 3 → ZMod 5) v ∈ ({1,3} : Finset (ZMod 5)) := by
        decide
      exact h (l j)
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · obtain ⟨i, hi⟩ := hlall 0
        exact ⟨i, by simp [cgap, hi]⟩
      · obtain ⟨i, hi⟩ := hlall 2
        exact ⟨i, by simp [cgap, hi]⟩
  cases hgapMove : r (midMoveView {1,3} 1 true) with
  | stay =>
    have hleft : midMoveCan r {1,3} 1 1 := ⟨true, by rw [hgapMove]; decide⟩
    have hright : midMoveCan r {1,3} 3 3 := by
      convert midMoveSym 4 false hleft using 1 <;> decide
    apply hprefix a ha (fun _ => cgap) rfl
    · intro t
      let i := midMoveIndex hk (a.val + t)
      have hi : cgap i = 1 ∨ cgap i = 3 := by
        have h := (midMoveMem (c := cgap)).mpr ⟨i, rfl⟩
        simpa [hgap] using h
      refine ⟨?_, fun _ _ => rfl⟩
      change midMoveCan r (midMoveOcc cgap) (cgap i) (cgap i)
      rw [hgap]
      rcases hi with hi | hi
      · simpa [hi] using hleft
      · simpa [hi] using hright
    · intro t
      rw [hgap]
      decide
  | fwd =>
    have hleft : midMoveCan r {1,3} 1 2 := ⟨true, by rw [hgapMove]; decide⟩
    have hright : midMoveCan r {1,3} 3 2 := by
      convert midMoveSym 4 false hleft using 1 <;> decide
    have hstay₀ : midMoveCan r {0,1,2} 0 0 := by
      rcases hst with he | he
      · have hv : midMoveView {0,1,2} 0 true =
            (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) := by
          funext z
          change Fin 5 at z
          fin_cases z <;> decide
        have hs₀ : r (midMoveView {0,1,2} 0 true) = .stay := hv ▸ he
        exact ⟨true, by rw [hs₀]; decide⟩
      · have hv : midMoveView {0,1,2} 0 false =
            (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
          funext z
          change Fin 5 at z
          fin_cases z <;> decide
        have hs₀ : r (midMoveView {0,1,2} 0 false) = .stay := hv ▸ he
        exact ⟨false, by rw [hs₀]; decide⟩
    have hstay₁ : midMoveCan r {1,2,3} 1 1 := by
      convert midMoveSym 1 true hstay₀ using 1 <;> decide
    have hstay₃ : midMoveCan r {1,2,3} 3 3 := by
      convert midMoveSym 3 false hstay₀ using 1 <;> decide
    have hmid₁ : midMoveCan r {1,2,3} 2 1 := by
      convert midMoveSym 1 true hcenter.1 using 1 <;> decide
    have hmid₃ : midMoveCan r {1,2,3} 2 3 := by
      convert midMoveSym 1 true hcenter.2 using 1 <;> decide
    let turn (t : ℕ) := midMoveIndex hk (a.val + t)
    have hturn : turn 0 = a := Fin.ext (by
      simp [turn, midMoveIndex, Nat.mod_eq_of_lt a.isLt])
    obtain ⟨u, hu⟩ := hlall 0
    have hua : u ≠ a := by
      intro he
      subst u
      rw [hla] at hu
      exact (by decide : (1 : Fin 3) ≠ 0) hu
    have hrelay : midMoveRelay (turn 0) cgap := by
      rw [hturn]
      exact Or.inl ⟨hgap, u, hua, by simp [cgap, hu, hla]⟩
    have hnxt (t : ℕ) (d : Fin alg.robots → ZMod 5) (hd : midMoveRelay (turn t) d) :
        ∃ d', midMoveRelay (turn (t + 1)) d' ∧ midMoveStep r (turn t) d d' := by
      have hne' : turn (t + 1) ≠ turn t := by
        simpa only [turn, Nat.add_assoc] using midMoveIndexNe hk hk₂ (a.val + t)
      refine midMoveRelayNext hne' hd ?_ ?_ ?_
      · rintro x (rfl | rfl)
        · exact hleft
        · exact hright
      · rintro x (rfl | rfl)
        · exact hstay₁
        · exact hstay₃
      · rintro x (rfl | rfl)
        · exact hmid₁
        · exact hmid₃
    obtain ⟨tail, hz, hrel, ht⟩ :=
      midMoveOrbit (fun t => midMoveRelay (turn t)) (fun t => midMoveStep r (turn t))
        cgap hrelay hnxt
    refine hprefix a ha tail hz ht ?_
    intro t
    rcases hrel t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  | bwd =>
    have haway : midMoveCan r {1,3} 1 0 := ⟨true, by rw [hgapMove]; decide⟩
    obtain ⟨p, hp, hgood⟩ := midMoveAwayGood hl hlall h01 h10 hiso.1 hiso.2 hfour hcenter.1 haway
    obtain ⟨c, hzero, hstep, hsafe⟩ := midMoveWholeRun hk p hgood
    exact hresult c (by rw [hzero, hp]) hstep (fun T => ⟨T, le_rfl, hsafe T⟩)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
