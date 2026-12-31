module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Emmovemod
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjOutEndInMidMoveGapIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Emmovegrouporder
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupEmmovecut

@[expose] public section

/-!
# The 5-ring tower start, pair robots toward, hole-neighbours step out, ends step in, case MidMove: the middle robot of three consecutive nodes moves

Piece of hub task 2434 (`RingRRUC.fiveTower_moveT_towardManyAdjOutEndIn`, via 1540, 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Known rule values: `V1 = {0,1,3}` fwd and `V2 = {0,2,4}` bwd (pair robots on `0`, `1` always cross to the partner), `V3 = {0,2,3}` moves (the robot on `3` of `{0,1,3}` steps to `2` or `4`, adversary's choice), `M1 = {0,2,3,4}` bwd and `M4 = {0,1,2,3}` fwd (in a four-node configuration a robot next to the hole always steps OUT, to the far node beside it).  Further views: `M2 = {0,1,3,4}`, `M3 = {0,1,2,4}` (far robot, two steps from the hole: `M2`/fwd and `M3`/bwd step toward the hole); three consecutive nodes: middle view `{0,1,4}`, end views `{0,1,2}` and `{0,3,4}` (`{0,1,2}`/bwd and `{0,3,4}`/fwd step OUT of the block, `{0,1,2}`/fwd and `{0,3,4}`/bwd step IN, onto the middle node).  Two-node view `{0,1}` (mirror `{0,4}`): `fwd` steps onto the other node, `bwd` steps away.

Case (on top of #2434's: far robots never step toward the hole, `move {0,1,2} = fwd`, `move {0,3,4} = bwd`): the middle robot of three consecutive nodes moves (`move {0,1,4} ≠ stay`; the view is symmetric, so the adversary picks the side by the orientation).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndInMidMove` | PROVED from the case below and the subtask |
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndInMidMoveGapFree` | PROVED |
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndInMidMoveGapIn` | PROVED in subtask #2886 (its own file) |

Proof (hub task 2822).  Split by the distance-two two-node views `{0,2}` and `{0,3}`.

* **Case GapFree** (`move {0,2} ≠ fwd` or `move {0,3} ≠ bwd`: a robot two steps from its only
  partner can stay or step away): the argument of
  `FiveTowerMoveTTowardManyAdjOutMidMove.lean` (its private helpers are copied here with
  the prefix `emMove`, except `emMoveCut` and `emMoveOrbit`, which are shared via
  `Shared.DupEmmovecut`).  Order: the robots on `0`, then those on `1`, then those on `3`.  The
  robots on `0` cross to `1` (`V1`), leaving `{1,3}`; then either everybody stays forever, or
  the away sweep (`V1`, `V2`, `V3`, `M1`, the middle view, the away step) repeats, translated
  around the ring.  The end views and the far views are not used.
* **Case GapIn** (`move {0,2} = fwd` and `move {0,3} = bwd`): subtask #2886.  Exhaustive search
  shows that the starts with two robots on `0` and one on `1` need the two-adjacent views there.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- A move rule for the 5-ring: from a view, a function `ZMod 5 → ℕ`, it returns a `Move`. It is the local form of a robot rule with no multiplicity detection. -/
abbrev EmMoveRule := (ZMod 5 → ℕ) → Move

/-- The occupied nodes of a configuration `c`: the image of `c` under `Finset.univ`. Multiplicity is forgotten; only which nodes hold at least one robot matters. -/
def emMoveOcc {k : ℕ} (c : Fin k → ZMod 5) : Finset (ZMod 5) :=
  Finset.univ.image c

/-- Membership in `emMoveOcc c` is exactly existence of a robot index `i` with `c i = x`. -/
private theorem emMoveMem {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} :
    x ∈ emMoveOcc c ↔ ∃ i, c i = x := by
  simp [emMoveOcc]

/-- The view from node `x` under orientation `o` of the occupied set `s`: at offset `z` it records `1` iff the node `x + sign o * z` lies in `s`, and `0` otherwise. -/
def emMoveView (s : Finset (ZMod 5)) (x : ZMod 5) (o : Bool) :
    ZMod 5 → ℕ :=
  fun z => if x + sign o * z ∈ s then 1 else 0

/-- `r` can move a robot from `x` to `y` in occupied set `s` if some orientation `o` gives a `Move` whose delta, applied in that orientation from `x`, lands at `y`. -/
def emMoveCan (r : EmMoveRule) (s : Finset (ZMod 5)) (x y : ZMod 5) : Prop :=
  ∃ o : Bool, x + sign o * (r (emMoveView s x o)).delta = y

/-- The engine view `view .none c x o` (no multiplicity detection) equals the local view `emMoveView` of the occupied set of `c`. -/
private theorem emMoveEngineView {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5)
    (o : Bool) : view .none c x o = emMoveView (emMoveOcc c) x o := by
  funext z
  let y := x + sign o * z
  let s := Finset.univ.filter (fun j => c j = y)
  have he : s.Nonempty ↔ y ∈ emMoveOcc c := by
    simp [s, Finset.Nonempty, emMoveMem]
  change min s.card 1 = if y ∈ emMoveOcc c then 1 else 0
  by_cases h : y ∈ emMoveOcc c
  · rw [ite_eq_left h, min_eq_right (Finset.card_pos.mpr (he.mpr h))]
  · rw [ite_eq_right h, Finset.not_nonempty_iff_eq_empty.mp (mt he.mp h)]
    simp

/-- Can-ability is preserved under a dihedral symmetry `z ↦ a + sign b * z` of the ring: the same rule move, with orientation flipped when `b` is false, sends `x` to `y` after applying the symmetry to the occupied set and both endpoints. -/
private theorem emMoveSym {r : EmMoveRule} {s : Finset (ZMod 5)} {x y : ZMod 5}
    (a : ZMod 5) (b : Bool) (h : emMoveCan r s x y) :
    emMoveCan r (s.image (fun z => a + sign b * z))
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
  have hv : emMoveView (s.image f) (f x) o' = emMoveView s x o := by
    funext z
    unfold emMoveView
    rw [hf]
    simp [Finset.mem_image, hinj.eq_iff]
  change emMoveCan r (s.image f) (f x) (f y)
  exact ⟨o', by rw [hv, hf, ho]⟩

/-- Every labelling `l` of robots by three groups admits a permutation `π` of the robot indices making `l ∘ π` monotone, so robots can be ordered group by group. -/
private theorem emMoveGroupOrder {k : ℕ} (l : Fin k → Fin 3) :
    ∃ π : Equiv.Perm (Fin k), Monotone (l ∘ π) :=
  Shared.exists_perm_monotone_label3 l

/-- The configuration spliced at cut `n`: robots with index below `n` use the new positions `q`, the rest still use the old positions `p`, both read through the group label `l j`. -/
def emMoveSplice {k : ℕ} (l : Fin k → Fin 3) (p q : Fin 3 → ZMod 5)
    (n : ℕ) (j : Fin k) : ZMod 5 :=
  if j.val < n then q (l j) else p (l j)

/-- The board form of a spliced configuration at group `i`: positions from `q` for groups below `i`, from `p` for groups at or above `i`, plus `q i` exactly when `b` is true. -/
def emMoveBoard (p q : Fin 3 → ZMod 5) (i : Fin 3) (b : Bool) :
    Finset (ZMod 5) :=
  (Finset.univ.image fun j => if j < i then q j else p j) ∪
    (if b then {q i} else ∅)

/-- Under monotone surjective `l`, the occupied set of the splice at `i` is the board at `l i`, where `b` records whether some earlier robot already has group `l i`. -/
private theorem emMoveSpliceBoard {k : ℕ} {l : Fin k → Fin 3}
    (hl : Monotone l) (hs : Function.Surjective l) (p q : Fin 3 → ZMod 5)
    (i : Fin k) (b : Bool)
    (hb : b = true ↔ ∃ j : Fin k, j.val < i.val ∧ l j = l i) :
    emMoveOcc (emMoveSplice l p q i.val) = emMoveBoard p q (l i) b := by
  ext x
  simp only [emMoveMem, emMoveBoard, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j.val < i.val
    · have hle : l j ≤ l i := hl (le_of_lt hji)
      rcases lt_or_eq_of_le hle with hlt | he
      · exact Or.inl ⟨l j, by simpa [emMoveSplice, hji, hlt] using hj⟩
      · have ht := hb.mpr ⟨j, hji, he⟩
        exact Or.inr (by simpa [ht, emMoveSplice, hji, he] using hj.symm)
    · have hn : ¬ l j < l i := not_lt_of_ge (hl (Nat.le_of_not_gt hji))
      exact Or.inl ⟨l j, by simpa [emMoveSplice, hji, hn] using hj⟩
  · rintro (⟨v, hv⟩ | hx)
    · obtain ⟨j, rfl⟩ := hs v
      rcases lt_trichotomy (l j) (l i) with hlt | he | hgt
      · have hji : j.val < i.val :=
          lt_of_not_ge fun h => (not_lt_of_ge (hl h)) hlt
        exact ⟨j, by simpa [emMoveSplice, hji, hlt] using hv⟩
      · exact ⟨i, by simpa [emMoveSplice, he] using hv⟩
      · have hji : ¬ j.val < i.val :=
          fun h => (not_lt_of_ge (hl (le_of_lt h))) hgt
        exact ⟨j, by simpa [emMoveSplice, hji, not_lt_of_ge hgt.le] using hv⟩
    · cases b with
      | false => simp at hx
      | true =>
        obtain ⟨j, hj, he⟩ := hb.mp rfl
        have hh : x = q (l i) := by simpa using hx
        exact ⟨j, by simpa [emMoveSplice, hj, he] using hh.symm⟩

/-- A step of rule `r` at robot `i` from `c` to `d`: `r` can move robot `i` from `c i` to `d i` in the occupied set of `c`, and every other robot `j ≠ i` stays at `d j = c j`. -/
def emMoveStep {k : ℕ} (r : EmMoveRule) (i : Fin k)
    (c d : Fin k → ZMod 5) : Prop :=
  emMoveCan r (emMoveOcc c) (c i) (d i) ∧ ∀ j, j ≠ i → d j = c j

/-- If `r` can move a robot from `p (l i)` to `q (l i)` in the occupied set of the splice at cut `i.val`, then advancing the cut to `i.val + 1` is an `emMoveStep` for robot `i`: the hypothesis is the moving part, and every other robot keeps the same position because its index is either below both cuts or at or above both. -/
private theorem emMoveSpliceStep {k : ℕ} {r : EmMoveRule} {l : Fin k → Fin 3}
    {p q : Fin 3 → ZMod 5} {i : Fin k}
    (h : emMoveCan r (emMoveOcc (emMoveSplice l p q i.val)) (p (l i)) (q (l i))) :
    emMoveStep r i (emMoveSplice l p q i.val) (emMoveSplice l p q (i.val + 1)) := by
  refine ⟨by simpa [emMoveSplice] using h, ?_⟩
  intro j hj
  have hv : j.val ≠ i.val := fun he => hj (Fin.ext he)
  have hi : j.val < i.val + 1 ↔ j.val < i.val := by omega
  simp [emMoveSplice, hi]

/-- The robot activated at time `t` in the cyclic round-robin order: index `t % k` as an element of `Fin k`, requiring `0 < k` so the residue is a valid index. -/
def emMoveIndex {k : ℕ} (hk : 0 < k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt t hk⟩

/-- The dichotomy for the successor residue modulo `k`: either `(t + 1) % k = 0` and `t % k + 1 = k` (the cyclic order wraps), or `(t + 1) % k = t % k + 1` and `t % k + 1 < k` (it advances without wrapping). -/
private theorem emMoveMod {k : ℕ} (hk : 0 < k) (t : ℕ) :
    ((t + 1) % k = 0 ∧ t % k + 1 = k) ∨
      ((t + 1) % k = t % k + 1 ∧ t % k + 1 < k) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Emmovemod.succ_mod_cases hk t

/-- With at least two robots (`2 ≤ k`), successive times activate different robots: `emMoveIndex hk (t + 1) ≠ emMoveIndex hk t`, since the residues would otherwise be equal, contradicting `emMoveMod`. -/
private theorem emMoveIndexNe {k : ℕ} (hk : 0 < k) (hk' : 2 ≤ k) (t : ℕ) :
    emMoveIndex hk (t + 1) ≠ emMoveIndex hk t := by
  intro h
  have hv : (t + 1) % k = t % k := congrArg Fin.val h
  rcases emMoveMod hk t with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega

/-- The number of completed cyclic sweeps by time `t`, defined recursively: `emMoveEpoch k 0 = 0`, and each step adds `1` exactly when `t % k + 1 = k`, i.e. when the activation wraps past the last robot, and otherwise leaves the count unchanged. -/
def emMoveEpoch (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => emMoveEpoch k t + if t % k + 1 = k then 1 else 0

/-- The pair of group-position assignments `(p, q)` is good for rule `r` and labelling `l` if, for every robot `i`, the splice at cut `i.val` occupies at least two nodes and `r` can move robot `i` from `p (l i)` to `q (l i)` in that occupied set. -/
def emMoveGood {k : ℕ} (r : EmMoveRule) (l : Fin k → Fin 3)
    (p q : Fin 3 → ZMod 5) : Prop :=
  ∀ i : Fin k, let s := emMoveOcc (emMoveSplice l p q i.val)
    2 ≤ s.card ∧ emMoveCan r s (p (l i)) (q (l i))

/-- Goodness is preserved under a common translation: if `emMoveGood r l p q` holds, then translating every group position by the same `a` (both `p` and `q`) is still good, because translating the splice translates its occupied set and `emMoveSym` carries the move. -/
private theorem emMoveGoodTranslate {k : ℕ} {r : EmMoveRule} {l : Fin k → Fin 3}
    {p q : Fin 3 → ZMod 5} (h : emMoveGood r l p q) (a : ZMod 5) :
    emMoveGood r l (fun j => a + p j) (fun j => a + q j) := by
  intro i
  have hpos : emMoveSplice l (fun j => a + p j) (fun j => a + q j) i.val =
      fun j => a + emMoveSplice l p q i.val j := by
    funext j
    unfold emMoveSplice
    split <;> rfl
  have hs : emMoveOcc (emMoveSplice l (fun j => a + p j) (fun j => a + q j) i.val) =
      (emMoveOcc (emMoveSplice l p q i.val)).image (fun z => a + z) := by
    simp [hpos, emMoveOcc, Finset.image_image, Function.comp_def]
  dsimp only
  rw [hs]
  constructor
  · rw [Finset.card_image_of_injective _ (fun _ _ hxy => add_left_cancel hxy)]
    exact (h i).1
  · simpa only [sign, ite_true, one_mul] using emMoveSym a true (h i).2

/-- From a sequence of assignments `p` whose successive pairs are all good (`emMoveGood r l (p n) (p (n + 1))` for every `n`) and `0 < k`, build a whole run `c`: it starts as `p 0 ∘ l`, each step `t` moves robot `emMoveIndex hk t` by an `emMoveStep`, and every configuration occupies at least two nodes. The pair used at time `t` is indexed by `emMoveEpoch k t`. -/
private theorem emMoveWholeRun {k : ℕ} (hk : 0 < k) {r : EmMoveRule}
    {l : Fin k → Fin 3} (p : ℕ → Fin 3 → ZMod 5)
    (hp : ∀ n, emMoveGood r l (p n) (p (n + 1))) :
    ∃ c : ℕ → Fin k → ZMod 5, c 0 = p 0 ∘ l ∧
      (∀ t, emMoveStep r (emMoveIndex hk t) (c t) (c (t + 1))) ∧
      (∀ t, 2 ≤ (emMoveOcc (c t)).card) := by
  let c (t : ℕ) := emMoveSplice l (p (emMoveEpoch k t))
    (p (emMoveEpoch k t + 1)) (t % k)
  refine ⟨c, by funext j; simp [c, emMoveEpoch, emMoveSplice], ?_, ?_⟩
  · intro t
    let n := emMoveEpoch k t
    let i := emMoveIndex hk t
    have hn : c (t + 1) = emMoveSplice l (p n) (p (n + 1)) (t % k + 1) := by
      rcases emMoveMod hk t with ⟨ht, he⟩ | ⟨ht, hlt⟩
      · funext j
        simp [c, n, emMoveEpoch, ht, he, emMoveSplice, j.isLt]
      · simp [c, n, emMoveEpoch, ht, ne_of_lt hlt]
    rw [hn]
    exact emMoveSpliceStep (i := i) (hp n i).2
  · intro t
    exact (hp (emMoveEpoch k t) (emMoveIndex hk t)).1

/-- One checked move row for the away sweep: a triple consisting of the occupied set, the node a robot moves from, and the node it moves to. -/
abbrev MidMoveRow_FiveTowerMoveTTowardManyAdjOutEndInMidMove := Finset (ZMod 5) × ZMod 5 × ZMod 5

/-- The ten move rows checked for the away sweep, each a `MidMoveRow_FiveTowerMoveTTowardManyAdjOutEndInMidMove` triple `(occupied set, from, to)`: the first sweep on `{0, 1, 3}`, the four-node board `{0, 1, 2, 3}`, the three-node block `{0, 1, 2}`, the two-node set `{1, 3}`, and their translates by `4` and by `0` with the orientation flipped. -/
def emMoveAwayRows : List MidMoveRow_FiveTowerMoveTTowardManyAdjOutEndInMidMove :=
  [({0,1,3}, 0, 1), ({0,1,3}, 1, 0), ({0,1,3}, 3, 2), ({0,1,2,3}, 3, 2),
    ({0,1,2}, 1, 0), ({1,3}, 1, 0), ({0,2}, 0, 4),
    ({4,0,2}, 0, 4), ({4,0,2}, 2, 1), ({4,0,1,2}, 2, 1)]

/-- The pair `(p, q)` is checked if, for every group `i : Fin 3` and every flag `b : Bool`, the board `emMoveBoard p q i b` occupies at least two nodes and the triple `(emMoveBoard p q i b, p i, q i)` occurs in `emMoveAwayRows`. -/
def emMoveChecked (p q : Fin 3 → ZMod 5) : Prop :=
  ∀ i : Fin 3, ∀ b : Bool,
    2 ≤ (emMoveBoard p q i b).card ∧
      (emMoveBoard p q i b, p i, q i) ∈ emMoveAwayRows

/-- A checked pair is good: if `l` is monotone and surjective, `r` can perform every row of `emMoveAwayRows`, and `emMoveChecked p q` holds, then `emMoveGood r l p q` holds, by identifying each splice with the corresponding board via `emMoveSpliceBoard` and applying the checked data at group `l i`. -/
private theorem emMoveCheckedGood {k : ℕ} {r : EmMoveRule} {l : Fin k → Fin 3}
    (hl : Monotone l) (hs : Function.Surjective l)
    (hr : ∀ row ∈ emMoveAwayRows, emMoveCan r row.1 row.2.1 row.2.2)
    {p q : Fin 3 → ZMod 5} (h : emMoveChecked p q) : emMoveGood r l p q := by
  classical
  intro i
  let b := decide (∃ j : Fin k, j.val < i.val ∧ l j = l i)
  have he := emMoveSpliceBoard hl hs p q i b (by simp [b])
  dsimp only
  rw [he]
  exact ⟨(h (l i) b).1, hr _ (h (l i) b).2⟩

private theorem emMoveAwayGood {k : ℕ} {r : EmMoveRule} {l : Fin k → Fin 3}
    (hl : Monotone l) (hs : Function.Surjective l)
    (h01 : emMoveCan r {0,1,3} 0 1) (h10 : emMoveCan r {0,1,3} 1 0)
    (h32 : emMoveCan r {0,1,3} 3 2) (h34 : emMoveCan r {0,1,3} 3 4)
    (hfour : emMoveCan r {0,1,2,3} 3 2) (hmid : emMoveCan r {0,1,2} 1 0)
    (haway : emMoveCan r {1,3} 1 0) :
    ∃ p : ℕ → Fin 3 → ZMod 5, p 0 = ![0,1,3] ∧
      ∀ n, emMoveGood r l (p n) (p (n + 1)) := by
  have h04 : emMoveCan r {0,2} 0 4 := by
    convert emMoveSym 4 true haway using 1 <;> decide
  have h04' : emMoveCan r {4,0,2} 0 4 := by
    convert emMoveSym 0 false h01 using 1 <;> decide
  have h21 : emMoveCan r {4,0,2} 2 1 := by
    convert emMoveSym 0 false h34 using 1 <;> decide
  have h21' : emMoveCan r {4,0,1,2} 2 1 := by
    convert emMoveSym 4 true hfour using 1 <;> decide
  have hr : ∀ row ∈ emMoveAwayRows, emMoveCan r row.1 row.2.1 row.2.2 := by
    intro row h
    simp only [emMoveAwayRows, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  have hfirst : emMoveChecked ![0,1,3] ![1,0,2] := by
    unfold emMoveChecked
    decide
  have hrepeat : emMoveChecked ![1,0,2] ![0,4,1] := by
    unfold emMoveChecked
    decide
  let p : ℕ → Fin 3 → ZMod 5
    | 0 => ![0,1,3]
    | n + 1 => fun j => -(n : ZMod 5) + (![1,0,2] : Fin 3 → ZMod 5) j
  refine ⟨p, rfl, ?_⟩
  intro n
  cases n with
  | zero =>
    simpa [p] using emMoveCheckedGood hl hs hr hfirst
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
    exact emMoveGoodTranslate (emMoveCheckedGood hl hs hr hrepeat) (-(n : ZMod 5))

private theorem emMoveCut {k : ℕ} {l : Fin k → Fin 3}
    (hl : Monotone l) (hs : Function.Surjective l) :
    ∃ a : Fin k, l a = 1 ∧ ∀ i : Fin k, i.val < a.val ↔ l i = 0  :=
  Shared.cut_first_nonzero hl hs

private theorem emMoveSplicePrefix {k : ℕ} {r : EmMoveRule} {l : Fin k → Fin 3}
    (hl : Monotone l) (hs : Function.Surjective l)
    (h01 : emMoveCan r {0,1,3} 0 1) {i : Fin k} (hi : l i = 0) :
    emMoveStep r i (emMoveSplice l ![0,1,3] ![1,1,3] i.val)
      (emMoveSplice l ![0,1,3] ![1,1,3] (i.val + 1)) := by
  classical
  apply emMoveSpliceStep
  let b := decide (∃ j : Fin k, j.val < i.val ∧ l j = l i)
  rw [emMoveSpliceBoard hl hs _ _ i b (by simp [b]), hi]
  have hb : ∀ b : Bool, emMoveBoard ![0,1,3] ![1,1,3] 0 b = {0,1,3} := by
    intro b
    cases b <;> decide
  rw [hb]
  exact h01

private theorem emMoveStitch {k : ℕ} (hk : 0 < k) {r : EmMoveRule}
    {l : Fin k → Fin 3} {a : Fin k}
    (ha : ∀ i : Fin k, i.val < a.val ↔ l i = 0)
    (hl : Monotone l) (hs : Function.Surjective l) (h01 : emMoveCan r {0,1,3} 0 1)
    (tail : ℕ → Fin k → ZMod 5) (hzero : tail 0 = (![1,1,3] : Fin 3 → ZMod 5) ∘ l)
    (htail : ∀ t, emMoveStep r (emMoveIndex hk (a.val + t)) (tail t) (tail (t + 1)))
    (hsafe : ∀ t, 2 ≤ (emMoveOcc (tail t)).card) :
    ∃ c : ℕ → Fin k → ZMod 5, c 0 = (![0,1,3] : Fin 3 → ZMod 5) ∘ l ∧
      (∀ t, emMoveStep r (emMoveIndex hk t) (c t) (c (t + 1))) ∧
      ∀ T, ∃ t ≥ T, 2 ≤ (emMoveOcc (c t)).card := by
  let sweep := emMoveSplice l ![0,1,3] ![1,1,3]
  have hend : tail 0 = sweep a.val := by
    rw [hzero]
    funext j
    by_cases h : j.val < a.val
    · simp [sweep, emMoveSplice, h]
    · have hn : l j ≠ 0 := fun he => h ((ha j).mpr he)
      have hh : ∀ v : Fin 3, v ≠ 0 →
          (![1,1,3] : Fin 3 → ZMod 5) v = (![0,1,3] : Fin 3 → ZMod 5) v := by decide
      simpa [sweep, emMoveSplice, h, Function.comp_def] using hh (l j) hn
  let c (t : ℕ) := if t < a.val then sweep t else tail (t - a.val)
  have hpre (t : ℕ) (ht : t ≤ a.val) : c t = sweep t := by
    rcases lt_or_eq_of_le ht with h | rfl
    · simp [c, h]
    · simp [c, hend]
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [hpre 0 (Nat.zero_le _)]
    funext j
    simp [sweep, emMoveSplice]
  · intro t
    by_cases ht : t < a.val
    · let i := emMoveIndex hk t
      have hai := a.isLt
      have hi : i.val = t := Nat.mod_eq_of_lt (by omega)
      have hla := (ha i).mp (show i.val < a.val by rw [hi]; exact ht)
      rw [hpre t ht.le, hpre (t + 1) (by omega)]
      simpa only [sweep, hi] using emMoveSplicePrefix hl hs h01 hla
    · have h₁ : t = a.val + (t - a.val) := by omega
      have h₂ : t + 1 - a.val = t - a.val + 1 := by omega
      have h₃ : ¬ t + 1 < a.val := by omega
      simpa only [c, ite_eq_right ht, ite_eq_right h₃, h₂, ← h₁] using htail (t - a.val)
  · intro T
    refine ⟨a.val + T, by omega, ?_⟩
    have hn : ¬ a.val + T < a.val := by omega
    have he : a.val + T - a.val = T := by omega
    simpa [c, hn, he] using hsafe T

private theorem emMoveUpdateMem {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k}
    {x y : ZMod 5} :
    y ∈ emMoveOcc (Function.update c i x) ↔ y = x ∨ ∃ j, j ≠ i ∧ c j = y := by
  rw [emMoveMem]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · subst j
      exact Or.inl (by simpa using hj.symm)
    · exact Or.inr ⟨j, h, by simpa [Function.update_of_ne h] using hj⟩
  · rintro (rfl | ⟨j, h, hj⟩)
    · exact ⟨i, by simp⟩
    · exact ⟨j, by simpa [Function.update_of_ne h] using hj⟩

private theorem emMoveUpdateStep {k : ℕ} {r : EmMoveRule} {c : Fin k → ZMod 5}
    {i : Fin k} {x : ZMod 5} (h : emMoveCan r (emMoveOcc c) (c i) x) :
    emMoveStep r i c (Function.update c i x) := by
  exact ⟨by simpa using h, fun _ hj => Function.update_of_ne hj _ _⟩

def emMoveRelay {k : ℕ} (i : Fin k) (c : Fin k → ZMod 5) : Prop :=
  (emMoveOcc c = {1,3} ∧ ∃ j, j ≠ i ∧ c j = c i) ∨
  (emMoveOcc c = {1,2,3} ∧ ∃ j, c j = 2 ∧ ∀ v, c v = 2 → v = j)

private theorem emMoveRelayNext {k : ℕ} {r : EmMoveRule} {i j : Fin k}
    (hij : j ≠ i) {c : Fin k → ZMod 5} (hc : emMoveRelay i c)
    (htoward : ∀ x : ZMod 5, x = 1 ∨ x = 3 → emMoveCan r {1,3} x 2)
    (hstay : ∀ x : ZMod 5, x = 1 ∨ x = 3 → emMoveCan r {1,2,3} x x)
    (hmid : ∀ x : ZMod 5, x = 1 ∨ x = 3 → emMoveCan r {1,2,3} 2 x) :
    ∃ d, emMoveRelay j d ∧ emMoveStep r i c d := by
  have hmem (v : Fin k) : c v ∈ emMoveOcc c := emMoveMem.mpr ⟨v, rfl⟩
  rcases hc with ⟨hs, u, hui, hu⟩ | ⟨hs, u, hu, huniq⟩
  · have hends (v : Fin k) : c v = 1 ∨ c v = 3 := by
      simpa [hs] using hmem v
    have hw (x : ZMod 5) (hx : x = 1 ∨ x = 3) : ∃ v, v ≠ i ∧ c v = x := by
      have hm : x ∈ emMoveOcc c := by simpa [hs] using hx
      obtain ⟨v, hv⟩ := emMoveMem.mp hm
      by_cases he : v = i
      · subst v
        exact ⟨u, hui, hu.trans hv⟩
      · exact ⟨v, he, hv⟩
    let d := Function.update c i 2
    have hd : emMoveOcc d = {1,2,3} := by
      ext x
      change x ∈ emMoveOcc (Function.update c i 2) ↔ _
      rw [emMoveUpdateMem]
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
    · exact emMoveUpdateStep (by rw [hs]; exact htoward _ (hends i))
  · have hends (v : Fin k) (hv : v ≠ u) : c v = 1 ∨ c v = 3 := by
      have hm : c v = 1 ∨ c v = 2 ∨ c v = 3 := by simpa [hs] using hmem v
      rcases hm with he | he | he
      · exact Or.inl he
      · exact False.elim (hv (huniq v he))
      · exact Or.inr he
    by_cases hi : i = u
    · subst u
      let d := Function.update c i (c j)
      have hd : emMoveOcc d = {1,3} := by
        ext x
        change x ∈ emMoveOcc (Function.update c i (c j)) ↔ _
        rw [emMoveUpdateMem]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨v, hv, rfl⟩)
          · exact hends j hij
          · exact hends v hv
        · intro hx
          have hm : x ∈ emMoveOcc c := by
            rw [hs]
            rcases hx with rfl | rfl <;> decide
          obtain ⟨v, hv⟩ := emMoveMem.mp hm
          have hvi : v ≠ i := by
            intro he
            subst v
            have hn : ¬ ((2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 3) := by decide
            exact hn (hu ▸ hv.symm ▸ hx)
          exact Or.inr ⟨v, hvi, hv⟩
      refine ⟨d, Or.inl ⟨hd, i, Ne.symm hij, ?_⟩, ?_⟩
      · simp [d, Function.update_of_ne hij]
      · exact emMoveUpdateStep (by rw [hs, hu]; exact hmid _ (hends j hij))
    · exact ⟨c, Or.inr ⟨hs, u, hu, huniq⟩,
        ⟨by rw [hs]; exact hstay _ (hends i hi), fun _ _ => rfl⟩⟩

private theorem emMoveOrbit {α : Type*} (I : ℕ → α → Prop) (R : ℕ → α → α → Prop)
    (x : α) (hx : I 0 x) (h : ∀ t y, I t y → ∃ z, I (t + 1) z ∧ R t y z) :
    ∃ f : ℕ → α, f 0 = x ∧ (∀ t, I t (f t)) ∧ ∀ t, R t (f t) (f (t + 1))  :=
  Shared.orbit_of_step I R x hx h

private theorem emMoveRealize (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (h5n : 3 ≤ 5) (start : (k : ℕ) → Fin k → ZMod 5)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (c : ℕ → Fin alg.robots → ZMod 5)
    (hinit : ∀ j, c 0 j = start alg.robots (π j))
    (hstep : ∀ t, emMoveStep (alg.move 5) (emMoveIndex hk t) (c t) (c (t + 1)))
    (hsafe : ∀ T, ∃ t ≥ T, 2 ≤ (emMoveOcc (c t)).card) :
    ∃ e : Execution axes ⟨5, h5n, start⟩ alg, ¬ Gathers e.pos := by
  classical
  let pos (t : ℕ) (j : Fin alg.robots) := c t (π.symm j)
  let active : MobilityMatters.Schedule.RoundSchedule (Fin alg.robots) :=
    fun t => {π (emMoveIndex hk t)}
  let ori (t : ℕ) : Bool := Classical.choose (hstep t).1
  have hpos (t : ℕ) : emMoveOcc (pos t) = emMoveOcc (c t) := by
    ext x
    simp only [emMoveMem]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨π.symm j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨π j, by simpa [pos] using hj⟩
  have hsched : axes.scheduler.allows axes.order active := by
    rw [hs, ho]
    refine ⟨⟨fun t => ⟨π (emMoveIndex hk t), rfl⟩, ?_⟩, ⟨π, ?_⟩⟩
    · intro j t
      let u := t * alg.robots + (π.symm j).val
      have hmul := Nat.mul_le_mul_left t (show 1 ≤ alg.robots from hk)
      rw [Nat.mul_one] at hmul
      have hle : t ≤ u := by dsimp [u]; omega
      have hu : emMoveIndex hk u = π.symm j := by
        apply Fin.ext
        simp [emMoveIndex, u, Nat.add_mod, Nat.mod_eq_of_lt (π.symm j).isLt]
      exact ⟨u, hle, by simp [active, hu]⟩
    · intro t j hj
      have hix : emMoveIndex hk t = j := Fin.ext hj
      simp [active, hix]
  let e : Execution axes ⟨5, h5n, start⟩ alg :=
    { pos := pos
      active := active
      orient := fun t _ => ori t
      start := by funext j; simpa [pos] using hinit (π.symm j)
      step_active := by
        intro t j hj
        have he : j = π (emMoveIndex hk t) := by simpa [active] using hj
        subst j
        simp only [dest, hm, pos, Equiv.symm_apply_apply]
        rw [emMoveEngineView, hpos]
        exact (Classical.choose_spec (hstep t).1).symm
      step_idle := by
        intro t j hj
        have hne : π.symm j ≠ emMoveIndex hk t := by
          intro he
          apply hj
          have hh := congrArg π he
          simpa [active] using hh
        exact (hstep t).2 _ hne
      sched := hsched }
  refine ⟨e, ?_⟩
  rintro ⟨T, x, hx⟩
  obtain ⟨t, ht, hcard⟩ := hsafe T
  have hb : emMoveOcc (pos t) ⊆ {x} := by
    intro y hy
    obtain ⟨j, hj⟩ := emMoveMem.mp hy
    have hjx : pos t j = x := hx t ht j
    simp [← hj, hjx]
  have hle := Finset.card_le_card hb
  rw [hpos] at hle
  simp only [Finset.card_singleton] at hle
  omega

theorem fiveTower_moveT_towardManyAdjOutEndInMidMoveGapFree (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hmid : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hgap : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = 3 then 1 else 0) = .bwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, h5n, start⟩
  change n = 5 at h5
  subst n
  let r : EmMoveRule := alg.move 5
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
  obtain ⟨π, hπ⟩ := emMoveGroupOrder lab
  let l := lab ∘ π
  have hl : Monotone l := hπ
  have hlall : Function.Surjective l := hlab.comp π.surjective
  have hinit (j : Fin alg.robots) : (![0,1,3] : Fin 3 → ZMod 5) (l j) = s (π j) := by
    have h : s (π j) = 0 ∨ s (π j) = 1 ∨ s (π j) = 3 := hn.1 (π j)
    rcases h with h | h | h <;> simp [l, lab, h, nz₁, nz₃, no₃]
  have hv₁ : emMoveView {0,1,3} 0 true =
      (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) := by
    funext z
    change Fin 5 at z
    fin_cases z <;> decide
  have h01 : emMoveCan r {0,1,3} 0 1 := by
    have h : r (emMoveView {0,1,3} 0 true) = .fwd := hv₁ ▸ h1
    exact ⟨true, by rw [h]; decide⟩
  have h10 : emMoveCan r {0,1,3} 1 0 := by
    convert emMoveSym 1 false h01 using 1 <;> decide
  have hv₃ : emMoveView {0,1,3} 3 true =
      (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) := by
    funext z
    change Fin 5 at z
    fin_cases z <;> decide
  have hiso : emMoveCan r {0,1,3} 3 2 ∧ emMoveCan r {0,1,3} 3 4 := by
    have hn₃ : r (emMoveView {0,1,3} 3 true) ≠ .stay := hv₃ ▸ h3
    cases h : r (emMoveView {0,1,3} 3 true) with
    | stay => exact False.elim (hn₃ h)
    | fwd =>
      have h' : emMoveCan r {0,1,3} 3 4 := ⟨true, by rw [h]; decide⟩
      exact ⟨by convert emMoveSym 1 false h' using 1 <;> decide, h'⟩
    | bwd =>
      have h' : emMoveCan r {0,1,3} 3 2 := ⟨true, by rw [h]; decide⟩
      exact ⟨h', by convert emMoveSym 1 false h' using 1 <;> decide⟩
  have hvA : emMoveView {0,1,2,3} 3 true =
      (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
    funext z
    change Fin 5 at z
    fin_cases z <;> decide
  have hfour : emMoveCan r {0,1,2,3} 3 2 := by
    have h : r (emMoveView {0,1,2,3} 3 true) = .bwd := hvA ▸ hA1
    exact ⟨true, by rw [h]; decide⟩
  have hvMid : emMoveView {0,1,2} 1 true =
      (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) := by
    funext z
    change Fin 5 at z
    fin_cases z <;> decide
  have hcenter : emMoveCan r {0,1,2} 1 0 ∧ emMoveCan r {0,1,2} 1 2 := by
    have hnmid : r (emMoveView {0,1,2} 1 true) ≠ .stay := hvMid ▸ hmid
    cases h : r (emMoveView {0,1,2} 1 true) with
    | stay => exact False.elim (hnmid h)
    | fwd =>
      have h' : emMoveCan r {0,1,2} 1 2 := ⟨true, by rw [h]; decide⟩
      exact ⟨by convert emMoveSym 2 false h' using 1 <;> decide, h'⟩
    | bwd =>
      have h' : emMoveCan r {0,1,2} 1 0 := ⟨true, by rw [h]; decide⟩
      exact ⟨h', by convert emMoveSym 2 false h' using 1 <;> decide⟩
  have hresult (c : ℕ → Fin alg.robots → ZMod 5)
      (hstart : c 0 = (![0,1,3] : Fin 3 → ZMod 5) ∘ l)
      (hstep : ∀ t, emMoveStep r (emMoveIndex hk t) (c t) (c (t + 1)))
      (hsafe : ∀ T, ∃ t ≥ T, 2 ≤ (emMoveOcc (c t)).card) :
      ∃ e : Execution axes ⟨5, h5n, start⟩ alg, ¬ Gathers e.pos := by
    apply emMoveRealize axes hm hs ho alg h5n start hk π c _ hstep hsafe
    intro j
    rw [hstart]
    exact hinit j
  have hprefix (a : Fin alg.robots) (ha : ∀ i : Fin alg.robots, i.val < a.val ↔ l i = 0)
      (tail : ℕ → Fin alg.robots → ZMod 5)
      (hz : tail 0 = (![1,1,3] : Fin 3 → ZMod 5) ∘ l)
      (ht : ∀ t, emMoveStep r (emMoveIndex hk (a.val + t)) (tail t) (tail (t + 1)))
      (hf : ∀ t, 2 ≤ (emMoveOcc (tail t)).card) :
      ∃ e : Execution axes ⟨5, h5n, start⟩ alg, ¬ Gathers e.pos := by
    obtain ⟨c, hc, hstep, hsafe⟩ := emMoveStitch hk ha hl hlall h01 tail hz ht hf
    exact hresult c hc hstep hsafe
  obtain ⟨a, hla, ha⟩ := emMoveCut hl hlall
  let cgap : Fin alg.robots → ZMod 5 := (![1,1,3] : Fin 3 → ZMod 5) ∘ l
  have hgap' : emMoveOcc cgap = {1,3} := by
    ext x
    rw [emMoveMem]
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
  have hvG : emMoveView {1,3} 1 true = (fun z => if z = 0 ∨ z = 2 then 1 else 0) := by
    funext z
    change Fin 5 at z
    fin_cases z <;> decide
  have hvG' : emMoveView {1,3} 1 false = (fun z => if z = 0 ∨ z = 3 then 1 else 0) := by
    funext z
    change Fin 5 at z
    fin_cases z <;> decide
  -- the robot on `1` of `{1,3}` can stay, or can step away to `0`
  have hcase : emMoveCan r {1,3} 1 1 ∨ emMoveCan r {1,3} 1 0 := by
    cases hG : r (emMoveView {1,3} 1 true) with
    | stay => exact Or.inl ⟨true, by rw [hG]; decide⟩
    | bwd => exact Or.inr ⟨true, by rw [hG]; decide⟩
    | fwd =>
      cases hG' : r (emMoveView {1,3} 1 false) with
      | stay => exact Or.inl ⟨false, by rw [hG']; decide⟩
      | fwd => exact Or.inr ⟨false, by rw [hG']; decide⟩
      | bwd =>
        exact absurd ⟨hvG ▸ hG, hvG' ▸ hG'⟩ hgap
  rcases hcase with hleft | haway
  · have hright : emMoveCan r {1,3} 3 3 := by
      convert emMoveSym 4 false hleft using 1 <;> decide
    apply hprefix a ha (fun _ => cgap) rfl
    · intro t
      let i := emMoveIndex hk (a.val + t)
      have hi : cgap i = 1 ∨ cgap i = 3 := by
        have h := (emMoveMem (c := cgap)).mpr ⟨i, rfl⟩
        simpa [hgap'] using h
      refine ⟨?_, fun _ _ => rfl⟩
      change emMoveCan r (emMoveOcc cgap) (cgap i) (cgap i)
      rw [hgap']
      rcases hi with hi | hi
      · simpa [hi] using hleft
      · simpa [hi] using hright
    · intro t
      rw [hgap']
      decide
  · obtain ⟨p, hp, hgood⟩ := emMoveAwayGood hl hlall h01 h10 hiso.1 hiso.2 hfour hcenter.1 haway
    obtain ⟨c, hzero, hstep, hsafe⟩ := emMoveWholeRun hk p hgood
    exact hresult c (by rw [hzero, hp]) hstep (fun T => ⟨T, le_rfl, hsafe T⟩)

theorem fiveTower_moveT_towardManyAdjOutEndInMidMove (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hf12 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd)
    (hb34 : alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hmid : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hg : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = 3 then 1 else 0) = .bwd
  · exact fiveTower_moveT_towardManyAdjOutEndInMidMoveGapIn axes hm hs ho alg w h5 hn h3 h1 h2 hc
      hA1 hA4 hM2 hM3 hf12 hb34 hmid hg.1 hg.2
  · exact fiveTower_moveT_towardManyAdjOutEndInMidMoveGapFree axes hm hs ho alg w h5 hn h3 h1 hA1
      hmid hg

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
