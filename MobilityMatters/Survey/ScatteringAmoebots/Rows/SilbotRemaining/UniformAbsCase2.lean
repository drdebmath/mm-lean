module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCheck

@[expose] public section

/-!
# The uniform SILBOT candidate: the abstract graph for two frame cases (hub #3156 piece)

| Source | Lean | Status |
| --- | --- | --- |
| #3156 split, brief (b) | `graphOK_AB`, `graphOK_AD` | PROVED |

The certificate checks each layer of the abstract Reserve/Commit graph, merging duplicate
states within the layer. Its soundness proof transfers the checks to `explore` and `GraphOK`.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
open MobilityMatters.Assemble.Matter MobilityMatters.Matter

/-- A triple of values of type `α`, written as a nested pair `α × α × α`. The tuple encoding used by the certificate for the three robots: the first component is robot `0`, the second is robot `1` and the third is robot `2`. -/
abbrev uabTriple (α : Type) := α × α × α

/-- A certificate state for the three robots: a `uabTriple Node` of current head nodes, paired with a `uabTriple (Option Node)` of reservations, where `some x` records a reservation of node `x` and `none` records no reservation. It is decoded to `AState (Fin 3)` by `uabDecode`. -/
abbrev uabState := uabTriple Node × uabTriple (Option Node)

/-- View a triple as a function on `Fin 3`: index 0, 1, 2 select the first, second and third component. It converts the tuple encoding used by the certificate into the robot-indexed form used by `AState`, `Start` and `Interacting`. -/
def uabVec {α : Type} (t : uabTriple α) : Fin 3 → α :=
  ![t.1, t.2.1, t.2.2]

/-- Decode a certificate state (a triple of head nodes and a triple of optional expansion targets) into the abstract state `AState (Fin 3)` of the Reserve/Commit graph, using `uabVec` on both components. Soundness lemmas relate the tuple-level checks to `explore` through this map. -/
def uabDecode (s : uabState) : AState (Fin 3) :=
  ⟨uabVec s.1, uabVec s.2⟩

/-- Replace the component of a triple at robot index `i` by `x`, leaving the other two unchanged. It is the tuple-level counterpart of `Function.update` and implements the commit and reserve updates in `uabStepAt`. -/
def uabReplace {α : Type} (t : uabTriple α) (i : Fin 3) (x : α) : uabTriple α :=
  if i = 0 then (x, t.2.1, t.2.2)
  else if i = 1 then (t.1, x, t.2.2)
  else (t.1, t.2.1, x)

/-- Viewing a triple after `uabReplace` at `i` equals `Function.update` of the viewed triple at `i`. It links the tuple-level successor computation to the function-level transitions, and is used in `uabSteps_eq`. -/
theorem uabVec_replace {α : Type} (t : uabTriple α) (i : Fin 3) (x : α) :
    uabVec (uabReplace t i x) = Function.update (uabVec t) i x := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

/-- Two Booleans are equal when each is `true` exactly when the other is. It turns the propositional equivalences about the certificate checks into equalities of Boolean functions, e.g. in `uabAll_list`, `uabAdj_eq` and `uabGood_eq`. -/
theorem uabBoolEq {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Conjunction of the values of a Boolean predicate on the three robot indices: `f 0 && (f 1 && f 2)`. This is the tuple-level analogue of quantifying over all of `Fin 3` used by the certificate checks. -/
def uabAll (f : Fin 3 → Bool) : Bool :=
  f 0 && (f 1 && f 2)

/-- The predicate `uabAll f` is `true` exactly when `f i` is `true` for every robot index `i : Fin 3`. It unpacks the nested conjunction over indices `0`, `1` and `2` into a universal statement. -/
theorem uabAll_true (f : Fin 3 → Bool) :
    uabAll f = true ↔ ∀ i, f i = true := by
  simp only [uabAll, Bool.and_eq_true]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2⟩

/-- The predicate `uabAll f` agrees with checking `f` on every element of the list `(List.finRange 3)`, i.e. the indices `0`, `1` and `2`. It lets certificate checks written with `uabAll` be rewritten as a list `all` check. -/
theorem uabAll_list (f : Fin 3 → Bool) :
    uabAll f = (List.finRange 3).all f := by
  apply uabBoolEq
  simp [uabAll_true, List.all_eq_true, List.mem_finRange]

/-- Existence over the three robot indices is equivalent to the disjunction of the three instances `p 0 ∨ p 1 ∨ p 2`. The proof exhausts the index `i : Fin 3` into `0`, `1` and `2` in both directions. -/
theorem uabExists (p : Fin 3 → Prop) :
    (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- Occupancy test for a head triple: `uabOcc h x` is `true` exactly when `x` equals one of the three head nodes `h.1`, `h.2.1` or `h.2.2`. It is the Boolean, tuple-level form of membership in the set of heads. -/
def uabOcc (h : uabTriple Node) (x : Node) : Bool :=
  decide (h.1 = x) || (decide (h.2.1 = x) || decide (h.2.2 = x))

/-- The occupancy test `uabOcc h x` is `true` exactly when some robot index `i : Fin 3` has head `uabVec h i = x`. The proof goes through `uabExists` and the definition of `uabVec` on the three components of `h`. -/
theorem uabOcc_iff (h : uabTriple Node) (x : Node) :
    uabOcc h x = true ↔ ∃ i, uabVec h i = x := by
  rw [uabExists]
  simp [uabOcc, uabVec, Bool.or_eq_true]

/-- The view of robot `i`, under orientation `o`, in the tuple-encoded head configuration `h`. It reuses `aview o (uabVec h) i` except that the neighbourhood report `near d` says `.contracted` when the neighbouring node `uabVec h i + dirVec (o.toGlobal d)` is occupied according to `uabOcc h`, and `.empty` otherwise. The reservation components of a state are not part of this view. -/
def uabView (o : LocalOrientation) (h : uabTriple Node) (i : Fin 3) :=
  { aview o (uabVec h) i with
    near := fun d =>
      if uabOcc h (uabVec h i + dirVec (o.toGlobal d)) then .contracted else .empty }

/-- The uniform SILBOT program sees the same decision in the tuple-encoded view `uabView o h i` as in the function-level view `aview o (uabVec h) i`. The proof uses `program_congr` and matches the occupancy report of `uabView` against `SilbotUniformGeometry.isHead` of the `aview` neighbourhood, via `uabOcc_iff` and `isHead_aview`. -/
theorem uabProgram (o : LocalOrientation) (h : uabTriple Node) (i : Fin 3) :
    SilbotUniformGeometry.program (uabView o h i) =
      SilbotUniformGeometry.program (aview o (uabVec h) i) := by
  apply program_congr
  intro d
  have he :
      uabOcc h (uabVec h i + dirVec (o.toGlobal d)) =
        SilbotUniformGeometry.isHead ((aview o (uabVec h) i).near d) :=
    uabBoolEq ((uabOcc_iff h _).trans (isHead_aview o (uabVec h) i d).symm)
  cases hb : uabOcc h (uabVec h i + dirVec (o.toGlobal d)) <;>
    simpa [uabView, hb, SilbotUniformGeometry.isHead] using he

/-- One abstract step of robot `i` under orientation `o`, from the certificate state `s`, as a list of successor states. If `i` already holds a reservation `some x`, the step commits it: the head becomes `x` and the reservation is cleared to `none`. If `i` holds no reservation, the program is evaluated on `uabView o s.1 i`: an `expand d` reserves the neighbouring node `uabVec s.1 i + dirVec (o.toGlobal d)` and leaves the heads unchanged, while `stay` yields no successor. -/
def uabStepAt (o : LocalOrientation) (s : uabState) (i : Fin 3) : List uabState :=
  match uabVec s.2 i with
  | some x => [(uabReplace s.1 i x, uabReplace s.2 i none)]
  | none =>
    match SilbotUniformGeometry.program (uabView o s.1 i) with
    | .expand d =>
      [(s.1, uabReplace s.2 i (some (uabVec s.1 i + dirVec (o.toGlobal d))))]
    | .stay => []

/-- All one-step successors of the certificate state `s`, collecting `uabStepAt (o i) s i` for every robot index `i` in `(List.finRange 3)` with `List.flatMap`. The orientations are supplied per robot by `o`. -/
def uabSteps (o : Fin 3 → LocalOrientation) (s : uabState) : List uabState :=
  (List.finRange 3).flatMap fun i => uabStepAt (o i) s i

/-- Decoding the certificate successors agrees with the abstract successor relation: the list `(uabSteps o s).map uabDecode` is exactly `succs o (uabDecode s)`. The proof splits on whether `i` holds a reservation and uses `uabProgram` and `uabVec_replace` to match the commit and reserve updates with `succs`. -/
theorem uabSteps_eq (o : Fin 3 → LocalOrientation) (s : uabState) :
    (uabSteps o s).map uabDecode = succs o (uabDecode s) := by
  unfold uabSteps succs
  rw [List.map_flatMap]
  apply congrArg ((List.finRange 3).flatMap)
  funext i
  cases ht : uabVec s.2 i with
  | some x =>
    simp [uabStepAt, uabDecode, ht, uabVec_replace]
  | none =>
    simp only [uabStepAt, uabDecode, ht, uabProgram]
    cases SilbotUniformGeometry.program (aview (o i) (uabVec s.1) i) <;>
      simp [uabDecode, uabVec_replace]

/-- Adjacency test on the triangular lattice: `uabAdj p q` is `true` exactly when `q` is one of the six neighbours of `p`, namely `p + (1, 0)`, `p + (0, 1)`, `p + (-1, 1)`, `p + (-1, 0)`, `p + (0, -1)` or `p + (1, -1)`. It is the Boolean, offset-list form of `lattice.Adj`, as shown by `uabAdj_iff`. -/
def uabAdj (p q : Node) : Bool :=
  decide (q = p + (1, 0)) ||
  (decide (q = p + (0, 1)) ||
  (decide (q = p + (-1, 1)) ||
  (decide (q = p + (-1, 0)) ||
  (decide (q = p + (0, -1)) ||
   decide (q = p + (1, -1))))))

/-- Every element of `ZMod 6` is one of the six residues `0`, `1`, `2`, `3`, `4` or `5`. This finite case split enumerates the possible direction indices `d` used by `dirVec`, so that `uabAdj_iff` can match each disjunct of `uabAdj` with the corresponding direction. -/
theorem uabSix : ∀ d : ZMod 6, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
  decide

/-- The Boolean adjacency test `uabAdj p q` is `true` exactly when `q` is a neighbour of `p` in the triangular lattice, i.e. `lattice.Adj p q`. It expands `uabAdj` into its six offset checks and, in the reverse direction, uses `uabSix` to exhaust the direction index in `lattice.Adj`. -/
theorem uabAdj_iff (p q : Node) : uabAdj p q = true ↔ lattice.Adj p q := by
  change uabAdj p q = true ↔ ∃ d : ZMod 6, q = p + dirVec d
  simp only [uabAdj, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  · rintro ⟨d, h⟩
    rcases uabSix d with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- The certificate adjacency test `uabAdj p q` agrees as a Boolean with `adjB p q`, the Boolean form of `lattice.Adj` used by the abstract certificate checks. It combines `uabAdj_iff` with `adjB_iff` through `uabBoolEq`. -/
theorem uabAdj_eq (p q : Node) : uabAdj p q = adjB p q :=
  uabBoolEq ((uabAdj_iff p q).trans (adjB_iff p q).symm)

/-- Head-distinctness test for a head triple: `uabDistinct h` is `true` exactly when the three heads `uabVec h 0`, `uabVec h 1` and `uabVec h 2` are pairwise distinct. It checks, for every pair of robot indices `i` and `j`, the implication `i != j -> uabVec h i != uabVec h j`, using `uabAll` over `Fin 3`. -/
def uabDistinct (h : uabTriple Node) : Bool :=
  uabAll fun i => uabAll fun j => decide (i ≠ j → uabVec h i ≠ uabVec h j)

/-- The head-distinctness test `uabDistinct h` is `true` exactly when distinct robot indices have distinct heads: `forall i j, i != j -> uabVec h i != uabVec h j`. This unpacks the nested `uabAll` checks in `uabDistinct` via `uabAll_true`. -/
theorem uabDistinct_true (h : uabTriple Node) :
    uabDistinct h = true ↔ ∀ i j, i ≠ j → uabVec h i ≠ uabVec h j := by
  simp only [uabDistinct, uabAll_true, decide_eq_true_eq]

/-- Reservation-target test for robot `i` in certificate state `s`. If robot `i` holds no reservation (`uabVec s.2 i = none`), the test is `true`. If it holds a reservation `some x`, the test requires that `x` is adjacent to the robot's current head `uabVec s.1 i` (via `uabAdj`), that `x` differs from every robot's head, and that no other robot `j != i` holds the same reservation `some x`. -/
def uabTargetOK (s : uabState) (i : Fin 3) : Bool :=
  match uabVec s.2 i with
  | none => true
  | some x =>
    uabAdj (uabVec s.1 i) x &&
      uabAll (fun j => decide (uabVec s.1 j ≠ x)) &&
      uabAll (fun j => decide (j ≠ i → uabVec s.2 j ≠ some x))

/-- The tuple-level reservation-target test `uabTargetOK s i` agrees as a Boolean with the `uabVec`-level form using `adjB` and universal quantifiers over `Fin 3` for the head- and reservation-exclusion conditions. The `none` case is definitional; in the `some x` case, `uabAll_true`, `decide_eq_true_eq` and `uabAdj_eq` turn the `uabAll` checks into the stated `decide (forall ...)` form. -/
theorem uabTargetOK_eq (s : uabState) (i : Fin 3) :
    uabTargetOK s i =
      (match uabVec s.2 i with
      | none => true
      | some x =>
        adjB (uabVec s.1 i) x && decide (∀ j : Fin 3, uabVec s.1 j ≠ x) &&
          decide (∀ j : Fin 3, j ≠ i → uabVec s.2 j ≠ some x)) := by
  unfold uabTargetOK
  cases uabVec s.2 i with
  | none => rfl
  | some x =>
    apply uabBoolEq
    simp only [Bool.and_eq_true, uabAll_true, decide_eq_true_eq, uabAdj_eq]

/-- Goodness test for a certificate state `s`: `uabGood s` is `true` exactly when the heads `s.1` are pairwise distinct (`uabDistinct s.1`) and the reservation target of every robot `i` is acceptable (`uabTargetOK s i`, checked for all `i : Fin 3` via `uabAll`). -/
def uabGood (s : uabState) : Bool :=
  uabDistinct s.1 && uabAll (uabTargetOK s)

/-- The tuple-level goodness test `uabGood s` agrees with `goodB (uabDecode s)`, the Boolean goodness predicate on the decoded abstract state. It rewrites the distinctness part via `uabDistinct_true` and the per-robot target checks via `uabAll_list` and `uabTargetOK_eq`. -/
theorem uabGood_eq (s : uabState) : uabGood s = goodB (uabDecode s) := by
  have hd : uabDistinct s.1 =
      decide (∀ i j : Fin 3, i ≠ j → uabVec s.1 i ≠ uabVec s.1 j) := by
    apply uabBoolEq
    simp only [uabDistinct_true, decide_eq_true_eq]
  unfold uabGood goodB
  refine congrArg₂ (· && ·) hd ?_
  rw [uabAll_list]
  apply congrArg ((List.finRange 3).all)
  funext i
  exact uabTargetOK_eq s i

/-- Settledness test for a certificate state `s`: `uabSettled s` is `true` exactly when every robot holds no reservation (`uabVec s.2 i = none` for all `i : Fin 3`) and no pair of robots is adjacent, i.e. `uabAdj (uabVec s.1 i) (uabVec s.1 j)` is `false` for all `i` and `j`. The second condition is checked with nested `uabAll` over `Fin 3`. -/
def uabSettled (s : uabState) : Bool :=
  uabAll (fun i => decide (uabVec s.2 i = none)) &&
    uabAll (fun i => uabAll fun j => decide (uabAdj (uabVec s.1 i) (uabVec s.1 j) = false))

/-- The tuple-level settledness test `uabSettled s` agrees with `settledB (uabDecode s)`, the Boolean settledness predicate on the decoded abstract state. It unpacks the `uabAll` checks via `uabAll_true` and rewrites the adjacency tests via `uabAdj_eq`. -/
theorem uabSettled_eq (s : uabState) : uabSettled s = settledB (uabDecode s) := by
  change uabSettled s =
    (decide (∀ i : Fin 3, uabVec s.2 i = none) &&
      decide (∀ i j : Fin 3, adjB (uabVec s.1 i) (uabVec s.1 j) = false))
  apply uabBoolEq
  simp only [uabSettled, Bool.and_eq_true, uabAll_true, decide_eq_true_eq, uabAdj_eq]

/-- Duplicate-suppressing cons for lists of certificate states: `uabPush ss s` returns `ss` unchanged if `s` already belongs to `ss`, and prepends `s` to `ss` otherwise. It is used as the folding step in `uabLayers` and in the proof of `uabFold_mem` to collect successor states of a layer without duplicates. -/
def uabPush (ss : List uabState) (s : uabState) : List uabState :=
  if s ∈ ss then ss else s :: ss

/-- Membership in the duplicate-suppressing push `uabPush ss s` is exactly membership in the old list or equality with the pushed state: `t ∈ uabPush ss s ↔ t = s ∨ t ∈ ss`. In the branch where `s ∈ ss` the push returns `ss` unchanged, so the equivalence reduces to `t ∈ ss`; otherwise it returns `s :: ss`, giving the cons characterisation. Used by `uabFold_mem` to track elements through the fold. -/
theorem uabPush_mem (ss : List uabState) (s t : uabState) :
    t ∈ uabPush ss s ↔ t = s ∨ t ∈ ss := by
  unfold uabPush
  split
  · rename_i hs
    constructor
    · exact Or.inr
    · rintro (rfl | ht)
      · exact hs
      · exact ht
  · exact List.mem_cons

/-- Folding `uabPush` over `ss` starting from `acc` preserves membership of any state that started in either list: if `t ∈ ss ∨ t ∈ acc` then `t ∈ ss.foldl uabPush acc`. Proved by induction on `ss`, generalising `acc`; each step pushes the head of `ss` onto the accumulator and appeals to `uabPush_mem` to keep `t` in the enlarged accumulator. This is what makes the successor collection in `uabLayers` lose no state. -/
theorem uabFold_mem (t : uabState) (ss acc : List uabState)
    (ht : t ∈ ss ∨ t ∈ acc) : t ∈ ss.foldl uabPush acc := by
  induction ss generalizing acc with
  | nil => simpa using ht
  | cons s ss ih =>
    change t ∈ ss.foldl uabPush (uabPush acc s)
    apply ih
    rcases ht with ht | ht
    · rcases List.mem_cons.1 ht with he | hm
      · exact Or.inr ((uabPush_mem acc s t).2 (Or.inl he))
      · exact Or.inl hm
    · exact Or.inr ((uabPush_mem acc s t).2 (Or.inr ht))

/-- Per-state certificate check for one layer: `uabNodeOK o s` is `true` when `s` is good (`uabGood s`: distinct heads and every reservation target acceptable) and, if `s` has no successors under `uabSteps o`, when `s` is settled (`uabSettled s`: no reservations and no adjacent pair of heads). States with successors need no settledness check at this layer, since the recursion in `uabLayers` checks the successors next. -/
def uabNodeOK (o : Fin 3 → LocalOrientation) (s : uabState) : Bool :=
  uabGood s && (if (uabSteps o s).isEmpty then uabSettled s else true)

/-- Layered certificate check with fuel `n` over a list `ss` of certificate states for orientations `o`. At fuel `0` it requires `ss` to be empty. At fuel `n + 1` it requires every state in `ss` to pass `uabNodeOK o`, and then recursively checks the deduplicated successor list `((ss.flatMap (uabSteps o)).foldl uabPush [])` with fuel `n`. Passing at fuel `n` therefore certifies `n` layers of good, settled-at-dead-ends states, closing only when no states remain. -/
def uabLayers (o : Fin 3 → LocalOrientation) : ℕ → List uabState → Bool
  | 0, ss => ss.isEmpty
  | n + 1, ss =>
      ss.all (uabNodeOK o) &&
        uabLayers o n ((ss.flatMap (uabSteps o)).foldl uabPush [])

/-- Soundness of the layered certificate: if `uabLayers o n ss = true` then every state `s ∈ ss` satisfies `explore o n (uabDecode s) = true`, i.e. the decoded abstract state survives `n` layers of the `explore` check. Proved by induction on `n`: the base case uses emptiness of `ss`; the step case extracts `uabNodeOK` for `s` (giving goodness via `uabGood_eq` and, when `uabSteps o s` is empty, settledness via `uabSettled_eq`), and for successors uses `uabSteps_eq` and `uabFold_mem` to place each successor in the recursively certified successor list. -/
theorem uabLayers_sound (o : Fin 3 → LocalOrientation) (n : ℕ) :
    ∀ ss, uabLayers o n ss = true → ∀ s ∈ ss, explore o n (uabDecode s) = true := by
  induction n with
  | zero =>
    intro ss h s hs
    cases ss with
    | nil => simp at hs
    | cons a l => simp [uabLayers] at h
  | succ n ih =>
    intro ss h s hs
    rw [uabLayers, Bool.and_eq_true] at h
    have hv := List.all_eq_true.1 h.1 s hs
    rw [uabNodeOK, Bool.and_eq_true] at hv
    rw [explore, ← uabGood_eq s, ← uabSteps_eq o s, hv.1]
    cases he : uabSteps o s with
    | nil =>
      change settledB (uabDecode s) = true
      simpa [he, uabSettled_eq] using hv.2
    | cons a l =>
      change ((a :: l).map uabDecode).all (explore o n) = true
      apply List.all_eq_true.2
      intro t ht
      have ht' : t ∈ (uabSteps o s).map uabDecode := by
        simpa only [he] using ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht'
      have hm : u ∈ ss.flatMap (uabSteps o) := List.mem_flatMap.2 ⟨s, hs, hu⟩
      exact ih _ h.2 u (uabFold_mem _ _ _ (Or.inl hm))

/-- The list of all six direction indices `d : ZMod 6` used to enumerate the neighbours of a node, namely `[0, 1, 2, 3, 4, 5]`. It is used by `uabNearTwo` to range over the possible intermediate nodes at distance one from `p`. -/
def uabPorts : List (ZMod 6) := [0, 1, 2, 3, 4, 5]

/-- Every direction index `d : ZMod 6` occurs in `uabPorts`, so the list in `uabPorts` exhausts all six possible directions. Proved by `decide` over the finite type `ZMod 6`. -/
theorem uabPort_mem : ∀ d : ZMod 6, d ∈ uabPorts := by decide

/-- Distance-at-most-two test: `uabNearTwo p q` is `true` when `q` is adjacent to `p` (`uabAdj p q`) or when `q` is adjacent to some neighbour of `p`, i.e. `uabAdj (p + dirVec d) q` holds for some direction index `d` in `uabPorts`. Thus `q` is within distance two of `p` in the triangular lattice, with the intermediate node ranging over the six neighbours of `p`. -/
def uabNearTwo (p q : Node) : Bool :=
  uabAdj p q || uabPorts.any (fun d => uabAdj (p + dirVec d) q)

/-- Soundness of the distance-at-most-two test: if `p` and `q` are adjacent in the lattice, or there is an intermediate node `z` adjacent to both `p` and `z` adjacent to `q` (distance at most two), then `uabNearTwo p q = true`. The adjacent case uses `uabAdj_iff`; the two-step case writes the first step as `z = p + dirVec d` and uses `uabPort_mem` to exhibit `d` in `uabPorts`. -/
theorem uabNearTwo_true (p q : Node)
    (h : lattice.Adj p q ∨ ∃ z, lattice.Adj p z ∧ lattice.Adj z q) :
    uabNearTwo p q = true := by
  rw [uabNearTwo, Bool.or_eq_true]
  rcases h with h | ⟨z, ⟨d, rfl⟩, hz⟩
  · exact Or.inl ((uabAdj_iff p q).2 h)
  · exact Or.inr (List.any_eq_true.2 ⟨d, uabPort_mem d, (uabAdj_iff _ _).2 hz⟩)

/-- Boolean test for one interacting triple `(p, q, r)`: `uabPair p q r` is `true` when `p` and `q` are adjacent in either orientation (`uabAdj p q || uabAdj q p`) and the third node `r` is within distance two of one of them (`uabNearTwo r p || uabNearTwo r q`). It is the per-permutation test disjoined over the three permutations in `uabStarts`. -/
def uabPair (p q r : Node) : Bool :=
  (uabAdj p q || uabAdj q p) && (uabNearTwo r p || uabNearTwo r q)

/-- Start-configuration test for a head triple `h`: `uabStarts h` requires the three heads to be pairwise distinct (`uabDistinct h`) and at least one of the three permutations of the triple to satisfy `uabPair`, namely `(h.1, h.2.1, h.2.2)`, `(h.1, h.2.2, h.2.1)` or `(h.2.1, h.2.2, h.1)`. The first two components of each `uabPair` play the adjacent pair and the third plays the node within distance two, so the test detects an adjacent pair together with a third node near it. -/
def uabStarts (h : uabTriple Node) : Bool :=
  uabDistinct h &&
    (uabPair h.1 h.2.1 h.2.2 || (uabPair h.1 h.2.2 h.2.1 || uabPair h.2.1 h.2.2 h.1))

/-- Enumeration of ordered triples of distinct robot indices: if `i ≠ j`, `k ≠ i` and `k ≠ j`, then `(i, j, k)` is one of the six permutations of `(0, 1, 2)`, namely `(0,1,2)`, `(1,0,2)`, `(0,2,1)`, `(2,0,1)`, `(1,2,0)` or `(2,1,0)`. Proved by `decide` over the finite type `Fin 3`. Used by `uabStarts_true` to reduce the `Interacting` witness to the three permutations checked by `uabStarts`. -/
theorem uabTriples :
    ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j →
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 0 ∧ k = 2) ∨
      (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 0 ∧ k = 1) ∨
      (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
  decide

/-- If `hs : Start (uabVec h)` and `hi : Interacting (uabVec h)`, then the Boolean start test `uabStarts h` is `true`. The hypothesis `hs` supplies pairwise distinctness of the heads, and `hi` supplies distinct indices `i` and `j` with `lattice.Adj (uabVec h i) (uabVec h j)`; the proof takes the remaining index `k`, applies `hs` to place the third head within distance two of `i` or `j`, converts adjacency and distance with `uabAdj_iff` and `uabNearTwo_true`, and reduces the six possible triples `(i, j, k)` with `uabTriples` to the permutations checked by `uabStarts`. -/
theorem uabStarts_true (h : uabTriple Node) (hs : Start (uabVec h))
    (hi : Interacting (uabVec h)) : uabStarts h = true := by
  obtain ⟨i, j, hij, hadj⟩ := hi
  obtain ⟨k, hki, hkj⟩ := third_exists i j hij
  obtain ⟨x, hx, hn⟩ := hs.2 i j k hij hki hkj hadj
  have hn' : uabNearTwo (uabVec h k) (uabVec h i) = true ∨
      uabNearTwo (uabVec h k) (uabVec h j) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl (uabNearTwo_true _ _ hn)
    · exact Or.inr (uabNearTwo_true _ _ hn)
  have ha := (uabAdj_iff _ _).2 hadj
  simp only [uabStarts, Bool.and_eq_true, uabDistinct_true]
  refine ⟨hs.1, ?_⟩
  simp only [uabPair, Bool.or_eq_true, Bool.and_eq_true]
  rcases uabTriples i j k hij hki hkj with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨Or.inl ha, hn'⟩
  · exact Or.inl ⟨Or.inr ha, hn'.elim Or.inr Or.inl⟩
  · exact Or.inr (Or.inl ⟨Or.inl ha, hn'⟩)
  · exact Or.inr (Or.inl ⟨Or.inr ha, hn'.elim Or.inr Or.inl⟩)
  · exact Or.inr (Or.inr ⟨Or.inl ha, hn'⟩)
  · exact Or.inr (Or.inr ⟨Or.inr ha, hn'.elim Or.inr Or.inl⟩)

/-- The per-robot orientations for one of the two frame cases, as a function `Fin 3 → LocalOrientation`. Robots `0` and `1` both get `⟨0, false⟩`; robot `2` gets `⟨1, true⟩` when `ad` is `true` and `⟨0, true⟩` when `ad` is `false`, so `uabFrames true` is the `AD` frame and `uabFrames false` is the `AB` frame used by `graphOK_AD` and `graphOK_AB`. -/
def uabFrames (ad : Bool) : Fin 3 → LocalOrientation :=
  ![⟨0, false⟩, ⟨0, false⟩, if ad then ⟨1, true⟩ else ⟨0, true⟩]

/-- The row check for frame flag `ad`, column coordinate `x : ℤ` and row index `y : Fin 7`. For every third head `q ∈ box`, it forms the head triple `h = (0, (x, (y.val : ℤ) - 3), q)` with the first head normalised to `0` and the second head at height `(y.val : ℤ) - 3`; if `uabStarts h` holds, it requires the 16-layer certificate `uabLayers (uabFrames ad) 16 [(h, (none, none, none))]` for the initial state with no reservations, and otherwise it is vacuously `true`. The conjunction over all `q ∈ box` is `box.all`. -/
def uabRow (ad : Bool) (x : ℤ) (y : Fin 7) : Bool :=
  box.all fun q =>
    let h : uabTriple Node := (0, (x, (y.val : ℤ) - 3), q)
    if uabStarts h then uabLayers (uabFrames ad) 16 [(h, (none, none, none))]
    else true

/-- For every row index `y : Fin 7`, the `AB` row `uabRow false (-3) y` (frame flag `ad = false`, column `x = -3`) is `true`: every head triple in that row either fails `uabStarts` or passes the 16-layer certificate. Proved by exhausting `y` with `fin_cases` and deciding each case. -/
theorem uabABNegThree (y : Fin 7) : uabRow false (-3) y = true := by
  fin_cases y <;> decide +kernel

/-- For every row index `y : Fin 7`, the `AB` row `uabRow false (-2) y` (frame flag `ad = false`, column `x = -2`) is `true`: every head triple in that row either fails `uabStarts` or passes the 16-layer certificate. Proved by exhausting `y` with `fin_cases` and deciding each case. -/
theorem uabABNegTwo (y : Fin 7) : uabRow false (-2) y = true := by
  fin_cases y <;> decide +kernel

/-- For every row index `y : Fin 7`, the `AB` row `uabRow false (-1) y` (frame flag `ad = false`, column `x = -1`) is `true`: every head triple in that row either fails `uabStarts` or passes the 16-layer certificate. Proved by exhausting `y` with `fin_cases` and deciding each case. -/
theorem uabABNegOne (y : Fin 7) : uabRow false (-1) y = true := by
  fin_cases y <;> decide +kernel

/-- For every row index `y : Fin 7`, the `AB` row `uabRow false 0 y` (frame flag `ad = false`, column `x = 0`) is `true`: every head triple in that row either fails `uabStarts` or passes the 16-layer certificate. Proved by exhausting `y` with `fin_cases` and deciding each case. -/
theorem uabABZero (y : Fin 7) : uabRow false 0 y = true := by
  fin_cases y <;> decide +kernel

/-- For every row index `y : Fin 7`, the `AB` row `uabRow false 1 y` (frame flag `ad = false`, column `x = 1`) is `true`: every head triple in that row either fails `uabStarts` or passes the 16-layer certificate. Proved by exhausting `y` with `fin_cases` and deciding each case. -/
theorem uabABOne (y : Fin 7) : uabRow false 1 y = true := by
  fin_cases y <;> decide +kernel

/-- For every row index `y : Fin 7`, the `AB` row `uabRow false 2 y` (frame flag `ad = false`, column `x = 2`) is `true`: every head triple in that row either fails `uabStarts` or passes the 16-layer certificate. Proved by exhausting `y` with `fin_cases` and deciding each case. -/
theorem uabABTwo (y : Fin 7) : uabRow false 2 y = true := by
  fin_cases y <;> decide +kernel

/-- For every row index `y : Fin 7`, the `AB` row `uabRow false 3 y` (frame flag `ad = false`, column `x = 3`) is `true`: every head triple in that row either fails `uabStarts` or passes the 16-layer certificate. Proved by exhausting `y` with `fin_cases` and deciding each case. -/
theorem uabABThree (y : Fin 7) : uabRow false 3 y = true := by
  fin_cases y <;> decide +kernel

theorem uabADNegThree (y : Fin 7) : uabRow true (-3) y = true := by
  fin_cases y <;> decide +kernel

theorem uabADNegTwo (y : Fin 7) : uabRow true (-2) y = true := by
  fin_cases y <;> decide +kernel

theorem uabADNegOne (y : Fin 7) : uabRow true (-1) y = true := by
  fin_cases y <;> decide +kernel

theorem uabADZero (y : Fin 7) : uabRow true 0 y = true := by
  fin_cases y <;> decide +kernel

theorem uabADOne (y : Fin 7) : uabRow true 1 y = true := by
  fin_cases y <;> decide +kernel

theorem uabADTwo (y : Fin 7) : uabRow true 2 y = true := by
  fin_cases y <;> decide +kernel

theorem uabADThree (y : Fin 7) : uabRow true 3 y = true := by
  fin_cases y <;> decide +kernel

theorem uabRows (ad : Bool) (x y : Fin 7) :
    uabRow ad ((x.val : ℤ) - 3) y = true := by
  cases ad <;> fin_cases x
  · exact uabABNegThree y
  · exact uabABNegTwo y
  · exact uabABNegOne y
  · exact uabABZero y
  · exact uabABOne y
  · exact uabABTwo y
  · exact uabABThree y
  · exact uabADNegThree y
  · exact uabADNegTwo y
  · exact uabADNegOne y
  · exact uabADZero y
  · exact uabADOne y
  · exact uabADTwo y
  · exact uabADThree y

theorem uabBoxIndex {p : Node} (hp : p ∈ box) :
    ∃ x y : Fin 7, (((x.val : ℤ) - 3, (y.val : ℤ) - 3) : Node) = p := by
  simp [box] at hp
  obtain ⟨x, hx, y, hy, hxy⟩ := hp
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩

theorem uabGraph (ad : Bool) (h0 : Fin 3 → Node) (h00 : h0 0 = 0)
    (hs : Start h0) (hi : Interacting h0) : GraphOK (uabFrames ad) h0 := by
  have hm := start_mem h0 h00 hs hi
  simp only [startPairs, List.mem_filter, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨⟨p, hp, q, hq, hpq⟩, _⟩ := hm
  have hpe : p = h0 1 := congrArg Prod.fst hpq
  have hqe : q = h0 2 := congrArg Prod.snd hpq
  have hp' : h0 1 ∈ box := hpe ▸ hp
  have hq' : h0 2 ∈ box := hqe ▸ hq
  obtain ⟨i, j, he⟩ := uabBoxIndex hp'
  have hr := uabRows ad i j
  unfold uabRow at hr
  rw [he] at hr
  have hc := List.all_eq_true.1 hr (h0 2) hq'
  let s : uabState := ((0, h0 1, h0 2), (none, none, none))
  have hh : uabVec s.1 = h0 := by
    funext k
    fin_cases k
    · exact h00.symm
    · rfl
    · rfl
  have ht : uabVec s.2 = fun _ => none := by
    funext k
    fin_cases k <;> rfl
  have hs' : uabStarts s.1 = true := by
    apply uabStarts_true
    · rwa [hh]
    · rwa [hh]
  change (if uabStarts s.1 then uabLayers (uabFrames ad) 16 [s] else true) = true at hc
  simp only [hs', ↓reduceIte] at hc
  have hf := uabLayers_sound (uabFrames ad) 16 [s] hc s (by simp)
  apply graphOK_of_explore (uabFrames ad) h0 16
  simpa only [uabDecode, hh, ht] using hf

theorem graphOK_AB (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node)
    (ho0 : o 0 = ⟨0, false⟩) (ho1 : o 1 = ⟨0, false⟩) (ho2 : o 2 = ⟨0, true⟩) (h00 : h0 0 = 0)
    (hs : Start h0) (hi : Interacting h0) : GraphOK o h0 := by
  have he : uabFrames false = o := by
    funext i
    fin_cases i
    · exact ho0.symm
    · exact ho1.symm
    · exact ho2.symm
  rw [← he]
  exact uabGraph false h0 h00 hs hi

theorem graphOK_AD (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node)
    (ho0 : o 0 = ⟨0, false⟩) (ho1 : o 1 = ⟨0, false⟩) (ho2 : o 2 = ⟨1, true⟩) (h00 : h0 0 = 0)
    (hs : Start h0) (hi : Interacting h0) : GraphOK o h0 := by
  have he : uabFrames true = o := by
    funext i
    fin_cases i
    · exact ho0.symm
    · exact ho1.symm
    · exact ho2.symm
  rw [← he]
  exact uabGraph true h0 h00 hs hi

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
