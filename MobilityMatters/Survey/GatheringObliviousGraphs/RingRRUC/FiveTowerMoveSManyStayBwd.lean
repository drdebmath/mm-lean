module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case ManyStayBwd

Piece of hub task 1402 (`RingRRUC.fiveTower_moveS`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Views (frame `z`,
node `p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots), `V3 = {0,2,3}` (robot on `3`).
Here `V3` moves (the adversary picks the side) and a pair robot can be made to stay (`hS`).

Case: two or more robots on `3`; `F1` stays, `F2` moves backward (toward the hole).
After the first robot on `3` moves (to `4`, say), the occupied nodes are three consecutive nodes
`4, 0, 1` (one robot on `3`: centre view `S = {-1,0,1}` on `0`, end views `E = {0,1,2}` /
`E' = {0,-1,-2}` on `4` and `1`) or four nodes with hole `2` (two or more on `3`: every robot
sees the hole behind it at distance one, `F1`, or two, `F2`, in a suitable frame).
WARNING: the sibling from-start theorems (`threeConsecutive_never`, `fiveFour_never`) cannot be
chained after a prefix, because the round-robin order is fixed from round 0: build the
adversary directly (closed-form positions plus an invariant, as in `RingRRUC/FullTower.lean`,
`RingRRUC/FiveTowerToggle.lean`), or prove a continuation lemma here.  Helpers proved in
`RingRRUC/FiveTowerMoveS.lean` (`mvs_view`, `mvs_stay_of`, `mvsSched_allows`, `mvs_oneMove`,
`mvs_to4`) show the pattern; copy what you need (do not import that file: it imports this one).

The invariant is either four occupied nodes or a pair and an isolated tower. On four occupied
nodes the endpoints stay and an inner robot moves to its nearer endpoint. If it vacates its
old node, its destination is the new isolated tower. Thus an orientation preserving the
invariant exists for every activation, including under the fixed order by robot index.

| Source | Lean name | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3, p. 5 (this case) | `fiveTowerMoveS_manyStayBwd` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Node `p` of the 5-ring is occupied in the configuration `c`: some robot `i` has `c i = p`. -/
def msbOccupied {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) : Prop :=
  ∃ i, c i = p

/-- The occupied nodes, recorded as offsets from `x`. -/
def msbShape {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) (sites : Finset (ZMod 5)) :
    Prop :=
  ∀ v : ZMod 5, msbOccupied c (x + v) ↔ v ∈ sites

/-- Offsets `{0, 2, 3}` from the isolated node `x`: the occupied nodes of a pair and an isolated tower (the tower is at offset `0`). -/
def msbSplitSites : Finset (ZMod 5) := {0, 2, 3}

/-- Offsets `{0, 1, 2, 3}` from `x`: four consecutive occupied nodes, with the hole at offset `4`. -/
def msbFourSites : Finset (ZMod 5) := {0, 1, 2, 3}

/-- Either the isolated node has a tower, or four consecutive nodes are occupied. -/
def msbInvariant {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  (∃ x, msbShape c x msbSplitSites ∧ (∃ i j, i ≠ j ∧ c i = x ∧ c j = x)) ∨
    (∃ x, msbShape c x msbFourSites)

/-- The view `V1 = {0, 1, 3}` as a 0/1 count function of the frame coordinate `z`: it is `1` exactly when `z = 0 ∨ z = 1 ∨ z = 3`, else `0`. -/
def msbV1 (z : ZMod 5) : ℕ := if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0

/-- The view `V2 = {0, 2, 4}` of a pair robot: `1` exactly when `z = 0 ∨ z = 2 ∨ z = 4`, else `0`. -/
def msbV2 (z : ZMod 5) : ℕ := if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0

/-- The view `V3 = {0, 2, 3}` of the robot on `3`: `1` exactly when `z = 0 ∨ z = 2 ∨ z = 3`, else `0`. -/
def msbV3 (z : ZMod 5) : ℕ := if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0

/-- The view of a robot that sees the single hole at frame coordinate `d`: `0` at `z = d`, `1` elsewhere. `msbHole (-1)` is `F1` and `msbHole (-2)` is `F2`. -/
def msbHole (d z : ZMod 5) : ℕ := if z = d then 0 else 1

/-- Destination of robot `i` under frame orientation `o` when the occupied nodes of `c` are `x + sites` (hypothesis `hshape`), `c i = x + a` (`hi`) and the view computed from `sites` at offset `a` equals `V` (`hV`). Conclusion: `dest .none alg c o i = x + a + sign o * (alg.move 5 V).delta`, i.e. the robot moves by the delta of `alg.move 5 V`. -/
private theorem msbDest {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x a : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin alg.robots} (hshape : msbShape c x sites)
    (hi : c i = x + a) (o : Bool) {V : ZMod 5 → ℕ}
    (hV : ∀ z, (if a + sign o * z ∈ sites then 1 else 0 : ℕ) = V z) :
    dest .none alg c o i = x + a + sign o * (alg.move 5 V).delta := by
  classical
  have hv : view .none c (c i) o = V := by
    funext z
    rw [← hV z]
    simp only [view, cap, hi, add_assoc]
    split_ifs with h
    · obtain ⟨j, hj⟩ := (hshape _).2 h
      have hpos : 0 < count c (x + (a + sign o * z)) :=
        Finset.card_pos.mpr ⟨j, by simp [hj]⟩
      exact Nat.min_eq_right hpos
    · have hzero : count c (x + (a + sign o * z)) = 0 := by
        simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
          true_implies]
        intro j hj
        exact h ((hshape _).1 ⟨j, hj⟩)
      simp [hzero]
  unfold dest
  rw [hv, hi]

/-- A node is occupied after a move if the arriving robot or an unchanged robot is there. -/
private theorem msbUpdateOccupied {k : ℕ} (c : Fin k → ZMod 5) (i : Fin k) (p q : ZMod 5) :
    msbOccupied (Function.update c i p) q ↔ q = p ∨ ∃ j, j ≠ i ∧ c j = q := by
  classical
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · subst j
      exact Or.inl (by simpa using hj.symm)
    · exact Or.inr ⟨j, h, by simpa [Function.update_of_ne h] using hj⟩
  · rintro (rfl | ⟨j, hj, hq⟩)
    · exact ⟨i, by simp⟩
    · exact ⟨j, by simpa [Function.update_of_ne hj] using hq⟩

/-- Occupied nodes after robot `i`, standing on `x + a` (`hi`) in a configuration of shape `sites` about `x` (`hshape`), moves to `x + b`. Conclusion: offset `v` is occupied afterwards iff `v = b`, or `v ∈ sites` with `v ≠ a`, or `v = a` and another robot `j ≠ i` remains on `x + a`. -/
private theorem msbUpdateShape {k : ℕ} {c : Fin k → ZMod 5} {x a b : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin k} (hshape : msbShape c x sites)
    (hi : c i = x + a) (v : ZMod 5) :
    msbOccupied (Function.update c i (x + b)) (x + v) ↔
      v = b ∨ (v ∈ sites ∧ v ≠ a) ∨ (v = a ∧ ∃ j, j ≠ i ∧ c j = x + a) := by
  rw [msbUpdateOccupied, add_right_inj]
  by_cases hv : v = a
  · subst v
    simp
  · have hremain : (∃ j, j ≠ i ∧ c j = x + v) ↔ v ∈ sites := by
      rw [← hshape v]
      constructor
      · rintro ⟨j, -, hj⟩
        exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_, hj⟩
        rintro rfl
        exact hv (add_left_cancel (hj.symm.trans hi))
    simp [hv, hremain]

/-- If another robot `j ≠ i` stays on `x + a` (`hkeep`), the move of `i` from `x + a` to `x + b` yields the shape `insert b sites` about `x` (hypotheses `hshape`, `hi` as in `msbUpdateShape`). -/
private theorem msbUpdateKeep {k : ℕ} {c : Fin k → ZMod 5} {x a b : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin k} (hshape : msbShape c x sites)
    (hi : c i = x + a) (hkeep : ∃ j, j ≠ i ∧ c j = x + a) :
    msbShape (Function.update c i (x + b)) x (insert b sites) := by
  intro v
  rw [msbUpdateShape hshape hi]
  by_cases hv : v = a
  · subst v
    have ha := (hshape a).1 ⟨i, hi⟩
    simp [hkeep, ha]
  · simp [hv]

/-- If the view `V` at offset `a` (`hV`) makes the algorithm stay (`hst : alg.move 5 V = .stay`), then robot `i` does not change the configuration: `Function.update c i (dest .none alg c o i) = c` (with `hshape` and `hi` as in `msbDest`). -/
private theorem msbStay {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x a : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin alg.robots} (hshape : msbShape c x sites)
    (hi : c i = x + a) (o : Bool) {V : ZMod 5 → ℕ}
    (hV : ∀ z, (if a + sign o * z ∈ sites then 1 else 0 : ℕ) = V z)
    (hst : alg.move 5 V = .stay) :
    Function.update c i (dest .none alg c o i) = c := by
  rw [msbDest hshape hi o hV, hst, Move.delta, mul_zero, add_zero, ← hi]
  exact Function.update_eq_self i c

/-- Either the four nodes remain occupied, or the moving robot creates an isolated tower. -/
private theorem msbFourMove {k : ℕ} {c : Fin k → ZMod 5} {x a b : ZMod 5} {i : Fin k}
    (hshape : msbShape c x msbFourSites) (hi : c i = x + a)
    (hb : b ∈ msbFourSites) (hab : a ≠ b)
    (hnew : ∀ v : ZMod 5, (v = b ∨ v ∈ msbFourSites ∧ v ≠ a) ↔ v - b ∈ msbSplitSites) :
    msbInvariant (Function.update c i (x + b)) := by
  classical
  by_cases hkeep : ∃ j, j ≠ i ∧ c j = x + a
  · exact Or.inr ⟨x, by simpa [Finset.insert_eq_of_mem hb] using
      (msbUpdateKeep (b := b) hshape hi hkeep)⟩
  · apply Or.inl
    refine ⟨x + b, ?_, ?_⟩
    · intro v
      rw [add_assoc, msbUpdateShape hshape hi]
      simpa [hkeep] using hnew (b + v)
    · obtain ⟨j, hj⟩ := (hshape b).2 hb
      have hjne : j ≠ i := by
        rintro rfl
        exact hab (add_left_cancel (hi.symm.trans hj))
      exact ⟨i, j, hjne.symm, by simp, by simpa [Function.update_of_ne hjne] using hj⟩

/-- One activation from a pair and an isolated tower. Hypotheses: `hshape` (shape `msbSplitSites` about `x`), `htower` (two distinct robots on `x`), `h3` (`alg.move 5 msbV3 ≠ .stay`) and `hS` (a pair robot stays: `msbV1` or `msbV2` gives `.stay`). Conclusion: for every robot `i` there is an orientation `o` after which `msbInvariant` holds for `Function.update c i (dest .none alg c o i)`. -/
private theorem msbSplitStep {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x : ZMod 5}
    (hshape : msbShape c x msbSplitSites) (htower : ∃ i j, i ≠ j ∧ c i = x ∧ c j = x)
    (h3 : alg.move 5 msbV3 ≠ .stay)
    (hS : alg.move 5 msbV1 = .stay ∨ alg.move 5 msbV2 = .stay) (i : Fin alg.robots) :
    ∃ o, msbInvariant (Function.update c i (dest .none alg c o i)) := by
  let a := c i - x
  have hi : c i = x + a := by dsimp [a]; abel
  have ha : a = 0 ∨ a = 2 ∨ a = 3 := by
    simpa [msbSplitSites] using (hshape a).1 ⟨i, hi⟩
  rcases ha with ha | ha
  · rw [ha] at hi
    have hex : ∃ j, j ≠ i ∧ c j = x + 0 := by
      obtain ⟨r, s, hrs, hr, hst⟩ := htower
      by_cases h : r = i
      · exact ⟨s, fun hsi => hrs (h.trans hsi.symm), by simpa using hst⟩
      · exact ⟨r, h, by simpa using hr⟩
    have hfour : msbInvariant (Function.update c i (x + 1)) :=
      Or.inr ⟨x, by
        have heq : insert (1 : ZMod 5) msbSplitSites = msbFourSites := by decide
        rw [← heq]
        exact msbUpdateKeep hshape hi hex⟩
    have hview : ∀ (o : Bool) (z : ZMod 5),
        (if (0 : ZMod 5) + sign o * z ∈ msbSplitSites then 1 else 0 : ℕ) = msbV3 z := by
      decide
    cases hmove : alg.move 5 msbV3 with
    | stay => exact absurd hmove h3
    | fwd =>
      refine ⟨true, ?_⟩
      simpa [msbDest hshape hi true (hview true), hmove, Move.delta, sign] using hfour
    | bwd =>
      refine ⟨false, ?_⟩
      simpa [msbDest hshape hi false (hview false), hmove, Move.delta, sign] using hfour
  · rcases hS with hS | hS
    · have hview : ∀ a : ZMod 5, a = 2 ∨ a = 3 → ∃ o : Bool, ∀ z : ZMod 5,
          (if a + sign o * z ∈ msbSplitSites then 1 else 0 : ℕ) = msbV1 z := by decide
      obtain ⟨o, ho⟩ := hview a ha
      exact ⟨o, by rw [msbStay hshape hi o ho hS]; exact Or.inl ⟨x, hshape, htower⟩⟩
    · have hview : ∀ a : ZMod 5, a = 2 ∨ a = 3 → ∃ o : Bool, ∀ z : ZMod 5,
          (if a + sign o * z ∈ msbSplitSites then 1 else 0 : ℕ) = msbV2 z := by decide
      obtain ⟨o, ho⟩ := hview a ha
      exact ⟨o, by rw [msbStay hshape hi o ho hS]; exact Or.inl ⟨x, hshape, htower⟩⟩

private theorem msbFourStep {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x : ZMod 5}
    (hshape : msbShape c x msbFourSites) (hF1 : alg.move 5 (msbHole (-1)) = .stay)
    (hF2 : alg.move 5 (msbHole (-2)) = .bwd) (i : Fin alg.robots) :
    ∃ o, msbInvariant (Function.update c i (dest .none alg c o i)) := by
  let a := c i - x
  have hi : c i = x + a := by dsimp [a]; abel
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
    simpa [msbFourSites] using (hshape a).1 ⟨i, hi⟩
  rcases ha with ha | ha | ha | ha <;> rw [ha] at hi
  · refine ⟨true, ?_⟩
    rw [msbStay hshape hi true (V := msbHole (-1)) (by decide) hF1]
    exact Or.inr ⟨x, hshape⟩
  · refine ⟨true, ?_⟩
    have hd : dest .none alg c true i = x + 0 := by
      rw [msbDest hshape hi true (V := msbHole (-2)) (by decide), hF2]
      simp [sign, Move.delta]
    rw [hd]
    exact msbFourMove hshape hi (by decide) (by decide) (by decide)
  · refine ⟨false, ?_⟩
    have hd : dest .none alg c false i = x + 3 := by
      rw [msbDest hshape hi false (V := msbHole (-2)) (by decide), hF2]
      simp [sign, Move.delta, add_assoc, show (2 : ZMod 5) + 1 = 3 by decide]
    rw [hd]
    exact msbFourMove hshape hi (by decide) (by decide) (by decide)
  · refine ⟨false, ?_⟩
    rw [msbStay hshape hi false (V := msbHole (-1)) (by decide) hF1]
    exact Or.inr ⟨x, hshape⟩

private theorem msbNotGathered {k : ℕ} {c : Fin k → ZMod 5} (h : msbInvariant c) :
    ¬ Gathered c := by
  have hnodes : ∃ x, msbOccupied c (x + 0) ∧ msbOccupied c (x + 2) := by
    rcases h with ⟨x, hx, -⟩ | ⟨x, hx⟩ <;>
      exact ⟨x, (hx 0).2 (by decide), (hx 2).2 (by decide)⟩
  obtain ⟨x, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hnodes
  intro h
  have heq : x + 0 = x + 2 := hi.symm.trans ((h i j).trans hj)
  exact (by decide : (0 : ZMod 5) ≠ 2) (add_left_cancel heq)

/-- **The 5-ring tower start, the robot on 3 moves, a pair robot may stay: ManyStayBwd**
([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_manyStayBwd (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (hF2 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hnge, start⟩
  change n = 5 at h5
  subst n
  let w : RingInstance := ⟨5, hnge, start⟩
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨i1, hi1⟩, ⟨i3, hi3⟩⟩ := hn
  have hstart : msbInvariant (start alg.robots) := by
    apply Or.inl
    refine ⟨3, ?_, hc2⟩
    intro v
    have hsites : ∀ v : ZMod 5, v ∈ msbSplitSites ↔ 3 + v = 0 ∨ 3 + v = 1 ∨ 3 + v = 3 := by
      decide
    rw [hsites]
    constructor
    · rintro ⟨j, hj⟩
      rw [← hj]
      exact hall j
    · rintro (heq | heq | heq)
      · exact ⟨i0, hi0.trans heq.symm⟩
      · exact ⟨i1, hi1.trans heq.symm⟩
      · exact ⟨i3, hi3.trans heq.symm⟩
  have hk : 0 < alg.robots := Nat.zero_lt_of_lt i3.isLt
  let activeRobot (t : ℕ) : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt t hk⟩
  let frame (c : Fin alg.robots → ZMod 5) (i : Fin alg.robots) : Bool :=
    if h : ∃ o, msbInvariant (Function.update c i (dest .none alg c o i))
    then h.choose else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (start alg.robots) fun t c =>
      Function.update c (activeRobot t) (dest .none alg c (frame c (activeRobot t)) (activeRobot t))
  have hinv : ∀ t, msbInvariant (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      have hex : ∃ o, msbInvariant (Function.update (pos t) (activeRobot t)
          (dest .none alg (pos t) o (activeRobot t))) := by
        rcases ih with ⟨x, hshape, htower⟩ | ⟨x, hshape⟩
        · exact msbSplitStep hshape htower h3 hS _
        · exact msbFourStep hshape hF1 hF2 _
      change msbInvariant (Function.update (pos t) (activeRobot t)
        (dest .none alg (pos t) (frame (pos t) (activeRobot t)) (activeRobot t)))
      simpa only [frame, dite_eq_left hex] using hex.choose_spec
  let e : Execution axes w alg := {
    pos := pos
    active := rrSchedule alg.robots hk
    orient := fun t i => frame (pos t) i
    start := rfl
    step_active := by
      intro t i hi
      change i ∈ ({activeRobot t} : Set (Fin alg.robots)) at hi
      obtain rfl := Set.mem_singleton_iff.mp hi
      rw [hm]
      change Function.update (pos t) (activeRobot t) _ (activeRobot t) = _
      exact Function.update_self _ _ _
    step_idle := by
      intro t i hi
      change i ∉ ({activeRobot t} : Set (Fin alg.robots)) at hi
      change Function.update (pos t) (activeRobot t) _ i = pos t i
      exact Function.update_of_ne (fun h => hi (Set.mem_singleton_iff.mpr h)) _ _
    sched := by
      rw [hs, ho]
      refine ⟨⟨fun t => ⟨activeRobot t, rfl⟩, rrSchedule_fair _ hk⟩,
        Equiv.refl _, fun t j hj => ?_⟩
      change ({activeRobot t} : Set (Fin alg.robots)) = {j}
      rw [show activeRobot t = j from Fin.ext hj]
  }
  exact ⟨e, not_gathers_of_forall fun t => msbNotGathered (hinv t)⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
