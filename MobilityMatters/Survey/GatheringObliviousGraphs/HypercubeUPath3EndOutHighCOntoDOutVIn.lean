module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre moves onto an endpoint, the distance-2 pair leaves the square, the distance-3 pair moves inside its cube

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1484
(`path3_bad_endOut_high_cOnto_dOut`, `HypercubeUPath3EndOutHighCOntoDOut.lean`), split by the
answer `V` of the rule at the distance-3 pair (robot at `flipR y b`, frame `1`, occupied
`flipR y b`, `flipR (flipR y a) g`); `V = none` is proved there.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, centre onto an endpoint, distance-2 pair leaves the square, distance-3 pair moves along `a`, `b` or `g` | `path3_bad_endOut_high_cOnto_dOut_vIn` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOntoDOutVIn

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- A move along an edge changes the node: `flipR p i ≠ p` (the hypercube has no loops).
Used in the main theorem to show the start robots at `y` and `flipR y a` stand on distinct
nodes. -/
theorem vInFlipNe {d : ℕ} (p : Fin d → Bool) (i : Fin d) : flipR p i ≠ p := by
  intro h
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp] at hi

/-- The neighbours of `p` along distinct coordinates are distinct: `flipR p` is injective in
the coordinate.  Used in `vInNoReturn` and in the main theorem (`flipR y a ≠ flipR y b` from
`a ≠ b`). -/
theorem vInFlipInj {d : ℕ} (p : Fin d → Bool) : Function.Injective (flipR p) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp, hij] at hi

/-- Two moves along distinct coordinates `i ≠ j` do not return to the start:
`flipR (flipR p i) j ≠ p`.  In `vInChoose` (path view, rule answer `hE`) this shows that the
endpoint robot at `flipR r j` moving along `π e ≠ j` does not land on the centre `r`. -/
theorem vInNoReturn {d : ℕ} (p : Fin d → Bool) {i j : Fin d} (hij : i ≠ j) :
    flipR (flipR p i) j ≠ p := by
  intro h
  apply hij
  apply vInFlipInj p
  simpa only [flipR_flipR] using congrArg (fun w => flipR w j) h

/-- **Distance at least two.** If `p` and `q` differ in two distinct coordinates `i ≠ j`, then
`p ≠ q` and `p` is not a neighbour `flipR q l` of `q` (a single flip changes only one of the
two coordinates).  Used in `vInChoose` (distance-two pair, answer `hD`) to show that the robot
moving along `π g` ends at distance at least two from the pair node `q`. -/
theorem vInFar {d : ℕ} {p q : Fin d → Bool} {i j : Fin d}
    (hij : i ≠ j) (hi : p i ≠ q i) (hj : p j ≠ q j) :
    p ≠ q ∧ ∀ l, p ≠ flipR q l := by
  refine ⟨fun h => hi (congrFun h i), ?_⟩
  intro l h
  by_cases hl : i = l
  · have hjl : j ≠ l := fun e => hij (hl.trans e.symm)
    exact hj (by simpa [flipR, hjl] using congrFun h j)
  · exact hi (by simpa [flipR, hl] using congrFun h i)

/-- `π.symm i = j ↔ i = π j`: rewriting lemma used to unfold `hframe`, `hdest` and `vInMap`,
which read coordinates through `π.symm`. -/
theorem vInPermEq {d : ℕ} (π : Equiv.Perm (Fin d)) (i j : Fin d) :
    π.symm i = j ↔ i = π j := by
  constructor
  · intro h
    simpa using congrArg (fun l => π l) h
  · intro h
    simpa using congrArg (fun l => π.symm l) h

/-- **The automorphism of `Q_d` sending `y` to `r` and the coordinate `j` to `π j`**:
`vInMap y r π w = r ⊕ π (y ⊕ w)`, i.e. coordinate `i` of the image is
`r i xor y (π⁻¹ i) xor w (π⁻¹ i)`.  It transports the canonical configurations around `y`
(read in frame `1` in the hypotheses `hA`, `hE`, `hD`) to an arbitrary configuration around `r`. -/
def vInMap {d : ℕ} (y r : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (w : Fin d → Bool) : Fin d → Bool :=
  fun i => xor (r i) (xor (y (π.symm i)) (w (π.symm i)))

/-- `vInMap y r π` is injective (it is a bijection of the words). -/
theorem vInMapInj {d : ℕ} (y r : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    Function.Injective (vInMap y r π) := by
  intro v w h
  funext i
  have hi := congrFun h (π i)
  simp only [vInMap, Equiv.symm_apply_apply] at hi
  cases hr : r (π i) <;> cases hy : y i <;> simpa [hr, hy] using hi

/-- `vInMap y r π` sends the base word `y` to `r`. -/
theorem vInMapBase {d : ℕ} (y r : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    vInMap y r π y = r := by
  funext i
  unfold vInMap
  cases r i <;> cases y (π.symm i) <;> rfl

/-- `vInMap y r π` sends the edge along `j` to the edge along `π j`:
`vInMap y r π (flipR w j) = flipR (vInMap y r π w) (π j)`. -/
theorem vInMapFlip {d : ℕ} (y r : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (w : Fin d → Bool) (j : Fin d) :
    vInMap y r π (flipR w j) = flipR (vInMap y r π w) (π j) := by
  funext i
  simp only [vInMap, flipR, vInPermEq]
  cases r i <;> cases y (π.symm i) <;> cases w (π.symm i) <;>
    cases decide (i = π j) <;> rfl

/-- `vInMap y r π` intertwines the frames: the image of the node `z` of the frame of a robot at
`p` with the identity permutation is the node `z` of the frame (`hframe`) of a robot at
`vInMap y r π p` with the permutation `π`. -/
theorem vInMapFrame {d : ℕ} (y r p : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (z : Fin d → Bool) :
    vInMap y r π (hframe p 1 z) = hframe (vInMap y r π p) π z := by
  funext i
  change xor (r i) (xor (y (π.symm i)) (xor (p (π.symm i)) (z (π.symm i)))) =
    xor (xor (r i) (xor (y (π.symm i)) (p (π.symm i)))) (z (π.symm i))
  cases r i <;> cases y (π.symm i) <;> cases p (π.symm i) <;>
    cases z (π.symm i) <;> rfl

/-- The answer `some j`, read in the frame `π`, moves a robot at `p` along the coordinate
`π j`: `hdest p π (some j) = flipR p (π j)`. -/
theorem vInDest {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip.hdest_some_xor p π j

/-- **A move has length at most one, seen backwards**: whatever the answer, the start node `p`
is the end node `hdest p π ans` (answer `none`) or a neighbour of it.  Used in `vInChoose`
where the rule's answer is unknown (robots far from the others, frame `1`). -/
theorem vInBackward {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (ans : Option (Fin d)) :
    p = hdest p π ans ∨ ∃ j, p = flipR (hdest p π ans) j := by
  cases ans with
  | none => exact Or.inl rfl
  | some j =>
    exact Or.inr ⟨π j, by rw [vInDest, flipR_flipR]⟩

/-- **The view without multiplicity detection** (`cap .none` caps counts at `1`): the view of a
robot at `p` in frame `π` reads `1` at the frame node `z` if some robot of `c` stands on
`hframe p π z`, else `0`.  So the view depends only on the set of occupied nodes. -/
theorem vInViewNone {d k : ℕ} (c : Fin k → (Fin d → Bool)) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ j, c j = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    omega
  · have : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun j _ hj => h ⟨j, hj⟩)
    simp [this]

/-- **Equal views under the automorphism `vInMap`.** If the occupied nodes of `c` are exactly
the images under `vInMap y r π` of the occupied nodes of `base` (hypothesis `hs`), then the
robot at `vInMap y r π p` sees in frame `π` (in configuration `c`) the same view as the robot at
`p` sees in frame `1` (in configuration `base`); hence the rule gives it the same answer.  This
is how `vInChoose` applies the hypotheses `hA`, `hE`, `hD` to an arbitrary configuration. -/
theorem vInViewMap {d k l : ℕ} {c : Fin k → (Fin d → Bool)}
    {base : Fin l → (Fin d → Bool)} (y r p : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (hs : ∀ w, (∃ j, c j = w) ↔ ∃ j, vInMap y r π (base j) = w) :
    hview .none c (vInMap y r π p) π = hview .none base p 1 := by
  funext z
  have he : (∃ j, c j = hframe (vInMap y r π p) π z) ↔
      ∃ j, base j = hframe p 1 z := by
    rw [← vInMapFrame, hs]
    exact exists_congr fun _ => (vInMapInj y r π).eq_iff
  simp only [vInViewNone, he]

/-- The image of the two-entry list `![p, q]` under `f` contains `w` iff `f p = w` or
`f q = w`. -/
theorem vInImageTwo {V W : Type*} (f : V → W) (p q : V) (w : W) :
    (∃ j : Fin 2, f ((![p, q] : Fin 2 → V) j) = w) ↔ f p = w ∨ f q = w := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-- The image of the three-entry list `![p, q, r]` under `f` contains `w` iff `f p = w`,
`f q = w` or `f r = w`. -/
theorem vInImageThree {V W : Type*} (f : V → W) (p q r : V) (w : W) :
    (∃ j : Fin 3, f ((![p, q, r] : Fin 3 → V) j) = w) ↔
      f p = w ∨ f q = w ∨ f r = w := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- The three-entry list `![p, q, r]` takes the value `w` iff `p = w`, `q = w` or `r = w`
(`vInImageThree` with `f = id`). -/
theorem vInOccThree {V : Type*} (p q r w : V) :
    (∃ j : Fin 3, (![p, q, r] : Fin 3 → V) j = w) ↔
      p = w ∨ q = w ∨ r = w :=
  vInImageThree (id : V → V) p q r w

/-- **The invariant of the never-gathering run.** `c` lists the three robots by place in the
round-robin order: `c 0` is active now, `c 1` is active next, `c 2` moved last.  `vInGood c` is the
conjunction of two implications:
* if `c 1 = c 2` (places 1 and 2 share a node), then `c 0 ≠ c 1` and `c 0 ≠ flipR (c 1) i` for
  every `i`, i.e. `c 0` is at distance at least two from the shared node;
* if `c 0 = c 1` (places 0 and 1 share a node), then `c 2 ≠ flipR (c 0) i` for every `i`, i.e.
  `c 2` is not a neighbour of the shared node.
Consequence used by `vInCounterrun`: three robots never stand on one node, since `c 0 = c 1 = c 2`
would contradict the first implication (`c 0 ≠ c 1`). -/
def vInGood {d : ℕ} (c : Fin 3 → (Fin d → Bool)) : Prop :=
  (c 1 = c 2 → c 0 ≠ c 1 ∧ ∀ i, c 0 ≠ flipR (c 1) i) ∧
    (c 0 = c 1 → ∀ i, c 2 ≠ flipR (c 0) i)

/-- A configuration `![q, q, s]` is `vInGood` when `s ≠ q` and `s` is not a neighbour of `q`
(`s` at distance at least two from `q`).  Places: the two robots on `q` are at places `0` and `1`
(place `0` is the active robot), and `s` is at place `2`, the robot that moved last (`p'` in
`vInChoose`).  Only the second implication of `vInGood` applies (`c 0 = c 1`); the first is
vacuous because `q ≠ s`. -/
theorem vInGoodPair {d : ℕ} (q s : Fin d → Bool)
    (hs : s ≠ q) (hfar : ∀ i, s ≠ flipR q i) : vInGood ![q, q, s] := by
  change (q = s → q ≠ q ∧ ∀ i, q ≠ flipR q i) ∧
    (q = q → ∀ i, s ≠ flipR q i)
  exact ⟨fun h => (hs h.symm).elim, fun _ => hfar⟩

/-- A configuration `![q, r, s]` with `q ≠ r` is `vInGood` when, if `q` is a neighbour of `r`,
the third robot does not stand on `r` (`s ≠ r`). -/
theorem vInGoodDistinct {d : ℕ} (q r s : Fin d → Bool) (hqr : q ≠ r)
    (hs : ∀ i, q = flipR r i → s ≠ r) : vInGood ![q, r, s] := by
  change (r = s → q ≠ r ∧ ∀ i, q ≠ flipR r i) ∧
    (q = r → ∀ i, s ≠ flipR q i)
  exact ⟨fun h => ⟨hqr, fun i hi => hs i hi h.symm⟩, fun h => (hqr h).elim⟩

/-- **The invariant step.** Assume the three rule answers
`hA` (a robot on a `P₂` `{y, flipR y a}`, at `y`, moves along `a` onto the other node),
`hE` (the endpoint `flipR y a` of the path `flipR y a, y, flipR y b` moves along `e ≠ a`, so it
does not move onto the centre) and
`hD` (a robot of the distance-two pair `{flipR y a, flipR y b}`, at `flipR y a`, moves along
`g ∉ {a, b}`, so it leaves the square), all read in frame `1`.  Then for every `vInGood`
configuration `![p, q, r]` (the robot at `p` is active next) there is a frame `π` for it such that
the next configuration `![q, r, p']`, `p'` its destination, is again `vInGood`.

Cases: `q = r` and `p` at distance two from `q` (frame by `exists_perm_two`, answer `hD`: `p'` is at
distance two from `q` by `vInFar`); `q = r` and `p` farther (any frame, `vInBackward`);
`q ≠ r` adjacent and `p = r` (frame `swap a i`, answer `hA`: `p'` is `q`);
`q ≠ r` adjacent and `p` another neighbour of `r` (answer `hE`, `vInNoReturn`: `p' ≠ r`);
`q ≠ r` adjacent and `p` neither (`vInBackward`); `q`, `r` not adjacent (nothing to show).
Only `hA`, `hE`, `hD` and the distinctness of `a`, `b`, `e`, `g` are used. -/
theorem vInChoose {d : ℕ} (u : HRule) (y : Fin d → Bool) (a b e g : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (hga : g ≠ a) (hgb : g ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hD : u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some g)
    (p q r : Fin d → Bool) (hg : vInGood ![p, q, r]) :
    ∃ π : Equiv.Perm (Fin d),
      vInGood ![q, r, hdest p π (u.move d (hview .none ![p, q, r] p π))] := by
  classical
  change (q = r → p ≠ q ∧ ∀ i, p ≠ flipR q i) ∧
    (p = q → ∀ i, r ≠ flipR p i) at hg
  by_cases hqr : q = r
  · subst r
    obtain ⟨hp, hfar⟩ := hg.1 rfl
    by_cases htwo : ∃ i j, p = flipR (flipR q i) j
    · obtain ⟨i, j, hdist⟩ := htwo
      have hij : i ≠ j := by
        intro h
        subst j
        exact hp (hdist.trans (flipR_flipR q i))
      obtain ⟨π, hπa, hπb⟩ := exists_perm_two hab hij.symm
      let m := flipR q i
      have ha : vInMap y m π (flipR y a) = p := by
        rw [vInMapFlip, vInMapBase, hπa]
        exact hdist.symm
      have hb : vInMap y m π (flipR y b) = q := by
        rw [vInMapFlip, vInMapBase, hπb]
        exact flipR_flipR q i
      have hv : hview .none ![p, q, q] p π =
          hview .none ![flipR y a, flipR y b] (flipR y a) 1 := by
        conv_lhs => arg 3; rw [← ha]
        apply vInViewMap
        intro w
        simp only [vInOccThree, vInImageTwo, ha, hb, or_self]
      have hiOut : i ≠ π g :=
        fun h => hgb (π.injective (h.symm.trans hπb.symm))
      have hjOut : j ≠ π g :=
        fun h => hga (π.injective (h.symm.trans hπa.symm))
      have hs : flipR p (π g) ≠ q ∧ ∀ l, flipR p (π g) ≠ flipR q l := by
        apply vInFar (i := i) (j := j) hij
        · rw [hdist]
          cases hi : q i <;> simp [flipR, hiOut, hij, hi]
        · rw [hdist]
          cases hj : q j <;> simp [flipR, hjOut, hij.symm, hj]
      refine ⟨π, ?_⟩
      rw [hv, hD, vInDest]
      exact vInGoodPair q _ hs.1 hs.2
    · let ans := u.move d (hview .none ![p, q, q] p 1)
      let s := hdest p 1 ans
      have hmove : p = s ∨ ∃ j, p = flipR s j := vInBackward p 1 ans
      refine ⟨1, vInGoodPair q s ?_ ?_⟩
      · intro h
        rcases hmove with hstay | ⟨j, hj⟩
        · exact hp (hstay.trans h)
        · exact hfar j (hj.trans (congrArg (fun w => flipR w j) h))
      · intro i h
        rcases hmove with hstay | ⟨j, hj⟩
        · exact hfar i (hstay.trans h)
        · exact htwo ⟨i, j, hj.trans (congrArg (fun w => flipR w j) h)⟩
  · by_cases hq : ∃ i, q = flipR r i
    · obtain ⟨i, hi⟩ := hq
      by_cases hpr : p = r
      · subst p
        let π : Equiv.Perm (Fin d) := Equiv.swap a i
        have hπa : π a = i := Equiv.swap_apply_left a i
        have hm : vInMap y r π y = r := vInMapBase y r π
        have ha : vInMap y r π (flipR y a) = q := by
          rw [vInMapFlip, hm, hπa]
          exact hi.symm
        have hv : hview .none ![r, q, r] r π = hview .none ![y, flipR y a] y 1 := by
          conv_lhs => arg 3; rw [← hm]
          apply vInViewMap
          intro w
          simp only [vInOccThree, vInImageTwo, hm, ha] <;> tauto
        refine ⟨π, ?_⟩
        rw [hv, hA, vInDest, hπa, ← hi]
        exact vInGoodDistinct q r q hqr (fun _ _ => hqr)
      · by_cases hp : ∃ j, p = flipR r j
        · obtain ⟨j, hj⟩ := hp
          have hij : i ≠ j := by
            intro h
            subst j
            exact hg.2 (hj.trans hi.symm) i (by rw [hj, flipR_flipR])
          obtain ⟨π, hπa, hπb⟩ := exists_perm_two hab hij.symm
          have hm : vInMap y r π y = r := vInMapBase y r π
          have ha : vInMap y r π (flipR y a) = p := by
            rw [vInMapFlip, hm, hπa]
            exact hj.symm
          have hb : vInMap y r π (flipR y b) = q := by
            rw [vInMapFlip, hm, hπb]
            exact hi.symm
          have hv : hview .none ![p, q, r] p π =
              hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 := by
            conv_lhs => arg 3; rw [← ha]
            apply vInViewMap
            intro w
            simp only [vInOccThree, vInImageThree, ha, hm, hb] <;> tauto
          have he : j ≠ π e := fun h => hea (π.injective (h.symm.trans hπa.symm))
          have hs : flipR p (π e) ≠ r := by
            rw [hj]
            exact vInNoReturn r he
          refine ⟨π, ?_⟩
          rw [hv, hE, vInDest]
          exact vInGoodDistinct q r _ hqr (fun _ _ => hs)
        · let ans := u.move d (hview .none ![p, q, r] p 1)
          let s := hdest p 1 ans
          have hmove : p = s ∨ ∃ j, p = flipR s j := vInBackward p 1 ans
          refine ⟨1, vInGoodDistinct q r s hqr (fun _ _ h => ?_)⟩
          rcases hmove with hstay | ⟨j, hj⟩
          · exact hpr (hstay.trans h)
          · exact hp ⟨j, hj.trans (congrArg (fun w => flipR w j) h)⟩
    · exact ⟨1, vInGoodDistinct q r _ hqr (fun i hi => (hq ⟨i, hi⟩).elim)⟩

/-- **One round of the round-robin run**, the configuration listed in activation order: the
robot at `c 0` is active, reads its view in frame `π` and moves; the list rotates to
`![c 1, c 2, p']`, so that the robot that moved is activated last. -/
def vInNext {d : ℕ} (u : HRule) (c : Fin 3 → (Fin d → Bool))
    (π : Equiv.Perm (Fin d)) : Fin 3 → (Fin d → Bool) :=
  ![c 1, c 2, hdest (c 0) π (u.move d (hview .none c (c 0) π))]

/-- The robot activated in round `t`: robot `t mod 3` (round robin in the order `0, 1, 2`). -/
def vInAct (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩

/-- The place of robot `j` in the rotated list of round `t`: `(j - t) mod 3` (computed as
`(j + 3 - t mod 3) mod 3`); place `0` is the active robot. -/
def vInIdx (t : ℕ) (j : Fin 3) : Fin 3 :=
  ⟨(j.val + 3 - t % 3) % 3, Nat.mod_lt _ (by decide)⟩

/-- In round `0` every robot `j` is at place `j`. -/
theorem vInIdxStart (j : Fin 3) : vInIdx 0 j = j := by
  apply Fin.ext
  change (j.val + 3 - 0 % 3) % 3 = j.val
  have hj := j.isLt
  omega

/-- Robot `vInAct (t + i)` is at place `i` in round `t`. -/
theorem vInIdxAct (t : ℕ) (i : Fin 3) : vInIdx t (vInAct (t + i.val)) = i := by
  apply Fin.ext
  change ((t + i.val) % 3 + 3 - t % 3) % 3 = i.val
  have hi := i.isLt
  rw [Nat.add_mod t i.val 3, Nat.mod_eq_of_lt hi]
  omega

/-- Robot `j` is at place `0` in round `t` iff it is the active robot `vInAct t`. -/
theorem vInIdxZero (t : ℕ) (j : Fin 3) : vInIdx t j = 0 ↔ j = vInAct t := by
  simp only [Fin.ext_iff]
  change (j.val + 3 - t % 3) % 3 = 0 ↔ j.val = t % 3
  have hj := j.isLt
  omega

/-- From round `t` to round `t + 1` the places shift: place `0` goes to place `2` (the active
robot is appended), places `1` and `2` go to `0` and `1`. -/
theorem vInIdxStep (t : ℕ) (j : Fin 3) :
    (vInIdx t j = 0 ∧ vInIdx (t + 1) j = 2) ∨
      (vInIdx t j = 1 ∧ vInIdx (t + 1) j = 0) ∨
      (vInIdx t j = 2 ∧ vInIdx (t + 1) j = 1) := by
  have hj := j.isLt
  simp only [Fin.ext_iff, vInIdx]
  change
    ((j.val + 3 - t % 3) % 3 = 0 ∧ (j.val + 3 - (t + 1) % 3) % 3 = 2) ∨
    ((j.val + 3 - t % 3) % 3 = 1 ∧ (j.val + 3 - (t + 1) % 3) % 3 = 0) ∨
    ((j.val + 3 - t % 3) % 3 = 2 ∧ (j.val + 3 - (t + 1) % 3) % 3 = 1)
  rw [show (t + 1) % 3 = (t % 3 + 1) % 3 from Nat.add_mod t 1 3]
  omega

open MobilityMatters.Schedule in
/-- The schedule activating robot `t mod 3` alone in round `t` is allowed by the scheduler of
`axes_hypercube_rr`: it is sequential (one robot per round, each robot activated infinitely
often) and round robin with the fixed order `1` (the identity permutation). -/
theorem vInScheduleOk :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => ({vInAct t} : Set (Fin 3))) := by
  show IsSequential (fun t => ({vInAct t} : Set (Fin 3))) ∧
    RoundRobin (fun t => ({vInAct t} : Set (Fin 3)))
  refine ⟨⟨fun t => ⟨vInAct t, rfl⟩, fun j t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨3 * t + j.val, by omega, ?_⟩
    show j ∈ ({vInAct (3 * t + j.val)} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    change j.val = (3 * t + j.val) % 3
    have hj := j.isLt
    omega
  · show ({vInAct t} : Set (Fin 3)) = {(1 : Equiv.Perm (Fin 3)) j}
    congr 1
    exact Fin.ext hj

/-- **A never-gathered execution from an invariant.** If the start `c` of three robots is
`vInGood` and every `vInGood` configuration has a frame for its active robot whose next
configuration (`vInNext`) is `vInGood`, then the rule does not solve the instance
`⟨d, hd, 3, c⟩` of `axes_hypercube_rr`.  The execution activates robot `t mod 3` in round `t`
(`vInScheduleOk`), uses the chosen frames, and puts robot `j` at `run t (vInIdx t j)`; since
`vInGood` excludes three robots on one node, it is never gathered. -/
theorem vInCounterrun {d : ℕ} (u : HRule) (hd : 1 ≤ d)
    (c : Fin 3 → (Fin d → Bool)) (hc : vInGood c)
    (hstep : ∀ v : Fin 3 → (Fin d → Bool), vInGood v → ∃ π, vInGood (vInNext u v π)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  classical
  let frameFor (v : Fin 3 → (Fin d → Bool)) : Equiv.Perm (Fin d) :=
    if h : vInGood v then Classical.choose (hstep v h) else 1
  let run (t : ℕ) : Fin 3 → (Fin d → Bool) :=
    Nat.rec (motive := fun _ => Fin 3 → (Fin d → Bool)) c
      (fun _ v => vInNext u v (frameFor v)) t
  have hrun (t : ℕ) : vInGood (run t) := by
    induction t with
    | zero => exact hc
    | succ t ht =>
      change vInGood (vInNext u (run t) (frameFor (run t)))
      have hf : frameFor (run t) = Classical.choose (hstep (run t) ht) := dif_pos ht
      rw [hf]
      exact Classical.choose_spec (hstep (run t) ht)
  let pos (t : ℕ) (j : Fin 3) := run t (vInIdx t j)
  have hpos (t : ℕ) (i : Fin 3) : pos t (vInAct (t + i.val)) = run t i :=
    congrArg (run t) (vInIdxAct t i)
  have hviewRun (t : ℕ) :
      hview .none (pos t) (run t 0) (frameFor (run t)) =
        hview .none (run t) (run t 0) (frameFor (run t)) := by
    have hocc (w : Fin d → Bool) : (∃ j, pos t j = w) ↔ ∃ i, run t i = w := by
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨vInIdx t j, hj⟩
      · rintro ⟨i, hi⟩
        exact ⟨vInAct (t + i.val), (hpos t i).trans hi⟩
    funext z
    simp only [vInViewNone, hocc]
  let exec : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, c⟩ u :=
    { pos := pos
      active := fun t => {vInAct t}
      frame := fun t _ => frameFor (run t)
      start := by
        funext j
        change c (vInIdx 0 j) = c j
        rw [vInIdxStart]
      step_active := by
        intro t j hj
        have hzero : vInIdx t j = 0 :=
          (vInIdxZero t j).2 (Set.mem_singleton_iff.mp hj)
        have hnext : vInIdx (t + 1) j = 2 := by
          rcases vInIdxStep t j with h | h | h
          · exact h.2
          · exact ((by decide : (0 : Fin 3) ≠ 1) (hzero.symm.trans h.1)).elim
          · exact ((by decide : (0 : Fin 3) ≠ 2) (hzero.symm.trans h.1)).elim
        change vInNext u (run t) (frameFor (run t)) (vInIdx (t + 1) j) =
          hdest (run t (vInIdx t j)) (frameFor (run t))
            (u.move d (hview .none (pos t) (run t (vInIdx t j)) (frameFor (run t))))
        rw [hnext, hzero, hviewRun t] <;> rfl
      step_idle := by
        intro t j hj
        have hzero : vInIdx t j ≠ 0 :=
          fun h => hj (Set.mem_singleton_iff.mpr ((vInIdxZero t j).1 h))
        change vInNext u (run t) (frameFor (run t)) (vInIdx (t + 1) j) =
          run t (vInIdx t j)
        rcases vInIdxStep t j with h | h | h
        · exact (hzero h.1).elim
        · rw [h.1, h.2] <;> rfl
        · rw [h.1, h.2] <;> rfl
      sched := vInScheduleOk }
  intro h
  refine not_gathers_of_forall (pos := pos) (fun t ht => ?_) (h.2 exec)
  have hall : ∀ i j, pos t i = pos t j := by
    first
    | exact ht
    | obtain ⟨x, hx⟩ := ht
      exact fun i j => (hx i).trans (hx j).symm
    | obtain ⟨x, hx⟩ := ht
      exact fun i j => (hx i).symm.trans (hx j)
  have he (i j : Fin 3) : run t i = run t j :=
    (hpos t i).symm.trans ((hall _ _).trans (hpos t j))
  exact ((hrun t).1 (he 1 2)).1 (he 0 1)

/-- **Corollary 1 p.8 of [Cicerone2025Gathering], this case.** On `Q_d` with the rule answers
`hA` (`P₂` robot moves onto its partner), `hE` (path endpoint moves along `e ∉ {a, b}`),
`hC` (centre moves onto an endpoint), `hD` (distance-two pair robot moves along `g ∉ {a, b}`)
and `hV` (distance-three pair robot moves along `a`, `b` or `g`), some placement of the occupancy
`{flipR y a, y, flipR y b}` (a `P₃` with centre `y`) is not gathered by `u`: the three robots
`![y, flipR y a, flipR y b]`, one per node, activated in this order, with frames chosen by
`vInChoose`, never gather (`vInCounterrun`).  The proof uses only `hA`, `hE`, `hD`, `hab`,
`hea`, `hga`, `hgb`; `hd4`, `heb`, `hC` and `hV` are the case hypotheses of the split of #1484
and are not needed. -/
theorem path3_bad_endOut_high_cOnto_dOut_vIn (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some a ∨
      u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some b)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b)
    (hD : u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some g)
    (hV : u.move d (hview .none ![flipR y b, flipR (flipR y a) g] (flipR y b) 1) = some a ∨
      u.move d (hview .none ![flipR y b, flipR (flipR y a) g] (flipR y b) 1) = some b ∨
      u.move d (hview .none ![flipR y b, flipR (flipR y a) g] (flipR y b) 1) = some g) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  let c : Fin 3 → (Fin d → Bool) := ![y, flipR y a, flipR y b]
  refine ⟨3, by decide, c, ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · apply vInCounterrun u hd c
    · change (flipR y a = flipR y b → _) ∧ (y = flipR y a → _)
      exact ⟨fun h => (hab (vInFlipInj y h)).elim, fun h => (vInFlipNe y a h.symm).elim⟩
    · intro v hv
      have hvec : v = ![v 0, v 1, v 2] := by
        funext j
        fin_cases j <;> rfl
      have hv' := Eq.mp (congrArg (fun w => vInGood w) hvec) hv
      obtain ⟨π, hπ⟩ :=
        vInChoose u y a b e g hab hea hga hgb hA hE hD (v 0) (v 1) (v 2) hv'
      have hviewVec : hview .none v (v 0) π = hview .none ![v 0, v 1, v 2] (v 0) π :=
        congrArg (fun w => hview .none w (v 0) π) hvec
      refine ⟨π, ?_⟩
      unfold vInNext
      rw [hviewVec]
      exact hπ

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOntoDOutVIn
