module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, the pair robots step away: case InnerNear

Piece of hub task 1404 (`RingRRUC.fiveTower_moveA`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` moves (the adversary picks the side).
Case: an end robot can stay; an inner robot must move and can only move near (to the end on its side).
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-!
| Source | Lean theorem | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3, p. 5 | `fiveTower_moveA_innerNear` | PROVED for the fixed InnerNear case |
-/

/-- A configuration of `k` positions on the 5-ring: an assignment of a node of `ZMod 5` to each index `Fin k`. -/
abbrev FTINConfig (k : ℕ) := Fin k → ZMod 5

/-- The view indicator for the pair case: `1` at offsets `0`, `1` and `3`, and `0` elsewhere. -/
def ftinVPair (z : ZMod 5) : ℕ := if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0
/-- The view indicator for the isolated case: `1` at offsets `0`, `2` and `3`, and `0` elsewhere. -/
def ftinVIso (z : ZMod 5) : ℕ := if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0
/-- The view indicator for one end case: `1` at offsets `0`, `1`, `2` and `3`, and `0` at offset `4`. -/
def ftinVEndP (z : ZMod 5) : ℕ := if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0
/-- The view indicator for the other end case: `1` at offsets `0`, `2`, `3` and `4`, and `0` at offset `1`. -/
def ftinVEndM (z : ZMod 5) : ℕ := if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0
/-- The view indicator for the inner case: `1` at offsets `0`, `1`, `3` and `4`, and `0` at offset `2`. -/
def ftinVInner (z : ZMod 5) : ℕ := if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0

/-- The InnerNear case hypotheses on a ring program `alg`: `alg.move 5 ftinVPair = .bwd` on the pair view, `alg.move 5 ftinVIso ≠ .stay` on the isolated view, `alg.move 5 ftinVEndP = .stay` or `alg.move 5 ftinVEndM = .stay` on at least one end view, and `alg.move 5 ftinVInner = .fwd` on the inner view. -/
structure FTINRule (alg : RingProgram) : Prop where
  pair : alg.move 5 ftinVPair = .bwd
  isolated : alg.move 5 ftinVIso ≠ .stay
  endStay : alg.move 5 ftinVEndP = .stay ∨ alg.move 5 ftinVEndM = .stay
  inner : alg.move 5 ftinVInner = .fwd

/-- The configuration obtained by shifting the five-slot template `v` by `x` and placing robot `j` at `x + v (tag j)`, where `tag` assigns `j` to a slot of `v`. -/
def ftinPose {k : ℕ} (tag : Fin k → Fin 5) (x : ZMod 5) (v : FTINConfig 5) :
    FTINConfig k := fun j => x + v (tag j)

/-- Whether `z` occurs in the template `v` at one of the slots `0`, `2`, `3` or `4`; the value `v 1` is deliberately not part of this disjunction. -/
abbrev ftinSupport (v : FTINConfig 5) (z : ZMod 5) : Prop :=
  v 0 = z ∨ v 2 = z ∨ v 3 = z ∨ v 4 = z

/-- Under `hc`, every slot `i ≠ 1` is the tag of some robot, and `hv`, the value `v 1` occurs at one of the slots `0`, `2`, `3` or `4`, the relative offset `y - x` is in the support of `v` if and only if some robot of `ftinPose tag x v` is at `y`. -/
private theorem ftinPoseSupport {k : ℕ} {tag : Fin k → Fin 5}
    (hc : ∀ i : Fin 5, i ≠ 1 → ∃ j, tag j = i) (x : ZMod 5) (v : FTINConfig 5)
    (hv : ftinSupport v (v 1)) (y : ZMod 5) :
    ftinSupport v (y - x) ↔ ∃ j, ftinPose tag x v j = y := by
  have hy : x + (y - x) = y := by ring
  have occ (i : Fin 5) (hi : i ≠ 1) (he : v i = y - x) :
      ∃ j, ftinPose tag x v j = y := by
    obtain ⟨j, hj⟩ := hc i hi
    exact ⟨j, by rw [ftinPose, hj, he, hy]⟩
  constructor
  · rintro (h | h | h | h)
    exacts [occ 0 (by decide) h, occ 2 (by decide) h, occ 3 (by decide) h, occ 4 (by decide) h]
  · rintro ⟨j, hj⟩
    have he : v (tag j) = y - x := by rw [← hj, ftinPose]; ring
    rw [← he]
    generalize tag j = i
    fin_cases i
    · exact Or.inl rfl
    · exact hv
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- Under `hc`, every slot `i ≠ 1` is the tag of some robot, and `hv`, the template values `v 0`, `v 2`, `v 3` and `v 4` are not all equal, the shifted configuration `ftinPose tag x v` is not gathered. -/
private theorem ftinPoseSeparated {k : ℕ} {tag : Fin k → Fin 5}
    (hc : ∀ i : Fin 5, i ≠ 1 → ∃ j, tag j = i) (x : ZMod 5) (v : FTINConfig 5)
    (hv : ¬ (v 0 = v 2 ∧ v 0 = v 3 ∧ v 0 = v 4)) :
    ¬ Gathered (ftinPose tag x v) := by
  intro hg
  obtain ⟨a, ha⟩ := hc 0 (by decide)
  have he (i : Fin 5) (hi : i ≠ 1) : v 0 = v i := by
    obtain ⟨j, hj⟩ := hc i hi
    apply add_left_cancel (a := x)
    simpa only [ftinPose, ha, hj] using hg a j
  exact hv ⟨he 2 (by decide), he 3 (by decide), he 4 (by decide)⟩

/-- The displacement on `ZMod 5` of a move `m` with orientation `o`: `0` for `.stay`, `1` for `.fwd` when `o` is `true` and `-1` otherwise, and `-1` for `.bwd` when `o` is `true` and `1` otherwise. -/
def ftinShift (o : Bool) (m : Move) : ZMod 5 :=
  match m with
  | .stay => 0
  | .fwd => if o then 1 else -1
  | .bwd => if o then -1 else 1

/-- The view indicator of the five-slot template `v` at offset `z` under orientation `o`, relative to `p`: it is `1` when one of the slots `0`, `2`, `3` or `4` of `v` equals `p + sign o * z`, and `0` otherwise. Slot `1` is deliberately not consulted. -/
def ftinLocalView (v : FTINConfig 5) (p : ZMod 5) (o : Bool) (z : ZMod 5) : ℕ :=
  if v 0 = p + sign o * z ∨ v 2 = p + sign o * z ∨
      v 3 = p + sign o * z ∨ v 4 = p + sign o * z then 1 else 0

/-- Whether the template `v` gives `alg` an action taking a robot at template node `p` to template node `q`: there are an orientation `o`, a move `m` and a view `V` such that `V` agrees with `ftinLocalView v p o` at every offset, `alg.move 5 V = m`, and `p + ftinShift o m = q`. -/
def ftinAction (alg : RingProgram) (v : FTINConfig 5) (p q : ZMod 5) : Prop :=
  ∃ (o : Bool) (m : Move) (V : ZMod 5 → ℕ), (∀ z, ftinLocalView v p o z = V z) ∧
    alg.move 5 V = m ∧ p + ftinShift o m = q

/-- Under `hS`, the occupied nodes of `c` are exactly the nodes `x + z` for `z` in the support of `v`, and under `hp`, robot `j` is at `x + p`. If `hact` gives a template action from `p` to `q`, then some orientation `o` sends `j` from `c` to `x + q` under `dest .none alg c o j`. -/
private theorem ftinActionDest {alg : RingProgram} {v : FTINConfig 5} {x p q : ZMod 5}
    {c : FTINConfig alg.robots} {j : Fin alg.robots}
    (hS : ∀ y, ftinSupport v (y - x) ↔ ∃ i, c i = y)
    (hp : c j = x + p) (hact : ftinAction alg v p q) :
    ∃ o, dest .none alg c o j = x + q := by
  obtain ⟨o, m, V, hv, hm, hq⟩ := hact
  have hview : view .none c (c j) o = V := by
    have hS' (y : ZMod 5) :
        (v 0 = y - x ∨ v 2 = y - x ∨ v 3 = y - x ∨ v 4 = y - x) ↔
          ∃ i, c i = y := hS y
    rw [tower5_view_indicator c _ hS', hp]
    funext z
    have hz : x + p + sign o * z - x = p + sign o * z := by ring
    rw [hz]
    exact hv z
  refine ⟨o, ?_⟩
  simp only [dest]
  rw [hview, hm, hp, ← hq]
  cases o <;> cases m <;> first | rfl | (rw [add_assoc]; rfl)

/-- If `alg` does not stay on the isolated view `ftinVIso` (`h`), `q` is one step forward from `p` (`hq`), and the local view of `v` at `p` is `ftinVIso` under both orientations (`hf` and `hb`), then `v` gives `alg` an action from `p` to `q`: whichever non-stay move `alg` returns on `ftinVIso`, the orientation is chosen so that `ftinShift` of that move is `+1`. -/
private theorem ftinIsoAction {alg : RingProgram} {v : FTINConfig 5} (p q : ZMod 5)
    (h : alg.move 5 ftinVIso ≠ .stay) (hq : p + 1 = q)
    (hf : ∀ z, ftinLocalView v p true z = ftinVIso z)
    (hb : ∀ z, ftinLocalView v p false z = ftinVIso z) :
    ftinAction alg v p q := by
  cases hm : alg.move 5 ftinVIso with
  | stay => exact (h hm).elim
  | fwd => exact ⟨true, .fwd, ftinVIso, hf, hm, hq⟩
  | bwd => exact ⟨false, .bwd, ftinVIso, hb, hm, hq⟩

/-- An activation path for `alg`: `FTINPath alg l c e` means that activating the robots in the order given by `l` transforms configuration `c` into `e`. The `nil` case keeps the configuration unchanged; the `step` case activates robot `j` first, under some orientation `o`, replacing its position by `dest .none alg c o j`, requires `¬ Gathered c`, and then follows the path for the remaining list from the updated configuration. -/
inductive FTINPath (alg : RingProgram) :
    List (Fin alg.robots) → FTINConfig alg.robots → FTINConfig alg.robots → Prop
  | nil (c : FTINConfig alg.robots) : FTINPath alg [] c c
  | step {j : Fin alg.robots} {l : List (Fin alg.robots)}
      {c d e : FTINConfig alg.robots} (o : Bool)
      (hm : d = Function.update c j (dest .none alg c o j))
      (hn : ¬ Gathered c) (rest : FTINPath alg l d e) : FTINPath alg (j :: l) c e

/-- Concatenation of activation paths: if `h` takes `c` to `d` along `l` and `h'` takes `d` to `e` along `m`, then `l ++ m` takes `c` to `e`. -/
private theorem ftinAppend {alg : RingProgram} {l m : List (Fin alg.robots)}
    {c d e : FTINConfig alg.robots} (h : FTINPath alg l c d) (h' : FTINPath alg m d e) :
    FTINPath alg (l ++ m) c e := by
  revert e
  induction h with
  | nil => intro e h'; exact h'
  | step o hm hn _ ih =>
    intro e h'
    exact .step o hm hn (ih h')

/-- A one-robot activation path: under `hn`, `c` is not gathered, and under `hm`, some orientation `o` sends robot `j` to `q` in `c`. If `hd` identifies the updated configuration with `d`, then `[j]` is an `FTINPath` from `c` to `d`. -/
private theorem ftinSingle {alg : RingProgram} {c d : FTINConfig alg.robots}
    {j : Fin alg.robots} {q : ZMod 5} (hn : ¬ Gathered c)
    (hm : ∃ o, dest .none alg c o j = q) (hd : Function.update c j q = d) :
    FTINPath alg [j] c d := by
  obtain ⟨o, ho⟩ := hm
  exact .step o (by rw [ho, hd]) hn (.nil _)

/-- Move a group to an occupied node. Until its last activation the occupied support
is constant, so the same view and move are available at each activation. -/
private theorem ftinBatch {alg : RingProgram} (P : ZMod 5 → Prop) (p q : ZMod 5)
    (l : List (Fin alg.robots)) (hl : l.Nodup) (c : FTINConfig alg.robots)
    (hS : ∀ y, P y ↔ ∃ j, c j = y) (hq : P q)
    (hp : ∀ j ∈ l, c j = p) (hn : ¬ Gathered c)
    (hmove : ∀ (d : FTINConfig alg.robots) j,
      (∀ y, P y ↔ ∃ i, d i = y) → d j = p → ∃ o, dest .none alg d o j = q) :
    FTINPath alg l c (fun j => if j ∈ l then q else c j) := by
  induction l generalizing c with
  | nil => simpa using (FTINPath.nil (alg := alg) c)
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    have hap : c a = p := hp a (by simp)
    obtain ⟨o, ho⟩ := hmove c a hS hap
    let d := Function.update c a q
    have hda : d a = q := by simp [d]
    have hdp (j) (hj : j ∈ l) : d j = p := by
      have hja : j ≠ a := by rintro rfl; exact ha hj
      simp only [d, Function.update_of_ne hja]
      exact hp j (by simp [hj])
    have he : (fun j => if j ∈ l then q else d j) =
        (fun j => if j ∈ a :: l then q else c j) := by
      funext j
      by_cases hja : j = a
      · subst j
        simp [hda]
      · by_cases hj : j ∈ l <;> simp [hj, hja, d]
    by_cases hempty : l = []
    · subst l
      exact ftinSingle hn ⟨o, ho⟩ (by simpa using he)
    · have hnonempty : ∃ j, j ∈ l := by
        cases l with
        | nil => exact (hempty rfl).elim
        | cons j l => exact ⟨j, by simp⟩
      obtain ⟨b, hb⟩ := hnonempty
      have hSd (y) : P y ↔ ∃ j, d j = y := by
        constructor
        · intro hy
          obtain ⟨j, hj⟩ := (hS y).1 hy
          by_cases hja : j = a
          · subst j
            exact ⟨b, (hdp b hb).trans (hap.symm.trans hj)⟩
          · exact ⟨j, by simp only [d, Function.update_of_ne hja, hj]⟩
        · rintro ⟨j, hj⟩
          by_cases hja : j = a
          · subst j
            rw [hda] at hj
            simpa only [← hj] using hq
          · exact (hS y).2 ⟨j, by simpa only [d, Function.update_of_ne hja] using hj⟩
      have hnd : ¬ Gathered d := by
        intro hg
        apply hn
        intro i j
        obtain ⟨i', hi⟩ := (hSd (c i)).1 ((hS (c i)).2 ⟨i, rfl⟩)
        obtain ⟨j', hj⟩ := (hSd (c j)).1 ((hS (c j)).2 ⟨j, rfl⟩)
        exact hi.symm.trans ((hg i' j').trans hj)
      rw [← he]
      refine .step o (by rw [ho]) hn ?_
      exact ih hl' d hSd hdp hnd

/-- Lifting a single template action through `ftinPose`: under `hc`, every slot `i ≠ 1` of `v` is used by some robot, and under `hg`, robot `a` is the only robot assigned to slot `g`. If `hp` puts slot `g` at `p` in `v` and `hu` changes only slot `g`, from `p` to `q`, to form `v'`, if `hv` puts `v 1` in the support of `v`, if `hn` says `v 0`, `v 2`, `v 3` and `v 4` are not all equal, and if `hact` gives a template action from `p` to `q`, then activating only `a` takes `ftinPose tag x v` to `ftinPose tag x v'`. -/
private theorem ftinSinglePose {alg : RingProgram} {tag : Fin alg.robots → Fin 5}
    {v v' : FTINConfig 5} (x : ZMod 5)
    (hc : ∀ i : Fin 5, i ≠ 1 → ∃ j, tag j = i)
    (a : Fin alg.robots) (g : Fin 5) (hg : ∀ j, tag j = g ↔ j = a)
    (p q : ZMod 5) (hp : v g = p) (hu : ∀ i, v' i = if i = g then q else v i)
    (hv : ftinSupport v (v 1)) (hn : ¬ (v 0 = v 2 ∧ v 0 = v 3 ∧ v 0 = v 4))
    (hact : ftinAction alg v p q) :
    FTINPath alg [a] (ftinPose tag x v) (ftinPose tag x v') := by
  have ha := (hg a).2 rfl
  apply ftinSingle (ftinPoseSeparated hc x v hn)
    (ftinActionDest (ftinPoseSupport hc x v hv) (by rw [ftinPose, ha, hp]) hact)
  funext j
  by_cases hj : j = a
  · subst j
    simp [ftinPose, hu, ha]
  · have hne : tag j ≠ g := fun he => hj ((hg j).1 he)
    simp [Function.update_of_ne hj, ftinPose, hu, hne]

/-- Lifting a batch template action through `ftinPose`: under `hc`, every slot `i ≠ 1` of `v` is used by some robot. If `hl` makes `l` duplicate-free, `hg` identifies membership in `l` with the slot predicate `g` applied to `tag j`, `hp` puts every `g`-slot at `p` in `v`, and `hu` changes exactly the `g`-slots, from `p` to `q`, to form `v'`, if `hv` puts `v 1` in the support of `v`, if `hn` says `v 0`, `v 2`, `v 3` and `v 4` are not all equal, if `hq` puts `q` in the support of `v`, and if `hact` gives a template action from `p` to `q`, then activating the robots of `l` takes `ftinPose tag x v` to `ftinPose tag x v'`. -/
private theorem ftinBatchPose {alg : RingProgram} {tag : Fin alg.robots → Fin 5}
    {v v' : FTINConfig 5} (x : ZMod 5)
    (hc : ∀ i : Fin 5, i ≠ 1 → ∃ j, tag j = i)
    (l : List (Fin alg.robots)) (hl : l.Nodup) (g : Fin 5 → Prop) [DecidablePred g]
    (hg : ∀ j, j ∈ l ↔ g (tag j)) (p q : ZMod 5)
    (hp : ∀ i, g i → v i = p) (hu : ∀ i, v' i = if g i then q else v i)
    (hv : ftinSupport v (v 1)) (hn : ¬ (v 0 = v 2 ∧ v 0 = v 3 ∧ v 0 = v 4))
    (hq : ftinSupport v q) (hact : ftinAction alg v p q) :
    FTINPath alg l (ftinPose tag x v) (ftinPose tag x v') := by
  have hq' : ftinSupport v (x + q - x) := by
    have he : x + q - x = q := by ring
    rwa [he]
  have hb := ftinBatch (alg := alg) (fun y => ftinSupport v (y - x)) (x + p) (x + q)
    l hl (ftinPose tag x v) (ftinPoseSupport hc x v hv) hq'
    (fun j hj => by rw [ftinPose, hp _ ((hg j).1 hj)])
    (ftinPoseSeparated hc x v hn) (fun _ _ hs hj => ftinActionDest hs hj hact)
  have he : (fun j => if j ∈ l then x + q else ftinPose tag x v j) = ftinPose tag x v' := by
    funext j
    simp only [ftinPose, hu, hg j]
    by_cases hj : g (tag j) <;> simp [hj]
  rwa [he] at hb

/-- Activate one robot from node 0, the other robots from node 1, the other robots
from node 0, the selected robot from node 1, then the robots from node 3.
The first move produces four occupied nodes. The other robots from node 1
stay, and the remaining groups take the configuration into the rotating pattern. -/
private theorem ftinFirstEpoch {alg : RingProgram} (u : FTINRule alg)
    {tag : Fin alg.robots → Fin 5} (hc : ∀ i : Fin 5, i ≠ 1 → ∃ j, tag j = i)
    (a b : Fin alg.robots) (ha : ∀ j, tag j = 0 ↔ j = a) (hb : ∀ j, tag j = 3 ↔ j = b)
    (E D C : List (Fin alg.robots)) (he : E.Nodup) (hd : D.Nodup) (hf : C.Nodup)
    (hE : ∀ j, j ∈ E ↔ tag j = 1) (hD : ∀ j, j ∈ D ↔ tag j = 2)
    (hC : ∀ j, j ∈ C ↔ tag j = 4) :
    FTINPath alg ([a] ++ E ++ D ++ [b] ++ C)
      (ftinPose tag 0 ![0, 1, 0, 1, 3]) (ftinPose tag 4 ![0, 2, 2, 3, 0]) := by
  let v₀ : FTINConfig 5 := ![0, 1, 0, 1, 3]
  let v₁ : FTINConfig 5 := ![4, 1, 0, 1, 3]
  let v₂ : FTINConfig 5 := ![4, 1, 1, 1, 3]
  let v₃ : FTINConfig 5 := ![4, 1, 1, 2, 3]
  let v₄ : FTINConfig 5 := ![4, 1, 1, 2, 4]
  have hstay : ftinAction alg v₁ 1 1 := by
    rcases u.endStay with hs | hs
    · exact ⟨false, .stay, ftinVEndP, by decide, hs, by decide⟩
    · exact ⟨true, .stay, ftinVEndM, by decide, hs, by decide⟩
  have p₁ := ftinSinglePose (v := v₀) (v' := v₁) 0 hc a 0 ha 0 4
    (by decide) (by decide) (by decide) (by decide)
    ⟨true, .bwd, ftinVPair, by decide, u.pair, by decide⟩
  have p₂ := ftinBatchPose (v := v₁) (v' := v₁) 0 hc E he (· = 1) hE 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) hstay
  have p₃ := ftinBatchPose (v := v₁) (v' := v₂) 0 hc D hd (· = 2) hD 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨true, .fwd, ftinVInner, by decide, u.inner, by decide⟩
  have p₄ := ftinSinglePose (v := v₂) (v' := v₃) 0 hc b 3 hb 1 2
    (by decide) (by decide) (by decide) (by decide)
    (ftinIsoAction 1 2 u.isolated (by decide) (by decide) (by decide))
  have p₅ := ftinBatchPose (v := v₃) (v' := v₄) 0 hc C hf (· = 4) hC 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨true, .fwd, ftinVInner, by decide, u.inner, by decide⟩
  have hend : ftinPose tag 0 v₄ = ftinPose tag 4 ![0, 2, 2, 3, 0] := by
    have h : ∀ i : Fin 5, (0 : ZMod 5) + v₄ i = 4 + (![0, 2, 2, 3, 0] : FTINConfig 5) i :=
      by decide
    funext j
    exact h (tag j)
  rw [← hend]
  simpa only [List.append_assoc] using ftinAppend p₁ (ftinAppend p₂ (ftinAppend p₃ (ftinAppend p₄ p₅)))

/-- Under the same activation order, the two single steps open space for the
two group moves. Each robot ends the epoch one node forward. -/
private theorem ftinRotatingEpoch {alg : RingProgram} (u : FTINRule alg)
    {tag : Fin alg.robots → Fin 5} (hc : ∀ i : Fin 5, i ≠ 1 → ∃ j, tag j = i)
    (a b : Fin alg.robots) (ha : ∀ j, tag j = 0 ↔ j = a) (hb : ∀ j, tag j = 3 ↔ j = b)
    (E D C : List (Fin alg.robots)) (hd : (E ++ D).Nodup) (hf : C.Nodup)
    (hED : ∀ j, j ∈ E ++ D ↔ tag j = 1 ∨ tag j = 2)
    (hC : ∀ j, j ∈ C ↔ tag j = 4) (x : ZMod 5) :
    FTINPath alg ([a] ++ E ++ D ++ [b] ++ C)
      (ftinPose tag x ![0, 2, 2, 3, 0]) (ftinPose tag (x + 1) ![0, 2, 2, 3, 0]) := by
  let v₀ : FTINConfig 5 := ![0, 2, 2, 3, 0]
  let v₁ : FTINConfig 5 := ![1, 2, 2, 3, 0]
  let v₂ : FTINConfig 5 := ![1, 3, 3, 3, 0]
  let v₃ : FTINConfig 5 := ![1, 3, 3, 4, 0]
  let v₄ : FTINConfig 5 := ![1, 3, 3, 4, 1]
  have p₁ := ftinSinglePose (v := v₀) (v' := v₁) x hc a 0 ha 0 1
    (by decide) (by decide) (by decide) (by decide)
    (ftinIsoAction 0 1 u.isolated (by decide) (by decide) (by decide))
  have p₂ := ftinBatchPose (v := v₁) (v' := v₂) x hc (E ++ D) hd
    (fun i => i = 1 ∨ i = 2) hED 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨true, .fwd, ftinVInner, by decide, u.inner, by decide⟩
  have p₃ := ftinSinglePose (v := v₂) (v' := v₃) x hc b 3 hb 3 4
    (by decide) (by decide) (by decide) (by decide)
    (ftinIsoAction 3 4 u.isolated (by decide) (by decide) (by decide))
  have p₄ := ftinBatchPose (v := v₃) (v' := v₄) x hc C hf (· = 4) hC 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨true, .fwd, ftinVInner, by decide, u.inner, by decide⟩
  have hend : ftinPose tag x v₄ = ftinPose tag (x + 1) v₀ := by
    have h : ∀ i : Fin 5, v₄ i = 1 + v₀ i := by decide
    funext j
    change x + v₄ (tag j) = (x + 1) + v₀ (tag j)
    rw [h, add_assoc]
  rw [← hend]
  simpa only [List.append_assoc] using ftinAppend p₁ (ftinAppend p₂ (ftinAppend p₃ p₄))

/-- Extracting the intermediate configurations and orientations from an activation path: from `h`, an `FTINPath` along `l` from `a` to `b`, there are sequences `p` of configurations and `o` of orientations with `p 0 = a`, `p l.length = b`, and for every `t < l.length`, `¬ Gathered (p t)` and `p (t + 1)` is `p t` updated at robot `l.get ⟨t, ht⟩` to `dest .none alg (p t) (o t) (l.get ⟨t, ht⟩)`. -/
private theorem ftinPathData {alg : RingProgram} {l : List (Fin alg.robots)}
    {a b : FTINConfig alg.robots} (h : FTINPath alg l a b) :
    ∃ (p : ℕ → FTINConfig alg.robots) (o : ℕ → Bool),
      p 0 = a ∧ p l.length = b ∧
      ∀ (t : ℕ) (ht : t < l.length), ¬ Gathered (p t) ∧
        p (t + 1) = Function.update (p t) (l.get ⟨t, ht⟩)
          (dest .none alg (p t) (o t) (l.get ⟨t, ht⟩)) := by
  induction h with
  | nil c =>
    exact ⟨fun _ => c, fun _ => true, rfl, rfl, fun _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | step o hm hn _ ih =>
    obtain ⟨p, os, hzero, hend, hstep⟩ := ih
    refine ⟨(fun | 0 => _ | t + 1 => p t), (fun | 0 => o | t + 1 => os t),
      rfl, hend, ?_⟩
    intro t ht
    cases t with
    | zero =>
      exact ⟨hn, hzero.trans hm⟩
    | succ t =>
      exact hstep t (Nat.lt_of_succ_lt_succ ht)

/-- The element of `l` at index `i` belongs to `l`. -/
private theorem ftinGetMem {α : Type*} (l : List α) (i : Fin l.length) : l.get i ∈ l := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change a ∈ a :: l
      simp
    · change l.get j ∈ a :: l
      exact List.mem_cons_of_mem _ (ih j)

/-- Every member `a` of `l` occurs at some index: there is `i : Fin l.length` with `l.get i = a`. -/
private theorem ftinGetOnto {α : Type*} {l : List α} {a : α} (h : a ∈ l) :
    ∃ i : Fin l.length, l.get i = a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with h | h
    · exact ⟨⟨0, Nat.succ_pos _⟩, h.symm⟩
    · obtain ⟨i, hi⟩ := ih h
      exact ⟨i.succ, hi⟩

private theorem ftinGetInjective {α : Type*} {l : List α} (h : l.Nodup) :
    Function.Injective l.get := by
  induction l with
  | nil => intro i; exact Fin.elim0 i
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro _
      rfl
    · intro he
      exfalso
      apply ha
      change a = l.get j at he
      rw [he]
      exact ftinGetMem l j
    · intro he
      exfalso
      apply ha
      change l.get i = a at he
      rw [← he]
      exact ftinGetMem l i
    · intro he
      exact congrArg Fin.succ (ih hl he)

private theorem ftinFinCongr {k l : ℕ} (h : k = l) (i : Fin k) :
    finCongr h i = ⟨i.val, h ▸ i.isLt⟩ := by
  cases h
  rfl

def ftinSchedule (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    ℕ → Set (Fin k) := fun t => {π ⟨t % k, Nat.mod_lt t hk⟩}

private theorem ftinScheduleAllowed (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (ftinSchedule k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [ftinSchedule, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [ftinSchedule, hj]

private theorem ftinClock {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (t + 1) % k = (t % k + 1) % k ∧
    (t + 1) / k = (t % k + 1) / k + t / k := by
  have h : t + 1 = (t % k + 1) + k * (t / k) := by
    have he := Nat.mod_add_div t k
    omega
  constructor
  · rw [h, Nat.add_comm (t % k + 1)]
    simp
  · rw [h]
    exact Nat.add_mul_div_left _ _ hk

private theorem ftinRun (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hfive : 3 ≤ 5) (start : (k : ℕ) → FTINConfig k)
    (hk : 0 < alg.robots) (word : List (Fin alg.robots)) (hnd : word.Nodup)
    (hall : ∀ j, j ∈ word) (c : ℕ → FTINConfig alg.robots)
    (hstart : c 0 = start alg.robots) (hp : ∀ n, FTINPath alg word (c n) (c (n + 1))) :
    ∃ e : Execution axes ⟨5, hfive, start⟩ alg, ¬ Gathers e.pos := by
  classical
  let φ : Fin word.length ≃ Fin alg.robots :=
    Equiv.ofBijective word.get ⟨ftinGetInjective hnd, fun j => ftinGetOnto (hall j)⟩
  have hlen : word.length = alg.robots := by simpa using Fintype.card_congr φ
  let π : Equiv.Perm (Fin alg.robots) := (finCongr hlen.symm).trans φ
  have hdata (n : ℕ) := ftinPathData (hp n)
  choose p o hpzero hpend hpstep using hdata
  let pos (t : ℕ) := p (t / alg.robots) (t % alg.robots)
  let turn (t : ℕ) := π ⟨t % alg.robots, Nat.mod_lt t hk⟩
  have hturn (t : ℕ) (ht : t % alg.robots < word.length) :
      turn t = word.get ⟨t % alg.robots, ht⟩ := by
    change word.get (finCongr hlen.symm ⟨t % alg.robots, Nat.mod_lt t hk⟩) = _
    rw [ftinFinCongr]
  have hnext (t : ℕ) : pos (t + 1) = p (t / alg.robots) (t % alg.robots + 1) := by
    obtain ⟨hmod, hdiv⟩ := ftinClock hk t
    dsimp only [pos]
    rw [hmod, hdiv]
    have ht := Nat.mod_lt t hk
    by_cases he : t % alg.robots + 1 = alg.robots
    · have hend := hpend (t / alg.robots)
      rw [hlen] at hend
      rw [he, Nat.mod_self, Nat.div_self (by omega), hpzero, hend, Nat.add_comm 1]
    · have hlt : t % alg.robots + 1 < alg.robots := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, zero_add]
  have hstep (t : ℕ) : pos (t + 1) = Function.update (pos t) (turn t)
      (dest .none alg (pos t) (o (t / alg.robots) (t % alg.robots)) (turn t)) := by
    have ht : t % alg.robots < word.length := hlen.symm ▸ Nat.mod_lt t hk
    rw [hnext, hturn t ht]
    exact (hpstep _ _ ht).2
  refine ⟨⟨pos, ftinSchedule alg.robots hk π, fun t _ => o (t / alg.robots) (t % alg.robots),
    ?_, ?_, ?_, ftinScheduleAllowed axes hs ho _ hk π⟩, ?_⟩
  · simpa [pos] using (hpzero 0).trans hstart
  · intro t j hj
    change j = turn t at hj
    subst j
    rw [hm, hstep, Function.update_self]
  · intro t j hj
    change j ≠ turn t at hj
    rw [hstep, Function.update_of_ne hj]
  · apply not_gathers_of_forall
    intro t
    exact (hpstep _ _ (hlen.symm ▸ Nat.mod_lt t hk)).1

noncomputable def ftinGroup {k : ℕ} (tag : Fin k → Fin 5) (i : Fin 5) : List (Fin k) :=
  (Finset.univ : Finset (Fin k)).toList.filter (fun j => decide (tag j = i))

private theorem ftinGroupMem {k : ℕ} (tag : Fin k → Fin 5) (i : Fin 5) (j : Fin k) :
    j ∈ ftinGroup tag i ↔ tag j = i := by
  simp [ftinGroup]

private theorem ftinGroupNodup {k : ℕ} (tag : Fin k → Fin 5) (i : Fin 5) :
    (ftinGroup tag i).Nodup := by
  exact (Finset.nodup_toList _).filter _

private theorem ftinAppendNodup {α : Type*} {l m : List α} (hl : l.Nodup) (hm : m.Nodup)
    (h : ∀ j, j ∈ l → j ∉ m) : (l ++ m).Nodup := by
  induction l with
  | nil => exact hm
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨?_, ih hl' (fun j hj => h j (by simp [hj]))⟩
    intro hj
    exact (List.mem_append.mp hj).elim ha (h a (by simp))

/-- **The 5-ring tower start, the pair robots step away: InnerNear** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_moveA_innerNear
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hEs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hI1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) (hI2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hw, start⟩
  change n = 5 at h5
  subst n
  obtain ⟨hall, ⟨a, d, had, ha, hd⟩, ⟨b, hb⟩, ⟨f, hf⟩⟩ := hn
  let s := start alg.robots
  change s a = 0 at ha
  change s d = 0 at hd
  change s b = 1 at hb
  change s f = 3 at hf
  have n01 : (0 : ZMod 5) ≠ 1 := by decide
  have n30 : (3 : ZMod 5) ≠ 0 := by decide
  have n31 : (3 : ZMod 5) ≠ 1 := by decide
  have hab : a ≠ b := by intro h; exact n01 (ha.symm.trans (by simpa [h] using hb))
  have hdb : d ≠ b := by intro h; exact n01 (hd.symm.trans (by simpa [h] using hb))
  have hfa : f ≠ a := by intro h; exact n30 (hf.symm.trans (by simpa [h] using ha))
  have hfb : f ≠ b := by intro h; exact n31 (hf.symm.trans (by simpa [h] using hb))
  let tag (j : Fin alg.robots) : Fin 5 :=
    if j = a then 0 else if j = b then 3 else if s j = 1 then 1 else if s j = 0 then 2 else 4
  have hA (j) : tag j = 0 ↔ j = a := by
    by_cases hj : j = a
    · simp [tag, hj]
    · simp [tag, hj]
      split_ifs <;> decide
  have hB (j) : tag j = 3 ↔ j = b := by
    by_cases hj : j = a
    · subst j
      simp [tag, hab]
    · by_cases hj' : j = b
      · subst j
        simp [tag, Ne.symm hab]
      · simp [tag, hj, hj']
        split_ifs <;> decide
  have hc (i : Fin 5) (hi : i ≠ 1) : ∃ j, tag j = i := by
    fin_cases i
    · exact ⟨a, (hA a).2 rfl⟩
    · exact (hi rfl).elim
    · exact ⟨d, by simp [tag, Ne.symm had, hdb, hd, n01]⟩
    · exact ⟨b, (hB b).2 rfl⟩
    · exact ⟨f, by simp [tag, hfa, hfb, hf, n31, n30]⟩
  have hinit : ftinPose tag 0 ![0, 1, 0, 1, 3] = s := by
    funext j
    by_cases hj : j = a
    · subst j
      simp [ftinPose, (hA a).2 rfl, ha]
    · by_cases hj' : j = b
      · subst j
        simp [ftinPose, (hB b).2 rfl, hb]
      · rcases hall j with h | h | h <;> change s j = _ at h <;>
          simp [ftinPose, tag, hj, hj', h, n01, n30, n31]
  let E := ftinGroup tag 1
  let D := ftinGroup tag 2
  let C := ftinGroup tag 4
  have hE (j) : j ∈ E ↔ tag j = 1 := ftinGroupMem tag 1 j
  have hD (j) : j ∈ D ↔ tag j = 2 := ftinGroupMem tag 2 j
  have hC (j) : j ∈ C ↔ tag j = 4 := ftinGroupMem tag 4 j
  have hnE : E.Nodup := ftinGroupNodup tag 1
  have hnD : D.Nodup := ftinGroupNodup tag 2
  have hnC : C.Nodup := ftinGroupNodup tag 4
  have hnED : (E ++ D).Nodup := by
    apply ftinAppendNodup hnE hnD
    intro j hj hj'
    exact (by decide : (1 : Fin 5) ≠ 2) (((hE j).1 hj).symm.trans ((hD j).1 hj'))
  let word := [a] ++ E ++ D ++ [b] ++ C
  have hnword : word.Nodup := by
    simp only [word, List.append_assoc]
    refine ftinAppendNodup (l := [a]) (by simp) (ftinAppendNodup hnE
      (ftinAppendNodup hnD (ftinAppendNodup (l := [b]) (by simp) hnC ?_) ?_) ?_) ?_
    all_goals
      intro j hj hj'
      simp only [List.mem_append, List.mem_singleton, hE, hD, hC, ← hA j, ← hB j] at hj hj'
      revert hj hj'
      generalize tag j = i
      fin_cases i <;> simp
  have hword (j) : j ∈ word := by
    simp only [word, List.mem_append, List.mem_singleton, hE, hD, hC, ← hA j, ← hB j]
    generalize tag j = i
    fin_cases i <;> simp
  have hED (j) : j ∈ E ++ D ↔ tag j = 1 ∨ tag j = 2 := by
    simp only [List.mem_append, hE, hD]
  have u : FTINRule alg := ⟨h1, h3, hEs, hI2⟩
  let c : ℕ → FTINConfig alg.robots
    | 0 => ftinPose tag 0 ![0, 1, 0, 1, 3]
    | t + 1 => ftinPose tag (4 + (t : ZMod 5)) ![0, 2, 2, 3, 0]
  have hpath (t) : FTINPath alg word (c t) (c (t + 1)) := by
    cases t with
    | zero =>
      simpa [c, word] using ftinFirstEpoch u hc a b hA hB E D C hnE hnD hnC hE hD hC
    | succ t =>
      have hx : 4 + ((t + 1 : ℕ) : ZMod 5) = (4 + (t : ZMod 5)) + 1 := by
        rw [Nat.cast_succ, add_assoc]
      change FTINPath alg word (ftinPose tag (4 + (t : ZMod 5)) ![0, 2, 2, 3, 0])
        (ftinPose tag (4 + ((t + 1 : ℕ) : ZMod 5)) ![0, 2, 2, 3, 0])
      rw [hx]
      exact ftinRotatingEpoch u hc a b hA hB E D C hnED hnC hED hC _
  exact ftinRun axes hm hs ho alg hw start (Nat.zero_lt_of_lt a.isLt)
    word hnword hword c hinit hpath

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
