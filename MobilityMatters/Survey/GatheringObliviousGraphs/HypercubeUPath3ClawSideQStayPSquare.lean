module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, claw leaf sideways, claw centre stays; P4 endpoint: the endpoint robot closes the square

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1465 (`path3_bad_clawSide_qStay`, `HypercubeUPath3ClawSideQStay.lean`).  Path
`x = flipR y a`, `y`, `z = flipR y b`; the endpoint stays (`hE`), the centre moves along
`e ∉ {a, b}` (`hC`), a lone star leaf leaves the cube along `f` (`hL`), a claw leaf moves along
`b` or `e` (`hK`), the claw centre stays (`hQ`).  `hP` is the rule's answer for an endpoint robot
of the path `P4 = flipR y e, y, flipR y b, flipR (flipR y b) a` (directions `e, b, a`; robot at
the endpoint `flipR (flipR y b) a`, frame `1`), the configuration a claw leaf's sideways move creates: the endpoint robot moves along `b` to `flipR y a`, closing the square `y, y+b, y+a+b, y+a`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawSide_qStay_pSquare` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawSideQStayPSquare

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A node of the hypercube of dimension `d`, written as a word `Fin d → Bool` (one bit per coordinate). -/
abbrev psWord (d : ℕ) := Fin d → Bool

/-- Flipping the coordinate `i` of the word `p` twice returns `p`: `flipR (flipR p i) i = p`. -/
private theorem psFlipTwice {d : ℕ} (p : psWord d) (i : Fin d) :
    flipR (flipR p i) i = p := by
  funext l
  simp only [flipR]
  cases p l <;> cases (decide (l = i)) <;> rfl

/-- Flips of two coordinates `i` and `j` of the word `p` commute: `flipR (flipR p i) j = flipR (flipR p j) i`. -/
private theorem psFlipComm {d : ℕ} (p : psWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  simp only [flipR]
  cases p l <;> cases (decide (l = i)) <;> cases (decide (l = j)) <;> rfl

/-- Flipping the coordinate `i` changes the word: `p ≠ flipR p i`. Used to show two robots sit on different nodes. -/
private theorem psFlipNe {d : ℕ} (p : psWord d) (i : Fin d) : p ≠ flipR p i := by
  intro h
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp] at hi

/-- With multiplicity `.none`, the view `hview .none c p σ` of the robots `c` from the node `p` in the frame `σ` maps each node `z` to `1` if some robot `c j` stands at `hframe p σ z`, and to `0` otherwise. -/
private theorem psViewNone {d k : ℕ} (c : Fin k → psWord d) (p : psWord d)
    (σ : Equiv.Perm (Fin d)) (z : psWord d) :
    hview .none c p σ z = if ∃ j, c j = hframe p σ z then 1 else 0 := by
  show min (hcount c (hframe p σ z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have : 0 < (Finset.univ.filter (fun r => c r = hframe p σ z)).card :=
      Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    omega
  · have : Finset.univ.filter (fun r => c r = hframe p σ z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [this]

/-- Two configurations `c` and `c'` with the same set of occupied nodes (hypothesis `h`) give the same view `hview .none` from `p` in the frame `σ`, even if they have different numbers of robots `k` and `k'`. -/
private theorem psViewOcc {d k k' : ℕ} (c : Fin k → psWord d) (c' : Fin k' → psWord d)
    (p : psWord d) (σ : Equiv.Perm (Fin d))
    (h : ∀ w, (∃ j, c j = w) ↔ (∃ j, c' j = w)) :
    hview .none c p σ = hview .none c' p σ := by
  funext z
  rw [psViewNone, psViewNone]
  exact if_congr (h _) rfl rfl

/-- The map on words `p ↦ q + (y + p)∘σ⁻¹` (coordinatewise xor): it sends `y` to `q` and relabels the coordinates by `σ`. -/
def psAffine {d : ℕ} (σ : Equiv.Perm (Fin d)) (y q p : psWord d) : psWord d :=
  fun i => xor (q i) (xor (y (σ.symm i)) (p (σ.symm i)))

/-- The map `psAffine σ y q` sends `y` to `q`. -/
private theorem psAffineSelf {d : ℕ} (σ : Equiv.Perm (Fin d)) (y q : psWord d) :
    psAffine σ y q y = q := by
  funext i
  simp only [psAffine]
  cases q i <;> cases y (σ.symm i) <;> rfl

/-- Xor with a fixed bit `x` is injective on `Bool`. -/
private theorem psXorInjective (x : Bool) : Function.Injective (fun v : Bool => xor x v) := by
  intro v w h
  cases x <;> cases v <;> cases w <;> first | rfl | cases h

/-- The map `psAffine σ y q` is injective on words. -/
private theorem psAffineInjective {d : ℕ} (σ : Equiv.Perm (Fin d)) (y q : psWord d) :
    Function.Injective (psAffine σ y q) := by
  intro v w h
  funext i
  have hi := congrFun h (σ i)
  simp only [psAffine, Equiv.symm_apply_apply] at hi
  exact psXorInjective _ (psXorInjective _ hi)

/-- `psAffine σ y q` carries the frame move of `p` by `z` in the frame `σ` to the frame move of `p` by `z` in the identity frame `1`: `hframe (psAffine σ y q p) σ z = psAffine σ y q (hframe p 1 z)`. -/
private theorem psAffineFrame {d : ℕ} (σ : Equiv.Perm (Fin d)) (y q p z : psWord d) :
    hframe (psAffine σ y q p) σ z = psAffine σ y q (hframe p 1 z) := by
  funext i
  change xor (xor (q i) (xor (y (σ.symm i)) (p (σ.symm i)))) (z (σ.symm i)) =
    xor (q i) (xor (y (σ.symm i)) (xor (p (σ.symm i)) (z (σ.symm i))))
  cases q i <;> cases y (σ.symm i) <;> cases p (σ.symm i) <;> cases z (σ.symm i) <;> rfl

/-- The destination of the robot at `p` in the frame `σ` when the rule answers `some j` is `p` with the coordinate `σ j` flipped: `hdest p σ (some j) = flipR p (σ j)`. -/
private theorem psDestSome {d : ℕ} (p : psWord d) (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p σ (some j) = flipR p (σ j) := by
  funext i
  have hi : σ.symm i = j ↔ i = σ j := by
    constructor
    · intro h
      rw [← h, σ.apply_symm_apply]
    · intro h
      rw [h, σ.symm_apply_apply]
  simp [hdest, hframe, unitW, flipR, hi]

/-- The affine map `psAffine σ y q` sends a coordinate flip of `p` to the corresponding flip of the image: flipping coordinate `j` of `p` and then applying `psAffine σ y q` is the same as applying `psAffine σ y q` first and then flipping coordinate `σ j`. -/
private theorem psAffineFlip {d : ℕ} (σ : Equiv.Perm (Fin d)) (y q p : psWord d)
    (j : Fin d) : psAffine σ y q (flipR p j) = flipR (psAffine σ y q p) (σ j) := by
  change psAffine σ y q (hframe p 1 (unitW j)) = _
  rw [← psAffineFrame]
  exact psDestSome _ _ _

/-- If hypothesis `h` says that the occupied nodes of `c'` are exactly the `psAffine σ y q`-images of the occupied nodes of `c`, then the multiplicity-free view `hview .none c'` from the node `psAffine σ y q p` in the frame `σ` equals the view `hview .none c` from `p` in the identity frame `1`. -/
private theorem psViewAffine {d k k' : ℕ} (σ : Equiv.Perm (Fin d)) (y q : psWord d)
    (c : Fin k → psWord d) (c' : Fin k' → psWord d) (p : psWord d)
    (h : ∀ w, (∃ j, c' j = w) ↔ (∃ j, psAffine σ y q (c j) = w)) :
    hview .none c' (psAffine σ y q p) σ = hview .none c p 1 := by
  funext z
  rw [psViewNone, psViewNone, psAffineFrame]
  refine if_congr ?_ rfl rfl
  rw [h]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, psAffineInjective σ y q hj⟩,
    fun ⟨j, hj⟩ => ⟨j, congrArg (psAffine σ y q) hj⟩⟩

/-- For a function `F`, some entry of the three-entry vector `![x, y, z]` has `F`-image equal to `w` if and only if `F x = w`, `F y = w`, or `F z = w`. -/
private theorem psOccMapThree {α β : Type*} (F : α → β) (x y z : α) (w : β) :
    (∃ j, F ((![x, y, z] : Fin 3 → α) j) = w) ↔ F x = w ∨ F y = w ∨ F z = w := by
  constructor
  · rintro ⟨j, h⟩
    fin_cases j
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- For a function `F`, some entry of the four-entry vector `![x, y, z, v]` has `F`-image equal to `w` if and only if `F x = w`, `F y = w`, `F z = w`, or `F v = w`. -/
private theorem psOccMapFour {α β : Type*} (F : α → β) (x y z v : α) (w : β) :
    (∃ j, F ((![x, y, z, v] : Fin 4 → α) j) = w) ↔
      F x = w ∨ F y = w ∨ F z = w ∨ F v = w := by
  constructor
  · rintro ⟨j, h⟩
    fin_cases j
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

/-- Some entry of the three-entry vector `![x, y, z]` equals `w` if and only if `x = w`, `y = w`, or `z = w`. -/
private theorem psOccThree {α : Type*} (x y z w : α) :
    (∃ j, (![x, y, z] : Fin 3 → α) j = w) ↔ x = w ∨ y = w ∨ z = w :=
  psOccMapThree id x y z w

/-- Some entry of the four-entry vector `![x, y, z, v]` equals `w` if and only if `x = w`, `y = w`, `z = w`, or `v = w`. -/
private theorem psOccFour {α : Type*} (x y z v w : α) :
    (∃ j, (![x, y, z, v] : Fin 4 → α) j = w) ↔ x = w ∨ y = w ∨ z = w ∨ v = w :=
  psOccMapFour id x y z v w

/-- The robot activated at time `t` in the cyclic four-robot schedule: `t % 4`, read as an element of `Fin 4`. -/
def psActive (t : ℕ) : Fin 4 := ⟨t % 4, by omega⟩

open MobilityMatters.Schedule in
/-- The round schedule that activates exactly the single robot `psActive t` at each time `t`. -/
def psSchedule : RoundSchedule (Fin 4) := fun t => {psActive t}

open MobilityMatters.Schedule in
/-- `psSchedule` is allowed by the scheduler of `Models.axes_hypercube_rr`: it activates one robot per round and cycles through all four robots. -/
private theorem psScheduleOk :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order psSchedule := by
  show IsSequential psSchedule ∧ RoundRobin psSchedule
  refine ⟨⟨fun t => ⟨psActive t, rfl⟩, fun j t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨4 * t + j.val, by omega, ?_⟩
    change j ∈ ({psActive (4 * t + j.val)} : Set (Fin 4))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    change j.val = (4 * t + j.val) % 4
    have := j.isLt
    omega
  · change ({psActive t} : Set (Fin 4)) = {j}
    rw [show psActive t = j from Fin.ext hj]

/-- The activation order starting at time `s`: `psOrder s i` is the robot `psActive (s + i.val)` activated `i` steps after `s`. -/
def psOrder (s : ℕ) : Equiv.Perm (Fin 4) where
  toFun i := psActive (s + i.val)
  invFun j := psActive (j.val + 4 - s % 4)
  left_inv i := by
    apply Fin.ext
    change ((s + i.val) % 4 + 4 - s % 4) % 4 = i.val
    have hi := i.isLt
    rw [Nat.add_mod s i.val 4, Nat.mod_eq_of_lt hi]
    omega
  right_inv j := by
    apply Fin.ext
    change (s + (j.val + 4 - s % 4) % 4) % 4 = j.val
    have hj := j.isLt
    rw [Nat.add_mod s _ 4, Nat.mod_mod]
    omega

/-- Reindexes the four entries of `v` by `psOrder s`: the entry `psPlace s v (psOrder s i)` is `v i`, so role `i` is placed at the robot activated `i` steps after `s`. -/
def psPlace {α : Type*} (s : ℕ) (v : Fin 4 → α) : Fin 4 → α :=
  fun j => v ((psOrder s).symm j)

/-- Placing `v` by `psOrder s` puts the `i`-th entry of `v` at the position `psOrder s i`: `psPlace s v (psOrder s i) = v i`. -/
private theorem psPlaceApply {α : Type*} (s : ℕ) (v : Fin 4 → α) (i : Fin 4) :
    psPlace s v (psOrder s i) = v i := by
  simp only [psPlace, Equiv.symm_apply_apply]

/-- Reindexing `v` by `psPlace s` does not change which values occur: some entry of `psPlace s v` equals `w` if and only if some entry of `v` equals `w`. -/
private theorem psPlaceOcc {α : Type*} (s : ℕ) (v : Fin 4 → α) (w : α) :
    (∃ j, psPlace s v j = w) ↔ (∃ j, v j = w) := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨(psOrder s).symm j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨psOrder s j, (psPlaceApply s v j).trans hj⟩

/-- One step of the rule `u` at time `t` from `c` to `c'` in the frame `σ`: the robot `psActive t` moves to `hdest (c (psActive t)) σ (u.move d (hview .none c (c (psActive t)) σ))`, and every robot `j ≠ psActive t` stays at `c j`. -/
def psStep {d : ℕ} (u : HRule) (t : ℕ) (c c' : Fin 4 → psWord d)
    (σ : Equiv.Perm (Fin d)) : Prop :=
  c' (psActive t) = hdest (c (psActive t)) σ
      (u.move d (hview .none c (c (psActive t)) σ)) ∧
    ∀ j, j ≠ psActive t → c' j = c j

/-- If role `i` of `v` moves to `v' i` as `hdest (v i) σ` of `u.move` on the view from `v i` in frame `σ`, and every other role `j ≠ i` stays, then placing both configurations by `psPlace s` gives a `psStep` of `u` at time `s + i.val`, with `psOrder s i` as the active robot. -/
private theorem psStepPlace {d : ℕ} {u : HRule} {v v' : Fin 4 → psWord d}
    {σ : Equiv.Perm (Fin d)} (s : ℕ) (i : Fin 4)
    (h : v' i = hdest (v i) σ (u.move d (hview .none v (v i) σ)))
    (hi : ∀ j, j ≠ i → v' j = v j) :
    psStep u (s + i.val) (psPlace s v) (psPlace s v') σ := by
  have hv := psViewOcc (psPlace s v) v (v i) σ (psPlaceOcc s v)
  have ha : psOrder s i = psActive (s + i.val) := rfl
  refine ⟨?_, ?_⟩
  · rw [← ha, psPlaceApply, psPlaceApply, hv]
    exact h
  · intro j hj
    obtain ⟨r, rfl⟩ := (psOrder s).surjective j
    rw [psPlaceApply, psPlaceApply]
    exact hi r (fun he => hj (by rw [he, ha]))

/-- A configuration `c` with two robots `i` and `j` on different nodes, `c i ≠ c j`, is not `Gathered`. -/
private theorem psUnequal {k : ℕ} {α : Type*} {c : Fin k → α} (i j : Fin k)
    (h : c i ≠ c j) : ¬ Gathered c := by
  intro hg
  first
  | obtain ⟨p, hp⟩ := hg
    exact h ((hp i).trans (hp j).symm)
  | obtain ⟨p, hp⟩ := hg
    exact h ((hp i).symm.trans (hp j))
  | exact h (hg i j)

/-- If two roles `i` and `j` of `v` are on different values, `v i ≠ v j`, then the placed configuration `psPlace s v` is not `Gathered`. -/
private theorem psPlaceUnequal {α : Type*} {v : Fin 4 → α} (s : ℕ) (i j : Fin 4)
    (h : v i ≠ v j) : ¬ Gathered (psPlace s v) :=
  psUnequal (psOrder s i) (psOrder s j) (by simpa only [psPlaceApply] using h)

/-- If `pos` is a trajectory in dimension `d` (with `hd : 1 ≤ d`) in which every step `pos t → pos (t + 1)` is a `psStep` of `u` for some frame (hypothesis `hs`), and no `pos t` is `Gathered` (hypothesis `hn`), then `u` does not `hSolves` the instance of `Models.axes_hypercube_rr` of dimension `d` with four robots starting at `pos 0`. -/
private theorem psRefute {d : ℕ} (hd : 1 ≤ d) (u : HRule) (pos : ℕ → Fin 4 → psWord d)
    (hs : ∀ t, ∃ σ, psStep u t (pos t) (pos (t + 1)) σ)
    (hn : ∀ t, ¬ Gathered (pos t)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 4, by decide, pos 0⟩ := by
  classical
  let run : HExecution Models.axes_hypercube_rr ⟨d, hd, 4, by decide, pos 0⟩ u :=
    { pos := pos
      active := psSchedule
      frame := fun t _ => Classical.choose (hs t)
      start := rfl
      step_active := by
        intro t j hj
        have he : j = psActive t := hj
        subst j
        exact (Classical.choose_spec (hs t)).1
      step_idle := by
        intro t j hj
        exact (Classical.choose_spec (hs t)).2 j hj
      sched := psScheduleOk }
  intro h
  exact not_gathers_of_forall hn (h.2 run)

/-- A block: a base word `B.1 : psWord d` together with a coordinate permutation `B.2 : Equiv.Perm (Fin d)` relabelling the directions `a`, `b` and `e`. -/
abbrev psBlock (d : ℕ) := psWord d × Equiv.Perm (Fin d)

-- In activation order the roles are centre, moving leaf, far leaf, and next centre.
/-- The claw configuration for directions `a`, `b` and `e` relative to the block `B`, in activation order: centre `B.1`, then the leaves `flipR B.1 (B.2 a)`, `flipR B.1 (B.2 e)` and `flipR B.1 (B.2 b)`. -/
def psClaw {d : ℕ} (a b e : Fin d) (B : psBlock d) : Fin 4 → psWord d :=
  ![B.1, flipR B.1 (B.2 a), flipR B.1 (B.2 e), flipR B.1 (B.2 b)]

/-- The three-node path configuration for directions `a`, `b` and `e` relative to the block `B`, in activation order: `B.1`, the far endpoint `flipR (flipR B.1 (B.2 b)) (B.2 a)`, then `flipR B.1 (B.2 e)` and `flipR B.1 (B.2 b)`. -/
def psPath {d : ℕ} (a b e : Fin d) (B : psBlock d) : Fin 4 → psWord d :=
  ![B.1, flipR (flipR B.1 (B.2 b)) (B.2 a), flipR B.1 (B.2 e), flipR B.1 (B.2 b)]

/-- The configuration after the third role moves along `B.2 b`: `B.1`, `flipR (flipR B.1 (B.2 b)) (B.2 a)`, `flipR (flipR B.1 (B.2 b)) (B.2 e)`, and `flipR B.1 (B.2 b)`. -/
def psAfter {d : ℕ} (a b e : Fin d) (B : psBlock d) : Fin 4 → psWord d :=
  ![B.1, flipR (flipR B.1 (B.2 b)) (B.2 a), flipR (flipR B.1 (B.2 b)) (B.2 e),
    flipR B.1 (B.2 b)]

/-- The coordinate permutation cycling the three directions `a`, `b` and `e`: `(Equiv.swap a b).trans (Equiv.swap a e)`, sending `a ↦ b`, `b ↦ e` and `e ↦ a` when they are pairwise distinct. -/
def psCycle {d : ℕ} (a b e : Fin d) : Equiv.Perm (Fin d) :=
  (Equiv.swap a b).trans (Equiv.swap a e)

/-- When `a`, `b` and `e` are pairwise distinct (`hab : a ≠ b`, `hea : e ≠ a`, `heb : e ≠ b`), `psCycle a b e` sends `a` to `b`, `b` to `e` and `e` to `a`. -/
private theorem psCycleSpec {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a)
    (heb : e ≠ b) : psCycle a b e a = b ∧ psCycle a b e b = e ∧ psCycle a b e e = a := by
  simp [psCycle, Equiv.trans_apply, Equiv.swap_apply_def, hab, hab.symm, hea, hea.symm,
    heb, heb.symm]

def psAdvance {d : ℕ} (a b e : Fin d) (B : psBlock d) : psBlock d :=
  (flipR B.1 (B.2 b), (psCycle a b e).trans B.2)

private theorem psPlaceAdvance {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a)
    (heb : e ≠ b) (s : ℕ) (B : psBlock d) :
    psPlace (s + 3) (psClaw a b e (psAdvance a b e B)) = psPlace s (psAfter a b e B) := by
  obtain ⟨ha, hb, he⟩ := psCycleSpec hab hea heb
  funext j
  obtain ⟨i, rfl⟩ := (psOrder (s + 3)).surjective j
  have hi : psOrder (s + 3) i = psOrder s (psActive (3 + i.val)) := by
    apply Fin.ext
    change (s + 3 + i.val) % 4 = (s + (3 + i.val) % 4) % 4
    rw [Nat.add_assoc, Nat.add_mod s (3 + i.val) 4,
      Nat.add_mod s ((3 + i.val) % 4) 4, Nat.mod_mod]
  rw [psPlaceApply, hi, psPlaceApply]
  simp only [psClaw, psAfter, psAdvance, Equiv.trans_apply, ha, hb, he, psFlipTwice]
  fin_cases i <;> rfl

private theorem psCentreStep {d : ℕ} (u : HRule) (y : psWord d) (a b e : Fin d)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = none)
    (s : ℕ) (q : psWord d) (σ : Equiv.Perm (Fin d)) :
    psStep u s (psPlace s (psClaw a b e (q, σ))) (psPlace s (psClaw a b e (q, σ))) σ := by
  have hv := psViewAffine σ y q (![y, flipR y a, flipR y b, flipR y e])
    (psClaw a b e (q, σ)) y (by
      intro w
      simp only [psClaw, psOccFour, psOccMapFour, psAffineFlip, psAffineSelf]
      tauto)
  rw [psAffineSelf] at hv
  refine psStepPlace s 0 ?_ (fun _ _ => rfl)
  change q = hdest q σ (u.move d (hview .none (psClaw a b e (q, σ)) q σ))
  rw [hv, hQ]
  rfl

def psLeafPerm {d : ℕ} (b e g : Fin d) (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin d) :=
  if g = b then σ else (Equiv.swap b e).trans σ

private theorem psLeafStep {d : ℕ} (u : HRule) (y : psWord d) {a b e g : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) (hg : g = b ∨ g = e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (s : ℕ) (q : psWord d) (σ : Equiv.Perm (Fin d)) :
    psStep u (s + 1) (psPlace s (psClaw a b e (q, σ))) (psPlace s (psPath a b e (q, σ)))
      (psLeafPerm b e g σ) := by
  let τ := psLeafPerm b e g σ
  have ha : τ a = σ a := by
    by_cases h : g = b <;>
      simp [τ, psLeafPerm, h, Equiv.trans_apply, Equiv.swap_apply_def, hab, hea.symm]
  have hm : τ g = σ b := by
    rcases hg with rfl | rfl <;>
      simp [τ, psLeafPerm, heb, Equiv.trans_apply, Equiv.swap_apply_def]
  have hv := psViewAffine τ y q (![flipR y a, y, flipR y b, flipR y e])
    (psClaw a b e (q, σ)) (flipR y a) (by
      intro w
      simp only [psClaw, psOccFour, psOccMapFour, psAffineFlip, psAffineSelf, ha]
      rcases hg with rfl | rfl <;>
        simp [τ, psLeafPerm, heb, heb.symm, Equiv.trans_apply, Equiv.swap_apply_def] <;> tauto)
  rw [psAffineFlip, psAffineSelf, ha] at hv
  refine psStepPlace s 1 ?_ ?_
  · change flipR (flipR q (σ b)) (σ a) = hdest (flipR q (σ a)) τ
      (u.move d (hview .none (psClaw a b e (q, σ)) (flipR q (σ a)) τ))
    rw [hv, hK, psDestSome, hm]
    exact psFlipComm q (σ b) (σ a)
  · intro j hj
    fin_cases j <;> first | rfl | exact (hj rfl).elim

private theorem psFarStep {d : ℕ} (u : HRule) (y : psWord d) {a b e : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hP : u.move d (hview .none ![flipR y e, y, flipR y b, flipR (flipR y b) a]
      (flipR (flipR y b) a) 1) = some b)
    (s : ℕ) (q : psWord d) (σ : Equiv.Perm (Fin d)) :
    psStep u (s + 2) (psPlace s (psPath a b e (q, σ))) (psPlace s (psAfter a b e (q, σ)))
      ((Equiv.swap a e).trans σ) := by
  let τ := (Equiv.swap a e).trans σ
  have ha : τ a = σ e := by simp [τ, Equiv.trans_apply, Equiv.swap_apply_def]
  have hb : τ b = σ b := by
    simp [τ, Equiv.trans_apply, Equiv.swap_apply_def, hab.symm, heb.symm]
  have he : τ e = σ a := by simp [τ, Equiv.trans_apply, Equiv.swap_apply_def, hea]
  have hv := psViewAffine τ y (flipR q (σ b))
    (![flipR y e, y, flipR y b, flipR (flipR y b) a]) (psPath a b e (q, σ))
    (flipR (flipR y b) a) (by
      intro w
      simp only [psPath, psOccFour, psOccMapFour, psAffineFlip, psAffineSelf, ha, hb, he,
        psFlipTwice]
      tauto)
  simp only [psAffineFlip, psAffineSelf, ha, hb, psFlipTwice] at hv
  refine psStepPlace s 2 ?_ ?_
  · change flipR (flipR q (σ b)) (σ e) = hdest (flipR q (σ e)) τ
      (u.move d (hview .none (psPath a b e (q, σ)) (flipR q (σ e)) τ))
    rw [hv, hP, psDestSome, hb]
    exact psFlipComm q (σ b) (σ e)
  · intro j hj
    fin_cases j <;> first | rfl | exact (hj rfl).elim

def psBlocks {d : ℕ} (a b e : Fin d) (B : psBlock d) : ℕ → psBlock d
  | 0 => B
  | n + 1 => psAdvance a b e (psBlocks a b e B n)

def psRun {d : ℕ} (a b e : Fin d) (st : Fin 4 → psWord d) (B : psBlock d)
    (t : ℕ) : Fin 4 → psWord d :=
  if t < 2 then st else
    let n := (t - 2) / 3
    let current := psBlocks a b e B n
    psPlace (2 + 3 * n)
      (if (t - 2) % 3 = 2 then psPath a b e current else psClaw a b e current)

private theorem psRunBlock {d : ℕ} (a b e : Fin d) (st : Fin 4 → psWord d)
    (B : psBlock d) (n : ℕ) (r : Fin 3) :
    psRun a b e st B (2 + 3 * n + r.val) =
      psPlace (2 + 3 * n) (if r.val = 2 then psPath a b e (psBlocks a b e B n)
        else psClaw a b e (psBlocks a b e B n)) := by
  have hr := r.isLt
  have ht : ¬ 2 + 3 * n + r.val < 2 := by omega
  have hn : (2 + 3 * n + r.val - 2) / 3 = n := by omega
  have hm : (2 + 3 * n + r.val - 2) % 3 = r.val := by omega
  rw [psRun, if_neg ht, hn, hm]

private theorem psTimeCases (t : ℕ) (ht : 2 ≤ t) :
    ∃ n : ℕ, t = 2 + 3 * n ∨ t = 2 + 3 * n + 1 ∨ t = 2 + 3 * n + 2 := by
  refine ⟨(t - 2) / 3, ?_⟩
  omega

/-- The P4 endpoint robot: the endpoint robot moves along `b` to `flipR y a`, closing the square `y, y+b, y+a+b, y+a`. -/
theorem path3_bad_clawSide_qStay_pSquare (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (g : Fin d) (hg : g = b ∨ g = e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = none)
    (hP : u.move d (hview .none ![flipR y e, y, flipR y b, flipR (flipR y b) a] (flipR (flipR y b) a) 1) = some b) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  let st : Fin 4 → psWord d := ![flipR y a, y, y, flipR y b]
  let σ₀ := (psCycle a b e).trans (Equiv.swap e f)
  let B := psBlocks a b e (y, σ₀)
  let pos := psRun a b e st (y, σ₀)
  have hzero : pos 0 = st := rfl
  have hone : pos 1 = st := rfl
  have hc₀ (n : ℕ) : pos (2 + 3 * n) = psPlace (2 + 3 * n) (psClaw a b e (B n)) :=
    psRunBlock a b e st (y, σ₀) n 0
  have hc₁ (n : ℕ) : pos (2 + 3 * n + 1) = psPlace (2 + 3 * n) (psClaw a b e (B n)) :=
    psRunBlock a b e st (y, σ₀) n 1
  have hp₂ (n : ℕ) : pos (2 + 3 * n + 2) = psPlace (2 + 3 * n) (psPath a b e (B n)) :=
    psRunBlock a b e st (y, σ₀) n 2
  have htwo : pos 2 = ![flipR y a, flipR y f, y, flipR y b] := by
    rw [show pos 2 = psPlace 2 (psClaw a b e (y, σ₀)) from hc₀ 0]
    obtain ⟨ha, hb, he⟩ := psCycleSpec hab hea heb
    have ha₀ : σ₀ a = b := by
      simp [σ₀, Equiv.trans_apply, ha, Equiv.swap_apply_def, heb.symm, hfb.symm]
    have hb₀ : σ₀ b = f := by
      simp [σ₀, Equiv.trans_apply, hb, Equiv.swap_apply_def]
    have he₀ : σ₀ e = a := by
      simp [σ₀, Equiv.trans_apply, he, Equiv.swap_apply_def, hea.symm, hfa.symm]
    simp only [psClaw, ha₀, hb₀, he₀]
    funext j
    fin_cases j <;> rfl
  have hfirst : psStep u 0 st st 1 := by
    have hv := psViewOcc st (![flipR y a, y, flipR y b]) (flipR y a) 1 (by
      intro w
      simp only [st, psOccFour, psOccThree]
      tauto)
    refine ⟨?_, fun _ _ => rfl⟩
    change flipR y a = hdest (flipR y a) 1 (u.move d (hview .none st (flipR y a) 1))
    rw [hv, hE]
    rfl
  have hsecond : psStep u 1 st (![flipR y a, flipR y f, y, flipR y b]) (Equiv.swap e f) := by
    let τ := Equiv.swap e f
    have ha : τ a = a := by simp [τ, Equiv.swap_apply_def, hea.symm, hfa.symm]
    have hb : τ b = b := by simp [τ, Equiv.swap_apply_def, heb.symm, hfb.symm]
    have he : τ e = f := by simp [τ, Equiv.swap_apply_def]
    have hv := psViewAffine τ y y (![flipR y a, y, flipR y b]) st y (by
      intro w
      simp only [st, psOccFour, psOccMapThree, psAffineFlip, psAffineSelf, ha, hb]
      tauto)
    rw [psAffineSelf] at hv
    refine ⟨?_, ?_⟩
    · change flipR y f = hdest y τ (u.move d (hview .none st y τ))
      rw [hv, hC, psDestSome, he]
    · intro j hj
      fin_cases j <;> first | rfl | exact (hj rfl).elim
  have hs : ∀ t, ∃ σ, psStep u t (pos t) (pos (t + 1)) σ := by
    intro t
    by_cases h₀ : t = 0
    · subst t
      exact ⟨1, hfirst⟩
    by_cases h₁ : t = 1
    · subst t
      rw [hone, htwo]
      exact ⟨Equiv.swap e f, hsecond⟩
    obtain ⟨n, rfl | rfl | rfl⟩ := psTimeCases t (by omega)
    · rw [hc₀ n, hc₁ n]
      exact ⟨(B n).2, psCentreStep u y a b e hQ (2 + 3 * n) (B n).1 (B n).2⟩
    · change ∃ σ, psStep u (2 + 3 * n + 1) (pos (2 + 3 * n + 1)) (pos (2 + 3 * n + 2)) σ
      rw [hc₁ n, hp₂ n]
      exact ⟨_, psLeafStep u y hab hea heb hg hK (2 + 3 * n) (B n).1 (B n).2⟩
    · have ht : 2 + 3 * n + 2 + 1 = 2 + 3 * (n + 1) := by omega
      rw [hp₂ n, ht, hc₀ (n + 1)]
      have hnext : psPlace (2 + 3 * (n + 1)) (psClaw a b e (B (n + 1))) =
          psPlace (2 + 3 * n) (psAfter a b e (B n)) := by
        calc
          _ = psPlace (2 + 3 * n + 3) (psClaw a b e (psAdvance a b e (B n))) := by
            rw [show 2 + 3 * (n + 1) = 2 + 3 * n + 3 by omega]
            rfl
          _ = _ := psPlaceAdvance hab hea heb (2 + 3 * n) (B n)
      rw [hnext]
      exact ⟨_, psFarStep u y hab hea heb hP (2 + 3 * n) (B n).1 (B n).2⟩
  have hn : ∀ t, ¬ Gathered (pos t) := by
    intro t
    by_cases h₀ : t = 0
    · rw [h₀, hzero]
      exact psUnequal 1 0 (psFlipNe y a)
    by_cases h₁ : t = 1
    · rw [h₁, hone]
      exact psUnequal 1 0 (psFlipNe y a)
    obtain ⟨n, rfl | rfl | rfl⟩ := psTimeCases t (by omega)
    · rw [hc₀ n]
      exact psPlaceUnequal (2 + 3 * n) 0 1 (psFlipNe (B n).1 ((B n).2 a))
    · rw [hc₁ n]
      exact psPlaceUnequal (2 + 3 * n) 0 1 (psFlipNe (B n).1 ((B n).2 a))
    · rw [hp₂ n]
      exact psPlaceUnequal (2 + 3 * n) 0 3 (psFlipNe (B n).1 ((B n).2 b))
  refine ⟨4, by decide, st, ?_, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, psRefute hd u pos hs hn⟩
  intro j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawSideQStayPSquare
