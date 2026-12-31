module

public import MobilityMatters.Theorems.GridTwoRobotsPhases

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# Local isometries of the luminous grid model

**Linkage to the survey (artifact audit, hub task 329).**  Class: a supporting lemma file of the
chain to `GridTwoRobotsTheorem` (row `open_grid_fsync_stop_exploration_luminous_0`); imported by
`GridTwoRobotsStripNF`.  Proves no row itself.  Reachable (root import).

Building block for the strip lemmas (Lemmas 5 and 6 of `proof/grid-two-robots.md`): **one
round of the model is equivariant under every map of the nodes that respects what the robots
see**.  Let `φ` map nodes to nodes and `h` (a symmetry of the square) map directions to
directions, such that, for every robot of a configuration `c`, the neighbour of `φ p` in the
direction `h d` is the image of the neighbour of `p` in the direction `d` (walls included,
`IsoAt`), and `φ` is injective on the robots' nodes and their neighbours.  Then the robots of
the image configuration `isoC φ c` have the same views (`viewG_iso`), the frames `h ∘ σ i` are
admissible for it exactly when the frames `σ i` are admissible for `c` (`frame_iso`), and the
round under those frames is the image of the round of `c` (`stepG_iso`).

Instances: translations along the rows (`shiftR`), and the reflection in a vertical line
(`reflC`), for configurations away from the east and west walls (`isoAt_shift`,
`isoAt_refl`).  These are the symmetries `Sym` of the report's NS-mode.
-/

namespace MobilityMatters.Theorems.GridTwoRobotsIso

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir syms nbrPos Move refl)
open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsGlobal
open MobilityMatters.Theorems.GridTwoRobotsCentre (stepG_col)
open MobilityMatters.Theorems.GridTwoRobotsSym
open MobilityMatters.Theorems.GridTwoRobotsPhases

section General
variable {k r : ℕ} (m n : ℕ) (φ : ℕ × ℕ → ℕ × ℕ) (h : Dir → Dir)

/-- The image of a configuration. -/
def isoC (c : GConfig k r) : GConfig k r := fun i => ⟨φ (c i).pos, (c i).col⟩

/-- `φ` and `h` respect the neighbourhood of every robot of `c`, and `φ` is injective on the
nodes the robots occupy or see. -/
structure IsoAt (c : GConfig k r) : Prop where
  nbr : ∀ i d, nbrPos m n (φ (c i).pos) (h d) = (nbrPos m n (c i).pos d).map φ
  inj : ∀ j q, (q = (c j).pos ∨ ∃ i d, nbrPos m n (c i).pos d = some q) →
    ∀ l, φ (c l).pos = φ q → (c l).pos = q

variable (hh : h ∈ syms) (hinv : ∀ d, h (h d) = d)

/-- The number of robots of colour `j` on `φ q` in the image configuration `isoC φ c` equals the number on `q` in `c`. `hc : IsoAt m n φ h c` says `φ` and `h` respect every robot's neighbourhood and `φ` is injective on occupied and neighbouring nodes; `hq` says `q` is itself a robot's position or a neighbour of some robot, so that injectivity applies to it. No hypothesis on `h` beyond `hc` is needed. -/
lemma countG_iso (c : GConfig k r) (hc : IsoAt m n φ h c) (q : ℕ × ℕ)
    (hq : ∃ j, q = (c j).pos ∨ ∃ i d, nbrPos m n (c i).pos d = some q) (j : Fin k) :
    countG (isoC φ c) (φ q) j = countG c q j := by
  unfold countG
  congr 1
  apply Finset.filter_congr
  intro l _
  obtain ⟨j0, hj0⟩ := hq
  simp only [isoC]
  exact ⟨fun ⟨h1, h2⟩ => ⟨hc.inj j0 q hj0 l h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1], h2⟩⟩

/-- The content of `φ q` in `isoC φ c` equals the content of `q` in `c`. As `contentG` is built from the `countG` values for all colours, this follows from `countG_iso` for every colour `j`. The hypotheses are those of `countG_iso`: `hc : IsoAt m n φ h c`, and `hq` places `q` on a robot or on a neighbour of a robot. -/
lemma contentG_iso (c : GConfig k r) (hc : IsoAt m n φ h c) (q : ℕ × ℕ)
    (hq : ∃ j, q = (c j).pos ∨ ∃ i d, nbrPos m n (c i).pos d = some q) :
    contentG (isoC φ c) (φ q) = contentG c q := by
  unfold contentG
  congr 1
  congr 1
  funext j
  exact countG_iso m n φ h c hc q hq j

include hinv in
/-- The world-frame neighbourhood `nbhdG m n (isoC φ c) (φ (c i).pos)` of robot `i` in the image configuration is the neighbourhood of `(c i).pos` in `c`, permuted by `h`: `permG h (nbhdG m n c (c i).pos)`. `hc : IsoAt m n φ h c` gives the neighbour correspondence; `hinv : ∀ d, h (h d) = d` turns the hypothesis about `h d` into one about `d`. -/
lemma nbhdG_iso (c : GConfig k r) (hc : IsoAt m n φ h c) (i : Fin r) :
    nbhdG m n (isoC φ c) (φ (c i).pos) = permG h (nbhdG m n c (c i).pos) := by
  funext d
  simp only [nbhdG, permG]
  have e := hc.nbr i (h d)
  rw [hinv] at e
  rw [e]
  cases hq : nbrPos m n (c i).pos (h d) with
  | none => rfl
  | some q => exact contentG_iso m n φ h c hc q ⟨i, Or.inr ⟨i, h d, hq⟩⟩

include hh hinv in
/-- Robot `i` has the same view in the image configuration as in `c`: `viewG m n (isoC φ c) i = viewG m n c i`. The own colour is unchanged by `isoC`, the self content is moved by `contentG_iso`, and the neighbourhoods agree up to the permutation by `h`, which `canonG` forgets; `hh : h ∈ syms` and `hinv : ∀ d, h (h d) = d` supply the permutation facts needed for that last step. -/
lemma viewG_iso (c : GConfig k r) (hc : IsoAt m n φ h c) (i : Fin r) :
    viewG m n (isoC φ c) i = viewG m n c i := by
  unfold viewG
  rw [show (isoC φ c i).pos = φ (c i).pos from rfl,
    contentG_iso m n φ h c hc _ ⟨i, Or.inl rfl⟩, nbhdG_iso m n φ h hinv c hc i,
    canonG_perm _ (nbhdG_wf m n c _) h hh]
  rfl

include hh hinv in
/-- **Admissible frames are transported.** -/
lemma frame_iso (c : GConfig k r) (hc : IsoAt m n φ h c) (i : Fin r) (g : Dir → Dir) :
    (g ∈ syms ∧ ∀ j, nbhdG m n c (c i).pos (g j) = canonG (nbhdG m n c (c i).pos) j) ↔
    ((fun d => h (g d)) ∈ syms ∧ ∀ j, nbhdG m n (isoC φ c) (isoC φ c i).pos (h (g j)) =
      canonG (nbhdG m n (isoC φ c) (isoC φ c i).pos) j) := by
  rw [show (isoC φ c i).pos = φ (c i).pos from rfl, nbhdG_iso m n φ h hinv c hc i,
    canonG_perm _ (nbhdG_wf m n c _) h hh]
  simp only [permG, hinv]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨syms_comp h hh g h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := syms_comp h hh _ h1
    simp only [hinv] at this
    exact this

include hinv in
/-- Moving from `φ (c i).pos` under the move `mv`, with the frame `fun d => h (g d)`, lands on `φ` of the node reached from `(c i).pos` under `mv` with the frame `g`. For `mv = .stay` both sides are the starting node; for `mv = .step d` this is `hc.nbr i (g d)`, the neighbour correspondence in `hc : IsoAt m n φ h c`. `hinv : ∀ d, h (h d) = d` is needed only as a variable in scope in the section; the conclusion uses `hc` alone. -/
lemma newPos_iso (c : GConfig k r) (hc : IsoAt m n φ h c) (i : Fin r) (mv : Move)
    (g : Dir → Dir) :
    newPos m n (φ (c i).pos) mv (fun d => h (g d)) = φ (newPos m n (c i).pos mv g) := by
  cases mv with
  | stay => rfl
  | step d =>
    simp only [newPos]
    rw [hc.nbr i (g d)]
    cases nbrPos m n (c i).pos (g d) <;> rfl

include hh hinv in
/-- **One round commutes with the isometry.** -/
lemma stepG_iso (alg : GridAlgo) (σ : Fin alg.robots → Dir → Dir)
    (c : GConfig alg.colours alg.robots) (hc : IsoAt m n φ h c) :
    stepG alg m n (fun i d => h (σ i d)) (isoC φ c) = isoC φ (stepG alg m n σ c) := by
  funext i
  apply gbot_eq
  · rw [stepG_pos, viewG_iso m n φ h hh hinv c hc]
    show newPos m n (φ (c i).pos) _ (fun d => h (σ i d)) = φ (stepG alg m n σ c i).pos
    rw [newPos_iso m n φ h hinv c hc, stepG_pos]
  · rw [stepG_col, viewG_iso m n φ h hh hinv c hc]
    show _ = (stepG alg m n σ c i).col
    rw [stepG_col]

end General

/-! ## Translations along the rows and reflections in vertical lines -/

/-- The east-west reflection of the directions. -/
def rflD : Dir → Dir := refl 0

/-- The east-west reflection `rflD` is one of the eight symmetries of the square: `rflD ∈ syms`. -/
theorem rflD_mem : rflD ∈ syms := by decide +kernel
/-- `rflD` is an involution: applying it twice returns every direction `d : Dir` to itself. -/
theorem rflD_rflD : ∀ d : Dir, rflD (rflD d) = d := by decide +kernel
/-- The values of `rflD` on the four directions: it fixes `0` and `2` (north and south) and swaps `1` and `3` (east and west). -/
theorem rflD_vals : rflD 0 = 0 ∧ rflD 1 = 3 ∧ rflD 2 = 2 ∧ rflD 3 = 1 := by decide +kernel
/-- The identity map on directions is one of the eight symmetries of the square: `(fun d : Dir => d) ∈ syms`. -/
theorem id_mem : (fun d : Dir => d) ∈ syms := by decide +kernel

/-- The translation by `t` columns to the east. -/
def shiftR (t : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1, p.2 + t)

/-- The reflection in the vertical line of abscissa `a2 / 2`. -/
def reflC (a2 : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1, a2 - p.2)

/-- A node that sees no east or west wall: columns in `[1, n - 2]`. -/
def NoEW (n : ℕ) (p : ℕ × ℕ) : Prop := 1 ≤ p.2 ∧ p.2 + 2 ≤ n

/-- Shifting a node east by `t` columns shifts its neighbours by the same amount: `nbrPos m n (shiftR t p) d = (nbrPos m n p d).map (shiftR t)`, including walls (`none` stays `none`). The hypotheses `hp : NoEW n (shiftR t p)` and `hp' : NoEW n p` say both `p` and its shift lie in columns `1` to `n - 2`, away from the east and west walls, so shifting cannot create or remove a wall in those directions. -/
lemma nbrPos_shift (m n t : ℕ) (p : ℕ × ℕ) (hp : NoEW n (shiftR t p)) (hp' : NoEW n p) (d : Dir) :
    nbrPos m n (shiftR t p) d = (nbrPos m n p d).map (shiftR t) := by
  obtain ⟨a, b⟩ := p
  unfold NoEW shiftR at *
  simp only at hp hp' ⊢
  fin_cases d
  · by_cases ha : a = 0
    · subst ha; simp [nbrPos]
    · simp only [nbrPos]
      simp [ha]
      by_cases h : a - 1 < m
      · rw [if_pos ⟨h, by omega⟩, if_pos ⟨h, by omega⟩]
      · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1)]
  · simp only [nbrPos]; simp
    by_cases h : a < m
    · rw [if_pos ⟨h, by omega⟩, if_pos ⟨h, by omega⟩]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
    · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1)]
  · simp only [nbrPos]; simp
    by_cases h : a + 1 < m
    · rw [if_pos ⟨h, by omega⟩, if_pos ⟨h, by omega⟩]
    · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1)]
  · simp only [nbrPos]
    simp [show b ≠ 0 by omega, show b + t ≠ 0 by omega]
    by_cases h : a < m
    · rw [if_pos ⟨h, by omega⟩, if_pos ⟨h, by omega⟩]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
    · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1)]

/-- Reflecting a node in the vertical line of abscissa `a2 / 2` reflects its neighbours, with directions reflected by `rflD`: `nbrPos m n (reflC a2 p) (rflD d) = (nbrPos m n p d).map (reflC a2)`, including walls. The hypotheses `hp : NoEW n (reflC a2 p)` and `hp' : NoEW n p` keep both `p` and its reflection away from the east and west walls, and `ha : p.2 + 1 ≤ a2` keeps the reflected column on the correct side of the reflection, so the natural-number subtraction in `reflC` behaves as the reflection. -/
lemma nbrPos_refl (m n a2 : ℕ) (p : ℕ × ℕ) (hp : NoEW n (reflC a2 p)) (hp' : NoEW n p)
    (ha : p.2 + 1 ≤ a2) (d : Dir) :
    nbrPos m n (reflC a2 p) (rflD d) = (nbrPos m n p d).map (reflC a2) := by
  obtain ⟨a, b⟩ := p
  unfold NoEW reflC at *
  simp only at hp hp' ha ⊢
  obtain ⟨r0, r1, r2, r3⟩ := rflD_vals
  fin_cases d
  · show nbrPos m n (a, a2 - b) (rflD 0) = (nbrPos m n (a, b) 0).map (reflC a2)
    rw [r0]
    by_cases ha0 : a = 0
    · subst ha0; simp [nbrPos]
    · simp only [nbrPos]
      simp [ha0]
      by_cases h : a - 1 < m
      · rw [if_pos ⟨h, by omega⟩, if_pos ⟨h, by omega⟩]; rfl
      · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1)]
  · show nbrPos m n (a, a2 - b) (rflD 1) = (nbrPos m n (a, b) 1).map (reflC a2)
    rw [r1]
    simp only [nbrPos]
    simp [show a2 - b ≠ 0 by omega]
    by_cases h : a < m
    · rw [if_pos ⟨h, by omega⟩, if_pos ⟨h, by omega⟩]
      simp only [Option.map_some, reflC, Option.some.injEq, Prod.mk.injEq, true_and]; omega
    · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1)]
  · show nbrPos m n (a, a2 - b) (rflD 2) = (nbrPos m n (a, b) 2).map (reflC a2)
    rw [r2]
    simp only [nbrPos]
    simp
    by_cases h : a + 1 < m
    · rw [if_pos ⟨h, by omega⟩, if_pos ⟨h, by omega⟩]; rfl
    · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1)]
  · show nbrPos m n (a, a2 - b) (rflD 3) = (nbrPos m n (a, b) 3).map (reflC a2)
    rw [r3]
    simp only [nbrPos]
    simp [show b ≠ 0 by omega]
    by_cases h : a < m
    · rw [if_pos ⟨h, by omega⟩, if_pos ⟨h, by omega⟩]
      simp only [Option.map_some, reflC, Option.some.injEq, Prod.mk.injEq, true_and]; omega
    · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1)]

/-- The neighbours of a node away from the east and west walls are within one column. -/
lemma nbrPos_col {m n : ℕ} {p q : ℕ × ℕ} {d : Dir} (h : nbrPos m n p d = some q) :
    q.2 ≤ p.2 + 1 ∧ p.2 ≤ q.2 + 1 := by
  have := dist_nbr p q d h
  unfold GridTwoRobotsGlobal.dist at this; omega

/-- **Translations** along the rows respect the views of robots away from the east and west
walls. -/
lemma isoAt_shift {k r : ℕ} (m n t : ℕ) (c : GConfig k r)
    (hc : ∀ i, NoEW n (c i).pos ∧ NoEW n (shiftR t (c i).pos)) :
    IsoAt m n (shiftR t) (fun d => d) c where
  nbr i d := nbrPos_shift m n t _ (hc i).2 (hc i).1 d
  inj j q _ l e := by
    unfold shiftR at e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (by omega)

/-- **Reflections** in vertical lines respect the views of robots away from the east and west
walls. -/
lemma isoAt_refl {k r : ℕ} (m n a2 : ℕ) (c : GConfig k r)
    (hc : ∀ i, NoEW n (c i).pos ∧ NoEW n (reflC a2 (c i).pos) ∧ (c i).pos.2 + 1 ≤ a2) :
    IsoAt m n (reflC a2) rflD c where
  nbr i d := nbrPos_refl m n a2 _ (hc i).2.1 (hc i).1 (hc i).2.2 d
  inj j q hq l e := by
    have hq2 : q.2 ≤ a2 := by
      rcases hq with rfl | ⟨i, d, hd⟩
      · have := (hc j).2.2; omega
      · have := nbrPos_col hd; have := (hc i).2.2; omega
    have hl := (hc l).2.2
    unfold reflC at e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (by omega)

end MobilityMatters.Theorems.GridTwoRobotsIso

#print axioms MobilityMatters.Theorems.GridTwoRobotsIso.stepG_iso
#print axioms MobilityMatters.Theorems.GridTwoRobotsIso.isoAt_refl
