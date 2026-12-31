module

public import MobilityMatters.Theorems.GridTwoRobotsIso
public import MobilityMatters.Theorems.GridTwoRobotsWindow
public import MobilityMatters.Theorems.GridTwoRobotsStripDepth

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-!
# The strip lemma, part 3: normal forms

**Linkage to the survey (artifact audit, hub task 329).**  Class: a supporting lemma file of the
chain to `GridTwoRobotsTheorem` (row `open_grid_fsync_stop_exploration_luminous_0`); imported by
`GridTwoRobotsStripOrbit`.  Proves no row itself.  Reachable (root import).

Building block for `StripNS` (Lemma 6 of `proof/grid-two-robots.md`).  In the NS-mode the
dynamics is equivariant under the translations along the rows and the reflections in vertical
lines (`GridTwoRobotsIso.lean`).

* **The normal form** (`nf`): the first robot in column 3, the second one in a column to its
  east or in its column (a reflection if needed, `flipOf`).
* **The relation** `Rel c z o`: `c` is the image of `z` by a translation (`o = false`) or a
  reflection (`o = true`) of the columns.  It composes (`rel_comp`), holds between a
  configuration and its normal form (`rel_nf`), and does not depend on `o` when both robots of
  `z` are in one column (`rel_sym`).
* **One round** (`step_rel`): if `c` is the image of a normal form `z` and `c` is in the
  NS-mode, the frames `hOf o ∘ π` are admissible at `c` exactly when `π` is at `z`, and the round
  from `c` is the image of the round from `z`, with the first robot's column moved by
  `± (its column after the round from z - 3)`.
* **Shapes** (`rel_dist`, `rel_inv`, ...): rows, colours and the distance are kept, so are the
  pair predicates of the depth invariant.
-/

namespace MobilityMatters.Theorems.GridTwoRobotsStripNF

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir syms nbrPos Move)
open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsGlobal
open MobilityMatters.Theorems.GridTwoRobotsCentre (dist_stepG St kap)
open MobilityMatters.Theorems.GridTwoRobotsSym
open MobilityMatters.Theorems.GridTwoRobotsIso
open MobilityMatters.Theorems.GridTwoRobotsWindow (sg sg_xor)
open MobilityMatters.Theorems.GridTwoRobotsStripDepth

local notation "gdist" => GridTwoRobotsGlobal.dist

lemma sg_cases (o : Bool) : sg o = 1 ∨ sg o = -1 := by cases o <;> simp [sg]

section NF
variable {k r : ℕ} (i0 i1 : Fin r)

/-- `c` is the image of `z` by a translation (`o = false`) or a reflection (`o = true`) of the
columns. -/
def Rel (c z : GConfig k r) (o : Bool) : Prop :=
  ∀ i, (c i).pos.1 = (z i).pos.1 ∧ (c i).col = (z i).col ∧
    ((c i).pos.2 : ℤ) - (c i0).pos.2 = sg o * (((z i).pos.2 : ℤ) - (z i0).pos.2)

/-- **The normal form**: the first robot in column 3, the second to its east. -/
def nf (y : GConfig k r) : GConfig k r := fun i =>
  ⟨((y i).pos.1, if (y i0).pos.2 ≤ (y i1).pos.2 then 3 + (y i).pos.2 - (y i0).pos.2
    else 3 + (y i0).pos.2 - (y i).pos.2), (y i).col⟩

/-- The normal form is a reflection. -/
def flipOf (y : GConfig k r) : Bool := decide ((y i1).pos.2 < (y i0).pos.2)

variable (hall : ∀ x, x = i0 ∨ x = i1)
include hall

lemma rel_nf (y : GConfig k r) : Rel i0 y (nf i0 i1 y) (flipOf i0 i1 y) := by
  intro i
  refine ⟨rfl, rfl, ?_⟩
  simp only [nf, flipOf]
  by_cases h : (y i0).pos.2 ≤ (y i1).pos.2
  · have hd : decide ((y i1).pos.2 < (y i0).pos.2) = false := by simp; omega
    rw [if_pos h, if_pos h, hd]
    simp only [sg, Bool.false_eq_true, ↓reduceIte, one_mul]
    rcases hall i with rfl | rfl <;> omega
  · have hd : decide ((y i1).pos.2 < (y i0).pos.2) = true := by simp; omega
    rw [if_neg h, if_neg h, hd]
    simp only [sg, ↓reduceIte]
    rcases hall i with rfl | rfl <;> omega

omit hall in
lemma rel_comp {c y z : GConfig k r} {o o' : Bool} (h1 : Rel i0 c y o) (h2 : Rel i0 y z o') :
    Rel i0 c z (xor o o') := by
  intro i
  obtain ⟨a1, b1, e1⟩ := h1 i
  obtain ⟨a2, b2, e2⟩ := h2 i
  refine ⟨a1.trans a2, b1.trans b2, ?_⟩
  rw [e1, e2, sg_xor]; ring

omit hall in
lemma rel_sym {c z : GConfig k r} {o : Bool} (o' : Bool) (h : Rel i0 c z o)
    (hz : ∀ i, (z i).pos.2 = (z i0).pos.2) : Rel i0 c z o' := by
  intro i
  obtain ⟨a, b, e⟩ := h i
  refine ⟨a, b, ?_⟩
  rw [hz i, sub_self, mul_zero] at e ⊢; exact e

omit hall in
lemma nf_col0 (y : GConfig k r) : (nf i0 i1 y i0).pos.2 = 3 := by
  simp only [nf]; split_ifs <;> omega

omit hall in
lemma nf_col1 (y : GConfig k r) : 3 ≤ (nf i0 i1 y i1).pos.2 := by
  simp only [nf]; split_ifs <;> omega

/-! ## The isometries -/

omit hall

/-- The direction map of the isometry. -/
def hOf (o : Bool) : Dir → Dir := if o then rflD else fun d => d

/-- The node map of the isometry that sends column 3 to column `a`. -/
def phiOf (o : Bool) (a : ℕ) : ℕ × ℕ → ℕ × ℕ := if o then reflC (a + 3) else shiftR (a - 3)

lemma hOf_mem (o : Bool) : hOf o ∈ syms := by cases o <;> simp [hOf, rflD_mem, id_mem]

lemma hOf_inv (o : Bool) : ∀ d, hOf o (hOf o d) = d := by
  cases o <;> simp [hOf, rflD_rflD]

lemma isoC_pos (φ : ℕ × ℕ → ℕ × ℕ) (z : GConfig k r) (i : Fin r) :
    (isoC φ z i).pos = φ (z i).pos := rfl

lemma rel_iso_eq (c z : GConfig k r) (o : Bool) (hR : Rel i0 c z o) (hz0 : (z i0).pos.2 = 3)
    (hc0 : 3 ≤ (c i0).pos.2) (hz : o = true → ∀ i, (z i).pos.2 ≤ (c i0).pos.2 + 3) :
    c = isoC (phiOf o (c i0).pos.2) z := by
  funext i
  apply gbot_eq
  · obtain ⟨a, -, e⟩ := hR i
    rw [hz0] at e
    rw [isoC_pos]
    cases o
    · simp only [phiOf, Bool.false_eq_true, ↓reduceIte, shiftR]
      simp only [sg, Bool.false_eq_true, ↓reduceIte, one_mul] at e
      exact Prod.ext a (by simp only; omega)
    · have := hz rfl i
      simp only [phiOf, ↓reduceIte, reflC]
      simp only [sg, ↓reduceIte] at e
      exact Prod.ext a (by simp only; omega)
  · exact (hR i).2.1

lemma isoC_rel (y : GConfig k r) (o : Bool) (a : ℕ)
    (hy : o = true → ∀ i, (y i).pos.2 ≤ a + 3) : Rel i0 (isoC (phiOf o a) y) y o := by
  intro i
  refine ⟨?_, rfl, ?_⟩
  · rw [isoC_pos]; cases o <;> simp [phiOf, shiftR, reflC]
  · rw [isoC_pos, isoC_pos]
    cases o
    · simp only [phiOf, Bool.false_eq_true, ↓reduceIte, shiftR, sg, one_mul]; push_cast; ring
    · have h1 := hy rfl i; have h2 := hy rfl i0
      simp only [phiOf, ↓reduceIte, reflC, sg]
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]; ring

lemma isoC_col0 (y : GConfig k r) (o : Bool) (a : ℕ) (ha : 3 ≤ a)
    (hy : (y i0).pos.2 ≤ a + 3) :
    ((isoC (phiOf o a) y i0).pos.2 : ℤ) = a + sg o * ((y i0).pos.2 - 3) := by
  rw [isoC_pos]
  cases o
  · simp only [phiOf, Bool.false_eq_true, ↓reduceIte, shiftR, sg, one_mul]; push_cast [ha]; ring
  · simp only [phiOf, ↓reduceIte, reflC, sg]; push_cast [Nat.cast_sub hy]; ring

/-- **One round of the image of a normal form.** -/
theorem step_rel (alg : GridAlgo) (N : ℕ) (π : Fin alg.robots → Dir → Dir)
    {i0 : Fin alg.robots} (c z : GConfig alg.colours alg.robots) (o : Bool)
    (hR : Rel i0 c z o) (hz0 : (z i0).pos.2 = 3)
    (hz : ∀ i, 3 ≤ (z i).pos.2 ∧ (z i).pos.2 + 2 ≤ N)
    (hc : ∀ i, 3 ≤ (c i).pos.2 ∧ (c i).pos.2 + 4 ≤ N) :
    (∀ i, (π i ∈ syms ∧ ∀ j, nbhdG N N z (z i).pos (π i j) = canonG (nbhdG N N z (z i).pos) j) →
      ((fun d => hOf o (π i d)) ∈ syms ∧ ∀ j, nbhdG N N c (c i).pos (hOf o (π i j)) =
        canonG (nbhdG N N c (c i).pos) j)) ∧
    Rel i0 (stepG alg N N (fun i d => hOf o (π i d)) c) (stepG alg N N π z) o ∧
    ((stepG alg N N (fun i d => hOf o (π i d)) c i0).pos.2 : ℤ) =
      (c i0).pos.2 + sg o * ((stepG alg N N π z i0).pos.2 - 3) := by
  set a := (c i0).pos.2 with ha
  have ha3 : 3 ≤ a := (hc i0).1
  -- the columns of `z` are at most `a`, if `o` is a reflection
  have hza : o = true → ∀ i, (z i).pos.2 ≤ a := by
    intro ho i
    obtain ⟨-, -, e⟩ := hR i
    rw [ho, hz0] at e; simp only [sg, ↓reduceIte] at e
    have := (hc i).1; omega
  have hceq := rel_iso_eq i0 c z o hR hz0 ha3 (fun ho i => by have := hza ho i; omega)
  have hiso : IsoAt N N (phiOf o a) (hOf o) z := by
    have hcz : ∀ i, phiOf o a (z i).pos = (c i).pos := by
      intro i; rw [hceq]; rfl
    cases o
    · have := isoAt_shift (k := alg.colours) N N (a - 3) z (fun i => ⟨⟨by have := (hz i).1; omega,
        (hz i).2⟩, by
          have e := hcz i
          simp only [phiOf, Bool.false_eq_true, ↓reduceIte] at e
          rw [e]; exact ⟨by have := (hc i).1; omega, by have := (hc i).2; omega⟩⟩)
      simpa [phiOf, hOf] using this
    · have := isoAt_refl (k := alg.colours) N N (a + 3) z (fun i => ⟨⟨by have := (hz i).1; omega,
        (hz i).2⟩, by
          have e := hcz i
          simp only [phiOf, ↓reduceIte] at e
          rw [e]; exact ⟨by have := (hc i).1; omega, by have := (hc i).2; omega⟩,
        by have := hza rfl i; omega⟩)
      simpa [phiOf, hOf] using this
  have hstep := stepG_iso N N (phiOf o a) (hOf o) (hOf_mem o) (hOf_inv o) alg π z hiso
  have hyz : ∀ i, (stepG alg N N π z i).pos.2 ≤ (z i).pos.2 + 1 := by
    intro i
    have := dist_stepG alg N N π z i
    unfold GridTwoRobotsGlobal.dist at this; omega
  set y := stepG alg N N π z with hy
  refine ⟨fun i hπ => ?_, ?_, ?_⟩
  · have := (frame_iso N N (phiOf o a) (hOf o) (hOf_mem o) (hOf_inv o) z hiso i (π i)).mp hπ
    rw [hceq]; exact this
  · rw [hceq, hstep]
    exact isoC_rel i0 y o a (fun ho i => by have := hza ho i; have := hyz i; omega)
  · rw [hceq, hstep]
    have h1 := isoC_col0 i0 y o a ha3 (by have := hyz i0; omega)
    rw [h1]

end NF

/-! ## Shapes -/

section Shape
variable (alg : GridAlgo) (i0 i1 : Fin alg.robots) (hall : ∀ x, x = i0 ∨ x = i1)
  {c z : GConfig alg.colours alg.robots} {o : Bool}

lemma rel_dcol (hR : Rel i0 c z o) :
    (((c i1).pos.2 : ℤ) - (c i0).pos.2 = ((z i1).pos.2 : ℤ) - (z i0).pos.2) ∨
    (((c i1).pos.2 : ℤ) - (c i0).pos.2 = -(((z i1).pos.2 : ℤ) - (z i0).pos.2)) := by
  obtain ⟨-, -, e⟩ := hR i1
  rcases sg_cases o with h | h <;> rw [h] at e
  · left; linarith
  · right; linarith

lemma rel_dist (hR : Rel i0 c z o) : gdist (c i0).pos (c i1).pos = gdist (z i0).pos (z i1).pos := by
  have r0 := (hR i0).1; have r1 := (hR i1).1
  unfold GridTwoRobotsGlobal.dist
  rcases rel_dcol alg i0 i1 hR with e | e <;> omega

lemma rel_tower (hR : Rel i0 c z o) : (c i0).pos = (c i1).pos ↔ (z i0).pos = (z i1).pos := by
  have r0 := (hR i0).1; have r1 := (hR i1).1
  constructor
  · intro h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    exact Prod.ext (by omega) (by rcases rel_dcol alg i0 i1 hR with e | e <;> omega)
  · intro h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    exact Prod.ext (by omega) (by rcases rel_dcol alg i0 i1 hR with e | e <;> omega)

lemma rel_sC (hR : Rel i0 c z o) : sC alg i0 i1 c = sC alg i0 i1 z := by
  unfold sC
  rw [(hR i0).2.1, (hR i1).2.1]
  by_cases h : (c i0).pos = (c i1).pos
  · rw [if_pos h, if_pos ((rel_tower alg i0 i1 hR).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((rel_tower alg i0 i1 hR).mpr h'))]

lemma rel_NPR (hR : Rel i0 c z o) : NPR alg i0 i1 c = NPR alg i0 i1 z := by
  unfold NPR vr
  rw [rel_sC alg i0 i1 hR, (hR i0).1, (hR i1).1]

lemma rel_freeR (N : ℕ) (hR : Rel i0 c z o) : FreeR alg i0 i1 N c ↔ FreeR alg i0 i1 N z := by
  unfold FreeR
  rw [(hR i0).1, (hR i1).1, rel_dist alg i0 i1 hR]

lemma rel_horiz (hR : Rel i0 c z o) : Horiz alg i0 i1 c ↔ Horiz alg i0 i1 z := by
  unfold Horiz
  rw [(hR i0).1, (hR i1).1]
  rcases rel_dcol alg i0 i1 hR with e | e <;> constructor <;> rintro ⟨h1, h2⟩ <;>
    refine ⟨h1, fun h3 => h2 ?_⟩ <;> omega

lemma rel_inv (N : ℕ) (Hm : ℤ) (hR : Rel i0 c z o) :
    GridTwoRobotsStripDepth.Inv alg i0 i1 N Hm c ↔ GridTwoRobotsStripDepth.Inv alg i0 i1 N Hm z := by
  unfold GridTwoRobotsStripDepth.Inv
  rw [rel_freeR alg i0 i1 N hR, rel_horiz alg i0 i1 hR, rel_sC alg i0 i1 hR,
    rel_NPR alg i0 i1 hR, (hR i0).1]

end Shape

end MobilityMatters.Theorems.GridTwoRobotsStripNF

#print axioms MobilityMatters.Theorems.GridTwoRobotsStripNF.step_rel
#print axioms MobilityMatters.Theorems.GridTwoRobotsStripNF.rel_nf
#print axioms MobilityMatters.Theorems.GridTwoRobotsStripNF.rel_inv
