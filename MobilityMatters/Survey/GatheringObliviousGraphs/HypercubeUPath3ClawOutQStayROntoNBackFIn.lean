module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GtInj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GtFlipr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HdestG
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HframeG
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OneSymmApply
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ViewG
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FliprNe
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GtOne
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.WUpd

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, claw leaf out, claw centre stays, the robot at `y` moves onto a near leaf, the near leaf moves onto `y`; the far leaf moves back next to `y`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #2323 (`path3_bad_clawOut_qStay_rOnto_nBack`, `HypercubeUPath3ClawOutQStayROntoNBack.lean`).
Path `x = flipR y a`, `y`, `z = flipR y b`; the endpoint stays (`hE`), the centre moves along
`e ∉ {a, b}` (`hC`), a lone star leaf leaves the cube along `f` (`hL`), a claw leaf leaves the
cube along `g ∉ {a, b, e}` (`hK`), the claw centre stays (`hQ`), the robot at `y` in
`S1 = y, y+b, y+e, y+a+g` moves along `h ∈ {b, e}` onto an occupied near leaf (`hR`), the near
leaf `z = y+b` of `S1` moves along `b` onto `y` (`hN`).  `hF` is the rule's answer for the far leaf
`y+a+g` of `S1` (robot at `y+a+g`, frame `1`): the far leaf `y+a+g` moves along `j ∈ {a, g}` (to `y+g` or back to `x = y+a`, both claws on `y`; `a` and `g` are exchanged by a symmetry of S1 fixing every node of S1).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawOut_qStay_rOnto_nBack_fIn` | PROVED |
| a lasso checked on tables is a run never gathered | `lasso_never` | PROVED |

**Proof.**  Five robots on `y, x, y, z, y` (order `0, …, 4`).  Write `y + S` for `y` with the
coordinates of `S ⊆ {a, b, e, g}` flipped.  Every configuration of the run is, up to an
automorphism `v ↦ y ⊕ σ (y ⊕ v)` with `σ` permuting `a, b, e, g` (the adversary's frame), one
of: the path `x, y, z` (seen from `y`, `hC`), the claw `y; y+a, y+b, y+e` (seen from a leaf,
`hK`, or from `y`, `hQ`) or S1 (seen from `y`, `hR`; from a near leaf, `hN`; from the far leaf,
`hF`).  So the shapes are the claws on `y` with three leaves among `a, b, e, g` and the S1
shapes `y, y+p, y+q, y+r+s` with `{p, q, r, s} = {a, b, e, g}`: a claw leaf leaves along the
missing direction, the claw centre stays, the S1 centre moves onto a near leaf of the
adversary's choice, a near leaf moves onto `y`, and the far leaf `y+r+s` moves onto `y+r` or
`y+s` as the adversary chooses (the frame swapping `r` and `s` fixes S1; this makes `j = a` and
`j = g` the same case up to frames).  A computer search found a run that is a lasso with a
prefix of 20 rounds and a period of 60 rounds (12 epochs) over the 11 nodes `y + S`, `|S| ≤ 2`,
with 12 frames; `decide` checks it on tables, one frame table for each of `h ∈ {b, e}` and
`j ∈ {a, g}`.  Nodes are coded by their masks `S` (`W`), and a frame `σ` acts on masks through
the permutation `piT` of `a, b, e, g` (`gT_W`).  The hypotheses `hA hE hL` are not needed by
this run.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutQStayROntoNBackFIn

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok hviewN hdest_one view_occ not_solves_of flipR_flipR)
/-! ## 1. Words, views, executions (shared helpers from `Shared/Helpers07.lean`; the others as in `HypercubeUPath3StarOut.lean`) -/

/-- **An execution from a recursion**: positions that follow the rule, one robot per round in
the order `0, 1, …, k - 1`, with the adversary's frames `F`. -/
def mkExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → Wd d) (u : HRule)
    (pos : ℕ → Fin k → Wd d) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (actId k hk t)
      (hdest (pos t (actId k hk t)) (F t (actId k hk t))
        (u.move d (hview .none (pos t) (pos t (actId k hk t)) (F t (actId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := schedId k hk
  frame := F
  start := h0
  sched := schedId_ok k hk
  step_active t j hj := by
    have hj' : j = actId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ actId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-! ## 2. Automorphisms fixing `y`, and how views and moves follow them -/

/-- The automorphism `v ↦ y ⊕ σ (y ⊕ v)` of `Q_d` (it fixes `y`). -/
def gT {d : ℕ} (σ : Equiv.Perm (Fin d)) (y v : Wd d) : Wd d :=
  fun l => xor (y l) (xor (y (σ.symm l)) (v (σ.symm l)))

/-- The automorphism `gT σ y` fixes its centre `y`: applying `gT` with the
permutation `σ` to `y` itself returns `y`. -/
theorem gT_self {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) : gT σ y y = y := by
  funext l; simp [gT]

/-- Flipping a node commutes with the automorphism: `gT σ y` sends
`flipR v j` to `flipR (gT σ y v) (σ j)`, i.e. flipping along `j` before
applying `gT` is the same as flipping the image along the permuted
direction `σ j`. -/
theorem gT_flipR {d : ℕ} (σ : Equiv.Perm (Fin d)) (y v : Wd d) (j : Fin d) :
    gT σ y (flipR v j) = flipR (gT σ y v) (σ j) :=
  GtFlipr.gt_flipR_aux σ y v j

/-- The special case `v = y` of `gT_flipR`: `gT σ y` sends the neighbour
`flipR y j` of `y` to the neighbour `flipR y (σ j)`. -/
theorem gT_flip {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) (j : Fin d) :
    gT σ y (flipR y j) = flipR y (σ j) := by
  rw [gT_flipR, gT_self]

/-- `gT σ y` is injective in the node argument: if `gT σ y v = gT σ y w`,
then `v = w`. -/
theorem gT_inj {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) {v w : Wd d}
    (h : gT σ y v = gT σ y w) : v = w := by
  exact GtInj.gt_inj_aux σ y v w h

/-- The inverse of the identity permutation `(1 : Equiv.Perm (Fin d))` fixes
every `l : Fin d`. -/
theorem one_symm_apply {d : ℕ} (l : Fin d) : (Equiv.symm (1 : Equiv.Perm (Fin d))) l = l :=
  OneSymmApply.one_symm_apply l

/-- Framing commutes with the automorphism: `hframe` at the image node
`gT σ y p`, in frame `σ`, of `z` equals `gT σ y` applied to `hframe` at
`p`, in frame `1`, of `z`. -/
theorem hframe_g {d : ℕ} (σ : Equiv.Perm (Fin d)) (y p z : Wd d) :
    hframe (gT σ y p) σ z = gT σ y (hframe p 1 z) := by
  exact HframeG.hframe_g_aux σ y p z

/-- **Views follow the automorphism**: a robot at `g p` in the frame `σ` sees, in the image
configuration, what a robot at `p` sees in the frame `1`. -/
theorem view_g {d k k' : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) (c : Fin k → Wd d)
    (c' : Fin k' → Wd d) (p : Wd d)
    (h : ∀ w, (∃ r, c' r = w) ↔ (∃ r, gT σ y (c r) = w)) :
    hview .none c' (gT σ y p) σ = hview .none c p 1 := by
  exact ViewG.view_g_aux σ y c c' p h

/-- Destinations commute with the automorphism: `hdest` at the image node
`gT σ y p`, in frame `σ`, for the move `m` equals `gT σ y` applied to
`hdest` at `p`, in frame `1`, for `m`. -/
theorem hdest_g {d : ℕ} (σ : Equiv.Perm (Fin d)) (y p : Wd d) (m : Option (Fin d)) :
    hdest (gT σ y p) σ m = gT σ y (hdest p 1 m) := by
  exact HdestG.hdest_g_aux σ y p m

/-- Flipping a node along any direction `i` always changes it: `y = flipR y i`
holds if and only if `False`. -/
theorem flipR_ne' {d : ℕ} (y : Wd d) (i : Fin d) : y = flipR y i ↔ False :=
  FliprNe.flipR_ne' y i

/-- With the identity permutation, the automorphism is the identity:
`gT 1 y v = v` for every `y` and `v`. -/
theorem gT_one {d : ℕ} (y v : Wd d) : gT 1 y v = v :=
  GtOne.gt_one_aux y v

/-! ## 3. Nodes `y + S` coded by masks, frames permuting `a, b, e, g` -/

/-- The directions `a, b, e, g`. -/
def Dv {d : ℕ} (a b e g : Fin d) : Fin 4 → Fin d := ![a, b, e, g]

/-- The word `y` with the directions of the mask `m` flipped. -/
def W {d : ℕ} (y : Wd d) (D : Fin 4 → Fin d) (m : Fin 4 → Bool) : Wd d :=
  fun l => xor (y l) (decide (∃ i, m i = true ∧ D i = l))

/-- The empty mask codes `y` itself: `W y D` applied to the constantly
`false` mask returns `y`. -/
theorem W_zero {d : ℕ} (y : Wd d) (D : Fin 4 → Fin d) : W y D (fun _ => false) = y := by
  funext l; simp [W]

/-- Turning a mask bit on flips the coded node. Given `hD`, that `D` is
injective, and `hm : m i = false`, `W y D` of `Function.update m i true`
equals `flipR (W y D m) (D i)`: setting bit `i` flips the node along the
direction `D i`. -/
theorem W_upd {d : ℕ} (y : Wd d) {D : Fin 4 → Fin d} (hD : Function.Injective D)
    (m : Fin 4 → Bool) (i : Fin 4) (hm : m i = false) :
    W y D (Function.update m i true) = flipR (W y D m) (D i) :=
  WUpd.xorMask_update_eq_flipR y hD m i hm

/-- `W y D` is injective in the mask, given `hD : Function.Injective D`:
if `W y D m = W y D m'`, then `m = m'`. -/
theorem W_inj {d : ℕ} (y : Wd d) {D : Fin 4 → Fin d} (hD : Function.Injective D)
    {m m' : Fin 4 → Bool} (h : W y D m = W y D m') : m = m' := by
  funext i
  have e1 : ∀ mm : Fin 4 → Bool, decide (∃ j, mm j = true ∧ D j = D i) = mm i := by
    intro mm
    by_cases hmi : mm i = true
    · rw [hmi]; exact decide_eq_true ⟨i, hmi, rfl⟩
    · rw [Bool.not_eq_true] at hmi
      rw [hmi]
      refine decide_eq_false ?_
      rintro ⟨j, hj, hd⟩
      rw [hD hd, hmi] at hj
      exact Bool.noConfusion hj
  have := congrFun h (D i)
  simp only [W] at this
  rw [e1 m, e1 m'] at this
  cases hy : y (D i) <;> rw [hy] at this <;> simpa using this

/-- **Frames act on masks**: if `σ` permutes the directions by `π`, the image of `y + S` is
`y + π S`. -/
theorem gT_W {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) (D : Fin 4 → Fin d) (π : Fin 4 → Fin 4)
    (hσ : ∀ i, σ (D i) = D (π i)) (hπ : ∀ j, ∃ i, π i = j) (m m' : Fin 4 → Bool)
    (hm : ∀ i, m' (π i) = m i) : gT σ y (W y D m) = W y D m' := by
  funext l
  simp only [gT, W]
  have hXY : (∃ i, m i = true ∧ D i = σ.symm l) ↔ (∃ j, m' j = true ∧ D j = l) := by
    constructor
    · rintro ⟨i, hi, hd⟩
      refine ⟨π i, by rw [hm]; exact hi, ?_⟩
      rw [← hσ, hd, Equiv.apply_symm_apply]
    · rintro ⟨j, hj, hd⟩
      obtain ⟨i, rfl⟩ := hπ j
      refine ⟨i, by rw [← hm]; exact hj, ?_⟩
      rw [Equiv.eq_symm_apply, hσ, hd]
  rw [decide_eq_decide.mpr hXY]
  generalize decide (∃ j, m' j = true ∧ D j = l) = q
  cases y l <;> cases y (σ.symm l) <;> cases q <;> rfl

/-- The masks of the node codes `0 = y`, `1 = y+a`, `2 = y+b`, `3 = y+e`, `4 = y+g`,
`5 = y+a+g`, `6 = y+a+b`, `7 = y+a+e`, `8 = y+b+e`, `9 = y+b+g`, `10 = y+e+g`. -/
def mask : Fin 11 → Fin 4 → Bool :=
  ![![false, false, false, false], ![true, false, false, false], ![false, true, false, false],
    ![false, false, true, false], ![false, false, false, true], ![true, false, false, true],
    ![true, true, false, false], ![true, false, true, false], ![false, true, true, false],
    ![false, true, false, true], ![false, false, true, true]]

/-- The nodes. -/
def nd {d : ℕ} (y : Wd d) (a b e g : Fin d) (n : Fin 11) : Wd d := W y (Dv a b e g) (mask n)

def frm {d : ℕ} (a b e g : Fin d) : Fin 12 → Equiv.Perm (Fin d) :=
  ![(Equiv.swap a b),
    (1),
    (Equiv.swap a b * Equiv.swap a g * Equiv.swap b e),
    (Equiv.swap a e),
    (Equiv.swap a b * Equiv.swap a e * Equiv.swap a g),
    (Equiv.swap a g * Equiv.swap b e),
    (Equiv.swap a b * Equiv.swap a e * Equiv.swap e g),
    (Equiv.swap b e * Equiv.swap b g),
    (Equiv.swap a e * Equiv.swap e g),
    (Equiv.swap b e * Equiv.swap e g),
    (Equiv.swap a b * Equiv.swap b e * Equiv.swap b g),
    (Equiv.swap a b * Equiv.swap b g)]

def piT : Fin 12 → Fin 4 → Fin 4 :=
  ![![1, 0, 2, 3], ![0, 1, 2, 3], ![3, 2, 0, 1], ![2, 1, 0, 3], ![3, 0, 1, 2], ![3, 2, 1, 0], ![2, 0, 3, 1], ![0, 3, 1, 2], ![2, 1, 3, 0], ![0, 2, 3, 1], ![1, 3, 0, 2], ![1, 3, 2, 0]]

def hat : Fin 12 → Fin 11 → Fin 11 :=
  ![![0, 2, 1, 3, 4, 9, 6, 8, 7, 5, 10],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    ![0, 4, 3, 1, 2, 9, 10, 5, 7, 8, 6],
    ![0, 3, 2, 1, 4, 10, 8, 7, 6, 9, 5],
    ![0, 4, 1, 2, 3, 10, 5, 9, 6, 7, 8],
    ![0, 4, 3, 2, 1, 5, 10, 9, 8, 7, 6],
    ![0, 3, 1, 4, 2, 8, 7, 10, 5, 6, 9],
    ![0, 1, 4, 2, 3, 7, 5, 6, 9, 10, 8],
    ![0, 3, 2, 4, 1, 7, 8, 10, 9, 6, 5],
    ![0, 1, 3, 4, 2, 6, 7, 5, 10, 8, 9],
    ![0, 2, 4, 1, 3, 8, 9, 6, 5, 10, 7],
    ![0, 2, 4, 3, 1, 6, 9, 8, 10, 5, 7]]

def orbS : Fin 80 → Fin 5 → Fin 11 :=
  ![![0, 1, 0, 2, 0],
    ![3, 1, 0, 2, 0],
    ![3, 5, 0, 2, 0],
    ![3, 5, 2, 2, 0],
    ![3, 5, 2, 0, 0],
    ![3, 5, 2, 0, 3],
    ![0, 5, 2, 0, 3],
    ![0, 1, 2, 0, 3],
    ![0, 1, 9, 0, 3],
    ![0, 1, 9, 3, 3],
    ![0, 1, 9, 3, 0],
    ![1, 1, 9, 3, 0],
    ![1, 0, 9, 3, 0],
    ![1, 0, 4, 3, 0],
    ![1, 0, 4, 8, 0],
    ![1, 0, 4, 8, 1],
    ![0, 0, 4, 8, 1],
    ![0, 4, 4, 8, 1],
    ![0, 4, 0, 8, 1],
    ![0, 4, 0, 2, 1],
    ![0, 4, 0, 2, 7],
    ![4, 4, 0, 2, 7],
    ![4, 0, 0, 2, 7],
    ![4, 0, 2, 2, 7],
    ![4, 0, 2, 0, 7],
    ![4, 0, 2, 0, 1],
    ![10, 0, 2, 0, 1],
    ![10, 2, 2, 0, 1],
    ![10, 2, 0, 0, 1],
    ![10, 2, 0, 1, 1],
    ![10, 2, 0, 1, 0],
    ![3, 2, 0, 1, 0],
    ![3, 9, 0, 1, 0],
    ![3, 9, 1, 1, 0],
    ![3, 9, 1, 0, 0],
    ![3, 9, 1, 0, 3],
    ![0, 9, 1, 0, 3],
    ![0, 2, 1, 0, 3],
    ![0, 2, 5, 0, 3],
    ![0, 2, 5, 3, 3],
    ![0, 2, 5, 3, 0],
    ![2, 2, 5, 3, 0],
    ![2, 0, 5, 3, 0],
    ![2, 0, 1, 3, 0],
    ![2, 0, 1, 10, 0],
    ![2, 0, 1, 10, 2],
    ![0, 0, 1, 10, 2],
    ![0, 1, 1, 10, 2],
    ![0, 1, 0, 10, 2],
    ![0, 1, 0, 3, 2],
    ![0, 1, 0, 3, 9],
    ![1, 1, 0, 3, 9],
    ![1, 0, 0, 3, 9],
    ![1, 0, 3, 3, 9],
    ![1, 0, 3, 0, 9],
    ![1, 0, 3, 0, 2],
    ![5, 0, 3, 0, 2],
    ![5, 3, 3, 0, 2],
    ![5, 3, 0, 0, 2],
    ![5, 3, 0, 2, 2],
    ![5, 3, 0, 2, 0],
    ![1, 3, 0, 2, 0],
    ![1, 10, 0, 2, 0],
    ![1, 10, 2, 2, 0],
    ![1, 10, 2, 0, 0],
    ![1, 10, 2, 0, 1],
    ![0, 10, 2, 0, 1],
    ![0, 3, 2, 0, 1],
    ![0, 3, 9, 0, 1],
    ![0, 3, 9, 1, 1],
    ![0, 3, 9, 1, 0],
    ![3, 3, 9, 1, 0],
    ![3, 0, 9, 1, 0],
    ![3, 0, 4, 1, 0],
    ![3, 0, 4, 6, 0],
    ![3, 0, 4, 6, 3],
    ![0, 0, 4, 6, 3],
    ![0, 4, 4, 6, 3],
    ![0, 4, 0, 6, 3],
    ![0, 4, 0, 2, 3]]

def nxS : Fin 80 → Fin 80 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 20]

def acS : Fin 80 → Fin 5 := ![0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4]

def clsS : Fin 80 → Fin 6 := ![0, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1]

def pmBA : Fin 80 → Fin 12 := ![0, 1, 1, 1, 5, 5, 5, 0, 2, 2, 0, 0, 0, 6, 6, 6, 10, 10, 6, 7, 7, 7, 8, 8, 8, 4, 3, 3, 4, 4, 4, 0, 0, 0, 2, 2, 2, 1, 5, 5, 1, 1, 5, 3, 3, 3, 4, 4, 4, 0, 0, 0, 2, 2, 2, 1, 5, 5, 1, 1, 5, 3, 3, 3, 4, 4, 4, 0, 0, 0, 2, 2, 0, 9, 9, 9, 11, 11, 9, 8]

def pmEA : Fin 80 → Fin 12 := ![0, 1, 5, 1, 1, 5, 5, 0, 0, 2, 2, 0, 0, 6, 10, 6, 6, 10, 6, 7, 8, 7, 7, 8, 8, 4, 4, 3, 3, 4, 4, 0, 2, 0, 0, 2, 2, 1, 1, 5, 5, 1, 5, 3, 4, 3, 3, 4, 4, 0, 2, 0, 0, 2, 2, 1, 1, 5, 5, 1, 5, 3, 4, 3, 3, 4, 4, 0, 2, 0, 0, 2, 0, 9, 11, 9, 9, 11, 9, 8]

def pmBG : Fin 80 → Fin 12 := ![0, 1, 1, 1, 5, 5, 1, 0, 2, 2, 0, 0, 2, 6, 6, 6, 10, 10, 10, 7, 7, 7, 8, 8, 7, 4, 3, 3, 4, 4, 3, 0, 0, 0, 2, 2, 0, 1, 5, 5, 1, 1, 1, 3, 3, 3, 4, 4, 3, 0, 0, 0, 2, 2, 0, 1, 5, 5, 1, 1, 1, 3, 3, 3, 4, 4, 3, 0, 0, 0, 2, 2, 2, 9, 9, 9, 11, 11, 11, 8]

def pmEG : Fin 80 → Fin 12 := ![0, 1, 5, 1, 1, 5, 1, 0, 0, 2, 2, 0, 2, 6, 10, 6, 6, 10, 10, 7, 8, 7, 7, 8, 7, 4, 4, 3, 3, 4, 3, 0, 2, 0, 0, 2, 0, 1, 1, 5, 5, 1, 1, 3, 4, 3, 3, 4, 3, 0, 2, 0, 0, 2, 0, 1, 1, 5, 5, 1, 1, 3, 4, 3, 3, 4, 3, 0, 2, 0, 0, 2, 2, 9, 11, 9, 9, 11, 11, 8]

theorem hat_ok : ∀ p n i, mask (hat p n) (piT p i) = mask n i := by decide

theorem piT_surj : ∀ p j, ∃ i, piT p i = j := by decide

theorem mask_inj : ∀ i j : Fin 11, mask i = mask j → i = j := by decide

/-! ## 4. Lassos -/

/-- The canonical configurations (codes): `0` the path `x, y, z`, `1` the claw `y; x, z, y + e`,
`2` S1 `y, y + b, y + e, y + a + g`. -/
def ccC : Fin 6 → Fin 4 → Fin 11 :=
  ![![1, 0, 2, 2], ![1, 0, 2, 3], ![0, 2, 3, 5], ![0, 2, 3, 5], ![0, 2, 3, 5], ![1, 0, 2, 3]]
/-- The canonical active node: path from `y`, claw from `x`, S1 from `y`, from `y + b`, from
`y + a + g`, claw from `y`. -/
def cvC : Fin 6 → Fin 11 := ![0, 1, 0, 2, 5, 0]
/-- The canonical destinations (`hc` the code of `y + h`, `jc` the code of `y + a + g + j`):
`hC`, `hK`, `hR`, `hN`, `hF`, `hQ`. -/
def cdC (hc jc : Fin 11) : Fin 6 → Fin 11 := ![3, 5, hc, 0, jc, 0]

/-- The table conditions of a lasso at the state `i`. -/
abbrev TabOk {k N : ℕ} (orb : Fin N → Fin k → Fin 11) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 6) (hc jc : Fin 11) (pm : Fin N → Fin 12) (i : Fin N) : Prop :=
  (∀ n, (∃ r, orb i r = n) ↔ (∃ r, hat (pm i) (ccC (cls i) r) = n)) ∧
    orb i (ac i) = hat (pm i) (cvC (cls i)) ∧
    Function.update (orb i) (ac i) (hat (pm i) (cdC hc jc (cls i))) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered.** -/
theorem lasso_never (u : HRule) {d k N : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : Wd d)
    {a b e g : Fin d}
    (G : ∀ p n, gT (frm a b e g p) y (nd y a b e g n) = nd y a b e g (hat p n))
    (hnd : Function.Injective (nd y a b e g)) (hc jc : Fin 11)
    (hrule : ∀ j, hdest (nd y a b e g (cvC j)) 1 (u.move d (hview .none
      (fun r => nd y a b e g (ccC j r)) (nd y a b e g (cvC j)) 1)) = nd y a b e g (cdC hc jc j))
    (orb : Fin N → Fin k → Fin 11) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 6) (pm : Fin N → Fin 12) (i0 : Fin N) (hac0 : (ac i0).val = 0)
    (htab : ∀ i, TabOk orb nx ac cls hc jc pm i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => nd y a b e g (orb i0 r)⟩ := by
  have hact : ∀ t, actId k hk t = ac (idxL nx i0 t) := by
    intro t
    induction t with
    | zero =>
      apply Fin.ext
      show 0 % k = (ac i0).val
      rw [hac0, Nat.zero_mod]
    | succ t ih =>
      have h1 := congrArg Fin.val ih
      apply Fin.ext
      show (t + 1) % k = (ac (nx (idxL nx i0 t))).val
      rw [(htab _).2.2.2.1, ← h1]
      exact (Nat.mod_add_mod t k 1).symm
  refine not_solves_of (mkExec hd hk _ u (fun t r => nd y a b e g (orb (idxL nx i0 t) r))
    (fun t _ => frm a b e g (pm (idxL nx i0 t))) rfl (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    obtain ⟨h1, h2, h3, -, -⟩ := htab (idxL nx i0 t)
    set i := idxL nx i0 t with hi
    show (fun r => nd y a b e g (orb (nx i) r)) = _
    have hp : nd y a b e g (orb i (ac i)) =
        gT (frm a b e g (pm i)) y (nd y a b e g (cvC (cls i))) := by
      rw [h2, G]
    have hocc : ∀ w, (∃ r, nd y a b e g (orb i r) = w) ↔
        (∃ r, gT (frm a b e g (pm i)) y (nd y a b e g (ccC (cls i) r)) = w) := by
      intro w
      simp only [G]
      constructor
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := (h1 (orb i r)).mp ⟨r, rfl⟩
        exact ⟨r', by rw [hr']⟩
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := (h1 _).mpr ⟨r, rfl⟩
        exact ⟨r', by rw [hr']⟩
    show _ = Function.update (fun r => nd y a b e g (orb i r)) (ac i)
      (hdest (nd y a b e g (orb i (ac i))) (frm a b e g (pm i))
        (u.move d (hview .none (fun r => nd y a b e g (orb i r)) (nd y a b e g (orb i (ac i)))
          (frm a b e g (pm i)))))
    rw [hp, view_g (frm a b e g (pm i)) y (fun r => nd y a b e g (ccC (cls i) r)) _ _ hocc,
      hdest_g, hrule (cls i), G, ← h3]
    funext r
    by_cases hr : r = ac i
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  · obtain ⟨r, hr⟩ := (htab (idxL nx i0 t)).2.2.2.2
    exact hr (hnd (hg r _))

/-! ## 5. The tables -/

set_option maxRecDepth 20000 in
theorem tabBA : ∀ i, TabOk orbS nxS acS clsS 2 4 pmBA i := by decide

set_option maxRecDepth 20000 in
theorem tabEA : ∀ i, TabOk orbS nxS acS clsS 3 4 pmEA i := by decide

set_option maxRecDepth 20000 in
theorem tabBG : ∀ i, TabOk orbS nxS acS clsS 2 1 pmBG i := by decide

set_option maxRecDepth 20000 in
theorem tabEG : ∀ i, TabOk orbS nxS acS clsS 3 1 pmEG i := by decide

/-! ## 6. The main case -/

/-- The far leaf of `S1`: the far leaf moves back next to `y`. -/
theorem path3_bad_clawOut_qStay_rOnto_nBack_fIn (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hge : g ≠ e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = none)
    (h : Fin d) (hh : h = b ∨ h = e)
    (hR : u.move d (hview .none ![y, flipR y b, flipR y e, flipR (flipR y a) g] y 1) = some h)
    (hN : u.move d (hview .none ![y, flipR y b, flipR y e, flipR (flipR y a) g] (flipR y b) 1) = some b)
    (j : Fin d) (hj : j = a ∨ j = g)
    (hF : u.move d (hview .none ![y, flipR y b, flipR y e, flipR (flipR y a) g] (flipR (flipR y a) g) 1) = some j) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hD : Function.Injective (Dv a b e g) := by
    intro i i' hii
    fin_cases i <;> fin_cases i' <;> simp_all [Dv, eq_comm]
  have hnd : Function.Injective (nd y a b e g) := fun i i' hii =>
    mask_inj i i' (W_inj y hD hii)
  have hfr : ∀ p i, frm a b e g p (Dv a b e g i) = Dv a b e g (piT p i) := by
    intro p i
    fin_cases p <;> fin_cases i <;>
      simp [frm, Dv, piT, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hab, hea, heb, hga, hgb,
        hge, Ne.symm hab, Ne.symm hea, Ne.symm heb, Ne.symm hga, Ne.symm hgb, Ne.symm hge]
  have G : ∀ p n, gT (frm a b e g p) y (nd y a b e g n) = nd y a b e g (hat p n) := fun p n =>
    gT_W _ y _ (piT p) (hfr p) (piT_surj p) _ _ (hat_ok p n)
  have n0 : nd y a b e g 0 = y := by
    show W y _ ![false, false, false, false] = y
    rw [show (![false, false, false, false] : Fin 4 → Bool) = fun _ => false by decide, W_zero]
  have n1 : nd y a b e g 1 = flipR y a := by
    show W y _ ![true, false, false, false] = _
    rw [show (![true, false, false, false] : Fin 4 → Bool) =
      Function.update (fun _ => false) 0 true by decide, W_upd y hD _ _ rfl, W_zero]
    rfl
  have n2 : nd y a b e g 2 = flipR y b := by
    show W y _ ![false, true, false, false] = _
    rw [show (![false, true, false, false] : Fin 4 → Bool) =
      Function.update (fun _ => false) 1 true by decide, W_upd y hD _ _ rfl, W_zero]
    rfl
  have n3 : nd y a b e g 3 = flipR y e := by
    show W y _ ![false, false, true, false] = _
    rw [show (![false, false, true, false] : Fin 4 → Bool) =
      Function.update (fun _ => false) 2 true by decide, W_upd y hD _ _ rfl, W_zero]
    rfl
  have n4 : nd y a b e g 4 = flipR y g := by
    show W y _ ![false, false, false, true] = _
    rw [show (![false, false, false, true] : Fin 4 → Bool) =
      Function.update (fun _ => false) 3 true by decide, W_upd y hD _ _ rfl, W_zero]
    rfl
  have n5 : nd y a b e g 5 = flipR (flipR y a) g := by
    show W y _ ![true, false, false, true] = _
    rw [show (![true, false, false, true] : Fin 4 → Bool) =
      Function.update ![true, false, false, false] 3 true by decide, W_upd y hD _ _ rfl]
    exact congrArg (fun v => flipR v g) n1
  have hP : ∀ w, (∃ r, nd y a b e g (ccC 0 r) = w) ↔ (∃ r, ![flipR y a, y, flipR y b] r = w) := by
    intro w
    constructor
    · rintro ⟨r, rfl⟩
      fin_cases r
      · exact ⟨0, n1.symm⟩
      · exact ⟨1, n0.symm⟩
      · exact ⟨2, n2.symm⟩
      · exact ⟨2, n2.symm⟩
    · rintro ⟨r, rfl⟩
      fin_cases r
      · exact ⟨0, n1⟩
      · exact ⟨1, n0⟩
      · exact ⟨2, n2⟩
  have hcl : (fun r => nd y a b e g (ccC 1 r)) = ![flipR y a, y, flipR y b, flipR y e] := by
    funext r; fin_cases r
    · exact n1
    · exact n0
    · exact n2
    · exact n3
  have hcl' : ∀ w, (∃ r, nd y a b e g (ccC 5 r) = w) ↔
      (∃ r, ![y, flipR y a, flipR y b, flipR y e] r = w) := by
    intro w
    constructor
    · rintro ⟨r, rfl⟩
      fin_cases r
      · exact ⟨1, n1.symm⟩
      · exact ⟨0, n0.symm⟩
      · exact ⟨2, n2.symm⟩
      · exact ⟨3, n3.symm⟩
    · rintro ⟨r, rfl⟩
      fin_cases r
      · exact ⟨1, n0⟩
      · exact ⟨0, n1⟩
      · exact ⟨2, n2⟩
      · exact ⟨3, n3⟩
  have hS : ∀ c : Fin 6, c = 2 ∨ c = 3 ∨ c = 4 → (fun r => nd y a b e g (ccC c r)) =
      ![y, flipR y b, flipR y e, flipR (flipR y a) g] := by
    intro c hc
    rcases hc with rfl | rfl | rfl <;>
    · funext r; fin_cases r
      · exact n0
      · exact n2
      · exact n3
      · exact n5
  have hrule : ∀ hc jc : Fin 11, flipR y h = nd y a b e g hc →
      flipR (flipR (flipR y a) g) j = nd y a b e g jc → ∀ c, hdest (nd y a b e g (cvC c)) 1
      (u.move d (hview .none (fun r => nd y a b e g (ccC c r)) (nd y a b e g (cvC c)) 1)) =
      nd y a b e g (cdC hc jc c) := by
    intro hc jc hhc hjc c
    fin_cases c
    · show hdest (nd y a b e g 0) 1 (u.move d (hview .none (fun r => nd y a b e g (ccC 0 r))
        (nd y a b e g 0) 1)) = nd y a b e g 3
      rw [view_occ _ _ _ _ hP, n0, hC, hdest_one, n3]
    · show hdest (nd y a b e g 1) 1 (u.move d (hview .none (fun r => nd y a b e g (ccC 1 r))
        (nd y a b e g 1) 1)) = nd y a b e g 5
      rw [hcl, n1, hK, hdest_one, n5]
    · show hdest (nd y a b e g 0) 1 (u.move d (hview .none (fun r => nd y a b e g (ccC 2 r))
        (nd y a b e g 0) 1)) = nd y a b e g hc
      rw [hS 2 (by decide), n0, hR, hdest_one, hhc]
    · show hdest (nd y a b e g 2) 1 (u.move d (hview .none (fun r => nd y a b e g (ccC 3 r))
        (nd y a b e g 2) 1)) = nd y a b e g 0
      rw [hS 3 (by decide), n2, hN, hdest_one, flipR_flipR, n0]
    · show hdest (nd y a b e g 5) 1 (u.move d (hview .none (fun r => nd y a b e g (ccC 4 r))
        (nd y a b e g 5) 1)) = nd y a b e g jc
      rw [hS 4 (by decide), n5, hF, hdest_one, hjc]
    · show hdest (nd y a b e g 0) 1 (u.move d (hview .none (fun r => nd y a b e g (ccC 5 r))
        (nd y a b e g 0) 1)) = nd y a b e g 0
      rw [view_occ _ _ _ _ hcl', n0, hQ]
      rfl
  have hja : flipR (flipR (flipR y a) g) a = flipR y g := by
    funext l
    simp only [flipR]
    by_cases h1 : l = a
    · subst h1; simp [Ne.symm hga]
    · simp [h1]
  have hjg : flipR (flipR (flipR y a) g) g = flipR y a := flipR_flipR _ _
  refine ⟨5, by norm_num, fun r => nd y a b e g (orbS 0 r), fun i => ?_, ⟨1, n1⟩, ⟨0, n0⟩,
    ⟨3, n2⟩, ?_⟩
  · fin_cases i
    · exact Or.inr (Or.inl n0)
    · exact Or.inl n1
    · exact Or.inr (Or.inl n0)
    · exact Or.inr (Or.inr n2)
    · exact Or.inr (Or.inl n0)
  · rcases hh with rfl | rfl <;> rcases hj with rfl | rfl
    · exact lasso_never u hd (by norm_num) y G hnd 2 4
        (hrule 2 4 n2.symm (by rw [hja, n4])) orbS nxS acS clsS pmBA 0 rfl tabBA
    · exact lasso_never u hd (by norm_num) y G hnd 2 1
        (hrule 2 1 n2.symm (by rw [hjg, n1])) orbS nxS acS clsS pmBG 0 rfl tabBG
    · exact lasso_never u hd (by norm_num) y G hnd 3 4
        (hrule 3 4 n3.symm (by rw [hja, n4])) orbS nxS acS clsS pmEA 0 rfl tabEA
    · exact lasso_never u hd (by norm_num) y G hnd 3 1
        (hrule 3 1 n3.symm (by rw [hjg, n1])) orbS nxS acS clsS pmEG 0 rfl tabEG

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutQStayROntoNBackFIn
