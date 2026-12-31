module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TbEnc
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd83
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd8
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd8Inj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HdestGg
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BbOut
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ViewGg

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, claw leaf sideways, claw centre stays, P4 endpoint inner, P4 inner robot stays; square with a pendant: the robot at `x` moves along `a` (onto `y`) or along `b` (onto `flipR (flipR y b) a`)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #2054 (`path3_bad_clawSide_qStay_pInner_iStay`, `HypercubeUPath3ClawSideQStayPInnerIStay.lean`).
Path `x = flipR y a`, `y`, `z = flipR y b`; known answers `hA hE hC hL hK hQ hP hI` as in the parent.
`hV` is the rule's answer for the robot at `x` in the five-node configuration
`y, x, z, flipR (flipR y b) a, flipR y e` (the square `y, x, y+a+b, z` with the pendant `y+e` at `y`;
frame `1`): the robot at `x` moves along `a` (onto `y`) or along `b` (onto `flipR (flipR y b) a`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawSide_qStay_pInner_iStay_vOnAB` | PROVED (two never-gathered lassos on the cube of `y` along `a, b, e`: answer `a`, 7 robots, period 168, `vOnA`; answer `b`, 6 robots, period 120, `vOnB`) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawSideQStayPInnerIStayVOnAB

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok hviewN hdest_one view_occ not_solves_of flipR_flipR dir3 sig sig_dir gG gG_inj hframe_gG)
/-! ## 1. Words, views, executions (shared helpers from `Shared/Helpers07.lean`; the others as in `HypercubeUPath3StarOut.lean` §1) -/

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

/-! ## 2. Automorphisms `v ↦ s ⊕ σ (y ⊕ v)`, and how views and moves follow them -/

/-- **Views follow the automorphism**: a robot at `g p` in the frame `σ * ρ` sees, in the image
configuration, what a robot at `p` sees in the frame `ρ`. -/
theorem view_gG {d k k' : ℕ} (σ ρ : Equiv.Perm (Fin d)) (s y : Wd d) (c : Fin k → Wd d)
    (c' : Fin k' → Wd d) (p : Wd d)
    (h : ∀ w, (∃ r, c' r = w) ↔ (∃ r, gG σ s y (c r) = w)) :
    hview .none c' (gG σ s y p) (σ * ρ) = hview .none c p ρ :=
  ViewGg.view_gG_gen σ ρ s y c c' p h

/-- **Destinations follow the automorphism**: for the frame `σ * ρ` and the answer `m`, the node `hdest (gG σ s y p) (σ * ρ) m` reached from `gG σ s y p` equals `gG σ s y (hdest p ρ m)`, the image of the node reached from `p` in the frame `ρ`. Proved by `HdestGg.hdest_gG_gen`. -/
theorem hdest_gG {d : ℕ} (σ ρ : Equiv.Perm (Fin d)) (s y p : Wd d) (m : Option (Fin d)) :
    hdest (gG σ s y p) (σ * ρ) m = gG σ s y (hdest p ρ m) :=
  HdestGg.hdest_gG_gen σ ρ s y p m

/-! ## 3. The cube of `y` along `a, b, e` (codes `0 … 7`, bits `a = 1`, `b = 2`, `e = 4`) -/

/-- The bits of a code. -/
def tb : Fin 8 → Fin 3 → Bool :=
  ![![false, false, false], ![true, false, false], ![false, true, false], ![true, true, false],
    ![false, false, true], ![true, false, true], ![false, true, true], ![true, true, true]]

/-- The code of three bits. -/
def enc (v : Fin 3 → Bool) : Fin 8 :=
  ⟨((if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0)) % 8,
    Nat.mod_lt _ (by norm_num)⟩

/-- **`tb` inverts `enc`**: for every three bits `v : Fin 3 → Bool` and every `i : Fin 3`, bit `i` of the code `enc v` is `v i`, that is `tb (enc v) i = v i`. -/
theorem tb_enc : ∀ (v : Fin 3 → Bool) (i : Fin 3), tb (enc v) i = v i :=
  MobilityMatters.Survey.GatheringObliviousGraphs.TbEnc.tb_enc

/-- **`tb` is injective on codes**: if two codes `n n' : Fin 8` have the same bit `tb n j = tb n' j` for every `j : Fin 3`, then `n = n'`. Closed by `decide`. -/
theorem tb_inj : ∀ n n' : Fin 8, (∀ j, tb n j = tb n' j) → n = n' := by decide

/-- The sum of two codes. -/
def cmb (m n : Fin 8) : Fin 8 := enc (fun i => xor (tb m i) (tb n i))

/-- The action of `τ` on the codes (bit `j` goes to bit `τ j`). -/
def hatT (τ : Equiv.Perm (Fin 3)) (n : Fin 8) : Fin 8 := enc (fun i => tb n (τ.symm i))

/-- The offset of a code on a coordinate. -/
def bB {d : ℕ} (a b e : Fin d) (n : Fin 8) (l : Fin d) : Bool :=
  xor (decide (l = a) && tb n 0) (xor (decide (l = b) && tb n 1) (decide (l = e) && tb n 2))

/-- The node of code `n`: `y` with the coordinates of the bits of `n` flipped. -/
def nd8 {d : ℕ} (y : Wd d) (a b e : Fin d) (n : Fin 8) : Wd d := fun l => xor (y l) (bB a b e n l)

/-- **Offsets on the three directions**: for pairwise distinct `a b e`, given by `hab : a ≠ b`, `hea : e ≠ a`, `heb : e ≠ b`, the offset `bB a b e n` of a code `n` on the coordinate `dir3 a b e j` is the bit `tb n j`, for every `j : Fin 3`. -/
theorem bB_dir {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) (n : Fin 8)
    (j : Fin 3) : bB a b e n (dir3 a b e j) = tb n j := by
  fin_cases j <;> simp [bB, dir3, hab, Ne.symm hab, hea, Ne.symm hea, heb, Ne.symm heb]

/-- **Offsets off the three directions**: if the coordinate `l` is none of `dir3 a b e j` (hypothesis `hl`), the offset `bB a b e n l` of any code `n` on `l` is `false`. Proved by `BbOut.bB_out_gen` applied to `tb`. -/
theorem bB_out {d : ℕ} {a b e : Fin d} (n : Fin 8) {l : Fin d} (hl : ∀ j, dir3 a b e j ≠ l) :
    bB a b e n l = false :=
  MobilityMatters.Survey.GatheringObliviousGraphs.BbOut.bB_out_gen tb n hl

/-- **The inverse of `sig hinj τ` on directions**: when `dir3 a b e` is injective (`hinj`), the inverse permutation `(sig hinj τ).symm` sends `dir3 a b e j` to `dir3 a b e (τ.symm j)`, for `τ : Equiv.Perm (Fin 3)` and `j : Fin 3`. -/
theorem sig_symm_dir {d : ℕ} {a b e : Fin d} (hinj : Function.Injective (dir3 a b e))
    (τ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    (sig hinj τ).symm (dir3 a b e j) = dir3 a b e (τ.symm j) := by
  rw [Equiv.symm_apply_eq, sig_dir, Equiv.apply_symm_apply]

/-- **The automorphism acts on the cube by `cmb` and `hatT`**: for `a b e` pairwise distinct (`hab`, `hea`, `heb`) with `dir3 a b e` injective (`hinj`), the map `gG (sig hinj τ) (nd8 y a b e m) y` sends the node `nd8 y a b e n` to `nd8 y a b e (cmb m (hatT τ n))`, for all codes `m n : Fin 8`. Proved by `GNd8.g_nd8_gen`. -/
theorem g_nd8 {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hinj : Function.Injective (dir3 a b e)) (τ : Equiv.Perm (Fin 3)) (m n : Fin 8) :
    gG (sig hinj τ) (nd8 y a b e m) y (nd8 y a b e n) = nd8 y a b e (cmb m (hatT τ n)) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.GNd8.g_nd8_gen tb enc tb_enc y hab hea heb
    hinj τ m n

/-- **`nd8` is injective**: for `a b e` pairwise distinct (`hab`, `hea`, `heb`), distinct codes give distinct nodes, so `Function.Injective (nd8 y a b e)`. Proved by `Nd8Inj.nd8_inj_gen` with `tb_inj`. -/
theorem nd8_inj {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) :
    Function.Injective (nd8 y a b e) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Nd8Inj.nd8_inj_gen tb tb_inj y hab hea heb

/-- The node of code `0` is `y` itself: `nd8 y a b e 0 = y`. -/
theorem nd8_0 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 0 = y := by
  funext l; simp [nd8, bB, tb]
/-- The node of code `1` (bit `a`) is `y` with coordinate `a` flipped: `nd8 y a b e 1 = flipR y a`. -/
theorem nd8_1 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 1 = flipR y a := by
  funext l; simp [nd8, bB, tb, flipR]
/-- The node of code `2` (bit `b`) is `y` with coordinate `b` flipped: `nd8 y a b e 2 = flipR y b`. -/
theorem nd8_2 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 2 = flipR y b := by
  funext l; simp [nd8, bB, tb, flipR]
/-- The node of code `4` (bit `e`) is `y` with coordinate `e` flipped: `nd8 y a b e 4 = flipR y e`. -/
theorem nd8_4 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 4 = flipR y e := by
  funext l; simp [nd8, bB, tb, flipR]
/-- The node of code `3` (bits `a` and `b`) is `y` with coordinates `b` and then `a` flipped: `nd8 y a b e 3 = flipR (flipR y b) a`. -/
theorem nd8_3 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 3 = flipR (flipR y b) a := by
  exact Nd83.nd8_3_gen y a b e (tb 3 0) (tb 3 1) (tb 3 2) (by decide) (by decide) (by decide)
/-- The node of code `3` (bits `a` and `b`), with the flips in the other order: `nd8 y a b e 3 = flipR (flipR y a) b`, the same node as `nd8_3`, since flipping `a` and `b` commute. -/
theorem nd8_3' {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 3 = flipR (flipR y a) b := by
  funext l; simp [nd8, bB, tb, flipR]
/-- The node of code `5` (bits `a` and `e`) is `y` with coordinates `a` and then `e` flipped: `nd8 y a b e 5 = flipR (flipR y a) e`. -/
theorem nd8_5 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 5 = flipR (flipR y a) e := by
  funext l; simp [nd8, bB, tb, flipR]

/-- The six permutations of `0, 1, 2`. -/
def permT : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2]

/-- The automorphism of the cube on codes: `n ↦ m ⊕ τ n`. -/
def gC (p : Fin 6) (m n : Fin 8) : Fin 8 := cmb m (hatT (permT p) n)

/-- **The automorphism of the cube on codes, for `permT p`**: for `a b e` pairwise distinct (`hab`, `hea`, `heb`) with `dir3 a b e` injective (`hinj`), the map `gG (sig hinj (permT p)) (nd8 y a b e m) y` sends the node `nd8 y a b e n` to `nd8 y a b e (gC p m n)`, for all codes `m n : Fin 8`. This is `g_nd8` specialised to `τ = permT p`, with `gC p m n` in place of `cmb m (hatT τ n)`. -/
theorem g_nd8C {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hinj : Function.Injective (dir3 a b e)) (p : Fin 6) (m n : Fin 8) :
    gG (sig hinj (permT p)) (nd8 y a b e m) y (nd8 y a b e n) = nd8 y a b e (gC p m n) :=
  g_nd8 y hab hea heb hinj _ m n

/-! ## 4. Lassos of runs on the cube of `y` -/

/-- `gC` as a table. -/
def gCt : Fin 6 → Fin 8 → Fin 8 → Fin 8 :=
  ![![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]],
    ![![0, 1, 4, 5, 2, 3, 6, 7],
    ![1, 0, 5, 4, 3, 2, 7, 6],
    ![2, 3, 6, 7, 0, 1, 4, 5],
    ![3, 2, 7, 6, 1, 0, 5, 4],
    ![4, 5, 0, 1, 6, 7, 2, 3],
    ![5, 4, 1, 0, 7, 6, 3, 2],
    ![6, 7, 2, 3, 4, 5, 0, 1],
    ![7, 6, 3, 2, 5, 4, 1, 0]],
    ![![0, 2, 1, 3, 4, 6, 5, 7],
    ![1, 3, 0, 2, 5, 7, 4, 6],
    ![2, 0, 3, 1, 6, 4, 7, 5],
    ![3, 1, 2, 0, 7, 5, 6, 4],
    ![4, 6, 5, 7, 0, 2, 1, 3],
    ![5, 7, 4, 6, 1, 3, 0, 2],
    ![6, 4, 7, 5, 2, 0, 3, 1],
    ![7, 5, 6, 4, 3, 1, 2, 0]],
    ![![0, 2, 4, 6, 1, 3, 5, 7],
    ![1, 3, 5, 7, 0, 2, 4, 6],
    ![2, 0, 6, 4, 3, 1, 7, 5],
    ![3, 1, 7, 5, 2, 0, 6, 4],
    ![4, 6, 0, 2, 5, 7, 1, 3],
    ![5, 7, 1, 3, 4, 6, 0, 2],
    ![6, 4, 2, 0, 7, 5, 3, 1],
    ![7, 5, 3, 1, 6, 4, 2, 0]],
    ![![0, 4, 1, 5, 2, 6, 3, 7],
    ![1, 5, 0, 4, 3, 7, 2, 6],
    ![2, 6, 3, 7, 0, 4, 1, 5],
    ![3, 7, 2, 6, 1, 5, 0, 4],
    ![4, 0, 5, 1, 6, 2, 7, 3],
    ![5, 1, 4, 0, 7, 3, 6, 2],
    ![6, 2, 7, 3, 4, 0, 5, 1],
    ![7, 3, 6, 2, 5, 1, 4, 0]],
    ![![0, 4, 2, 6, 1, 5, 3, 7],
    ![1, 5, 3, 7, 0, 4, 2, 6],
    ![2, 6, 0, 4, 3, 7, 1, 5],
    ![3, 7, 1, 5, 2, 6, 0, 4],
    ![4, 0, 6, 2, 5, 1, 7, 3],
    ![5, 1, 7, 3, 4, 0, 6, 2],
    ![6, 2, 4, 0, 7, 3, 5, 1],
    ![7, 3, 5, 1, 6, 2, 4, 0]]]

/-- The lasso `A` positions: for each state `i : Fin 168` and robot `r : Fin 7`, the cube code `orbA i r` of that robot's node in the `vOnA` run (the answer-`a` lasso, destination table `cdA`), in the cube of `y` along `a, b, e`. The first row is `startA`. -/
def orbA : Fin 168 → Fin 7 → Fin 8 :=
  ![![1, 1, 0, 0, 1, 1, 2],
    ![1, 1, 0, 0, 1, 1, 2],
    ![1, 1, 0, 0, 1, 1, 2],
    ![1, 1, 4, 0, 1, 1, 2],
    ![1, 1, 4, 0, 1, 1, 2],
    ![1, 1, 4, 0, 3, 1, 2],
    ![1, 1, 4, 0, 3, 0, 2],
    ![1, 1, 4, 0, 3, 0, 0],
    ![1, 1, 4, 0, 3, 0, 0],
    ![1, 1, 4, 0, 3, 0, 0],
    ![1, 1, 0, 0, 3, 0, 0],
    ![1, 1, 0, 0, 3, 0, 0],
    ![1, 1, 0, 0, 3, 0, 0],
    ![1, 1, 0, 0, 3, 0, 0],
    ![1, 1, 0, 0, 3, 0, 0],
    ![5, 1, 0, 0, 3, 0, 0],
    ![5, 1, 0, 0, 3, 0, 0],
    ![5, 1, 2, 0, 3, 0, 0],
    ![5, 1, 2, 1, 3, 0, 0],
    ![5, 1, 2, 1, 1, 0, 0],
    ![5, 1, 2, 1, 1, 0, 0],
    ![5, 1, 2, 1, 1, 0, 0],
    ![1, 1, 2, 1, 1, 0, 0],
    ![1, 1, 2, 1, 1, 0, 0],
    ![1, 1, 2, 1, 1, 0, 0],
    ![1, 1, 2, 1, 1, 0, 0],
    ![1, 1, 2, 1, 1, 0, 0],
    ![1, 1, 2, 1, 1, 4, 0],
    ![1, 1, 2, 1, 1, 4, 0],
    ![3, 1, 2, 1, 1, 4, 0],
    ![3, 0, 2, 1, 1, 4, 0],
    ![3, 0, 0, 1, 1, 4, 0],
    ![3, 0, 0, 1, 1, 4, 0],
    ![3, 0, 0, 1, 1, 4, 0],
    ![3, 0, 0, 1, 1, 0, 0],
    ![3, 0, 0, 1, 1, 0, 0],
    ![3, 0, 0, 1, 1, 0, 0],
    ![3, 0, 0, 1, 1, 0, 0],
    ![3, 0, 0, 1, 1, 0, 0],
    ![3, 0, 0, 5, 1, 0, 0],
    ![3, 0, 0, 5, 1, 0, 0],
    ![3, 0, 0, 5, 1, 2, 0],
    ![3, 0, 0, 5, 1, 2, 1],
    ![1, 0, 0, 5, 1, 2, 1],
    ![1, 0, 0, 5, 1, 2, 1],
    ![1, 0, 0, 5, 1, 2, 1],
    ![1, 0, 0, 1, 1, 2, 1],
    ![1, 0, 0, 1, 1, 2, 1],
    ![1, 0, 0, 1, 1, 2, 1],
    ![1, 0, 0, 1, 1, 2, 1],
    ![1, 0, 0, 1, 1, 2, 1],
    ![1, 4, 0, 1, 1, 2, 1],
    ![1, 4, 0, 1, 1, 2, 1],
    ![1, 4, 0, 3, 1, 2, 1],
    ![1, 4, 0, 3, 0, 2, 1],
    ![1, 4, 0, 3, 0, 0, 1],
    ![1, 4, 0, 3, 0, 0, 1],
    ![1, 4, 0, 3, 0, 0, 1],
    ![1, 0, 0, 3, 0, 0, 1],
    ![1, 0, 0, 3, 0, 0, 1],
    ![1, 0, 0, 3, 0, 0, 1],
    ![1, 0, 0, 3, 0, 0, 1],
    ![1, 0, 0, 3, 0, 0, 1],
    ![1, 0, 0, 3, 0, 0, 5],
    ![1, 0, 0, 3, 0, 0, 5],
    ![1, 2, 0, 3, 0, 0, 5],
    ![1, 2, 1, 3, 0, 0, 5],
    ![1, 2, 1, 1, 0, 0, 5],
    ![1, 2, 1, 1, 0, 0, 5],
    ![1, 2, 1, 1, 0, 0, 5],
    ![1, 2, 1, 1, 0, 0, 1],
    ![1, 2, 1, 1, 0, 0, 1],
    ![1, 2, 1, 1, 0, 0, 1],
    ![1, 2, 1, 1, 0, 0, 1],
    ![1, 2, 1, 1, 0, 0, 1],
    ![1, 2, 1, 1, 4, 0, 1],
    ![1, 2, 1, 1, 4, 0, 1],
    ![1, 2, 1, 1, 4, 0, 3],
    ![0, 2, 1, 1, 4, 0, 3],
    ![0, 0, 1, 1, 4, 0, 3],
    ![0, 0, 1, 1, 4, 0, 3],
    ![0, 0, 1, 1, 4, 0, 3],
    ![0, 0, 1, 1, 0, 0, 3],
    ![0, 0, 1, 1, 0, 0, 3],
    ![0, 0, 1, 1, 0, 0, 3],
    ![0, 0, 1, 1, 0, 0, 3],
    ![0, 0, 1, 1, 0, 0, 3],
    ![0, 0, 5, 1, 0, 0, 3],
    ![0, 0, 5, 1, 0, 0, 3],
    ![0, 0, 5, 1, 2, 0, 3],
    ![0, 0, 5, 1, 2, 1, 3],
    ![0, 0, 5, 1, 2, 1, 1],
    ![0, 0, 5, 1, 2, 1, 1],
    ![0, 0, 5, 1, 2, 1, 1],
    ![0, 0, 1, 1, 2, 1, 1],
    ![0, 0, 1, 1, 2, 1, 1],
    ![0, 0, 1, 1, 2, 1, 1],
    ![0, 0, 1, 1, 2, 1, 1],
    ![0, 0, 1, 1, 2, 1, 1],
    ![4, 0, 1, 1, 2, 1, 1],
    ![4, 0, 1, 1, 2, 1, 1],
    ![4, 0, 3, 1, 2, 1, 1],
    ![4, 0, 3, 0, 2, 1, 1],
    ![4, 0, 3, 0, 0, 1, 1],
    ![4, 0, 3, 0, 0, 1, 1],
    ![4, 0, 3, 0, 0, 1, 1],
    ![0, 0, 3, 0, 0, 1, 1],
    ![0, 0, 3, 0, 0, 1, 1],
    ![0, 0, 3, 0, 0, 1, 1],
    ![0, 0, 3, 0, 0, 1, 1],
    ![0, 0, 3, 0, 0, 1, 1],
    ![0, 0, 3, 0, 0, 5, 1],
    ![0, 0, 3, 0, 0, 5, 1],
    ![2, 0, 3, 0, 0, 5, 1],
    ![2, 1, 3, 0, 0, 5, 1],
    ![2, 1, 1, 0, 0, 5, 1],
    ![2, 1, 1, 0, 0, 5, 1],
    ![2, 1, 1, 0, 0, 5, 1],
    ![2, 1, 1, 0, 0, 1, 1],
    ![2, 1, 1, 0, 0, 1, 1],
    ![2, 1, 1, 0, 0, 1, 1],
    ![2, 1, 1, 0, 0, 1, 1],
    ![2, 1, 1, 0, 0, 1, 1],
    ![2, 1, 1, 4, 0, 1, 1],
    ![2, 1, 1, 4, 0, 1, 1],
    ![2, 1, 1, 4, 0, 3, 1],
    ![2, 1, 1, 4, 0, 3, 0],
    ![0, 1, 1, 4, 0, 3, 0],
    ![0, 1, 1, 4, 0, 3, 0],
    ![0, 1, 1, 4, 0, 3, 0],
    ![0, 1, 1, 0, 0, 3, 0],
    ![0, 1, 1, 0, 0, 3, 0],
    ![0, 1, 1, 0, 0, 3, 0],
    ![0, 1, 1, 0, 0, 3, 0],
    ![0, 1, 1, 0, 0, 3, 0],
    ![0, 5, 1, 0, 0, 3, 0],
    ![0, 5, 1, 0, 0, 3, 0],
    ![0, 5, 1, 2, 0, 3, 0],
    ![0, 5, 1, 2, 1, 3, 0],
    ![0, 5, 1, 2, 1, 1, 0],
    ![0, 5, 1, 2, 1, 1, 0],
    ![0, 5, 1, 2, 1, 1, 0],
    ![0, 1, 1, 2, 1, 1, 0],
    ![0, 1, 1, 2, 1, 1, 0],
    ![0, 1, 1, 2, 1, 1, 0],
    ![0, 1, 1, 2, 1, 1, 0],
    ![0, 1, 1, 2, 1, 1, 0],
    ![0, 1, 1, 2, 1, 1, 4],
    ![0, 1, 1, 2, 1, 1, 4],
    ![0, 3, 1, 2, 1, 1, 4],
    ![0, 3, 0, 2, 1, 1, 4],
    ![0, 3, 0, 0, 1, 1, 4],
    ![0, 3, 0, 0, 1, 1, 4],
    ![0, 3, 0, 0, 1, 1, 4],
    ![0, 3, 0, 0, 1, 1, 0],
    ![0, 3, 0, 0, 1, 1, 0],
    ![0, 3, 0, 0, 1, 1, 0],
    ![0, 3, 0, 0, 1, 1, 0],
    ![0, 3, 0, 0, 1, 1, 0],
    ![0, 3, 0, 0, 5, 1, 0],
    ![0, 3, 0, 0, 5, 1, 0],
    ![0, 3, 0, 0, 5, 1, 2],
    ![1, 3, 0, 0, 5, 1, 2],
    ![1, 1, 0, 0, 5, 1, 2],
    ![1, 1, 0, 0, 5, 1, 2],
    ![1, 1, 0, 0, 5, 1, 2],
    ![1, 1, 0, 0, 1, 1, 2],
    ![1, 1, 0, 0, 1, 1, 2]]
/-- The successor of a state of lasso `A`: `nxA i` is the next state after `i`, cyclically through the `168` states (`1, 2, …, 167, 0`). -/
def nxA : Fin 168 → Fin 168 :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 0]
/-- The active robot of lasso `A`: `acA i` is the robot `Fin 7` that moves at state `i`, cycling `0, 1, …, 6, 0, 1, …` through the `168` states. -/
def acA : Fin 168 → Fin 7 :=
  ![0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6]
/-- The canonical class of a state of lasso `A`: `clsA i` is the index `Fin 8` into the canonical tables `cc8`, `cv8` and `cdA` giving the canonical configuration that state `i` is brought to by the automorphism indexed by `pmA i` and the offset `trA i`. -/
def clsA : Fin 168 → Fin 8 :=
  ![1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1, 1, 1, 0, 5, 2, 7, 7, 4, 4, 3, 1, 1]
/-- The permutation of a state of lasso `A`: `pmA i` indexes `permT`, hence the permutation `permT (pmA i)` of the directions `a, b, e` used to bring state `i` to its canonical class `clsA i`. -/
def pmA : Fin 168 → Fin 6 :=
  ![0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 0, 2]
/-- The translation code of a state of lasso `A`: `trA i` is the cube code `m : Fin 8` of the offset `nd8 y a b e (trA i)` used, with `pmA i`, to bring state `i` to its canonical class `clsA i`. -/
def trA : Fin 168 → Fin 8 :=
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]
/-- The starting codes of lasso `A`: `startA r` is the initial cube code of robot `r : Fin 7` in the `vOnA` run, namely `![1, 1, 0, 0, 1, 1, 2]`; this is the first row `orbA 0`. -/
def startA : Fin 7 → Fin 8 := ![1, 1, 0, 0, 1, 1, 2]

/-- The lasso `B` positions: for each state `i : Fin 120` and robot `r : Fin 6`, the cube code `orbB i r` of that robot's node in the `vOnB` run (the answer-`b` lasso, destination table `cdB`), in the cube of `y` along `a, b, e`. The first row is `startB`. -/
def orbB : Fin 120 → Fin 6 → Fin 8 :=
  ![![1, 1, 0, 0, 2, 2],
    ![1, 1, 0, 0, 2, 2],
    ![1, 1, 0, 0, 2, 2],
    ![1, 1, 4, 0, 2, 2],
    ![1, 1, 4, 0, 2, 2],
    ![1, 1, 4, 0, 3, 2],
    ![1, 1, 4, 0, 3, 3],
    ![1, 1, 4, 0, 3, 3],
    ![1, 1, 4, 0, 3, 3],
    ![1, 1, 0, 0, 3, 3],
    ![1, 1, 0, 0, 3, 3],
    ![1, 1, 0, 0, 3, 3],
    ![1, 1, 0, 0, 3, 3],
    ![5, 1, 0, 0, 3, 3],
    ![5, 1, 0, 0, 3, 3],
    ![5, 1, 2, 0, 3, 3],
    ![5, 1, 2, 2, 3, 3],
    ![5, 1, 2, 2, 3, 3],
    ![5, 1, 2, 2, 3, 3],
    ![1, 1, 2, 2, 3, 3],
    ![1, 1, 2, 2, 3, 3],
    ![1, 1, 2, 2, 3, 3],
    ![1, 1, 2, 2, 3, 3],
    ![1, 1, 2, 2, 7, 3],
    ![1, 1, 2, 2, 7, 3],
    ![0, 1, 2, 2, 7, 3],
    ![0, 0, 2, 2, 7, 3],
    ![0, 0, 2, 2, 7, 3],
    ![0, 0, 2, 2, 7, 3],
    ![0, 0, 2, 2, 3, 3],
    ![0, 0, 2, 2, 3, 3],
    ![0, 0, 2, 2, 3, 3],
    ![0, 0, 2, 2, 3, 3],
    ![0, 0, 6, 2, 3, 3],
    ![0, 0, 6, 2, 3, 3],
    ![0, 0, 6, 2, 1, 3],
    ![0, 0, 6, 2, 1, 1],
    ![0, 0, 6, 2, 1, 1],
    ![0, 0, 6, 2, 1, 1],
    ![0, 0, 2, 2, 1, 1],
    ![0, 0, 2, 2, 1, 1],
    ![0, 0, 2, 2, 1, 1],
    ![0, 0, 2, 2, 1, 1],
    ![4, 0, 2, 2, 1, 1],
    ![4, 0, 2, 2, 1, 1],
    ![4, 0, 3, 2, 1, 1],
    ![4, 0, 3, 3, 1, 1],
    ![4, 0, 3, 3, 1, 1],
    ![4, 0, 3, 3, 1, 1],
    ![0, 0, 3, 3, 1, 1],
    ![0, 0, 3, 3, 1, 1],
    ![0, 0, 3, 3, 1, 1],
    ![0, 0, 3, 3, 1, 1],
    ![0, 0, 3, 3, 5, 1],
    ![0, 0, 3, 3, 5, 1],
    ![2, 0, 3, 3, 5, 1],
    ![2, 2, 3, 3, 5, 1],
    ![2, 2, 3, 3, 5, 1],
    ![2, 2, 3, 3, 5, 1],
    ![2, 2, 3, 3, 1, 1],
    ![2, 2, 3, 3, 1, 1],
    ![2, 2, 3, 3, 1, 1],
    ![2, 2, 3, 3, 1, 1],
    ![2, 2, 7, 3, 1, 1],
    ![2, 2, 7, 3, 1, 1],
    ![2, 2, 7, 3, 0, 1],
    ![2, 2, 7, 3, 0, 0],
    ![2, 2, 7, 3, 0, 0],
    ![2, 2, 7, 3, 0, 0],
    ![2, 2, 3, 3, 0, 0],
    ![2, 2, 3, 3, 0, 0],
    ![2, 2, 3, 3, 0, 0],
    ![2, 2, 3, 3, 0, 0],
    ![6, 2, 3, 3, 0, 0],
    ![6, 2, 3, 3, 0, 0],
    ![6, 2, 1, 3, 0, 0],
    ![6, 2, 1, 1, 0, 0],
    ![6, 2, 1, 1, 0, 0],
    ![6, 2, 1, 1, 0, 0],
    ![2, 2, 1, 1, 0, 0],
    ![2, 2, 1, 1, 0, 0],
    ![2, 2, 1, 1, 0, 0],
    ![2, 2, 1, 1, 0, 0],
    ![2, 2, 1, 1, 4, 0],
    ![2, 2, 1, 1, 4, 0],
    ![3, 2, 1, 1, 4, 0],
    ![3, 3, 1, 1, 4, 0],
    ![3, 3, 1, 1, 4, 0],
    ![3, 3, 1, 1, 4, 0],
    ![3, 3, 1, 1, 0, 0],
    ![3, 3, 1, 1, 0, 0],
    ![3, 3, 1, 1, 0, 0],
    ![3, 3, 1, 1, 0, 0],
    ![3, 3, 5, 1, 0, 0],
    ![3, 3, 5, 1, 0, 0],
    ![3, 3, 5, 1, 2, 0],
    ![3, 3, 5, 1, 2, 2],
    ![3, 3, 5, 1, 2, 2],
    ![3, 3, 5, 1, 2, 2],
    ![3, 3, 1, 1, 2, 2],
    ![3, 3, 1, 1, 2, 2],
    ![3, 3, 1, 1, 2, 2],
    ![3, 3, 1, 1, 2, 2],
    ![7, 3, 1, 1, 2, 2],
    ![7, 3, 1, 1, 2, 2],
    ![7, 3, 0, 1, 2, 2],
    ![7, 3, 0, 0, 2, 2],
    ![7, 3, 0, 0, 2, 2],
    ![7, 3, 0, 0, 2, 2],
    ![3, 3, 0, 0, 2, 2],
    ![3, 3, 0, 0, 2, 2],
    ![3, 3, 0, 0, 2, 2],
    ![3, 3, 0, 0, 2, 2],
    ![3, 3, 0, 0, 6, 2],
    ![3, 3, 0, 0, 6, 2],
    ![1, 3, 0, 0, 6, 2],
    ![1, 1, 0, 0, 6, 2],
    ![1, 1, 0, 0, 6, 2],
    ![1, 1, 0, 0, 6, 2],
    ![1, 1, 0, 0, 2, 2]]
def nxB : Fin 120 → Fin 120 :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 0]
def acB : Fin 120 → Fin 6 :=
  ![0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5]
def clsB : Fin 120 → Fin 8 :=
  ![1, 1, 0, 5, 2, 7, 4, 4, 3, 1, 1, 1, 0, 5, 2, 7, 4, 4, 3, 1, 1, 1, 0, 5, 2, 7, 4, 4, 3, 1, 1, 1, 0, 5, 2, 7, 4, 4, 3, 1, 1, 1, 0, 5, 2, 7, 4, 4, 3, 1, 1, 1, 0, 5, 2, 7, 4, 4, 3, 1, 1, 1, 0, 5, 2, 7, 4, 4, 3, 1, 1, 1, 0, 5, 2, 7, 4, 4, 3, 1, 1, 1, 0, 5, 2, 7, 4, 4, 3, 1, 1, 1, 0, 5, 2, 7, 4, 4, 3, 1, 1, 1, 0, 5, 2, 7, 4, 4, 3, 1, 1, 1, 0, 5, 2, 7, 4, 4, 3, 1]
def pmB : Fin 120 → Fin 6 :=
  ![0, 0, 0, 0, 2, 2, 4, 4, 4, 0, 2, 2, 0, 0, 0, 0, 5, 5, 5, 2, 0, 0, 0, 0, 2, 2, 4, 4, 4, 0, 2, 2, 0, 0, 0, 0, 5, 5, 5, 2, 0, 0, 0, 0, 2, 2, 4, 4, 4, 0, 2, 2, 0, 0, 0, 0, 5, 5, 5, 2, 0, 0, 0, 0, 2, 2, 4, 4, 4, 0, 2, 2, 0, 0, 0, 0, 5, 5, 5, 2, 0, 0, 0, 0, 2, 2, 4, 4, 4, 0, 2, 2, 0, 0, 0, 0, 5, 5, 5, 2, 0, 0, 0, 0, 2, 2, 4, 4, 4, 0, 2, 2, 0, 0, 0, 0, 5, 5, 5, 2]
def trB : Fin 120 → Fin 8 :=
  ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0]
def startB : Fin 6 → Fin 8 := ![1, 1, 0, 0, 2, 2]

theorem gCt_eq : ∀ p m n, gCt p m n = gC p m n := by decide +kernel

/-- The canonical configurations (codes, padded to five robots): `0` the path `x, y, z` seen
from the centre `y`, `1` the same path seen from the endpoint `x`, `2` the claw `y; x, z, w`
seen from the leaf `x`, `3` the P4 `w, y, z, y+a+b` seen from the endpoint `y+a+b`, `4` the
same P4 seen from the inner node `y`, `5` the claw seen from its centre `y`, `6` two adjacent
nodes `y, x` seen from `y`, `7` the square `y, x, y+a+b, z` with the pendant `w` seen from `x`. -/
def cc8 : Fin 8 → Fin 5 → Fin 8 :=
  ![![1, 0, 2, 2, 2], ![1, 0, 2, 2, 2], ![1, 0, 2, 4, 4], ![4, 0, 2, 3, 3], ![4, 0, 2, 3, 3],
    ![0, 1, 2, 4, 4], ![0, 1, 1, 1, 1], ![0, 1, 2, 3, 4]]
/-- The canonical active node. -/
def cv8 : Fin 8 → Fin 8 := ![0, 1, 1, 3, 0, 0, 0, 1]
/-- The canonical destinations when the square robot moves along `a` (onto `y`). -/
def cdA : Fin 8 → Fin 8 := ![4, 1, 3, 2, 0, 0, 1, 0]
/-- The canonical destinations when the square robot moves along `b` (onto `y+a+b`). -/
def cdB : Fin 8 → Fin 8 := ![4, 1, 3, 2, 0, 0, 1, 3]

/-- The table conditions of a lasso at the state `i`. -/
abbrev TabOk {k N : ℕ} (cd : Fin 8 → Fin 8) (orb : Fin N → Fin k → Fin 8) (nx : Fin N → Fin N)
    (ac : Fin N → Fin k) (cls : Fin N → Fin 8) (pm : Fin N → Fin 6) (tr : Fin N → Fin 8)
    (i : Fin N) : Prop :=
  (∀ n, (∃ r, orb i r = n) ↔ (∃ r, gCt (pm i) (tr i) (cc8 (cls i) r) = n)) ∧
    orb i (ac i) = gCt (pm i) (tr i) (cv8 (cls i)) ∧
    Function.update (orb i) (ac i) (gCt (pm i) (tr i) (cd (cls i))) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered.** -/
theorem lasso_never (u : HRule) {d k N : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : Wd d)
    {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hinj : Function.Injective (dir3 a b e)) (cd : Fin 8 → Fin 8)
    (ρ : Fin 8 → Equiv.Perm (Fin d))
    (hrule : ∀ j, hdest (nd8 y a b e (cv8 j)) (ρ j) (u.move d (hview .none
      (fun r => nd8 y a b e (cc8 j r)) (nd8 y a b e (cv8 j)) (ρ j))) = nd8 y a b e (cd j))
    (orb : Fin N → Fin k → Fin 8) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 8) (pm : Fin N → Fin 6) (tr : Fin N → Fin 8) (i0 : Fin N)
    (hac0 : (ac i0).val = 0) (htab : ∀ i, TabOk cd orb nx ac cls pm tr i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => nd8 y a b e (orb i0 r)⟩ := by
  simp only [TabOk, gCt_eq] at htab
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
  refine not_solves_of (mkExec hd hk _ u (fun t r => nd8 y a b e (orb (idxL nx i0 t) r))
    (fun t _ => sig hinj (permT (pm (idxL nx i0 t))) * ρ (cls (idxL nx i0 t))) rfl
    (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    obtain ⟨h1, h2, h3, -, -⟩ := htab (idxL nx i0 t)
    set i := idxL nx i0 t with hi
    show (fun r => nd8 y a b e (orb (nx i) r)) = _
    set p := pm i
    set cl := cls i
    set m := tr i
    have hp : nd8 y a b e (orb i (ac i)) =
        gG (sig hinj (permT p)) (nd8 y a b e m) y (nd8 y a b e (cv8 cl)) := by
      rw [h2, g_nd8C y hab hea heb]
    have hocc : ∀ w, (∃ r, nd8 y a b e (orb i r) = w) ↔
        (∃ r, gG (sig hinj (permT p)) (nd8 y a b e m) y (nd8 y a b e (cc8 cl r)) = w) := by
      intro w
      simp only [g_nd8C y hab hea heb]
      constructor
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := (h1 (orb i r)).mp ⟨r, rfl⟩
        exact ⟨r', by rw [hr']⟩
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := (h1 _).mpr ⟨r, rfl⟩
        exact ⟨r', by rw [hr']⟩
    show _ = Function.update (fun r => nd8 y a b e (orb i r)) (ac i)
      (hdest (nd8 y a b e (orb i (ac i))) (sig hinj (permT p) * ρ cl)
        (u.move d (hview .none (fun r => nd8 y a b e (orb i r)) (nd8 y a b e (orb i (ac i)))
          (sig hinj (permT p) * ρ cl))))
    rw [hp, view_gG (sig hinj (permT p)) (ρ cl) (nd8 y a b e m) y
      (fun r => nd8 y a b e (cc8 cl r)) _ _ hocc, hdest_gG, hrule cl, g_nd8C y hab hea heb, ← h3]
    funext r
    by_cases hr : r = ac i
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  · obtain ⟨r, hr⟩ := (htab (idxL nx i0 t)).2.2.2.2
    exact hr (nd8_inj y hab hea heb (hg r _))

/-- Two families of robots with the same occupied nodes. -/
theorem occ_of {d k k' : ℕ} (c : Fin k → Wd d) (c' : Fin k' → Wd d) (f : Fin k → Fin k')
    (g : Fin k' → Fin k) (hf : ∀ r, c r = c' (f r)) (hg : ∀ r, c' r = c (g r)) :
    ∀ w, (∃ r, c r = w) ↔ (∃ r, c' r = w) := by
  intro w
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨f r, (hf r).symm⟩
  · rintro ⟨r, rfl⟩; exact ⟨g r, (hg r).symm⟩

/-! ## 5. The rule's known answers on the canonical configurations -/

theorem rule0 (u : HRule) {d : ℕ} (y : Fin d → Bool) (a b e : Fin d)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e) :
    hdest (nd8 y a b e 0) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc8 0 r))
      (nd8 y a b e 0) 1)) = nd8 y a b e 4 := by
  rw [view_occ (fun r => nd8 y a b e (cc8 0 r)) ![flipR y a, y, flipR y b] _ _
    (occ_of _ _ ![0, 1, 2, 2, 2] ![0, 1, 2]
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_1, nd8_2])
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_1, nd8_2])),
    nd8_0, hC, hdest_one, nd8_4]

theorem rule1 (u : HRule) {d : ℕ} (y : Fin d → Bool) (a b e : Fin d)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none) :
    hdest (nd8 y a b e 1) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc8 1 r))
      (nd8 y a b e 1) 1)) = nd8 y a b e 1 := by
  rw [view_occ (fun r => nd8 y a b e (cc8 1 r)) ![flipR y a, y, flipR y b] _ _
    (occ_of _ _ ![0, 1, 2, 2, 2] ![0, 1, 2]
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_1, nd8_2])
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_1, nd8_2])),
    nd8_1, hE]
  rfl

theorem occ2 {d : ℕ} (y : Fin d → Bool) (a b e : Fin d) : ∀ w, (∃ r, nd8 y a b e (cc8 2 r) = w) ↔
    (∃ r, ![flipR y a, y, flipR y b, flipR y e] r = w) :=
  occ_of _ _ ![0, 1, 2, 3, 3] ![0, 1, 2, 3]
    (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_1, nd8_2, nd8_4])
    (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_1, nd8_2, nd8_4])

theorem rule3 (u : HRule) {d : ℕ} (y : Fin d → Bool) (a b e : Fin d)
    (hP : u.move d (hview .none ![flipR y e, y, flipR y b, flipR (flipR y b) a]
      (flipR (flipR y b) a) 1) = some a) :
    hdest (nd8 y a b e 3) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc8 3 r))
      (nd8 y a b e 3) 1)) = nd8 y a b e 2 := by
  rw [view_occ (fun r => nd8 y a b e (cc8 3 r)) ![flipR y e, y, flipR y b, flipR (flipR y b) a]
    _ _ (occ_of _ _ ![0, 1, 2, 3, 3] ![0, 1, 2, 3]
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_2, nd8_3, nd8_4])
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_2, nd8_3, nd8_4])),
    nd8_3, hP, hdest_one, flipR_flipR, nd8_2]

theorem rule4 (u : HRule) {d : ℕ} (y : Fin d → Bool) (a b e : Fin d)
    (hI : u.move d (hview .none ![flipR y e, y, flipR y b, flipR (flipR y b) a] y 1)
      = none) :
    hdest (nd8 y a b e 0) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc8 4 r))
      (nd8 y a b e 0) 1)) = nd8 y a b e 0 := by
  rw [view_occ (fun r => nd8 y a b e (cc8 4 r)) ![flipR y e, y, flipR y b, flipR (flipR y b) a]
    _ _ (occ_of _ _ ![0, 1, 2, 3, 3] ![0, 1, 2, 3]
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_2, nd8_3, nd8_4])
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_2, nd8_3, nd8_4])),
    nd8_0, hI]
  rfl

theorem rule5 (u : HRule) {d : ℕ} (y : Fin d → Bool) (a b e : Fin d)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = none) :
    hdest (nd8 y a b e 0) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc8 5 r))
      (nd8 y a b e 0) 1)) = nd8 y a b e 0 := by
  rw [view_occ (fun r => nd8 y a b e (cc8 5 r)) ![y, flipR y a, flipR y b, flipR y e]
    _ _ (occ_of _ _ ![0, 1, 2, 3, 3] ![0, 1, 2, 3]
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_1, nd8_2, nd8_4])
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_1, nd8_2, nd8_4])),
    nd8_0, hQ]
  rfl

theorem rule6 (u : HRule) {d : ℕ} (y : Fin d → Bool) (a b e : Fin d)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a) :
    hdest (nd8 y a b e 0) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc8 6 r))
      (nd8 y a b e 0) 1)) = nd8 y a b e 1 := by
  rw [view_occ (fun r => nd8 y a b e (cc8 6 r)) ![y, flipR y a]
    _ _ (occ_of _ _ ![0, 1, 1, 1, 1] ![0, 1]
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_1])
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_1])),
    nd8_0, hA, hdest_one, nd8_1]

theorem view7 {d : ℕ} (y : Fin d → Bool) (a b e : Fin d) :
    hview .none (fun r => nd8 y a b e (cc8 7 r)) (nd8 y a b e 1) 1 =
      hview .none ![y, flipR y a, flipR y b, flipR (flipR y b) a, flipR y e] (flipR y a) 1 := by
  rw [view_occ (fun r => nd8 y a b e (cc8 7 r))
    ![y, flipR y a, flipR y b, flipR (flipR y b) a, flipR y e]
    _ _ (occ_of _ _ ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4]
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_1, nd8_2, nd8_3, nd8_4])
      (by intro r; fin_cases r <;> simp [cc8, nd8_0, nd8_1, nd8_2, nd8_3, nd8_4])),
    nd8_1]

/-- The claw leaf: some frame makes it move along `b`. -/
theorem rule2 (u : HRule) {d : ℕ} (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) (hinj : Function.Injective (dir3 a b e))
    (g : Fin d) (hg : g = b ∨ g = e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g) :
    ∃ ρK : Equiv.Perm (Fin d), hdest (nd8 y a b e 1) ρK (u.move d (hview .none
      (fun r => nd8 y a b e (cc8 2 r)) (nd8 y a b e 1) ρK)) = nd8 y a b e 3 := by
  rcases hg with hgb | hge
  · rw [hgb] at hK
    refine ⟨1, ?_⟩
    rw [view_occ _ _ _ _ (occ2 y a b e), nd8_1, hK, hdest_one, nd8_3']
  · rw [hge] at hK
    refine ⟨sig hinj (permT 1), ?_⟩
    have hx : gG (sig hinj (permT 1)) (nd8 y a b e 0) y (nd8 y a b e 1) = nd8 y a b e 1 := by
      rw [g_nd8C y hab hea heb]; rfl
    have hocc : ∀ w, (∃ r, nd8 y a b e (cc8 2 r) = w) ↔
        (∃ r, gG (sig hinj (permT 1)) (nd8 y a b e 0) y (nd8 y a b e (cc8 2 r)) = w) := by
      intro w
      simp only [g_nd8C y hab hea heb]
      constructor
      · rintro ⟨r, rfl⟩
        fin_cases r
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨2, rfl⟩]
      · rintro ⟨r, rfl⟩
        fin_cases r
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨2, rfl⟩]
    have hv := view_gG (sig hinj (permT 1)) 1 (nd8 y a b e 0) y
      (fun r => nd8 y a b e (cc8 2 r)) (fun r => nd8 y a b e (cc8 2 r)) (nd8 y a b e 1) hocc
    have hd' := hdest_gG (sig hinj (permT 1)) 1 (nd8 y a b e 0) y (nd8 y a b e 1)
    rw [hx, mul_one] at hv hd'
    rw [hv, hd', view_occ _ _ _ _ (occ2 y a b e), nd8_1, hK, hdest_one, ← nd8_5,
      g_nd8C y hab hea heb]
    rfl

/-! ## 6. The two lassos -/

set_option maxRecDepth 100000 in
theorem tabA : ∀ i, TabOk cdA orbA nxA acA clsA pmA trA i := by decide +kernel

set_option maxRecDepth 100000 in
theorem tabB : ∀ i, TabOk cdB orbB nxB acB clsB pmB trB i := by decide +kernel

theorem inj3 {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) :
    Function.Injective (dir3 a b e) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [dir3, Ne.symm hab, Ne.symm hea, Ne.symm heb]

/-- **The square robot moves along `a`** (onto `y`): seven robots on `x, x, y, y, x, x, z`; the
run returns after 168 rounds to its start, never gathered. -/
theorem vOnA (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (g : Fin d) (hg : g = b ∨ g = e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = none)
    (hP : u.move d (hview .none ![flipR y e, y, flipR y b, flipR (flipR y b) a] (flipR (flipR y b) a) 1) = some a)
    (hI : u.move d (hview .none ![flipR y e, y, flipR y b, flipR (flipR y b) a] y 1) = none)
    (hV : u.move d (hview .none ![y, flipR y a, flipR y b, flipR (flipR y b) a, flipR y e] (flipR y a) 1) = some a) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hinj := inj3 hab hea heb
  obtain ⟨ρK, hK'⟩ := rule2 u y a b e hab hea heb hinj g hg hK
  have hrule : ∀ j, hdest (nd8 y a b e (cv8 j)) (![1, 1, ρK, 1, 1, 1, 1, 1] j) (u.move d
      (hview .none (fun r => nd8 y a b e (cc8 j r)) (nd8 y a b e (cv8 j))
        (![1, 1, ρK, 1, 1, 1, 1, 1] j))) = nd8 y a b e (cdA j) := by
    intro j
    fin_cases j
    · exact rule0 u y a b e hC
    · exact rule1 u y a b e hE
    · exact hK'
    · exact rule3 u y a b e hP
    · exact rule4 u y a b e hI
    · exact rule5 u y a b e hQ
    · exact rule6 u y a b e hA
    · show hdest (nd8 y a b e 1) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc8 7 r))
        (nd8 y a b e 1) 1)) = nd8 y a b e 0
      rw [view7, hV, nd8_1, hdest_one, flipR_flipR, nd8_0]
  refine ⟨7, by norm_num, fun r => nd8 y a b e (startA r), fun j => ?_, ⟨0, nd8_1 y a b e⟩,
    ⟨2, nd8_0 y a b e⟩, ⟨6, nd8_2 y a b e⟩,
    lasso_never u hd (by norm_num) y hab hea heb hinj cdA _ hrule orbA nxA acA clsA pmA trA 0
      rfl tabA⟩
  fin_cases j <;> first
    | exact Or.inl (nd8_1 y a b e)
    | exact Or.inr (Or.inl (nd8_0 y a b e))
    | exact Or.inr (Or.inr (nd8_2 y a b e))

/-- **The square robot moves along `b`** (onto `y+a+b`): six robots on `x, x, y, y, z, z`; the
run returns after 120 rounds to its start, never gathered. -/
theorem vOnB (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (g : Fin d) (hg : g = b ∨ g = e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = none)
    (hP : u.move d (hview .none ![flipR y e, y, flipR y b, flipR (flipR y b) a] (flipR (flipR y b) a) 1) = some a)
    (hI : u.move d (hview .none ![flipR y e, y, flipR y b, flipR (flipR y b) a] y 1) = none)
    (hV : u.move d (hview .none ![y, flipR y a, flipR y b, flipR (flipR y b) a, flipR y e] (flipR y a) 1) = some b) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hinj := inj3 hab hea heb
  obtain ⟨ρK, hK'⟩ := rule2 u y a b e hab hea heb hinj g hg hK
  have hrule : ∀ j, hdest (nd8 y a b e (cv8 j)) (![1, 1, ρK, 1, 1, 1, 1, 1] j) (u.move d
      (hview .none (fun r => nd8 y a b e (cc8 j r)) (nd8 y a b e (cv8 j))
        (![1, 1, ρK, 1, 1, 1, 1, 1] j))) = nd8 y a b e (cdB j) := by
    intro j
    fin_cases j
    · exact rule0 u y a b e hC
    · exact rule1 u y a b e hE
    · exact hK'
    · exact rule3 u y a b e hP
    · exact rule4 u y a b e hI
    · exact rule5 u y a b e hQ
    · exact rule6 u y a b e hA
    · show hdest (nd8 y a b e 1) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc8 7 r))
        (nd8 y a b e 1) 1)) = nd8 y a b e 3
      rw [view7, hV, nd8_1, hdest_one, nd8_3']
  refine ⟨6, by norm_num, fun r => nd8 y a b e (startB r), fun j => ?_, ⟨0, nd8_1 y a b e⟩,
    ⟨2, nd8_0 y a b e⟩, ⟨4, nd8_2 y a b e⟩,
    lasso_never u hd (by norm_num) y hab hea heb hinj cdB _ hrule orbB nxB acB clsB pmB trB 0
      rfl tabB⟩
  fin_cases j <;> first
    | exact Or.inl (nd8_1 y a b e)
    | exact Or.inr (Or.inl (nd8_0 y a b e))
    | exact Or.inr (Or.inr (nd8_2 y a b e))

/-! ## 7. The main case -/

/-- Square with a pendant, robot at `x`: the robot at `x` moves along `a` (onto `y`) or along `b` (onto `flipR (flipR y b) a`). -/
theorem path3_bad_clawSide_qStay_pInner_iStay_vOnAB (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (g : Fin d) (hg : g = b ∨ g = e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = none)
    (hP : u.move d (hview .none ![flipR y e, y, flipR y b, flipR (flipR y b) a] (flipR (flipR y b) a) 1) = some a)
    (hI : u.move d (hview .none ![flipR y e, y, flipR y b, flipR (flipR y b) a] y 1) = none)
    (hV : u.move d (hview .none ![y, flipR y a, flipR y b, flipR (flipR y b) a, flipR y e] (flipR y a) 1) = some a ∨
      u.move d (hview .none ![y, flipR y a, flipR y b, flipR (flipR y b) a, flipR y e] (flipR y a) 1) = some b) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  rcases hV with h | h
  · exact vOnA u hd y a b e hab hea heb hA hE hC g hg hK hQ hP hI h
  · exact vOnB u hd y a b e hab hea heb hA hE hC g hg hK hQ hP hI h

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawSideQStayPInnerIStayVOnAB
