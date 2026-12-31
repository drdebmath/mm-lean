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
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.LassoNeverCommon

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, claw leaf sideways, claw centre leaves the cube, P4 endpoint stays; P4 inner robot: the inner robot stays

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1579 (`path3_bad_clawSide_qOut_pStay`, `HypercubeUPath3ClawSideQOutPStay.lean`).  Path
`x = flipR y a`, `y`, `z = flipR y b`; the endpoint stays (`hE`), the centre moves along
`e ∉ {a, b}` (`hC`), a lone star leaf leaves the cube along `f` (`hL`), a claw leaf moves along
`b` or `e` (`hK`), the claw centre leaves the cube along `h ∉ {a, b, e}` (`hQ`), an endpoint robot of the path
`P4 = flipR y e, y, flipR y b, flipR (flipR y b) a` stays (`hP`).  `hI` is the rule's answer for the
inner robot of that P4 at `y` (frame `1`): the inner robot stays.

Proof: four robots on `x, y, z, y` (round robin `0, 1, 2, 3`).  Round 0: the endpoint `x` stays;
round 1: the centre moves to `w = y+e`; round 2: the claw leaf `z` moves sideways along `a` to
`y+a+b` (the adversary's frame swaps `a` and `b`); then the P4 `w, y, x, y+a+b` is frozen (its
endpoints by `hP`, its inner robots by `hI`), never gathered.  The claw-centre answer `hQ` is not used.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawSide_qOut_pStay_iStay` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawSideQOutPStayIStay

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

/-- **Moves follow the automorphism**: the destination of a robot at `gG σ s y p` in the frame
`σ * ρ` is the image of the destination of a robot at `p` in the frame `ρ`, for the same answer. -/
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

/-- Decoding the code of three bits gives the bits back (finite check). -/
theorem tb_enc : ∀ (v : Fin 3 → Bool) (i : Fin 3), tb (enc v) i = v i :=
  MobilityMatters.Survey.GatheringObliviousGraphs.TbEnc.tb_enc

/-- Codes with the same bits are equal (finite check). -/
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

/-- On the direction `dir3 a b e j` (the three directions distinct), the offset of the code `n`
is its bit `j`. -/
theorem bB_dir {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) (n : Fin 8)
    (j : Fin 3) : bB a b e n (dir3 a b e j) = tb n j := by
  fin_cases j <;> simp [bB, dir3, hab, Ne.symm hab, hea, Ne.symm hea, heb, Ne.symm heb]

/-- Off the directions `a, b, e`, the offset of every code is `false`. -/
theorem bB_out {d : ℕ} {a b e : Fin d} (n : Fin 8) {l : Fin d} (hl : ∀ j, dir3 a b e j ≠ l) :
    bB a b e n l = false :=
  MobilityMatters.Survey.GatheringObliviousGraphs.BbOut.bB_out_gen tb n hl

/-- The inverse of `sig hinj τ` sends the direction `dir3 a b e j` to `dir3 a b e (τ⁻¹ j)`. -/
theorem sig_symm_dir {d : ℕ} {a b e : Fin d} (hinj : Function.Injective (dir3 a b e))
    (τ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    (sig hinj τ).symm (dir3 a b e j) = dir3 a b e (τ.symm j) := by
  rw [Equiv.symm_apply_eq, sig_dir, Equiv.apply_symm_apply]

/-- **The automorphisms of the cube of `y` on codes**: the automorphism `v ↦ nd8 m ⊕ σ (y ⊕ v)`,
with `σ` acting on `a, b, e` as `τ`, sends the node of code `n` to the node of code
`m ⊕ τ n`. -/
theorem g_nd8 {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hinj : Function.Injective (dir3 a b e)) (τ : Equiv.Perm (Fin 3)) (m n : Fin 8) :
    gG (sig hinj τ) (nd8 y a b e m) y (nd8 y a b e n) = nd8 y a b e (cmb m (hatT τ n)) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.GNd8.g_nd8_gen tb enc tb_enc y hab hea heb
    hinj τ m n

/-- Distinct codes give distinct nodes (the directions `a, b, e` are distinct). -/
theorem nd8_inj {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) :
    Function.Injective (nd8 y a b e) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Nd8Inj.nd8_inj_gen tb tb_inj y hab hea heb

/-- The node of code `0` is `y`. -/
theorem nd8_0 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 0 = y := by
  funext l; simp [nd8, bB, tb]
/-- The node of code `1` is `y` flipped along `a`. -/
theorem nd8_1 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 1 = flipR y a := by
  funext l; simp [nd8, bB, tb, flipR]
/-- The node of code `2` is `y` flipped along `b`. -/
theorem nd8_2 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 2 = flipR y b := by
  funext l; simp [nd8, bB, tb, flipR]
/-- The node of code `4` is `y` flipped along `e`. -/
theorem nd8_4 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 4 = flipR y e := by
  funext l; simp [nd8, bB, tb, flipR]
/-- The node of code `3` is `y` flipped along `b`, then along `a`. -/
theorem nd8_3 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 3 = flipR (flipR y b) a := by
  exact Nd83.nd8_3_gen y a b e (tb 3 0) (tb 3 1) (tb 3 2) (by decide) (by decide) (by decide)
/-- The node of code `3` is `y` flipped along `a`, then along `b`. -/
theorem nd8_3' {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 3 = flipR (flipR y a) b := by
  funext l; simp [nd8, bB, tb, flipR]
/-- The node of code `5` is `y` flipped along `a`, then along `e`. -/
theorem nd8_5 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 5 = flipR (flipR y a) e := by
  funext l; simp [nd8, bB, tb, flipR]

/-- The six permutations of `0, 1, 2`. -/
def permT : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2]

/-- The automorphism of the cube on codes: `n ↦ m ⊕ τ n`. -/
def gC (p : Fin 6) (m n : Fin 8) : Fin 8 := cmb m (hatT (permT p) n)

/-- `g_nd8` for the permutation of index `p` of `permT`: the automorphism sends the node of
code `n` to the node of code `gC p m n`. -/
theorem g_nd8C {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hinj : Function.Injective (dir3 a b e)) (p : Fin 6) (m n : Fin 8) :
    gG (sig hinj (permT p)) (nd8 y a b e m) y (nd8 y a b e n) = nd8 y a b e (gC p m n) :=
  g_nd8 y hab hea heb hinj _ m n

/-! ## 4. Lassos of runs on the cube of `y` -/

/-- The canonical configurations (codes): `0` the path `x, y, z` seen from the centre `y`, `1` the
same path seen from the endpoint `x`, `2` the claw `y; x, z, w` seen from the leaf `x`, `3` the
P4 `w, y, z, y+a+b` seen from the endpoint `y+a+b`, `4` the same P4 seen from the inner node `y`,
`5` a copy of `1`. -/
def cc6 : Fin 6 → Fin 4 → Fin 8 :=
  ![![1, 0, 2, 2], ![1, 0, 2, 2], ![1, 0, 2, 4], ![4, 0, 2, 3], ![4, 0, 2, 3], ![1, 0, 2, 2]]
/-- The canonical active node. -/
def cv6 : Fin 6 → Fin 8 := ![0, 1, 1, 3, 0, 1]
/-- The canonical destination: the centre moves to `w`, the endpoint stays, the leaf moves along
`b`, the P4 endpoint stays, the P4 inner robot stays, the endpoint stays. -/
def cd6 : Fin 6 → Fin 8 := ![4, 1, 3, 3, 0, 1]

/-- The table conditions of a lasso at the state `i`. -/
abbrev TabOk {k N : ℕ} (orb : Fin N → Fin k → Fin 8) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 6) (pm : Fin N → Fin 6) (tr : Fin N → Fin 8) (i : Fin N) : Prop :=
  (∀ n, (∃ r, orb i r = n) ↔ (∃ r, gC (pm i) (tr i) (cc6 (cls i) r) = n)) ∧
    orb i (ac i) = gC (pm i) (tr i) (cv6 (cls i)) ∧
    Function.update (orb i) (ac i) (gC (pm i) (tr i) (cd6 (cls i))) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered.** -/
theorem lasso_never (u : HRule) {d k N : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : Wd d)
    {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hinj : Function.Injective (dir3 a b e)) (ρ : Fin 6 → Equiv.Perm (Fin d))
    (hrule : ∀ j, hdest (nd8 y a b e (cv6 j)) (ρ j) (u.move d (hview .none
      (fun r => nd8 y a b e (cc6 j r)) (nd8 y a b e (cv6 j)) (ρ j))) = nd8 y a b e (cd6 j))
    (orb : Fin N → Fin k → Fin 8) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 6) (pm : Fin N → Fin 6) (tr : Fin N → Fin 8) (i0 : Fin N)
    (hac0 : (ac i0).val = 0) (htab : ∀ i, TabOk orb nx ac cls pm tr i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => nd8 y a b e (orb i0 r)⟩ :=
  LassoNeverCommon.lasso_never_gen cc6 cv6 cd6 u hd hk y hab hea heb hinj ρ hrule orb nx ac cls pm tr i0
    hac0 htab

/-! ## 5. The lasso: four robots, a prefix of four rounds, then a frozen P4 -/

/-- The positions (codes) of the four robots in the eight states of the lasso: the start
`x, y, z, y`; after round 1 the robot `1` is on `w`; after round 2 the robot `2` is on `y+a+b`;
from then on the robots stay on the P4 `x, w, y+a+b, y`. -/
def orbS : Fin 8 → Fin 4 → Fin 8 :=
  ![![1, 0, 2, 0], ![1, 0, 2, 0], ![1, 4, 2, 0], ![1, 4, 3, 0], ![1, 4, 3, 0], ![1, 4, 3, 0],
    ![1, 4, 3, 0], ![1, 4, 3, 0]]
/-- The next state: the prefix `0 → 1 → 2 → 3`, then the cycle `4 → 5 → 6 → 7 → 4`. -/
def nxS : Fin 8 → Fin 8 := ![1, 2, 3, 4, 5, 6, 7, 4]
/-- The robot active in each state (round robin `0, 1, 2, 3`). -/
def acS : Fin 8 → Fin 4 := ![0, 1, 2, 3, 0, 1, 2, 3]
/-- The canonical configuration (`cc6`) each state is an image of: the P3 endpoint (`1`), the P3
centre (`0`), the claw leaf (`2`), then the P4 inner robots (`4`) and endpoints (`3`). -/
def clsS : Fin 8 → Fin 6 := ![1, 0, 2, 4, 4, 3, 3, 4]
/-- The permutation (index of `permT`) of the automorphism from the canonical configuration to
each state. -/
def pmS : Fin 8 → Fin 6 := ![0, 0, 2, 2, 4, 4, 2, 2]
/-- The translation (code) of the automorphism from the canonical configuration to each state. -/
def trS : Fin 8 → Fin 8 := ![0, 0, 0, 0, 1, 1, 0, 0]

/-- The lasso passes the table checks in every state (finite check by `decide`). -/
theorem tabS : ∀ i, TabOk orbS nxS acS clsS pmS trS i := by decide

-- `hA`, `hL`, `hQ`, `f` and `h` are hypotheses of the fixed stub that this lasso does not use.
set_option linter.unusedVariables false in
/-- **One case of the rule on the three-node path `x, y, z` ([Cicerone2025Gathering] Corollary 1
p.8)**: the P4 inner robot stays.  From the answers `hE` (endpoint stays), `hC` (centre moves along
`e`), `hK` (claw leaf moves along `b` or `e`), `hP` (P4 endpoint stays) and `hI` (P4 inner robot
stays), four robots on `x, y, z, y` under round robin are never gathered, so the rule does not solve
this placement of the P3 occupancy.  The answers `hA`, `hL`, `hQ` (and `f`, `h` with their
inequalities) belong to the fixed stub of the case split and are not used by this lasso. -/
theorem path3_bad_clawSide_qOut_pStay_iStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (g : Fin d) (hg : g = b ∨ g = e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (h : Fin d) (hha : h ≠ a) (hhb : h ≠ b) (hhe : h ≠ e)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = some h)
    (hP : u.move d (hview .none ![flipR y e, y, flipR y b, flipR (flipR y b) a] (flipR (flipR y b) a) 1) = none)
    (hI : u.move d (hview .none ![flipR y e, y, flipR y b, flipR (flipR y b) a] y 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hinj : Function.Injective (dir3 a b e) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [dir3, Ne.symm hab, Ne.symm hea, Ne.symm heb]
  have hc01 : (fun r => nd8 y a b e (cc6 0 r)) = ![flipR y a, y, flipR y b, flipR y b] := by
    funext r
    fin_cases r
    exacts [nd8_1 y a b e, nd8_0 y a b e, nd8_2 y a b e, nd8_2 y a b e]
  have hP3 : ∀ w, (∃ r, ![flipR y a, y, flipR y b, flipR y b] r = w) ↔
      (∃ r, ![flipR y a, y, flipR y b] r = w) := by
    intro w
    constructor
    · rintro ⟨r, rfl⟩
      fin_cases r
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨r, rfl⟩
      fin_cases r
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hc2 : (fun r => nd8 y a b e (cc6 2 r)) = ![flipR y a, y, flipR y b, flipR y e] := by
    funext r
    fin_cases r
    exacts [nd8_1 y a b e, nd8_0 y a b e, nd8_2 y a b e, nd8_4 y a b e]
  have hc34 : (fun r => nd8 y a b e (cc6 3 r)) =
      ![flipR y e, y, flipR y b, flipR (flipR y b) a] := by
    funext r
    fin_cases r
    exacts [nd8_4 y a b e, nd8_0 y a b e, nd8_2 y a b e, nd8_3 y a b e]
  -- the claw leaf: some frame makes it move along `b`
  obtain ⟨ρK, hK'⟩ : ∃ ρK : Equiv.Perm (Fin d), hdest (nd8 y a b e 1) ρK (u.move d (hview .none
      (fun r => nd8 y a b e (cc6 2 r)) (nd8 y a b e 1) ρK)) = nd8 y a b e 3 := by
    rcases hg with hgb | hge
    · rw [hgb] at hK
      refine ⟨1, ?_⟩
      rw [hc2, nd8_1, hK, hdest_one, nd8_3']
    · rw [hge] at hK
      refine ⟨sig hinj (permT 1), ?_⟩
      have hx : gG (sig hinj (permT 1)) (nd8 y a b e 0) y (nd8 y a b e 1) = nd8 y a b e 1 := by
        rw [g_nd8C y hab hea heb]; rfl
      have hocc : ∀ w, (∃ r, nd8 y a b e (cc6 2 r) = w) ↔
          (∃ r, gG (sig hinj (permT 1)) (nd8 y a b e 0) y (nd8 y a b e (cc6 2 r)) = w) := by
        intro w
        simp only [g_nd8C y hab hea heb]
        constructor
        · rintro ⟨r, rfl⟩
          fin_cases r
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
        · rintro ⟨r, rfl⟩
          fin_cases r
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
      have hv := view_gG (sig hinj (permT 1)) 1 (nd8 y a b e 0) y
        (fun r => nd8 y a b e (cc6 2 r)) (fun r => nd8 y a b e (cc6 2 r)) (nd8 y a b e 1) hocc
      have hd' := hdest_gG (sig hinj (permT 1)) 1 (nd8 y a b e 0) y (nd8 y a b e 1)
      rw [hx, mul_one] at hv hd'
      rw [hv, hd', hc2, nd8_1, hK, hdest_one, ← nd8_5, g_nd8C y hab hea heb]
      rfl
  have hrule : ∀ j, hdest (nd8 y a b e (cv6 j)) (![1, 1, ρK, 1, 1, 1] j) (u.move d (hview .none
      (fun r => nd8 y a b e (cc6 j r)) (nd8 y a b e (cv6 j)) (![1, 1, ρK, 1, 1, 1] j))) =
        nd8 y a b e (cd6 j) := by
    intro j
    fin_cases j
    · show hdest (nd8 y a b e 0) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc6 0 r))
        (nd8 y a b e 0) 1)) = nd8 y a b e 4
      rw [hc01, view_occ _ _ _ _ hP3, nd8_0, hC, hdest_one, nd8_4]
    · show hdest (nd8 y a b e 1) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc6 1 r))
        (nd8 y a b e 1) 1)) = nd8 y a b e 1
      rw [show (fun r => nd8 y a b e (cc6 1 r)) = (fun r => nd8 y a b e (cc6 0 r)) from rfl,
        hc01, view_occ _ _ _ _ hP3, nd8_1, hE]; rfl
    · exact hK'
    · show hdest (nd8 y a b e 3) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc6 3 r))
        (nd8 y a b e 3) 1)) = nd8 y a b e 3
      rw [hc34, nd8_3, hP]; rfl
    · show hdest (nd8 y a b e 0) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc6 4 r))
        (nd8 y a b e 0) 1)) = nd8 y a b e 0
      rw [show (fun r => nd8 y a b e (cc6 4 r)) = (fun r => nd8 y a b e (cc6 3 r)) from rfl,
        hc34, nd8_0, hI]; rfl
    · show hdest (nd8 y a b e 1) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc6 5 r))
        (nd8 y a b e 1) 1)) = nd8 y a b e 1
      rw [show (fun r => nd8 y a b e (cc6 5 r)) = (fun r => nd8 y a b e (cc6 0 r)) from rfl,
        hc01, view_occ _ _ _ _ hP3, nd8_1, hE]; rfl
  refine ⟨4, by norm_num, fun r => nd8 y a b e (orbS 0 r), fun j => ?_, ⟨0, nd8_1 y a b e⟩,
    ⟨1, nd8_0 y a b e⟩, ⟨2, nd8_2 y a b e⟩,
    lasso_never u hd (by norm_num) y hab hea heb hinj _ hrule orbS nxS acS clsS pmS trS 0 rfl tabS⟩
  fin_cases j
  · exact Or.inl (nd8_1 y a b e)
  · exact Or.inr (Or.inl (nd8_0 y a b e))
  · exact Or.inr (Or.inr (nd8_2 y a b e))
  · exact Or.inr (Or.inl (nd8_0 y a b e))

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawSideQOutPStayIStay
