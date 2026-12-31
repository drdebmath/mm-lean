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
# Hypercube round robin: three P4 endpoint lassos

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawSide_qLeaf_rInner_stay` | PROVED |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawSide_qLeaf_rInner_neighbor` | PROVED |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawSide_qLeaf_rInner_second` | PROVED |

**Proof.**  Five robots, round robin `0, …, 4`, on the cube of `y` spanned by `a, b, e` (codes
`0 … 7`, bits `a = 1`, `b = 2`, `e = 4`).  Each of the three runs is a lasso checked by `decide`
on tables (`lasso_never`, `TabOk`): in every round the active robot's view is a canonical view
(`cc5`, `cv5`) transported by an automorphism `v ↦ s ⊕ σ (y ⊕ v)` with `σ` permuting `a, b, e`
(`gG`, `sig`, `view_gG`, `hdest_gG`), and its move is given by `hC` (path centre), `hK` (claw
leaf), `hQ` (claw centre), `hR` (inner robot of the P4 `y + a + e, y + a, y, y + b`) or `hS` (its
endpoint `y + b`).  The frames that realise `hK` and `hQ` for any allowed `g` and `h` come from
`rule_perm`.  No node set of the runs is a single node.  `hA`, `hE` and `hL` are not used.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawSideQLeafRInnerLassos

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

/-- **Moves follow the automorphism**: for permutations `σ, ρ` of the `d` coordinates, nodes `s, y` and a node `p`, a robot at `gG σ s y p` in the frame `σ * ρ` that is told the move `m` (an optional coordinate) arrives at `gG σ s y (hdest p ρ m)`, the image of the node a robot at `p` reaches in the frame `ρ`. -/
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

/-- The bits of `enc v` are `v`: for every `v : Fin 3 → Bool` and `i : Fin 3`, `tb (enc v) i = v i`, so `enc` is a right inverse of `tb`. -/
theorem tb_enc : ∀ (v : Fin 3 → Bool) (i : Fin 3), tb (enc v) i = v i :=
  MobilityMatters.Survey.GatheringObliviousGraphs.TbEnc.tb_enc

/-- `tb` is injective: two codes `n, n' : Fin 8` with the same bit `tb n j = tb n' j` for every `j : Fin 3` are equal (checked by `decide`). -/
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

/-- On the three directions: with `a, b, e` pairwise distinct (`hab : a ≠ b`, `hea : e ≠ a`, `heb : e ≠ b`), the offset `bB a b e n` of the code `n` at the coordinate `dir3 a b e j` is the bit `tb n j`. -/
theorem bB_dir {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) (n : Fin 8)
    (j : Fin 3) : bB a b e n (dir3 a b e j) = tb n j := by
  fin_cases j <;> simp [bB, dir3, hab, Ne.symm hab, hea, Ne.symm hea, heb, Ne.symm heb]

/-- Off the three directions: if `l` is none of `dir3 a b e j` (`hl`), the offset `bB a b e n l` of every code `n` at `l` is `false`, so `nd8` agrees with `y` there. -/
theorem bB_out {d : ℕ} {a b e : Fin d} (n : Fin 8) {l : Fin d} (hl : ∀ j, dir3 a b e j ≠ l) :
    bB a b e n l = false :=
  MobilityMatters.Survey.GatheringObliviousGraphs.BbOut.bB_out_gen tb n hl

/-- The inverse of the coordinate permutation `sig hinj τ`, built from the injective `dir3 a b e` and a permutation `τ` of `Fin 3`, sends the direction `dir3 a b e j` to `dir3 a b e (τ.symm j)`. -/
theorem sig_symm_dir {d : ℕ} {a b e : Fin d} (hinj : Function.Injective (dir3 a b e))
    (τ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    (sig hinj τ).symm (dir3 a b e j) = dir3 a b e (τ.symm j) := by
  rw [Equiv.symm_apply_eq, sig_dir, Equiv.apply_symm_apply]

/-- **The automorphism acts on codes**: with `a, b, e` pairwise distinct and `dir3 a b e` injective, the map `gG (sig hinj τ) (nd8 y a b e m) y` sends the node `nd8 y a b e n` to `nd8 y a b e (cmb m (hatT τ n))`, i.e. the code `n` goes to `m` plus its `τ`-permuted bits. -/
theorem g_nd8 {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hinj : Function.Injective (dir3 a b e)) (τ : Equiv.Perm (Fin 3)) (m n : Fin 8) :
    gG (sig hinj τ) (nd8 y a b e m) y (nd8 y a b e n) = nd8 y a b e (cmb m (hatT τ n)) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.GNd8.g_nd8_gen tb enc tb_enc y hab hea heb
    hinj τ m n

/-- `nd8 y a b e` is injective on codes when `a, b, e` are pairwise distinct (`hab`, `hea`, `heb`): different codes give different nodes of the cube of `y`. -/
theorem nd8_inj {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) :
    Function.Injective (nd8 y a b e) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Nd8Inj.nd8_inj_gen tb tb_inj y hab hea heb

/-- The code `0` is the base node: `nd8 y a b e 0 = y`. -/
theorem nd8_0 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 0 = y := by
  funext l; simp [nd8, bB, tb]
/-- The code `1` is `y` with coordinate `a` flipped: `nd8 y a b e 1 = flipR y a`. -/
theorem nd8_1 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 1 = flipR y a := by
  funext l; simp [nd8, bB, tb, flipR]
/-- The code `2` is `y` with coordinate `b` flipped: `nd8 y a b e 2 = flipR y b`. -/
theorem nd8_2 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 2 = flipR y b := by
  funext l; simp [nd8, bB, tb, flipR]
/-- The code `4` is `y` with coordinate `e` flipped: `nd8 y a b e 4 = flipR y e`. -/
theorem nd8_4 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 4 = flipR y e := by
  funext l; simp [nd8, bB, tb, flipR]
/-- The code `3` has the `a` and `b` bits set: `nd8 y a b e 3` is `y` with coordinates `b` and then `a` flipped. -/
theorem nd8_3 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 3 = flipR (flipR y b) a := by
  exact Nd83.nd8_3_gen y a b e (tb 3 0) (tb 3 1) (tb 3 2) (by decide) (by decide) (by decide)
/-- The code `3` again, with the flips in the other order: `nd8 y a b e 3` is `y` with coordinates `a` and then `b` flipped, the same node as in `nd8_3`. -/
theorem nd8_3' {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 3 = flipR (flipR y a) b := by
  funext l; simp [nd8, bB, tb, flipR]
/-- The code `5` has the `a` and `e` bits set: `nd8 y a b e 5` is `y` with coordinates `a` and then `e` flipped. -/
theorem nd8_5 {d : ℕ} (y : Wd d) (a b e : Fin d) : nd8 y a b e 5 = flipR (flipR y a) e := by
  funext l; simp [nd8, bB, tb, flipR]

/-- The six permutations of `0, 1, 2`. -/
def permT : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2]

/-- The automorphism of the cube on codes: `n ↦ m ⊕ τ n`. -/
def gC (p : Fin 6) (m n : Fin 8) : Fin 8 := cmb m (hatT (permT p) n)

/-- With `a, b, e` pairwise distinct (`hab`, `hea`, `heb`) and `dir3 a b e` injective (`hinj`), the automorphism `gG (sig hinj (permT p)) (nd8 y a b e m) y` sends the node `nd8 y a b e n` to `nd8 y a b e (gC p m n)`: on codes it is the transport `n ↦ gC p m n` from `g_nd8` specialised to the permutation `permT p`. -/
theorem g_nd8C {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hinj : Function.Injective (dir3 a b e)) (p : Fin 6) (m n : Fin 8) :
    gG (sig hinj (permT p)) (nd8 y a b e m) y (nd8 y a b e n) = nd8 y a b e (gC p m n) :=
  g_nd8 y hab hea heb hinj _ m n

/-! ## 4. Lassos of runs on the cube of `y` -/

/-- The canonical configurations (codes): `0` the path `x, y, z` seen from the centre `y`, `1` the
claw `y; x, z, w` seen from the leaf `x`, `2` the same claw seen from the centre `y`, `3` the P4
`y + a + e, x, y, z` seen from the inner node `y`, `4` the same P4 seen from the endpoint `z`. -/
def cc5 : Fin 5 → Fin 4 → Fin 8 :=
  ![![1, 0, 2, 2], ![1, 0, 2, 4], ![0, 1, 2, 4], ![0, 1, 2, 5], ![0, 1, 2, 5]]
/-- The canonical active node. -/
def cv5 : Fin 5 → Fin 8 := ![0, 1, 0, 0, 2]
/-- The canonical destination: the centre moves to `w`, the claw leaf moves along `b`, the claw
centre moves onto `x`, the P4 inner robot moves onto `x`, the P4 endpoint `z` moves to `s`. -/
def cd5 (s : Fin 8) : Fin 5 → Fin 8 := ![4, 3, 1, 1, s]

/-- The table conditions of a lasso at the state `i`. -/
abbrev TabOk {k N : ℕ} (s : Fin 8) (orb : Fin N → Fin k → Fin 8) (nx : Fin N → Fin N)
    (ac : Fin N → Fin k) (cls : Fin N → Fin 5) (pm : Fin N → Fin 6) (tr : Fin N → Fin 8)
    (i : Fin N) : Prop :=
  (∀ n, (∃ r, orb i r = n) ↔ (∃ r, gC (pm i) (tr i) (cc5 (cls i) r) = n)) ∧
    orb i (ac i) = gC (pm i) (tr i) (cv5 (cls i)) ∧
    Function.update (orb i) (ac i) (gC (pm i) (tr i) (cd5 s (cls i))) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered.** -/
theorem lasso_never (u : HRule) {d k N : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : Wd d)
    {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hinj : Function.Injective (dir3 a b e)) (s : Fin 8) (ρ : Fin 5 → Equiv.Perm (Fin d))
    (hrule : ∀ j, hdest (nd8 y a b e (cv5 j)) (ρ j) (u.move d (hview .none
      (fun r => nd8 y a b e (cc5 j r)) (nd8 y a b e (cv5 j)) (ρ j))) = nd8 y a b e (cd5 s j))
    (orb : Fin N → Fin k → Fin 8) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 5) (pm : Fin N → Fin 6) (tr : Fin N → Fin 8) (i0 : Fin N)
    (hac0 : (ac i0).val = 0) (htab : ∀ i, TabOk s orb nx ac cls pm tr i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => nd8 y a b e (orb i0 r)⟩ := by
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
        gG (sig hinj (permT p)) (nd8 y a b e m) y (nd8 y a b e (cv5 cl)) := by
      rw [h2, g_nd8C y hab hea heb]
    have hocc : ∀ w, (∃ r, nd8 y a b e (orb i r) = w) ↔
        (∃ r, gG (sig hinj (permT p)) (nd8 y a b e m) y (nd8 y a b e (cc5 cl r)) = w) := by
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
      (fun r => nd8 y a b e (cc5 cl r)) _ _ hocc, hdest_gG, hrule cl, g_nd8C y hab hea heb, ← h3]
    funext r
    by_cases hr : r = ac i
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  · obtain ⟨r, hr⟩ := (htab (idxL nx i0 t)).2.2.2.2
    exact hr (nd8_inj y hab hea heb (hg r _))

/-- **A frame permuting `a, b, e` transports a move**: if the occupancy `c` is invariant under the
code permutation `p` and the active node `v` is fixed, then in the frame `sig (permT p)` the robot
moves to the image of the node it reaches in the frame `1`. -/
theorem rule_perm (u : HRule) {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a)
    (heb : e ≠ b) (hinj : Function.Injective (dir3 a b e)) (p : Fin 6) (c : Fin 4 → Fin 8)
    (v n n' : Fin 8) (hocc : ∀ w : Fin 8, (∃ r, c r = w) ↔ ∃ r, gC p 0 (c r) = w)
    (hv : gC p 0 v = v) (hn : gC p 0 n = n')
    (h : hdest (nd8 y a b e v) 1 (u.move d (hview .none (fun r => nd8 y a b e (c r))
      (nd8 y a b e v) 1)) = nd8 y a b e n) :
    hdest (nd8 y a b e v) (sig hinj (permT p)) (u.move d (hview .none
      (fun r => nd8 y a b e (c r)) (nd8 y a b e v) (sig hinj (permT p)))) = nd8 y a b e n' := by
  have hx : gG (sig hinj (permT p)) (nd8 y a b e 0) y (nd8 y a b e v) = nd8 y a b e v := by
    rw [g_nd8C y hab hea heb, hv]
  have hocc' : ∀ w, (∃ r, nd8 y a b e (c r) = w) ↔
      (∃ r, gG (sig hinj (permT p)) (nd8 y a b e 0) y (nd8 y a b e (c r)) = w) := by
    intro w
    simp only [g_nd8C y hab hea heb]
    constructor
    · rintro ⟨r, rfl⟩
      obtain ⟨r', hr'⟩ := (hocc (c r)).1 ⟨r, rfl⟩
      exact ⟨r', by rw [hr']⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨r', hr'⟩ := (hocc _).2 ⟨r, rfl⟩
      exact ⟨r', by rw [hr']⟩
  have hvw := view_gG (sig hinj (permT p)) 1 (nd8 y a b e 0) y (fun r => nd8 y a b e (c r))
    (fun r => nd8 y a b e (c r)) (nd8 y a b e v) hocc'
  have hd' := hdest_gG (sig hinj (permT p)) 1 (nd8 y a b e 0) y (nd8 y a b e v)
    (u.move d (hview .none (fun r => nd8 y a b e (c r)) (nd8 y a b e v) 1))
  rw [hx, mul_one] at hvw hd'
  rw [hvw, hd', h, g_nd8C y hab hea heb, hn]

/-- Pairwise distinctness of `a, b, e` (`hab : a ≠ b`, `hea : e ≠ a`, `heb : e ≠ b`) makes `dir3 a b e` injective, so the three directions are distinct. -/
theorem hinj_of {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) :
    Function.Injective (dir3 a b e) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [dir3, Ne.symm hab, Ne.symm hea, Ne.symm heb]

/-- **The answers of the rule on the five canonical views**, with frames chosen by the
adversary for the claw leaf and the claw centre. -/
theorem hrule_of (u : HRule) {d : ℕ} (y : Wd d) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a)
    (heb : e ≠ b) (s : Fin 8)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (g : Fin d) (hg : g = b ∨ g = e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (h : Fin d) (hh : h = a ∨ h = b ∨ h = e)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = some h)
    (hR : u.move d (hview .none ![y, flipR y a, flipR y b, flipR (flipR y a) e] y 1) = some a)
    (hS : hdest (flipR y b) 1 (u.move d (hview .none
      ![y, flipR y a, flipR y b, flipR (flipR y a) e] (flipR y b) 1)) = nd8 y a b e s) :
    ∃ ρ : Fin 5 → Equiv.Perm (Fin d), ∀ j, hdest (nd8 y a b e (cv5 j)) (ρ j) (u.move d
      (hview .none (fun r => nd8 y a b e (cc5 j r)) (nd8 y a b e (cv5 j)) (ρ j))) =
        nd8 y a b e (cd5 s j) := by
  have hinj := hinj_of hab hea heb
  have hc0 : (fun r => nd8 y a b e (cc5 0 r)) = ![flipR y a, y, flipR y b, flipR y b] := by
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
  have hc1 : (fun r => nd8 y a b e (cc5 1 r)) = ![flipR y a, y, flipR y b, flipR y e] := by
    funext r
    fin_cases r
    exacts [nd8_1 y a b e, nd8_0 y a b e, nd8_2 y a b e, nd8_4 y a b e]
  have hc2 : (fun r => nd8 y a b e (cc5 2 r)) = ![y, flipR y a, flipR y b, flipR y e] := by
    funext r
    fin_cases r
    exacts [nd8_0 y a b e, nd8_1 y a b e, nd8_2 y a b e, nd8_4 y a b e]
  have hc3 : (fun r => nd8 y a b e (cc5 3 r)) =
      ![y, flipR y a, flipR y b, flipR (flipR y a) e] := by
    funext r
    fin_cases r
    exacts [nd8_0 y a b e, nd8_1 y a b e, nd8_2 y a b e, nd8_5 y a b e]
  -- the claw leaf: some frame makes it move along `b`
  obtain ⟨ρK, hK'⟩ : ∃ ρK : Equiv.Perm (Fin d), hdest (nd8 y a b e 1) ρK (u.move d (hview .none
      (fun r => nd8 y a b e (cc5 1 r)) (nd8 y a b e 1) ρK)) = nd8 y a b e 3 := by
    rcases hg with rfl | rfl
    · exact ⟨1, by rw [hc1, nd8_1, hK, hdest_one, nd8_3']⟩
    · refine ⟨sig hinj (permT 1), rule_perm u y hab hea heb hinj 1 (cc5 1) 1 5 3
        (by decide) (by decide) (by decide) ?_⟩
      rw [hc1, nd8_1, hK, hdest_one, nd8_5]
  -- the claw centre: some frame makes it move along `a`
  obtain ⟨ρQ, hQ'⟩ : ∃ ρQ : Equiv.Perm (Fin d), hdest (nd8 y a b e 0) ρQ (u.move d (hview .none
      (fun r => nd8 y a b e (cc5 2 r)) (nd8 y a b e 0) ρQ)) = nd8 y a b e 1 := by
    rcases hh with rfl | rfl | rfl
    · exact ⟨1, by rw [hc2, nd8_0, hQ, hdest_one, nd8_1]⟩
    · refine ⟨sig hinj (permT 2), rule_perm u y hab hea heb hinj 2 (cc5 2) 0 2 1
        (by decide) (by decide) (by decide) ?_⟩
      rw [hc2, nd8_0, hQ, hdest_one, nd8_2]
    · refine ⟨sig hinj (permT 5), rule_perm u y hab hea heb hinj 5 (cc5 2) 0 4 1
        (by decide) (by decide) (by decide) ?_⟩
      rw [hc2, nd8_0, hQ, hdest_one, nd8_4]
  refine ⟨![1, ρK, ρQ, 1, 1], fun j => ?_⟩
  fin_cases j
  · show hdest (nd8 y a b e 0) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc5 0 r))
      (nd8 y a b e 0) 1)) = nd8 y a b e 4
    rw [hc0, view_occ _ _ _ _ hP3, nd8_0, hC, hdest_one, nd8_4]
  · exact hK'
  · exact hQ'
  · show hdest (nd8 y a b e 0) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc5 3 r))
      (nd8 y a b e 0) 1)) = nd8 y a b e 1
    rw [hc3, nd8_0, hR, hdest_one, nd8_1]
  · show hdest (nd8 y a b e 2) 1 (u.move d (hview .none (fun r => nd8 y a b e (cc5 4 r))
      (nd8 y a b e 2) 1)) = nd8 y a b e s
    rw [show (fun r => nd8 y a b e (cc5 4 r)) = (fun r => nd8 y a b e (cc5 3 r)) from rfl,
      hc3, nd8_2, hS]

/-! ## 5. The three lassos -/

/-- The P4 endpoint stays: a prefix of two rounds, then a cycle of ten rounds. -/
def orbSt : Fin 12 → Fin 5 → Fin 8 :=
  ![![0, 1, 0, 2, 0], ![4, 1, 0, 2, 0], ![4, 3, 0, 2, 0], ![4, 3, 2, 2, 0], ![4, 3, 2, 0, 0],
    ![4, 3, 2, 0, 2], ![4, 3, 2, 0, 2], ![4, 3, 2, 0, 2], ![4, 3, 0, 0, 2], ![4, 3, 0, 2, 2],
    ![4, 3, 0, 2, 0], ![4, 3, 0, 2, 0]]
/-- The successor state in the stay lasso `orbSt`: it advances `0, 1, …, 11` and returns from `11` to `2`, giving a prefix of two states followed by the cycle `2, …, 11`. -/
def nxSt : Fin 12 → Fin 12 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 2]
/-- The active robot in each of the twelve states of the stay lasso `orbSt`, cycling `0, 1, 2, 3, 4` in round-robin order. -/
def acSt : Fin 12 → Fin 5 := ![0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1]
/-- The canonical class index in each of the twelve states of the stay lasso `orbSt`: the index into `cc5`, `cv5` and `cd5` describing the active robot's canonical view and destination. -/
def clsSt : Fin 12 → Fin 5 := ![0, 1, 3, 3, 3, 4, 4, 3, 3, 3, 4, 4]
/-- The permutation index in each of the twelve states of the stay lasso `orbSt`: the index into `permT` used by `gC` to transport the canonical view to the actual configuration. -/
def pmSt : Fin 12 → Fin 6 := ![0, 0, 3, 2, 3, 3, 2, 2, 3, 2, 3, 2]
/-- The translation code in each of the twelve states of the stay lasso `orbSt`: the code `m` used by `gC` to transport the canonical view to the actual configuration. -/
def trSt : Fin 12 → Fin 8 := ![0, 0, 0, 2, 0, 0, 2, 2, 0, 2, 0, 2]

/-- Every state `i` of the stay lasso satisfies `TabOk 2 orbSt nxSt acSt clsSt pmSt trSt i`, with destination code `s = 2` (the P4 endpoint stays at `flipR y b`); checked by `decide`. -/
theorem tabSt : ∀ i, TabOk 2 orbSt nxSt acSt clsSt pmSt trSt i := by decide

/-- The P4 endpoint moves onto its neighbour: a cycle of twenty rounds. -/
def orbNb : Fin 20 → Fin 5 → Fin 8 :=
  ![![0, 1, 2, 0, 2], ![4, 1, 2, 0, 2], ![4, 5, 2, 0, 2], ![4, 5, 0, 0, 2], ![4, 5, 0, 4, 2],
    ![4, 5, 0, 4, 0], ![6, 5, 0, 4, 0], ![6, 7, 0, 4, 0], ![6, 7, 4, 4, 0], ![6, 7, 4, 6, 0],
    ![6, 7, 4, 6, 4], ![2, 7, 4, 6, 4], ![2, 3, 4, 6, 4], ![2, 3, 6, 6, 4], ![2, 3, 6, 2, 4],
    ![2, 3, 6, 2, 6], ![0, 3, 6, 2, 6], ![0, 1, 6, 2, 6], ![0, 1, 2, 2, 6], ![0, 1, 2, 0, 6]]
/-- The successor state in the neighbour lasso `orbNb`: it advances `0, 1, …, 19` and returns from `19` to `0`, a single cycle of twenty states. -/
def nxNb : Fin 20 → Fin 20 :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0]
def acNb : Fin 20 → Fin 5 := ![0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4]
def clsNb : Fin 20 → Fin 5 := ![0, 1, 4, 3, 4, 0, 1, 4, 3, 4, 0, 1, 4, 3, 4, 0, 1, 4, 3, 4]
def pmNb : Fin 20 → Fin 6 := ![0, 1, 5, 5, 5, 1, 0, 3, 3, 3, 0, 1, 5, 5, 5, 1, 0, 3, 3, 3]
def trNb : Fin 20 → Fin 8 := ![0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 2, 2, 2, 2, 2]

theorem tabNb : ∀ i, TabOk 0 orbNb nxNb acNb clsNb pmNb trNb i := by decide

/-- The P4 endpoint flips the second path direction: a prefix of one round, then a cycle of
ten rounds. -/
def orbSe : Fin 11 → Fin 5 → Fin 8 :=
  ![![0, 0, 1, 2, 0], ![4, 0, 1, 2, 0], ![4, 2, 1, 2, 0], ![4, 2, 3, 2, 0], ![4, 2, 3, 0, 0],
    ![4, 2, 3, 0, 2], ![6, 2, 3, 0, 2], ![6, 0, 3, 0, 2], ![6, 0, 1, 0, 2], ![6, 0, 1, 2, 2],
    ![6, 0, 1, 2, 0]]
def nxSe : Fin 11 → Fin 11 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]
def acSe : Fin 11 → Fin 5 := ![0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0]
def clsSe : Fin 11 → Fin 5 := ![0, 2, 1, 3, 3, 4, 2, 1, 3, 3, 4]
def pmSe : Fin 11 → Fin 6 := ![0, 2, 0, 2, 3, 3, 2, 0, 2, 3, 3]
def trSe : Fin 11 → Fin 8 := ![0, 0, 0, 2, 0, 0, 2, 2, 0, 2, 2]

theorem tabSe : ∀ i, TabOk 3 orbSe nxSe acSe clsSe pmSe trSe i := by decide

/-! ## 6. The three cases -/

-- `hA`, `hE`, `hL` and `f` are hypotheses of the fixed stub that these lassos do not use.
set_option linter.unusedVariables false in
/-- A three-node path has a non-gathering placement when the P4 endpoint stays. -/
theorem path3_bad_clawSide_qLeaf_rInner_stay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (g : Fin d) (hg : g = b ∨ g = e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (h : Fin d) (hh : h = a ∨ h = b ∨ h = e)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = some h)
    (hR : u.move d (hview .none ![y, flipR y a, flipR y b, flipR (flipR y a) e] y 1) = some a)
    (hS : u.move d (hview .none ![y, flipR y a, flipR y b, flipR (flipR y a) e] (flipR y b) 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hinj := hinj_of hab hea heb
  have hSd : hdest (flipR y b) 1 (u.move d (hview .none
      ![y, flipR y a, flipR y b, flipR (flipR y a) e] (flipR y b) 1)) = nd8 y a b e 2 := by
    rw [hS, nd8_2]; rfl
  obtain ⟨ρ, hrule⟩ := hrule_of u y hab hea heb 2 hC g hg hK h hh hQ hR hSd
  refine ⟨5, by norm_num, fun r => nd8 y a b e (orbSt 0 r), fun j => ?_, ⟨1, nd8_1 y a b e⟩,
    ⟨0, nd8_0 y a b e⟩, ⟨3, nd8_2 y a b e⟩,
    lasso_never u hd (by norm_num) y hab hea heb hinj 2 ρ hrule orbSt nxSt acSt clsSt pmSt
      trSt 0 rfl tabSt⟩
  fin_cases j
  exacts [Or.inr (Or.inl (nd8_0 y a b e)),
    Or.inl (nd8_1 y a b e),
    Or.inr (Or.inl (nd8_0 y a b e)),
    Or.inr (Or.inr (nd8_2 y a b e)),
    Or.inr (Or.inl (nd8_0 y a b e))]

-- `hA`, `hE`, `hL` and `f` are hypotheses of the fixed stub that these lassos do not use.
set_option linter.unusedVariables false in
/-- A three-node path has a non-gathering placement when the P4 endpoint moves onto its neighbour. -/
theorem path3_bad_clawSide_qLeaf_rInner_neighbor (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (g : Fin d) (hg : g = b ∨ g = e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (h : Fin d) (hh : h = a ∨ h = b ∨ h = e)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = some h)
    (hR : u.move d (hview .none ![y, flipR y a, flipR y b, flipR (flipR y a) e] y 1) = some a)
    (hS : u.move d (hview .none ![y, flipR y a, flipR y b, flipR (flipR y a) e] (flipR y b) 1) = some b) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hinj := hinj_of hab hea heb
  have hSd : hdest (flipR y b) 1 (u.move d (hview .none
      ![y, flipR y a, flipR y b, flipR (flipR y a) e] (flipR y b) 1)) = nd8 y a b e 0 := by
    rw [hS, hdest_one, flipR_flipR, nd8_0]
  obtain ⟨ρ, hrule⟩ := hrule_of u y hab hea heb 0 hC g hg hK h hh hQ hR hSd
  refine ⟨5, by norm_num, fun r => nd8 y a b e (orbNb 0 r), fun j => ?_, ⟨1, nd8_1 y a b e⟩,
    ⟨0, nd8_0 y a b e⟩, ⟨2, nd8_2 y a b e⟩,
    lasso_never u hd (by norm_num) y hab hea heb hinj 0 ρ hrule orbNb nxNb acNb clsNb pmNb
      trNb 0 rfl tabNb⟩
  fin_cases j
  exacts [Or.inr (Or.inl (nd8_0 y a b e)),
    Or.inl (nd8_1 y a b e),
    Or.inr (Or.inr (nd8_2 y a b e)),
    Or.inr (Or.inl (nd8_0 y a b e)),
    Or.inr (Or.inr (nd8_2 y a b e))]

-- `hA`, `hE`, `hL` and `f` are hypotheses of the fixed stub that these lassos do not use.
set_option linter.unusedVariables false in
/-- A three-node path has a non-gathering placement when the P4 endpoint flips the second path direction. -/
theorem path3_bad_clawSide_qLeaf_rInner_second (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (g : Fin d) (hg : g = b ∨ g = e)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = some g)
    (h : Fin d) (hh : h = a ∨ h = b ∨ h = e)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = some h)
    (hR : u.move d (hview .none ![y, flipR y a, flipR y b, flipR (flipR y a) e] y 1) = some a)
    (hS : u.move d (hview .none ![y, flipR y a, flipR y b, flipR (flipR y a) e] (flipR y b) 1) = some a) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hinj := hinj_of hab hea heb
  have hSd : hdest (flipR y b) 1 (u.move d (hview .none
      ![y, flipR y a, flipR y b, flipR (flipR y a) e] (flipR y b) 1)) = nd8 y a b e 3 := by
    rw [hS, hdest_one, nd8_3]
  obtain ⟨ρ, hrule⟩ := hrule_of u y hab hea heb 3 hC g hg hK h hh hQ hR hSd
  refine ⟨5, by norm_num, fun r => nd8 y a b e (orbSe 0 r), fun j => ?_, ⟨2, nd8_1 y a b e⟩,
    ⟨0, nd8_0 y a b e⟩, ⟨3, nd8_2 y a b e⟩,
    lasso_never u hd (by norm_num) y hab hea heb hinj 3 ρ hrule orbSe nxSe acSe clsSe pmSe
      trSe 0 rfl tabSe⟩
  fin_cases j
  exacts [Or.inr (Or.inl (nd8_0 y a b e)),
    Or.inr (Or.inl (nd8_0 y a b e)),
    Or.inl (nd8_1 y a b e),
    Or.inr (Or.inr (nd8_2 y a b e)),
    Or.inr (Or.inl (nd8_0 y a b e))]

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawSideQLeafRInnerLassos
