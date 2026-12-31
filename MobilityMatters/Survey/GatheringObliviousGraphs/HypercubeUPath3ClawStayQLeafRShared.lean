module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SigDir
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GtInj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GgInj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HdestG
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HframeG
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HframeGg
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OneSymmApply
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ViewG
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TwDir
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd4Flip
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd4Dir
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd4Inj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd4t
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Dir4Inj

@[expose] public section

/-!
# Hypercubes, round robin, claw leaf stays: shared declarations of the `QLeafR` cases

Declarations that `HypercubeUPath3ClawStayQLeafRCommonTStar`, `...ShiftTIn` and
`...ShiftTStay` used to repeat word for word: the execution builder `mkExec`, the automorphisms
`gT`, `gG` of `Q_d` and their action on views and destinations, the nodes `nd4` coded along four
directions, the lasso check `lasso_never4T`, the codes `cY cA cB cE cAF` and the node lemmas.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Theorem 3 p.7 (no row) | `lasso_never4T` and the lemmas above | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafRShared

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok hviewN hdest_one not_solves_of flipR_flipR)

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

/-- The automorphism `v ↦ y ⊕ σ (y ⊕ v)` of `Q_d` (it fixes `y`). -/
abbrev gT {d : ℕ} (σ : Equiv.Perm (Fin d)) (y v : Wd d) : Wd d := Shared.GNd4t.gT σ y v

/-- The automorphism `gT σ y` is injective. -/
theorem gT_inj {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) {v w : Wd d}
    (h : gT σ y v = gT σ y w) : v = w := by
  exact GtInj.gt_inj_aux σ y v w h

/-- The inverse of the identity permutation fixes every direction. -/
theorem one_symm_apply {d : ℕ} (l : Fin d) : (Equiv.symm (1 : Equiv.Perm (Fin d))) l = l :=
  OneSymmApply.one_symm_apply l

/-- **Frames follow `gT`**: the frame `σ` at `gT σ y p` is the image under `gT σ y` of the frame `1`
at `p`. -/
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

/-- **Destinations follow `gT`**: on the same answer `m`, a robot at `gT σ y p` in the frame `σ`
moves to the image of the node a robot at `p` reaches in the frame `1`. -/
theorem hdest_g {d : ℕ} (σ : Equiv.Perm (Fin d)) (y p : Wd d) (m : Option (Fin d)) :
    hdest (gT σ y p) σ m = gT σ y (hdest p 1 m) := by
  exact HdestG.hdest_g_aux σ y p m

/-- The directions `a, b, e, f`. -/
def dir4 {d : ℕ} (a b e f : Fin d) : Fin 4 → Fin d := ![a, b, e, f]

/-- A code: a word of `Q_4`, read along four directions. -/
abbrev Code := Fin 4 → Bool

/-- The node `y ⊕ Σ_{m i} e_{D i}` coded by `m`. -/
abbrev nd4 {d : ℕ} (y : Wd d) (D : Fin 4 → Fin d) (m : Code) : Wd d := Shared.GNd4t.nd4 y D m

/-- The action of a permutation of the four directions on the codes. -/
abbrev act (τ : Equiv.Perm (Fin 4)) (m : Code) : Code := Shared.GNd4t.act τ m

/-- The frame acting on the directions `D` as `τ` acts on `0, 1, 2, 3`, fixing the others. -/
noncomputable abbrev sig {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (τ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin d) :=
  Shared.GNd4t.sig hinj τ

/-- The frame `sig hinj τ` sends the direction `D i` to `D (τ i)`. -/
theorem sig_dir {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (τ : Equiv.Perm (Fin 4)) (i : Fin 4) : sig hinj τ (D i) = D (τ i) :=
  Shared.GNd4t.sig_dir hinj τ i

/-- **The automorphism acts on codes**: `gT (sig hinj τ) y` sends the node coded by `m` to the node
coded by `act τ m`. -/
theorem g_nd4 {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D) (τ : Equiv.Perm (Fin 4))
    (y : Wd d) (m : Code) : gT (sig hinj τ) y (nd4 y D m) = nd4 y D (act τ m) :=
  Shared.GNd4t.g_nd4 hinj τ y m

/-- Along a coded direction `D j`, the node coded by `m` differs from `y` exactly when `m j` holds.
-/
theorem nd4_dir {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D) (y : Wd d) (m : Code)
    (j : Fin 4) : nd4 y D m (D j) = xor (y (D j)) (m j) :=
  Shared.Nd4Dir.nd4_dir_aux hinj y m j

/-- Off the coded directions, the node coded by `m` agrees with `y`. -/
theorem nd4_off {d : ℕ} {D : Fin 4 → Fin d} (y : Wd d) (m : Code) {l : Fin d}
    (hl : ∀ j, D j ≠ l) : nd4 y D m l = y l := by
  simp [nd4, Shared.GNd4t.nd4, hl]

/-- The zero code is the node `y`. -/
theorem nd4_zero {d : ℕ} {D : Fin 4 → Fin d} (y : Wd d) : nd4 y D (fun _ => false) = y := by
  funext l; simp [nd4, Shared.GNd4t.nd4]

/-- Flipping the direction `D i` of a coded node flips the bit `i` of its code. -/
theorem nd4_flip {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D) (y : Wd d) (m : Code)
    (i : Fin 4) : flipR (nd4 y D m) (D i) = nd4 y D (fun j => xor (m j) (decide (j = i))) :=
  Nd4Flip.nd4_flip_aux hinj y m i

/-- `nd4_flip` read backwards: a code `m'` that is `m` with the bit `i` flipped codes the node
`flipR (nd4 y D m) (D i)`. -/
theorem nd4_step {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D) (y : Wd d)
    (m m' : Code) (i : Fin 4) (h : m' = fun j => xor (m j) (decide (j = i))) :
    nd4 y D m' = flipR (nd4 y D m) (D i) := by
  rw [h, nd4_flip hinj]

/-- Distinct codes give distinct nodes (the directions `D` are injective). -/
theorem nd4_inj {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D) (y : Wd d)
    {m m' : Code} (h : nd4 y D m = nd4 y D m') : m = m' :=
  Shared.Nd4Inj.nd4_inj_aux hinj y h

/-- The offset word of a code: the coordinates `D i` with `t i = true`. -/
abbrev tw {d : ℕ} (D : Fin 4 → Fin d) (t : Code) : Wd d := Shared.GNd4t.tw D t

/-- The automorphism `v ↦ T ⊕ y ⊕ σ (y ⊕ v)` of `Q_d`. -/
abbrev gG {d : ℕ} (σ : Equiv.Perm (Fin d)) (y T v : Wd d) : Wd d := Shared.GNd4t.gG σ y T v

/-- The action on codes: permute the four directions by `τ`, then translate by `t`. -/
abbrev actT (τ : Equiv.Perm (Fin 4)) (t : Code) (m : Code) : Code := Shared.GNd4t.actT τ t m

/-- The automorphism `gG σ y T` is injective. -/
theorem gG_inj {d : ℕ} (σ : Equiv.Perm (Fin d)) (y T : Wd d) {v w : Wd d}
    (h : gG σ y T v = gG σ y T w) : v = w := by
  exact GgInj.gg_inj_aux σ y T v w h

/-- **Frames follow `gG`**: the frame `σ` at `gG σ y T p` is the image under `gG σ y T` of the frame
`1` at `p`. -/
theorem hframe_gG {d : ℕ} (σ : Equiv.Perm (Fin d)) (y T p z : Wd d) :
    hframe (gG σ y T p) σ z = gG σ y T (hframe p 1 z) := by
  exact HframeGg.hframe_gG_aux σ y T p z

/-- **Views follow the automorphism `gG`**: a robot at `gG σ y T p` in the frame `σ` sees, in a
configuration whose occupied nodes are the images of those of `c`, what a robot at `p` sees in `c`
in the frame `1`. -/
theorem view_gG {d k k' : ℕ} (σ : Equiv.Perm (Fin d)) (y T : Wd d) (c : Fin k → Wd d)
    (c' : Fin k' → Wd d) (p : Wd d)
    (h : ∀ w, (∃ r, c' r = w) ↔ (∃ r, gG σ y T (c r) = w)) :
    hview .none c' (gG σ y T p) σ = hview .none c p 1 := by
  funext z
  rw [hviewN, hviewN, hframe_gG]
  refine if_congr ?_ rfl rfl
  rw [h]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, gG_inj σ y T hr⟩, fun ⟨r, hr⟩ => ⟨r, by rw [hr]⟩⟩

/-- **Destinations follow `gG`**: on the same answer `m`, a robot at `gG σ y T p` in the frame `σ`
moves to the image of the node a robot at `p` reaches in the frame `1`. -/
theorem hdest_gG {d : ℕ} (σ : Equiv.Perm (Fin d)) (y T p : Wd d) (m : Option (Fin d)) :
    hdest (gG σ y T p) σ m = gG σ y T (hdest p 1 m) := by
  cases m with
  | none => rfl
  | some j => exact hframe_gG σ y T p (unitW j)

/-- Along a coded direction `D j`, the offset word of `t` is `t j`. -/
theorem tw_dir {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D) (t : Code) (j : Fin 4) :
    tw D t (D j) = t j :=
  Shared.TwDir.tw_dir_aux hinj t j

/-- Off the coded directions, the offset word is `false`. -/
theorem tw_off {d : ℕ} {D : Fin 4 → Fin d} (t : Code) {l : Fin d} (hl : ∀ j, D j ≠ l) :
    tw D t l = false := by
  simp [tw, Shared.GNd4t.tw, hl]

/-- **The automorphism `gG` acts on codes**: `gG (sig hinj τ) y (tw D t)` sends the node coded by
`m` to the node coded by `actT τ t m` (permute by `τ`, then translate by `t`). -/
theorem g_nd4T {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D) (τ : Equiv.Perm (Fin 4))
    (t : Code) (y : Wd d) (m : Code) :
    gG (sig hinj τ) y (tw D t) (nd4 y D m) = nd4 y D (actT τ t m) := by
  exact Shared.GNd4t.g_nd4T hinj τ t y m

/-- The table conditions of a lasso at the state `i`: canonical classes `cc` (configuration),
`cv` (active node), `cd` (destination), seen through the frame `pm i` and the translation
`tr i`. -/
abbrev TabOk {k N C : ℕ} (cc : Fin C → Fin 3 → Code) (cv cd : Fin C → Code)
    (orb : Fin N → Fin k → Code) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin C) (pm : Fin N → Equiv.Perm (Fin 4)) (tr : Fin N → Code) (i : Fin N) :
    Prop :=
  (∀ r, ∃ r', orb i r = actT (pm i) (tr i) (cc (cls i) r')) ∧
    (∀ r', ∃ r, orb i r = actT (pm i) (tr i) (cc (cls i) r')) ∧
    orb i (ac i) = actT (pm i) (tr i) (cv (cls i)) ∧
    (∀ r, Function.update (orb i) (ac i) (actT (pm i) (tr i) (cd (cls i))) r = orb (nx i) r) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered.** -/
theorem lasso_never4T (u : HRule) {d k N C : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : Wd d)
    {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (cc : Fin C → Fin 3 → Code) (cv cd : Fin C → Code)
    (hrule : ∀ j, hdest (nd4 y D (cv j)) 1 (u.move d (hview .none
      (fun r => nd4 y D (cc j r)) (nd4 y D (cv j)) 1)) = nd4 y D (cd j))
    (orb : Fin N → Fin k → Code) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin C) (pm : Fin N → Equiv.Perm (Fin 4)) (tr : Fin N → Code) (i0 : Fin N)
    (hac0 : (ac i0).val = 0) (htab : ∀ i, TabOk cc cv cd orb nx ac cls pm tr i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => nd4 y D (orb i0 r)⟩ := by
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
      rw [(htab _).2.2.2.2.1, ← h1]
      exact (Nat.mod_add_mod t k 1).symm
  refine not_solves_of (mkExec hd hk _ u (fun t r => nd4 y D (orb (idxL nx i0 t) r))
    (fun t _ => sig hinj (pm (idxL nx i0 t))) rfl (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    obtain ⟨o1, o2, h2, h3, -, -⟩ := htab (idxL nx i0 t)
    set i := idxL nx i0 t with hi
    show (fun r => nd4 y D (orb (nx i) r)) = _
    set τ := pm i
    set cl := cls i
    set T := tw D (tr i)
    have hp : nd4 y D (orb i (ac i)) = gG (sig hinj τ) y T (nd4 y D (cv cl)) := by
      rw [h2, g_nd4T hinj]
    have hocc : ∀ w, (∃ r, nd4 y D (orb i r) = w) ↔
        (∃ r, gG (sig hinj τ) y T (nd4 y D (cc cl r)) = w) := by
      intro w
      simp only [T, g_nd4T hinj]
      constructor
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := o1 r
        exact ⟨r', by rw [hr']⟩
      · rintro ⟨r', rfl⟩
        obtain ⟨r, hr⟩ := o2 r'
        exact ⟨r, by rw [hr]⟩
    show _ = Function.update (fun r => nd4 y D (orb i r)) (ac i)
      (hdest (nd4 y D (orb i (ac i))) (sig hinj τ)
        (u.move d (hview .none (fun r => nd4 y D (orb i r)) (nd4 y D (orb i (ac i)))
          (sig hinj τ))))
    rw [hp, view_gG (sig hinj τ) y T (fun r => nd4 y D (cc cl r)) _ _ hocc, hdest_gG, hrule cl,
      g_nd4T hinj]
    funext r
    rw [← h3 r]
    by_cases hr : r = ac i
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  · obtain ⟨r, hr⟩ := (htab (idxL nx i0 t)).2.2.2.2.2
    exact hr (nd4_inj hinj y (hg r _))

/-- The code of `y`. -/
def cY : Code := fun _ => false

/-- The code of `y + a`, the node `x`. -/
def cA : Code := ![true, false, false, false]

/-- The code of `y + b`, the node `z`. -/
def cB : Code := ![false, true, false, false]

/-- The code of `y + e`, the node `w`. -/
def cE : Code := ![false, false, true, false]

/-- The code of `y + a + f`, the node `x + f`. -/
def cAF : Code := ![true, false, false, true]

/-- A permutation of `0, 1, 2, 3` from a table and its inverse. -/
def pv (f g : Fin 4 → Fin 4) (h1 : ∀ i, g (f i) = i) (h2 : ∀ i, f (g i) = i) :
    Equiv.Perm (Fin 4) := ⟨f, g, h1, h2⟩

/-- Four pairwise distinct directions `a, b, e, f` give an injective `dir4`. -/
theorem dir4_inj {d : ℕ} {a b e f : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e) : Function.Injective (dir4 a b e f) := by
  exact Shared.Dir4Inj.dir4_inj_aux hab hea heb hfa hfb hfe

/-- The zero code is `y`. -/
theorem nd_Y {d : ℕ} (D : Fin 4 → Fin d) (y : Wd d) : nd4 y D cY = y := nd4_zero y

/-- The code `cA` is `flipR y a`. -/
theorem nd_A {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cA = flipR y a := by
  rw [nd4_step hinj y cY cA 0 (by decide), nd_Y]; rfl

/-- The code `cB` is `flipR y b`. -/
theorem nd_B {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cB = flipR y b := by
  rw [nd4_step hinj y cY cB 1 (by decide), nd_Y]; rfl

/-- The code `cE` is `flipR y e`. -/
theorem nd_E {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cE = flipR y e := by
  rw [nd4_step hinj y cY cE 2 (by decide), nd_Y]; rfl

/-- The code `cAF` is `flipR (flipR y a) f`. -/
theorem nd_AF {d : ℕ} {a b e f : Fin d} (hinj : Function.Injective (dir4 a b e f)) (y : Wd d) :
    nd4 y (dir4 a b e f) cAF = flipR (flipR y a) f := by
  rw [nd4_step hinj y cA cAF 3 (by decide), nd_A hinj]; rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafRShared
