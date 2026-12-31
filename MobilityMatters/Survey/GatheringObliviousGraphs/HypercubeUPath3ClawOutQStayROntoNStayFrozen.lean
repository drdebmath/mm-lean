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
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd5

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, claw leaf out, claw centre stays, the robot at `y` moves onto a near leaf; the near leaf stays; All robots stay once y empties. Use the swap b e for z and identity for w and v.

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1586 (`path3_bad_clawOut_qStay_rOnto`, `HypercubeUPath3ClawOutQStayROnto.lean`).
Path `x = flipR y a`, `y`, `z = flipR y b`; the endpoint stays (`hE`), the centre moves along
`e ∉ {a, b}` (`hC`), a lone star leaf leaves the cube along `f` (`hL`), a claw leaf leaves the
cube along `g ∉ {a, b, e}` (`hK`), the claw centre stays (`hQ`), the robot at `y` in
`S1 = y, y+b, y+e, y+a+g` moves along `h ∈ {b, e}` onto an occupied near leaf (`hR`).  `hN` is the rule's answer for the near leaf `z = y+b`
of `S1` (robot at `z`, frame `1`): the near leaf `z` stays.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawOut_qStay_rOnto_nStay_frozen` | PROVED |
| a lasso checked on tables is a run never gathered | `lasso_never` | PROVED |

**Proof.**  Four robots on `y, x, z, y` (order `0, 1, 2, 3`).  Round 0: the centre robot leaves
along `e` onto `w = y + e` (`hC`); round 1: the robot at `x` sees the claw and leaves along `g`
onto `v = y + a + g` (`hK`); round 2: the robot at `z` stays (`hN`); round 3: the last robot at
`y` moves onto `y + h ∈ {z, w}` (`hR`, frame `1`).  The occupancy is then `S0 = {z, w, v}` for
ever: a robot at `w` stays (`hW`, frame `1`), at `v` stays (`hV`, frame `1`), at `z` stays (`hW`
through the swap of `b` and `e`, which fixes `y` and `v` and exchanges `z` and `w`).  The run is
a lasso with a prefix of 4 rounds and a period of 4, checked by `decide` on tables (`tabB` for
`h = b`, `tabE` for `h = e`).  The hypotheses `hA hE hL hQ` are not needed by this run.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutQStayROntoNStayFrozen

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok hviewN hdest_one view_occ not_solves_of flipR_flipR)
/-! ## 1. Words, views, executions (shared helpers from `Shared/Helpers07.lean`; the others as in `HypercubeUPath3StarOut.lean` and `HypercubeUPath3ClawOutQStayROntoNBackFStay.lean`) -/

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

/-- The automorphism `gT σ y` fixes `y`. -/
theorem gT_self {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) : gT σ y y = y := by
  funext l; simp [gT]

/-- `gT σ y` sends a step along `j` from `v` to a step along `σ j` from the image of `v`. -/
theorem gT_flipR {d : ℕ} (σ : Equiv.Perm (Fin d)) (y v : Wd d) (j : Fin d) :
    gT σ y (flipR v j) = flipR (gT σ y v) (σ j) :=
  GtFlipr.gt_flipR_aux σ y v j

/-- `gT σ y` sends the neighbour `y + j` of `y` to the neighbour `y + σ j`. -/
theorem gT_flip {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) (j : Fin d) :
    gT σ y (flipR y j) = flipR y (σ j) := by
  rw [gT_flipR, gT_self]

/-- `gT σ y` is injective. -/
theorem gT_inj {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) {v w : Wd d}
    (h : gT σ y v = gT σ y w) : v = w := by
  exact GtInj.gt_inj_aux σ y v w h

/-- The inverse of the identity permutation acts as the identity (`rfl`). -/
theorem one_symm_apply {d : ℕ} (l : Fin d) : (Equiv.symm (1 : Equiv.Perm (Fin d))) l = l :=
  OneSymmApply.one_symm_apply l

/-- **Frames follow the automorphism**: the frame `σ` at `gT σ y p` is the image under `gT σ y`
of the frame `1` at `p`. -/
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

/-- **Moves follow the automorphism**: the answer `m`, read in the frame `σ` at `gT σ y p`, leads
to the image under `gT σ y` of the node it leads to in the frame `1` at `p`. -/
theorem hdest_g {d : ℕ} (σ : Equiv.Perm (Fin d)) (y p : Wd d) (m : Option (Fin d)) :
    hdest (gT σ y p) σ m = gT σ y (hdest p 1 m) := by
  exact HdestG.hdest_g_aux σ y p m

/-- A node differs from each of its neighbours (stated as `y = flipR y i ↔ False`). -/
theorem flipR_ne' {d : ℕ} (y : Wd d) (i : Fin d) : y = flipR y i ↔ False :=
  FliprNe.flipR_ne' y i

/-- The frame `1` gives the identity automorphism: `gT 1 y v = v`. -/
theorem gT_one {d : ℕ} (y v : Wd d) : gT 1 y v = v :=
  GtOne.gt_one_aux y v

/-! ## 3. The nodes of S1 and the frames `1` and `swap b e` -/

/-- The nodes `y, y + a, y + b, y + e, y + a + g` (codes `0, 1, 2, 3, 4`). -/
def nd5 {d : ℕ} (y : Wd d) (a b e g : Fin d) : Fin 5 → Wd d :=
  ![y, flipR y a, flipR y b, flipR y e, flipR (flipR y a) g]

/-- The adversary's frames: `1` and the swap of `b` and `e` (it fixes S1 and `y`). -/
def frP {d : ℕ} (b e : Fin d) : Fin 2 → Equiv.Perm (Fin d) := ![1, Equiv.swap b e]

/-- The action of the two frames on the node codes. -/
def hat2 : Fin 2 → Fin 5 → Fin 5 := ![![0, 1, 2, 3, 4], ![0, 1, 3, 2, 4]]

/-- **The two frames on the five nodes**: `gT (frP b e p) y` maps the node of code `n` to the
node of code `hat2 p n`; the frame `1` fixes every code, the swap of `b` and `e` exchanges
`y + b` and `y + e` (codes `2, 3`) and fixes `y`, `y + a` and `y + a + g`. It needs `a, g`
outside `{b, e}` and `g ≠ b, e` (`hab hea hgb hge`). -/
theorem g_nd5 {d : ℕ} (y : Wd d) {a b e g : Fin d} (hab : a ≠ b) (hea : e ≠ a)
    (hgb : g ≠ b) (hge : g ≠ e) (p : Fin 2) (n : Fin 5) :
    gT (frP b e p) y (nd5 y a b e g n) = nd5 y a b e g (hat2 p n) :=
  GNd5.g_nd5_swap_gen gT y (gT_one y) (fun σ => gT_self σ y) (fun σ v j => gT_flipR σ y v j)
    hab hea hgb hge p n

/-! ## 4. Lassos of runs through the path, the claw, S1 and S0 -/

/-- The canonical configurations (codes): `0` the path `x, y, z` seen from `y`, `1` the claw
`y; x, z, y + e` seen from `x`, `2, 3` S1 seen from `y` and from `y + b`, `4, 5` S0
`= y + b, y + e, y + a + g` seen from `y + e` and from `y + a + g`. -/
def ccC : Fin 6 → Fin 4 → Fin 5 :=
  ![![1, 0, 2, 2], ![1, 0, 2, 3], ![0, 2, 3, 4], ![0, 2, 3, 4], ![2, 3, 4, 4], ![2, 3, 4, 4]]
/-- The canonical active node. -/
def cvC : Fin 6 → Fin 5 := ![0, 1, 0, 2, 3, 4]
/-- The canonical destinations (`hc` is the code of `y + h`): `hC`, `hK`, `hR`, `hN`, `hW`, `hV`. -/
def cdC (hc : Fin 5) : Fin 6 → Fin 5 := ![3, 4, hc, 2, 3, 4]

/-- The table conditions of a lasso at the state `i`. -/
abbrev TabOk {k N : ℕ} (orb : Fin N → Fin k → Fin 5) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 6) (hc : Fin 5) (pm : Fin N → Fin 2) (i : Fin N) : Prop :=
  (∀ n, (∃ r, orb i r = n) ↔ (∃ r, hat2 (pm i) (ccC (cls i) r) = n)) ∧
    orb i (ac i) = hat2 (pm i) (cvC (cls i)) ∧
    Function.update (orb i) (ac i) (hat2 (pm i) (cdC hc (cls i))) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered.** -/
theorem lasso_never (u : HRule) {d k N : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : Wd d)
    {a b e g : Fin d} (hab : a ≠ b) (hea : e ≠ a) (hgb : g ≠ b) (hge : g ≠ e)
    (hnd : Function.Injective (nd5 y a b e g)) (hc : Fin 5)
    (hrule : ∀ j, hdest (nd5 y a b e g (cvC j)) 1 (u.move d (hview .none
      (fun r => nd5 y a b e g (ccC j r)) (nd5 y a b e g (cvC j)) 1)) = nd5 y a b e g (cdC hc j))
    (orb : Fin N → Fin k → Fin 5) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 6) (pm : Fin N → Fin 2) (i0 : Fin N) (hac0 : (ac i0).val = 0)
    (htab : ∀ i, TabOk orb nx ac cls hc pm i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => nd5 y a b e g (orb i0 r)⟩ := by
  have G := g_nd5 y hab hea hgb hge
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
  refine not_solves_of (mkExec hd hk _ u (fun t r => nd5 y a b e g (orb (idxL nx i0 t) r))
    (fun t _ => frP b e (pm (idxL nx i0 t))) rfl (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    obtain ⟨h1, h2, h3, -, -⟩ := htab (idxL nx i0 t)
    set i := idxL nx i0 t with hi
    show (fun r => nd5 y a b e g (orb (nx i) r)) = _
    have hp : nd5 y a b e g (orb i (ac i)) = gT (frP b e (pm i)) y (nd5 y a b e g (cvC (cls i))) := by
      rw [h2, G]
    have hocc : ∀ w, (∃ r, nd5 y a b e g (orb i r) = w) ↔
        (∃ r, gT (frP b e (pm i)) y (nd5 y a b e g (ccC (cls i) r)) = w) := by
      intro w
      simp only [G]
      constructor
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := (h1 (orb i r)).mp ⟨r, rfl⟩
        exact ⟨r', by rw [hr']⟩
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := (h1 _).mpr ⟨r, rfl⟩
        exact ⟨r', by rw [hr']⟩
    show _ = Function.update (fun r => nd5 y a b e g (orb i r)) (ac i)
      (hdest (nd5 y a b e g (orb i (ac i))) (frP b e (pm i))
        (u.move d (hview .none (fun r => nd5 y a b e g (orb i r)) (nd5 y a b e g (orb i (ac i)))
          (frP b e (pm i)))))
    rw [hp, view_g (frP b e (pm i)) y (fun r => nd5 y a b e g (ccC (cls i) r)) _ _ hocc, hdest_g,
      hrule (cls i), G, ← h3]
    funext r
    by_cases hr : r = ac i
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  · obtain ⟨r, hr⟩ := (htab (idxL nx i0 t)).2.2.2.2
    exact hr (hnd (hg r _))

/-! ## 5. The run: four robots on `y, x, z, y`, a lasso of period 4

Codes `0 = y`, `1 = x`, `2 = y + b`, `3 = y + e`, `4 = y + a + g`.  Rounds 0–3 as in the module
docstring; from round 4 on every robot stays (the robot at `y + b` through the frame `swap b e`).
`orbB, pmB` are the states and frames when `h = b`, `orbE, pmE` when `h = e`. -/

/-- The states (codes of the four robots' nodes) of the run when `h = b`: rounds 0–3, then from
state 4 on the occupancy `S0` with the robots on `y + e, y + a + g, y + b, y + b`. -/
def orbB : Fin 8 → Fin 4 → Fin 5 :=
  ![![0, 1, 2, 0], ![3, 1, 2, 0], ![3, 4, 2, 0], ![3, 4, 2, 0],
    ![3, 4, 2, 2], ![3, 4, 2, 2], ![3, 4, 2, 2], ![3, 4, 2, 2]]
/-- The states of the run when `h = e`: as `orbB`, but the last robot lands on `y + e`. -/
def orbE : Fin 8 → Fin 4 → Fin 5 :=
  ![![0, 1, 2, 0], ![3, 1, 2, 0], ![3, 4, 2, 0], ![3, 4, 2, 0],
    ![3, 4, 2, 3], ![3, 4, 2, 3], ![3, 4, 2, 3], ![3, 4, 2, 3]]
/-- The successor of a state: `0 → 1 → … → 7 → 4` (prefix 4 states, period 4). -/
def nxS : Fin 8 → Fin 8 := ![1, 2, 3, 4, 5, 6, 7, 4]
/-- The robot activated in each state (the round robin `0, 1, 2, 3`). -/
def acS : Fin 8 → Fin 4 := ![0, 1, 2, 3, 0, 1, 2, 3]
/-- The canonical configuration (`ccC`) of each state: the path, the claw, `S1` from `y + b`,
`S1` from `y`, then `S0` from `y + e`, from `y + a + g`, from `y + e`, from `y + e`. -/
def clsS : Fin 8 → Fin 6 := ![0, 1, 3, 2, 4, 5, 4, 4]
/-- The adversary's frames when `h = b`: `1`, except the swap of `b` and `e` in states 6 and 7,
where the robots at `y + b` are activated. -/
def pmB : Fin 8 → Fin 2 := ![0, 0, 0, 0, 0, 0, 1, 1]
/-- The adversary's frames when `h = e`: `1`, except the swap of `b` and `e` in state 6, where
the robot at `y + b` is activated. -/
def pmE : Fin 8 → Fin 2 := ![0, 0, 0, 0, 0, 0, 1, 0]

/-- The table conditions of the lasso for `h = b` (code `2`), checked by `decide`. -/
theorem tabB : ∀ i, TabOk orbB nxS acS clsS 2 pmB i := by decide

/-- The table conditions of the lasso for `h = e` (code `3`), checked by `decide`. -/
theorem tabE : ∀ i, TabOk orbE nxS acS clsS 3 pmE i := by decide

/-! ## 6. The main case -/

set_option linter.unusedVariables false in
/-- **[Cicerone2025Gathering] Corollary 1 p.8, one case of the rule: the near leaf of `S1` stays,
then every robot stays once `y` empties.**  For the answers `hC hK hR hN hW hV` of the rule `u`
(read in the frame `1`; `a, b, e, g` pairwise distinct as the hypotheses say, `h ∈ {b, e}`),
some placement of four robots on the path `x = y + a, y, z = y + b` (each of the three nodes
occupied, the robots on `y, x, z, y`) is not gathered by `u` under the round robin
`0, 1, 2, 3`: the run is the lasso `orbB` / `orbE` and never gathers.  The answers `hA hE hL hQ`
and the direction `f` (with `hfa hfb hfe`) are hypotheses of the parent case split that this run
does not use (hence the `unusedVariables` option); they are kept so that the statement matches
the parent #1586. -/
theorem path3_bad_clawOut_qStay_rOnto_nStay_frozen (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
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
    (hN : u.move d (hview .none ![y, flipR y b, flipR y e, flipR (flipR y a) g] (flipR y b) 1) = none)
    (hW : u.move d (hview .none ![flipR y b, flipR y e, flipR (flipR y a) g] (flipR y e) 1) = none)
    (hV : u.move d (hview .none ![flipR y b, flipR y e, flipR (flipR y a) g] (flipR (flipR y a) g) 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have key : ∀ c p q : Bool, xor c p = xor c q → p = q := by decide
  have hcode : ∀ i j : Fin 5, ![false, true, false, false, true] i = ![false, true, false, false, true] j →
      ![false, false, true, false, false] i = ![false, false, true, false, false] j →
      ![false, false, false, true, false] i = ![false, false, false, true, false] j →
      ![false, false, false, false, true] i = ![false, false, false, false, true] j → i = j := by
    decide
  have ca : ∀ n, nd5 y a b e g n a = xor (y a) (![false, true, false, false, true] n) := by
    intro n; fin_cases n <;> simp [nd5, flipR, hab, Ne.symm hea, Ne.symm hga]
  have cb : ∀ n, nd5 y a b e g n b = xor (y b) (![false, false, true, false, false] n) := by
    intro n; fin_cases n <;> simp [nd5, flipR, Ne.symm hab, Ne.symm heb, Ne.symm hgb]
  have ce : ∀ n, nd5 y a b e g n e = xor (y e) (![false, false, false, true, false] n) := by
    intro n; fin_cases n <;> simp [nd5, flipR, hea, heb, Ne.symm hge]
  have cg : ∀ n, nd5 y a b e g n g = xor (y g) (![false, false, false, false, true] n) := by
    intro n; fin_cases n <;> simp [nd5, flipR, hga, hgb, hge]
  have hnd : Function.Injective (nd5 y a b e g) := by
    intro i j hij
    have ha := congrFun hij a
    have hb := congrFun hij b
    have he := congrFun hij e
    have hg := congrFun hij g
    rw [ca, ca] at ha
    rw [cb, cb] at hb
    rw [ce, ce] at he
    rw [cg, cg] at hg
    exact hcode i j (key _ _ _ ha) (key _ _ _ hb) (key _ _ _ he) (key _ _ _ hg)
  have hP : ∀ w, (∃ r, nd5 y a b e g (ccC 0 r) = w) ↔ (∃ r, ![flipR y a, y, flipR y b] r = w) := by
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
  have hS4 : ∀ w, (∃ r, nd5 y a b e g (ccC 4 r) = w) ↔
      (∃ r, ![flipR y b, flipR y e, flipR (flipR y a) g] r = w) := by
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
  have hS5 : ∀ w, (∃ r, nd5 y a b e g (ccC 5 r) = w) ↔
      (∃ r, ![flipR y b, flipR y e, flipR (flipR y a) g] r = w) := by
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
  have h1 : (fun r => nd5 y a b e g (ccC 1 r)) = ![flipR y a, y, flipR y b, flipR y e] := by
    funext r; fin_cases r <;> rfl
  have h2 : (fun r => nd5 y a b e g (ccC 2 r)) =
      ![y, flipR y b, flipR y e, flipR (flipR y a) g] := by
    funext r; fin_cases r <;> rfl
  have h3 : (fun r => nd5 y a b e g (ccC 3 r)) =
      ![y, flipR y b, flipR y e, flipR (flipR y a) g] := by
    funext r; fin_cases r <;> rfl
  have hrule : ∀ hc : Fin 5, flipR y h = nd5 y a b e g hc → ∀ j, hdest (nd5 y a b e g (cvC j)) 1
      (u.move d (hview .none (fun r => nd5 y a b e g (ccC j r)) (nd5 y a b e g (cvC j)) 1)) =
      nd5 y a b e g (cdC hc j) := by
    intro hc hhc j
    fin_cases j
    · show hdest y 1 (u.move d (hview .none (fun r => nd5 y a b e g (ccC 0 r)) y 1)) = flipR y e
      rw [view_occ _ _ _ _ hP, hC, hdest_one]
    · show hdest (flipR y a) 1 (u.move d (hview .none (fun r => nd5 y a b e g (ccC 1 r))
        (flipR y a) 1)) = flipR (flipR y a) g
      rw [h1, hK, hdest_one]
    · show hdest y 1 (u.move d (hview .none (fun r => nd5 y a b e g (ccC 2 r)) y 1)) =
        nd5 y a b e g hc
      rw [h2, hR, hdest_one, hhc]
    · show hdest (flipR y b) 1 (u.move d (hview .none (fun r => nd5 y a b e g (ccC 3 r))
        (flipR y b) 1)) = flipR y b
      rw [h3, hN]
      rfl
    · show hdest (flipR y e) 1 (u.move d (hview .none (fun r => nd5 y a b e g (ccC 4 r))
        (flipR y e) 1)) = flipR y e
      rw [view_occ _ _ _ _ hS4, hW]
      rfl
    · show hdest (flipR (flipR y a) g) 1 (u.move d (hview .none (fun r => nd5 y a b e g (ccC 5 r))
        (flipR (flipR y a) g) 1)) = flipR (flipR y a) g
      rw [view_occ _ _ _ _ hS5, hV]
      rfl
  refine ⟨4, by norm_num, fun r => nd5 y a b e g (orbB 0 r), fun j => ?_, ⟨1, rfl⟩, ⟨0, rfl⟩,
    ⟨2, rfl⟩, ?_⟩
  · fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · rcases hh with hhb | hhe
    · exact lasso_never u hd (by norm_num) y hab hea hgb hge hnd 2
        (hrule 2 (by rw [hhb]; rfl)) orbB nxS acS clsS pmB 0 rfl tabB
    · have h0 : orbB 0 = orbE 0 := by decide
      rw [h0]
      exact lasso_never u hd (by norm_num) y hab hea hgb hge hnd 3
        (hrule 3 (by rw [hhe]; rfl)) orbE nxS acS clsS pmE 0 rfl tabE

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutQStayROntoNStayFrozen
