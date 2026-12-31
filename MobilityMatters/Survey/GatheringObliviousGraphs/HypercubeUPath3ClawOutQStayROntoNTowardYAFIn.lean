module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OneSymmApply
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.WUpd

@[expose] public section

/-!
# Hypercubes, round robin: P3, claw leaf out, claw centre stays, `y` onto a near leaf, near leaf toward `y+a+g`, in S2 `y` moves to `x`; the far leaf moves back next to y

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #2329 (`path3_bad_clawOut_qStay_rOnto_nToward_yA`, `HypercubeUPath3ClawOutQStayROntoNTowardYA.lean`).
Path `x = flipR y a`, `y`, `z = flipR y b`; the hypotheses `hA hE hC hL hK hQ hR hN hY` are those of #2329.
`hF` is the rule's answer for the far leaf `y+a+g` of `S1 = y, y+b, y+e, y+a+g` (robot at `y+a+g`, frame `1`):
the far leaf `y+a+g` of `S1` moves along `m ∈ {a, g}` back next to `y` (a claw on `y`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawOut_qStay_rOnto_nToward_yA_fIn` | PROVED |
| a lasso checked on tables is a run never gathered | `lasso_never` | PROVED |

**Proof.**  Four robots on `y, x, z, y` (round robin `0, 1, 2, 3`).  Write `y + S` for `y` with
the coordinates of `S ⊆ {a, b, e, g}` flipped (16 nodes, coded by masks).  Every configuration
of the run is the image of one of five canonical views under an automorphism
`v ↦ w ⊕ σ (y ⊕ v)` of `Q_d` (`gS`; `σ` permutes `a, b, e, g`, `w = y + s` is a translation;
the adversary's frame is `σ`, and views do not see translations): the path seen from `y`
(`hC`), the claw `y; x, z, y+e` seen from `x` (`hK`), S1 seen from the near leaf `y+b` (`hN`)
and from the far leaf `y+a+g` (`hF`), and S2 `y, y+e, y+a+g, y+a+b` seen from `y` (`hY`).
The run: round 0 `y → y+e` (`hC`, `y` stays held), round 1 `x → x+g` (`hK`), round 2
`z → z+j` (`hN`), round 3 `y → x` (`hY`): S1 again with centre `x`; then period 4 (8 for
two of the four cases): the far leaf moves in (`hF`), a near leaf leaves the claw along the
free direction (`hK`), the other near leaf moves toward the new far leaf (`hN`), the centre
follows (`hY`).  A search found the lasso for each `j, m ∈ {a, g}`; `decide` checks it on
tables (`TabOk`).  The hypotheses `hA hE hL hQ hR` are not needed by this run.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutQStayROntoNTowardYAFIn

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok hviewN hdest_one view_occ not_solves_of flipR_flipR)
/-! ## 1. Words, views, executions (shared helpers from `Shared/Helpers07.lean`; the others as in `HypercubeUPath3ClawOutQStayROntoNBackFIn.lean`) -/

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

/-! ## 2. Automorphisms `v ↦ w ⊕ σ (y ⊕ v)`, and how views and moves follow them -/

/-- The automorphism `v ↦ w ⊕ σ (y ⊕ v)` of `Q_d` (it sends `y` to `w`). -/
def gS {d : ℕ} (σ : Equiv.Perm (Fin d)) (y w v : Wd d) : Wd d :=
  fun l => xor (w l) (xor (y (σ.symm l)) (v (σ.symm l)))

/-- Injectivity of the automorphism `gS σ y w` in its last argument. If `gS σ y w v` and `gS σ y w v'` are equal, then `v = v'`, for every permutation `σ` and words `y w`. No hypothesis on `σ`, `y` or `w` is needed. -/
theorem gS_inj {d : ℕ} (σ : Equiv.Perm (Fin d)) (y w : Wd d) {v v' : Wd d}
    (h : gS σ y w v = gS σ y w v') : v = v' := by
  funext m
  have := congrFun h (σ m)
  simpa [gS] using this

/-- The inverse of the identity permutation on `Fin d` fixes every coordinate `l`. This is the special case used when passing from the frame `1` to its symmetric under `gS`. -/
theorem one_symm_apply {d : ℕ} (l : Fin d) : (Equiv.symm (1 : Equiv.Perm (Fin d))) l = l :=
  OneSymmApply.one_symm_apply l

/-- How `hframe` follows the automorphism `gS σ y w`: reframing the word `p` by `z` in frame `1` and then applying `gS σ y w` gives the same word as reframing the image `gS σ y w p` by `z` in frame `σ`. This holds for every `σ`, `y`, `w`, `p` and `z`. -/
theorem hframe_g {d : ℕ} (σ : Equiv.Perm (Fin d)) (y w p z : Wd d) :
    hframe (gS σ y w p) σ z = gS σ y w (hframe p 1 z) := by
  funext l
  simp only [hframe, gS, one_symm_apply]
  cases w l <;> cases y (σ.symm l) <;> cases p (σ.symm l) <;> cases z (σ.symm l) <;> rfl

/-- **Views follow the automorphism**: a robot at `g p` in the frame `σ` sees, in the image
configuration, what a robot at `p` sees in the frame `1`. -/
theorem view_g {d k k' : ℕ} (σ : Equiv.Perm (Fin d)) (y w : Wd d) (c : Fin k → Wd d)
    (c' : Fin k' → Wd d) (p : Wd d)
    (h : ∀ v, (∃ r, c' r = v) ↔ (∃ r, gS σ y w (c r) = v)) :
    hview .none c' (gS σ y w p) σ = hview .none c p 1 := by
  funext z
  rw [hviewN, hviewN, hframe_g]
  refine if_congr ?_ rfl rfl
  rw [h]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, gS_inj σ y w hr⟩, fun ⟨r, hr⟩ => ⟨r, by rw [hr]⟩⟩

/-- How the destination `hdest` follows the automorphism `gS σ y w`: the destination from `gS σ y w p` in frame `σ` under the move `m` is `gS σ y w` applied to the destination from `p` in frame `1` under the same move `m`. The case `m = none` is immediate; for `m = some j` it is `hframe_g` at the unit word for `j`. -/
theorem hdest_g {d : ℕ} (σ : Equiv.Perm (Fin d)) (y w p : Wd d) (m : Option (Fin d)) :
    hdest (gS σ y w p) σ m = gS σ y w (hdest p 1 m) := by
  cases m with
  | none => rfl
  | some j => exact hframe_g σ y w p (unitW j)

/-! ## 3. Nodes `y + S` coded by masks, frames permuting `a, b, e, g` and translating -/

/-- The directions `a, b, e, g`. -/
def Dv {d : ℕ} (a b e g : Fin d) : Fin 4 → Fin d := ![a, b, e, g]

/-- The word `y` with the directions of the mask `m` flipped. -/
def W {d : ℕ} (y : Wd d) (D : Fin 4 → Fin d) (m : Fin 4 → Bool) : Wd d :=
  fun l => xor (y l) (decide (∃ i, m i = true ∧ D i = l))

/-- The all-`false` mask flips no direction: `W y D (fun _ => false)` is just the base word `y`, for every `y` and every direction list `D`. No injectivity hypothesis on `D` is needed. -/
theorem W_zero {d : ℕ} (y : Wd d) (D : Fin 4 → Fin d) : W y D (fun _ => false) = y := by
  funext l; simp [W]

/-- Setting one mask entry to `true` flips exactly that direction. If `D` is injective and `m i = false`, then `W y D (Function.update m i true)` is `flipR (W y D m) (D i)`: the word obtained from `y` by flipping the directions selected by `m`, with the direction `D i` additionally flipped. -/
theorem W_upd {d : ℕ} (y : Wd d) {D : Fin 4 → Fin d} (hD : Function.Injective D)
    (m : Fin 4 → Bool) (i : Fin 4) (hm : m i = false) :
    W y D (Function.update m i true) = flipR (W y D m) (D i) :=
  WUpd.xorMask_update_eq_flipR y hD m i hm

/-- The decision `decide (∃ j, mm j = true ∧ D j = D i)` detects exactly the `i`-th entry of the mask `mm`. If `D` is injective, it is `mm i`: when `mm i = true`, the witness is `j = i`; when `mm i = false`, any witness `j` with `D j = D i` would have to be `i` by injectivity, contradicting `mm i = false`. -/
theorem dec_D {d : ℕ} {D : Fin 4 → Fin d} (hD : Function.Injective D) (mm : Fin 4 → Bool)
    (i : Fin 4) : decide (∃ j, mm j = true ∧ D j = D i) = mm i := by
  by_cases hmi : mm i = true
  · rw [hmi]; exact decide_eq_true ⟨i, hmi, rfl⟩
  · rw [Bool.not_eq_true] at hmi
    rw [hmi]
    refine decide_eq_false ?_
    rintro ⟨j, hj, hd⟩
    rw [hD hd, hmi] at hj
    exact Bool.noConfusion hj

/-- If `l` is not in the range of `D` (`∀ i, D i ≠ l`), then no `j` can satisfy `D j = l`, so `decide (∃ j, mm j = true ∧ D j = l)` is `false`, for every mask `mm`. No injectivity hypothesis on `D` is needed. -/
theorem dec_D_none {d : ℕ} {D : Fin 4 → Fin d} (mm : Fin 4 → Bool) (l : Fin d)
    (hl : ∀ i, D i ≠ l) : decide (∃ j, mm j = true ∧ D j = l) = false :=
  decide_eq_false (fun ⟨j, _, hj⟩ => hl j hj)

/-- Injectivity of the mask coding for fixed base `y`: if `D` is injective and `W y D m = W y D m'`, then the masks are equal, `m = m'`. Equality at each direction `D i` forces `m i = m' i`, using `dec_D`. -/
theorem W_inj {d : ℕ} (y : Wd d) {D : Fin 4 → Fin d} (hD : Function.Injective D)
    {m m' : Fin 4 → Bool} (h : W y D m = W y D m') : m = m' := by
  funext i
  have := congrFun h (D i)
  simp only [W] at this
  rw [dec_D hD m, dec_D hD m'] at this
  cases hy : y (D i) <;> rw [hy] at this <;> simpa using this

/-- **Automorphisms act on masks**: if `σ` permutes the directions by `π`, the image of
`y + S` under `v ↦ (y + s) ⊕ σ (y ⊕ v)` is `y + (s ⊕ π S)`. -/
theorem gS_W {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) {D : Fin 4 → Fin d}
    (hD : Function.Injective D) (π : Fin 4 → Fin 4)
    (hσ : ∀ i, σ (D i) = D (π i)) (hπ : ∀ j, ∃ i, π i = j) (s m m' : Fin 4 → Bool)
    (hm : ∀ i, m' (π i) = xor (s (π i)) (m i)) : gS σ y (W y D s) (W y D m) = W y D m' := by
  funext l
  simp only [gS, W]
  by_cases hl : ∃ j, D j = l
  · obtain ⟨j0, rfl⟩ := hl
    obtain ⟨i0, rfl⟩ := hπ j0
    have hs : σ.symm (D (π i0)) = D i0 := by rw [Equiv.symm_apply_eq, hσ]
    rw [hs, dec_D hD, dec_D hD, dec_D hD, hm]
    cases y (D (π i0)) <;> cases y (D i0) <;> cases s (π i0) <;> cases m i0 <;> rfl
  · simp only [not_exists] at hl
    have hl' : ∀ i, D i ≠ σ.symm l := fun i h =>
      hl (π i) (by rw [← hσ, h, Equiv.apply_symm_apply])
    rw [dec_D_none _ _ hl, dec_D_none _ _ hl, dec_D_none _ _ hl']
    cases y l <;> cases y (σ.symm l) <;> rfl

/-- The masks of the node codes `n < 16`: bit `0` is `a`, bit `1` is `b`, bit `2` is `e`, bit
`3` is `g` (so `0 = y`, `1 = x`, `2 = z`, `4 = y+e`, `9 = y+a+g`, `3 = y+a+b`). -/
def mask : Fin 16 → Fin 4 → Bool :=
  ![![false, false, false, false], ![true, false, false, false], ![false, true, false, false],
    ![true, true, false, false], ![false, false, true, false], ![true, false, true, false],
    ![false, true, true, false], ![true, true, true, false], ![false, false, false, true],
    ![true, false, false, true], ![false, true, false, true], ![true, true, false, true],
    ![false, false, true, true], ![true, false, true, true], ![false, true, true, true],
    ![true, true, true, true]]

/-- The nodes. -/
def nd {d : ℕ} (y : Wd d) (a b e g : Fin d) (n : Fin 16) : Wd d := W y (Dv a b e g) (mask n)

/-! The frames used by the runs: `frm q` permutes `a, b, e, g` as `piT q`, and the automorphism
`q` translates by `y + shT q`; `mapT q` is its action on the node codes. -/

/-- The table of 21 frames used by the runs, indexed by `q : Fin 21`. Each entry is a permutation of `Fin d` built from the identity and swaps of the directions `a b e g` (in products, as written); it is the adversary frame that permutes `a, b, e, g` as `piT q`. No hypothesis on `a b e g` is stated here: the entries are the swaps themselves, and distinctness of the directions is used by callers when the table is interpreted. -/
def frm {d : ℕ} (a b e g : Fin d) : Fin 21 → Equiv.Perm (Fin d) :=
  ![(1),
    (Equiv.swap e g),
    (Equiv.swap a g),
    (1),
    (Equiv.swap e g),
    (Equiv.swap a g),
    (Equiv.swap a b * Equiv.swap a e * Equiv.swap a g),
    (Equiv.swap a e),
    (Equiv.swap e g),
    (Equiv.swap a b * Equiv.swap a e * Equiv.swap a g),
    (Equiv.swap a e),
    (Equiv.swap a b * Equiv.swap a g),
    (Equiv.swap a b * Equiv.swap a e),
    (Equiv.swap e g),
    (Equiv.swap a b * Equiv.swap a e * Equiv.swap e g),
    (Equiv.swap a b * Equiv.swap a e),
    (Equiv.swap e g),
    (Equiv.swap a b * Equiv.swap a e * Equiv.swap e g),
    (1),
    (Equiv.swap a b * Equiv.swap a g),
    (Equiv.swap a b * Equiv.swap a e)]

/-- The table of index permutations corresponding to `frm`, indexed by `q : Fin 21` and returning a permutation of `Fin 4`. Indices follow the order `0 = a, 1 = b, 2 = e, 3 = g`, so for example `![0, 1, 3, 2]` is the swap of `e` and `g` and `![3, 1, 2, 0]` is the swap of `a` and `g`. -/
def piT : Fin 21 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3],
    ![0, 1, 3, 2],
    ![3, 1, 2, 0],
    ![0, 1, 2, 3],
    ![0, 1, 3, 2],
    ![3, 1, 2, 0],
    ![3, 0, 1, 2],
    ![2, 1, 0, 3],
    ![0, 1, 3, 2],
    ![3, 0, 1, 2],
    ![2, 1, 0, 3],
    ![3, 0, 2, 1],
    ![2, 0, 1, 3],
    ![0, 1, 3, 2],
    ![2, 0, 3, 1],
    ![2, 0, 1, 3],
    ![0, 1, 3, 2],
    ![2, 0, 3, 1],
    ![0, 1, 2, 3],
    ![3, 0, 2, 1],
    ![2, 0, 1, 3]]

/-- The table of translation codes used by the runs, indexed by `q : Fin 21` and returning a node code in `Fin 16` (the `mask`/`nd` coding: bit `0` is `a`, bit `1` is `b`, bit `2` is `e`, bit `3` is `g`). The automorphism for `q` translates by the word `y + shT q`, i.e. by `nd y a b e g (shT q)` once the directions are fixed. -/
def shT : Fin 21 → Fin 16 := ![0, 1, 1, 1, 0, 0, 1, 1, 5, 5, 5, 0, 8, 8, 8, 12, 12, 12, 8, 8, 0]

/-- The action of the automorphism for `q : Fin 21` on node codes `n : Fin 16`. The automorphism is the one used by `frm a b e g q` (which permutes the directions as `piT q`) and translating by the word coded by `shT q`; on masks this is the xor recorded in `hat_ok`. There are no hypotheses: `mapT` is an explicit table, and distinctness of the directions `a b e g` is used by callers when the table is interpreted through `nd`. -/
def mapT : Fin 21 → Fin 16 → Fin 16 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    ![1, 0, 3, 2, 9, 8, 11, 10, 5, 4, 7, 6, 13, 12, 15, 14],
    ![1, 9, 3, 11, 5, 13, 7, 15, 0, 8, 2, 10, 4, 12, 6, 14],
    ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14],
    ![0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15],
    ![0, 8, 2, 10, 4, 12, 6, 14, 1, 9, 3, 11, 5, 13, 7, 15],
    ![1, 9, 0, 8, 3, 11, 2, 10, 5, 13, 4, 12, 7, 15, 6, 14],
    ![1, 5, 3, 7, 0, 4, 2, 6, 9, 13, 11, 15, 8, 12, 10, 14],
    ![5, 4, 7, 6, 13, 12, 15, 14, 1, 0, 3, 2, 9, 8, 11, 10],
    ![5, 13, 4, 12, 7, 15, 6, 14, 1, 9, 0, 8, 3, 11, 2, 10],
    ![5, 1, 7, 3, 4, 0, 6, 2, 13, 9, 15, 11, 12, 8, 14, 10],
    ![0, 8, 1, 9, 4, 12, 5, 13, 2, 10, 3, 11, 6, 14, 7, 15],
    ![8, 12, 9, 13, 10, 14, 11, 15, 0, 4, 1, 5, 2, 6, 3, 7],
    ![8, 9, 10, 11, 0, 1, 2, 3, 12, 13, 14, 15, 4, 5, 6, 7],
    ![8, 12, 9, 13, 0, 4, 1, 5, 10, 14, 11, 15, 2, 6, 3, 7],
    ![12, 8, 13, 9, 14, 10, 15, 11, 4, 0, 5, 1, 6, 2, 7, 3],
    ![12, 13, 14, 15, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3],
    ![12, 8, 13, 9, 4, 0, 5, 1, 14, 10, 15, 11, 6, 2, 7, 3],
    ![8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7],
    ![8, 0, 9, 1, 12, 4, 13, 5, 10, 2, 11, 3, 14, 6, 15, 7],
    ![0, 4, 1, 5, 2, 6, 3, 7, 8, 12, 9, 13, 10, 14, 11, 15]]

-- jc=3 mc=8
/-- The occupied node codes of the `AA` lasso (the case `jc = 3`, `mc = 8`), indexed by state `i : Fin 10` and robot `r : Fin 4`. At state `i`, `orbAA i r` is the `Fin 16` code (`mask`/`nd` coding: bit `0` is `a`, bit `1` is `b`, bit `2` is `e`, bit `3` is `g`) of the node occupied by robot `r`. There are no hypotheses: it is an explicit table, checked together with `nxAA`, `acAA`, `clsAA` and `pmAA` by `tabAA`. -/
def orbAA : Fin 10 → Fin 4 → Fin 16 :=
  ![![0, 1, 2, 0],
    ![4, 1, 2, 0],
    ![4, 9, 2, 0],
    ![4, 9, 3, 0],
    ![4, 9, 3, 1],
    ![5, 9, 3, 1],
    ![5, 8, 3, 1],
    ![5, 8, 2, 1],
    ![5, 8, 2, 0],
    ![4, 8, 2, 0]]
/-- The next state of the `AA` lasso: `nxAA i` is the state after the active robot moves from state `i : Fin 10`. It cycles through `0, 1, …, 9` and returns from `9` to `2`. There are no hypotheses: it is an explicit table, checked with `orbAA`, `acAA`, `clsAA` and `pmAA` by `tabAA`. -/
def nxAA : Fin 10 → Fin 10 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 2]
/-- The active robot of the `AA` lasso: `acAA i` is the index `r : Fin 4` of the robot activated at state `i : Fin 10`, cycling `0, 1, 2, 3, 0, …`. There are no hypotheses: it is an explicit table, checked with `orbAA`, `nxAA`, `clsAA` and `pmAA` by `tabAA`. -/
def acAA : Fin 10 → Fin 4 := ![0, 1, 2, 3, 0, 1, 2, 3, 0, 1]
/-- The class code of the `AA` lasso: `clsAA i` is the index `Fin 5` of the canonical configuration `ccC (clsAA i)`, its active node `cvC (clsAA i)` and its destination `cdC jc mc (clsAA i)` at state `i : Fin 10`. There are no hypotheses: it is an explicit table, checked with `orbAA`, `nxAA`, `acAA` and `pmAA` by `tabAA`. -/
def clsAA : Fin 10 → Fin 5 := ![0, 1, 2, 3, 4, 1, 2, 3, 4, 1]
/-- The frame/permutation code of the `AA` lasso: `pmAA i` is the index `q : Fin 21` into `frm`, `piT`, `shT` and `mapT` for the adversary frame at state `i : Fin 10`. There are no hypotheses: it is an explicit table, checked with `orbAA`, `nxAA`, `acAA` and `clsAA` by `tabAA`. -/
def pmAA : Fin 10 → Fin 21 := ![0, 0, 0, 0, 1, 2, 3, 3, 4, 5]

-- jc=3 mc=1
/-- The occupied node codes of the `AG` lasso (the case `jc = 3`, `mc = 1`), indexed by state `i : Fin 12` and robot `r : Fin 4`. At state `i`, `orbAG i r` is the `Fin 16` code (`mask`/`nd` coding: bit `0` is `a`, bit `1` is `b`, bit `2` is `e`, bit `3` is `g`) of the node occupied by robot `r`. There are no hypotheses: it is an explicit table, checked together with `nxAG`, `acAG`, `clsAG` and `pmAG` by `tabAG`. -/
def orbAG : Fin 12 → Fin 4 → Fin 16 :=
  ![![0, 1, 2, 0],
    ![4, 1, 2, 0],
    ![4, 9, 2, 0],
    ![4, 9, 3, 0],
    ![4, 9, 3, 1],
    ![0, 9, 3, 1],
    ![0, 13, 3, 1],
    ![0, 13, 7, 1],
    ![0, 13, 7, 5],
    ![4, 13, 7, 5],
    ![4, 9, 7, 5],
    ![4, 9, 3, 5]]
/-- The next state of the `AG` lasso: `nxAG i` is the state after the active robot moves from state `i : Fin 12`. It cycles through `0, 1, …, 11` and returns from `11` to `4`. There are no hypotheses: it is an explicit table, checked with `orbAG`, `acAG`, `clsAG` and `pmAG` by `tabAG`. -/
def nxAG : Fin 12 → Fin 12 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 4]
/-- The active robot of the `AG` lasso: `acAG i` is the index `r : Fin 4` of the robot activated at state `i : Fin 12`, cycling `0, 1, 2, 3, 0, …`. There are no hypotheses: it is an explicit table, checked with `orbAG`, `nxAG`, `clsAG` and `pmAG` by `tabAG`. -/
def acAG : Fin 12 → Fin 4 := ![0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
/-- The class code of the `AG` lasso: `clsAG i` is the index `Fin 5` of the canonical configuration `ccC (clsAG i)`, its active node `cvC (clsAG i)` and its destination `cdC jc mc (clsAG i)` at state `i : Fin 12`. There are no hypotheses: it is an explicit table, checked with `orbAG`, `nxAG`, `acAG` and `pmAG` by `tabAG`. -/
def clsAG : Fin 12 → Fin 5 := ![0, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3]
/-- The frame/permutation code of the `AG` lasso: `pmAG i` is the index `q : Fin 21` into `frm`, `piT`, `shT` and `mapT` for the adversary frame at state `i : Fin 12`. There are no hypotheses: it is an explicit table, checked with `orbAG`, `nxAG`, `acAG` and `clsAG` by `tabAG`. -/
def pmAG : Fin 12 → Fin 21 := ![0, 0, 0, 0, 1, 6, 7, 7, 8, 9, 10, 10]

-- jc=10 mc=8
/-- The occupied node codes of the `GA` lasso (the case `jc = 10`, `mc = 8`), indexed by state `i : Fin 12` and robot `r : Fin 4`. At state `i`, `orbGA i r` is the `Fin 16` code (`mask`/`nd` coding: bit `0` is `a`, bit `1` is `b`, bit `2` is `e`, bit `3` is `g`) of the node occupied by robot `r`. There are no hypotheses: it is an explicit table, checked together with `nxGA`, `acGA`, `clsGA` and `pmGA` by `tabGA`. -/
def orbGA : Fin 12 → Fin 4 → Fin 16 :=
  ![![0, 1, 2, 0],
    ![4, 1, 2, 0],
    ![4, 9, 2, 0],
    ![4, 9, 10, 0],
    ![4, 9, 10, 8],
    ![0, 9, 10, 8],
    ![0, 13, 10, 8],
    ![0, 13, 14, 8],
    ![0, 13, 14, 12],
    ![4, 13, 14, 12],
    ![4, 9, 14, 12],
    ![4, 9, 10, 12]]
def nxGA : Fin 12 → Fin 12 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 4]
def acGA : Fin 12 → Fin 4 := ![0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
def clsGA : Fin 12 → Fin 5 := ![0, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3]
def pmGA : Fin 12 → Fin 21 := ![0, 0, 0, 11, 12, 13, 13, 14, 15, 16, 16, 17]

-- jc=10 mc=1
def orbGG : Fin 9 → Fin 4 → Fin 16 :=
  ![![0, 1, 2, 0],
    ![4, 1, 2, 0],
    ![4, 9, 2, 0],
    ![4, 9, 10, 0],
    ![4, 9, 10, 8],
    ![12, 9, 10, 8],
    ![12, 1, 10, 8],
    ![12, 1, 2, 8],
    ![12, 1, 2, 0]]
def nxGG : Fin 9 → Fin 9 := ![1, 2, 3, 4, 5, 6, 7, 8, 1]
def acGG : Fin 9 → Fin 4 := ![0, 1, 2, 3, 0, 1, 2, 3, 0]
def clsGG : Fin 9 → Fin 5 := ![0, 1, 2, 3, 4, 1, 2, 3, 4]
def pmGG : Fin 9 → Fin 21 := ![0, 0, 0, 11, 12, 18, 18, 19, 20]

theorem hat_ok : ∀ q n i, mask (mapT q n) (piT q i) = xor (mask (shT q) (piT q i)) (mask n i) := by
  decide

theorem piT_surj : ∀ q j, ∃ i, piT q i = j := by decide

theorem mask_inj : ∀ i j : Fin 16, mask i = mask j → i = j := by decide

/-! ## 4. Lassos -/

/-- The canonical configurations (codes): `0` the path `x, y, z`, `1` the claw `y; x, z, y + e`,
`2` and `4` S1 `y, y + b, y + e, y + a + g`, `3` S2 `y, y + e, y + a + g, y + a + b`. -/
def ccC : Fin 5 → Fin 4 → Fin 16 :=
  ![![1, 0, 2, 2], ![1, 0, 2, 4], ![0, 2, 4, 9], ![0, 4, 9, 3], ![0, 2, 4, 9]]
/-- The canonical active node: path from `y`, claw from `x`, S1 from `y + b`, S2 from `y`,
S1 from `y + a + g`. -/
def cvC : Fin 5 → Fin 16 := ![0, 1, 2, 0, 9]
/-- The canonical destinations (`jc` the code of `y + b + j`, `mc` the code of `y + a + g + m`):
`hC`, `hK`, `hN`, `hY`, `hF`. -/
def cdC (jc mc : Fin 16) : Fin 5 → Fin 16 := ![4, 9, jc, 1, mc]

/-- The table conditions of a lasso at the state `i`. -/
abbrev TabOk {k N : ℕ} (orb : Fin N → Fin k → Fin 16) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 5) (jc mc : Fin 16) (pm : Fin N → Fin 21) (i : Fin N) : Prop :=
  (∀ n, (∃ r, orb i r = n) ↔ (∃ r, mapT (pm i) (ccC (cls i) r) = n)) ∧
    orb i (ac i) = mapT (pm i) (cvC (cls i)) ∧
    Function.update (orb i) (ac i) (mapT (pm i) (cdC jc mc (cls i))) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered.** -/
theorem lasso_never (u : HRule) {d k N : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : Wd d)
    {a b e g : Fin d}
    (G : ∀ q n, gS (frm a b e g q) y (nd y a b e g (shT q)) (nd y a b e g n) =
      nd y a b e g (mapT q n))
    (hnd : Function.Injective (nd y a b e g)) (jc mc : Fin 16)
    (hrule : ∀ j, hdest (nd y a b e g (cvC j)) 1 (u.move d (hview .none
      (fun r => nd y a b e g (ccC j r)) (nd y a b e g (cvC j)) 1)) = nd y a b e g (cdC jc mc j))
    (orb : Fin N → Fin k → Fin 16) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 5) (pm : Fin N → Fin 21) (i0 : Fin N) (hac0 : (ac i0).val = 0)
    (htab : ∀ i, TabOk orb nx ac cls jc mc pm i) :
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
        gS (frm a b e g (pm i)) y (nd y a b e g (shT (pm i))) (nd y a b e g (cvC (cls i))) := by
      rw [h2, G]
    have hocc : ∀ w, (∃ r, nd y a b e g (orb i r) = w) ↔
        (∃ r, gS (frm a b e g (pm i)) y (nd y a b e g (shT (pm i)))
          (nd y a b e g (ccC (cls i) r)) = w) := by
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
    rw [hp, view_g (frm a b e g (pm i)) y _ (fun r => nd y a b e g (ccC (cls i) r)) _ _ hocc,
      hdest_g, hrule (cls i), G, ← h3]
    funext r
    by_cases hr : r = ac i
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  · obtain ⟨r, hr⟩ := (htab (idxL nx i0 t)).2.2.2.2
    exact hr (hnd (hg r _))

/-! ## 5. The tables (one lasso for each `j, m ∈ {a, g}`) -/

set_option maxRecDepth 20000 in
theorem tabAA : ∀ i, TabOk orbAA nxAA acAA clsAA 3 8 pmAA i := by decide

set_option maxRecDepth 20000 in
theorem tabAG : ∀ i, TabOk orbAG nxAG acAG clsAG 3 1 pmAG i := by decide

set_option maxRecDepth 20000 in
theorem tabGA : ∀ i, TabOk orbGA nxGA acGA clsGA 10 8 pmGA i := by decide

set_option maxRecDepth 20000 in
theorem tabGG : ∀ i, TabOk orbGG nxGG acGG clsGG 10 1 pmGG i := by decide

/-! ## 6. The main case -/

set_option linter.unusedVariables false in
/-- The far leaf of `S1`: the far leaf moves back next to y. -/
theorem path3_bad_clawOut_qStay_rOnto_nToward_yA_fIn (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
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
    (j : Fin d) (hj : j = a ∨ j = g)
    (hN : u.move d (hview .none ![y, flipR y b, flipR y e, flipR (flipR y a) g] (flipR y b) 1) = some j)
    (hY : u.move d (hview .none ![y, flipR y e, flipR (flipR y a) g, flipR (flipR y b) a] y 1) = some a)
    (m : Fin d) (hm : m = a ∨ m = g)
    (hF : u.move d (hview .none ![y, flipR y b, flipR y e, flipR (flipR y a) g] (flipR (flipR y a) g) 1) = some m) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hD : Function.Injective (Dv a b e g) := by
    intro i i' hii
    fin_cases i <;> fin_cases i' <;> simp_all [Dv, eq_comm]
  have hnd : Function.Injective (nd y a b e g) := fun i i' hii =>
    mask_inj i i' (W_inj y hD hii)
  have hfr : ∀ q i, frm a b e g q (Dv a b e g i) = Dv a b e g (piT q i) := by
    intro q i
    fin_cases q <;> fin_cases i <;>
      simp [frm, Dv, piT, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hea, heb, hga, hgb,
        hge, Ne.symm hab, Ne.symm hea, Ne.symm heb, Ne.symm hga, Ne.symm hgb, Ne.symm hge]
  have G : ∀ q n, gS (frm a b e g q) y (nd y a b e g (shT q)) (nd y a b e g n) =
      nd y a b e g (mapT q n) := fun q n =>
    gS_W _ y hD (piT q) (hfr q) (piT_surj q) _ _ _ (hat_ok q n)
  have n0 : nd y a b e g 0 = y := by
    show W y _ (mask 0) = y
    rw [show mask 0 = fun _ => false by decide, W_zero]
  have n1 : nd y a b e g 1 = flipR y a := by
    show W y _ (mask 1) = _
    rw [show mask 1 = Function.update (fun _ => false) 0 true by decide,
      W_upd y hD _ _ rfl, W_zero]
    rfl
  have n2 : nd y a b e g 2 = flipR y b := by
    show W y _ (mask 2) = _
    rw [show mask 2 = Function.update (fun _ => false) 1 true by decide,
      W_upd y hD _ _ rfl, W_zero]
    rfl
  have n4 : nd y a b e g 4 = flipR y e := by
    show W y _ (mask 4) = _
    rw [show mask 4 = Function.update (fun _ => false) 2 true by decide,
      W_upd y hD _ _ rfl, W_zero]
    rfl
  have n8 : nd y a b e g 8 = flipR y g := by
    show W y _ (mask 8) = _
    rw [show mask 8 = Function.update (fun _ => false) 3 true by decide,
      W_upd y hD _ _ rfl, W_zero]
    rfl
  have n9 : nd y a b e g 9 = flipR (flipR y a) g := by
    show W y _ (mask 9) = _
    rw [show mask 9 = Function.update (mask 1) 3 true by decide, W_upd y hD _ _ (by decide)]
    exact congrArg (fun v => flipR v g) n1
  have n3 : nd y a b e g 3 = flipR (flipR y b) a := by
    show W y _ (mask 3) = _
    rw [show mask 3 = Function.update (mask 2) 0 true by decide, W_upd y hD _ _ (by decide)]
    exact congrArg (fun v => flipR v a) n2
  have n10 : nd y a b e g 10 = flipR (flipR y b) g := by
    show W y _ (mask 10) = _
    rw [show mask 10 = Function.update (mask 2) 3 true by decide, W_upd y hD _ _ (by decide)]
    exact congrArg (fun v => flipR v g) n2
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
    · exact n4
  have hS : ∀ c : Fin 5, c = 2 ∨ c = 4 → (fun r => nd y a b e g (ccC c r)) =
      ![y, flipR y b, flipR y e, flipR (flipR y a) g] := by
    intro c hc
    rcases hc with rfl | rfl <;>
    · funext r; fin_cases r
      · exact n0
      · exact n2
      · exact n4
      · exact n9
  have hS2 : (fun r => nd y a b e g (ccC 3 r)) =
      ![y, flipR y e, flipR (flipR y a) g, flipR (flipR y b) a] := by
    funext r; fin_cases r
    · exact n0
    · exact n4
    · exact n9
    · exact n3
  have hrule : ∀ jc mc : Fin 16, flipR (flipR y b) j = nd y a b e g jc →
      flipR (flipR (flipR y a) g) m = nd y a b e g mc → ∀ c, hdest (nd y a b e g (cvC c)) 1
      (u.move d (hview .none (fun r => nd y a b e g (ccC c r)) (nd y a b e g (cvC c)) 1)) =
      nd y a b e g (cdC jc mc c) := by
    intro jc mc hjc hmc c
    fin_cases c
    · show hdest (nd y a b e g 0) 1 (u.move d (hview .none (fun r => nd y a b e g (ccC 0 r))
        (nd y a b e g 0) 1)) = nd y a b e g 4
      rw [view_occ _ _ _ _ hP, n0, hC, hdest_one, n4]
    · show hdest (nd y a b e g 1) 1 (u.move d (hview .none (fun r => nd y a b e g (ccC 1 r))
        (nd y a b e g 1) 1)) = nd y a b e g 9
      rw [hcl, n1, hK, hdest_one, n9]
    · show hdest (nd y a b e g 2) 1 (u.move d (hview .none (fun r => nd y a b e g (ccC 2 r))
        (nd y a b e g 2) 1)) = nd y a b e g jc
      rw [hS 2 (by decide), n2, hN, hdest_one, hjc]
    · show hdest (nd y a b e g 0) 1 (u.move d (hview .none (fun r => nd y a b e g (ccC 3 r))
        (nd y a b e g 0) 1)) = nd y a b e g 1
      rw [hS2, n0, hY, hdest_one, n1]
    · show hdest (nd y a b e g 9) 1 (u.move d (hview .none (fun r => nd y a b e g (ccC 4 r))
        (nd y a b e g 9) 1)) = nd y a b e g mc
      rw [hS 4 (by decide), n9, hF, hdest_one, hmc]
  have hma : flipR (flipR (flipR y a) g) a = flipR y g := by
    funext l
    simp only [flipR]
    by_cases h1 : l = a
    · subst h1; simp [Ne.symm hga]
    · simp [h1]
  have hmg : flipR (flipR (flipR y a) g) g = flipR y a := flipR_flipR _ _
  refine ⟨4, by norm_num, fun r => nd y a b e g (orbAA 0 r), fun i => ?_, ⟨1, n1⟩, ⟨0, n0⟩,
    ⟨2, n2⟩, ?_⟩
  · fin_cases i
    · exact Or.inr (Or.inl n0)
    · exact Or.inl n1
    · exact Or.inr (Or.inr n2)
    · exact Or.inr (Or.inl n0)
  · rcases hj with rfl | rfl <;> rcases hm with rfl | rfl
    · exact lasso_never u hd (by norm_num) y G hnd 3 8
        (hrule 3 8 n3.symm (by rw [hma, n8])) orbAA nxAA acAA clsAA pmAA 0 rfl tabAA
    · exact lasso_never u hd (by norm_num) y G hnd 3 1
        (hrule 3 1 n3.symm (by rw [hmg, n1])) orbAG nxAG acAG clsAG pmAG 0 rfl tabAG
    · exact lasso_never u hd (by norm_num) y G hnd 10 8
        (hrule 10 8 n10.symm (by rw [hma, n8])) orbGA nxGA acGA clsGA pmGA 0 rfl tabGA
    · exact lasso_never u hd (by norm_num) y G hnd 10 1
        (hrule 10 1 n10.symm (by rw [hmg, n1])) orbGG nxGG acGG clsGG pmGG 0 rfl tabGG

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutQStayROntoNTowardYAFIn
