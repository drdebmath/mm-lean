module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SigDir
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.NdTwo

@[expose] public section

/-!
# Shared declarations of the claw-out hypercube cases `XBack` and `XStay`

Declarations that `HypercubeUPath3ClawOutQLeafRLeafWStayXBack` and `...XStay` had in common:
the execution builder `mkExec`, the automorphisms `gA`, the code cube (`nd`, `act`, `sig`), the
lasso criterion `lasso_never` and the node lemmas `nd_Y`, `nd_A`, ….

| Source | Lean name | Status |
| --- | --- | --- |
| shared lasso criterion, [Cicerone2025Gathering] Corollary 1 p.8 | `lasso_never` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutShared

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok hviewN not_solves_of)
/-- The execution with the positions `pos` and the frames `F` under the schedule `schedId`. Two
things are required: `pos` starts at `st` (`h0`), and in every round only the active robot moves,
to the destination of the rule's answer on its view in its frame (`hstep`). -/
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

/-- A robot at `p` that answers `j` in the frame `π` moves along the coordinate `π j`. -/
theorem hdest_some {d : ℕ} (p : Wd d) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := by
  funext l
  simp [hdest, hframe, unitW, flipR, Equiv.symm_apply_eq]

/-! ## Automorphisms `v ↦ t ⊕ σ (y ⊕ v)` -/

/-- The automorphism `v ↦ t ⊕ σ (y ⊕ v)` of `Q_d` (it sends `y` to `t`). -/
def gA {d : ℕ} (σ : Equiv.Perm (Fin d)) (y t v : Wd d) : Wd d :=
  fun l => xor (t l) (xor (y (σ.symm l)) (v (σ.symm l)))

/-- The automorphism `gA σ y t` is injective. -/
theorem gA_inj {d : ℕ} (σ : Equiv.Perm (Fin d)) (y t : Wd d) {v w : Wd d}
    (h : gA σ y t v = gA σ y t w) : v = w := by
  funext m
  have := congrFun h (σ m)
  simpa [gA] using this

/-- Frames follow the automorphism: at the image of `p`, the word `z` in the frame `σ * π` is the
image of the node that `z` is at `p` in the frame `π`. -/
theorem hframe_gA {d : ℕ} (σ π : Equiv.Perm (Fin d)) (y t p z : Wd d) :
    hframe (gA σ y t p) (σ * π) z = gA σ y t (hframe p π z) := by
  funext l
  simp [hframe, gA, Equiv.Perm.mul_def]

/-- Views are invariant under the automorphism. If the occupied nodes of `c'` are the images of
those of `c` (`h`), then the view of `c'` from the image of `p` in the frame `σ * π` is the view of
`c` from `p` in the frame `π`. The teams may have different sizes. -/
theorem view_gA {d k k' : ℕ} (σ π : Equiv.Perm (Fin d)) (y t : Wd d) (c : Fin k → Wd d)
    (c' : Fin k' → Wd d) (p : Wd d)
    (h : ∀ w, (∃ r, c' r = w) ↔ (∃ r, gA σ y t (c r) = w)) :
    hview .none c' (gA σ y t p) (σ * π) = hview .none c p π := by
  funext z
  rw [hviewN, hviewN, hframe_gA]
  refine if_congr ?_ rfl rfl
  rw [h]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, gA_inj σ y t hr⟩, fun ⟨r, hr⟩ => ⟨r, by rw [hr]⟩⟩

/-- Destinations follow the automorphism: the same answer `m`, read at the image of `p` in the
frame `σ * π`, leads to the image of the destination from `p` in the frame `π`. Staying (`none`) is
included. -/
theorem hdest_gA {d : ℕ} (σ π : Equiv.Perm (Fin d)) (y t p : Wd d) (m : Option (Fin d)) :
    hdest (gA σ y t p) (σ * π) m = gA σ y t (hdest p π m) := by
  cases m with
  | none => rfl
  | some j => exact hframe_gA σ π y t p (unitW j)

/-- The automorphism sends the edge along `j` at `v` to the edge along `σ j` at the image of `v`. -/
theorem gA_flipR {d : ℕ} (σ : Equiv.Perm (Fin d)) (y t v : Wd d) (j : Fin d) :
    gA σ y t (flipR v j) = flipR (gA σ y t v) (σ j) := by
  funext l
  simp [gA, flipR, Equiv.symm_apply_eq]

/-- For `t = y` the automorphism fixes `y`. -/
theorem gA_self {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) : gA σ y y y = y := by
  funext l; simp [gA]

/-! ## Codes: the subcube spanned by four directions -/

/-- Codes of the nodes of the subcube along `a, b, e, g`. -/
abbrev Cd := Fin 4 → Bool

/-- The four directions `a, b, e, g` of the subcube, in the bit order of the codes. -/
def dir4 {d : ℕ} (a b e g : Fin d) : Fin 4 → Fin d := ![a, b, e, g]

/-- The node of the code `c`. -/
def nd {d : ℕ} (y : Wd d) (D : Fin 4 → Fin d) (c : Cd) : Wd d :=
  fun l => xor (y l) (decide (∃ i, D i = l ∧ c i = true))

/-- The automorphism `s ⊕ τ` of the code cube. -/
def act (s : Cd) (τ : Equiv.Perm (Fin 4)) (c : Cd) : Cd := fun i => xor (s i) (c (τ.symm i))

open Classical in
/-- The permutation of the `d` coordinates that permutes the four directions `D` as `τ` does and
fixes all other coordinates. -/
noncomputable def sig {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (τ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin d) :=
  τ.extendDomain (Equiv.ofInjective _ hinj)

/-- `sig` sends the direction `D i` to `D (τ i)`. -/
theorem sig_dir {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (τ : Equiv.Perm (Fin 4)) (i : Fin 4) : sig hinj τ (D i) = D (τ i) :=
  SigDir.sig_dir_aux hinj τ i

/-- The inverse of `sig` sends the direction `D i` to `D (τ.symm i)`. -/
theorem sig_symm_dir {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (τ : Equiv.Perm (Fin 4)) (i : Fin 4) : (sig hinj τ).symm (D i) = D (τ.symm i) := by
  rw [Equiv.symm_apply_eq, sig_dir, Equiv.apply_symm_apply]

/-- The inverse of `sig` fixes every coordinate `l` that is not one of the four directions
(`hl`). -/
theorem sig_symm_out {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (τ : Equiv.Perm (Fin 4)) (l : Fin d) (hl : ¬ ∃ i, D i = l) : (sig hinj τ).symm l = l := by
  rw [Equiv.symm_apply_eq]
  symm
  classical
  exact Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.ofInjective _ hinj)
    (by simpa [Set.mem_range] using hl)

/-- For injective directions, the node of the code `c` differs from the base node in the
coordinate `D j` exactly when the bit `j` of `c` is set. -/
theorem bitD {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D) (c : Cd) (j : Fin 4) :
    decide (∃ i, D i = D j ∧ c i = true) = c j := by
  cases h : c j
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro i hi; rw [hinj hi, h]; simp
  · simp only [decide_eq_true_eq]; exact ⟨j, rfl, h⟩

/-- On nodes given by codes, the automorphism with the coordinate permutation `sig hinj τ` that
sends `y` to the node of `s` acts as `act s τ` on the codes. So the run can be checked on codes.
The proof compares the two words on the four directions and off them. -/
theorem g_nd {d : ℕ} (y : Wd d) {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (s : Cd) (τ : Equiv.Perm (Fin 4)) (c : Cd) :
    gA (sig hinj τ) y (nd y D s) (nd y D c) = nd y D (act s τ c) :=
  GNd.g_nd_of_dir y hinj (sig hinj τ) τ (sig_symm_dir hinj τ) (sig_symm_out hinj τ) s c

/-- Different codes give different nodes when the four directions are distinct. Used in
`lasso_never`: robots with different codes are not at the same node. -/
theorem nd_inj {d : ℕ} (y : Wd d) {D : Fin 4 → Fin d} (hinj : Function.Injective D) :
    Function.Injective (nd y D) := by
  intro c c' h
  funext j
  have := congrFun h (D j)
  simp only [nd, bitD hinj] at this
  simpa using this

/-! ## Lassos -/

/-- The table check for the index `i` of a periodic run given by codes. `orb i` is the
configuration, `ac i` the active robot, `nx i` the next index, `cls i` the class of the situation,
and the code automorphism `act (tr i) (pl (pm i))` carries the class to it. In order:
* the occupied codes are the images of the codes `cc` of the class;
* the active robot is at the image of the node `cv` of the class;
* moving it to the image of the destination `cd` of the class gives the configuration `orb (nx i)`;
* the next active robot is the next one in the order modulo `k`;
* some robot is not at the node of the active robot, so the configuration is not gathered. -/
abbrev TabOk {k N C M P : ℕ} (pl : Fin P → Equiv.Perm (Fin 4)) (cc : Fin C → Fin M → Cd)
    (cv cd : Fin C → Cd)
    (orb : Fin N → Fin k → Cd) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin C) (pm : Fin N → Fin P) (tr : Fin N → Cd) (i : Fin N) : Prop :=
  (∀ n, (∃ r, orb i r = n) ↔ (∃ r, act (tr i) (pl (pm i)) (cc (cls i) r) = n)) ∧
    orb i (ac i) = act (tr i) (pl (pm i)) (cv (cls i)) ∧
    Function.update (orb i) (ac i) (act (tr i) (pl (pm i)) (cd (cls i))) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The index of the run after `t` rounds, starting from the index `i0`. -/
def idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (idxL nx i0 t)

/-- **A checked table gives a run that never gathers.** Suppose that in every class `j` the rule
moves the robot at `cv j`, with the frame `bf j`, to `cd j` (`hrule`), that the table passes
`TabOk` at every index (`htab`), and that robot `0` is active at the first index `i0` (`hac0`).
Then the rule does not solve the instance that starts in the configuration of `i0`.

Proof: in round `t` every robot gets the base frame of the current class, composed with the
automorphism of the current index. By `view_gA` the active robot sees what it sees in the class,
and by `hdest_gA` it moves to the image of the class destination. `not_solves_of` ends the proof. -/
theorem lasso_never (u : HRule) {d k N C M P : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : Wd d)
    {D : Fin 4 → Fin d} (hinj : Function.Injective D) (pl : Fin P → Equiv.Perm (Fin 4))
    (cc : Fin C → Fin M → Cd) (cv cd : Fin C → Cd) (bf : Fin C → Equiv.Perm (Fin d))
    (hrule : ∀ j, hdest (nd y D (cv j)) (bf j) (u.move d (hview .none
      (fun r => nd y D (cc j r)) (nd y D (cv j)) (bf j))) = nd y D (cd j))
    (orb : Fin N → Fin k → Cd) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin C) (pm : Fin N → Fin P) (tr : Fin N → Cd) (i0 : Fin N)
    (hac0 : (ac i0).val = 0)
    (htab : ∀ i, TabOk pl cc cv cd orb nx ac cls pm tr i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => nd y D (orb i0 r)⟩ := by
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
  refine not_solves_of (mkExec hd hk _ u (fun t r => nd y D (orb (idxL nx i0 t) r))
    (fun t _ => sig hinj (pl (pm (idxL nx i0 t))) * bf (cls (idxL nx i0 t))) rfl
    (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    obtain ⟨h1, h2, h3, -, -⟩ := htab (idxL nx i0 t)
    set i := idxL nx i0 t with hi
    show (fun r => nd y D (orb (nx i) r)) = _
    set τ := pl (pm i)
    set cl := cls i
    have hp : nd y D (orb i (ac i)) = gA (sig hinj τ) y (nd y D (tr i)) (nd y D (cv cl)) := by
      rw [h2, g_nd]
    have hocc : ∀ w, (∃ r, nd y D (orb i r) = w) ↔
        (∃ r, gA (sig hinj τ) y (nd y D (tr i)) (nd y D (cc cl r)) = w) := by
      intro w
      simp only [g_nd]
      constructor
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := (h1 (orb i r)).mp ⟨r, rfl⟩
        exact ⟨r', by rw [hr']⟩
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := (h1 _).mpr ⟨r, rfl⟩
        exact ⟨r', by rw [hr']⟩
    show _ = Function.update (fun r => nd y D (orb i r)) (ac i)
      (hdest (nd y D (orb i (ac i))) (sig hinj τ * bf cl)
        (u.move d (hview .none (fun r => nd y D (orb i r)) (nd y D (orb i (ac i)))
          (sig hinj τ * bf cl))))
    rw [hp, view_gA (sig hinj τ) (bf cl) y _ (fun r => nd y D (cc cl r)) _ _ hocc, hdest_gA,
      hrule cl, g_nd, ← h3]
    funext r
    by_cases hr : r = ac i
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  · obtain ⟨r, hr⟩ := (htab (idxL nx i0 t)).2.2.2.2
    exact hr (nd_inj y hinj (hg r _))

/-- Flips of two coordinates commute. -/
theorem flipR_comm {d : ℕ} (y : Wd d) (i j : Fin d) : flipR (flipR y i) j = flipR (flipR y j) i := by
  funext l; simp only [flipR]; cases y l <;> cases decide (l = i) <;> cases decide (l = j) <;> rfl

/-- Codes: bit order `a, b, e, g`. -/
def cY : Cd := ![false, false, false, false]
/-- The code of `y+a`. -/
def cA : Cd := ![true, false, false, false]
/-- The code of `y+b`. -/
def cB : Cd := ![false, true, false, false]
/-- The code of `y+e`. -/
def cE : Cd := ![false, false, true, false]
/-- The code of `y+a+g`. -/
def cAG : Cd := ![true, false, false, true]
/-- The node of the code `cY` is `y`. -/
theorem nd_Y {d : ℕ} (y : Wd d) {a b e g : Fin d} : nd y (dir4 a b e g) cY = y := by
  funext l; simp [nd, cY, Fin.exists_fin_succ]

/-- The node of a code whose only set bit is `i` (`hc`) is the neighbour of `y` along the
direction `i`. -/
theorem nd_one {d : ℕ} (y : Wd d) {a b e g : Fin d} (c : Cd) (i : Fin 4) (hc : ∀ j, c j = decide (j = i)) :
    nd y (dir4 a b e g) c = flipR y (dir4 a b e g i) := by
  funext l
  simp only [nd, flipR]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j, rfl, hj⟩
    rw [hc] at hj
    rw [of_decide_eq_true hj]
  · rintro rfl
    exact ⟨i, rfl, by rw [hc]; simp⟩

/-- The node of the code `cA` is `y+a`. -/
theorem nd_A {d : ℕ} (y : Wd d) {a b e g : Fin d} : nd y (dir4 a b e g) cA = flipR y a :=
  nd_one y cA 0 (by decide)

/-- The node of the code `cB` is `y+b`. -/
theorem nd_B {d : ℕ} (y : Wd d) {a b e g : Fin d} : nd y (dir4 a b e g) cB = flipR y b :=
  nd_one y cB 1 (by decide)

/-- The node of the code `cE` is `y+e`. -/
theorem nd_E {d : ℕ} (y : Wd d) {a b e g : Fin d} : nd y (dir4 a b e g) cE = flipR y e :=
  nd_one y cE 2 (by decide)

/-- The node of a code whose set bits are exactly `i` and `j` (`hc`), for two different directions
(`hij`), is `y` with both directions flipped. If the directions were equal, the two flips would
cancel. -/
theorem nd_two {d : ℕ} (y : Wd d) {a b e g : Fin d} (c : Cd) (i j : Fin 4) (hij : dir4 a b e g i ≠ dir4 a b e g j)
    (hc : ∀ m, c m = (decide (m = i) || decide (m = j))) :
    nd y (dir4 a b e g) c = flipR (flipR y (dir4 a b e g i)) (dir4 a b e g j) :=
  NdTwo.nd_two_aux y (dir4 a b e g) c i j hij hc

/-- The node of the code `cAG` is `y+a+g`, for `g ≠ a`. -/
theorem nd_AG {d : ℕ} (y : Wd d) {a b e g : Fin d} (hga : g ≠ a) : nd y (dir4 a b e g) cAG = flipR (flipR y a) g :=
  nd_two y cAG 0 3 (Ne.symm hga) (by decide)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutShared
