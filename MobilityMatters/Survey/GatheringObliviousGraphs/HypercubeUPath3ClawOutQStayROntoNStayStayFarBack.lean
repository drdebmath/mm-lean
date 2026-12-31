module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GtInj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GtFlipr

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, claw leaf out, claw centre stays, the robot at `y` moves onto a near leaf; the near leaf stays; The far robot removes one of its two directions a/g.

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1586 (`path3_bad_clawOut_qStay_rOnto`, `HypercubeUPath3ClawOutQStayROnto.lean`).
Path `x = flipR y a`, `y`, `z = flipR y b`; the endpoint stays (`hE`), the centre moves along
`e ∉ {a, b}` (`hC`), a lone star leaf leaves the cube along `f` (`hL`), a claw leaf leaves the
cube along `g ∉ {a, b, e}` (`hK`), the claw centre stays (`hQ`), the robot at `y` in
`S1 = y, y+b, y+e, y+a+g` moves along `h ∈ {b, e}` onto an occupied near leaf (`hR`).  `hN` is the rule's answer for the near leaf `z = y+b`
of `S1` (robot at `z`, frame `1`): the near leaf `z` stays.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawOut_qStay_rOnto_nStay_stay_far_back` | PROVED |

**Proof.**  Only `hC`, `hL`, `hW` and `hV` are used.  Three robots on `y, x, z` (in this
order).  The centre moves along `e` (`hC`), which leaves the lone star `S = y+a, y+b, y+e`
around the empty `y`.  From then on the run alternates between `S` and the shape
`S0 = y+b, y+e, y+a+g` of `hW`, `hV` (two leaves of the star and a node at distance `3`
from both): a leaf of `S` leaves along `f` (`hL`), giving `S0` with `g` renamed to `f`; the
two near robots stay (`hW`, through the automorphism swapping `f, g`, and `b, e` or the other
leaves); the far robot moves back onto its leaf (`hV`: whichever of its two directions `a`, `g`
it removes, a frame exchanging them sends it back).  Every leaf in turn makes the trip, and
the run returns to the star after `12` rounds; three nodes stay occupied throughout.  Views are
transported by the automorphisms `v ↦ y ⊕ σ (y ⊕ v)` (`gT`, `view_g'`, `hdest_g'`); the lasso
is checked by `decide` on tables (`lasso_never`, `TabOk`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutQStayROntoNStayStayFarBack

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd actId schedId schedId_ok hviewN hdest_one view_occ not_solves_of flipR_flipR dir3 sig sig_dir)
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

/-! ## 2. Automorphisms fixing `y`, and how views and moves follow them -/

/-- The automorphism `v ↦ y ⊕ σ (y ⊕ v)` of `Q_d` (it fixes `y`). -/
def gT {d : ℕ} (σ : Equiv.Perm (Fin d)) (y v : Wd d) : Wd d :=
  fun l => xor (y l) (xor (y (σ.symm l)) (v (σ.symm l)))

/-- The automorphism `gT σ y` fixes `y`. -/
theorem gT_self {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) : gT σ y y = y := by
  funext l; simp [gT]

/-- `gT σ y` sends the neighbour of `v` along `j` to the neighbour of its image along `σ j`. -/
theorem gT_flipR {d : ℕ} (σ : Equiv.Perm (Fin d)) (y v : Wd d) (j : Fin d) :
    gT σ y (flipR v j) = flipR (gT σ y v) (σ j) :=
  GtFlipr.gt_flipR_aux σ y v j

/-- `gT σ y` sends the neighbour `y + j` of `y` to `y + σ j`. -/
theorem gT_flip {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) (j : Fin d) :
    gT σ y (flipR y j) = flipR y (σ j) := by
  rw [gT_flipR, gT_self]

/-- `gT σ y` is injective. -/
theorem gT_inj {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) {v w : Wd d}
    (h : gT σ y v = gT σ y w) : v = w := by
  exact GtInj.gt_inj_aux σ y v w h

/-- **Frames follow the automorphism**: the frame of `gT σ y p` with the permutation `σ * π`
is the image under `gT σ y` of the frame of `p` with `π`. -/
theorem hframe_g' {d : ℕ} (σ π : Equiv.Perm (Fin d)) (y p z : Wd d) :
    hframe (gT σ y p) (σ * π) z = gT σ y (hframe p π z) := by
  funext l
  simp [hframe, gT, Equiv.Perm.mul_def]

/-- **Views follow the automorphism**: a robot at `g p` in the frame `σ * π` sees, in the image
configuration, what a robot at `p` sees in the frame `π`. -/
theorem view_g' {d k k' : ℕ} (σ π : Equiv.Perm (Fin d)) (y : Wd d) (c : Fin k → Wd d)
    (c' : Fin k' → Wd d) (p : Wd d)
    (h : ∀ w, (∃ r, c' r = w) ↔ (∃ r, gT σ y (c r) = w)) :
    hview .none c' (gT σ y p) (σ * π) = hview .none c p π := by
  funext z
  rw [hviewN, hviewN, hframe_g']
  refine if_congr ?_ rfl rfl
  rw [h]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, gT_inj σ y hr⟩, fun ⟨r, hr⟩ => ⟨r, by rw [hr]⟩⟩

/-- **Moves follow the automorphism**: on the same answer `m`, a robot at `gT σ y p` in the
frame `σ * π` moves to the image of where a robot at `p` moves in the frame `π`. -/
theorem hdest_g' {d : ℕ} (σ π : Equiv.Perm (Fin d)) (y p : Wd d) (m : Option (Fin d)) :
    hdest (gT σ y p) (σ * π) m = gT σ y (hdest p π m) := by
  cases m with
  | none => rfl
  | some j => exact hframe_g' σ π y p (unitW j)

/-- **A rule answer transported by an automorphism**: a robot at `p'` of `c'` in the frame `σ`
moves to the image of where a robot at `p` of `c` moves in the frame `1`. -/
theorem transport (u : HRule) {d k : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d)
    (c : Fin k → Wd d) (c' : Fin k → Wd d) (p p' : Wd d)
    (himg : ∀ r, gT σ y (c r) = c' r) (hp : gT σ y p = p') :
    hdest p' σ (u.move d (hview .none c' p' σ)) =
      gT σ y (hdest p 1 (u.move d (hview .none c p 1))) := by
  subst hp
  have hocc : ∀ w, (∃ r, c' r = w) ↔ (∃ r, gT σ y (c r) = w) := by
    intro w
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨r, himg r⟩
    · rintro ⟨r, rfl⟩; exact ⟨r, (himg r).symm⟩
  have hv := view_g' σ 1 y c c' p hocc
  have hd := hdest_g' σ 1 y p
  rw [mul_one] at hv hd
  rw [hv, hd]

/-- Flips of two coordinates commute. -/
theorem flipR_comm {d : ℕ} (y : Wd d) (i j : Fin d) :
    flipR (flipR y i) j = flipR (flipR y j) i := by
  funext l
  simp only [flipR]
  cases y l <;> cases decide (l = i) <;> cases decide (l = j) <;> rfl

/-! ## 3. The star of `y` along `a, b, e`, its leaves pushed along `f`, and the frames -/

/-- The nodes `y, y + a, y + b, y + e, y + a + f, y + b + f, y + e + f` (codes `0, …, 6`). -/
def nd {d : ℕ} (y : Wd d) (a b e f : Fin d) : Fin 7 → Wd d :=
  ![y, flipR y a, flipR y b, flipR y e, flipR (flipR y a) f, flipR (flipR y b) f,
    flipR (flipR y e) f]

/-- `sig hinj τ` fixes every direction outside `a, b, e`. -/
theorem sig_out {d : ℕ} {a b e : Fin d} (hinj : Function.Injective (dir3 a b e))
    (τ : Equiv.Perm (Fin 3)) {f : Fin d} (hf : f ∉ Set.range (dir3 a b e)) :
    sig hinj τ f = f :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ hf

/-- The leaf codes `1, 2, 3`. -/
def up1 (i : Fin 3) : Fin 7 := ⟨i.val + 1, by have := i.isLt; omega⟩
/-- The pushed-leaf codes `4, 5, 6`. -/
def up4 (i : Fin 3) : Fin 7 := ⟨i.val + 4, by have := i.isLt; omega⟩

/-- The action of `τ` on the codes, fixing `0`. -/
def hat (τ : Equiv.Perm (Fin 3)) : Fin 7 → Fin 7 :=
  ![0, up1 (τ 0), up1 (τ 1), up1 (τ 2), up4 (τ 0), up4 (τ 1), up4 (τ 2)]

/-- **The seven nodes are permuted by the frames `sig τ`**: `gT (sig hinj τ) y` acts on
the nodes `nd` as `hat τ` acts on their codes (`f ∉ {a, b, e}` is fixed). -/
theorem g_nd {d : ℕ} (y : Wd d) {a b e f : Fin d} (hinj : Function.Injective (dir3 a b e))
    (hf : f ∉ Set.range (dir3 a b e)) (τ : Equiv.Perm (Fin 3)) (n : Fin 7) :
    gT (sig hinj τ) y (nd y a b e f n) = nd y a b e f (hat τ n) := by
  have hs1 : ∀ i : Fin 3, nd y a b e f (up1 i) = flipR y (dir3 a b e i) := by
    intro i; fin_cases i <;> rfl
  have hs4 : ∀ i : Fin 3, nd y a b e f (up4 i) = flipR (flipR y (dir3 a b e i)) f := by
    intro i; fin_cases i <;> rfl
  fin_cases n
  · exact gT_self _ y
  · show gT (sig hinj τ) y (flipR y (dir3 a b e 0)) = nd y a b e f (up1 (τ 0))
    rw [gT_flip, sig_dir, hs1]
  · show gT (sig hinj τ) y (flipR y (dir3 a b e 1)) = nd y a b e f (up1 (τ 1))
    rw [gT_flip, sig_dir, hs1]
  · show gT (sig hinj τ) y (flipR y (dir3 a b e 2)) = nd y a b e f (up1 (τ 2))
    rw [gT_flip, sig_dir, hs1]
  · show gT (sig hinj τ) y (flipR (flipR y (dir3 a b e 0)) f) = nd y a b e f (up4 (τ 0))
    rw [gT_flipR, gT_flip, sig_dir, sig_out hinj τ hf, hs4]
  · show gT (sig hinj τ) y (flipR (flipR y (dir3 a b e 1)) f) = nd y a b e f (up4 (τ 1))
    rw [gT_flipR, gT_flip, sig_dir, sig_out hinj τ hf, hs4]
  · show gT (sig hinj τ) y (flipR (flipR y (dir3 a b e 2)) f) = nd y a b e f (up4 (τ 2))
    rw [gT_flipR, gT_flip, sig_dir, sig_out hinj τ hf, hs4]

/-- The six permutations of `0, 1, 2`. -/
def permT : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2]

/-! ## 4. Lassos of runs on these seven nodes -/

/-- The canonical configurations (codes): `0` the path `x, y, z`, `1` the lone star
`y+a, y+b, y+e`, `2` and `3` the shape `y+b, y+e, y+a+f`. -/
def ccC : Fin 4 → Fin 3 → Fin 7 := ![![0, 1, 2], ![1, 2, 3], ![2, 3, 4], ![2, 3, 4]]
/-- The canonical active node: the path centre, the leaf `y+a`, the near node `y+e`, the far
node `y+a+f`. -/
def cvC : Fin 4 → Fin 7 := ![0, 1, 3, 4]
/-- The canonical destination: the centre moves to `y+e`, the leaf to `y+a+f`, the near node
stays, the far node returns to `y+a`. -/
def cdC : Fin 4 → Fin 7 := ![3, 4, 3, 1]

/-- The table conditions of a lasso at the state `i`. -/
abbrev TabOk {k N : ℕ} (orb : Fin N → Fin k → Fin 7) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 4) (pm : Fin N → Fin 6) (i : Fin N) : Prop :=
  (∀ n, (∃ r, orb i r = n) ↔ (∃ r, hat (permT (pm i)) (ccC (cls i) r) = n)) ∧
    orb i (ac i) = hat (permT (pm i)) (cvC (cls i)) ∧
    Function.update (orb i) (ac i) (hat (permT (pm i)) (cdC (cls i))) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered.**  `hrule` gives,
for each canonical configuration, a frame in which the active robot moves as the table says. -/
theorem lasso_never (u : HRule) {d k N : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : Wd d)
    {a b e f : Fin d} (hinj : Function.Injective (dir3 a b e))
    (hf : f ∉ Set.range (dir3 a b e)) (hnd : Function.Injective (nd y a b e f))
    (hrule : ∀ j, ∃ π : Equiv.Perm (Fin d), hdest (nd y a b e f (cvC j)) π (u.move d
      (hview .none (fun r => nd y a b e f (ccC j r)) (nd y a b e f (cvC j)) π)) =
        nd y a b e f (cdC j))
    (orb : Fin N → Fin k → Fin 7) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin 4) (pm : Fin N → Fin 6) (i0 : Fin N) (hac0 : (ac i0).val = 0)
    (htab : ∀ i, TabOk orb nx ac cls pm i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => nd y a b e f (orb i0 r)⟩ := by
  choose π hπ using hrule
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
  refine not_solves_of (mkExec hd hk _ u (fun t r => nd y a b e f (orb (idxL nx i0 t) r))
    (fun t _ => sig hinj (permT (pm (idxL nx i0 t))) * π (cls (idxL nx i0 t))) rfl
    (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    obtain ⟨h1, h2, h3, -, -⟩ := htab (idxL nx i0 t)
    set i := idxL nx i0 t with hi
    show (fun r => nd y a b e f (orb (nx i) r)) = _
    set τ := permT (pm i)
    set cl := cls i
    have hp : nd y a b e f (orb i (ac i)) = gT (sig hinj τ) y (nd y a b e f (cvC cl)) := by
      rw [h2, g_nd y hinj hf]
    have hocc : ∀ w, (∃ r, nd y a b e f (orb i r) = w) ↔
        (∃ r, gT (sig hinj τ) y (nd y a b e f (ccC cl r)) = w) := by
      intro w
      simp only [g_nd y hinj hf]
      constructor
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := (h1 (orb i r)).mp ⟨r, rfl⟩
        exact ⟨r', by rw [hr']⟩
      · rintro ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := (h1 _).mpr ⟨r, rfl⟩
        exact ⟨r', by rw [hr']⟩
    show _ = Function.update (fun r => nd y a b e f (orb i r)) (ac i)
      (hdest (nd y a b e f (orb i (ac i))) (sig hinj τ * π cl)
        (u.move d (hview .none (fun r => nd y a b e f (orb i r)) (nd y a b e f (orb i (ac i)))
          (sig hinj τ * π cl))))
    rw [hp, view_g' (sig hinj τ) (π cl) y (fun r => nd y a b e f (ccC cl r)) _ _ hocc,
      hdest_g', hπ cl, g_nd y hinj hf, ← h3]
    funext r
    by_cases hr : r = ac i
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  · obtain ⟨r, hr⟩ := (htab (idxL nx i0 t)).2.2.2.2
    exact hr (hnd (hg r _))

/-! ## 5. The lasso: each leaf in turn goes out along `f` and comes back (period 12) -/

/-- Robots `0, 1, 2` start on `y, y+a, y+b`. -/
def orbF : Fin 13 → Fin 3 → Fin 7 :=
  ![![0, 1, 2], ![3, 1, 2], ![3, 4, 2], ![3, 4, 2], ![3, 4, 2], ![3, 1, 2], ![3, 1, 5],
    ![3, 1, 5], ![3, 1, 5], ![3, 1, 2], ![6, 1, 2], ![6, 1, 2], ![6, 1, 2]]
/-- The next state of the lasso: `0 → 1 → ⋯ → 12 → 1` (period `12` from state `1`). -/
def nxF : Fin 13 → Fin 13 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 1]
/-- The robot activated in each state: robots `0, 1, 2` in turn (the round robin). -/
def acF : Fin 13 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0]
/-- The canonical configuration of each state (`ccC`): the path, the star, a near robot of
`S0`, or the far robot of `S0`. -/
def clsF : Fin 13 → Fin 4 := ![0, 1, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 3]
/-- The index (in `permT`) of the permutation of `a, b, e` that sends the canonical
configuration of each state to the actual one. -/
def pmF : Fin 13 → Fin 6 := ![0, 0, 1, 0, 0, 2, 2, 3, 2, 5, 5, 4, 5]

/-- The tables `orbF`, `nxF`, `acF`, `clsF`, `pmF` satisfy the lasso conditions `TabOk` in
every state (checked by `decide`). -/
theorem tabF : ∀ i, TabOk orbF nxF acF clsF pmF i := by decide

/-- Which of `a, b, e, f` each node code flips. -/
def mask : Fin 7 → Fin 4 → Bool :=
  ![![false, false, false, false], ![true, false, false, false], ![false, true, false, false],
    ![false, false, true, false], ![true, false, false, true], ![false, true, false, true],
    ![false, false, true, true]]

/-- Different codes flip different sets of directions among `a, b, e, f`. -/
theorem mask_inj : ∀ m n : Fin 7, (∀ j, mask m j = mask n j) → m = n := by decide

/-- The near nodes `y+b`, `y+e` and the far node of the shape `S0` with `g` renamed by `σ`. -/
theorem img_S0 {d : ℕ} (σ : Equiv.Perm (Fin d)) (y : Wd d) (a b e f g : Fin d)
    (hb : σ b = b) (he : σ e = e)
    (hfar : gT σ y (flipR (flipR y a) g) = flipR (flipR y a) f) :
    ∀ r, gT σ y (![flipR y b, flipR y e, flipR (flipR y a) g] r) =
      nd y a b e f (![2, 3, 4] r) := by
  intro r
  fin_cases r
  · show gT σ y (flipR y b) = flipR y b
    rw [gT_flip, hb]
  · show gT σ y (flipR y e) = flipR y e
    rw [gT_flip, he]
  · exact hfar

set_option linter.unusedVariables false in
/-- The near leaf of `S1`: the near leaf stays.  (The statement is fixed; `hA`, `hE`, `hK`, `hQ`,
`hh`, `hR`, `hN` are not needed by this run.) -/
theorem path3_bad_clawOut_qStay_rOnto_nStay_stay_far_back (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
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
    (i : Fin d) (hi : i = a ∨ i = g)
    (hV : u.move d (hview .none ![flipR y b, flipR y e, flipR (flipR y a) g] (flipR (flipR y a) g) 1) = some i) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hinj : Function.Injective (dir3 a b e) := by
    intro m n hmn
    fin_cases m <;> fin_cases n <;> simp [dir3] at hmn ⊢
    all_goals try first | exact hab hmn | exact hab hmn.symm | exact hea hmn
    all_goals first | exact hea hmn.symm | exact heb hmn | exact heb hmn.symm
  have hf : f ∉ Set.range (dir3 a b e) := by
    rintro ⟨m, hm⟩
    fin_cases m <;> simp [dir3] at hm
    all_goals first | exact hfa hm.symm | exact hfb hm.symm | exact hfe hm.symm
  have hnd : Function.Injective (nd y a b e f) := by
    have hat : ∀ n j, nd y a b e f n (![a, b, e, f] j) = xor (y (![a, b, e, f] j)) (mask n j) := by
      intro n j
      fin_cases n <;> fin_cases j <;>
        simp [nd, flipR, mask, hab, hab.symm, hea, hea.symm, heb, heb.symm, hfa, hfa.symm,
          hfb, hfb.symm, hfe, hfe.symm]
    intro m n hmn
    refine mask_inj m n (fun j => ?_)
    have := congrFun hmn (![a, b, e, f] j)
    rw [hat, hat] at this
    cases y (![a, b, e, f] j) <;> simpa using this
  -- the far image under a frame fixing `b, e`
  have hrule : ∀ j, ∃ π : Equiv.Perm (Fin d), hdest (nd y a b e f (cvC j)) π (u.move d
      (hview .none (fun r => nd y a b e f (ccC j r)) (nd y a b e f (cvC j)) π)) =
        nd y a b e f (cdC j) := by
    intro j
    fin_cases j
    · refine ⟨1, ?_⟩
      show hdest y 1 (u.move d (hview .none (fun r => nd y a b e f (ccC 0 r)) y 1)) = flipR y e
      have hocc : ∀ w, (∃ r, nd y a b e f (ccC 0 r) = w) ↔ (∃ r, ![flipR y a, y, flipR y b] r = w) := by
        intro w
        constructor <;> rintro ⟨r, rfl⟩ <;> fin_cases r
        all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
      rw [view_occ _ _ _ _ hocc, hC, hdest_one]
    · refine ⟨1, ?_⟩
      show hdest (flipR y a) 1 (u.move d (hview .none (fun r => nd y a b e f (ccC 1 r))
        (flipR y a) 1)) = flipR (flipR y a) f
      have hocc : ∀ w, (∃ r, nd y a b e f (ccC 1 r) = w) ↔ (∃ r, ![flipR y a, flipR y b, flipR y e] r = w) := by
        intro w
        constructor <;> rintro ⟨r, rfl⟩ <;> fin_cases r
        all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
      rw [view_occ _ _ _ _ hocc, hL, hdest_one]
    · -- a near node stays: `hW` through `swap f g`
      have sb : Equiv.swap f g b = b := Equiv.swap_apply_of_ne_of_ne hfb.symm hgb.symm
      have se : Equiv.swap f g e = e := Equiv.swap_apply_of_ne_of_ne hfe.symm hge.symm
      have sa : Equiv.swap f g a = a := Equiv.swap_apply_of_ne_of_ne hfa.symm hga.symm
      have hfar : gT (Equiv.swap f g) y (flipR (flipR y a) g) = flipR (flipR y a) f := by
        rw [gT_flipR, gT_flip, sa, Equiv.swap_apply_right]
      refine ⟨Equiv.swap f g, (transport u (Equiv.swap f g) y _ _ (flipR y e) (flipR y e)
        (img_S0 _ y a b e f g sb se hfar) (by rw [gT_flip, se])).trans ?_⟩
      rw [hW]
      show gT (Equiv.swap f g) y (flipR y e) = flipR y e
      rw [gT_flip, se]
    · -- the far node returns to `y+a`: `hV` through `swap f g`, or through `swap a f * swap f g`
      rcases hi with hi | hi <;> rw [hi] at hV
      · set σ := Equiv.swap a f * Equiv.swap f g with hσ
        have sa : σ a = f := by
          rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hfa.symm hga.symm,
            Equiv.swap_apply_left]
        have sg : σ g = a := by
          rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
        have sb : σ b = b := by
          rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hfb.symm hgb.symm,
            Equiv.swap_apply_of_ne_of_ne hab.symm hfb.symm]
        have se : σ e = e := by
          rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hfe.symm hge.symm,
            Equiv.swap_apply_of_ne_of_ne hea hfe.symm]
        have hfar : gT σ y (flipR (flipR y a) g) = flipR (flipR y a) f := by
          rw [gT_flipR, gT_flip, sa, sg, flipR_comm]
        refine ⟨σ, (transport u σ y _ _ (flipR (flipR y a) g) (flipR (flipR y a) f)
          (img_S0 σ y a b e f g sb se hfar) hfar).trans ?_⟩
        rw [hV, hdest_one]
        show gT σ y (flipR (flipR (flipR y a) g) a) = flipR y a
        rw [flipR_comm (flipR y a) g a, flipR_flipR, gT_flip, sg]
      · have sb : Equiv.swap f g b = b := Equiv.swap_apply_of_ne_of_ne hfb.symm hgb.symm
        have se : Equiv.swap f g e = e := Equiv.swap_apply_of_ne_of_ne hfe.symm hge.symm
        have sa : Equiv.swap f g a = a := Equiv.swap_apply_of_ne_of_ne hfa.symm hga.symm
        have hfar : gT (Equiv.swap f g) y (flipR (flipR y a) g) = flipR (flipR y a) f := by
          rw [gT_flipR, gT_flip, sa, Equiv.swap_apply_right]
        refine ⟨Equiv.swap f g, (transport u (Equiv.swap f g) y _ _ (flipR (flipR y a) g)
          (flipR (flipR y a) f) (img_S0 _ y a b e f g sb se hfar) hfar).trans ?_⟩
        rw [hV, hdest_one]
        show gT (Equiv.swap f g) y (flipR (flipR (flipR y a) g) g) = flipR y a
        rw [flipR_flipR, gT_flip, sa]
  refine ⟨3, by norm_num, fun r => nd y a b e f (orbF 0 r), fun j => ?_, ⟨1, rfl⟩, ⟨0, rfl⟩,
    ⟨2, rfl⟩, lasso_never u hd (by norm_num) y hinj hf hnd hrule orbF nxF acF clsF pmF 0 rfl tabF⟩
  fin_cases j
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawOutQStayROntoNStayStayFarBack
