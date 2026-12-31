module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers08
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SiOccCommon
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SiStepCommon

@[expose] public section

/-!
# Hypercubes, round robin: a P3, the centre leaves, a star leaf moves beside another leaf, w moves beside z (P3 again)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1306 (`path3_bad_starSide`, `HypercubeUPath3StarSide.lean`).  Path `x = flipR y a`, `y`,
`z = flipR y b`; the endpoint stays (`hE`), the centre moves along `e ∉ {a, b}` (`hC`), a leaf of the
nice star `x, z, w = flipR y e` moves along `b` or `e` (`hL`).  The leaf at `x` moving along `b` gives
`Q1 = {p = flipR (flipR y a) b, z, w}` (`p, z` adjacent, `z, w` at distance 2, `p, w` at distance 3).
`hW` is the rule's answer for the robot at `w` in `Q1` (frame `1`): the robot at `w` moves along `b` or `e`, onto a neighbour of `z` (a P3 centred at `z`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_starSideWSide` | PROVED |

Proof.  Three single robots, `0` (Y) on `y`, `1` (X) on `x`, `2` (Z) on `z`, round robin
`0, 1, 2`, all in the 3-cube spanned at `y` by `a, b, e` (`sw_cN`), with the six adversary frames
`sw_frC` that permute `a, b, e`.  Y (P3 centre) moves out along `e` (`hC`), X (star leaf) moves
beside Y (`hL`, frame `1` or `swap b e`), giving a `Q1` with X as `p`, Y as `z`, Z as `w`; Z moves
beside Y (`hW`), giving a P3 centred at Y; repeat.  Every round has three distinct occupied nodes.
For each of the four answers (`j, i ∈ {b, e}`) the run is a lasso of 6 or 8 states checked by
`decide` (`sw_lasso`; tables `sw_tab11`, `sw_tab12`, `sw_tab21`, `sw_tab22`).  The 3-cube toolkit
(§1-§3) is a copy, under new names, of `HypercubeUPath3StarIn.lean` §1-§3 (itself after
`HypercubeUPath3Far.lean` §1).  `hA` is not used.  Import closure: the stub's (only `Models.HypercubeRr`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWSide

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08

/-! ## 1. Views and executions (`flipR`, `SWd`, the views, the round robin and the refutation
lemma are in `Shared/Helpers08.lean`) -/

/-- **An execution from a recursion**: positions that follow the rule, one robot per round in
the order `0, 1, …, k - 1`, with the adversary's frames `F`. -/
def sw_mkExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → SWd d) (u : HRule)
    (pos : ℕ → Fin k → SWd d) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (hcubeRR_actId k hk t)
      (hdest (pos t (hcubeRR_actId k hk t)) (F t (hcubeRR_actId k hk t))
        (u.move d (hview .none (pos t) (pos t (hcubeRR_actId k hk t))
          (F t (hcubeRR_actId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := hcubeRR_schedId k hk
  frame := F
  start := h0
  sched := hcubeRR_schedId_ok k hk
  step_active t j hj := by
    have hj' : j = hcubeRR_actId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ hcubeRR_actId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-! ## 2. The 3-cube spanned at `y` by `a, b, e` -/

/-- Local words: the coordinates `a, b, e`. -/
abbrev SV := Bool × Bool × Bool

/-- The coordinates of a local word, indexed by `Fin 3` (`0 = a`, `1 = b`, `2 = e`). -/
def sw_vc (u : SV) : Fin 3 → Bool := ![u.1, u.2.1, u.2.2]

/-- Coordinatewise xor. -/
def sw_vx (u v : SV) : SV := (xor u.1 v.1, xor u.2.1 v.2.1, xor u.2.2 v.2.2)

/-- The unit local words. -/
def sw_unitV : Fin 3 → SV := ![(true, false, false), (false, true, false), (false, false, true)]

/-- The three coordinates. -/
def sw_crd {d : ℕ} (a b e : Fin d) : Fin 3 → Fin d := ![a, b, e]

/-- The embedding of a local word (the difference from `y`). -/
def sw_emb {d : ℕ} (a b e : Fin d) (u : SV) : SWd d :=
  fun l => xor (u.1 && decide (l = a)) (xor (u.2.1 && decide (l = b)) (u.2.2 && decide (l = e)))

/-- The node `v` of the 3-cube spanned at `y` by `a, b, e`. -/
def sw_cN {d : ℕ} (y : SWd d) (a b e : Fin d) (v : SV) : SWd d :=
  fun l => xor (y l) (sw_emb a b e v l)

/-- The adversary's frames. -/
def sw_frC {d : ℕ} (a b e : Fin d) : Fin 6 → Equiv.Perm (Fin d) :=
  ![1, Equiv.swap a b, Equiv.swap a e, Equiv.swap b e, Equiv.swap a b * Equiv.swap a e,
    Equiv.swap a b * Equiv.swap b e]

/-- The frame `f` sends the coordinate `m` to the coordinate `sw_img f m`. -/
def sw_img : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 0, 2], ![2, 1, 0], ![0, 2, 1], ![2, 0, 1], ![1, 2, 0]]

/-- The local frame word of a difference `u` through the frame `f`. -/
def sw_pv (f : Fin 6) (u : SV) : SV :=
  (sw_vc u (sw_img f 0), sw_vc u (sw_img f 1), sw_vc u (sw_img f 2))

/-- The embedding is additive: the embedding of `u ⊕ v` is the xor of the embeddings. -/
theorem sw_emb_vx {d : ℕ} (a b e : Fin d) (u v : SV) (l : Fin d) :
    sw_emb a b e (sw_vx u v) l = xor (sw_emb a b e u l) (sw_emb a b e v l) :=
  bool_mask_xor3 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2 _ _ _

/-- For distinct `a, b, e`, the embedding of `u` read at the coordinate `sw_crd a b e m` is the
local coordinate `sw_vc u m`. -/
theorem sw_emb_crd {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (u : SV) (m : Fin 3) : sw_emb a b e u (sw_crd a b e m) = sw_vc u m := by
  fin_cases m <;>
    simp [sw_emb, sw_crd, sw_vc, hab, hae, hbe, hab.symm, hae.symm, hbe.symm]

/-- The embedding is `false` at every coordinate `l` outside `a, b, e`. -/
theorem sw_emb_other {d : ℕ} {a b e l : Fin d} (h1 : l ≠ a) (h2 : l ≠ b) (h3 : l ≠ e)
    (u : SV) : sw_emb a b e u l = false := by
  simp [sw_emb, h1, h2, h3]

/-- The embedding of the unit local word `sw_unitV c` is the unit word of the coordinate
`sw_crd a b e c` (no distinctness needed). -/
theorem sw_emb_unit {d : ℕ} (a b e : Fin d) (c : Fin 3) (l : Fin d) :
    sw_emb a b e (sw_unitV c) l = decide (l = sw_crd a b e c) := by
  fin_cases c <;> simp [sw_emb, sw_unitV, sw_crd] <;> congr

/-- For distinct `a, b, e`, the frame `sw_frC a b e f` sends the coordinate `sw_crd a b e m` to
`sw_crd a b e (sw_img f m)`: the table `sw_img` describes the six frames. -/
theorem sw_frC_crd {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin 6) (m : Fin 3) : sw_frC a b e f (sw_crd a b e m) = sw_crd a b e (sw_img f m) := by
  fin_cases f <;> fin_cases m <;>
    simp [sw_frC, sw_crd, sw_img, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hae,
      hbe, hab.symm, hae.symm, hbe.symm]

/-- The six frames fix every coordinate `j` outside `a, b, e`. -/
theorem sw_frC_other {d : ℕ} {a b e : Fin d} (f : Fin 6) (j : Fin d) (h1 : j ≠ a) (h2 : j ≠ b)
    (h3 : j ≠ e) : sw_frC a b e f j = j := by
  fin_cases f <;>
    simp [sw_frC, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3]

/-- `sw_emb_perm` at the three coordinates `a, b, e` (from `sw_frC_crd` and `sw_emb_crd`). -/
theorem sw_emb_perm_crd {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin 6) (u : SV) (m : Fin 3) :
    sw_emb a b e u (sw_frC a b e f (sw_crd a b e m)) = sw_emb a b e (sw_pv f u) (sw_crd a b e m) := by
  rw [sw_frC_crd hab hae hbe, sw_emb_crd hab hae hbe, sw_emb_crd hab hae hbe]
  fin_cases m <;> rfl

/-- A frame permutes the local coordinates. -/
theorem sw_emb_perm {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin 6) (u : SV) (j : Fin d) :
    sw_emb a b e u (sw_frC a b e f j) = sw_emb a b e (sw_pv f u) j := by
  by_cases ha : j = a
  · rw [ha]; exact sw_emb_perm_crd hab hae hbe f u 0
  · by_cases hb : j = b
    · rw [hb]; exact sw_emb_perm_crd hab hae hbe f u 1
    · by_cases he : j = e
      · rw [he]; exact sw_emb_perm_crd hab hae hbe f u 2
      · rw [sw_frC_other f j ha hb he, sw_emb_other ha hb he, sw_emb_other ha hb he]

/-- For distinct `a, b, e`, the coordinatewise difference of the cube nodes `v` and `w`, read
through the frame `sw_frC a b e f`, is the embedding of the permuted local difference
`sw_pv f (v ⊕ w)`.  Used by `sw_occ_iff`. -/
theorem sw_D_cube {d : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin 6) (v w : SV) :
    (fun j => xor (sw_cN y a b e v (sw_frC a b e f j)) (sw_cN y a b e w (sw_frC a b e f j))) =
      sw_emb a b e (sw_pv f (sw_vx v w)) := by
  funext j
  rw [← sw_emb_perm hab hae hbe f (sw_vx v w) j, sw_emb_vx]
  exact bool_xor_xor_cancel_left _ _ _

/-- For distinct `a, b, e` and robots on the cube nodes `s r`: the frame word `ζ` of the robot at
the cube node `v` with the frame `sw_frC a b e f` is occupied iff `ζ` is the embedding of a
permuted difference `sw_pv f (v ⊕ s r)`.  The core of `sw_view_cube`. -/
theorem sw_occ_iff {d k : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) (s : Fin k → SV) (v : SV) (f : Fin 6) (ζ : SWd d) :
    (∃ r, sw_cN y a b e (s r) = hframe (sw_cN y a b e v) (sw_frC a b e f) ζ) ↔
      ∃ q, (∃ r, sw_pv f (sw_vx v (s r)) = q) ∧ sw_emb a b e q = ζ := by
  exact Shared.SiOccCommon.occCommon (sw_cN y a b e) (sw_frC a b e) (sw_emb a b e) sw_pv sw_vx
    (fun f v w => sw_D_cube y hab hae hbe f v w) s v f ζ

/-- **Two views in the 3-cube agree when their permuted sets of differences agree.** -/
theorem sw_view_cube {d k k' : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) (s : Fin k → SV) (s' : Fin k' → SV) (v v' : SV) (f f' : Fin 6)
    (H : ∀ q : SV, (∃ r, sw_pv f (sw_vx v (s r)) = q) ↔ (∃ r, sw_pv f' (sw_vx v' (s' r)) = q)) :
    hview .none (fun r => sw_cN y a b e (s r)) (sw_cN y a b e v) (sw_frC a b e f) =
      hview .none (fun r => sw_cN y a b e (s' r)) (sw_cN y a b e v') (sw_frC a b e f') := by
  funext ζ
  rw [hview_none_eq_ite, hview_none_eq_ite]
  exact if_congr ((sw_occ_iff y hab hae hbe s v f ζ).trans
    ((exists_congr fun q => and_congr (H q) Iff.rfl).trans
      (sw_occ_iff y hab hae hbe s' v' f' ζ).symm)) rfl rfl

/-- Flipping the coordinate `sw_crd a b e c` of a cube node `v` gives the cube node
`v ⊕ sw_unitV c` (the 3-cube is closed under its moves). -/
theorem sw_flip_cN {d : ℕ} (y : SWd d) (a b e : Fin d) (v : SV) (c : Fin 3) :
    flipR (sw_cN y a b e v) (sw_crd a b e c) = sw_cN y a b e (sw_vx v (sw_unitV c)) := by
  funext l
  show xor (xor (y l) (sw_emb a b e v l)) (decide (l = sw_crd a b e c)) =
    xor (y l) (sw_emb a b e (sw_vx v (sw_unitV c)) l)
  rw [sw_emb_vx, sw_emb_unit]
  exact Bool.xor_assoc _ _ _

/-- The move along a coordinate of the 3-cube, read in the frame `f`. -/
theorem sw_dest {d : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (v : SV) (f : Fin 6) (m : Fin 3) :
    hdest (sw_cN y a b e v) (sw_frC a b e f) (some (sw_crd a b e m)) =
      sw_cN y a b e (sw_vx v (sw_unitV (sw_img f m))) := by
  show hframe _ _ (unitW _) = _
  rw [hframe_unitW_eq_flipR, sw_frC_crd hab hae hbe]
  exact sw_flip_cN y a b e v (sw_img f m)

/-- For distinct `a, b, e`, the embedding `sw_cN y a b e` of the local words is injective (used in
`sw_lasso` to turn a non-gathered local state into a non-gathered configuration). -/
theorem sw_cN_inj {d : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    {v w : SV} (h : sw_cN y a b e v = sw_cN y a b e w) : v = w := by
  have g : ∀ m, sw_vc v m = sw_vc w m := fun m => bool_xor_left_cancel _ _ _ (by
    have h1 := congrFun h (sw_crd a b e m)
    simp only [sw_cN, sw_emb_crd hab hae hbe] at h1
    exact h1)
  exact Prod.ext (g 0) (Prod.ext (g 1) (g 2))

/-- The local word `000` is `y`. -/
theorem sw_cN0 {d : ℕ} (y : SWd d) (a b e : Fin d) : sw_cN y a b e (false, false, false) = y := by
  funext l; simp [sw_cN, sw_emb]

/-- The local word `100` is `x = flipR y a`. -/
theorem sw_cNa {d : ℕ} (y : SWd d) (a b e : Fin d) :
    sw_cN y a b e (true, false, false) = flipR y a := by
  funext l; simp [sw_cN, sw_emb, flipR]

/-- The local word `010` is `z = flipR y b`. -/
theorem sw_cNb {d : ℕ} (y : SWd d) (a b e : Fin d) :
    sw_cN y a b e (false, true, false) = flipR y b := by
  funext l; simp [sw_cN, sw_emb, flipR]

/-- The local word `001` is `w = flipR y e`. -/
theorem sw_cNe {d : ℕ} (y : SWd d) (a b e : Fin d) :
    sw_cN y a b e (false, false, true) = flipR y e := by
  funext l; simp [sw_cN, sw_emb, flipR]

/-! ## 3. Lassos of runs in the 3-cube -/

/-- The destination `w` of a robot at `v` with the frame `f` on the coded answer `m`. -/
def sw_destOk : Option (Fin 3) → Fin 6 → SV → SV → Bool
  | none, _, v, w => decide (w = v)
  | some m, f, v, w => decide (w = sw_vx v (sw_unitV (sw_img f m)))

/-- One round in the 3-cube. -/
theorem sw_step {d k M : ℕ} (u : HRule) (y : SWd d) {a b e : Fin d} (hab : a ≠ b)
    (hae : a ≠ e) (hbe : b ≠ e) (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV)
    (ans : Fin M → Option (Fin 3))
    (hrule : ∀ j, u.move d (hview .none (fun r => sw_cN y a b e (cc j r))
      (sw_cN y a b e (cv j)) (sw_frC a b e 0)) = (ans j).map (sw_crd a b e))
    (s : Fin k → SV) (act : Fin k) (f : Fin 6) (j : Fin M) (w : SV) (s' : Fin k → SV)
    (hocc : ∀ q, (∃ r, sw_pv f (sw_vx (s act) (s r)) = q) ↔
      (∃ r, sw_pv 0 (sw_vx (cv j) (cc j r)) = q))
    (hw : sw_destOk (ans j) f (s act) w = true) (hs' : Function.update s act w = s') :
    (fun r => sw_cN y a b e (s' r)) = Function.update (fun r => sw_cN y a b e (s r)) act
      (hdest (sw_cN y a b e (s act)) (sw_frC a b e f) (u.move d (hview .none
        (fun r => sw_cN y a b e (s r)) (sw_cN y a b e (s act)) (sw_frC a b e f)))) :=
  Shared.SiStepCommon.siStepCommon u (sw_cN y a b e) (sw_frC a b e) (sw_crd a b e) sw_pv sw_vx
    sw_unitV sw_img sw_destOk (fun s s' v v' f f' H => sw_view_cube y hab hae hbe s s' v v' f f' H)
    (fun v f m => sw_dest y hab hae hbe v f m)
    (fun f v w h => by simpa [sw_destOk] using h)
    (fun m f v w h => by simpa [sw_destOk] using h) cc cv ans hrule s act f j w s' hocc hw hs'

/-- The table conditions of a lasso at the state `i`. -/
abbrev SwTabOk {k N M : ℕ} (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV)
    (ans : Fin M → Option (Fin 3)) (orb : Fin N → Fin k → SV) (nx : Fin N → Fin N)
    (ac : Fin N → Fin k) (cls : Fin N → Fin M) (fl : Fin N → Fin 6) (i : Fin N) : Prop :=
  (∀ q, (∃ r, sw_pv (fl i) (sw_vx (orb i (ac i)) (orb i r)) = q) ↔
      (∃ r, sw_pv 0 (sw_vx (cv (cls i)) (cc (cls i) r)) = q)) ∧
    sw_destOk (ans (cls i)) (fl i) (orb i (ac i)) (orb (nx i) (ac i)) = true ∧
    Function.update (orb i) (ac i) (orb (nx i) (ac i)) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def sw_idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (sw_idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered.** -/
theorem sw_lasso (u : HRule) {d k N M : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : SWd d)
    {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV) (ans : Fin M → Option (Fin 3))
    (hrule : ∀ j, u.move d (hview .none (fun r => sw_cN y a b e (cc j r))
      (sw_cN y a b e (cv j)) (sw_frC a b e 0)) = (ans j).map (sw_crd a b e))
    (orb : Fin N → Fin k → SV) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin M) (fl : Fin N → Fin 6) (i0 : Fin N) (hac0 : (ac i0).val = 0)
    (htab : ∀ i, SwTabOk cc cv ans orb nx ac cls fl i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => sw_cN y a b e (orb i0 r)⟩ := by
  have hact : ∀ t, hcubeRR_actId k hk t = ac (sw_idxL nx i0 t) := by
    intro t
    induction t with
    | zero =>
      apply Fin.ext
      show 0 % k = (ac i0).val
      rw [hac0, Nat.zero_mod]
    | succ t ih =>
      have h1 := congrArg Fin.val ih
      apply Fin.ext
      show (t + 1) % k = (ac (nx (sw_idxL nx i0 t))).val
      rw [(htab _).2.2.2.1, ← h1]
      exact (Nat.mod_add_mod t k 1).symm
  refine not_hSolves_of_never_gathered (sw_mkExec hd hk _ u
    (fun t r => sw_cN y a b e (orb (sw_idxL nx i0 t) r))
    (fun t _ => sw_frC a b e (fl (sw_idxL nx i0 t))) rfl (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    exact sw_step u y hab hae hbe cc cv ans hrule (orb (sw_idxL nx i0 t)) (ac (sw_idxL nx i0 t))
      (fl (sw_idxL nx i0 t)) (cls (sw_idxL nx i0 t)) (orb (nx (sw_idxL nx i0 t))
        (ac (sw_idxL nx i0 t))) (orb (sw_idxL nx i0 (t + 1))) (htab _).1 (htab _).2.1
      (htab _).2.2.1
  · obtain ⟨r, hr⟩ := (htab (sw_idxL nx i0 t)).2.2.2.2
    exact hr (sw_cN_inj y hab hae hbe (hg r _))

/-! ## 4. The canonical views and the runs -/

/-- The path `x, y, z` (`x = a`, `z = b`). -/
def sw_ccC : Fin 3 → SV := ![(true, false, false), (false, false, false), (false, true, false)]

/-- The nice star `x, z, w` (`w = e`). -/
def sw_ccL : Fin 3 → SV := ![(true, false, false), (false, true, false), (false, false, true)]

/-- `Q1 = {p = ab, z = b, w = e}`. -/
def sw_ccW : Fin 3 → SV := ![(true, true, false), (false, true, false), (false, false, true)]

/-- The classes: `0` the centre of the path, `1` an endpoint, `2` a leaf of the star, `3` the
robot at `w` in `Q1`. -/
def sw_ccT : Fin 4 → Fin 3 → SV := ![sw_ccC, sw_ccC, sw_ccL, sw_ccW]

/-- The local word of the observing robot in each class: `y` (`000`, the centre of the path), `x`
(`100`, an endpoint), `x` (`100`, a leaf of the star), `w` (`001`, the robot at `w` in `Q1`). -/
def sw_cvT : Fin 4 → SV :=
  ![(false, false, false), (true, false, false), (true, false, false), (false, false, true)]

/-- The answers: the centre along `e`, the endpoint stays, the leaf answers `mL`, `w` answers `mW`. -/
def sw_ansT (mL mW : Option (Fin 3)) : Fin 4 → Option (Fin 3) := ![some 2, none, mL, mW]

/-- The local word `110` is `p = flipR (flipR y a) b`, the node of `Q1` beside `z`. -/
theorem sw_cNab {d : ℕ} (y : SWd d) (a b e : Fin d) :
    sw_cN y a b e (true, true, false) = flipR (flipR y a) b := by
  funext l
  exact Shared.SiOccCommon.cNabCommon y a b e l

/-- **The four answers of the rule, in local form.**  From the rule's answers in the frame `1` at
the endpoint `x` of the path (`hE`, stay), at its centre `y` (`hC`, along `e`), at the star leaf
`x` (`hLm`, `mL` read through `sw_crd`) and at `w` in `Q1` (`hWm`, `mW`), the rule answers
`sw_ansT mL mW j` on each class `j` (configuration `sw_ccT j`, observer `sw_cvT j`, frame
`sw_frC a b e 0 = 1`): the hypothesis `hrule` of `sw_lasso`.  No distinctness of `a, b, e` is
needed; the class `1` (endpoint) is not visited by the runs `sw_orb8`, `sw_orb6`. -/
theorem sw_rules (u : HRule) {d : ℕ} (y : SWd d) (a b e : Fin d) (mL mW : Option (Fin 3))
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hLm : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) =
      mL.map (sw_crd a b e))
    (hWm : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) =
      mW.map (sw_crd a b e)) :
    ∀ j, u.move d (hview .none (fun r => sw_cN y a b e (sw_ccT j r))
      (sw_cN y a b e (sw_cvT j)) (sw_frC a b e 0)) = (sw_ansT mL mW j).map (sw_crd a b e) := by
  have hcC : (fun r => sw_cN y a b e (sw_ccC r)) = ![flipR y a, y, flipR y b] := by
    funext r
    fin_cases r
    · exact sw_cNa y a b e
    · exact sw_cN0 y a b e
    · exact sw_cNb y a b e
  have hcL : (fun r => sw_cN y a b e (sw_ccL r)) = ![flipR y a, flipR y b, flipR y e] := by
    funext r
    fin_cases r
    · exact sw_cNa y a b e
    · exact sw_cNb y a b e
    · exact sw_cNe y a b e
  have hcW : (fun r => sw_cN y a b e (sw_ccW r)) =
      ![flipR (flipR y a) b, flipR y b, flipR y e] := by
    funext r
    fin_cases r
    · exact sw_cNab y a b e
    · exact sw_cNb y a b e
    · exact sw_cNe y a b e
  have hf0 : sw_frC a b e 0 = 1 := rfl
  intro j
  fin_cases j
  · show u.move d (hview .none (fun r => sw_cN y a b e (sw_ccC r))
      (sw_cN y a b e (false, false, false)) (sw_frC a b e 0)) = some e
    rw [hcC, sw_cN0, hf0]; exact hC
  · show u.move d (hview .none (fun r => sw_cN y a b e (sw_ccC r))
      (sw_cN y a b e (true, false, false)) (sw_frC a b e 0)) = none
    rw [hcC, sw_cNa, hf0]; exact hE
  · show u.move d (hview .none (fun r => sw_cN y a b e (sw_ccL r))
      (sw_cN y a b e (true, false, false)) (sw_frC a b e 0)) = mL.map (sw_crd a b e)
    rw [hcL, sw_cNa, hf0]; exact hLm
  · show u.move d (hview .none (fun r => sw_cN y a b e (sw_ccW r))
      (sw_cN y a b e (false, false, true)) (sw_frC a b e 0)) = mW.map (sw_crd a b e)
    rw [hcW, sw_cNe, hf0]; exact hWm

/-- The start: robots `0, 1, 2` (Y, X, Z) on `y, x, z`. -/
def sw_st : Fin 3 → SV := ![(false, false, false), (true, false, false), (false, true, false)]

/-- The run when `w` answers `b` (period 6 after two rounds). -/
def sw_orb8 : Fin 8 → Fin 3 → SV :=
  ![sw_st,
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, false, false)],
    ![(false, true, true), (true, false, true), (false, false, false)],
    ![(false, true, true), (true, true, true), (false, false, false)],
    ![(false, true, true), (true, true, true), (false, true, false)],
    ![(false, false, true), (true, true, true), (false, true, false)]]
/-- The successor state of `sw_orb8`: `0 → 1 → ⋯ → 7 → 2`. -/
def sw_nx8 : Fin 8 → Fin 8 := ![1, 2, 3, 4, 5, 6, 7, 2]
/-- The robot activated in each state of `sw_orb8` (round robin `0, 1, 2`). -/
def sw_ac8 : Fin 8 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1]
/-- The class of the active robot's view in each state of `sw_orb8` (`0` centre of the path, `2`
star leaf, `3` the robot at `w` in `Q1`). -/
def sw_cls8 : Fin 8 → Fin 4 := ![0, 2, 3, 0, 2, 3, 0, 2]
/-- The adversary's frames (indices of `sw_frC`: `0 = 1`, `3 = swap b e`) along `sw_orb8` when the
star leaf answers `b` and `w` answers `b`. -/
def sw_fl11 : Fin 8 → Fin 6 := ![0, 3, 0, 3, 0, 0, 3, 0]
/-- The adversary's frames along `sw_orb8` when the star leaf answers `e` and `w` answers `b`. -/
def sw_fl21 : Fin 8 → Fin 6 := ![0, 0, 0, 3, 3, 0, 3, 3]

/-- The run when `w` answers `e` (period 6). -/
def sw_orb6 : Fin 6 → Fin 3 → SV :=
  ![sw_st,
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, false), (true, false, true), (false, true, true)],
    ![(false, false, false), (true, false, false), (false, true, true)]]
/-- The successor state of `sw_orb6`: the cycle `0 → 1 → ⋯ → 5 → 0`. -/
def sw_nx6 : Fin 6 → Fin 6 := ![1, 2, 3, 4, 5, 0]
/-- The robot activated in each state of `sw_orb6` (round robin `0, 1, 2`). -/
def sw_ac6 : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]
/-- The class of the active robot's view in each state of `sw_orb6`. -/
def sw_cls6 : Fin 6 → Fin 4 := ![0, 2, 3, 0, 2, 3]
/-- The adversary's frames along `sw_orb6` when the star leaf answers `b` and `w` answers `e`. -/
def sw_fl12 : Fin 6 → Fin 6 := ![0, 3, 0, 0, 3, 0]
/-- The adversary's frames along `sw_orb6` when the star leaf answers `e` and `w` answers `e`
(always the frame `1`). -/
def sw_fl22 : Fin 6 → Fin 6 := ![0, 0, 0, 0, 0, 0]

/-- Kernel check of the lasso tables, case: star leaf along `b`, `w` along `b` (8 states). -/
theorem sw_tab11 : ∀ i, SwTabOk sw_ccT sw_cvT (sw_ansT (some 1) (some 1)) sw_orb8 sw_nx8 sw_ac8
    sw_cls8 sw_fl11 i := by
  decide +kernel

/-- Kernel check of the lasso tables, case: star leaf along `e`, `w` along `b` (8 states). -/
theorem sw_tab21 : ∀ i, SwTabOk sw_ccT sw_cvT (sw_ansT (some 2) (some 1)) sw_orb8 sw_nx8 sw_ac8
    sw_cls8 sw_fl21 i := by
  decide +kernel

/-- Kernel check of the lasso tables, case: star leaf along `b`, `w` along `e` (6 states). -/
theorem sw_tab12 : ∀ i, SwTabOk sw_ccT sw_cvT (sw_ansT (some 1) (some 2)) sw_orb6 sw_nx6 sw_ac6
    sw_cls6 sw_fl12 i := by
  decide +kernel

/-- Kernel check of the lasso tables, case: star leaf along `e`, `w` along `e` (6 states). -/
theorem sw_tab22 : ∀ i, SwTabOk sw_ccT sw_cvT (sw_ansT (some 2) (some 2)) sw_orb6 sw_nx6 sw_ac6
    sw_cls6 sw_fl22 i := by
  decide +kernel

/-- Case of `path3_bad_starSide`: the robot at `w` moves along `b` or `e`, onto a neighbour of `z` (a P3 centred at `z`). -/
theorem path3_bad_starSideWSide (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (j : Fin d) (hj : j = b ∨ j = e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some j)
    (i : Fin d) (hi : i = b ∨ i = e)
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = some i) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have _hA := hA
  have hae : a ≠ e := fun h => hea h.symm
  have hbe : b ≠ e := fun h => heb h.symm
  refine ⟨3, by norm_num, fun r => sw_cN y a b e (sw_st r), ?_, ⟨1, sw_cNa y a b e⟩,
    ⟨0, sw_cN0 y a b e⟩, ⟨2, sw_cNb y a b e⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl (sw_cN0 y a b e))
    · exact Or.inl (sw_cNa y a b e)
    · exact Or.inr (Or.inr (sw_cNb y a b e))
  · rcases hj with hj | hj <;> rcases hi with hi | hi <;> rw [hj] at hL <;> rw [hi] at hW
    · exact sw_lasso u hd (by norm_num) y hab hae hbe sw_ccT sw_cvT (sw_ansT (some 1) (some 1))
        (sw_rules u y a b e (some 1) (some 1) hE hC hL hW) sw_orb8 sw_nx8 sw_ac8 sw_cls8 sw_fl11
        0 rfl sw_tab11
    · exact sw_lasso u hd (by norm_num) y hab hae hbe sw_ccT sw_cvT (sw_ansT (some 1) (some 2))
        (sw_rules u y a b e (some 1) (some 2) hE hC hL hW) sw_orb6 sw_nx6 sw_ac6 sw_cls6 sw_fl12
        0 rfl sw_tab12
    · exact sw_lasso u hd (by norm_num) y hab hae hbe sw_ccT sw_cvT (sw_ansT (some 2) (some 1))
        (sw_rules u y a b e (some 2) (some 1) hE hC hL hW) sw_orb8 sw_nx8 sw_ac8 sw_cls8 sw_fl21
        0 rfl sw_tab21
    · exact sw_lasso u hd (by norm_num) y hab hae hbe sw_ccT sw_cvT (sw_ansT (some 2) (some 2))
        (sw_rules u y a b e (some 2) (some 2) hE hC hL hW) sw_orb6 sw_nx6 sw_ac6 sw_cls6 sw_fl22
        0 rfl sw_tab22

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWSide
