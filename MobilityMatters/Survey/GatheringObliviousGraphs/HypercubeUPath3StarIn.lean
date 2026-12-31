module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers08
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SiOccCommon
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SiStepCommon

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the centre leaves the square, a star leaf stays or moves to the centre

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1212 (`path3_bad_centreOut`, `HypercubeUPath3CentreOut.lean`).  Path
`x = flipR y a`, `y`, `z = flipR y b`; the endpoint stays (`hE`), the centre moves along
`e ∉ {a, b}` (`hC`).  A lone centre robot thus makes the nice star `x, z, w = flipR y e`
(centre `y`); `hL` is the rule's answer for a leaf of that star (robot at `x`, frame `1`): the leaf stays or moves to the centre (`a`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_starIn` | PROVED |

Proof.  Everything happens in the 3-cube spanned at `y` by `a, b, e` (`cN y a b e v`,
`v : Bool × Bool × Bool`), with six adversary frames `frC` (`1`, `swap a b`, `swap a e`,
`swap b e`, `swap a b * swap a e`, `swap a b * swap b e`).  A view there is determined by the
permuted set of differences (`si_view_cube`), so a run is a lasso of tables checked by `decide`
(`si_lasso`, after `lasso_never` of `HypercubeUPath3Far.lean`).  Robots `0, 1, 2` on `y, z, x`,
round robin `0, 1, 2`: the centre moves to `w` (star `x, z, w`).  If a leaf stays, every leaf
stays for ever (4 states).  If a leaf moves to the centre, the run has period 12 (P₃ and star
alternate, always three occupied nodes).  Helpers `hview_none_eq_ite`, `hcubeRR_actId`, `hcubeRR_schedId_ok`,
`not_hSolves_of_never_gathered` live in `Shared/Helpers08.lean`.
Import closure: the stub's (only `Models.HypercubeRr`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarIn

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08

/-! ## 1. Views and executions (`flipR`, `SWd`, the views, the round robin and the refutation
lemma are in `Shared/Helpers08.lean`) -/

/-- **An execution from a recursion**: positions that follow the rule, one robot per round in
the order `0, 1, …, k - 1`, with the adversary's frames `F`. -/
def si_mkExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → SWd d) (u : HRule)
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
def si_vc (u : SV) : Fin 3 → Bool := ![u.1, u.2.1, u.2.2]

/-- Coordinatewise xor. -/
def si_vx (u v : SV) : SV := (xor u.1 v.1, xor u.2.1 v.2.1, xor u.2.2 v.2.2)

/-- The unit local words. -/
def si_unitV : Fin 3 → SV := ![(true, false, false), (false, true, false), (false, false, true)]

/-- The three coordinates. -/
def si_crd {d : ℕ} (a b e : Fin d) : Fin 3 → Fin d := ![a, b, e]

/-- The embedding of a local word (the difference from `y`). -/
def si_emb {d : ℕ} (a b e : Fin d) (u : SV) : SWd d :=
  fun l => xor (u.1 && decide (l = a)) (xor (u.2.1 && decide (l = b)) (u.2.2 && decide (l = e)))

/-- The node `v` of the 3-cube spanned at `y` by `a, b, e`. -/
def si_cN {d : ℕ} (y : SWd d) (a b e : Fin d) (v : SV) : SWd d :=
  fun l => xor (y l) (si_emb a b e v l)

/-- The adversary's frames. -/
def si_frC {d : ℕ} (a b e : Fin d) : Fin 6 → Equiv.Perm (Fin d) :=
  ![1, Equiv.swap a b, Equiv.swap a e, Equiv.swap b e, Equiv.swap a b * Equiv.swap a e,
    Equiv.swap a b * Equiv.swap b e]

/-- The frame `f` sends the coordinate `m` to the coordinate `si_img f m`. -/
def si_img : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 0, 2], ![2, 1, 0], ![0, 2, 1], ![2, 0, 1], ![1, 2, 0]]

/-- The local frame word of a difference `u` through the frame `f`. -/
def si_pv (f : Fin 6) (u : SV) : SV :=
  (si_vc u (si_img f 0), si_vc u (si_img f 1), si_vc u (si_img f 2))

/-- The embedding of local words is additive: `si_emb (u ⊕ v) = si_emb u ⊕ si_emb v`,
coordinatewise. -/
theorem si_emb_vx {d : ℕ} (a b e : Fin d) (u v : SV) (l : Fin d) :
    si_emb a b e (si_vx u v) l = xor (si_emb a b e u l) (si_emb a b e v l) :=
  bool_mask_xor3 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2 _ _ _

/-- For distinct coordinates `a, b, e`, the embedding of `u` read at the coordinate `m` of the
3-cube (`si_crd a b e m`) is the component `m` of `u`. -/
theorem si_emb_crd {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (u : SV) (m : Fin 3) : si_emb a b e u (si_crd a b e m) = si_vc u m := by
  fin_cases m <;>
    simp [si_emb, si_crd, si_vc, hab, hae, hbe, hab.symm, hae.symm, hbe.symm]

/-- The embedding of a local word is `false` at every coordinate other than `a, b, e`. -/
theorem si_emb_other {d : ℕ} {a b e l : Fin d} (h1 : l ≠ a) (h2 : l ≠ b) (h3 : l ≠ e)
    (u : SV) : si_emb a b e u l = false := by
  simp [si_emb, h1, h2, h3]

/-- The unit local word `c` embeds as the unit word of the coordinate `si_crd a b e c`. -/
theorem si_emb_unit {d : ℕ} (a b e : Fin d) (c : Fin 3) (l : Fin d) :
    si_emb a b e (si_unitV c) l = decide (l = si_crd a b e c) := by
  fin_cases c <;> simp [si_emb, si_unitV, si_crd] <;> congr

/-- For distinct `a, b, e`, the adversary's frame `si_frC a b e f` sends the coordinate `m` of the
3-cube to its coordinate `si_img f m` (checked for the 6 frames and the 3 coordinates). -/
theorem si_frC_crd {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin 6) (m : Fin 3) : si_frC a b e f (si_crd a b e m) = si_crd a b e (si_img f m) := by
  fin_cases f <;> fin_cases m <;>
    simp [si_frC, si_crd, si_img, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hae,
      hbe, hab.symm, hae.symm, hbe.symm]

/-- The adversary's frames fix every coordinate other than `a, b, e`. -/
theorem si_frC_other {d : ℕ} {a b e : Fin d} (f : Fin 6) (j : Fin d) (h1 : j ≠ a) (h2 : j ≠ b)
    (h3 : j ≠ e) : si_frC a b e f j = j := by
  fin_cases f <;>
    simp [si_frC, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3]

/-- The case of `si_emb_perm` at a coordinate `si_crd a b e m` of the 3-cube. -/
theorem si_emb_perm_crd {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin 6) (u : SV) (m : Fin 3) :
    si_emb a b e u (si_frC a b e f (si_crd a b e m)) = si_emb a b e (si_pv f u) (si_crd a b e m) := by
  rw [si_frC_crd hab hae hbe, si_emb_crd hab hae hbe, si_emb_crd hab hae hbe]
  fin_cases m <;> rfl

/-- A frame permutes the local coordinates. -/
theorem si_emb_perm {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin 6) (u : SV) (j : Fin d) :
    si_emb a b e u (si_frC a b e f j) = si_emb a b e (si_pv f u) j := by
  by_cases ha : j = a
  · rw [ha]; exact si_emb_perm_crd hab hae hbe f u 0
  · by_cases hb : j = b
    · rw [hb]; exact si_emb_perm_crd hab hae hbe f u 1
    · by_cases he : j = e
      · rw [he]; exact si_emb_perm_crd hab hae hbe f u 2
      · rw [si_frC_other f j ha hb he, si_emb_other ha hb he, si_emb_other ha hb he]

/-- **Differences in the 3-cube through a frame.**  For distinct `a, b, e`, the coordinatewise xor
of the nodes `si_cN y a b e v` and `si_cN y a b e w`, read through the frame `si_frC a b e f`
(coordinate `j` taken at `si_frC a b e f j`), is the embedding of the local difference `v ⊕ w`
permuted by `si_pv f`. -/
theorem si_D_cube {d : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin 6) (v w : SV) :
    (fun j => xor (si_cN y a b e v (si_frC a b e f j)) (si_cN y a b e w (si_frC a b e f j))) =
      si_emb a b e (si_pv f (si_vx v w)) := by
  funext j
  rw [← si_emb_perm hab hae hbe f (si_vx v w) j, si_emb_vx]
  exact bool_xor_xor_cancel_left _ _ _

/-- **Occupied frame words in the 3-cube.**  For robots on the nodes `si_cN y a b e (s r)` and an
observer at `si_cN y a b e v` with the frame `si_frC a b e f`, the frame word `ζ` is the image of
an occupied node iff `ζ` is the embedding of a permuted local difference `si_pv f (v ⊕ s r)` of
some robot `r`.  This is the step from `hview` to the finite set of differences used by
`si_view_cube`. -/
theorem si_occ_iff {d k : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) (s : Fin k → SV) (v : SV) (f : Fin 6) (ζ : SWd d) :
    (∃ r, si_cN y a b e (s r) = hframe (si_cN y a b e v) (si_frC a b e f) ζ) ↔
      ∃ q, (∃ r, si_pv f (si_vx v (s r)) = q) ∧ si_emb a b e q = ζ := by
  exact Shared.SiOccCommon.occCommon (si_cN y a b e) (si_frC a b e) (si_emb a b e) si_pv si_vx
    (fun f v w => si_D_cube y hab hae hbe f v w) s v f ζ

/-- **Two views in the 3-cube agree when their permuted sets of differences agree.** -/
theorem si_view_cube {d k k' : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) (s : Fin k → SV) (s' : Fin k' → SV) (v v' : SV) (f f' : Fin 6)
    (H : ∀ q : SV, (∃ r, si_pv f (si_vx v (s r)) = q) ↔ (∃ r, si_pv f' (si_vx v' (s' r)) = q)) :
    hview .none (fun r => si_cN y a b e (s r)) (si_cN y a b e v) (si_frC a b e f) =
      hview .none (fun r => si_cN y a b e (s' r)) (si_cN y a b e v') (si_frC a b e f') := by
  funext ζ
  rw [hview_none_eq_ite, hview_none_eq_ite]
  exact if_congr ((si_occ_iff y hab hae hbe s v f ζ).trans
    ((exists_congr fun q => and_congr (H q) Iff.rfl).trans
      (si_occ_iff y hab hae hbe s' v' f' ζ).symm)) rfl rfl

/-- Flipping the coordinate `si_crd a b e c` of a node of the 3-cube is the xor of its local word
with the unit local word `c`. -/
theorem si_flip_cN {d : ℕ} (y : SWd d) (a b e : Fin d) (v : SV) (c : Fin 3) :
    flipR (si_cN y a b e v) (si_crd a b e c) = si_cN y a b e (si_vx v (si_unitV c)) := by
  funext l
  show xor (xor (y l) (si_emb a b e v l)) (decide (l = si_crd a b e c)) =
    xor (y l) (si_emb a b e (si_vx v (si_unitV c)) l)
  rw [si_emb_vx, si_emb_unit]
  exact Bool.xor_assoc _ _ _

/-- The move along a coordinate of the 3-cube, read in the frame `f`. -/
theorem si_dest {d : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (v : SV) (f : Fin 6) (m : Fin 3) :
    hdest (si_cN y a b e v) (si_frC a b e f) (some (si_crd a b e m)) =
      si_cN y a b e (si_vx v (si_unitV (si_img f m))) := by
  show hframe _ _ (unitW _) = _
  rw [hframe_unitW_eq_flipR, si_frC_crd hab hae hbe]
  exact si_flip_cN y a b e v (si_img f m)

/-- For distinct `a, b, e`, the embedding `v ↦ si_cN y a b e v` of the 3-cube into `Q_d` is
injective (used in `si_lasso` to show that two robots at different local words are apart). -/
theorem si_cN_inj {d : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    {v w : SV} (h : si_cN y a b e v = si_cN y a b e w) : v = w := by
  have g : ∀ m, si_vc v m = si_vc w m := fun m => bool_xor_left_cancel _ _ _ (by
    have h1 := congrFun h (si_crd a b e m)
    simp only [si_cN, si_emb_crd hab hae hbe] at h1
    exact h1)
  exact Prod.ext (g 0) (Prod.ext (g 1) (g 2))

/-- The local word `000` is the node `y`. -/
theorem si_cN0 {d : ℕ} (y : SWd d) (a b e : Fin d) : si_cN y a b e (false, false, false) = y := by
  funext l; simp [si_cN, si_emb]

/-- The local word `100` is the node `x = flipR y a`. -/
theorem si_cNa {d : ℕ} (y : SWd d) (a b e : Fin d) :
    si_cN y a b e (true, false, false) = flipR y a := by
  funext l; simp [si_cN, si_emb, flipR]

/-- The local word `010` is the node `z = flipR y b`. -/
theorem si_cNb {d : ℕ} (y : SWd d) (a b e : Fin d) :
    si_cN y a b e (false, true, false) = flipR y b := by
  funext l; simp [si_cN, si_emb, flipR]

/-- The local word `001` is the node `w = flipR y e`. -/
theorem si_cNe {d : ℕ} (y : SWd d) (a b e : Fin d) :
    si_cN y a b e (false, false, true) = flipR y e := by
  funext l; simp [si_cN, si_emb, flipR]

/-! ## 3. Lassos of runs in the 3-cube -/

/-- The destination `w` of a robot at `v` with the frame `f` on the coded answer `m`. -/
def si_destOk : Option (Fin 3) → Fin 6 → SV → SV → Bool
  | none, _, v, w => decide (w = v)
  | some m, f, v, w => decide (w = si_vx v (si_unitV (si_img f m)))

/-- One round in the 3-cube. -/
theorem si_step {d k M : ℕ} (u : HRule) (y : SWd d) {a b e : Fin d} (hab : a ≠ b)
    (hae : a ≠ e) (hbe : b ≠ e) (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV)
    (ans : Fin M → Option (Fin 3))
    (hrule : ∀ j, u.move d (hview .none (fun r => si_cN y a b e (cc j r))
      (si_cN y a b e (cv j)) (si_frC a b e 0)) = (ans j).map (si_crd a b e))
    (s : Fin k → SV) (act : Fin k) (f : Fin 6) (j : Fin M) (w : SV) (s' : Fin k → SV)
    (hocc : ∀ q, (∃ r, si_pv f (si_vx (s act) (s r)) = q) ↔
      (∃ r, si_pv 0 (si_vx (cv j) (cc j r)) = q))
    (hw : si_destOk (ans j) f (s act) w = true) (hs' : Function.update s act w = s') :
    (fun r => si_cN y a b e (s' r)) = Function.update (fun r => si_cN y a b e (s r)) act
      (hdest (si_cN y a b e (s act)) (si_frC a b e f) (u.move d (hview .none
        (fun r => si_cN y a b e (s r)) (si_cN y a b e (s act)) (si_frC a b e f)))) :=
  Shared.SiStepCommon.siStepCommon u (si_cN y a b e) (si_frC a b e) (si_crd a b e) si_pv si_vx
    si_unitV si_img si_destOk (fun s s' v v' f f' H => si_view_cube y hab hae hbe s s' v v' f f' H)
    (fun v f m => si_dest y hab hae hbe v f m)
    (fun f v w h => by simpa [si_destOk] using h)
    (fun m f v w h => by simpa [si_destOk] using h) cc cv ans hrule s act f j w s' hocc hw hs'

/-- The table conditions of a lasso at the state `i`. -/
abbrev SiTabOk {k N M : ℕ} (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV)
    (ans : Fin M → Option (Fin 3)) (orb : Fin N → Fin k → SV) (nx : Fin N → Fin N)
    (ac : Fin N → Fin k) (cls : Fin N → Fin M) (fl : Fin N → Fin 6) (i : Fin N) : Prop :=
  (∀ q, (∃ r, si_pv (fl i) (si_vx (orb i (ac i)) (orb i r)) = q) ↔
      (∃ r, si_pv 0 (si_vx (cv (cls i)) (cc (cls i) r)) = q)) ∧
    si_destOk (ans (cls i)) (fl i) (orb i (ac i)) (orb (nx i) (ac i)) = true ∧
    Function.update (orb i) (ac i) (orb (nx i) (ac i)) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def si_idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (si_idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered.** -/
theorem si_lasso (u : HRule) {d k N M : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : SWd d)
    {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV) (ans : Fin M → Option (Fin 3))
    (hrule : ∀ j, u.move d (hview .none (fun r => si_cN y a b e (cc j r))
      (si_cN y a b e (cv j)) (si_frC a b e 0)) = (ans j).map (si_crd a b e))
    (orb : Fin N → Fin k → SV) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin M) (fl : Fin N → Fin 6) (i0 : Fin N) (hac0 : (ac i0).val = 0)
    (htab : ∀ i, SiTabOk cc cv ans orb nx ac cls fl i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => si_cN y a b e (orb i0 r)⟩ := by
  have hact : ∀ t, hcubeRR_actId k hk t = ac (si_idxL nx i0 t) := by
    intro t
    induction t with
    | zero =>
      apply Fin.ext
      show 0 % k = (ac i0).val
      rw [hac0, Nat.zero_mod]
    | succ t ih =>
      have h1 := congrArg Fin.val ih
      apply Fin.ext
      show (t + 1) % k = (ac (nx (si_idxL nx i0 t))).val
      rw [(htab _).2.2.2.1, ← h1]
      exact (Nat.mod_add_mod t k 1).symm
  refine not_hSolves_of_never_gathered (si_mkExec hd hk _ u
    (fun t r => si_cN y a b e (orb (si_idxL nx i0 t) r))
    (fun t _ => si_frC a b e (fl (si_idxL nx i0 t))) rfl (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    exact si_step u y hab hae hbe cc cv ans hrule (orb (si_idxL nx i0 t)) (ac (si_idxL nx i0 t))
      (fl (si_idxL nx i0 t)) (cls (si_idxL nx i0 t)) (orb (nx (si_idxL nx i0 t))
        (ac (si_idxL nx i0 t))) (orb (si_idxL nx i0 (t + 1))) (htab _).1 (htab _).2.1
      (htab _).2.2.1
  · obtain ⟨r, hr⟩ := (htab (si_idxL nx i0 t)).2.2.2.2
    exact hr (si_cN_inj y hab hae hbe (hg r _))

/-! ## 4. The canonical views and the two runs -/

/-- The path `x, y, z` (`x = a`, `z = b`). -/
def si_ccC : Fin 3 → SV := ![(true, false, false), (false, false, false), (false, true, false)]

/-- The nice star `x, z, w` (`w = e`). -/
def si_ccL : Fin 3 → SV := ![(true, false, false), (false, true, false), (false, false, true)]

/-- The classes: `0` the centre of the path, `1` an endpoint, `2` a leaf of the star. -/
def si_ccT : Fin 3 → Fin 3 → SV := ![si_ccC, si_ccC, si_ccL]

/-- The observer's local word for each class: `000` (the centre `y`) for class `0`, `100` (the
node `x`) for classes `1` (endpoint of the path) and `2` (leaf of the star). -/
def si_cvT : Fin 3 → SV := ![(false, false, false), (true, false, false), (true, false, false)]

/-- The answers: the centre along `e`, the endpoint stays, the leaf answers `mL`. -/
def si_ansT (mL : Option (Fin 3)) : Fin 3 → Option (Fin 3) := ![some 2, none, mL]

/-- **The rule on the three canonical views.**  From the hypotheses of `path3_bad_starIn` read with
the frame `1` (`hE`: the endpoint `x` of the path `x, y, z` stays; `hC`: the centre `y` moves along
`e`; `hLm`: the leaf `x` of the star `x, z, w` answers `mL` coded on `a, b, e`), the rule's answer on
the canonical view of each class `j` (`si_ccT j`, observer `si_cvT j`, frame `si_frC a b e 0 = 1`)
is `si_ansT mL j` read through `si_crd a b e`; this is the hypothesis `hrule` of `si_lasso`. -/
theorem si_rules (u : HRule) {d : ℕ} (y : SWd d) (a b e : Fin d) (mL : Option (Fin 3))
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hLm : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) =
      mL.map (si_crd a b e)) :
    ∀ j, u.move d (hview .none (fun r => si_cN y a b e (si_ccT j r))
      (si_cN y a b e (si_cvT j)) (si_frC a b e 0)) = (si_ansT mL j).map (si_crd a b e) := by
  have hcC : (fun r => si_cN y a b e (si_ccC r)) = ![flipR y a, y, flipR y b] := by
    funext r
    fin_cases r
    · exact si_cNa y a b e
    · exact si_cN0 y a b e
    · exact si_cNb y a b e
  have hcL : (fun r => si_cN y a b e (si_ccL r)) = ![flipR y a, flipR y b, flipR y e] := by
    funext r
    fin_cases r
    · exact si_cNa y a b e
    · exact si_cNb y a b e
    · exact si_cNe y a b e
  have hf0 : si_frC a b e 0 = 1 := rfl
  intro j
  fin_cases j
  · show u.move d (hview .none (fun r => si_cN y a b e (si_ccC r))
      (si_cN y a b e (false, false, false)) (si_frC a b e 0)) = some e
    rw [hcC, si_cN0, hf0]; exact hC
  · show u.move d (hview .none (fun r => si_cN y a b e (si_ccC r))
      (si_cN y a b e (true, false, false)) (si_frC a b e 0)) = none
    rw [hcC, si_cNa, hf0]; exact hE
  · show u.move d (hview .none (fun r => si_cN y a b e (si_ccL r))
      (si_cN y a b e (true, false, false)) (si_frC a b e 0)) = mL.map (si_crd a b e)
    rw [hcL, si_cNa, hf0]; exact hLm

/-- The start: robots `0, 1, 2` on `y, z, x`. -/
def si_st : Fin 3 → SV := ![(false, false, false), (false, true, false), (true, false, false)]

/-- The run of a leaf that stays: the frozen star. -/
def si_orbN : Fin 4 → Fin 3 → SV :=
  ![si_st, ![(false, false, true), (false, true, false), (true, false, false)],
    ![(false, false, true), (false, true, false), (true, false, false)],
    ![(false, false, true), (false, true, false), (true, false, false)]]
/-- The successor of each state of the frozen-star lasso: `0 → 1 → 2 → 3 → 1`. -/
def si_nxN : Fin 4 → Fin 4 := ![1, 2, 3, 1]
/-- The robot activated in each state of the frozen-star lasso (round robin `0, 1, 2`). -/
def si_acN : Fin 4 → Fin 3 := ![0, 1, 2, 0]
/-- The class of the active robot's view in each state of the frozen-star lasso: first the
centre of the path (class `0`), then always a leaf of the star (class `2`). -/
def si_clsN : Fin 4 → Fin 3 := ![0, 2, 2, 2]
/-- The adversary's frame (index into `si_frC`) for the active robot in each state of the
frozen-star lasso, chosen so that its view is the canonical view of its class. -/
def si_flN : Fin 4 → Fin 6 := ![0, 1, 0, 2]

/-- The run of a leaf that moves to the centre: period 12. -/
def si_orbS : Fin 12 → Fin 3 → SV :=
  ![si_st,
    ![(false, false, true), (false, true, false), (true, false, false)],
    ![(false, false, true), (false, false, false), (true, false, false)],
    ![(false, false, true), (false, false, false), (true, false, false)],
    ![(false, false, true), (false, false, false), (true, false, false)],
    ![(false, false, true), (false, true, false), (true, false, false)],
    ![(false, false, true), (false, true, false), (false, false, false)],
    ![(false, false, true), (false, true, false), (false, false, false)],
    ![(false, false, true), (false, true, false), (false, false, false)],
    ![(false, false, true), (false, true, false), (true, false, false)],
    ![(false, false, false), (false, true, false), (true, false, false)],
    ![(false, false, false), (false, true, false), (true, false, false)]]
/-- The successor of each state of the period-12 lasso (a cycle back to the start `0`). -/
def si_nxS : Fin 12 → Fin 12 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]
/-- The robot activated in each state of the period-12 lasso (round robin `0, 1, 2`). -/
def si_acS : Fin 12 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
/-- The class of the active robot's view in each state of the period-12 lasso: centre of the
path (`0`), leaf of the star (`2`), then the two endpoints of the new path (`1`), and again. -/
def si_clsS : Fin 12 → Fin 3 := ![0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1]
/-- The adversary's frame (index into `si_frC`) for the active robot in each state of the
period-12 lasso, chosen so that its view is the canonical view of its class. -/
def si_flS : Fin 12 → Fin 6 := ![0, 1, 3, 4, 3, 0, 2, 5, 2, 2, 1, 0]

/-- The frozen-star lasso satisfies the table conditions `SiTabOk` in all 4 states when the leaf
stays (`si_ansT none`); checked by `decide +kernel`. -/
theorem si_tabN : ∀ i, SiTabOk si_ccT si_cvT (si_ansT none) si_orbN si_nxN si_acN si_clsN si_flN i := by
  decide +kernel

/-- The period-12 lasso satisfies the table conditions `SiTabOk` in all 12 states when the leaf
moves to the centre (`si_ansT (some 0)`: along `a`, from `x = flipR y a` onto `y`); checked by
`decide +kernel`. -/
theorem si_tabS :
    ∀ i, SiTabOk si_ccT si_cvT (si_ansT (some 0)) si_orbS si_nxS si_acS si_clsS si_flS i := by
  decide +kernel

/-- **The star leaf stays or moves back to the centre: a `P₃` placement is not gathered**
([Cicerone2025Gathering] Corollary 1 p.8, one case of the rule).  On `Q_d` take the path
`x = flipR y a`, `y`, `z = flipR y b` (`a ≠ b`) and a third coordinate `e ∉ {a, b}`.  With the
frame `1`: the endpoint `x` stays (`hE`), the centre `y` moves along `e` (`hC`), and a leaf `x` of
the star `x, z, w = flipR y e` stays or moves along `a` onto the centre `y` (`hL`).  Then the
placement of three robots on `y, z, x` (robots `0, 1, 2`) occupies exactly the three nodes of the
path and the rule does not solve it: round robin `0, 1, 2` with the frames `si_flN` (leaf stays,
4-state lasso `si_tabN`) or `si_flS` (leaf returns, 12-state lasso `si_tabS`) is never gathered.
The hypothesis `hA` (two adjacent robots: the robot at `y` moves along `a`) is part of the
interface of the parent `path3_bad_centreOut` and is not used here. -/
theorem path3_bad_starIn (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = none ∨
      u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some a) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have _hA := hA
  have hae : a ≠ e := fun h => hea h.symm
  have hbe : b ≠ e := fun h => heb h.symm
  refine ⟨3, by norm_num, fun r => si_cN y a b e (si_st r), ?_, ⟨2, si_cNa y a b e⟩,
    ⟨0, si_cN0 y a b e⟩, ⟨1, si_cNb y a b e⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl (si_cN0 y a b e))
    · exact Or.inr (Or.inr (si_cNb y a b e))
    · exact Or.inl (si_cNa y a b e)
  · rcases hL with hL | hL
    · exact si_lasso u hd (by norm_num) y hab hae hbe si_ccT si_cvT (si_ansT none)
        (si_rules u y a b e none hE hC hL) si_orbN si_nxN si_acN si_clsN si_flN 0 rfl si_tabN
    · exact si_lasso u hd (by norm_num) y hab hae hbe si_ccT si_cvT (si_ansT (some 0))
        (si_rules u y a b e (some 0) hE hC hL) si_orbS si_nxS si_acS si_clsS si_flS 0 rfl
        si_tabS

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarIn
