module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers08
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SwFlipCn
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SwCnEq
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SwCnInj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SwEmbCrd

@[expose] public section

/-!
# Hypercubes, round robin: a P3, star leaf beside a leaf, `w` leaves the cube, the robot at `e` in `T` moves onto the robot at `ae`; in the distance-4 pair every robot stays

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1857 (`path3_bad_starSideWOutTOnto`, `HypercubeUPath3StarSideWOutTOnto.lean`).  After the
run `y, x, z, y` in round robin the occupancy is the pair `P = flipR (flipR y a) e` (two robots) and
`R = flipR (flipR y b) i`, at distance 4.  `hD` is the answer of the robot at `P` in `{P, R}`
(frame `1`): in the distance-4 pair every robot stays.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_starSideWOutTOntoDStay` | PROVED |

Proof.  Robots `0` (Y) on `y`, `1` (X) on `x`, `2` (Z) on `z`, round robin `0, 1, 2`, in the
4-cube spanned at `y` by `a, b, e, i` (`sw_cN`), frames `1` and `swap b e` (`sw_frC`).  Y moves
along `e` (`hC`), X along `e` (`hL`, frame `1`, or `swap b e` when `j = b`), Z along `i` (`hW`,
frame `1`), Y along `a` onto X (`hT`, frame `1`).  The occupancy is now `{P, R}`; every robot
(at `P` or at `R`, frame `1`, the set of differences being `{0, a+b+e+i}` in both cases) sees the
view of `hD` and stays: a lasso with a 3-round cycle (`sw_tabB`, `sw_tabE`), never gathered.
The 4-cube toolkit (§1-§3) is copied from `HypercubeUPath3StarSideWOutTStayXStay.lean` §1-§3
(itself generalising `HypercubeUPath3StarSideWSide.lean`).  `hA` and `hE` are not used.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWOutTOntoDStay

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08.Cube4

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


/-! ## 2. The 4-cube spanned at `y` by `a, b, e, i` -/


/-- The adversary's frames: `1` and `swap b e`. -/
def sw_frC {d : ℕ} (b e : Fin d) : Fin 2 → Equiv.Perm (Fin d) := ![1, Equiv.swap b e]

/-- The frame `f` sends the coordinate `m` to the coordinate `sw_img f m`. -/
def sw_img : Fin 2 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3]]

/-- The local frame word of a difference `u` through the frame `f`. -/
def sw_pv (f : Fin 2) (u : SV) : SV :=
  (sw_vc u (sw_img f 0), sw_vc u (sw_img f 1), sw_vc u (sw_img f 2), sw_vc u (sw_img f 3))

/-- Distinct coordinates. -/
structure SwNe {d : ℕ} (a b e i : Fin d) : Prop where
  ab : a ≠ b
  ae : a ≠ e
  ai : a ≠ i
  be : b ≠ e
  bi : b ≠ i
  ei : e ≠ i

/-- On the coordinate `m` of the 4-cube (distinct `a, b, e, i`), the embedding of `u` reads the
bit `m` of `u`. -/
theorem sw_emb_crd {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i)
    (u : SV) (m : Fin 4) : sw_emb a b e i u (sw_crd a b e i m) = sw_vc u m :=
  SwEmbCrd.sw_emb_crd_of_ne h.ab h.ae h.ai h.be h.bi h.ei u m

/-- Off the coordinates `a, b, e, i`, every embedded local word is `false`. -/
theorem sw_emb_other {d : ℕ} {a b e i l : Fin d} (h1 : l ≠ a) (h2 : l ≠ b) (h3 : l ≠ e)
    (h4 : l ≠ i) (u : SV) : sw_emb a b e i u l = false := by
  simp [sw_emb, h1, h2, h3, h4]

/-- The embedding of the unit local word `c` is the unit word of the coordinate `sw_crd a b e i c`. -/
theorem sw_emb_unit {d : ℕ} (a b e i : Fin d) (c : Fin 4) (l : Fin d) :
    sw_emb a b e i (sw_unitV c) l = decide (l = sw_crd a b e i c) := by
  fin_cases c <;> simp [sw_emb, sw_unitV, sw_crd] <;> congr

/-- The adversary's frame `f` sends the coordinate `m` of the 4-cube to the coordinate
`sw_img f m` (`swap b e` exchanges `b` and `e` and fixes `a` and `i`). -/
theorem sw_frC_crd {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i)
    (f : Fin 2) (m : Fin 4) : sw_frC b e f (sw_crd a b e i m) = sw_crd a b e i (sw_img f m) := by
  have := h.ab; have := h.ae; have := h.ai; have := h.be; have := h.bi; have := h.ei
  fin_cases f <;> fin_cases m <;>
    simp [sw_frC, sw_crd, sw_img, Equiv.swap_apply_of_ne_of_ne, *, Ne.symm h.bi, Ne.symm h.ei]

/-- Both frames fix every coordinate other than `b` and `e`. -/
theorem sw_frC_other {d : ℕ} {b e : Fin d} (f : Fin 2) (j : Fin d) (h2 : j ≠ b)
    (h3 : j ≠ e) : sw_frC b e f j = j := by
  fin_cases f <;> simp [sw_frC, Equiv.swap_apply_of_ne_of_ne, h2, h3]

/-- `sw_emb_perm` on one coordinate of the 4-cube. -/
theorem sw_emb_perm_crd {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i)
    (f : Fin 2) (u : SV) (m : Fin 4) :
    sw_emb a b e i u (sw_frC b e f (sw_crd a b e i m)) =
      sw_emb a b e i (sw_pv f u) (sw_crd a b e i m) := by
  rw [sw_frC_crd h, sw_emb_crd h, sw_emb_crd h]
  fin_cases m <;> rfl

/-- A frame permutes the local coordinates. -/
theorem sw_emb_perm {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i)
    (f : Fin 2) (u : SV) (j : Fin d) :
    sw_emb a b e i u (sw_frC b e f j) = sw_emb a b e i (sw_pv f u) j := by
  by_cases ha : j = a
  · rw [ha]; exact sw_emb_perm_crd h f u 0
  · by_cases hb : j = b
    · rw [hb]; exact sw_emb_perm_crd h f u 1
    · by_cases he : j = e
      · rw [he]; exact sw_emb_perm_crd h f u 2
      · by_cases hi : j = i
        · rw [hi]; exact sw_emb_perm_crd h f u 3
        · rw [sw_frC_other f j hb he, sw_emb_other ha hb he hi, sw_emb_other ha hb he hi]

/-- The frame word of the node `w` seen from the node `v` of the 4-cube with the frame `f` is the
embedding of the permuted difference `sw_pv f (v ⊕ w)`. -/
theorem sw_D_cube {d : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (f : Fin 2) (v w : SV) :
    (fun j => xor (sw_cN y a b e i v (sw_frC b e f j)) (sw_cN y a b e i w (sw_frC b e f j))) =
      sw_emb a b e i (sw_pv f (sw_vx v w)) := by
  funext j
  rw [← sw_emb_perm h f (sw_vx v w) j, sw_emb_vx]
  exact bool_xor_xor_cancel_left _ _ _

/-- A frame word `ζ` of the robot at `v` (frame `f`) is occupied iff `ζ` embeds one of the permuted
differences `sw_pv f (v ⊕ s r)` of the robots `s r`. -/
theorem sw_occ_iff {d k : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (s : Fin k → SV) (v : SV) (f : Fin 2) (ζ : SWd d) :
    (∃ r, sw_cN y a b e i (s r) = hframe (sw_cN y a b e i v) (sw_frC b e f) ζ) ↔
      ∃ q, (∃ r, sw_pv f (sw_vx v (s r)) = q) ∧ sw_emb a b e i q = ζ := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨_, ⟨r, rfl⟩, ?_⟩
    rw [← sw_D_cube y h f v (s r)]
    exact (eq_hframe_iff _ _ _ _).1 hr
  · rintro ⟨q, ⟨r, rfl⟩, hq⟩
    refine ⟨r, (eq_hframe_iff _ _ _ _).2 ?_⟩
    rw [sw_D_cube y h f v (s r)]
    exact hq

/-- **Two views in the 4-cube agree when their permuted sets of differences agree.** -/
theorem sw_view_cube {d k k' : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (s : Fin k → SV) (s' : Fin k' → SV) (v v' : SV) (f f' : Fin 2)
    (H : ∀ q : SV, (∃ r, sw_pv f (sw_vx v (s r)) = q) ↔ (∃ r, sw_pv f' (sw_vx v' (s' r)) = q)) :
    hview .none (fun r => sw_cN y a b e i (s r)) (sw_cN y a b e i v) (sw_frC b e f) =
      hview .none (fun r => sw_cN y a b e i (s' r)) (sw_cN y a b e i v') (sw_frC b e f') := by
  funext ζ
  rw [hview_none_eq_ite, hview_none_eq_ite]
  exact if_congr ((sw_occ_iff y h s v f ζ).trans
    ((exists_congr fun q => and_congr (H q) Iff.rfl).trans
      (sw_occ_iff y h s' v' f' ζ).symm)) rfl rfl

/-- Flipping the coordinate `c` of the 4-cube at the node `v` gives the node `v ⊕ unit c`. -/
theorem sw_flip_cN {d : ℕ} (y : SWd d) (a b e i : Fin d) (v : SV) (c : Fin 4) :
    flipR (sw_cN y a b e i v) (sw_crd a b e i c) = sw_cN y a b e i (sw_vx v (sw_unitV c)) := by
  exact SwFlipCn.flip_cN y a b e i v c

/-- The move along a coordinate of the 4-cube, read in the frame `f`. -/
theorem sw_dest {d : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (v : SV) (f : Fin 2) (m : Fin 4) :
    hdest (sw_cN y a b e i v) (sw_frC b e f) (some (sw_crd a b e i m)) =
      sw_cN y a b e i (sw_vx v (sw_unitV (sw_img f m))) := by
  show hframe _ _ (unitW _) = _
  rw [hframe_unitW_eq_flipR, sw_frC_crd h]
  exact sw_flip_cN y a b e i v (sw_img f m)

/-- Distinct local words give distinct nodes of `Q_d` (the coordinates `a, b, e, i` are
distinct). Used in `sw_lasso` to show that a configuration with two distinct local words is not
gathered. -/
theorem sw_cN_inj {d : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    {v w : SV} (hvw : sw_cN y a b e i v = sw_cN y a b e i w) : v = w := by
  exact SwCnInj.sw_cN_inj_of_crd y (sw_emb_crd h) hvw

/-! ## 3. Lassos of runs in the 4-cube -/

/-- The destination `w` of a robot at `v` with the frame `f` on the coded answer `m`. -/
def sw_destOk : Option (Fin 4) → Fin 2 → SV → SV → Bool
  | none, _, v, w => decide (w = v)
  | some m, f, v, w => decide (w = sw_vx v (sw_unitV (sw_img f m)))

/-- One round in the 4-cube. -/
theorem sw_step {d k M : ℕ} (u : HRule) (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV)
    (ans : Fin M → Option (Fin 4))
    (hrule : ∀ j, u.move d (hview .none (fun r => sw_cN y a b e i (cc j r))
      (sw_cN y a b e i (cv j)) (sw_frC b e 0)) = (ans j).map (sw_crd a b e i))
    (s : Fin k → SV) (act : Fin k) (f : Fin 2) (j : Fin M) (w : SV) (s' : Fin k → SV)
    (hocc : ∀ q, (∃ r, sw_pv f (sw_vx (s act) (s r)) = q) ↔
      (∃ r, sw_pv 0 (sw_vx (cv j) (cc j r)) = q))
    (hw : sw_destOk (ans j) f (s act) w = true) (hs' : Function.update s act w = s') :
    (fun r => sw_cN y a b e i (s' r)) = Function.update (fun r => sw_cN y a b e i (s r)) act
      (hdest (sw_cN y a b e i (s act)) (sw_frC b e f) (u.move d (hview .none
        (fun r => sw_cN y a b e i (s r)) (sw_cN y a b e i (s act)) (sw_frC b e f)))) := by
  rw [sw_view_cube y h s (cc j) (s act) (cv j) f 0 hocc, hrule j, ← hs']
  generalize ans j = m at hw ⊢
  cases m with
  | none =>
    have hw' : w = s act := by simpa [sw_destOk] using hw
    subst hw'
    funext r
    by_cases hr : r = act
    · subst hr; simp [hdest]
    · simp [Function.update_of_ne hr]
  | some m =>
    have hw' : w = sw_vx (s act) (sw_unitV (sw_img f m)) := by simpa [sw_destOk] using hw
    change _ = Function.update (fun r => sw_cN y a b e i (s r)) act
      (hdest (sw_cN y a b e i (s act)) (sw_frC b e f) (some (sw_crd a b e i m)))
    rw [sw_dest y h, ← hw']
    funext r
    by_cases hr : r = act
    · subst hr; simp
    · simp [Function.update_of_ne hr]

/-- The table conditions of a lasso at the state `i`. -/
abbrev SwTabOk {k N M : ℕ} (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV)
    (ans : Fin M → Option (Fin 4)) (orb : Fin N → Fin k → SV) (nx : Fin N → Fin N)
    (ac : Fin N → Fin k) (cls : Fin N → Fin M) (fl : Fin N → Fin 2) (i : Fin N) : Prop :=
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
    {a b e i : Fin d} (h : SwNe a b e i)
    (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV) (ans : Fin M → Option (Fin 4))
    (hrule : ∀ j, u.move d (hview .none (fun r => sw_cN y a b e i (cc j r))
      (sw_cN y a b e i (cv j)) (sw_frC b e 0)) = (ans j).map (sw_crd a b e i))
    (orb : Fin N → Fin k → SV) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin M) (fl : Fin N → Fin 2) (i0 : Fin N) (hac0 : (ac i0).val = 0)
    (htab : ∀ i, SwTabOk cc cv ans orb nx ac cls fl i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => sw_cN y a b e i (orb i0 r)⟩ := by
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
    (fun t r => sw_cN y a b e i (orb (sw_idxL nx i0 t) r))
    (fun t _ => sw_frC b e (fl (sw_idxL nx i0 t))) rfl (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    exact sw_step u y h cc cv ans hrule (orb (sw_idxL nx i0 t)) (ac (sw_idxL nx i0 t))
      (fl (sw_idxL nx i0 t)) (cls (sw_idxL nx i0 t)) (orb (nx (sw_idxL nx i0 t))
        (ac (sw_idxL nx i0 t))) (orb (sw_idxL nx i0 (t + 1))) (htab _).1 (htab _).2.1
      (htab _).2.2.1
  · obtain ⟨r, hr⟩ := (htab (sw_idxL nx i0 t)).2.2.2.2
    exact hr (sw_cN_inj y h (hg r _))

/-! ## 4. The canonical views and the runs -/

/-- The words of the 4-cube used by the run, as nodes of `Q_d`. -/
theorem sw_cN_eq {d : ℕ} (y : SWd d) (a b e i : Fin d) :
    sw_cN y a b e i (false, false, false, false) = y ∧
    sw_cN y a b e i (true, false, false, false) = flipR y a ∧
    sw_cN y a b e i (false, true, false, false) = flipR y b ∧
    sw_cN y a b e i (false, false, true, false) = flipR y e ∧
    sw_cN y a b e i (true, true, false, false) = flipR (flipR y a) b ∧
    sw_cN y a b e i (true, false, true, false) = flipR (flipR y a) e ∧
    sw_cN y a b e i (false, true, false, true) = flipR (flipR y b) i := by
  exact SwCnEq.sw_cN_eq y a b e i

/-- The path `x, y, z` (`x = a`, `z = b`). -/
def sw_ccC : Fin 3 → SV :=
  ![(true, false, false, false), (false, false, false, false), (false, true, false, false)]

/-- The nice star `x, z, w` (`w = e`). -/
def sw_ccL : Fin 3 → SV :=
  ![(true, false, false, false), (false, true, false, false), (false, false, true, false)]

/-- `Q1 = {p = ab, z = b, w = e}`. -/
def sw_ccW : Fin 3 → SV :=
  ![(true, true, false, false), (false, true, false, false), (false, false, true, false)]

/-- `T = {e, ae, bi}`. -/
def sw_ccT : Fin 3 → SV :=
  ![(false, false, true, false), (true, false, true, false), (false, true, false, true)]

/-- The distance-4 pair `{P = ae, R = bi}` (as three robots, `P` twice). -/
def sw_ccD : Fin 3 → SV :=
  ![(true, false, true, false), (false, true, false, true), (true, false, true, false)]

/-- The distance-4 pair `{P, R}` as two robots (the configuration of `hD`). -/
def sw_ccD2 : Fin 2 → SV :=
  ![(true, false, true, false), (false, true, false, true)]

/-- The classes: `0` the centre of the path, `1` a leaf of the star, `2` the robot at `w` in
`Q1`, `3` the robot at `e` in `T`, `4` the robot at `P` in the pair. -/
def sw_cc : Fin 5 → Fin 3 → SV := ![sw_ccC, sw_ccL, sw_ccW, sw_ccT, sw_ccD]

/-- The node of the robot whose view defines each class: `0` at `y`, `1` at `x = a`, `2` at
`w = e`, `3` at `e`, `4` at `P = ae`. -/
def sw_cv : Fin 5 → SV :=
  ![(false, false, false, false), (true, false, false, false), (false, false, true, false),
    (false, false, true, false), (true, false, true, false)]

/-- The answers: the centre along `e`, the leaf `mL`, `w` along `i`, `T`'s robot at `e` along
`a`, the pair stays. -/
def sw_ans (mL : Option (Fin 4)) : Fin 5 → Option (Fin 4) :=
  ![some 2, mL, some 3, some 0, none]

/-- **The rule on the five canonical views.** From the hypotheses `hC`, `hL` (in the coded form
`hLm`, answer `mL`), `hW`, `hT` and `hD`, all read with the frame `1`, the rule answers `sw_ans mL`
on the classes `sw_cc`/`sw_cv`. For the class `4` the three-robot configuration `sw_ccD` (`P` twice)
has the same view as the two-robot configuration `sw_ccD2` of `hD` (no multiplicity detection). -/
theorem sw_rules (u : HRule) {d : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (mL : Option (Fin 4))
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hLm : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) =
      mL.map (sw_crd a b e i))
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = some i)
    (hT : u.move d (hview .none ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i] (flipR y e) 1) = some a)
    (hD : u.move d (hview .none ![flipR (flipR y a) e, flipR (flipR y b) i] (flipR (flipR y a) e) 1) = none) :
    ∀ j, u.move d (hview .none (fun r => sw_cN y a b e i (sw_cc j r))
      (sw_cN y a b e i (sw_cv j)) (sw_frC b e 0)) = (sw_ans mL j).map (sw_crd a b e i) := by
  obtain ⟨h0, ha, hb, he, hab, hae, hbi⟩ := sw_cN_eq y a b e i
  have hcC : (fun r => sw_cN y a b e i (sw_ccC r)) = ![flipR y a, y, flipR y b] := by
    funext r; fin_cases r
    · exact ha
    · exact h0
    · exact hb
  have hcL : (fun r => sw_cN y a b e i (sw_ccL r)) = ![flipR y a, flipR y b, flipR y e] := by
    funext r; fin_cases r
    · exact ha
    · exact hb
    · exact he
  have hcW : (fun r => sw_cN y a b e i (sw_ccW r)) =
      ![flipR (flipR y a) b, flipR y b, flipR y e] := by
    funext r; fin_cases r
    · exact hab
    · exact hb
    · exact he
  have hcT : (fun r => sw_cN y a b e i (sw_ccT r)) =
      ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i] := by
    funext r; fin_cases r
    · exact he
    · exact hae
    · exact hbi
  have hcD : (fun r => sw_cN y a b e i (sw_ccD2 r)) =
      ![flipR (flipR y a) e, flipR (flipR y b) i] := by
    funext r; fin_cases r
    · exact hae
    · exact hbi
  have hf0 : sw_frC b e 0 = 1 := rfl
  intro j
  fin_cases j
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccC r))
      (sw_cN y a b e i (false, false, false, false)) (sw_frC b e 0)) = some e
    rw [hcC, h0, hf0]; exact hC
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccL r))
      (sw_cN y a b e i (true, false, false, false)) (sw_frC b e 0)) = mL.map (sw_crd a b e i)
    rw [hcL, ha, hf0]; exact hLm
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccW r))
      (sw_cN y a b e i (false, false, true, false)) (sw_frC b e 0)) = some i
    rw [hcW, he, hf0]; exact hW
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccT r))
      (sw_cN y a b e i (false, false, true, false)) (sw_frC b e 0)) = some a
    rw [hcT, he, hf0]; exact hT
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccD r))
      (sw_cN y a b e i (true, false, true, false)) (sw_frC b e 0)) = none
    rw [sw_view_cube y h sw_ccD sw_ccD2 (true, false, true, false) (true, false, true, false) 0 0
      (by decide), hcD, hae, hf0]; exact hD

/-- The start: robots `0, 1, 2` (Y, X, Z) on `y, x, z`. -/
def sw_st : Fin 3 → SV :=
  ![(false, false, false, false), (true, false, false, false), (false, true, false, false)]

/-- Robots Y, X on `P = ae`, Z on `R = bi`. -/
def sw_ccP : Fin 3 → SV :=
  ![(true, false, true, false), (true, false, true, false), (false, true, false, true)]

/-- The run up to `T`, Y onto X, then the pair for ever. -/
def sw_orb : Fin 7 → Fin 3 → SV :=
  ![sw_st,
    ![(false, false, true, false), (true, false, false, false), (false, true, false, false)],
    ![(false, false, true, false), (true, false, true, false), (false, true, false, false)],
    sw_ccT, sw_ccP, sw_ccP, sw_ccP]
/-- The robot activated at each state of the lasso: the round robin `0, 1, 2`. -/
def sw_ac : Fin 7 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0]
/-- The next state: `0 → 1 → 2 → 3 → 4 → 5 → 6 → 4`, a lasso with a 3-round cycle on the pair. -/
def sw_nx : Fin 7 → Fin 7 := ![1, 2, 3, 4, 5, 6, 4]
/-- The class of the view of the active robot at each state (`4`: a robot of the pair `{P, R}`). -/
def sw_cls : Fin 7 → Fin 5 := ![0, 1, 2, 3, 4, 4, 4]
/-- Frames: `swap b e` for the leaf when it answers `b`. -/
def sw_flB : Fin 7 → Fin 2 := ![0, 1, 0, 0, 0, 0, 0]
/-- Frames: `1` throughout, used when the leaf answers `e`. -/
def sw_flE : Fin 7 → Fin 2 := ![0, 0, 0, 0, 0, 0, 0]

/-- The table conditions of the lasso when the star leaf answers `b` (`mL = some 1`), with the frame
`swap b e` for the leaf (`sw_flB`), checked by `decide +kernel`. -/
theorem sw_tabB : ∀ j, SwTabOk sw_cc sw_cv (sw_ans (some 1)) sw_orb sw_nx sw_ac
    sw_cls sw_flB j := by
  decide +kernel

/-- The table conditions of the lasso when the star leaf answers `e` (`mL = some 2`), with the frame
`1` throughout (`sw_flE`), checked by `decide +kernel`. -/
theorem sw_tabE : ∀ j, SwTabOk sw_cc sw_cv (sw_ans (some 2)) sw_orb sw_nx sw_ac
    sw_cls sw_flE j := by
  decide +kernel

/-- Case of `path3_bad_starSideWOutTOnto`: in the distance-4 pair every robot stays. -/
theorem path3_bad_starSideWOutTOntoDStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (j : Fin d) (hj : j = b ∨ j = e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some j)
    (i : Fin d) (hia : i ≠ a) (hib : i ≠ b) (hie : i ≠ e)
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = some i)
    (hT : u.move d (hview .none ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i] (flipR y e) 1) = some a)
    (hD : u.move d (hview .none ![flipR (flipR y a) e, flipR (flipR y b) i] (flipR (flipR y a) e) 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have h : SwNe a b e i := ⟨hab, fun h => hea h.symm, fun h => hia h.symm,
    fun h => heb h.symm, fun h => hib h.symm, fun h => hie h.symm⟩
  obtain ⟨h0, ha, hb, -, -, -, -⟩ := sw_cN_eq y a b e i
  refine ⟨3, by norm_num, fun r => sw_cN y a b e i (sw_orb 0 r), ?_, ⟨1, ha⟩,
    ⟨0, h0⟩, ⟨2, hb⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl h0)
    · exact Or.inl ha
    · exact Or.inr (Or.inr hb)
  · rcases hj with hj | hj <;> rw [hj] at hL
    · exact sw_lasso u hd (by norm_num) y h sw_cc sw_cv (sw_ans (some 1))
        (sw_rules u y h (some 1) hC hL hW hT hD) sw_orb sw_nx sw_ac sw_cls sw_flB 0 rfl sw_tabB
    · exact sw_lasso u hd (by norm_num) y h sw_cc sw_cv (sw_ans (some 2))
        (sw_rules u y h (some 2) hC hL hW hT hD) sw_orb sw_nx sw_ac sw_cls sw_flE 0 rfl sw_tabE

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWOutTOntoDStay
