module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers08
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SwFlipCn
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SwCnEq
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SwCnInj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SwEmbCrd

@[expose] public section

/-!
# Hypercubes, round robin: a P3, star leaf beside a leaf, `w` leaves the cube, in `T` the robot at `e` stays and the robot at `a + e` moves onto it; in the pair `{e, b + i}` (distance `3`) the robot at `b + i` moves along `m` toward the other node (`m ∈ {b, e, i}`)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #2149 (`path3_bad_starSideWOutTStayXOnto`, `HypercubeUPath3StarSideWOutTStayXOnto.lean`).
The run `y, x, z` in round robin reaches `T = {flipR y e, flipR (flipR y a) e, flipR (flipR y b) i}`;
the robot at `flipR y e` stays (`hT`), the robot at `flipR (flipR y a) e` moves along `a` onto it
(`hX`), giving the pair `{flipR y e (2 robots), flipR (flipR y b) i}`.  `hZ` is the answer of the
robot at `flipR (flipR y b) i` in that pair (frame `1`): it moves along `m` toward the other node (`m ∈ {b, e, i}`).

Use a four-coordinate lasso when the distance-two answer stays or moves toward the other node.
When it moves away, choose frames that keep the occupied nodes outside every single edge.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_starSideWOutTStayXOntoZToward` | PROVED (this case of the rule) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWOutTStayXOntoZToward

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


/-- A frame is specified by a list of transpositions of local coordinates. -/
abbrev ZTFrame := List (Fin 4 × Fin 4)

/-- Build the permutation of `Fin d` coded by a frame word `f : ZTFrame`: `[]` gives the identity `1`, and `(j, k) :: f` gives `(sw_frC a b e i f).trans (Equiv.swap (sw_crd a b e i j) (sw_crd a b e i k))`, the recursive permutation followed by the swap of the embedded coordinates `sw_crd a b e i j` and `sw_crd a b e i k`. -/
def sw_frC {d : ℕ} (a b e i : Fin d) : ZTFrame → Equiv.Perm (Fin d)
  | [] => 1
  | (j, k) :: f => (sw_frC a b e i f).trans (Equiv.swap (sw_crd a b e i j) (sw_crd a b e i k))

/-- The local-coordinate permutation induced by a frame word `f : ZTFrame`: `[]` fixes `m`, and `(j, k) :: f` sends `m` to `Equiv.swap j k (sw_img f m)`, swapping the local coordinates `j` and `k` after the action of `f`. -/
def sw_img : ZTFrame → Fin 4 → Fin 4
  | [], m => m
  | (j, k) :: f, m => Equiv.swap j k (sw_img f m)

/-- The local frame word of a difference `u` through the frame `f`. -/
def sw_pv (f : ZTFrame) (u : SV) : SV :=
  (sw_vc u (sw_img f 0), sw_vc u (sw_img f 1), sw_vc u (sw_img f 2), sw_vc u (sw_img f 3))

/-- Distinct coordinates. -/
structure SwNe {d : ℕ} (a b e i : Fin d) : Prop where
  ab : a ≠ b
  ae : a ≠ e
  ai : a ≠ i
  be : b ≠ e
  bi : b ≠ i
  ei : e ≠ i

/-- Given pairwise distinct coordinates `h : SwNe a b e i`, the embedding `sw_emb a b e i u` at the `m`-th coordinate `sw_crd a b e i m` equals the `m`-th local bit `sw_vc u m` of `u`. -/
theorem sw_emb_crd {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i)
    (u : SV) (m : Fin 4) : sw_emb a b e i u (sw_crd a b e i m) = sw_vc u m :=
  SwEmbCrd.sw_emb_crd_of_ne h.ab h.ae h.ai h.be h.bi h.ei u m

/-- If `l` differs from all four coordinates `a`, `b`, `e`, `i` (hypotheses `h1 : l ≠ a`, `h2 : l ≠ b`, `h3 : l ≠ e`, `h4 : l ≠ i`), then the embedding `sw_emb a b e i u` is `false` at `l`. -/
theorem sw_emb_other {d : ℕ} {a b e i l : Fin d} (h1 : l ≠ a) (h2 : l ≠ b) (h3 : l ≠ e)
    (h4 : l ≠ i) (u : SV) : sw_emb a b e i u l = false := by
  simp [sw_emb, h1, h2, h3, h4]

/-- The embedding of the `c`-th unit word `sw_unitV c` is the indicator of the `c`-th embedded coordinate: `sw_emb a b e i (sw_unitV c) l = decide (l = sw_crd a b e i c)`. -/
theorem sw_emb_unit {d : ℕ} (a b e i : Fin d) (c : Fin 4) (l : Fin d) :
    sw_emb a b e i (sw_unitV c) l = decide (l = sw_crd a b e i c) := by
  fin_cases c <;> simp [sw_emb, sw_unitV, sw_crd] <;> congr

/-- When the four coordinates are pairwise distinct (`h : SwNe a b e i`), the coordinate map `sw_crd a b e i : Fin 4 → Fin d` is injective. -/
theorem sw_crd_inj {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i) :
    Function.Injective (sw_crd a b e i) := by
  intro j k
  have := h.ab; have := h.ae; have := h.ai; have := h.be; have := h.bi; have := h.ei
  fin_cases j <;> fin_cases k <;>
    simp [sw_crd, *, Ne.symm h.ab, Ne.symm h.ae, Ne.symm h.ai, Ne.symm h.be, Ne.symm h.bi,
      Ne.symm h.ei]

/-- For pairwise distinct `h : SwNe a b e i`, the frame permutation `sw_frC a b e i f` acts on the embedded coordinate `sw_crd a b e i m` by permuting local indices: it sends it to `sw_crd a b e i (sw_img f m)`. -/
theorem sw_frC_crd {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i)
    (f : ZTFrame) (m : Fin 4) : sw_frC a b e i f (sw_crd a b e i m) = sw_crd a b e i (sw_img f m) := by
  induction f with
  | nil => rfl
  | cons jk f ih =>
    obtain ⟨j, k⟩ := jk
    simp only [sw_frC, sw_img, Equiv.trans_apply, ih]
    by_cases hj : sw_img f m = j
    · rw [hj, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hk : sw_img f m = k
      · rw [hk, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hj hk,
          Equiv.swap_apply_of_ne_of_ne (fun H => hj (sw_crd_inj h H)) (fun H => hk (sw_crd_inj h H))]

/-- A frame permutation fixes every coordinate outside the four embedded ones: if `h : ∀ m, j ≠ sw_crd a b e i m`, then `sw_frC a b e i f j = j`. -/
theorem sw_frC_other {d : ℕ} {a b e i : Fin d} (f : ZTFrame) (j : Fin d)
    (h : ∀ m, j ≠ sw_crd a b e i m) : sw_frC a b e i f j = j := by
  induction f with
  | nil => rfl
  | cons jk f ih =>
    obtain ⟨p, q⟩ := jk
    simp only [sw_frC, Equiv.trans_apply, ih, Equiv.swap_apply_of_ne_of_ne (h p) (h q)]

/-- Pulling a frame back permutes local bits: for pairwise distinct `h : SwNe a b e i`, the bit of `u` at the permuted coordinate `sw_frC a b e i f (sw_crd a b e i m)` equals the bit of the permuted word `sw_pv f u` at `sw_crd a b e i m`. -/
theorem sw_emb_perm_crd {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i)
    (f : ZTFrame) (u : SV) (m : Fin 4) :
    sw_emb a b e i u (sw_frC a b e i f (sw_crd a b e i m)) =
      sw_emb a b e i (sw_pv f u) (sw_crd a b e i m) := by
  rw [sw_frC_crd h, sw_emb_crd h, sw_emb_crd h]
  fin_cases m <;> rfl

/-- A frame permutes the local coordinates. -/
theorem sw_emb_perm {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i)
    (f : ZTFrame) (u : SV) (j : Fin d) :
    sw_emb a b e i u (sw_frC a b e i f j) = sw_emb a b e i (sw_pv f u) j := by
  by_cases ha : j = a
  · rw [ha]; exact sw_emb_perm_crd h f u 0
  · by_cases hb : j = b
    · rw [hb]; exact sw_emb_perm_crd h f u 1
    · by_cases he : j = e
      · rw [he]; exact sw_emb_perm_crd h f u 2
      · by_cases hi : j = i
        · rw [hi]; exact sw_emb_perm_crd h f u 3
        · have H : ∀ m, j ≠ sw_crd a b e i m := by
            intro m
            fin_cases m
            · exact ha
            · exact hb
            · exact he
            · exact hi
          rw [sw_frC_other f j H, sw_emb_other ha hb he hi, sw_emb_other ha hb he hi]

/-- For pairwise distinct `h : SwNe a b e i`, the two nodes `sw_cN y a b e i v` and `sw_cN y a b e i w` of the 4-cube, read after the frame `sw_frC a b e i f`, differ exactly at the embedding of the permuted difference `sw_pv f (sw_vx v w)`. -/
theorem sw_D_cube {d : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (f : ZTFrame) (v w : SV) :
    (fun j => xor (sw_cN y a b e i v (sw_frC a b e i f j)) (sw_cN y a b e i w (sw_frC a b e i f j))) =
      sw_emb a b e i (sw_pv f (sw_vx v w)) := by
  funext j
  rw [← sw_emb_perm h f (sw_vx v w) j, sw_emb_vx]
  exact bool_xor_xor_cancel_left _ _ _

/-- Occupancy seen from `sw_cN y a b e i v` in the frame `sw_frC a b e i f`: under pairwise distinct `h : SwNe a b e i`, some `r` has `sw_cN y a b e i (s r) = hframe (sw_cN y a b e i v) (sw_frC a b e i f) ζ` if and only if `ζ = sw_emb a b e i q` for some permuted difference `q = sw_pv f (sw_vx v (s r))`. -/
theorem sw_occ_iff {d k : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (s : Fin k → SV) (v : SV) (f : ZTFrame) (ζ : SWd d) :
    (∃ r, sw_cN y a b e i (s r) = hframe (sw_cN y a b e i v) (sw_frC a b e i f) ζ) ↔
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
    (s : Fin k → SV) (s' : Fin k' → SV) (v v' : SV) (f f' : ZTFrame)
    (H : ∀ q : SV, (∃ r, sw_pv f (sw_vx v (s r)) = q) ↔ (∃ r, sw_pv f' (sw_vx v' (s' r)) = q)) :
    hview .none (fun r => sw_cN y a b e i (s r)) (sw_cN y a b e i v) (sw_frC a b e i f) =
      hview .none (fun r => sw_cN y a b e i (s' r)) (sw_cN y a b e i v') (sw_frC a b e i f') := by
  funext ζ
  rw [hview_none_eq_ite, hview_none_eq_ite]
  exact if_congr ((sw_occ_iff y h s v f ζ).trans
    ((exists_congr fun q => and_congr (H q) Iff.rfl).trans
      (sw_occ_iff y h s' v' f' ζ).symm)) rfl rfl

/-- Flipping the `c`-th embedded coordinate of a node of the 4-cube adds the `c`-th unit word: `flipR (sw_cN y a b e i v) (sw_crd a b e i c) = sw_cN y a b e i (sw_vx v (sw_unitV c))`. -/
theorem sw_flip_cN {d : ℕ} (y : SWd d) (a b e i : Fin d) (v : SV) (c : Fin 4) :
    flipR (sw_cN y a b e i v) (sw_crd a b e i c) = sw_cN y a b e i (sw_vx v (sw_unitV c)) := by
  exact SwFlipCn.flip_cN y a b e i v c

/-- The move along a coordinate of the 4-cube, read in the frame `f`. -/
theorem sw_dest {d : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (v : SV) (f : ZTFrame) (m : Fin 4) :
    hdest (sw_cN y a b e i v) (sw_frC a b e i f) (some (sw_crd a b e i m)) =
      sw_cN y a b e i (sw_vx v (sw_unitV (sw_img f m))) := by
  show hframe _ _ (unitW _) = _
  rw [hframe_unitW_eq_flipR, sw_frC_crd h]
  exact sw_flip_cN y a b e i v (sw_img f m)

/-- If the four coordinates `a`, `b`, `e` and `i` are pairwise distinct (`h : SwNe a b e i`),
the embedding `sw_cN y a b e i` is injective on local words: if `sw_cN y a b e i v` and
`sw_cN y a b e i w` are the same node of `Q_d`, then `v = w`. -/
theorem sw_cN_inj {d : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    {v w : SV} (hvw : sw_cN y a b e i v = sw_cN y a b e i w) : v = w := by
  exact SwCnInj.sw_cN_inj_of_crd y (sw_emb_crd h) hvw

/-! ## 3. Lassos of runs in the 4-cube -/

/-- The destination `w` of a robot at `v` with the frame `f` on the coded answer `m`. -/
def sw_destOk : Option (Fin 4) → ZTFrame → SV → SV → Bool
  | none, _, v, w => decide (w = v)
  | some m, f, v, w => decide (w = sw_vx v (sw_unitV (sw_img f m)))

/-- One round in the 4-cube. -/
theorem sw_step {d k M : ℕ} (u : HRule) (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV)
    (ans : Fin M → Option (Fin 4))
    (hrule : ∀ j, u.move d (hview .none (fun r => sw_cN y a b e i (cc j r))
      (sw_cN y a b e i (cv j)) (sw_frC a b e i [])) = (ans j).map (sw_crd a b e i))
    (s : Fin k → SV) (act : Fin k) (f : ZTFrame) (j : Fin M) (w : SV) (s' : Fin k → SV)
    (hocc : ∀ q, (∃ r, sw_pv f (sw_vx (s act) (s r)) = q) ↔
      (∃ r, sw_pv [] (sw_vx (cv j) (cc j r)) = q))
    (hw : sw_destOk (ans j) f (s act) w = true) (hs' : Function.update s act w = s') :
    (fun r => sw_cN y a b e i (s' r)) = Function.update (fun r => sw_cN y a b e i (s r)) act
      (hdest (sw_cN y a b e i (s act)) (sw_frC a b e i f) (u.move d (hview .none
        (fun r => sw_cN y a b e i (s r)) (sw_cN y a b e i (s act)) (sw_frC a b e i f)))) := by
  rw [sw_view_cube y h s (cc j) (s act) (cv j) f [] hocc, hrule j, ← hs']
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
      (hdest (sw_cN y a b e i (s act)) (sw_frC a b e i f) (some (sw_crd a b e i m)))
    rw [sw_dest y h, ← hw']
    funext r
    by_cases hr : r = act
    · subst hr; simp
    · simp [Function.update_of_ne hr]

/-- The table conditions of a lasso at the state `i`. -/
abbrev SwTabOk {k N M : ℕ} (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV)
    (ans : Fin M → Option (Fin 4)) (orb : Fin N → Fin k → SV) (nx : Fin N → Fin N)
    (ac : Fin N → Fin k) (cls : Fin N → Fin M) (fl : Fin N → ZTFrame) (i : Fin N) : Prop :=
  (∀ q, (∃ r, sw_pv (fl i) (sw_vx (orb i (ac i)) (orb i r)) = q) ↔
      (∃ r, sw_pv [] (sw_vx (cv (cls i)) (cc (cls i) r)) = q)) ∧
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
      (sw_cN y a b e i (cv j)) (sw_frC a b e i [])) = (ans j).map (sw_crd a b e i))
    (orb : Fin N → Fin k → SV) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin M) (fl : Fin N → ZTFrame) (i0 : Fin N) (hac0 : (ac i0).val = 0)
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
    (fun t _ => sw_frC a b e i (fl (sw_idxL nx i0 t))) rfl (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    exact sw_step u y h cc cv ans hrule (orb (sw_idxL nx i0 t)) (ac (sw_idxL nx i0 t))
      (fl (sw_idxL nx i0 t)) (cls (sw_idxL nx i0 t)) (orb (nx (sw_idxL nx i0 t))
        (ac (sw_idxL nx i0 t))) (orb (sw_idxL nx i0 (t + 1))) (htab _).1 (htab _).2.1
      (htab _).2.2.1
  · obtain ⟨r, hr⟩ := (htab (sw_idxL nx i0 t)).2.2.2.2
    exact hr (sw_cN_inj y h (hg r _))

/-! ## 4. The canonical views and the run -/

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

/-- `P = {e, e, bi}`: X has moved onto Y. -/
def sw_ccP : Fin 3 → SV :=
  ![(false, false, true, false), (false, false, true, false), (false, true, false, true)]

/-- The pair `{e, bi}` at distance `3`. -/
def sw_ccQ : Fin 2 → SV :=
  ![(false, false, true, false), (false, true, false, true)]

/-- The distance-two pair, with two robots at `e`. -/
def sw_ccD : Fin 3 → SV :=
  ![(false, false, true, false), (false, false, true, false), (false, true, false, false)]

/-- The configuration table for the eight stages of the prefix run, indexed by `Fin 8`:
the stages are, in order, `sw_ccC`, `sw_ccL`, `sw_ccW`, `sw_ccT`, `sw_ccT`, `sw_ccP`,
`sw_ccD` and `sw_ccC`. Each entry is a function `Fin 3 → SV` giving the three robots'
local words. -/
def sw_cc : Fin 8 → Fin 3 → SV :=
  ![sw_ccC, sw_ccL, sw_ccW, sw_ccT, sw_ccT, sw_ccP, sw_ccD, sw_ccC]

/-- The acting robot's local word at each of the eight stages indexed by `Fin 8`:
`(false, false, false, false)`, `(true, false, false, false)`, `(false, false, true, false)`,
`(false, false, true, false)`, `(true, false, true, false)`, `(false, true, false, true)`,
`(false, false, true, false)` and `(true, false, false, false)`. -/
def sw_cv : Fin 8 → SV :=
  ![(false, false, false, false), (true, false, false, false), (false, false, true, false),
    (false, false, true, false), (true, false, true, false), (false, true, false, true),
    (false, false, true, false), (true, false, false, false)]

/-- The coded answer, as a local coordinate or `none` for staying, at each of the eight
stages indexed by `Fin 8`: `some 2`, `some mL`, `some 3`, `none`, `some 0`, `some mZ`,
`mD` and `none`. Here `mL` is the star-leaf answer, `mZ` the answer in the distance-three
pair, and `mD` the answer in the distance-two pair. -/
def sw_ans (mL mZ : Fin 4) (mD : Option (Fin 4)) : Fin 8 → Option (Fin 4) :=
  ![some 2, some mL, some 3, none, some 0, some mZ, mD, none]

/-- The rule `u`'s answers on the eight stages of `sw_cc`/`sw_cv`, in the identity frame.
The hypotheses give `u.move` on eight concrete views, one per stage: `hC` at `y` in `sw_ccC`,
`hLm` at `flipR y a` in `sw_ccL`, `hW` at `flipR y e` in `sw_ccW`, `hT` at `flipR y e` in
`sw_ccT`, `hX` at `flipR (flipR y a) e` in `sw_ccT`, `hZ` at `flipR (flipR y b) i` in the
distance-three pair, `hD` at `flipR y e` in the distance-two pair, and `hE` at `flipR y a` in
`sw_ccC`. The conclusion states that for every `j : Fin 8`, `u.move` on the view of
`sw_cc j` from `sw_cv j`, placed in `Q_d` by `sw_cN y a b e i`, is
`(sw_ans mL mZ mD j).map (sw_crd a b e i)`. -/
theorem sw_rules (u : HRule) {d : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (mL mZ : Fin 4) (mD : Option (Fin 4))
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hLm : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) =
      some (sw_crd a b e i mL))
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = some i)
    (hT : u.move d (hview .none ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i] (flipR y e) 1) = none)
    (hX : u.move d (hview .none ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i] (flipR (flipR y a) e) 1) = some a)
    (hZ : u.move d (hview .none ![flipR y e, flipR (flipR y b) i] (flipR (flipR y b) i) 1) =
      some (sw_crd a b e i mZ))
    (hD : u.move d (hview .none ![flipR y e, flipR y b] (flipR y e) 1) = mD.map (sw_crd a b e i))
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none) :
    ∀ j, u.move d (hview .none (fun r => sw_cN y a b e i (sw_cc j r))
      (sw_cN y a b e i (sw_cv j)) (sw_frC a b e i [])) = (sw_ans mL mZ mD j).map (sw_crd a b e i) := by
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
  have hcQ : (fun r => sw_cN y a b e i (sw_ccQ r)) = ![flipR y e, flipR (flipR y b) i] := by
    funext r; fin_cases r
    · exact he
    · exact hbi
  have hPQ : hview .none (fun r => sw_cN y a b e i (sw_ccP r))
      (sw_cN y a b e i (false, true, false, true)) (sw_frC a b e i []) =
      hview .none (fun r => sw_cN y a b e i (sw_ccQ r))
      (sw_cN y a b e i (false, true, false, true)) (sw_frC a b e i []) :=
    sw_view_cube y h sw_ccP sw_ccQ _ _ [] [] (by decide)
  have hf0 : sw_frC a b e i [] = 1 := rfl
  intro j
  fin_cases j
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccC r))
      (sw_cN y a b e i (false, false, false, false)) (sw_frC a b e i [])) = some e
    rw [hcC, h0, hf0]; exact hC
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccL r))
      (sw_cN y a b e i (true, false, false, false)) (sw_frC a b e i [])) = some (sw_crd a b e i mL)
    rw [hcL, ha, hf0]; exact hLm
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccW r))
      (sw_cN y a b e i (false, false, true, false)) (sw_frC a b e i [])) = some i
    rw [hcW, he, hf0]; exact hW
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccT r))
      (sw_cN y a b e i (false, false, true, false)) (sw_frC a b e i [])) = none
    rw [hcT, he, hf0]; exact hT
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccT r))
      (sw_cN y a b e i (true, false, true, false)) (sw_frC a b e i [])) = some a
    rw [hcT, hae, hf0]; exact hX
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccP r))
      (sw_cN y a b e i (false, true, false, true)) (sw_frC a b e i [])) = some (sw_crd a b e i mZ)
    rw [hPQ, hcQ, hbi, hf0]; exact hZ

  · have hv : hview .none (fun r => sw_cN y a b e i (sw_ccD r))
        (sw_cN y a b e i (false, false, true, false)) (sw_frC a b e i []) =
        hview .none (fun r => sw_cN y a b e i (![sw_ccD 0, sw_ccD 2] r : SV))
        (sw_cN y a b e i (false, false, true, false)) (sw_frC a b e i []) :=
      sw_view_cube y h sw_ccD ![sw_ccD 0, sw_ccD 2] _ _ [] [] (by decide)
    have hpair : (fun r : Fin 2 => sw_cN y a b e i (![sw_ccD 0, sw_ccD 2] r : SV)) =
        ![flipR y e, flipR y b] := by
      funext r; fin_cases r
      · exact he
      · exact hb
    show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccD r))
      (sw_cN y a b e i (false, false, true, false)) (sw_frC a b e i [])) = mD.map (sw_crd a b e i)
    rw [hv, hpair, he, hf0]
    exact hD
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccC r))
      (sw_cN y a b e i (true, false, false, false)) (sw_frC a b e i [])) = none
    rw [hcC, ha, hf0]
    exact hE


/-- The initial configuration, in round-robin order. -/
def zt_start : Fin 3 → SV :=
  ![(false, false, false, false), (true, false, false, false), (false, true, false, false)]

/-- Positions before each of the first six activations. -/
def zt_prefix : Fin 6 → Fin 3 → SV :=
  ![zt_start,
    ![(false, false, true, false), (true, false, false, false), (false, true, false, false)],
    ![(false, false, true, false), (true, false, true, false), (false, true, false, false)],
    sw_ccT, sw_ccT, sw_ccP]

/-- The local coordinate `![1, 2] j` for `j : Fin 2`: the two possible star-leaf answers,
local coordinates `1` and `2`. -/
def zt_leaf (j : Fin 2) : Fin 4 := ![1, 2] j
/-- The local coordinate `![1, 2, 3] m` for `m : Fin 3`: the three coordinates `1`, `2`
and `3`, the possible answers moving toward the other node of the distance-three pair. -/
def zt_toward (m : Fin 3) : Fin 4 := ![1, 2, 3] m

/-- Send the star leaf's answer to coordinate `e`. -/
def zt_leafFrame (j : Fin 2) : ZTFrame := [(zt_leaf j, 2)]

/-- Send the distance-three answer to coordinate `i`. -/
def zt_pairFrame (m : Fin 3) : ZTFrame := [(zt_toward m, 3)]

/-- The nine-stage orbit when the distance-two answer stays (`none`): for `t.val < 6` it
is the prefix `zt_prefix ⟨t.val, h⟩`, and for `t.val ≥ 6` it is constantly the
distance-two configuration `sw_ccD`. -/
def zt_stayOrbit (t : Fin 9) : Fin 3 → SV :=
  if h : t.val < 6 then zt_prefix ⟨t.val, h⟩ else sw_ccD

/-- The successor stage for `zt_stayOrbit`: `![1, 2, 3, 4, 5, 6, 7, 8, 6]`, advancing
through `0, …, 8` and then returning from stage `8` to stage `6`, so stages `6, 7, 8`
form a loop. -/
def zt_stayNext : Fin 9 → Fin 9 := ![1, 2, 3, 4, 5, 6, 7, 8, 6]
/-- The active robot at each stage of `zt_stayOrbit`, in round-robin order:
`![0, 1, 2, 0, 1, 2, 0, 1, 2]`. -/
def zt_stayAct : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]
/-- The index into the `sw_cc`/`sw_cv`/`sw_ans` tables for each stage of
`zt_stayOrbit`: `![0, 1, 2, 3, 4, 5, 6, 6, 6]`, so the looping stages `6, 7, 8` all
use table row `6`, the distance-two pair with answer `none`. -/
def zt_stayClass : Fin 9 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 6, 6]
/-- The adversary frame at each stage of `zt_stayOrbit`: the identity frame `[]` at
every stage except stage `1`, which uses `zt_leafFrame j`, and stage `5`, which uses
`zt_pairFrame m`. -/
def zt_stayFrame (j : Fin 2) (m : Fin 3) : Fin 9 → ZTFrame :=
  ![[], zt_leafFrame j, [], [], [], zt_pairFrame m, [], [], []]

theorem zt_stayCheck (j : Fin 2) (m : Fin 3) :
    ∀ t, SwTabOk sw_cc sw_cv (sw_ans (zt_leaf j) (zt_toward m) none) zt_stayOrbit
      zt_stayNext zt_stayAct zt_stayClass (zt_stayFrame j m) t := by
  fin_cases j <;> fin_cases m <;> decide +kernel

/-- The nine-state continuation from `e,e,b`, then its image under the swap of `a` and `e`. -/
def zt_midOrbit (t : Fin 24) : Fin 3 → SV :=
  if h : t.val < 6 then zt_prefix ⟨t.val, h⟩ else
    (![sw_ccD,
      ![(false, false, false, false), (false, false, true, false), (false, true, false, false)],
      ![(false, false, false, false), (false, false, true, false), (false, true, false, false)],
      ![(false, false, false, false), (false, false, true, false), (false, true, false, false)],
      ![(true, false, false, false), (false, false, true, false), (false, true, false, false)],
      ![(true, false, false, false), (true, false, true, false), (false, true, false, false)],
      ![(true, false, false, false), (true, false, true, false), (false, true, false, true)],
      ![(true, false, false, false), (true, false, true, false), (false, true, false, true)],
      ![(true, false, false, false), (true, false, false, false), (false, true, false, true)],
      ![(true, false, false, false), (true, false, false, false), (false, true, false, false)],
      zt_start, zt_start, zt_start,
      ![(false, false, true, false), (true, false, false, false), (false, true, false, false)],
      ![(false, false, true, false), (true, false, true, false), (false, true, false, false)],
      sw_ccT, sw_ccT, sw_ccP] : Fin 18 → Fin 3 → SV) ⟨t.val - 6, by omega⟩

def zt_midNext : Fin 24 → Fin 24 :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 6]

def zt_midAct (t : Fin 24) : Fin 3 := ⟨t.val % 3, Nat.mod_lt _ (by decide)⟩

def zt_midClass : Fin 24 → Fin 8 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 7, 0, 1, 2, 3, 4, 5, 6, 7, 7, 0, 1, 2, 3, 4, 5]

def zt_midTail (j n : Fin 2) (m : Fin 3) : Fin 9 → ZTFrame :=
  ![[(zt_leaf n, 2)], [(0, 2)], [(0, 2), (0, 1)], [(0, 2)], (0, 2) :: zt_leafFrame j,
    [(0, 2), (1, 2)], [(0, 2)], [(0, 2)], (0, 2) :: zt_pairFrame m]

def zt_midFrame (j n : Fin 2) (m : Fin 3) (t : Fin 24) : ZTFrame :=
  if h : t.val < 6 then
    (![[], zt_leafFrame j, [], [], [], zt_pairFrame m] : Fin 6 → ZTFrame) ⟨t.val, h⟩
  else if h : t.val < 15 then zt_midTail j n m ⟨t.val - 6, by omega⟩
  else (0, 2) :: zt_midTail j n m ⟨t.val - 15, by omega⟩

theorem zt_midCheck (j n : Fin 2) (m : Fin 3) :
    ∀ t, SwTabOk sw_cc sw_cv (sw_ans (zt_leaf j) (zt_toward m) (some (zt_leaf n))) zt_midOrbit
      zt_midNext zt_midAct zt_midClass (zt_midFrame j n m) t := by
  fin_cases j <;> fin_cases n <;> fin_cases m <;> decide +kernel

/-- The stationary and midpoint continuations use the same three-robot start and prefix. -/
theorem zt_threeRobots (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : SWd d) {a b e i : Fin d}
    (h : SwNe a b e i) (j : Fin 2) (m : Fin 3) (n : Option (Fin 2))
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) =
      some (sw_crd a b e i (zt_leaf j)))
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = some i)
    (hT : u.move d (hview .none ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i] (flipR y e) 1) = none)
    (hX : u.move d (hview .none ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i] (flipR (flipR y a) e) 1) = some a)
    (hZ : u.move d (hview .none ![flipR y e, flipR (flipR y b) i] (flipR (flipR y b) i) 1) =
      some (sw_crd a b e i (zt_toward m)))
    (hD : u.move d (hview .none ![flipR y e, flipR y b] (flipR y e) 1) =
      n.map (fun n => sw_crd a b e i (zt_leaf n)))
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none) :
    ¬ hSolves Models.axes_hypercube_rr u
      ⟨d, hd, 3, by decide, fun r => sw_cN y a b e i (zt_start r)⟩ := by
  cases n with
  | none =>
    exact sw_lasso u hd (by decide) y h sw_cc sw_cv (sw_ans (zt_leaf j) (zt_toward m) none)
      (sw_rules u y h (zt_leaf j) (zt_toward m) none hC hL hW hT hX hZ hD hE)
      zt_stayOrbit zt_stayNext zt_stayAct zt_stayClass (zt_stayFrame j m) 0 rfl (zt_stayCheck j m)
  | some n =>
    exact sw_lasso u hd (by decide) y h sw_cc sw_cv (sw_ans (zt_leaf j) (zt_toward m) (some (zt_leaf n)))
      (sw_rules u y h (zt_leaf j) (zt_toward m) (some (zt_leaf n)) hC hL hW hT hX hZ hD hE)
      zt_midOrbit zt_midNext zt_midAct zt_midClass (zt_midFrame j n m) 0 rfl (zt_midCheck j n m)


/-- The occupied nodes do not fit in any single edge. -/
def zt_edgeFree {d k : ℕ} (c : Fin k → SWd d) : Prop :=
  ∀ v l, ¬ ∀ r, c r = v ∨ c r = flipR v l

theorem zt_flipSame {d : ℕ} (p : SWd d) (l : Fin d) :
    flipR (flipR p l) l = p := by
  funext j
  unfold flipR
  cases p j <;> cases decide (j = l) <;> rfl

theorem zt_flipAt {d : ℕ} (p : SWd d) (l : Fin d) : flipR p l l = !p l := by
  simp [flipR]

theorem zt_flipElse {d : ℕ} (p : SWd d) {j l : Fin d} (h : j ≠ l) :
    flipR p l j = p j := by
  simp [flipR, h]

theorem zt_edgeDiff {d : ℕ} {p q v : SWd d} {l j : Fin d}
    (hp : p = v ∨ p = flipR v l) (hq : q = v ∨ q = flipR v l)
    (hd : p j ≠ q j) : j = l := by
  by_contra h
  have hv := zt_flipElse v h
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> apply hd <;>
    first | rfl | exact hv | exact hv.symm

theorem zt_twoDiff {d : ℕ} (p : SWd d) {a b : Fin d} (hab : a ≠ b) :
    p a ≠ flipR (flipR p a) b a ∧ p b ≠ flipR (flipR p a) b b := by
  rw [zt_flipElse (flipR p a) hab, zt_flipAt p a, zt_flipAt (flipR p a) b,
    zt_flipElse p hab.symm]
  constructor <;> first | cases p a <;> decide | cases p b <;> decide

theorem zt_frameCoords {d : ℕ} {a b s t : Fin d} (hab : a ≠ b) (hst : s ≠ t) :
    ∃ π : Equiv.Perm (Fin d), π a = s ∧ π b = t := by
  let f := Equiv.swap a s
  have ha : f a = s := Equiv.swap_apply_left _ _
  have hs : f b ≠ s := fun H => hab (f.injective (ha.trans H.symm))
  refine ⟨f.trans (Equiv.swap (f b) t), ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (f b) t (f a) = s
  rw [ha, Equiv.swap_apply_of_ne_of_ne hs.symm hst]

theorem zt_frameFlip {d : ℕ} (p w : SWd d) (π : Equiv.Perm (Fin d)) (l : Fin d) :
    hframe p π (flipR w l) = flipR (hframe p π w) (π l) := by
  funext j
  simp [hframe, flipR, Equiv.symm_apply_eq]

theorem zt_frameInjective {d : ℕ} (p : SWd d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (hframe p π) := by
  intro w z h
  exact ((eq_hframe_iff p (hframe p π w) π w).1 rfl).symm.trans
    ((eq_hframe_iff p (hframe p π w) π z).1 h)

/-- Matching lists of occupied frame words give the same view, even with towers. -/
theorem zt_viewMatch {d k k' M : ℕ} (c : Fin k → SWd d) (c' : Fin k' → SWd d)
    (p p' : SWd d) (π π' : Equiv.Perm (Fin d)) (w : Fin M → SWd d)
    (hc : ∀ x, (∃ r, c r = x) ↔ ∃ r, hframe p π (w r) = x)
    (hc' : ∀ x, (∃ r, c' r = x) ↔ ∃ r, hframe p' π' (w r) = x) :
    hview .none c p π = hview .none c' p' π' := by
  funext x
  rw [hview_none_eq_ite, hview_none_eq_ite]
  refine if_congr ((hc _).trans (Iff.trans ?_ (hc' _).symm)) rfl rfl
  simp only [(zt_frameInjective p π).eq_iff, (zt_frameInjective p' π').eq_iff]

theorem zt_occPair {d : ℕ} (p q x : SWd d) :
    (∃ r, (![p, q] : Fin 2 → SWd d) r = x) ↔ p = x ∨ q = x := by
  constructor
  · rintro ⟨r, hr⟩
    fin_cases r
    · exact Or.inl hr
    · exact Or.inr hr
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

theorem zt_occTriple {d : ℕ} (p q v x : SWd d) :
    (∃ r, (![p, q, v] : Fin 3 → SWd d) r = x) ↔ p = x ∨ q = x ∨ v = x := by
  constructor
  · rintro ⟨r, hr⟩
    fin_cases r
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr hr)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

theorem zt_occFrames {d : ℕ} (p x : SWd d) (π : Equiv.Perm (Fin d)) (a b : Fin d) :
    ((∃ r, hframe p π (![fun _ => false, flipR (fun _ => false) a,
        flipR (flipR (fun _ => false) a) b] r) = x) ↔
      p = x ∨ flipR p (π a) = x ∨ flipR (flipR p (π a)) (π b) = x) ∧
    ((∃ r, hframe p π (![fun _ => false, flipR (flipR (fun _ => false) a) b] r) = x) ↔
      p = x ∨ flipR (flipR p (π a)) (π b) = x) := by
  have h₃ : (fun r : Fin 3 => hframe p π (![fun _ => false, flipR (fun _ => false) a,
        flipR (flipR (fun _ => false) a) b] r)) =
      ![p, flipR p (π a), flipR (flipR p (π a)) (π b)] := by
    funext r
    fin_cases r <;> simp [zt_frameFlip, hframe_zero]
  have h₂ : (fun r : Fin 2 => hframe p π (![fun _ => false, flipR (flipR (fun _ => false) a) b] r)) =
      ![p, flipR (flipR p (π a)) (π b)] := by
    funext r
    fin_cases r <;> simp [zt_frameFlip, hframe_zero]
  exact ⟨(Iff.of_eq (congrArg (fun f => ∃ r, f r = x) h₃)).trans (zt_occTriple p _ _ x),
    (Iff.of_eq (congrArg (fun f => ∃ r, f r = x) h₂)).trans (zt_occPair p _ x)⟩

/-- A step that puts everybody on an edge comes from an endpoint of a P3 or a distance-two pair. -/
theorem zt_badMove {d k : ℕ} {c : Fin k → SWd d} (hc : zt_edgeFree c) (r : Fin k) (j : Fin d)
    (h : ¬ zt_edgeFree (Function.update c r (flipR (c r) j))) :
    ∃ l, j ≠ l ∧ (∃ s, s ≠ r ∧ c s = flipR (flipR (c r) j) l) ∧
      ∀ s, s ≠ r → c s = flipR (c r) j ∨ c s = flipR (flipR (c r) j) l := by
  classical
  unfold zt_edgeFree at h
  push Not at h
  obtain ⟨v, l, hv⟩ := h
  let p := c r
  let q := flipR p j
  have hq : q = v ∨ q = flipR v l := by simpa [q, p] using hv r
  have hs : ∀ s, s ≠ r → c s = q ∨ c s = flipR q l := by
    intro s hsr
    have hs' : c s = v ∨ c s = flipR v l := by
      simpa [Function.update_of_ne hsr] using hv s
    rcases hq with hq | hq
    · simpa [hq] using hs'
    · simpa [hq, zt_flipSame, or_comm] using hs'
  have hp : p ≠ flipR q l := by
    intro H
    apply hc q l
    intro s
    by_cases hsr : s = r
    · exact Or.inr (by simpa [hsr, p] using H)
    · exact hs s hsr
  have hjl : j ≠ l := by
    rintro rfl
    exact hp (zt_flipSame p j).symm
  have hh : ∃ s, s ≠ r ∧ c s = flipR q l := by
    by_contra H
    apply hc p j
    intro s
    by_cases hsr : s = r
    · exact Or.inl (by simp [hsr, p])
    · exact Or.inr ((hs s hsr).resolve_right (fun he => H ⟨s, hsr, he⟩))
  exact ⟨l, hjl, hh, hs⟩

/-- If a robot from a distance-two pair moves along a third coordinate, the two resulting
positions differ in that coordinate and one original coordinate. -/
theorem zt_awayGood {d k : ℕ} (c : Fin k → SWd d) (r s : Fin k) (hsr : s ≠ r)
    {j l n : Fin d} (hjl : j ≠ l) (hnj : n ≠ j) (hnl : n ≠ l)
    (hs : c s = flipR (flipR (c r) j) l) :
    zt_edgeFree (Function.update c r (flipR (c r) n)) := by
  intro v t hv
  have h₁ : flipR (c r) n = v ∨ flipR (c r) n = flipR v t := by simpa using hv r
  have h₂ : c s = v ∨ c s = flipR v t := by
    simpa [Function.update_of_ne hsr] using hv s
  have ha : flipR (c r) n j ≠ c s j := by
    rw [zt_flipElse _ hnj.symm, hs]
    exact (zt_twoDiff (c r) hjl).1
  have hb : flipR (c r) n l ≠ c s l := by
    rw [zt_flipElse _ hnl.symm, hs]
    exact (zt_twoDiff (c r) hjl).2
  exact hjl ((zt_edgeDiff h₁ h₂ ha).trans (zt_edgeDiff h₁ h₂ hb).symm)

def zt_update {d k : ℕ} (u : HRule) (c : Fin k → SWd d) (r : Fin k)
    (π : Equiv.Perm (Fin d)) : Fin k → SWd d :=
  Function.update c r (hdest (c r) π (u.move d (hview .none c (c r) π)))

/-- With stationary P3 endpoints and an outward distance-two answer, an adversary
can preserve the invariant at every activation. -/
theorem zt_preserve (u : HRule) {d k : ℕ} (y : SWd d) {a b e n : Fin d}
    (hab : a ≠ b) (heb : e ≠ b) (hne : n ≠ e) (hnb : n ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hD : u.move d (hview .none ![flipR y e, flipR y b] (flipR y e) 1) = some n)
    (c : Fin k → SWd d) (r : Fin k) (hc : zt_edgeFree c) :
    ∃ π, zt_edgeFree (zt_update u c r π) := by
  classical
  by_cases h : zt_edgeFree (zt_update u c r 1)
  · exact ⟨1, h⟩
  let p := c r
  cases hmove : u.move d (hview .none c p 1) with
  | none =>
    exact (h (by simpa [zt_update, p, hmove, hdest] using hc)).elim
  | some j =>
    have hbad : ¬ zt_edgeFree (Function.update c r (flipR p j)) := by
      simpa [zt_update, p, hmove, hdest, hframe_unitW_eq_flipR] using h
    obtain ⟨l, hjl, ⟨s, hsr, hs⟩, hrest⟩ := zt_badMove hc r j hbad
    let q := flipR p j
    let v := flipR q l
    by_cases hq : ∃ t, c t = q
    · obtain ⟨π, hπa, hπb⟩ := zt_frameCoords hab hjl
      have hcOcc (x : SWd d) : (∃ t, c t = x) ↔ p = x ∨ q = x ∨ v = x := by
        constructor
        · rintro ⟨t, ht⟩
          by_cases htr : t = r
          · exact Or.inl (by simpa [htr, p] using ht)
          · exact Or.inr ((hrest t htr).imp (fun H => H.symm.trans ht) (fun H => H.symm.trans ht))
        · rintro (hx | hx | hx)
          · exact ⟨r, hx⟩
          · obtain ⟨t, ht⟩ := hq
            exact ⟨t, ht.trans hx⟩
          · exact ⟨s, hs.trans hx⟩
      have hw (x : SWd d) := (zt_occFrames p x π a b).1
      have hw' (x : SWd d) := (zt_occFrames (flipR y a) x 1 a b).1
      have hviewEq : hview .none c p π = hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 := by
        refine zt_viewMatch c _ p _ π 1
          (![fun _ => false, flipR (fun _ => false) a, flipR (flipR (fun _ => false) a) b] : Fin 3 → SWd d)
          (fun x => (hcOcc x).trans ?_) (fun x => ?_)
        · simpa [q, v, hπa, hπb] using (hw x).symm
        · exact (zt_occTriple _ _ _ x).trans (by simpa [zt_flipSame] using (hw' x).symm)
      refine ⟨π, ?_⟩
      change zt_edgeFree (Function.update c r (hdest p π (u.move d (hview .none c p π))))
      simpa [hviewEq, hE, hdest, p] using hc
    · obtain ⟨π, hπe, hπb⟩ := zt_frameCoords heb hjl
      have hcOcc (x : SWd d) : (∃ t, c t = x) ↔ p = x ∨ v = x := by
        constructor
        · rintro ⟨t, ht⟩
          by_cases htr : t = r
          · exact Or.inl (by simpa [htr, p] using ht)
          · exact Or.inr (((hrest t htr).resolve_left (fun H => hq ⟨t, H⟩)).symm.trans ht)
        · rintro (hx | hx)
          · exact ⟨r, hx⟩
          · exact ⟨s, hs.trans hx⟩
      have hw (x : SWd d) := (zt_occFrames p x π e b).2
      have hw' (x : SWd d) := (zt_occFrames (flipR y e) x 1 e b).2
      have hviewEq : hview .none c p π = hview .none ![flipR y e, flipR y b] (flipR y e) 1 := by
        refine zt_viewMatch c _ p _ π 1
          (![fun _ => false, flipR (flipR (fun _ => false) e) b] : Fin 2 → SWd d)
          (fun x => (hcOcc x).trans ?_) (fun x => ?_)
        · simpa [q, v, hπe, hπb] using (hw x).symm
        · exact (zt_occPair _ _ x).trans (by simpa [zt_flipSame] using (hw' x).symm)
      have hπnj : π n ≠ j := fun H => hne (π.injective (H.trans hπe.symm))
      have hπnl : π n ≠ l := fun H => hnb (π.injective (H.trans hπb.symm))
      refine ⟨π, ?_⟩
      change zt_edgeFree (Function.update c r (hdest p π (u.move d (hview .none c p π))))
      simpa [hviewEq, hD, hdest, hframe_unitW_eq_flipR, p] using
        zt_awayGood c r s hsr hjl hπnj hπnl hs

theorem zt_awayRun (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : SWd d) {a b e i n : Fin d}
    (hab : a ≠ b) (heb : e ≠ b) (hne : n ≠ e) (hnb : n ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hD : u.move d (hview .none ![flipR y e, flipR y b] (flipR y e) 1) = some n) :
    ¬ hSolves Models.axes_hypercube_rr u
      ⟨d, hd, 3, by decide, fun r => sw_cN y a b e i (zt_start r)⟩ := by
  classical
  let st : Fin 3 → SWd d := fun r => sw_cN y a b e i (zt_start r)
  have hst : zt_edgeFree st := by
    intro v l h
    obtain ⟨_, ha, hb, _, _, _, _⟩ := sw_cN_eq y a b e i
    have ha' : st 1 = flipR y a := ha
    have hb' : st 2 = flipR y b := hb
    have h₁ : flipR y a = v ∨ flipR y a = flipR v l := by rw [← ha']; exact h 1
    have h₂ : flipR y b = v ∨ flipR y b = flipR v l := by rw [← hb']; exact h 2
    have hda : flipR y a a ≠ flipR y b a := by
      rw [zt_flipAt, zt_flipElse _ hab]
      cases y a <;> decide
    have hdb : flipR y a b ≠ flipR y b b := by
      rw [zt_flipAt, zt_flipElse _ hab.symm]
      cases y b <;> decide
    exact hab ((zt_edgeDiff h₁ h₂ hda).trans (zt_edgeDiff h₁ h₂ hdb).symm)
  let act := hcubeRR_actId 3 (by decide)
  let pick (c : {s : Fin 3 → SWd d // zt_edgeFree s}) (r : Fin 3) :=
    Classical.choose (zt_preserve u y hab heb hne hnb hE hD c.val r c.property)
  let run : ℕ → {s : Fin 3 → SWd d // zt_edgeFree s} :=
    Nat.rec ⟨st, hst⟩ (fun t c =>
      ⟨zt_update u c.val (act t) (pick c (act t)),
        Classical.choose_spec (zt_preserve u y hab heb hne hnb hE hD c.val (act t) c.property)⟩)
  refine not_hSolves_of_never_gathered (sw_mkExec hd (by decide) st u (fun t => (run t).val)
    (fun t r => pick (run t) r) rfl (fun _ => rfl)) (fun t H => ?_)
  let l : Fin d := ⟨0, hd⟩
  apply (run t).property ((run t).val 0) l
  exact fun r => Or.inl (H r 0)
/-- Case of `path3_bad_starSideWOutTStayXOnto`: the robot at `b + i` in the pair moves along `m` toward the other node (`m ∈ {b, e, i}`). -/
theorem path3_bad_starSideWOutTStayXOntoZToward (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (j : Fin d) (hj : j = b ∨ j = e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some j)
    (i : Fin d) (hia : i ≠ a) (hib : i ≠ b) (hie : i ≠ e)
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = some i)
    (hT : u.move d (hview .none ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i] (flipR y e) 1) = none)
    (hX : u.move d (hview .none ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i] (flipR (flipR y a) e) 1) = some a)
    (m : Fin d) (hm : m = b ∨ m = e ∨ m = i)
    (hZ : u.move d (hview .none ![flipR y e, flipR (flipR y b) i] (flipR (flipR y b) i) 1) = some m) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have _ := hA
  have h : SwNe a b e i := ⟨hab, hea.symm, hia.symm, heb.symm, hib.symm, hie.symm⟩
  obtain ⟨h0, ha, hb, _, _, _, _⟩ := sw_cN_eq y a b e i
  refine ⟨3, by decide, fun r => sw_cN y a b e i (zt_start r), ?_,
    ⟨1, ha⟩, ⟨0, h0⟩, ⟨2, hb⟩, ?_⟩
  · intro r
    fin_cases r
    · exact Or.inr (Or.inl h0)
    · exact Or.inl ha
    · exact Or.inr (Or.inr hb)
  · have hj' : ∃ j' : Fin 2, j = sw_crd a b e i (zt_leaf j') := by
      rcases hj with hj | hj
      · exact ⟨0, hj⟩
      · exact ⟨1, hj⟩
    have hm' : ∃ m' : Fin 3, m = sw_crd a b e i (zt_toward m') := by
      rcases hm with hm | hm | hm
      · exact ⟨0, hm⟩
      · exact ⟨1, hm⟩
      · exact ⟨2, hm⟩
    obtain ⟨j', hj'⟩ := hj'
    obtain ⟨m', hm'⟩ := hm'
    rw [hj'] at hL
    rw [hm'] at hZ
    cases hD : u.move d (hview .none ![flipR y e, flipR y b] (flipR y e) 1) with
    | none => exact zt_threeRobots u hd y h j' m' none hC hL hW hT hX hZ hD hE
    | some n =>
      by_cases hn : n = b ∨ n = e
      · have hn' : ∃ n' : Fin 2, n = sw_crd a b e i (zt_leaf n') := by
          rcases hn with hn | hn
          · exact ⟨0, hn⟩
          · exact ⟨1, hn⟩
        obtain ⟨n', hn'⟩ := hn'
        rw [hn'] at hD
        exact zt_threeRobots u hd y h j' m' (some n') hC hL hW hT hX hZ hD hE
      · exact zt_awayRun u (i := i) hd y hab heb (fun H => hn (Or.inr H))
          (fun H => hn (Or.inl H)) hE hD

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWOutTStayXOntoZToward
