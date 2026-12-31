module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers08
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SwFlipCn
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SwCnEq
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SwCnInj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SwEmbCrd

@[expose] public section

/-!
# Hypercubes, round robin: a P3, star leaf beside a leaf, `w` leaves the cube, the robot at `e` in `T` moves toward the far robot; the robot at `a + e` in `S` moves along `n ∈ {{a, e}}`, toward the robot at `y`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1858 (`path3_bad_starSideWOutTToward`, `HypercubeUPath3StarSideWOutTToward.lean`).  The
run `y, x, z` in round robin reaches `T = {flipR y e, flipR (flipR y a) e, flipR (flipR y b) i}`; the
robot at `flipR y e` moves along `m ∈ {b, e, i}` (`hT`), which the adversary realises as the move
along `e` (frame `swap m e`), giving `S = {y, flipR (flipR y a) e, flipR (flipR y b) i}`.  `hX` is the
answer of the robot at `flipR (flipR y a) e` in `S` (frame `1`): the robot at `a + e` in `S` moves along `n ∈ {{a, e}}`, toward the robot at `y`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_starSideWOutTTowardXToY` | PROVED (`sw_main`, a lasso run never gathered) |

Proof.  Robots `0` (Y) on `y`, `1` (X) on `x`, `2` (Z) on `z`, round robin `0, 1, 2`, in the
4-cube spanned at `y` by `a, b, e, i` (`sw_cN`); frames are products of swaps of `a, b, e, i`
(`sw_frL`).  Y moves along `e` (`hC`), X along `e` (`hL`, frame `1` or `swap b e`), Z along `i`
(`hW`), which gives `T`; Y moves back along `e` (`hT`, frame `swap m e`), which gives `S`.  X moves
along `e` to `a` (`hX`, frame `1` or `swap a e`, which fix X's view in `S`).  Now Z at `bi` sees
`{0, a}` as the robot at `w` sees `Q1` (`hW`) through the frame `swap e i`, and moves along `e` to
`bei`; Y at `0` sees `{0, a, bei}` as `T` (`hT`) and moves along `e`; X at `a` then sees
`{e, a, bei}` as `S` (`hX`).  This state is the state after round `3` translated by `e`, so the
run is a lasso of period `6` rounds (`sw_orb`, `sw_tab`, decided for each of the 12 answer
combinations), with three occupied nodes in every round.  `hA` and `hE` are not used.
The 4-cube toolkit (§1-§3) is copied from `HypercubeUPath3StarSideWOutTStayXToward.lean` §1-§3.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWOutTTowardXToY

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


/-- The swap of two local coordinates. -/
def sw_swF (p q c : Fin 4) : Fin 4 := if c = p then q else if c = q then p else c

/-- The image of a local coordinate under a product of swaps. -/
def sw_imgL : List (Fin 4 × Fin 4) → Fin 4 → Fin 4
  | [] => fun c => c
  | pq :: L => fun c => sw_swF pq.1 pq.2 (sw_imgL L c)

/-- The adversary's frames: products of swaps of the coordinates `a, b, e, i`. -/
def sw_frL {d : ℕ} (a b e i : Fin d) : List (Fin 4 × Fin 4) → Equiv.Perm (Fin d)
  | [] => 1
  | pq :: L => Equiv.swap (sw_crd a b e i pq.1) (sw_crd a b e i pq.2) * sw_frL a b e i L

/-- The local frame word of a difference `u` through the frame `f`. -/
def sw_pv (f : List (Fin 4 × Fin 4)) (u : SV) : SV :=
  (sw_vc u (sw_imgL f 0), sw_vc u (sw_imgL f 1), sw_vc u (sw_imgL f 2), sw_vc u (sw_imgL f 3))

/-- Distinct coordinates. -/
structure SwNe {d : ℕ} (a b e i : Fin d) : Prop where
  ab : a ≠ b
  ae : a ≠ e
  ai : a ≠ i
  be : b ≠ e
  bi : b ≠ i
  ei : e ≠ i

/-- At a coordinate `m` of the local word, under distinctness `h : SwNe a b e i`, the embedding `sw_emb a b e i u` takes the value `sw_vc u m` (the `m`-th coordinate of `u`, with `0 = a`, `1 = b`, `2 = e`, `3 = i`) at the global coordinate `sw_crd a b e i m`. -/
theorem sw_emb_crd {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i)
    (u : SV) (m : Fin 4) : sw_emb a b e i u (sw_crd a b e i m) = sw_vc u m :=
  SwEmbCrd.sw_emb_crd_of_ne h.ab h.ae h.ai h.be h.bi h.ei u m

/-- If `l` differs from each of `a`, `b`, `e` and `i` (hypotheses `h1` through `h4`), then `sw_emb a b e i u l = false` for every local word `u`: the embedding is supported only on the four spanning coordinates. -/
theorem sw_emb_other {d : ℕ} {a b e i l : Fin d} (h1 : l ≠ a) (h2 : l ≠ b) (h3 : l ≠ e)
    (h4 : l ≠ i) (u : SV) : sw_emb a b e i u l = false := by
  simp [sw_emb, h1, h2, h3, h4]

/-- The embedding of the unit local word `sw_unitV c` is `true` exactly at the global coordinate `sw_crd a b e i c` and `false` elsewhere, expressed as `decide (l = sw_crd a b e i c)`. No distinctness hypothesis is needed. -/
theorem sw_emb_unit {d : ℕ} (a b e i : Fin d) (c : Fin 4) (l : Fin d) :
    sw_emb a b e i (sw_unitV c) l = decide (l = sw_crd a b e i c) := by
  fin_cases c <;> simp [sw_emb, sw_unitV, sw_crd] <;> congr

/-- Under distinctness `h : SwNe a b e i`, `sw_crd a b e i` is injective: `sw_crd a b e i c = sw_crd a b e i c'` holds iff `c = c'`. -/
theorem sw_crd_inj {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i) (c c' : Fin 4) :
    sw_crd a b e i c = sw_crd a b e i c' ↔ c = c' := by
  have := h.ab; have := h.ae; have := h.ai; have := h.be; have := h.bi; have := h.ei
  fin_cases c <;> fin_cases c' <;>
    simp [sw_crd, *, Ne.symm h.ab, Ne.symm h.ae, Ne.symm h.ai, Ne.symm h.be,
      Ne.symm h.bi, Ne.symm h.ei]

/-- Under distinctness `h`, a frame `sw_frL a b e i f` sends the global coordinate `sw_crd a b e i m` to `sw_crd a b e i (sw_imgL f m)`: on the spanning coordinates the frame acts as the local permutation `sw_imgL f`. -/
theorem sw_frL_crd {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i)
    (f : List (Fin 4 × Fin 4)) (m : Fin 4) :
    sw_frL a b e i f (sw_crd a b e i m) = sw_crd a b e i (sw_imgL f m) := by
  induction f with
  | nil => rfl
  | cons pq L ih =>
    show Equiv.swap (sw_crd a b e i pq.1) (sw_crd a b e i pq.2)
      (sw_frL a b e i L (sw_crd a b e i m)) = sw_crd a b e i (sw_swF pq.1 pq.2 (sw_imgL L m))
    rw [ih, Equiv.swap_apply_def]
    simp only [sw_crd_inj h, sw_swF]
    split_ifs <;> rfl

/-- A frame `sw_frL a b e i f` fixes every global coordinate `j` that differs from `a`, `b`, `e` and `i` (hypotheses `h1` through `h4`); frames only swap the four spanning coordinates. -/
theorem sw_frL_other {d : ℕ} {a b e i : Fin d} (f : List (Fin 4 × Fin 4)) {j : Fin d}
    (h1 : j ≠ a) (h2 : j ≠ b) (h3 : j ≠ e) (h4 : j ≠ i) : sw_frL a b e i f j = j := by
  have hc : ∀ c : Fin 4, j ≠ sw_crd a b e i c := by
    intro c; fin_cases c
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  induction f with
  | nil => rfl
  | cons pq L ih =>
    show Equiv.swap (sw_crd a b e i pq.1) (sw_crd a b e i pq.2) (sw_frL a b e i L j) = j
    rw [ih, Equiv.swap_apply_of_ne_of_ne (hc _) (hc _)]

/-- Under distinctness `h`, embedding `u` at the framed coordinate `sw_frL a b e i f (sw_crd a b e i m)` equals embedding the locally permuted word `sw_pv f u` at `sw_crd a b e i m`: framing the coordinate and permuting the word agree. -/
theorem sw_emb_perm_crd {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i)
    (f : List (Fin 4 × Fin 4)) (u : SV) (m : Fin 4) :
    sw_emb a b e i u (sw_frL a b e i f (sw_crd a b e i m)) =
      sw_emb a b e i (sw_pv f u) (sw_crd a b e i m) := by
  rw [sw_frL_crd h, sw_emb_crd h, sw_emb_crd h]
  fin_cases m <;> rfl

/-- A frame permutes the local coordinates. -/
theorem sw_emb_perm {d : ℕ} {a b e i : Fin d} (h : SwNe a b e i)
    (f : List (Fin 4 × Fin 4)) (u : SV) (j : Fin d) :
    sw_emb a b e i u (sw_frL a b e i f j) = sw_emb a b e i (sw_pv f u) j := by
  by_cases ha : j = a
  · rw [ha]; exact sw_emb_perm_crd h f u 0
  · by_cases hb : j = b
    · rw [hb]; exact sw_emb_perm_crd h f u 1
    · by_cases he : j = e
      · rw [he]; exact sw_emb_perm_crd h f u 2
      · by_cases hi : j = i
        · rw [hi]; exact sw_emb_perm_crd h f u 3
        · rw [sw_frL_other f ha hb he hi, sw_emb_other ha hb he hi, sw_emb_other ha hb he hi]

/-- Under distinctness `h`, for nodes coded by `v` and `w` in the 4-cube at `y` spanned by `a, b, e, i`, the coordinatewise xor of their images under the frame `sw_frL a b e i f` is the embedding of the permuted difference `sw_pv f (sw_vx v w)`. -/
theorem sw_D_cube {d : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (f : List (Fin 4 × Fin 4)) (v w : SV) :
    (fun j => xor (sw_cN y a b e i v (sw_frL a b e i f j)) (sw_cN y a b e i w (sw_frL a b e i f j))) =
      sw_emb a b e i (sw_pv f (sw_vx v w)) := by
  funext j
  rw [← sw_emb_perm h f (sw_vx v w) j, sw_emb_vx]
  exact bool_xor_xor_cancel_left _ _ _

/-- Under distinctness `h`, a robot coded by `s r` is occupied at `ζ` in the view of the robot coded by `v`, under the frame `sw_frL a b e i f`, iff some difference `sw_pv f (sw_vx v (s r))` equals a local word `q` with `sw_emb a b e i q = ζ`. -/
theorem sw_occ_iff {d k : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (s : Fin k → SV) (v : SV) (f : List (Fin 4 × Fin 4)) (ζ : SWd d) :
    (∃ r, sw_cN y a b e i (s r) = hframe (sw_cN y a b e i v) (sw_frL a b e i f) ζ) ↔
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
    (s : Fin k → SV) (s' : Fin k' → SV) (v v' : SV) (f f' : List (Fin 4 × Fin 4))
    (H : ∀ q : SV, (∃ r, sw_pv f (sw_vx v (s r)) = q) ↔ (∃ r, sw_pv f' (sw_vx v' (s' r)) = q)) :
    hview .none (fun r => sw_cN y a b e i (s r)) (sw_cN y a b e i v) (sw_frL a b e i f) =
      hview .none (fun r => sw_cN y a b e i (s' r)) (sw_cN y a b e i v') (sw_frL a b e i f') := by
  funext ζ
  rw [hview_none_eq_ite, hview_none_eq_ite]
  exact if_congr ((sw_occ_iff y h s v f ζ).trans
    ((exists_congr fun q => and_congr (H q) Iff.rfl).trans
      (sw_occ_iff y h s' v' f' ζ).symm)) rfl rfl

/-- Flipping the node `sw_cN y a b e i v` along the global coordinate `sw_crd a b e i c` gives the node coded by the local word `sw_vx v (sw_unitV c)`: flipping one coordinate of the 4-cube word. No distinctness hypothesis is needed. -/
theorem sw_flip_cN {d : ℕ} (y : SWd d) (a b e i : Fin d) (v : SV) (c : Fin 4) :
    flipR (sw_cN y a b e i v) (sw_crd a b e i c) = sw_cN y a b e i (sw_vx v (sw_unitV c)) := by
  exact SwFlipCn.flip_cN y a b e i v c

/-- The move along a coordinate of the 4-cube, read in the frame `f`. -/
theorem sw_dest {d : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (v : SV) (f : List (Fin 4 × Fin 4)) (m : Fin 4) :
    hdest (sw_cN y a b e i v) (sw_frL a b e i f) (some (sw_crd a b e i m)) =
      sw_cN y a b e i (sw_vx v (sw_unitV (sw_imgL f m))) := by
  show hframe _ _ (unitW _) = _
  rw [hframe_unitW_eq_flipR, sw_frL_crd h]
  exact sw_flip_cN y a b e i v (sw_imgL f m)

/-- Under distinctness `h`, `sw_cN y a b e i` is injective in the local word: if it sends `v` and `w` to the same node, then `v = w`. -/
theorem sw_cN_inj {d : ℕ} (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    {v w : SV} (hvw : sw_cN y a b e i v = sw_cN y a b e i w) : v = w := by
  exact SwCnInj.sw_cN_inj_of_crd y (sw_emb_crd h) hvw

/-! ## 3. Lassos of runs in the 4-cube -/

/-- The destination `w` of a robot at `v` with the frame `f` on the coded answer `m`. -/
def sw_destOk : Option (Fin 4) → List (Fin 4 × Fin 4) → SV → SV → Bool
  | none, _, v, w => decide (w = v)
  | some m, f, v, w => decide (w = sw_vx v (sw_unitV (sw_imgL f m)))

/-- One round in the 4-cube. -/
theorem sw_step {d k M : ℕ} (u : HRule) (y : SWd d) {a b e i : Fin d} (h : SwNe a b e i)
    (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV)
    (ans : Fin M → Option (Fin 4))
    (hrule : ∀ j, u.move d (hview .none (fun r => sw_cN y a b e i (cc j r))
      (sw_cN y a b e i (cv j)) (sw_frL a b e i [])) = (ans j).map (sw_crd a b e i))
    (s : Fin k → SV) (act : Fin k) (f : List (Fin 4 × Fin 4)) (j : Fin M) (w : SV) (s' : Fin k → SV)
    (hocc : ∀ q, (∃ r, sw_pv f (sw_vx (s act) (s r)) = q) ↔
      (∃ r, sw_pv [] (sw_vx (cv j) (cc j r)) = q))
    (hw : sw_destOk (ans j) f (s act) w = true) (hs' : Function.update s act w = s') :
    (fun r => sw_cN y a b e i (s' r)) = Function.update (fun r => sw_cN y a b e i (s r)) act
      (hdest (sw_cN y a b e i (s act)) (sw_frL a b e i f) (u.move d (hview .none
        (fun r => sw_cN y a b e i (s r)) (sw_cN y a b e i (s act)) (sw_frL a b e i f)))) := by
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
    have hw' : w = sw_vx (s act) (sw_unitV (sw_imgL f m)) := by simpa [sw_destOk] using hw
    change _ = Function.update (fun r => sw_cN y a b e i (s r)) act
      (hdest (sw_cN y a b e i (s act)) (sw_frL a b e i f) (some (sw_crd a b e i m)))
    rw [sw_dest y h, ← hw']
    funext r
    by_cases hr : r = act
    · subst hr; simp
    · simp [Function.update_of_ne hr]

/-- The table conditions of a lasso at the state `i`. -/
abbrev SwTabOk {k N M : ℕ} (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV)
    (ans : Fin M → Option (Fin 4)) (orb : Fin N → Fin k → SV) (nx : Fin N → Fin N)
    (ac : Fin N → Fin k) (cls : Fin N → Fin M) (fl : Fin N → List (Fin 4 × Fin 4)) (i : Fin N) : Prop :=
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
      (sw_cN y a b e i (cv j)) (sw_frL a b e i [])) = (ans j).map (sw_crd a b e i))
    (orb : Fin N → Fin k → SV) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin M) (fl : Fin N → List (Fin 4 × Fin 4)) (i0 : Fin N) (hac0 : (ac i0).val = 0)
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
    (fun t _ => sw_frL a b e i (fl (sw_idxL nx i0 t))) rfl (fun t => ?_)) (fun t hg => ?_)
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

/-- `S = {0, ae, bi}`: `T` after Y moved back along `e`. -/
def sw_ccS : Fin 3 → SV :=
  ![(false, false, false, false), (true, false, true, false), (false, true, false, true)]

/-- The classes: `0` the centre of the path, `1` a leaf of the star, `2` the robot at `w` in
`Q1`, `3` the robot at `e` in `T`, `4` the robot at `ae` in `S`. -/
def sw_cc : Fin 5 → Fin 3 → SV := ![sw_ccC, sw_ccL, sw_ccW, sw_ccT, sw_ccS]

/-- The viewing robot's local word in each of the five classes of `sw_cc`: `0` (centre of the path) is `(false, false, false, false)`, `1` (a leaf of the star) is `(true, false, false, false)`, `2` (robot at `w` in `Q1`) and `3` (robot at `e` in `T`) are `(false, false, true, false)`, and `4` (robot at `ae` in `S`) is `(true, false, true, false)`. -/
def sw_cv : Fin 5 → SV :=
  ![(false, false, false, false), (true, false, false, false), (false, false, true, false),
    (false, false, true, false), (true, false, true, false)]

/-- The answers: the centre along `e`, the leaf along `jL`, `w` along `i`, `T`'s robot at `e`
along `jT`, `S`'s robot at `ae` along `jX`. -/
def sw_ans (jL jT jX : Fin 4) : Fin 5 → Option (Fin 4) :=
  ![some 2, some jL, some 3, some jT, some jX]

theorem sw_rules (u : HRule) {d : ℕ} (y : SWd d) (a b e i : Fin d) (jL jT jX : Fin 4)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) =
      some (sw_crd a b e i jL))
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = some i)
    (hT : u.move d (hview .none ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i] (flipR y e) 1) =
      some (sw_crd a b e i jT))
    (hX : u.move d (hview .none ![y, flipR (flipR y a) e, flipR (flipR y b) i]
      (flipR (flipR y a) e) 1) = some (sw_crd a b e i jX)) :
    ∀ j, u.move d (hview .none (fun r => sw_cN y a b e i (sw_cc j r))
      (sw_cN y a b e i (sw_cv j)) (sw_frL a b e i [])) = (sw_ans jL jT jX j).map (sw_crd a b e i) := by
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
  have hcS : (fun r => sw_cN y a b e i (sw_ccS r)) =
      ![y, flipR (flipR y a) e, flipR (flipR y b) i] := by
    funext r; fin_cases r
    · exact h0
    · exact hae
    · exact hbi
  have hf0 : sw_frL a b e i [] = 1 := rfl
  intro j
  fin_cases j
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccC r))
      (sw_cN y a b e i (false, false, false, false)) (sw_frL a b e i [])) = some e
    rw [hcC, h0, hf0]; exact hC
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccL r))
      (sw_cN y a b e i (true, false, false, false)) (sw_frL a b e i [])) =
        some (sw_crd a b e i jL)
    rw [hcL, ha, hf0]; exact hL
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccW r))
      (sw_cN y a b e i (false, false, true, false)) (sw_frL a b e i [])) = some i
    rw [hcW, he, hf0]; exact hW
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccT r))
      (sw_cN y a b e i (false, false, true, false)) (sw_frL a b e i [])) =
        some (sw_crd a b e i jT)
    rw [hcT, he, hf0]; exact hT
  · show u.move d (hview .none (fun r => sw_cN y a b e i (sw_ccS r))
      (sw_cN y a b e i (true, false, true, false)) (sw_frL a b e i [])) =
        some (sw_crd a b e i jX)
    rw [hcS, hae, hf0]; exact hX

/-- The run: `y, x, z` reach `T` (rounds `0-2`), Y moves back to `0` (`3`, state `4` is `S`), X
along `e` to `a` (`4`), Z along `e` to `bei` (`5`), Y along `e` (`6`), X along `e` (`7`), Z along
`e` (`8`): state `9` is state `3`; states `6-8` are states `3-5` translated by `e`. -/
def sw_orb : Fin 9 → Fin 3 → SV :=
  ![
  ![(false, false, false, false), (true, false, false, false), (false, true, false, false)],
  ![(false, false, true, false), (true, false, false, false), (false, true, false, false)],
  ![(false, false, true, false), (true, false, true, false), (false, true, false, false)],
  ![(false, false, true, false), (true, false, true, false), (false, true, false, true)],
  ![(false, false, false, false), (true, false, true, false), (false, true, false, true)],
  ![(false, false, false, false), (true, false, false, false), (false, true, false, true)],
  ![(false, false, false, false), (true, false, false, false), (false, true, true, true)],
  ![(false, false, true, false), (true, false, false, false), (false, true, true, true)],
  ![(false, false, true, false), (true, false, true, false), (false, true, true, true)]]

def sw_ac : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]
def sw_nx : Fin 9 → Fin 9 := ![1, 2, 3, 4, 5, 6, 7, 8, 3]
def sw_cls : Fin 9 → Fin 5 := ![0, 1, 2, 3, 4, 2, 3, 4, 2]

/-- The frames, per state and per answer of the class of the state. -/
def sw_flT : Fin 9 → Fin 4 → List (Fin 4 × Fin 4) :=
  ![
  ![[], [], [], []],
  ![[], [(1, 2)], [], []],
  ![[], [], [], []],
  ![[], [(1, 2)], [], [(2, 3)]],
  ![[(0, 2)], [], [], []],
  ![[(2, 3)], [(2, 3)], [(2, 3)], [(2, 3)]],
  ![[], [(1, 2)], [], [(2, 3)]],
  ![[(0, 2)], [], [], []],
  ![[(2, 3)], [(2, 3)], [(2, 3)], [(2, 3)]]]

def sw_fl (jL jT jX : Fin 4) (s : Fin 9) : List (Fin 4 × Fin 4) :=
  sw_flT s (![0, jL, 0, jT, jX] (sw_cls s))

theorem sw_tab (jL jT jX : Fin 4) (hjL : jL = 1 ∨ jL = 2) (hjT : jT = 1 ∨ jT = 2 ∨ jT = 3)
    (hjX : jX = 0 ∨ jX = 2) : ∀ s, SwTabOk sw_cc sw_cv (sw_ans jL jT jX) sw_orb sw_nx sw_ac sw_cls
      (sw_fl jL jT jX) s := by
  rcases hjL with rfl | rfl <;> rcases hjT with rfl | rfl | rfl <;> rcases hjX with rfl | rfl <;>
    decide +kernel

/-- **The run is never gathered.** -/
theorem sw_main (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) (i : Fin d) (hia : i ≠ a) (hib : i ≠ b)
    (hie : i ≠ e) (jL jT jX : Fin 4) (hjL : jL = 1 ∨ jL = 2) (hjT : jT = 1 ∨ jT = 2 ∨ jT = 3)
    (hjX : jX = 0 ∨ jX = 2)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) =
      some (sw_crd a b e i jL))
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = some i)
    (hT : u.move d (hview .none ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i] (flipR y e) 1) =
      some (sw_crd a b e i jT))
    (hX : u.move d (hview .none ![y, flipR (flipR y a) e, flipR (flipR y b) i]
      (flipR (flipR y a) e) 1) = some (sw_crd a b e i jX)) :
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
  · exact sw_lasso u hd (by norm_num) y h sw_cc sw_cv (sw_ans jL jT jX)
      (sw_rules u y a b e i jL jT jX hC hL hW hT hX) sw_orb sw_nx sw_ac sw_cls
      (sw_fl jL jT jX) 0 rfl (sw_tab jL jT jX hjL hjT hjX)

/-- Case of `path3_bad_starSideWOutTToward`: the robot at `a + e` in `S` moves along `n ∈ {{a, e}}`, toward the robot at `y`. -/
theorem path3_bad_starSideWOutTTowardXToY (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (j : Fin d) (hj : j = b ∨ j = e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some j)
    (i : Fin d) (hia : i ≠ a) (hib : i ≠ b) (hie : i ≠ e)
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = some i)
    (m : Fin d) (hm : m = b ∨ m = e ∨ m = i)
    (hT : u.move d (hview .none ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i] (flipR y e) 1) = some m)
    (n : Fin d) (hn : n = a ∨ n = e)
    (hX : u.move d (hview .none ![y, flipR (flipR y a) e, flipR (flipR y b) i] (flipR (flipR y a) e) 1) = some n) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  clear hA hE
  obtain ⟨jL, hjL, hL'⟩ : ∃ jL : Fin 4, (jL = 1 ∨ jL = 2) ∧
      u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) =
        some (sw_crd a b e i jL) := by
    rcases hj with hj | hj <;> rw [hj] at hL
    · exact ⟨1, Or.inl rfl, hL⟩
    · exact ⟨2, Or.inr rfl, hL⟩
  obtain ⟨jT, hjT, hT'⟩ : ∃ jT : Fin 4, (jT = 1 ∨ jT = 2 ∨ jT = 3) ∧
      u.move d (hview .none ![flipR y e, flipR (flipR y a) e, flipR (flipR y b) i]
        (flipR y e) 1) = some (sw_crd a b e i jT) := by
    rcases hm with hm | hm | hm <;> rw [hm] at hT
    · exact ⟨1, Or.inl rfl, hT⟩
    · exact ⟨2, Or.inr (Or.inl rfl), hT⟩
    · exact ⟨3, Or.inr (Or.inr rfl), hT⟩
  obtain ⟨jX, hjX, hX'⟩ : ∃ jX : Fin 4, (jX = 0 ∨ jX = 2) ∧
      u.move d (hview .none ![y, flipR (flipR y a) e, flipR (flipR y b) i]
        (flipR (flipR y a) e) 1) = some (sw_crd a b e i jX) := by
    rcases hn with hn | hn <;> rw [hn] at hX
    · exact ⟨0, Or.inl rfl, hX⟩
    · exact ⟨2, Or.inr rfl, hX⟩
  exact sw_main u hd y a b e hab hea heb i hia hib hie jL jT jX hjL hjT hjX hC hL' hW hT' hX'

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWOutTTowardXToY
