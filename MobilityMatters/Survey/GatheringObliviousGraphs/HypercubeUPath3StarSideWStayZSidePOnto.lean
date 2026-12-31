module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers08
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SiOccCommon

@[expose] public section

/-!
# Hypercubes, round robin: a P3, star leaf beside a leaf, `w` stays in `Q1`; the robot at `z` moves along `b` or `e` (roles of `Q1` rotate) and the robot at `p` moves onto `z` (along `a`)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1518 (`path3_bad_starSideWStay`, `HypercubeUPath3StarSideWStay.lean`).  Path
`x = flipR y a`, `y`, `z = flipR y b`; the endpoint stays (`hE`), the centre moves along
`e ∉ {a, b}` (`hC`), a leaf of the nice star `x, z, w = flipR y e` moves along `b` or `e` (`hL`),
which gives `Q1 = {p = flipR (flipR y a) b, z, w}` (`p, z` adjacent, `z, w` at distance 2, `p, w` at
distance 3); the robot at `w` in `Q1` stays (`hW`).  `hZ` (`hP`) is the rule's answer for the robot at
`z` (at `p`) in `Q1`, frame `1`: the robot at `z` moves along `b` or `e` (roles of `Q1` rotate) and the robot at `p` moves onto `z` (along `a`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_starSideWStayZSidePOnto` | PROVED |

Proof.  The robot at `p` moving onto `z` leaves a distance-2 pair (`y` and `flipR (flipR y b) e`
in the canonical frame), whose answer `D2` was not known; the proof splits on it.  `D2` stays, moves
to a midpoint (along `b` or `e`), or moves along a third coordinate `c`.  For `c = a` or any
`c ∉ {a, b, e}` (only when `d ≥ 4`) the adversary uses the frame `σ * swap a c`: the view of a
distance-2 pair spanned by `b, e` does not change under `swap a c`, and the robot moves along `σ a`,
inside the 3-cube (`zp_realises_tw`).  In each of the 16 cases (leaf answer `b`/`e`, `z` answer
`b`/`e`, four `D2` cases) three single robots `0` (Y) on `y`, `1` (X) on `x`, `2` (Z) on `z`, round robin
`0, 1, 2`, run a lasso of 7, 18 or 32 states that is never gathered, checked by `decide` (`zp_tab*`).
The lassos were found by a search over the six frames permuting `a, b, e`.  The 3-cube toolkit (§1-§2)
is a copy, under new names, of `HypercubeUPath3StarSideWStay.lean` §1-§2; the lasso lemma (§3) asks,
for each class of views, only for some frame realising the coded move (`ZpRealises`), so that the
twisted frames fit.  `hA` is not used.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWStayZSidePOnto

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08

/-! ## 1. Views and executions (`flipR`, `SWd`, the views, the round robin and the refutation
lemma are in `Shared/Helpers08.lean`) -/

/-- **An execution from a recursion**: positions that follow the rule, one robot per round in
the order `0, 1, …, k - 1`, with the adversary's frames `F`. -/
def zp_mkExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → SWd d) (u : HRule)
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
def zp_vc (u : SV) : Fin 3 → Bool := ![u.1, u.2.1, u.2.2]

/-- Coordinatewise xor. -/
def zp_vx (u v : SV) : SV := (xor u.1 v.1, xor u.2.1 v.2.1, xor u.2.2 v.2.2)

/-- The unit local words. -/
def zp_unitV : Fin 3 → SV := ![(true, false, false), (false, true, false), (false, false, true)]

/-- The three coordinates. -/
def zp_crd {d : ℕ} (a b e : Fin d) : Fin 3 → Fin d := ![a, b, e]

/-- The embedding of a local word (the difference from `y`). -/
def zp_emb {d : ℕ} (a b e : Fin d) (u : SV) : SWd d :=
  fun l => xor (u.1 && decide (l = a)) (xor (u.2.1 && decide (l = b)) (u.2.2 && decide (l = e)))

/-- The node `v` of the 3-cube spanned at `y` by `a, b, e`. -/
def zp_cN {d : ℕ} (y : SWd d) (a b e : Fin d) (v : SV) : SWd d :=
  fun l => xor (y l) (zp_emb a b e v l)

/-- The adversary's frames. -/
def zp_frC {d : ℕ} (a b e : Fin d) : Fin 6 → Equiv.Perm (Fin d) :=
  ![1, Equiv.swap a b, Equiv.swap a e, Equiv.swap b e, Equiv.swap a b * Equiv.swap a e,
    Equiv.swap a b * Equiv.swap b e]

/-- The frame `f` sends the coordinate `m` to the coordinate `zp_img f m`. -/
def zp_img : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 0, 2], ![2, 1, 0], ![0, 2, 1], ![2, 0, 1], ![1, 2, 0]]

/-- The local frame word of a difference `u` through the frame `f`. -/
def zp_pv (f : Fin 6) (u : SV) : SV :=
  (zp_vc u (zp_img f 0), zp_vc u (zp_img f 1), zp_vc u (zp_img f 2))

/-- The embedding `zp_emb` respects coordinatewise xor of local words: embedding the difference `zp_vx u v` at any coordinate `l` is the xor of the embeddings of `u` and `v`. No distinctness hypothesis on `a`, `b`, `e` is needed. -/
theorem zp_emb_vx {d : ℕ} (a b e : Fin d) (u v : SV) (l : Fin d) :
    zp_emb a b e (zp_vx u v) l = xor (zp_emb a b e u l) (zp_emb a b e v l) :=
  bool_mask_xor3 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2 _ _ _

/-- At the `m`-th spanning coordinate `zp_crd a b e m`, the embedding `zp_emb a b e u` reads off exactly the `m`-th component `zp_vc u m` of the local word `u`. This needs `a`, `b`, `e` pairwise distinct (`hab`, `hae`, `hbe`), so the three coordinates do not interfere. -/
theorem zp_emb_crd {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (u : SV) (m : Fin 3) : zp_emb a b e u (zp_crd a b e m) = zp_vc u m := by
  fin_cases m <;>
    simp [zp_emb, zp_crd, zp_vc, hab, hae, hbe, hab.symm, hae.symm, hbe.symm]

/-- Outside the 3-cube: at a coordinate `l` different from all of `a`, `b`, `e` (`h1`, `h2`, `h3`), the embedding `zp_emb a b e u` is `false`, whatever the local word `u` is. -/
theorem zp_emb_other {d : ℕ} {a b e l : Fin d} (h1 : l ≠ a) (h2 : l ≠ b) (h3 : l ≠ e)
    (u : SV) : zp_emb a b e u l = false := by
  simp [zp_emb, h1, h2, h3]

/-- The embedding of a unit local word `zp_unitV c` is the indicator of the single coordinate `zp_crd a b e c`: it is `true` exactly at that coordinate and `false` elsewhere. No distinctness hypothesis on `a`, `b`, `e` is needed. -/
theorem zp_emb_unit {d : ℕ} (a b e : Fin d) (c : Fin 3) (l : Fin d) :
    zp_emb a b e (zp_unitV c) l = decide (l = zp_crd a b e c) := by
  fin_cases c <;> simp [zp_emb, zp_unitV, zp_crd] <;> congr

/-- Each frame `zp_frC a b e f` permutes the spanning coordinates: it sends `zp_crd a b e m` to `zp_crd a b e (zp_img f m)`, where `zp_img f` records the permutation of the three local coordinates induced by `f`. Needs `a`, `b`, `e` pairwise distinct (`hab`, `hae`, `hbe`) so the swaps act as described. -/
theorem zp_frC_crd {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin 6) (m : Fin 3) : zp_frC a b e f (zp_crd a b e m) = zp_crd a b e (zp_img f m) := by
  fin_cases f <;> fin_cases m <;>
    simp [zp_frC, zp_crd, zp_img, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hae,
      hbe, hab.symm, hae.symm, hbe.symm]

/-- Every frame `zp_frC a b e f` fixes coordinates outside the 3-cube: a coordinate `j` different from all of `a`, `b`, `e` (`h1`, `h2`, `h3`) is sent to itself. -/
theorem zp_frC_other {d : ℕ} {a b e : Fin d} (f : Fin 6) (j : Fin d) (h1 : j ≠ a) (h2 : j ≠ b)
    (h3 : j ≠ e) : zp_frC a b e f j = j := by
  fin_cases f <;>
    simp [zp_frC, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3]

/-- At a spanning coordinate, embedding after applying a frame agrees with embedding the frame-permuted local word: evaluating `zp_emb a b e u` at `zp_frC a b e f (zp_crd a b e m)` gives the same value as evaluating `zp_emb a b e (zp_pv f u)` at `zp_crd a b e m`. Needs `a`, `b`, `e` pairwise distinct (`hab`, `hae`, `hbe`). -/
theorem zp_emb_perm_crd {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin 6) (u : SV) (m : Fin 3) :
    zp_emb a b e u (zp_frC a b e f (zp_crd a b e m)) = zp_emb a b e (zp_pv f u) (zp_crd a b e m) := by
  rw [zp_frC_crd hab hae hbe, zp_emb_crd hab hae hbe, zp_emb_crd hab hae hbe]
  fin_cases m <;> rfl

/-- A frame permutes the local coordinates. -/
theorem zp_emb_perm {d : ℕ} {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin 6) (u : SV) (j : Fin d) :
    zp_emb a b e u (zp_frC a b e f j) = zp_emb a b e (zp_pv f u) j := by
  by_cases ha : j = a
  · rw [ha]; exact zp_emb_perm_crd hab hae hbe f u 0
  · by_cases hb : j = b
    · rw [hb]; exact zp_emb_perm_crd hab hae hbe f u 1
    · by_cases he : j = e
      · rw [he]; exact zp_emb_perm_crd hab hae hbe f u 2
      · rw [zp_frC_other f j ha hb he, zp_emb_other ha hb he, zp_emb_other ha hb he]

/-- The difference, as seen through the frame `zp_frC a b e f`, between the 3-cube nodes `zp_cN y a b e v` and `zp_cN y a b e w` is the embedding of the frame-permuted local difference `zp_pv f (zp_vx v w)`. Needs `a`, `b`, `e` pairwise distinct (`hab`, `hae`, `hbe`). -/
theorem zp_D_cube {d : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin 6) (v w : SV) :
    (fun j => xor (zp_cN y a b e v (zp_frC a b e f j)) (zp_cN y a b e w (zp_frC a b e f j))) =
      zp_emb a b e (zp_pv f (zp_vx v w)) := by
  funext j
  rw [← zp_emb_perm hab hae hbe f (zp_vx v w) j, zp_emb_vx]
  exact bool_xor_xor_cancel_left _ _ _

/-- A 3-cube node `zp_cN y a b e (s r)` is seen by the robot at `zp_cN y a b e v` as the offset `ζ` through the frame `zp_frC a b e f` exactly when some local difference `q` is realised as the frame-permuted difference `zp_pv f (zp_vx v (s r))` for some robot `r` and embeds to `ζ`. Needs `a`, `b`, `e` pairwise distinct (`hab`, `hae`, `hbe`). -/
theorem zp_occ_iff {d k : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) (s : Fin k → SV) (v : SV) (f : Fin 6) (ζ : SWd d) :
    (∃ r, zp_cN y a b e (s r) = hframe (zp_cN y a b e v) (zp_frC a b e f) ζ) ↔
      ∃ q, (∃ r, zp_pv f (zp_vx v (s r)) = q) ∧ zp_emb a b e q = ζ := by
  exact Shared.SiOccCommon.occCommon (zp_cN y a b e) (zp_frC a b e) (zp_emb a b e) zp_pv zp_vx
    (fun f v w => zp_D_cube y hab hae hbe f v w) s v f ζ

/-- **Two views in the 3-cube agree when their permuted sets of differences agree.** -/
theorem zp_view_cube {d k k' : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) (s : Fin k → SV) (s' : Fin k' → SV) (v v' : SV) (f f' : Fin 6)
    (H : ∀ q : SV, (∃ r, zp_pv f (zp_vx v (s r)) = q) ↔ (∃ r, zp_pv f' (zp_vx v' (s' r)) = q)) :
    hview .none (fun r => zp_cN y a b e (s r)) (zp_cN y a b e v) (zp_frC a b e f) =
      hview .none (fun r => zp_cN y a b e (s' r)) (zp_cN y a b e v') (zp_frC a b e f') := by
  funext ζ
  rw [hview_none_eq_ite, hview_none_eq_ite]
  exact if_congr ((zp_occ_iff y hab hae hbe s v f ζ).trans
    ((exists_congr fun q => and_congr (H q) Iff.rfl).trans
      (zp_occ_iff y hab hae hbe s' v' f' ζ).symm)) rfl rfl

/-- Flipping the 3-cube node `zp_cN y a b e v` along the `c`-th spanning coordinate `zp_crd a b e c` gives the 3-cube node of the local word obtained from `v` by toggling that coordinate, `zp_vx v (zp_unitV c)`. No distinctness hypothesis on `a`, `b`, `e` is needed. -/
theorem zp_flip_cN {d : ℕ} (y : SWd d) (a b e : Fin d) (v : SV) (c : Fin 3) :
    flipR (zp_cN y a b e v) (zp_crd a b e c) = zp_cN y a b e (zp_vx v (zp_unitV c)) := by
  funext l
  show xor (xor (y l) (zp_emb a b e v l)) (decide (l = zp_crd a b e c)) =
    xor (y l) (zp_emb a b e (zp_vx v (zp_unitV c)) l)
  rw [zp_emb_vx, zp_emb_unit]
  exact Bool.xor_assoc _ _ _

/-- The move along a coordinate of the 3-cube, read in the frame `f`. -/
theorem zp_dest {d : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (v : SV) (f : Fin 6) (m : Fin 3) :
    hdest (zp_cN y a b e v) (zp_frC a b e f) (some (zp_crd a b e m)) =
      zp_cN y a b e (zp_vx v (zp_unitV (zp_img f m))) := by
  show hframe _ _ (unitW _) = _
  rw [hframe_unitW_eq_flipR, zp_frC_crd hab hae hbe]
  exact zp_flip_cN y a b e v (zp_img f m)

/-- The 3-cube node map `zp_cN y a b e` is injective: if the nodes for local words `v` and `w` coincide, then `v = w`. Needs `a`, `b`, `e` pairwise distinct (`hab`, `hae`, `hbe`), so each component of a local word can be recovered at its own coordinate. -/
theorem zp_cN_inj {d : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    {v w : SV} (h : zp_cN y a b e v = zp_cN y a b e w) : v = w := by
  have g : ∀ m, zp_vc v m = zp_vc w m := fun m => bool_xor_left_cancel _ _ _ (by
    have h1 := congrFun h (zp_crd a b e m)
    simp only [zp_cN, zp_emb_crd hab hae hbe] at h1
    exact h1)
  exact Prod.ext (g 0) (Prod.ext (g 1) (g 2))

/-- The local origin `(false, false, false)` of the 3-cube spanned at `y` by `a`, `b`, `e` is the node `y` itself. No distinctness hypothesis on `a`, `b`, `e` is needed. -/
theorem zp_cN0 {d : ℕ} (y : SWd d) (a b e : Fin d) : zp_cN y a b e (false, false, false) = y := by
  funext l; simp [zp_cN, zp_emb]

/-- The local word `(true, false, false)`, differing from `y` only along `a`, is the node `x = flipR y a`. No distinctness hypothesis on `a`, `b`, `e` is needed. -/
theorem zp_cNa {d : ℕ} (y : SWd d) (a b e : Fin d) :
    zp_cN y a b e (true, false, false) = flipR y a := by
  funext l; simp [zp_cN, zp_emb, flipR]

/-- The local word `(false, true, false)`, differing from `y` only along `b`, is the node `z = flipR y b`. No distinctness hypothesis on `a`, `b`, `e` is needed. -/
theorem zp_cNb {d : ℕ} (y : SWd d) (a b e : Fin d) :
    zp_cN y a b e (false, true, false) = flipR y b := by
  funext l; simp [zp_cN, zp_emb, flipR]

/-- The local word `(false, false, true)`, differing from `y` only along `e`, is the node `w = flipR y e`. No distinctness hypothesis on `a`, `b`, `e` is needed. -/
theorem zp_cNe {d : ℕ} (y : SWd d) (a b e : Fin d) :
    zp_cN y a b e (false, false, true) = flipR y e := by
  funext l; simp [zp_cN, zp_emb, flipR]

/-- The local word `(true, true, false)`, differing from `y` along `a` and `b`, is the node `p = flipR (flipR y a) b`, reached from `y` by flipping along `a` and then along `b`. No distinctness hypothesis on `a`, `b`, `e` is needed. -/
theorem zp_cNab {d : ℕ} (y : SWd d) (a b e : Fin d) :
    zp_cN y a b e (true, true, false) = flipR (flipR y a) b := by
  funext l
  exact Shared.SiOccCommon.cNabCommon y a b e l

/-! ## 3. Lassos of runs in the 3-cube, with realised answers -/

/-- The destination of a robot at `v` with the frame `f` on the coded answer `m`. -/
def zp_dst : Option (Fin 3) → Fin 6 → SV → SV
  | none, _, v => v
  | some m, f, v => zp_vx v (zp_unitV (zp_img f m))

/-- The robot `act` of the local configuration `s` sees, through the frame `f`, the view of the
class `(cc, cv)`. -/
abbrev ZpMatch (cc : Fin 3 → SV) (cv : SV) {k : ℕ} (s : Fin k → SV) (act : Fin k) (f : Fin 6) :
    Prop :=
  ∀ q, (∃ r, zp_pv f (zp_vx (s act) (s r)) = q) ↔ (∃ r, zp_pv 0 (zp_vx cv (cc r)) = q)

/-- **The coded answer `m` is realised on the class `(cc, cv)`**: whenever a robot sees the view
of the class through the frame `f`, some frame of the adversary moves it to `zp_dst m f`. -/
def ZpRealises (u : HRule) {d : ℕ} (y : SWd d) (a b e : Fin d) (cc : Fin 3 → SV) (cv : SV)
    (m : Option (Fin 3)) : Prop :=
  ∀ (k : ℕ) (s : Fin k → SV) (act : Fin k) (f : Fin 6), ZpMatch cc cv s act f →
    ∃ π : Equiv.Perm (Fin d), hdest (zp_cN y a b e (s act)) π
      (u.move d (hview .none (fun r => zp_cN y a b e (s r)) (zp_cN y a b e (s act)) π)) =
      zp_cN y a b e (zp_dst m f (s act))

/-- An answer of the canonical view, read in the frame `1`, is realised with the frames `f`. -/
theorem zp_realises_std (u : HRule) {d : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b)
    (hae : a ≠ e) (hbe : b ≠ e) (cc : Fin 3 → SV) (cv : SV) (m : Option (Fin 3))
    (h : u.move d (hview .none (fun r => zp_cN y a b e (cc r)) (zp_cN y a b e cv)
      (zp_frC a b e 0)) = m.map (zp_crd a b e)) :
    ZpRealises u y a b e cc cv m := by
  intro k s act f hm
  refine ⟨zp_frC a b e f, ?_⟩
  rw [zp_view_cube y hab hae hbe s cc (s act) cv f 0 hm, h]
  cases m with
  | none => rfl
  | some m => exact zp_dest y hab hae hbe (s act) f m

/-- The distance-2 pair `y`, `y + b + e` (the robot at `y`). -/
def zp_ccD : Fin 3 → SV := ![(false, false, false), (false, true, true), (false, true, true)]

/-- Precomposing the embedding `zp_emb a b e q` with `Equiv.swap a c` does not change it, provided `q` has no `a`-component (`hq : q.1 = false`) and the swap does not move `b` or `e` (`hab`, `hae`, `hcb`, `hce`); the `b`- and `e`-components therefore read the same values before and after the swap. No hypothesis `c ≠ a` is needed. -/
theorem zp_emb_swap {d : ℕ} {a b e c : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hcb : c ≠ b)
    (hce : c ≠ e) (q : SV) (hq : q.1 = false) (l : Fin d) :
    zp_emb a b e q (Equiv.swap a c l) = zp_emb a b e q l := by
  have hb : decide (Equiv.swap a c l = b) = decide (l = b) := by
    apply decide_eq_decide.mpr
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hab.symm hcb.symm]
  have he : decide (Equiv.swap a c l = e) = decide (l = e) := by
    apply decide_eq_decide.mpr
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hae.symm hce.symm]
  simp only [zp_emb, hq, Bool.false_and, Bool.false_xor, hb, he]

/-- For any node `z`, the embedding `zp_emb a b e q` equals `z` pulled back along `(Equiv.swap a c).symm` exactly when it equals `z`. This holds under the same hypotheses as `zp_emb_swap`: `q.1 = false`, `a` distinct from `b` and `e`, and `c` distinct from `b` and `e`. -/
theorem zp_emb_swap_iff {d : ℕ} {a b e c : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hcb : c ≠ b)
    (hce : c ≠ e) (q : SV) (hq : q.1 = false) (z : SWd d) :
    zp_emb a b e q = (fun l => z ((Equiv.swap a c).symm l)) ↔ zp_emb a b e q = z := by
  constructor
  · intro h
    funext l
    have h1 := congrFun h (Equiv.swap a c l)
    rw [Equiv.symm_apply_apply, zp_emb_swap hab hae hcb hce q hq] at h1
    exact h1
  · intro h
    subst h
    funext l
    have h1 := zp_emb_swap hab hae hcb hce q hq ((Equiv.swap a c).symm l)
    rw [Equiv.apply_symm_apply] at h1
    exact h1

/-- The view of the distance-2 pair spanned by `b, e` does not change under `swap a c`. -/
theorem zp_D2_inv {d : ℕ} (y : SWd d) {a b e c : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) (hcb : c ≠ b) (hce : c ≠ e) (z : SWd d) :
    hview .none (fun r => zp_cN y a b e (zp_ccD r)) (zp_cN y a b e (false, false, false))
        (zp_frC a b e 0) (fun l => z ((Equiv.swap a c).symm l)) =
      hview .none (fun r => zp_cN y a b e (zp_ccD r)) (zp_cN y a b e (false, false, false))
        (zp_frC a b e 0) z := by
  rw [hview_none_eq_ite, hview_none_eq_ite]
  refine if_congr ((zp_occ_iff y hab hae hbe zp_ccD _ 0 _).trans
    ((exists_congr fun q => and_congr_right fun hq => ?_).trans
      (zp_occ_iff y hab hae hbe zp_ccD _ 0 _).symm)) rfl rfl
  have hq1 : q.1 = false := by
    obtain ⟨r, rfl⟩ := hq
    fin_cases r <;> rfl
  exact zp_emb_swap_iff hab hae hcb hce q hq1 z

/-- **An answer leaving the 3-cube** (`c ∉ {a, b, e}`) of the distance-2 pair is realised as the
move along `a`, with the frames `zp_frC f * swap a c`. -/
theorem zp_realises_tw (u : HRule) {d : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b)
    (hae : a ≠ e) (hbe : b ≠ e) (c : Fin d) (hcb : c ≠ b) (hce : c ≠ e)
    (h : u.move d (hview .none (fun r => zp_cN y a b e (zp_ccD r))
      (zp_cN y a b e (false, false, false)) (zp_frC a b e 0)) = some c) :
    ZpRealises u y a b e zp_ccD (false, false, false) (some 0) := by
  intro k s act f hm
  refine ⟨zp_frC a b e f * Equiv.swap a c, ?_⟩
  have hv : hview .none (fun r => zp_cN y a b e (s r)) (zp_cN y a b e (s act))
      (zp_frC a b e f * Equiv.swap a c) = hview .none (fun r => zp_cN y a b e (zp_ccD r))
        (zp_cN y a b e (false, false, false)) (zp_frC a b e 0) := by
    funext z
    show hview .none (fun r => zp_cN y a b e (s r)) (zp_cN y a b e (s act)) (zp_frC a b e f)
      (fun l => z ((Equiv.swap a c).symm l)) = _
    rw [zp_view_cube y hab hae hbe s zp_ccD (s act) (false, false, false) f 0 hm]
    exact zp_D2_inv y hab hae hbe hcb hce z
  rw [hv, h]
  show hframe _ _ (unitW c) = _
  rw [hframe_unitW_eq_flipR, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have h1 : zp_frC a b e f a = zp_crd a b e (zp_img f 0) := zp_frC_crd hab hae hbe f 0
  rw [h1]
  exact zp_flip_cN y a b e (s act) (zp_img f 0)

/-- One round-robin step lifted to the 3-cube. If `hG` says the rule `u`, seen through the frame `π`, moves the active robot `act` of the local configuration `s` to the local word `w`, and `hs'` says `s'` is `s` with `act` replaced by `w`, then the embedded next configuration is the embedded current configuration with `act` replaced by that actual destination `hdest ...` of the move. -/
theorem zp_stepG {d k : ℕ} (u : HRule) (y : SWd d) (a b e : Fin d) (s : Fin k → SV) (act : Fin k)
    (π : Equiv.Perm (Fin d)) (w : SV) (s' : Fin k → SV)
    (hG : hdest (zp_cN y a b e (s act)) π
      (u.move d (hview .none (fun r => zp_cN y a b e (s r)) (zp_cN y a b e (s act)) π)) =
      zp_cN y a b e w)
    (hs' : Function.update s act w = s') :
    (fun r => zp_cN y a b e (s' r)) = Function.update (fun r => zp_cN y a b e (s r)) act
      (hdest (zp_cN y a b e (s act)) π (u.move d (hview .none
        (fun r => zp_cN y a b e (s r)) (zp_cN y a b e (s act)) π))) := by
  rw [hG, ← hs']
  funext r
  by_cases hr : r = act
  · subst hr; simp
  · simp [Function.update_of_ne hr]

/-- The table conditions of a lasso at the state `i`. -/
abbrev ZpTabOk {k N M : ℕ} (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV)
    (ans : Fin M → Option (Fin 3)) (orb : Fin N → Fin k → SV) (nx : Fin N → Fin N)
    (ac : Fin N → Fin k) (cls : Fin N → Fin M) (fl : Fin N → Fin 6) (i : Fin N) : Prop :=
  ZpMatch (cc (cls i)) (cv (cls i)) (orb i) (ac i) (fl i) ∧
    Function.update (orb i) (ac i) (zp_dst (ans (cls i)) (fl i) (orb i (ac i))) = orb (nx i) ∧
    (ac (nx i)).val = ((ac i).val + 1) % k ∧
    ∃ r, orb i r ≠ orb i (ac i)

/-- The state index in round `t`. -/
def zp_idxL {N : ℕ} (nx : Fin N → Fin N) (i0 : Fin N) : ℕ → Fin N
  | 0 => i0
  | t + 1 => nx (zp_idxL nx i0 t)

/-- **A lasso of states checked on tables is a run that is never gathered.** -/
theorem zp_lasso (u : HRule) {d k N M : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (y : SWd d)
    {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV) (ans : Fin M → Option (Fin 3))
    (hR : ∀ j, ZpRealises u y a b e (cc j) (cv j) (ans j))
    (orb : Fin N → Fin k → SV) (nx : Fin N → Fin N) (ac : Fin N → Fin k)
    (cls : Fin N → Fin M) (fl : Fin N → Fin 6) (i0 : Fin N) (hac0 : (ac i0).val = 0)
    (htab : ∀ i, ZpTabOk cc cv ans orb nx ac cls fl i) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, fun r => zp_cN y a b e (orb i0 r)⟩ := by
  have hact : ∀ t, hcubeRR_actId k hk t = ac (zp_idxL nx i0 t) := by
    intro t
    induction t with
    | zero =>
      apply Fin.ext
      show 0 % k = (ac i0).val
      rw [hac0, Nat.zero_mod]
    | succ t ih =>
      have h1 := congrArg Fin.val ih
      apply Fin.ext
      show (t + 1) % k = (ac (nx (zp_idxL nx i0 t))).val
      rw [(htab _).2.2.1, ← h1]
      exact (Nat.mod_add_mod t k 1).symm
  have hch : ∀ i, ∃ π : Equiv.Perm (Fin d), hdest (zp_cN y a b e (orb i (ac i))) π
      (u.move d (hview .none (fun r => zp_cN y a b e (orb i r)) (zp_cN y a b e (orb i (ac i))) π)) =
      zp_cN y a b e (zp_dst (ans (cls i)) (fl i) (orb i (ac i))) :=
    fun i => hR (cls i) k (orb i) (ac i) (fl i) (htab i).1
  choose G hG using hch
  refine not_hSolves_of_never_gathered (zp_mkExec hd hk _ u
    (fun t r => zp_cN y a b e (orb (zp_idxL nx i0 t) r))
    (fun t _ => G (zp_idxL nx i0 t)) rfl (fun t => ?_)) (fun t hg => ?_)
  · rw [hact t]
    exact zp_stepG u y a b e (orb (zp_idxL nx i0 t)) (ac (zp_idxL nx i0 t)) (G (zp_idxL nx i0 t))
      _ (orb (zp_idxL nx i0 (t + 1))) (hG _) (htab _).2.1
  · obtain ⟨r, hr⟩ := (htab (zp_idxL nx i0 t)).2.2.2
    exact hr (zp_cN_inj y hab hae hbe (hg r _))

/-! ## 4. The canonical views and the runs -/

/-- The path `x, y, z` (`x = a`, `z = b`). -/
def zp_ccC : Fin 3 → SV := ![(true, false, false), (false, false, false), (false, true, false)]

/-- The nice star `x, z, w` (`w = e`). -/
def zp_ccL : Fin 3 → SV := ![(true, false, false), (false, true, false), (false, false, true)]

/-- `Q1 = {p = ab, z = b, w = e}`. -/
def zp_ccW : Fin 3 → SV := ![(true, true, false), (false, true, false), (false, false, true)]

/-- The classes: `0` the centre of the path, `1` an endpoint, `2` a leaf of the star, `3`, `4`,
`5` the robots at `w`, `z`, `p` in `Q1`, `6` a robot of the distance-2 pair. -/
def zp_ccT : Fin 7 → Fin 3 → SV := ![zp_ccC, zp_ccC, zp_ccL, zp_ccW, zp_ccW, zp_ccW, zp_ccD]

/-- The viewing robot of each of the seven classes in `zp_ccT`: `0` the centre `y` of the path, `1` the endpoint `x`, `2` the star leaf `x`, `3` the robot at `w = flipR y e`, `4` the robot at `z = flipR y b`, `5` the robot at `p = flipR (flipR y a) b`, and `6` the robot at `y` of the distance-2 pair. -/
def zp_cvT : Fin 7 → SV :=
  ![(false, false, false), (true, false, false), (true, false, false), (false, false, true),
    (false, true, false), (true, true, false), (false, false, false)]

/-- The answers: the centre along `e`, the endpoint stays, the leaf answers `mL`, `w` stays,
`z` answers `mZ`, `p` moves along `a` (onto `z`), the distance-2 pair answers `mD`. -/
def zp_ansT (mL mZ mD : Option (Fin 3)) : Fin 7 → Option (Fin 3) :=
  ![some 2, none, mL, none, mZ, some 0, mD]

/-- The canonical answers of the rule `u`, read in frame `1`, realise all seven classes of `zp_ccT`/`zp_cvT` with the coded answers `zp_ansT mL mZ mD`: the endpoint stays (`hE`), the centre moves along `e` (`hC`), a star leaf answers `mL` (`hLm`), the robot at `w` stays (`hW`), the robot at `z` answers `mZ` (`hZm`), the robot at `p` moves along `a`, onto `z` (`hP`), and the distance-2 pair is assumed already realised with answer `mD` (`hDR`). The hypotheses `hab`, `hae`, `hbe` give pairwise distinctness of `a`, `b`, `e`. -/
theorem zp_rules (u : HRule) {d : ℕ} (y : SWd d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) (mL mZ mD : Option (Fin 3))
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hLm : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) =
      mL.map (zp_crd a b e))
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = none)
    (hZm : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y b) 1) =
      mZ.map (zp_crd a b e))
    (hP : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e]
      (flipR (flipR y a) b) 1) = some a)
    (hDR : ZpRealises u y a b e zp_ccD (false, false, false) mD) :
    ∀ j, ZpRealises u y a b e (zp_ccT j) (zp_cvT j) (zp_ansT mL mZ mD j) := by
  have hcC : (fun r => zp_cN y a b e (zp_ccC r)) = ![flipR y a, y, flipR y b] := by
    funext r
    fin_cases r
    · exact zp_cNa y a b e
    · exact zp_cN0 y a b e
    · exact zp_cNb y a b e
  have hcL : (fun r => zp_cN y a b e (zp_ccL r)) = ![flipR y a, flipR y b, flipR y e] := by
    funext r
    fin_cases r
    · exact zp_cNa y a b e
    · exact zp_cNb y a b e
    · exact zp_cNe y a b e
  have hcW : (fun r => zp_cN y a b e (zp_ccW r)) =
      ![flipR (flipR y a) b, flipR y b, flipR y e] := by
    funext r
    fin_cases r
    · exact zp_cNab y a b e
    · exact zp_cNb y a b e
    · exact zp_cNe y a b e
  have hf0 : zp_frC a b e 0 = 1 := rfl
  intro j
  fin_cases j
  · refine zp_realises_std u y hab hae hbe zp_ccC (false, false, false) (some 2) ?_
    rw [hcC, zp_cN0, hf0]; exact hC
  · refine zp_realises_std u y hab hae hbe zp_ccC (true, false, false) none ?_
    rw [hcC, zp_cNa, hf0]; exact hE
  · refine zp_realises_std u y hab hae hbe zp_ccL (true, false, false) mL ?_
    rw [hcL, zp_cNa, hf0]; exact hLm
  · refine zp_realises_std u y hab hae hbe zp_ccW (false, false, true) none ?_
    rw [hcW, zp_cNe, hf0]; exact hW
  · refine zp_realises_std u y hab hae hbe zp_ccW (false, true, false) mZ ?_
    rw [hcW, zp_cNb, hf0]; exact hZm
  · refine zp_realises_std u y hab hae hbe zp_ccW (true, true, false) (some 0) ?_
    rw [hcW, zp_cNab, hf0]; exact hP
  · exact hDR

/-- The start: robots `0, 1, 2` (Y, X, Z) on `y, x, z`. -/
def zp_st : Fin 3 → SV := ![(false, false, false), (true, false, false), (false, true, false)]

/-! The lassos `zp_orb<mL><mZ><mD>` (codes `1 = b`, `2 = e`, `0 = a`, `N` = stay). -/

/-- The seven local configurations of the lasso for the case `mL = some 1` (leaf along `b`), `mZ = some 1` (`z` along `b`) and `mD = none` (distance-2 pair stays), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx11N` and checked by `zp_tab11N`. -/
def zp_orb11N : Fin 7 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, true, false), (false, true, false)],
    ![(false, false, true), (true, true, false), (false, false, false)],
    ![(false, false, false), (true, true, false), (false, false, false)],
    ![(false, false, false), (true, true, false), (false, false, false)],
    ![(false, false, false), (true, true, false), (false, false, false)]]
/-- The successor state of the `11N` lasso: states `0` through `5` advance to the next state, and state `6` returns to state `4`, closing the cycle `4 → 5 → 6 → 4`. -/
def zp_nx11N : Fin 7 → Fin 7 := ![1, 2, 3, 4, 5, 6, 4]
/-- The active robot of each of the seven states of the `11N` lasso, in round-robin order: `0, 1, 2, 0, 1, 2, 0`, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab11N`. -/
def zp_ac11N : Fin 7 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0]
/-- The view class of each of the seven states of the `11N` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `4` (the robot at `z`), state `3` is class `5` (the robot at `p`), and states `4`, `5`, `6` are class `6` (the distance-2 pair). Used as the `cls` table by `zp_tab11N`. -/
def zp_cls11N : Fin 7 → Fin 7 := ![0, 2, 4, 5, 6, 6, 6]
/-- The adversary frame of each of the seven states of the `11N` lasso, as an index into `zp_frC`: frames `0, 0, 0` (the identity) in states `0`, `1`, `2`, then frame `2` (`Equiv.swap a e`) in states `3`, `4`, `5`, `6`. Used as the `fl` table by `zp_tab11N`. -/
def zp_fl11N : Fin 7 → Fin 6 := ![0, 0, 0, 2, 2, 2, 2]

/-- The seven local configurations of the lasso for the case `mL = some 1` (leaf along `b`), `mZ = some 2` (`z` along `e`) and `mD = none` (distance-2 pair stays), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx12N` and checked by `zp_tab12N`. -/
def zp_orb12N : Fin 7 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, true, false), (false, true, false)],
    ![(false, false, true), (true, true, false), (false, true, true)],
    ![(false, true, true), (true, true, false), (false, true, true)],
    ![(false, true, true), (true, true, false), (false, true, true)],
    ![(false, true, true), (true, true, false), (false, true, true)]]
/-- The successor state of the `12N` lasso: states `0` through `5` advance to the next state, and state `6` returns to state `4`, closing the cycle `4 → 5 → 6 → 4`. -/
def zp_nx12N : Fin 7 → Fin 7 := ![1, 2, 3, 4, 5, 6, 4]
/-- The active robot of each of the seven states of the `12N` lasso, in round-robin order: `0, 1, 2, 0, 1, 2, 0`, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab12N`. -/
def zp_ac12N : Fin 7 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0]
/-- The view class of each of the seven states of the `12N` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `4` (the robot at `z`), state `3` is class `5` (the robot at `p`), and states `4`, `5`, `6` are class `6` (the distance-2 pair). Used as the `cls` table by `zp_tab12N`. -/
def zp_cls12N : Fin 7 → Fin 7 := ![0, 2, 4, 5, 6, 6, 6]
/-- The adversary frame of each of the seven states of the `12N` lasso, as an index into `zp_frC`: frames `0, 0, 0` (the identity) in states `0`, `1`, `2`, then frame `1` (`Equiv.swap a b`) in states `3`, `4`, `5`, `6`. Used as the `fl` table by `zp_tab12N`. -/
def zp_fl12N : Fin 7 → Fin 6 := ![0, 0, 0, 1, 1, 1, 1]

/-- The seven local configurations of the lasso for the case `mL = some 2` (leaf along `e`), `mZ = some 1` (`z` along `b`) and `mD = none` (distance-2 pair stays), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx21N` and checked by `zp_tab21N`. -/
def zp_orb21N : Fin 7 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, true, false), (false, true, false)],
    ![(false, false, true), (true, true, false), (false, false, false)],
    ![(false, false, false), (true, true, false), (false, false, false)],
    ![(false, false, false), (true, true, false), (false, false, false)],
    ![(false, false, false), (true, true, false), (false, false, false)]]
/-- The successor state of the `21N` lasso: states `0` through `5` advance to the next state, and state `6` returns to state `4`, closing the cycle `4 → 5 → 6 → 4`. -/
def zp_nx21N : Fin 7 → Fin 7 := ![1, 2, 3, 4, 5, 6, 4]
/-- The active robot of each of the seven states of the `21N` lasso, in round-robin order: `0, 1, 2, 0, 1, 2, 0`, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab21N`. -/
def zp_ac21N : Fin 7 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0]
/-- The view class of each of the seven states of the `21N` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `4` (the robot at `z`), state `3` is class `5` (the robot at `p`), and states `4`, `5`, `6` are class `6` (the distance-2 pair). Used as the `cls` table by `zp_tab21N`. -/
def zp_cls21N : Fin 7 → Fin 7 := ![0, 2, 4, 5, 6, 6, 6]
/-- The adversary frame of each of the seven states of the `21N` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0` and `2`, frame `3` (`Equiv.swap b e`) in state `1`, and frame `2` (`Equiv.swap a e`) in states `3`, `4`, `5`, `6`. Used as the `fl` table by `zp_tab21N`. -/
def zp_fl21N : Fin 7 → Fin 6 := ![0, 3, 0, 2, 2, 2, 2]

/-- The seven local configurations of the lasso for the case `mL = some 2` (leaf along `e`), `mZ = some 2` (`z` along `e`) and `mD = none` (distance-2 pair stays), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx22N` and checked by `zp_tab22N`. -/
def zp_orb22N : Fin 7 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, true, false), (false, true, false)],
    ![(false, false, true), (true, true, false), (false, true, true)],
    ![(false, true, true), (true, true, false), (false, true, true)],
    ![(false, true, true), (true, true, false), (false, true, true)],
    ![(false, true, true), (true, true, false), (false, true, true)]]
/-- The successor state of the `22N` lasso: states `0` through `5` advance to the next state, and state `6` returns to state `4`, closing the cycle `4 → 5 → 6 → 4`. -/
def zp_nx22N : Fin 7 → Fin 7 := ![1, 2, 3, 4, 5, 6, 4]
/-- The active robot of each of the seven states of the `22N` lasso, in round-robin order: `0, 1, 2, 0, 1, 2, 0`, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab22N`. -/
def zp_ac22N : Fin 7 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0]
/-- The view class of each of the seven states of the `22N` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `4` (the robot at `z`), state `3` is class `5` (the robot at `p`), and states `4`, `5`, `6` are class `6` (the distance-2 pair). Used as the `cls` table by `zp_tab22N`. -/
def zp_cls22N : Fin 7 → Fin 7 := ![0, 2, 4, 5, 6, 6, 6]
/-- The adversary frame of each of the seven states of the `22N` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0` and `2`, frame `3` (`Equiv.swap b e`) in state `1`, and frame `1` (`Equiv.swap a b`) in states `3`, `4`, `5`, `6`. Used as the `fl` table by `zp_tab22N`. -/
def zp_fl22N : Fin 7 → Fin 6 := ![0, 3, 0, 1, 1, 1, 1]

/-- The thirty-two local configurations of the lasso for the case `mL = some 1` (leaf along `b`), `mZ = some 1` (`z` along `b`) and `mD = some 0` (distance-2 pair along `a`), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx110` and checked by `zp_tab110`. -/
def zp_orb110 : Fin 32 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, true)],
    ![(false, true, false), (true, false, true), (false, true, true)],
    ![(false, true, false), (true, false, true), (false, true, true)],
    ![(false, true, false), (true, false, true), (false, false, true)],
    ![(false, true, false), (true, false, true), (false, false, true)],
    ![(false, true, false), (false, false, true), (false, false, true)],
    ![(false, true, false), (false, false, true), (true, false, true)],
    ![(false, true, false), (false, false, true), (true, false, true)],
    ![(false, true, false), (false, true, true), (true, false, true)],
    ![(false, true, false), (false, true, true), (true, false, true)],
    ![(false, true, true), (false, true, true), (true, false, true)],
    ![(false, true, true), (false, true, false), (true, false, true)],
    ![(false, true, true), (false, true, false), (true, false, true)],
    ![(false, false, true), (false, true, false), (true, false, true)],
    ![(false, false, true), (false, true, false), (true, false, true)],
    ![(false, false, true), (false, true, false), (false, false, true)],
    ![(true, false, true), (false, true, false), (false, false, true)],
    ![(true, false, true), (false, true, false), (false, false, true)],
    ![(true, false, true), (false, true, false), (false, true, true)],
    ![(true, false, true), (false, true, false), (false, true, true)],
    ![(true, false, true), (false, true, true), (false, true, true)],
    ![(true, false, true), (false, true, true), (false, true, false)],
    ![(true, false, true), (false, true, true), (false, true, false)],
    ![(true, false, true), (false, false, true), (false, true, false)],
    ![(true, false, true), (false, false, true), (false, true, false)],
    ![(false, false, true), (false, false, true), (false, true, false)]]
/-- The successor state of the `110` lasso: states `0` through `30` advance to the next state, and state `31` returns to state `2`, closing the cycle `2 → 3 → ⋯ → 31 → 2`. -/
def zp_nx110 : Fin 32 → Fin 32 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 2]
/-- The active robot of each of the thirty-two states of the `110` lasso, in round-robin order: `0, 1, 2` repeated, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab110`. -/
def zp_ac110 : Fin 32 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]
/-- The view class of each of the thirty-two states of the `110` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `3` (the robot at `w`), state `3` is class `4` (the robot at `z`), and from state `4` on the classes repeat with period five as `3, 5, 6, 3, 4` (the robots at `w`, `p`, the distance-2 pair, `w` and `z`). Used as the `cls` table by `zp_tab110`. -/
def zp_cls110 : Fin 32 → Fin 7 := ![0, 2, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6]
/-- The adversary frame of each of the thirty-two states of the `110` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0`, `2`, `3`, `9`–`13`, `19`–`23` and `29`–`31`, frame `3` (`Equiv.swap b e`) in state `1`, and frame `2` (`Equiv.swap a e`) in states `4`–`8`, `14`–`18` and `24`–`28`. Used as the `fl` table by `zp_tab110`. -/
def zp_fl110 : Fin 32 → Fin 6 := ![0, 3, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0]

/-- The thirty-two local configurations of the lasso for the case `mL = some 1` (leaf along `b`), `mZ = some 2` (`z` along `e`) and `mD = some 0` (distance-2 pair along `a`), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx120` and checked by `zp_tab120`. -/
def zp_orb120 : Fin 32 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, false), (true, false, true), (false, true, false)],
    ![(false, false, false), (true, false, true), (false, true, false)],
    ![(false, false, false), (true, false, true), (false, false, false)],
    ![(false, true, false), (true, false, true), (false, false, false)],
    ![(false, true, false), (true, false, true), (false, false, false)],
    ![(false, true, false), (true, false, true), (false, false, true)],
    ![(false, true, false), (true, false, true), (false, false, true)],
    ![(false, true, false), (false, false, true), (false, false, true)],
    ![(false, true, false), (false, false, true), (true, false, true)],
    ![(false, true, false), (false, false, true), (true, false, true)],
    ![(false, true, false), (false, false, false), (true, false, true)],
    ![(false, true, false), (false, false, false), (true, false, true)],
    ![(false, false, false), (false, false, false), (true, false, true)],
    ![(false, false, false), (false, true, false), (true, false, true)],
    ![(false, false, false), (false, true, false), (true, false, true)],
    ![(false, false, true), (false, true, false), (true, false, true)],
    ![(false, false, true), (false, true, false), (true, false, true)],
    ![(false, false, true), (false, true, false), (false, false, true)],
    ![(true, false, true), (false, true, false), (false, false, true)],
    ![(true, false, true), (false, true, false), (false, false, true)],
    ![(true, false, true), (false, true, false), (false, false, false)],
    ![(true, false, true), (false, true, false), (false, false, false)],
    ![(true, false, true), (false, false, false), (false, false, false)],
    ![(true, false, true), (false, false, false), (false, true, false)],
    ![(true, false, true), (false, false, false), (false, true, false)],
    ![(true, false, true), (false, false, true), (false, true, false)],
    ![(true, false, true), (false, false, true), (false, true, false)],
    ![(false, false, true), (false, false, true), (false, true, false)]]
/-- The successor state of the `120` lasso: states `0` through `30` advance to the next state, and state `31` returns to state `2`, closing the cycle `2 → 3 → ⋯ → 31 → 2`. -/
def zp_nx120 : Fin 32 → Fin 32 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 2]
/-- The active robot of each of the thirty-two states of the `120` lasso, in round-robin order: `0, 1, 2` repeated, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab120`. -/
def zp_ac120 : Fin 32 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]
/-- The view class of each of the thirty-two states of the `120` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `3` (the robot at `w`), state `3` is class `4` (the robot at `z`), and from state `4` on the classes repeat with period five as `3, 5, 6, 3, 4` (the robots at `w`, `p`, the distance-2 pair, `w` and `z`). Used as the `cls` table by `zp_tab120`. -/
def zp_cls120 : Fin 32 → Fin 7 := ![0, 2, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6]
/-- The adversary frame of each of the thirty-two states of the `120` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0`, `2`, `3`, `9`–`13`, `19`–`23` and `29`–`31`, frame `3` (`Equiv.swap b e`) in state `1`, and frame `1` (`Equiv.swap a b`) in states `4`–`8`, `14`–`18` and `24`–`28`. Used as the `fl` table by `zp_tab120`. -/
def zp_fl120 : Fin 32 → Fin 6 := ![0, 3, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0]

/-- The thirty-two local configurations of the lasso for the case `mL = some 2` (leaf along `e`), `mZ = some 1` (`z` along `b`) and `mD = some 0` (distance-2 pair along `a`), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx210` and checked by `zp_tab210`. -/
def zp_orb210 : Fin 32 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, true)],
    ![(false, true, false), (true, false, true), (false, true, true)],
    ![(false, true, false), (true, false, true), (false, true, true)],
    ![(false, true, false), (true, false, true), (false, false, true)],
    ![(false, true, false), (true, false, true), (false, false, true)],
    ![(false, true, false), (false, false, true), (false, false, true)],
    ![(false, true, false), (false, false, true), (true, false, true)],
    ![(false, true, false), (false, false, true), (true, false, true)],
    ![(false, true, false), (false, true, true), (true, false, true)],
    ![(false, true, false), (false, true, true), (true, false, true)],
    ![(false, true, true), (false, true, true), (true, false, true)],
    ![(false, true, true), (false, true, false), (true, false, true)],
    ![(false, true, true), (false, true, false), (true, false, true)],
    ![(false, false, true), (false, true, false), (true, false, true)],
    ![(false, false, true), (false, true, false), (true, false, true)],
    ![(false, false, true), (false, true, false), (false, false, true)],
    ![(true, false, true), (false, true, false), (false, false, true)],
    ![(true, false, true), (false, true, false), (false, false, true)],
    ![(true, false, true), (false, true, false), (false, true, true)],
    ![(true, false, true), (false, true, false), (false, true, true)],
    ![(true, false, true), (false, true, true), (false, true, true)],
    ![(true, false, true), (false, true, true), (false, true, false)],
    ![(true, false, true), (false, true, true), (false, true, false)],
    ![(true, false, true), (false, false, true), (false, true, false)],
    ![(true, false, true), (false, false, true), (false, true, false)],
    ![(false, false, true), (false, false, true), (false, true, false)]]
/-- The successor state of the `210` lasso: states `0` through `30` advance to the next state, and state `31` returns to state `2`, closing the cycle `2 → 3 → ⋯ → 31 → 2`. -/
def zp_nx210 : Fin 32 → Fin 32 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 2]
/-- The active robot of each of the thirty-two states of the `210` lasso, in round-robin order: `0, 1, 2` repeated, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab210`. -/
def zp_ac210 : Fin 32 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]
/-- The view class of each of the thirty-two states of the `210` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `3` (the robot at `w`), state `3` is class `4` (the robot at `z`), and from state `4` on the classes repeat with period five as `3, 5, 6, 3, 4` (the robots at `w`, `p`, the distance-2 pair, `w` and `z`). Used as the `cls` table by `zp_tab210`. -/
def zp_cls210 : Fin 32 → Fin 7 := ![0, 2, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6]
/-- The adversary frame of each of the thirty-two states of the `210` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0`, `1`, `2`, `3`, `9`–`13`, `19`–`23` and `29`–`31`, and frame `2` (`Equiv.swap a e`) in states `4`–`8`, `14`–`18` and `24`–`28`. Used as the `fl` table by `zp_tab210`. -/
def zp_fl210 : Fin 32 → Fin 6 := ![0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0]

/-- The thirty-two local configurations of the lasso for the case `mL = some 2` (leaf along `e`), `mZ = some 2` (`z` along `e`) and `mD = some 0` (distance-2 pair along `a`), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx220` and checked by `zp_tab220`. -/
def zp_orb220 : Fin 32 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, false), (true, false, true), (false, true, false)],
    ![(false, false, false), (true, false, true), (false, true, false)],
    ![(false, false, false), (true, false, true), (false, false, false)],
    ![(false, true, false), (true, false, true), (false, false, false)],
    ![(false, true, false), (true, false, true), (false, false, false)],
    ![(false, true, false), (true, false, true), (false, false, true)],
    ![(false, true, false), (true, false, true), (false, false, true)],
    ![(false, true, false), (false, false, true), (false, false, true)],
    ![(false, true, false), (false, false, true), (true, false, true)],
    ![(false, true, false), (false, false, true), (true, false, true)],
    ![(false, true, false), (false, false, false), (true, false, true)],
    ![(false, true, false), (false, false, false), (true, false, true)],
    ![(false, false, false), (false, false, false), (true, false, true)],
    ![(false, false, false), (false, true, false), (true, false, true)],
    ![(false, false, false), (false, true, false), (true, false, true)],
    ![(false, false, true), (false, true, false), (true, false, true)],
    ![(false, false, true), (false, true, false), (true, false, true)],
    ![(false, false, true), (false, true, false), (false, false, true)],
    ![(true, false, true), (false, true, false), (false, false, true)],
    ![(true, false, true), (false, true, false), (false, false, true)],
    ![(true, false, true), (false, true, false), (false, false, false)],
    ![(true, false, true), (false, true, false), (false, false, false)],
    ![(true, false, true), (false, false, false), (false, false, false)],
    ![(true, false, true), (false, false, false), (false, true, false)],
    ![(true, false, true), (false, false, false), (false, true, false)],
    ![(true, false, true), (false, false, true), (false, true, false)],
    ![(true, false, true), (false, false, true), (false, true, false)],
    ![(false, false, true), (false, false, true), (false, true, false)]]
/-- The successor state of the `220` lasso: states `0` through `30` advance to the next state, and state `31` returns to state `2`, closing the cycle `2 → 3 → ⋯ → 31 → 2`. Used as the `nx` table by `zp_tab220`. -/
def zp_nx220 : Fin 32 → Fin 32 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 2]
/-- The active robot of each of the thirty-two states of the `220` lasso, in round-robin order: `0, 1, 2` repeated, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab220`. -/
def zp_ac220 : Fin 32 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]
/-- The view class of each of the thirty-two states of the `220` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `3` (the robot at `w`), state `3` is class `4` (the robot at `z`), and from state `4` on the classes repeat with period five as `3, 5, 6, 3, 4` (the robots at `w`, `p`, the distance-2 pair, `w` and `z`). Used as the `cls` table by `zp_tab220`. -/
def zp_cls220 : Fin 32 → Fin 7 := ![0, 2, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6, 3, 4, 3, 5, 6]
/-- The adversary frame of each of the thirty-two states of the `220` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0`–`3`, `9`–`13`, `19`–`23` and `29`–`31`, and frame `1` (`Equiv.swap a b`) in states `4`–`8`, `14`–`18` and `24`–`28`. Used as the `fl` table by `zp_tab220`. -/
def zp_fl220 : Fin 32 → Fin 6 := ![0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0]

/-- The eighteen local configurations of the lasso for the case `mL = some 1` (leaf along `b`), `mZ = some 1` (`z` along `b`) and `mD = some 1` (distance-2 pair along `b`), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx111` and checked by `zp_tab111`. -/
def zp_orb111 : Fin 18 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, true)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, false), (true, false, true), (false, true, true)],
    ![(false, false, false), (true, false, false), (false, true, true)],
    ![(false, false, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)]]
/-- The successor state of the `111` lasso: states `0` through `16` advance to the next state, and state `17` returns to state `0`, closing the cycle through all eighteen states. Used as the `nx` table by `zp_tab111`. -/
def zp_nx111 : Fin 18 → Fin 18 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0]
/-- The active robot of each of the eighteen states of the `111` lasso, in round-robin order: `0, 1, 2` repeated, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab111`. -/
def zp_ac111 : Fin 18 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
/-- The view class of each of the eighteen states of the `111` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `3` (the robot at `w`), state `3` is class `4` (the robot at `z`), state `4` is class `3` (the robot at `w`), state `5` is class `5` (the robot at `p`), state `6` is class `6` (the distance-2 pair), states `7` and `8` are class `1` (an endpoint of the path), state `9` is class `0` (the centre of the path), and states `10`–`17` repeat the pattern `2, 3, 4, 3, 5, 6, 1, 1`. Used as the `cls` table by `zp_tab111`. -/
def zp_cls111 : Fin 18 → Fin 7 := ![0, 2, 3, 4, 3, 5, 6, 1, 1, 0, 2, 3, 4, 3, 5, 6, 1, 1]
/-- The adversary frame of each of the eighteen states of the `111` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0`, `2`, `3`, `7`, `9`, `11`, `12` and `16`, frame `3` (`Equiv.swap b e`) in states `1` and `10`, frame `2` (`Equiv.swap a e`) in states `4`, `5`, `6`, `13`, `14` and `15`, and frame `1` (`Equiv.swap a b`) in states `8` and `17`. Used as the `fl` table by `zp_tab111`. -/
def zp_fl111 : Fin 18 → Fin 6 := ![0, 3, 0, 0, 2, 2, 2, 0, 1, 0, 3, 0, 0, 2, 2, 2, 0, 1]

/-- The eighteen local configurations of the lasso for the case `mL = some 1` (leaf along `b`), `mZ = some 2` (`z` along `e`) and `mD = some 1` (distance-2 pair along `b`), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx121` and checked by `zp_tab121`. -/
def zp_orb121 : Fin 18 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, true)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, false), (true, false, true), (false, true, true)],
    ![(false, false, false), (true, false, false), (false, true, true)],
    ![(false, false, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)]]
/-- The successor state of the `121` lasso: states `0` through `16` advance to the next state, and state `17` returns to state `0`, closing the cycle through all eighteen states. Used as the `nx` table by `zp_tab121`. -/
def zp_nx121 : Fin 18 → Fin 18 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0]
/-- The active robot of each of the eighteen states of the `121` lasso, in round-robin order: `0, 1, 2` repeated, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab121`. -/
def zp_ac121 : Fin 18 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
/-- The view class of each of the eighteen states of the `121` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `3` (the robot at `w`), state `3` is class `4` (the robot at `z`), state `4` is class `3` (the robot at `w`), state `5` is class `5` (the robot at `p`), state `6` is class `6` (the distance-2 pair), states `7` and `8` are class `1` (an endpoint of the path), state `9` is class `0` (the centre of the path), and states `10`–`17` repeat the pattern `2, 3, 4, 3, 5, 6, 1, 1`. Used as the `cls` table by `zp_tab121`. -/
def zp_cls121 : Fin 18 → Fin 7 := ![0, 2, 3, 4, 3, 5, 6, 1, 1, 0, 2, 3, 4, 3, 5, 6, 1, 1]
/-- The adversary frame of each of the eighteen states of the `121` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0`, `2`, `7`, `9`, `11` and `16`, frame `3` (`Equiv.swap b e`) in states `1`, `3`, `10` and `12`, frame `2` (`Equiv.swap a e`) in states `4`, `5`, `6`, `13`, `14` and `15`, and frame `1` (`Equiv.swap a b`) in states `8` and `17`. Used as the `fl` table by `zp_tab121`. -/
def zp_fl121 : Fin 18 → Fin 6 := ![0, 3, 0, 3, 2, 2, 2, 0, 1, 0, 3, 0, 3, 2, 2, 2, 0, 1]

/-- The eighteen local configurations of the lasso for the case `mL = some 2` (leaf along `e`), `mZ = some 1` (`z` along `b`) and `mD = some 1` (distance-2 pair along `b`), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx211` and checked by `zp_tab211`. -/
def zp_orb211 : Fin 18 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, true)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, false), (true, false, true), (false, true, true)],
    ![(false, false, false), (true, false, false), (false, true, true)],
    ![(false, false, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)]]
/-- The successor state of the `211` lasso: states `0` through `16` advance to the next state, and state `17` returns to state `0`, closing the cycle through all eighteen states. Used as the `nx` table by `zp_tab211`. -/
def zp_nx211 : Fin 18 → Fin 18 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0]
/-- The active robot of each of the eighteen states of the `211` lasso, in round-robin order: `0, 1, 2` repeated, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab211`. -/
def zp_ac211 : Fin 18 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
/-- The view class of each of the eighteen states of the `211` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `3` (the robot at `w`), state `3` is class `4` (the robot at `z`), state `4` is class `3` (the robot at `w`), state `5` is class `5` (the robot at `p`), state `6` is class `6` (the distance-2 pair), states `7` and `8` are class `1` (an endpoint of the path), state `9` is class `0` (the centre of the path), and states `10`–`17` repeat the pattern `2, 3, 4, 3, 5, 6, 1, 1`. Used as the `cls` table by `zp_tab211`. -/
def zp_cls211 : Fin 18 → Fin 7 := ![0, 2, 3, 4, 3, 5, 6, 1, 1, 0, 2, 3, 4, 3, 5, 6, 1, 1]
/-- The adversary frame of each of the eighteen states of the `211` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0`, `1`, `2`, `3`, `7`, `9`, `10`, `11`, `12` and `16`, frame `2` (`Equiv.swap a e`) in states `4`, `5`, `6`, `13`, `14` and `15`, and frame `1` (`Equiv.swap a b`) in states `8` and `17`. Used as the `fl` table by `zp_tab211`. -/
def zp_fl211 : Fin 18 → Fin 6 := ![0, 0, 0, 0, 2, 2, 2, 0, 1, 0, 0, 0, 0, 2, 2, 2, 0, 1]

/-- The eighteen local configurations of the lasso for the case `mL = some 2` (leaf along `e`), `mZ = some 2` (`z` along `e`) and `mD = some 1` (distance-2 pair along `b`), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx221` and checked by `zp_tab221`. -/
def zp_orb221 : Fin 18 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, true)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, true), (true, false, true), (false, true, true)],
    ![(false, false, false), (true, false, true), (false, true, true)],
    ![(false, false, false), (true, false, false), (false, true, true)],
    ![(false, false, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)]]
/-- The successor state of the `221` lasso: states `0` through `16` advance to the next state, and state `17` returns to state `0`, closing the cycle through all eighteen states. Used as the `nx` table by `zp_tab221`. -/
def zp_nx221 : Fin 18 → Fin 18 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0]
/-- The active robot of each of the eighteen states of the `221` lasso, in round-robin order: `0, 1, 2` repeated, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab221`. -/
def zp_ac221 : Fin 18 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
/-- The view class of each of the eighteen states of the `221` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `3` (the robot at `w`), state `3` is class `4` (the robot at `z`), state `4` is class `3` (the robot at `w`), state `5` is class `5` (the robot at `p`), state `6` is class `6` (the distance-2 pair), states `7` and `8` are class `1` (an endpoint of the path), state `9` is class `0` (the centre of the path), and states `10`–`17` repeat the pattern `2, 3, 4, 3, 5, 6, 1, 1`. Used as the `cls` table by `zp_tab221`. -/
def zp_cls221 : Fin 18 → Fin 7 := ![0, 2, 3, 4, 3, 5, 6, 1, 1, 0, 2, 3, 4, 3, 5, 6, 1, 1]
/-- The adversary frame of each of the eighteen states of the `221` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0`, `1`, `2`, `7`, `9`, `10`, `11` and `16`, frame `3` (`Equiv.swap b e`) in states `3` and `12`, frame `2` (`Equiv.swap a e`) in states `4`, `5`, `6`, `13`, `14` and `15`, and frame `1` (`Equiv.swap a b`) in states `8` and `17`. Used as the `fl` table by `zp_tab221`. -/
def zp_fl221 : Fin 18 → Fin 6 := ![0, 0, 0, 3, 2, 2, 2, 0, 1, 0, 0, 0, 3, 2, 2, 2, 0, 1]

/-- The eighteen local configurations of the lasso for the case `mL = some 1` (leaf along `b`), `mZ = some 1` (`z` along `b`) and `mD = some 2` (distance-2 pair along `e`), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx112` and checked by `zp_tab112`. -/
def zp_orb112 : Fin 18 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, true)],
    ![(true, true, true), (true, false, true), (false, true, true)],
    ![(true, true, true), (true, false, true), (false, true, true)],
    ![(true, true, true), (true, false, true), (false, true, true)],
    ![(true, true, false), (true, false, true), (false, true, true)],
    ![(true, true, false), (true, false, false), (false, true, true)],
    ![(true, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)]]
/-- The successor state of the `112` lasso: states `0` through `16` advance to the next state, and state `17` returns to state `0`, closing the cycle through all eighteen states. Used as the `nx` table by `zp_tab112`. -/
def zp_nx112 : Fin 18 → Fin 18 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0]
/-- The active robot of each of the eighteen states of the `112` lasso, in round-robin order: `0, 1, 2` repeated, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab112`. -/
def zp_ac112 : Fin 18 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
/-- The view class of each of the eighteen states of the `112` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `3` (the robot at `w`), state `3` is class `4` (the robot at `z`), state `4` is class `3` (the robot at `w`), state `5` is class `5` (the robot at `p`), state `6` is class `6` (the distance-2 pair), states `7` and `8` are class `1` (an endpoint of the path), state `9` is class `0` (the centre of the path), and states `10`–`17` repeat the pattern `2, 3, 4, 3, 5, 6, 1, 1`. Used as the `cls` table by `zp_tab112`. -/
def zp_cls112 : Fin 18 → Fin 7 := ![0, 2, 3, 4, 3, 5, 6, 1, 1, 0, 2, 3, 4, 3, 5, 6, 1, 1]
/-- The adversary frame of each of the eighteen states of the `112` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0`, `2`, `3`, `8`, `9` and `16`, frame `3` (`Equiv.swap b e`) in state `1`, frame `2` (`Equiv.swap a e`) in states `4`, `5`, `6`, `13` and `14`, frame `1` (`Equiv.swap a b`) in states `7`, `11`, `12` and `17`, frame `5` (`Equiv.swap a b * Equiv.swap b e`) in state `10`, and frame `4` (`Equiv.swap a b * Equiv.swap a e`) in state `15`. Used as the `fl` table by `zp_tab112`. -/
def zp_fl112 : Fin 18 → Fin 6 := ![0, 3, 0, 0, 2, 2, 2, 1, 0, 0, 5, 1, 1, 2, 2, 4, 0, 1]

/-- The eighteen local configurations of the lasso for the case `mL = some 1` (leaf along `b`), `mZ = some 2` (`z` along `e`) and `mD = some 2` (distance-2 pair along `e`), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx122` and checked by `zp_tab122`. -/
def zp_orb122 : Fin 18 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, true)],
    ![(true, true, true), (true, false, true), (false, true, true)],
    ![(true, true, true), (true, false, true), (false, true, true)],
    ![(true, true, true), (true, false, true), (false, true, true)],
    ![(true, true, false), (true, false, true), (false, true, true)],
    ![(true, true, false), (true, false, false), (false, true, true)],
    ![(true, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)]]
/-- The successor state of the `122` lasso: states `0` through `16` advance to the next state, and state `17` returns to state `0`, closing the cycle through all eighteen states. Used as the `nx` table by `zp_tab122`. -/
def zp_nx122 : Fin 18 → Fin 18 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0]
/-- The active robot of each of the eighteen states of the `122` lasso, in round-robin order: `0, 1, 2` repeated, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab122`. -/
def zp_ac122 : Fin 18 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
/-- The view class of each of the eighteen states of the `122` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `3` (the robot at `w`), state `3` is class `4` (the robot at `z`), state `4` is class `3` (the robot at `w`), state `5` is class `5` (the robot at `p`), state `6` is class `6` (the distance-2 pair), states `7` and `8` are class `1` (an endpoint of the path), state `9` is class `0` (the centre of the path), and states `10`–`17` repeat the pattern `2, 3, 4, 3, 5, 6, 1, 1`. Used as the `cls` table by `zp_tab122`. -/
def zp_cls122 : Fin 18 → Fin 7 := ![0, 2, 3, 4, 3, 5, 6, 1, 1, 0, 2, 3, 4, 3, 5, 6, 1, 1]
/-- The adversary frame of each of the eighteen states of the `122` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0`, `2`, `8`, `9` and `16`, frame `3` (`Equiv.swap b e`) in states `1` and `3`, frame `2` (`Equiv.swap a e`) in states `4`, `5`, `6`, `13` and `14`, frame `1` (`Equiv.swap a b`) in states `7`, `11` and `17`, frame `5` (`Equiv.swap a b * Equiv.swap b e`) in states `10` and `12`, and frame `4` (`Equiv.swap a b * Equiv.swap a e`) in state `15`. Used as the `fl` table by `zp_tab122`. -/
def zp_fl122 : Fin 18 → Fin 6 := ![0, 3, 0, 3, 2, 2, 2, 1, 0, 0, 5, 1, 5, 2, 2, 4, 0, 1]

/-- The eighteen local configurations of the lasso for the case `mL = some 2` (leaf along `e`), `mZ = some 1` (`z` along `b`) and `mD = some 2` (distance-2 pair along `e`), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx212` and checked by `zp_tab212`. -/
def zp_orb212 : Fin 18 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, true)],
    ![(true, true, true), (true, false, true), (false, true, true)],
    ![(true, true, true), (true, false, true), (false, true, true)],
    ![(true, true, true), (true, false, true), (false, true, true)],
    ![(true, true, false), (true, false, true), (false, true, true)],
    ![(true, true, false), (true, false, false), (false, true, true)],
    ![(true, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)]]
/-- The successor state of the `212` lasso: states `0` through `16` advance to the next state, and state `17` returns to state `0`, closing the cycle through all eighteen states. Used as the `nx` table by `zp_tab212`. -/
def zp_nx212 : Fin 18 → Fin 18 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0]
/-- The active robot of each of the eighteen states of the `212` lasso, in round-robin order: `0, 1, 2` repeated, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab212`. -/
def zp_ac212 : Fin 18 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
/-- The view class of each of the eighteen states of the `212` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `3` (the robot at `w`), state `3` is class `4` (the robot at `z`), state `4` is class `3` (the robot at `w`), state `5` is class `5` (the robot at `p`), state `6` is class `6` (the distance-2 pair), states `7` and `8` are class `1` (an endpoint of the path), state `9` is class `0` (the centre of the path), and states `10`–`17` repeat the pattern `2, 3, 4, 3, 5, 6, 1, 1`. Used as the `cls` table by `zp_tab212`. -/
def zp_cls212 : Fin 18 → Fin 7 := ![0, 2, 3, 4, 3, 5, 6, 1, 1, 0, 2, 3, 4, 3, 5, 6, 1, 1]
/-- The adversary frame of each of the eighteen states of the `212` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0`, `1`, `2`, `3`, `8`, `9` and `16`, frame `2` (`Equiv.swap a e`) in states `4`, `5`, `6`, `13` and `14`, frame `1` (`Equiv.swap a b`) in states `7`, `10`, `11`, `12` and `17`, and frame `4` (`Equiv.swap a b * Equiv.swap a e`) in state `15`. Used as the `fl` table by `zp_tab212`. -/
def zp_fl212 : Fin 18 → Fin 6 := ![0, 0, 0, 0, 2, 2, 2, 1, 0, 0, 1, 1, 1, 2, 2, 4, 0, 1]

/-- The eighteen local configurations of the lasso for the case `mL = some 2` (leaf along `e`), `mZ = some 2` (`z` along `e`) and `mD = some 2` (distance-2 pair along `e`), one `Fin 3 → SV` entry per state for the robots `0`, `1`, `2`, to be read with the successor `zp_nx222` and checked by `zp_tab222`. -/
def zp_orb222 : Fin 18 → Fin 3 → SV :=
  ![![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, false), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, false, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, false)],
    ![(false, true, true), (true, false, true), (false, true, true)],
    ![(true, true, true), (true, false, true), (false, true, true)],
    ![(true, true, true), (true, false, true), (false, true, true)],
    ![(true, true, true), (true, false, true), (false, true, true)],
    ![(true, true, false), (true, false, true), (false, true, true)],
    ![(true, true, false), (true, false, false), (false, true, true)],
    ![(true, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, true)],
    ![(false, true, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)],
    ![(false, false, false), (true, false, false), (false, true, false)]]
/-- The successor state of the `222` lasso: states `0` through `16` advance to the next state, and state `17` returns to state `0`, closing the cycle through all eighteen states. Used as the `nx` table by `zp_tab222`. -/
def zp_nx222 : Fin 18 → Fin 18 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0]
/-- The active robot of each of the eighteen states of the `222` lasso, in round-robin order: `0, 1, 2` repeated, for the robots `0`, `1`, `2`. Used as the `ac` table by `zp_tab222`. -/
def zp_ac222 : Fin 18 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
/-- The view class of each of the eighteen states of the `222` lasso, as an index into `zp_ccT`, `zp_cvT` and `zp_ansT`: state `0` is class `0` (the centre of the path), state `1` is class `2` (a leaf of the star), state `2` is class `3` (the robot at `w`), state `3` is class `4` (the robot at `z`), state `4` is class `3` (the robot at `w`), state `5` is class `5` (the robot at `p`), state `6` is class `6` (the distance-2 pair), states `7` and `8` are class `1` (an endpoint of the path), state `9` is class `0` (the centre of the path), and states `10`–`17` repeat the pattern `2, 3, 4, 3, 5, 6, 1, 1`. Used as the `cls` table by `zp_tab222`. -/
def zp_cls222 : Fin 18 → Fin 7 := ![0, 2, 3, 4, 3, 5, 6, 1, 1, 0, 2, 3, 4, 3, 5, 6, 1, 1]
/-- The adversary frame of each of the eighteen states of the `222` lasso, as an index into `zp_frC`: frame `0` (the identity) in states `0`, `1`, `2`, `8`, `9` and `16`, frame `3` (`Equiv.swap b e`) in state `3`, frame `2` (`Equiv.swap a e`) in states `4`, `5`, `6`, `13` and `14`, frame `1` (`Equiv.swap a b`) in states `7`, `10`, `11` and `17`, frame `5` (`Equiv.swap a b * Equiv.swap b e`) in state `12`, and frame `4` (`Equiv.swap a b * Equiv.swap a e`) in state `15`. Used as the `fl` table by `zp_tab222`. -/
def zp_fl222 : Fin 18 → Fin 6 := ![0, 0, 0, 3, 2, 2, 2, 1, 0, 0, 1, 1, 5, 2, 2, 4, 0, 1]

/-- The tables of the `11N` lasso satisfy `ZpTabOk` at every state `i`, for the class tables `zp_ccT` and `zp_cvT`, the answers `zp_ansT (some 1) (some 1) none` (leaf along `b`, `z` along `b`, distance-2 pair stays), and the tables `zp_orb11N`, `zp_nx11N`, `zp_ac11N`, `zp_cls11N` and `zp_fl11N`, proved by `decide +kernel`. -/
theorem zp_tab11N : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 1) (some 1) none)
    zp_orb11N zp_nx11N zp_ac11N zp_cls11N zp_fl11N i := by
  decide +kernel

/-- The tables of the `12N` lasso satisfy `ZpTabOk` at every state `i`, for the class tables `zp_ccT` and `zp_cvT`, the answers `zp_ansT (some 1) (some 2) none` (leaf along `b`, `z` along `e`, distance-2 pair stays), and the tables `zp_orb12N`, `zp_nx12N`, `zp_ac12N`, `zp_cls12N` and `zp_fl12N`, proved by `decide +kernel`. -/
theorem zp_tab12N : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 1) (some 2) none)
    zp_orb12N zp_nx12N zp_ac12N zp_cls12N zp_fl12N i := by
  decide +kernel

/-- The tables of the `21N` lasso satisfy `ZpTabOk` at every state `i`, for the class tables `zp_ccT` and `zp_cvT`, the answers `zp_ansT (some 2) (some 1) none` (leaf along `e`, `z` along `b`, distance-2 pair stays), and the tables `zp_orb21N`, `zp_nx21N`, `zp_ac21N`, `zp_cls21N` and `zp_fl21N`, proved by `decide +kernel`. -/
theorem zp_tab21N : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 2) (some 1) none)
    zp_orb21N zp_nx21N zp_ac21N zp_cls21N zp_fl21N i := by
  decide +kernel

/-- The tables of the `22N` lasso satisfy `ZpTabOk` at every state `i`, for the class tables `zp_ccT` and `zp_cvT`, the answers `zp_ansT (some 2) (some 2) none` (leaf along `e`, `z` along `e`, distance-2 pair stays), and the tables `zp_orb22N`, `zp_nx22N`, `zp_ac22N`, `zp_cls22N` and `zp_fl22N`, proved by `decide +kernel`. -/
theorem zp_tab22N : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 2) (some 2) none)
    zp_orb22N zp_nx22N zp_ac22N zp_cls22N zp_fl22N i := by
  decide +kernel

theorem zp_tab110 : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 1) (some 1) (some 0))
    zp_orb110 zp_nx110 zp_ac110 zp_cls110 zp_fl110 i := by
  decide +kernel

theorem zp_tab120 : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 1) (some 2) (some 0))
    zp_orb120 zp_nx120 zp_ac120 zp_cls120 zp_fl120 i := by
  decide +kernel

theorem zp_tab210 : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 2) (some 1) (some 0))
    zp_orb210 zp_nx210 zp_ac210 zp_cls210 zp_fl210 i := by
  decide +kernel

theorem zp_tab220 : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 2) (some 2) (some 0))
    zp_orb220 zp_nx220 zp_ac220 zp_cls220 zp_fl220 i := by
  decide +kernel

theorem zp_tab111 : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 1) (some 1) (some 1))
    zp_orb111 zp_nx111 zp_ac111 zp_cls111 zp_fl111 i := by
  decide +kernel

theorem zp_tab121 : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 1) (some 2) (some 1))
    zp_orb121 zp_nx121 zp_ac121 zp_cls121 zp_fl121 i := by
  decide +kernel

theorem zp_tab211 : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 2) (some 1) (some 1))
    zp_orb211 zp_nx211 zp_ac211 zp_cls211 zp_fl211 i := by
  decide +kernel

theorem zp_tab221 : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 2) (some 2) (some 1))
    zp_orb221 zp_nx221 zp_ac221 zp_cls221 zp_fl221 i := by
  decide +kernel

theorem zp_tab112 : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 1) (some 1) (some 2))
    zp_orb112 zp_nx112 zp_ac112 zp_cls112 zp_fl112 i := by
  decide +kernel

theorem zp_tab122 : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 1) (some 2) (some 2))
    zp_orb122 zp_nx122 zp_ac122 zp_cls122 zp_fl122 i := by
  decide +kernel

theorem zp_tab212 : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 2) (some 1) (some 2))
    zp_orb212 zp_nx212 zp_ac212 zp_cls212 zp_fl212 i := by
  decide +kernel

theorem zp_tab222 : ∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT (some 2) (some 2) (some 2))
    zp_orb222 zp_nx222 zp_ac222 zp_cls222 zp_fl222 i := by
  decide +kernel

/-- Case of `path3_bad_starSideWStay`: the robot at `z` moves along `b` or `e` (roles of `Q1` rotate) and the robot at `p` moves onto `z` (along `a`). -/
theorem path3_bad_starSideWStayZSidePOnto (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (j : Fin d) (hj : j = b ∨ j = e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some j)
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = none)
    (i : Fin d) (hi : i = b ∨ i = e) (hZ : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y b) 1) = some i)
    (hP : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR (flipR y a) b) 1) = some a) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  clear hA
  have hae : a ≠ e := fun h => hea h.symm
  have hbe : b ≠ e := fun h => heb h.symm
  have key : ∀ (mL mZ mD : Option (Fin 3)) {N : ℕ} (orb : Fin N → Fin 3 → SV)
      (nx : Fin N → Fin N) (ac : Fin N → Fin 3) (cls : Fin N → Fin 7) (fl : Fin N → Fin 6)
      (i0 : Fin N),
      (∀ j, ZpRealises u y a b e (zp_ccT j) (zp_cvT j) (zp_ansT mL mZ mD j)) →
      orb i0 = zp_st → (ac i0).val = 0 →
      (∀ i, ZpTabOk zp_ccT zp_cvT (zp_ansT mL mZ mD) orb nx ac cls fl i) →
      ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
        (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
        (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
        ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
    intro mL mZ mD N orb nx ac cls fl i0 hR h0 hac0 htab
    refine ⟨3, by norm_num, fun r => zp_cN y a b e (zp_st r), ?_, ⟨1, zp_cNa y a b e⟩,
      ⟨0, zp_cN0 y a b e⟩, ⟨2, zp_cNb y a b e⟩, ?_⟩
    · intro j
      fin_cases j
      · exact Or.inr (Or.inl (zp_cN0 y a b e))
      · exact Or.inl (zp_cNa y a b e)
      · exact Or.inr (Or.inr (zp_cNb y a b e))
    · rw [← h0]
      exact zp_lasso u hd (by norm_num) y hab hae hbe zp_ccT zp_cvT (zp_ansT mL mZ mD) hR
        orb nx ac cls fl i0 hac0 htab
  have side : ∀ (i : Fin d), (i = b ∨ i = e) → ∀ (o : Option (Fin d)), o = some i →
      ∃ m : Option (Fin 3), (m = some 1 ∨ m = some 2) ∧ o = m.map (zp_crd a b e) := by
    intro i hi o ho
    rcases hi with h | h
    · exact ⟨some 1, Or.inl rfl, by rw [ho, h]; rfl⟩
    · exact ⟨some 2, Or.inr rfl, by rw [ho, h]; rfl⟩
  obtain ⟨mL, hmL, hLm⟩ := side j hj _ hL
  obtain ⟨mZ, hmZ, hZm⟩ := side i hi _ hZ
  have fin : ∀ mD : Option (Fin 3), ZpRealises u y a b e zp_ccD (false, false, false) mD →
      (mD = none ∨ mD = some 0 ∨ mD = some 1 ∨ mD = some 2) →
      ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
        (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
        (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
        ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
    intro mD hDR hmD
    have hR := zp_rules u y hab hae hbe mL mZ mD hE hC hLm hW hZm hP hDR
    rcases hmL with rfl | rfl <;> rcases hmZ with rfl | rfl <;>
      rcases hmD with rfl | rfl | rfl | rfl
    · exact key _ _ _ zp_orb11N zp_nx11N zp_ac11N zp_cls11N zp_fl11N 0 hR rfl rfl zp_tab11N
    · exact key _ _ _ zp_orb110 zp_nx110 zp_ac110 zp_cls110 zp_fl110 0 hR rfl rfl zp_tab110
    · exact key _ _ _ zp_orb111 zp_nx111 zp_ac111 zp_cls111 zp_fl111 0 hR rfl rfl zp_tab111
    · exact key _ _ _ zp_orb112 zp_nx112 zp_ac112 zp_cls112 zp_fl112 0 hR rfl rfl zp_tab112
    · exact key _ _ _ zp_orb12N zp_nx12N zp_ac12N zp_cls12N zp_fl12N 0 hR rfl rfl zp_tab12N
    · exact key _ _ _ zp_orb120 zp_nx120 zp_ac120 zp_cls120 zp_fl120 0 hR rfl rfl zp_tab120
    · exact key _ _ _ zp_orb121 zp_nx121 zp_ac121 zp_cls121 zp_fl121 0 hR rfl rfl zp_tab121
    · exact key _ _ _ zp_orb122 zp_nx122 zp_ac122 zp_cls122 zp_fl122 0 hR rfl rfl zp_tab122
    · exact key _ _ _ zp_orb21N zp_nx21N zp_ac21N zp_cls21N zp_fl21N 0 hR rfl rfl zp_tab21N
    · exact key _ _ _ zp_orb210 zp_nx210 zp_ac210 zp_cls210 zp_fl210 0 hR rfl rfl zp_tab210
    · exact key _ _ _ zp_orb211 zp_nx211 zp_ac211 zp_cls211 zp_fl211 0 hR rfl rfl zp_tab211
    · exact key _ _ _ zp_orb212 zp_nx212 zp_ac212 zp_cls212 zp_fl212 0 hR rfl rfl zp_tab212
    · exact key _ _ _ zp_orb22N zp_nx22N zp_ac22N zp_cls22N zp_fl22N 0 hR rfl rfl zp_tab22N
    · exact key _ _ _ zp_orb220 zp_nx220 zp_ac220 zp_cls220 zp_fl220 0 hR rfl rfl zp_tab220
    · exact key _ _ _ zp_orb221 zp_nx221 zp_ac221 zp_cls221 zp_fl221 0 hR rfl rfl zp_tab221
    · exact key _ _ _ zp_orb222 zp_nx222 zp_ac222 zp_cls222 zp_fl222 0 hR rfl rfl zp_tab222
  cases hD : u.move d (hview .none (fun r => zp_cN y a b e (zp_ccD r))
      (zp_cN y a b e (false, false, false)) (zp_frC a b e 0)) with
  | none => exact fin none (zp_realises_std u y hab hae hbe _ _ none hD) (Or.inl rfl)
  | some l =>
    by_cases hla : l = a
    · rw [hla] at hD
      exact fin (some 0) (zp_realises_std u y hab hae hbe _ _ (some 0) hD) (Or.inr (Or.inl rfl))
    by_cases hlb : l = b
    · rw [hlb] at hD
      exact fin (some 1) (zp_realises_std u y hab hae hbe _ _ (some 1) hD)
        (Or.inr (Or.inr (Or.inl rfl)))
    by_cases hle : l = e
    · rw [hle] at hD
      exact fin (some 2) (zp_realises_std u y hab hae hbe _ _ (some 2) hD)
        (Or.inr (Or.inr (Or.inr rfl)))
    exact fin (some 0) (zp_realises_tw u y hab hae hbe l hlb hle hD) (Or.inr (Or.inl rfl))

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWStayZSidePOnto
