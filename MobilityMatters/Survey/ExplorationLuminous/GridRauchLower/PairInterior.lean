module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.CornerBoxes
public import Mathlib.NumberTheory.Zsqrtd.Basic

@[expose] public section

/-!
# The adjacent pair far from the walls (subtask of hub task 157)

[Rauch2021Chirality] Lemmas 1-2 (p. 101), made rigorous for `model_grid_fsync_perpetual` (states
and colours, frames chosen per robot per round).  Far from the walls the adversary gives each
robot of an adjacent pair the frame with its partner at local east; the only freedom left is the
reflection across the pair's axis, so the joint lights and states evolve deterministically and are
eventually periodic (period at most `(col * K) ^ 2`).  Joint moves that make a tower or separate
the robots are good (`good_of_tower`, `good_sep`); a turn inside the period lets the adversary make
the net motion of a period a nontrivial rotation, so the orbit is bounded (good); otherwise the
pair is a glider along its axis.

**How the proof goes.**

1. *One robot* (`view_pair`, `dest_pair`): a robot with all four neighbours on the grid and its
   partner adjacent, through a frame naming the partner east, sees the fixed view
   `pairView (own colour) (partner colour)`; it moves by `locD act` read in the frame (a step that
   is not a unit step is no move).
2. *The pair* (`pairPol`, `pair_step`, `pair_sim`): the adversary's policy gives each robot the
   frame `eastFrame` with its partner east and local north chosen by side bits `σf J` of the joint
   states and lights `J`.  The displacements are Gaussian integers (`ℤ√(-1)`, acting on `ℤ²` by
   `pcmul`, `i` acting as the quarter turn): the first robot is at `P0 + α_t d0`, the second at
   `P0 + α_t d0 + β_t d0`, with `α_{t+1} = α_t + vA β_t`, `β_{t+1} = u β_t`, `u = 1 - vA - vB`, as
   long as both robots keep a full view and `β_t` is a unit (`coefS`).  The joint states follow the
   map `phiJ` (`Jt`).
3. *The period* (`first_repeat`, `Jt_period`, `coef_period_n`, `coef_bounded`): the joint states
   repeat first at `t0 < t1 ≤ card JT = (K * col) ^ 2`; over a period `(α, β) ↦ (α + D β, R β)`.
4. *The cases* (`interior_glider`): distance `0` is a tower, distance `2..5` is `good_sep`.  At
   distance `1`: a joint state before `t1` where some side bits make `|u| ≠ 1` is a tower or a
   separation (`good_break`); otherwise, if `R ≠ 1` the orbit repeats every `4` periods and the
   corner node stays empty (`good_bounded`); if `R = 1` and the period has a turn, flipping both
   side bits at that (unique in the period) joint state gives `-R` (`uu_flip`, `coef_prod`), again
   bounded; if `R = 1` without a turn every move is on the axis (`vA_real`), and `D = 0` is bounded
   while `D ≠ 0` is a glider with `e = β_{t0} d0`, `k = D` (`pair_glider`).

`M = 5 * card JT + 6` depends on the program only (through `col` and `K`): every bounded orbit
stays within `t0 + 4q + 1 ≤ 5 * card JT + 1` of the start, and the first `t1` rounds stay within
`card JT + 4`.  No bound here comes from the model beyond the full view near the robots.

| source | Lean name | status |
|---|---|---|
| [Rauch2021Chirality] Lemmas 1-2, p. 101 (an adjacent pair in the interior loses or is a glider) | `interior_glider` | PROVED |
| p. 100, the view of a robot with its partner adjacent, off the walls | `view_pair`, `dest_pair` | PROVED |
| joint dynamics of the pair under the adversary's policy | `pair_step`, `pair_sim` | PROVED |
| periodic coefficients, bounded orbits | `coef_period_n`, `coef_bounded`, `good_bounded` | PROVED |
| tower or separation after a breaking joint move | `good_break` | PROVED |
| the glider along the pair's axis | `pair_glider` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- The node `u` of the `N × N` grid has both coordinates at least `M` away from the walls. -/
def DeepIn (N M : ℕ) (u : Fin N × Fin N) : Prop :=
  M ≤ u.1.val ∧ u.1.val + M < N ∧ M ≤ u.2.val ∧ u.2.val + M < N

/-! ### Gaussian integers acting on displacements -/

/-- The Gaussian integer `z` acting on a displacement: `z.re • d + z.im • qRot d`. -/
def pcmul (z : ℤ√(-1)) (d : ℤ × ℤ) : ℤ × ℤ :=
  (z.re * d.1 - z.im * d.2, z.re * d.2 + z.im * d.1)

theorem pcmul_mul (z w : ℤ√(-1)) (d : ℤ × ℤ) : pcmul (z * w) d = pcmul z (pcmul w d) := by
  simp only [pcmul, Zsqrtd.re_mul, Zsqrtd.im_mul, Prod.mk.injEq]
  constructor <;> ring

theorem pcmul_add (z w : ℤ√(-1)) (d : ℤ × ℤ) : pcmul (z + w) d = pcmul z d + pcmul w d := by
  simp only [pcmul, Zsqrtd.re_add, Zsqrtd.im_add, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem pcmul_sub (z w : ℤ√(-1)) (d : ℤ × ℤ) : pcmul (z - w) d = pcmul z d - pcmul w d := by
  simp only [pcmul, Zsqrtd.re_sub, Zsqrtd.im_sub, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> ring

theorem pcmul_one (d : ℤ × ℤ) : pcmul 1 d = d := by
  obtain ⟨x, y⟩ := d
  simp [pcmul]

theorem pcmul_neg_right (z : ℤ√(-1)) (d : ℤ × ℤ) : pcmul z (-d) = -pcmul z d := by
  obtain ⟨x, y⟩ := d
  simp only [pcmul, Prod.neg_mk, Prod.mk.injEq]
  constructor <;> ring

theorem pcmul_intCast (n : ℤ) (d : ℤ × ℤ) : pcmul (n : ℤ√(-1)) d = n • d := by
  obtain ⟨x, y⟩ := d
  simp [pcmul]

/-- The Manhattan size of a Gaussian integer. -/
def gn (z : ℤ√(-1)) : ℕ := z.re.natAbs + z.im.natAbs

theorem mNorm_pcmul {d : ℤ × ℤ} (hd : mNorm d = 1) (z : ℤ√(-1)) : mNorm (pcmul z d) = gn z := by
  obtain ⟨x, y⟩ := d
  rcases mNorm_eq_one hd with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
    simp only at h1 h2 <;> subst h1 h2 <;>
    simp [pcmul, mNorm, gn, Int.natAbs_neg] <;> omega

theorem gn_mul_unit {z w : ℤ√(-1)} (hw : gn w = 1) : gn (z * w) = gn z := by
  have h := mNorm_pcmul (d := pcmul w (1, 0)) (by rw [mNorm_pcmul (by rfl)]; exact hw) z
  rw [← pcmul_mul] at h
  rw [← mNorm_pcmul (d := ((1 : ℤ), (0 : ℤ))) rfl, h]

theorem gn_mul_unit' {z w : ℤ√(-1)} (hz : gn z = 1) : gn (z * w) = gn w := by
  rw [mul_comm]; exact gn_mul_unit hz

theorem gn_add_le (z w : ℤ√(-1)) : gn (z + w) ≤ gn z + gn w := by
  simp only [gn, Zsqrtd.re_add, Zsqrtd.im_add]
  have := Int.natAbs_add_le z.re w.re
  have := Int.natAbs_add_le z.im w.im
  omega

/-! ### Frames naming the partner east -/

/-- `±1` from a bit. -/
def sgnB (s : Bool) : ℤ := if s then -1 else 1

theorem frame_exists (d : ℤ × ℤ) (hd : mNorm d = 1) (s : Bool) :
    ∃ f : GFrame, f.fwd d = (1, 0) ∧ f.fwd (sgnB s • qRot d) = (0, 1) := by
  obtain ⟨x, y⟩ := d
  rcases mNorm_eq_one hd with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
    simp only at h1 h2 <;> subst h1 h2 <;> cases s <;>
    first
    | exact ⟨⟨0, false⟩, by decide⟩ | exact ⟨⟨1, false⟩, by decide⟩
    | exact ⟨⟨2, false⟩, by decide⟩ | exact ⟨⟨3, false⟩, by decide⟩
    | exact ⟨⟨0, true⟩, by decide⟩ | exact ⟨⟨1, true⟩, by decide⟩
    | exact ⟨⟨2, true⟩, by decide⟩ | exact ⟨⟨3, true⟩, by decide⟩

/-- The frame naming `d` east and `w` north (if there is one). -/
noncomputable def eastFrame (d w : ℤ × ℤ) : GFrame :=
  open Classical in
  if h : ∃ f : GFrame, f.fwd d = (1, 0) ∧ f.fwd w = (0, 1) then Classical.choose h else ⟨0, false⟩

theorem eastFrame_spec (d : ℤ × ℤ) (hd : mNorm d = 1) (s : Bool) :
    (eastFrame d (sgnB s • qRot d)).fwd d = (1, 0) ∧
      (eastFrame d (sgnB s • qRot d)).fwd (sgnB s • qRot d) = (0, 1) := by
  have h := frame_exists d hd s
  unfold eastFrame
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

theorem fwd_zsmul (f : GFrame) (n : ℤ) (v : ℤ × ℤ) : f.fwd (n • v) = n • f.fwd v :=
  map_zsmul (AddMonoidHom.mk' f.fwd (GFrame.fwd_add f)) n v

theorem fwd_lin (f : GFrame) {d w : ℤ × ℤ} (hd : f.fwd d = (1, 0)) (hw : f.fwd w = (0, 1))
    (δ : ℤ × ℤ) : f.fwd (δ.1 • d + δ.2 • w) = δ := by
  rw [GFrame.fwd_add, fwd_zsmul, fwd_zsmul, hd, hw]
  obtain ⟨x, y⟩ := δ
  simp

/-! ### One robot with its partner adjacent, far from the walls -/

/-- A node exists at every displacement of norm at most one from a node off the walls. -/
theorem node_near {N : ℕ} (u : Fin N × Fin N) (hu : DeepIn N 1 u) (v : ℤ × ℤ) (hv : mNorm v ≤ 1) :
    ∃ w : Fin N × Fin N, gAx w - gAx u = v := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := mNorm_le_one hv
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu
  refine ⟨(⟨(u.1.val + v.1).toNat, by omega⟩, ⟨(u.2.val + v.2).toNat, by omega⟩), ?_⟩
  apply Prod.ext
  · rw [gAx_sub_fst]; simp only; omega
  · rw [gAx_sub_snd]; simp only; omega

/-- The view of a robot with its partner at local east and all its neighbours on the grid. -/
def pairView {col : ℕ} (ca cb : Fin col) :
    MobilityMatters.Graphs.HopView (ℤ × ℤ) (Fin col) where
  visible := {δ | mNorm δ ≤ 1}
  colours := fun δ => (if δ = 0 then {ca} else 0) + (if δ = (1, 0) then {cb} else 0)
  origin := 0

/-- The local displacement an action produces off the walls (non-unit steps stay). -/
def locD : MobilityMatters.Graphs.RobotAct (ℤ × ℤ) → ℤ × ℤ
  | .stay => 0
  | .step δ => if mNorm δ = 1 then δ else 0

theorem mNorm_locD (a : MobilityMatters.Graphs.RobotAct (ℤ × ℤ)) : mNorm (locD a) ≤ 1 := by
  cases a with
  | stay => decide
  | step δ =>
    simp only [locD]
    split_ifs with h
    · omega
    · decide

theorem view_pair {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (c : Cfg p N N) (i j : Fin p.robots) (_hij : i ≠ j)
    (hall : ∀ k, k = i ∨ k = j) (d : ℤ × ℤ) (hd : mNorm d = 1) (g : GFrame)
    (hgd : g.fwd d = (1, 0))
    (hpos : gAx (pos p N N c j) = gAx (pos p N N c i) + d) (hdeep : DeepIn N 1 (pos p N N c i)) :
    egoView N N 1 (fun _ => g) (cpos p N N c) i = pairView (c i).1.2 (c j).1.2 := by
  unfold egoView pairView
  congr 1
  · ext δ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [GFrame.mNorm_fwd]; exact hw
    · intro hδ
      have hb : mNorm (g.bwd δ) ≤ 1 := by
        rw [← GFrame.mNorm_fwd g, GFrame.fwd_bwd]; exact hδ
      obtain ⟨w, hw⟩ := node_near _ hdeep _ hb
      refine ⟨w, ?_, ?_⟩
      · show mNorm (gAx w - gAx (pos p N N c i)) ≤ 1
        rw [hw]; exact hb
      · show g.fwd (gAx w - gAx (pos p N N c i)) = δ
        rw [hw, GFrame.fwd_bwd]
  · funext δ
    have hu : (Finset.univ : Finset (Fin p.robots)) = {i, j} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hall k
    have hdj : gAx (cpos p N N c j).1 - gAx (cpos p N N c i).1 = d := by
      show gAx (pos p N N c j) - gAx (pos p N N c i) = d
      rw [hpos]; abel
    have hdi : gAx (cpos p N N c i).1 - gAx (cpos p N N c i).1 = 0 := sub_self _
    rw [hu, Finset.filter_insert, Finset.filter_singleton, hdj, hdi, GFrame.fwd_zero, hgd]
    have hne : ((1 : ℤ), (0 : ℤ)) ≠ 0 := by decide
    have hfi : (mNorm (0 : ℤ × ℤ) ≤ 1 ∧ (0 : ℤ × ℤ) = δ) ↔ δ = 0 := by
      rw [mNorm_zero]; constructor
      · rintro ⟨-, h⟩; exact h.symm
      · intro h; exact ⟨by omega, h.symm⟩
    have hfj : (mNorm d ≤ 1 ∧ ((1 : ℤ), (0 : ℤ)) = δ) ↔ δ = (1, 0) := by
      rw [hd]; constructor
      · rintro ⟨-, h⟩; exact h.symm
      · intro h; exact ⟨le_refl 1, h.symm⟩
    simp only [hfi, hfj]
    by_cases h0 : δ = 0
    · simp [h0, hne.symm, cpos]
    · by_cases h1 : δ = (1, 0)
      · simp [h1, hne, cpos]
      · simp [h0, h1]

theorem dest_pair {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (c : Cfg p N N) (i j : Fin p.robots) (hij : i ≠ j)
    (hall : ∀ k, k = i ∨ k = j) (d w : ℤ × ℤ) (hd : mNorm d = 1) (g : GFrame)
    (hgd : g.fwd d = (1, 0)) (hgw : g.fwd w = (0, 1))
    (hpos : gAx (pos p N N c j) = gAx (pos p N N c i) + d) (hdeep : DeepIn N 1 (pos p N N c i)) :
    gAx (dest p N N c i g) = gAx (pos p N N c i) +
      ((locD (p.compute (c i).2 (pairView (c i).1.2 (c j).1.2)).2.2).1 • d +
        (locD (p.compute (c i).2 (pairView (c i).1.2 (c j).1.2)).2.2).2 • w) := by
  unfold dest
  rw [view_pair p N c i j hij hall d hd g hgd hpos hdeep]
  generalize (p.compute (c i).2 (pairView (c i).1.2 (c j).1.2)).2.2 = act
  cases act with
  | stay => simp [locD, emove]
  | step δ =>
    by_cases hδ : mNorm δ = 1
    · have hv : mNorm (δ.1 • d + δ.2 • w) = 1 := by
        rw [← GFrame.mNorm_fwd g, fwd_lin g hgd hgw]; exact hδ
      obtain ⟨w', hw'⟩ := node_near _ hdeep _ (le_of_eq hv)
      have he := emove_step_eq g (cpos p N N c) i δ w'
        (by show mNorm (gAx w' - gAx (pos p N N c i)) = 1; rw [hw']; exact hv)
        (by show g.fwd (gAx w' - gAx (pos p N N c i)) = δ; rw [hw', fwd_lin g hgd hgw])
      simp only [locD, hδ, ite_true]
      rw [he, ← hw']
      abel
    · rcases emove_cases g (cpos p N N c) i (.step δ) with h | ⟨h1, δ', hact, hfδ⟩
      · rw [h]; simp [locD, hδ]
      · exfalso
        cases hact
        rw [← GFrame.mNorm_fwd g, hfδ] at h1
        exact hδ h1

/-- The joint states and lights of the pair. -/
abbrev JT (col K : ℕ) : Type := (Fin K × Fin col) × (Fin K × Fin col)

/-- What the first robot computes, with its partner at local east. -/
def outA {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (J : JT col K) : Fin K × Fin col × MobilityMatters.Graphs.RobotAct (ℤ × ℤ) :=
  p.compute J.1.1 (pairView J.1.2 J.2.2)

/-- What the second robot computes, with its partner at local east. -/
def outB {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (J : JT col K) : Fin K × Fin col × MobilityMatters.Graphs.RobotAct (ℤ × ℤ) :=
  p.compute J.2.1 (pairView J.2.2 J.1.2)

/-- The joint states and lights after one round. -/
def phiJ {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (J : JT col K) : JT col K :=
  (((outA p N J).1, (outA p N J).2.1), ((outB p N J).1, (outB p N J).2.1))

/-- The displacement of the first robot, as a Gaussian integer in the frame of the pair. -/
def vA {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (J : JT col K) (σ : Bool × Bool) : ℤ√(-1) :=
  ⟨(locD (outA p N J).2.2).1, sgnB σ.1 * (locD (outA p N J).2.2).2⟩

/-- The displacement of the second robot, in the frame of its partner's direction. -/
def vB {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (J : JT col K) (σ : Bool × Bool) : ℤ√(-1) :=
  ⟨(locD (outB p N J).2.2).1, sgnB σ.2 * (locD (outB p N J).2.2).2⟩

/-- The factor of the pair's direction in one round. -/
def uu {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (J : JT col K) (σ : Bool × Bool) : ℤ√(-1) := 1 - vA p N J σ - vB p N J σ

/-- The joint states and lights of a configuration. -/
def jointOf {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (i0 j0 : Fin p.robots) (c : Cfg p N N) : JT col K :=
  (((c i0).2, (c i0).1.2), ((c j0).2, (c j0).1.2))

/-- **The adversary's policy for an adjacent pair**: each robot gets a frame with its partner at
local east; the side bits `σf` (as a function of the joint states and lights) choose local north. -/
noncomputable def pairPol {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (i0 j0 : Fin p.robots) (σf : JT col K → Bool × Bool) :
    ℕ → Cfg p N N → Fin p.robots → GFrame :=
  fun _ c k =>
    if k = i0 then
      eastFrame (gAx (pos p N N c j0) - gAx (pos p N N c i0))
        (sgnB (σf (jointOf p N i0 j0 c)).1 • qRot (gAx (pos p N N c j0) - gAx (pos p N N c i0)))
    else
      eastFrame (-(gAx (pos p N N c j0) - gAx (pos p N N c i0)))
        (sgnB (σf (jointOf p N i0 j0 c)).2 • qRot (-(gAx (pos p N N c j0) - gAx (pos p N N c i0))))

theorem disp_eq (δ d : ℤ × ℤ) (s : Bool) :
    δ.1 • d + δ.2 • (sgnB s • qRot d) = pcmul ⟨δ.1, sgnB s * δ.2⟩ d := by
  obtain ⟨x, y⟩ := δ
  obtain ⟨a, b⟩ := d
  simp only [pcmul, qRot, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

/-- **One round of the pair** under `pairPol`. -/
theorem pair_step {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (i0 j0 : Fin p.robots) (hij : i0 ≠ j0) (hall : ∀ k, k = i0 ∨ k = j0)
    (σf : JT col K → Bool × Bool) (c0 : Cfg p N N) (t : ℕ)
    (hd : mNorm (gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 t) j0) -
      gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 t) i0)) = 1)
    (hi : DeepIn N 1 (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 t) i0))
    (hj : DeepIn N 1 (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 t) j0)) :
    let c := polConf p N N (pairPol p N i0 j0 σf) c0 t
    let c' := polConf p N N (pairPol p N i0 j0 σf) c0 (t + 1)
    let d := gAx (pos p N N c j0) - gAx (pos p N N c i0)
    let J := jointOf p N i0 j0 c
    gAx (pos p N N c' i0) = gAx (pos p N N c i0) + pcmul (vA p N J (σf J)) d ∧
      gAx (pos p N N c' j0) = gAx (pos p N N c j0) + pcmul (vB p N J (σf J)) (-d) ∧
      jointOf p N i0 j0 c' = phiJ p N J := by
  intro c c' d J
  have hd' : mNorm (-d) = 1 := by
    have : -d = gAx (pos p N N c i0) - gAx (pos p N N c j0) := by simp [d]
    rw [this, mNorm_sub_comm]; exact hd
  have hji : ∀ k, k = j0 ∨ k = i0 := fun k => (hall k).symm
  obtain ⟨hA1, hA2⟩ := eastFrame_spec d hd (σf J).1
  obtain ⟨hB1, hB2⟩ := eastFrame_spec (-d) hd' (σf J).2
  have hπi : pairPol p N i0 j0 σf t c i0 = eastFrame d (sgnB (σf J).1 • qRot d) := by
    simp [pairPol, d, J]
  have hπj : pairPol p N i0 j0 σf t c j0 = eastFrame (-d) (sgnB (σf J).2 • qRot (-d)) := by
    simp [pairPol, d, J, Ne.symm hij]
  have hposj : gAx (pos p N N c j0) = gAx (pos p N N c i0) + d := by simp [d]
  have hposi : gAx (pos p N N c i0) = gAx (pos p N N c j0) + -d := by simp [d]
  have hvi : egoView N N 1 (pairPol p N i0 j0 σf t c) (cpos p N N c) i0 =
      pairView (c i0).1.2 (c j0).1.2 := by
    rw [← view_pair p N c i0 j0 hij hall d hd _ hA1 hposj hi, ← hπi]
    rfl
  have hvj : egoView N N 1 (pairPol p N i0 j0 σf t c) (cpos p N N c) j0 =
      pairView (c j0).1.2 (c i0).1.2 := by
    rw [← view_pair p N c j0 i0 (Ne.symm hij) hji (-d) hd' _ hB1 hposi hj, ← hπj]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · show gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 (t + 1)) i0) = _
    rw [polConf_succ_pos]
    show gAx (dest p N N c i0 (pairPol p N i0 j0 σf t c i0)) = _
    rw [hπi, dest_pair p N c i0 j0 hij hall d _ hd _ hA1 hA2 hposj hi, disp_eq]
    rfl
  · show gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 (t + 1)) j0) = _
    rw [polConf_succ_pos]
    show gAx (dest p N N c j0 (pairPol p N i0 j0 σf t c j0)) = _
    rw [hπj, dest_pair p N c j0 i0 (Ne.symm hij) hji (-d) _ hd' _ hB1 hB2 hposi hj, disp_eq]
    rfl
  · have e1 := MobilityMatters.Common.step_active (egoSystem N N 1 (Fin col) p.robots)
      (p.toAlgorithm N N 1) Set.univ (pairPol p N i0 j0 σf t c) c (Set.mem_univ i0)
    have e2 := MobilityMatters.Common.step_active_light (egoSystem N N 1 (Fin col) p.robots)
      (p.toAlgorithm N N 1) Set.univ (pairPol p N i0 j0 σf t c) c (Set.mem_univ i0)
    have e3 := MobilityMatters.Common.step_active (egoSystem N N 1 (Fin col) p.robots)
      (p.toAlgorithm N N 1) Set.univ (pairPol p N i0 j0 σf t c) c (Set.mem_univ j0)
    have e4 := MobilityMatters.Common.step_active_light (egoSystem N N 1 (Fin col) p.robots)
      (p.toAlgorithm N N 1) Set.univ (pairPol p N i0 j0 σf t c) c (Set.mem_univ j0)
    have hl1 : (egoSystem N N 1 (Fin col) p.robots).look (pairPol p N i0 j0 σf t c)
        (fun j => (c j).1) i0 = pairView (c i0).1.2 (c j0).1.2 := hvi
    have hl2 : (egoSystem N N 1 (Fin col) p.robots).look (pairPol p N i0 j0 σf t c)
        (fun j => (c j).1) j0 = pairView (c j0).1.2 (c i0).1.2 := hvj
    rw [hl1] at e1 e2
    rw [hl2] at e3 e4
    show (((c' i0).2, (c' i0).1.2), ((c' j0).2, (c' j0).1.2)) = _
    have hc' : c' = MobilityMatters.Common.step (egoSystem N N 1 (Fin col) p.robots)
        (p.toAlgorithm N N 1) Set.univ (pairPol p N i0 j0 σf t c) c := rfl
    rw [hc', e1, e2, e3, e4]
    rfl

/-- The coefficients `(α, β)` of the pair: first robot at `P0 + α d0`, direction `β d0`. -/
def coefS (u v : ℕ → ℤ√(-1)) : ℕ → ℤ√(-1) × ℤ√(-1)
  | 0 => (0, 1)
  | t + 1 => ((coefS u v t).1 + v t * (coefS u v t).2, u t * (coefS u v t).2)

/-- The joint states and lights along the run. -/
def Jt {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (J0 : JT col K) (t : ℕ) : JT col K := (phiJ p N)^[t] J0

/-- The factors of the direction along the run of `pairPol σf` from the joint state `J0`. -/
def uS {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (σf : JT col K → Bool × Bool) (J0 : JT col K) (s : ℕ) : ℤ√(-1) :=
  uu p N (Jt p N J0 s) (σf (Jt p N J0 s))

/-- The displacements of the first robot along the run. -/
def vS {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (σf : JT col K → Bool × Bool) (J0 : JT col K) (s : ℕ) : ℤ√(-1) :=
  vA p N (Jt p N J0 s) (σf (Jt p N J0 s))

/-- **Simulation**: as long as both robots are off the walls and the direction is a unit, the run
of `pairPol` is the abstract run of the coefficients. -/
theorem pair_sim {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (i0 j0 : Fin p.robots) (hij : i0 ≠ j0) (hall : ∀ k, k = i0 ∨ k = j0)
    (σf : JT col K → Bool × Bool) (c0 : Cfg p N N)
    (hd0 : mNorm (gAx (pos p N N c0 j0) - gAx (pos p N N c0 i0)) = 1) (T : ℕ)
    (hT : ∀ s, s < T →
      DeepIn N 1 (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 s) i0) ∧
      DeepIn N 1 (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 s) j0) ∧
      gn (coefS (uS p N σf (jointOf p N i0 j0 c0)) (vS p N σf (jointOf p N i0 j0 c0)) s).2 = 1) :
    let d0 := gAx (pos p N N c0 j0) - gAx (pos p N N c0 i0)
    let cf := coefS (uS p N σf (jointOf p N i0 j0 c0)) (vS p N σf (jointOf p N i0 j0 c0)) T
    let c := polConf p N N (pairPol p N i0 j0 σf) c0 T
    gAx (pos p N N c i0) = gAx (pos p N N c0 i0) + pcmul cf.1 d0 ∧
      gAx (pos p N N c j0) = gAx (pos p N N c i0) + pcmul cf.2 d0 ∧
      jointOf p N i0 j0 c = Jt p N (jointOf p N i0 j0 c0) T := by
  intro d0
  induction T with
  | zero =>
    refine ⟨?_, ?_, rfl⟩
    · show _ = _ + pcmul 0 d0
      rw [show pcmul 0 d0 = 0 by ext <;> simp [pcmul], add_zero]; rfl
    · show _ = _ + pcmul 1 d0
      rw [pcmul_one]; simp [d0, polConf]
  | succ T ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun s hs => hT s (by omega))
    obtain ⟨hdi, hdj, hgn⟩ := hT T (by omega)
    intro cf c
    set cfT := coefS (uS p N σf (jointOf p N i0 j0 c0)) (vS p N σf (jointOf p N i0 j0 c0)) T
      with hcfT
    have hdT : gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 T) j0) -
        gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 T) i0) = pcmul cfT.2 d0 := by
      rw [h2]; abel
    have hmT : mNorm (pcmul cfT.2 d0) = 1 := by rw [mNorm_pcmul hd0]; exact hgn
    obtain ⟨s1, s2, s3⟩ := pair_step p N i0 j0 hij hall σf c0 T (by rw [hdT]; exact hmT) hdi hdj
    rw [hdT, h3] at s1 s2
    rw [h3] at s3
    have hcf : cf = (cfT.1 + vA p N (Jt p N (jointOf p N i0 j0 c0) T)
        (σf (Jt p N (jointOf p N i0 j0 c0) T)) * cfT.2,
        uu p N (Jt p N (jointOf p N i0 j0 c0) T) (σf (Jt p N (jointOf p N i0 j0 c0) T)) * cfT.2) :=
      rfl
    refine ⟨?_, ?_, ?_⟩
    · show gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 (T + 1)) i0) = _
      rw [s1, h1, hcf, pcmul_add, pcmul_mul]
      abel
    · show gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 (T + 1)) j0) = _
      rw [s2, s1, h2, hcf]
      simp only [uu, pcmul_mul, pcmul_sub, pcmul_one, pcmul_neg_right]
      abel
    · show jointOf p N i0 j0 (polConf p N N (pairPol p N i0 j0 σf) c0 (T + 1)) = _
      rw [s3]
      show _ = (phiJ p N)^[T + 1] _
      rw [Function.iterate_succ_apply']
      rfl

/-! ### The coefficients over a period -/

theorem coef_shift (u v : ℕ → ℤ√(-1)) (b r : ℕ) :
    coefS u v (b + r) =
      ((coefS u v b).1 + (coefS (fun s => u (b + s)) (fun s => v (b + s)) r).1 * (coefS u v b).2,
        (coefS (fun s => u (b + s)) (fun s => v (b + s)) r).2 * (coefS u v b).2) := by
  induction r with
  | zero => simp [coefS]
  | succ r ih =>
    rw [← add_assoc]
    show ((coefS u v (b + r)).1 + v (b + r) * (coefS u v (b + r)).2,
      u (b + r) * (coefS u v (b + r)).2) = _
    rw [ih]
    simp only [coefS, Prod.mk.injEq]
    constructor <;> ring

theorem coef_period (u v : ℕ → ℤ√(-1)) (t0 q : ℕ)
    (hper : ∀ n r, u (t0 + n * q + r) = u (t0 + r) ∧ v (t0 + n * q + r) = v (t0 + r)) (n r : ℕ) :
    coefS u v (t0 + n * q + r) =
      ((coefS u v (t0 + n * q)).1 +
          (coefS (fun s => u (t0 + s)) (fun s => v (t0 + s)) r).1 * (coefS u v (t0 + n * q)).2,
        (coefS (fun s => u (t0 + s)) (fun s => v (t0 + s)) r).2 * (coefS u v (t0 + n * q)).2) := by
  rw [coef_shift u v (t0 + n * q) r]
  have hu : (fun s => u (t0 + n * q + s)) = (fun s => u (t0 + s)) := funext fun s => (hper n s).1
  have hv : (fun s => v (t0 + n * q + s)) = (fun s => v (t0 + s)) := funext fun s => (hper n s).2
  rw [hu, hv]

theorem coef_period_n (u v : ℕ → ℤ√(-1)) (t0 q : ℕ)
    (hper : ∀ n r, u (t0 + n * q + r) = u (t0 + r) ∧ v (t0 + n * q + r) = v (t0 + r)) (n : ℕ) :
    coefS u v (t0 + n * q) =
      ((coefS u v t0).1 + (coefS (fun s => u (t0 + s)) (fun s => v (t0 + s)) q).1 *
          (∑ m ∈ Finset.range n, (coefS (fun s => u (t0 + s)) (fun s => v (t0 + s)) q).2 ^ m) *
          (coefS u v t0).2,
        (coefS (fun s => u (t0 + s)) (fun s => v (t0 + s)) q).2 ^ n * (coefS u v t0).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show t0 + (n + 1) * q = t0 + n * q + q by ring, coef_period u v t0 q hper n q, ih]
    simp only [Finset.sum_range_succ, Prod.mk.injEq]
    constructor <;> ring

theorem coef_unit_le (u v : ℕ → ℤ√(-1)) (t : ℕ) (hu : ∀ r, r < t → gn (u r) = 1) :
    gn (coefS u v t).2 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show gn (u t * (coefS u v t).2) = 1
    rw [gn_mul_unit (ih fun r hr => hu r (by omega))]; exact hu t (by omega)

theorem coef_unit (u v : ℕ → ℤ√(-1)) (hu : ∀ t, gn (u t) = 1) (t : ℕ) :
    gn (coefS u v t).2 = 1 := coef_unit_le u v t fun r _ => hu r

theorem coef_bound_le (u v : ℕ → ℤ√(-1)) (hv : ∀ t, gn (v t) ≤ 1) (t : ℕ)
    (hβ : ∀ r, r < t → gn (coefS u v r).2 = 1) : gn (coefS u v t).1 ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show gn ((coefS u v t).1 + v t * (coefS u v t).2) ≤ t + 1
    have h1 := gn_add_le (coefS u v t).1 (v t * (coefS u v t).2)
    rw [gn_mul_unit (hβ t (by omega))] at h1
    have := hv t
    have := ih fun r hr => hβ r (by omega)
    omega

theorem coef_bound (u v : ℕ → ℤ√(-1)) (hu : ∀ t, gn (u t) = 1) (hv : ∀ t, gn (v t) ≤ 1)
    (t : ℕ) : gn (coefS u v t).1 ≤ t := coef_bound_le u v hv t fun r _ => coef_unit u v hu r

/-- The sizes along an orbit that repeats from `t0` with period `P` are those of its first
`t0 + P` rounds. -/
theorem orbit_rep (f : ℕ → ℤ√(-1) × ℤ√(-1)) (t0 P : ℕ) (hP : 0 < P)
    (hrep : ∀ r, f (t0 + P + r) = f (t0 + r)) : ∀ t, ∃ s, s < t0 + P ∧ f t = f s := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < t0 + P
    · exact ⟨t, ht, rfl⟩
    · obtain ⟨s, hs, he⟩ := ih (t - P) (by omega)
      refine ⟨s, hs, ?_⟩
      rw [← he]
      have := hrep (t - t0 - P)
      rw [show t0 + P + (t - t0 - P) = t by omega, show t0 + (t - t0 - P) = t - P by omega] at this
      exact this

/-- The units of the Gaussian integers other than `1` have order dividing `4` and a vanishing
geometric sum. -/
theorem unit_geom {z : ℤ√(-1)} (hz : gn z = 1) (h1 : z ≠ 1) :
    z ^ 4 = 1 ∧ 1 + z + z ^ 2 + z ^ 3 = 0 := by
  obtain ⟨x, y⟩ := z
  simp only [gn] at hz
  have hc : (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl h1
  all_goals constructor <;> (ext <;> simp [pow_succ])

theorem unit_four {z : ℤ√(-1)} (hz : gn z = 1) : z ^ 4 = 1 := by
  by_cases h1 : z = 1
  · rw [h1, one_pow]
  · exact (unit_geom hz h1).1

/-- **A bounded orbit.**  If the coefficients are periodic from `t0` with period `q`, the factor `R`
of a period has `R ^ 4 = 1` and the drift `D` of a period is killed by `1 + R + R² + R³`, then the
coefficients repeat with period `4 q` and the first coefficient stays below `t0 + 4 q`. -/
theorem coef_bounded (u v : ℕ → ℤ√(-1)) (hu : ∀ t, gn (u t) = 1) (hv : ∀ t, gn (v t) ≤ 1)
    (t0 q : ℕ) (hq : 0 < q)
    (hper : ∀ n r, u (t0 + n * q + r) = u (t0 + r) ∧ v (t0 + n * q + r) = v (t0 + r))
    (hD : (coefS (fun s => u (t0 + s)) (fun s => v (t0 + s)) q).1 *
      (1 + (coefS (fun s => u (t0 + s)) (fun s => v (t0 + s)) q).2 +
        (coefS (fun s => u (t0 + s)) (fun s => v (t0 + s)) q).2 ^ 2 +
        (coefS (fun s => u (t0 + s)) (fun s => v (t0 + s)) q).2 ^ 3) = 0) :
    ∀ t, gn (coefS u v t).1 ≤ t0 + 4 * q := by
  have hR : gn (coefS (fun s => u (t0 + s)) (fun s => v (t0 + s)) q).2 = 1 :=
    coef_unit _ _ (fun s => hu (t0 + s)) q
  have h4 := coef_period_n u v t0 q hper 4
  rw [unit_four hR] at h4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h4
  have h4' : coefS u v (t0 + 4 * q) = coefS u v t0 := by
    rw [h4]
    apply Prod.ext
    · simp only
      rw [show ∀ a b c : ℤ√(-1), b * c = 0 → a + b * c * (coefS u v t0).2 = a by
        intro a b c h; rw [h, zero_mul, add_zero]]
      linear_combination hD
    · simp
  have hrep : ∀ r, coefS u v (t0 + 4 * q + r) = coefS u v (t0 + r) := by
    intro r
    have e1 := coef_period u v t0 q hper 4 r
    have e0 := coef_period u v t0 q hper 0 r
    simp only [zero_mul, add_zero] at e0
    rw [e1, e0, h4']
  intro t
  obtain ⟨s, hs, he⟩ := orbit_rep (coefS u v) t0 (4 * q) (by omega) hrep t
  rw [he]
  have := coef_bound u v hu hv s
  omega

theorem coef_prod (u v : ℕ → ℤ√(-1)) (r : ℕ) :
    (coefS u v r).2 = ∏ s ∈ Finset.range r, u s := by
  induction r with
  | zero => rfl
  | succ r ih =>
    show u r * (coefS u v r).2 = _
    rw [ih, Finset.prod_range_succ, mul_comm]

/-! ### Distances and walls -/

theorem mNorm_add_le (x y : ℤ × ℤ) : mNorm (x + y) ≤ mNorm x + mNorm y := by
  unfold mNorm
  have := Int.natAbs_add_le x.1 y.1
  have := Int.natAbs_add_le x.2 y.2
  simp only [Prod.fst_add, Prod.snd_add]
  omega

theorem mNorm_eq_zero {v : ℤ × ℤ} (h : mNorm v = 0) : v = 0 := by
  unfold mNorm at h
  apply Prod.ext <;> simp <;> omega

theorem deep_near {N M : ℕ} {u v : Fin N × Fin N} (hu : DeepIn N M u)
    (h : mNorm (gAx v - gAx u) + 1 ≤ M) : DeepIn N 1 v := by
  unfold mNorm at h
  rw [gAx_sub_fst, gAx_sub_snd] at h
  obtain ⟨h1, h2, h3, h4⟩ := hu
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rcases Int.natAbs_eq ((v.1.val : ℤ) - u.1.val) with e1 | e1 <;>
    rcases Int.natAbs_eq ((v.2.val : ℤ) - u.2.val) with e2 | e2 <;> omega

theorem fst_ne_zero_of_near {N M : ℕ} {u v : Fin N × Fin N} (hu : DeepIn N M u)
    (h : mNorm (gAx v - gAx u) < M) : v.1.val ≠ 0 := by
  unfold mNorm at h
  rw [gAx_sub_fst, gAx_sub_snd] at h
  obtain ⟨h1, h2, h3, h4⟩ := hu
  rcases Int.natAbs_eq ((v.1.val : ℤ) - u.1.val) with e1 | e1 <;>
    rcases Int.natAbs_eq ((v.2.val : ℤ) - u.2.val) with e2 | e2 <;> omega

theorem pos_close {N : ℕ} (u a b : Fin N × Fin N) (d0 : ℤ × ℤ) (hd0 : mNorm d0 = 1)
    (α β : ℤ√(-1)) (ha : gAx a = gAx u + pcmul α d0) (hb : gAx b = gAx a + pcmul β d0)
    : mNorm (gAx a - gAx u) ≤ gn α ∧ mNorm (gAx b - gAx u) ≤ gn α + gn β := by
  have e1 : gAx a - gAx u = pcmul α d0 := by rw [ha]; abel
  have e2 : gAx b - gAx u = pcmul α d0 + pcmul β d0 := by rw [hb, ha]; abel
  rw [e1, e2, mNorm_pcmul hd0]
  refine ⟨le_refl _, ?_⟩
  have := mNorm_add_le (pcmul α d0) (pcmul β d0)
  rw [mNorm_pcmul hd0, mNorm_pcmul hd0] at this
  exact this

theorem pcmul_real {z : ℤ√(-1)} (hz : z.im = 0) (d : ℤ × ℤ) : pcmul z d = z.re • d := by
  obtain ⟨x, y⟩ := d
  simp [pcmul, hz]

theorem real_eq_cast {z : ℤ√(-1)} (hz : z.im = 0) : z = (z.re : ℤ√(-1)) := by
  ext <;> simp [hz]

theorem gn_vA {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (J : JT col K) (σ : Bool × Bool) : gn (vA p N J σ) ≤ 1 := by
  have h := mNorm_locD (outA p N J).2.2
  unfold mNorm at h
  unfold gn vA sgnB
  cases σ.1 <;> simp <;> omega

/-- Flipping both side bits conjugates the factor; for a turn (a factor of size one off the axis)
this is the opposite factor. -/
theorem uu_flip {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (J : JT col K) (σ : Bool × Bool) (h1 : gn (uu p N J σ) = 1)
    (him : (uu p N J σ).im ≠ 0) : uu p N J (!σ.1, !σ.2) = -uu p N J σ := by
  obtain ⟨s1, s2⟩ := σ
  unfold gn at h1
  unfold uu vA vB sgnB at h1 him ⊢
  ext <;> cases s1 <;> cases s2 <;> simp at h1 him ⊢ <;> omega

/-- In a joint state where no choice of the sides breaks the pair, a factor on the axis comes
from moves on the axis. -/
theorem vA_real {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (J : JT col K) (hs : ∀ σ, gn (uu p N J σ) = 1) (σ : Bool × Bool)
    (him : (uu p N J σ).im = 0) : (vA p N J σ).im = 0 := by
  have ha := mNorm_locD (outA p N J).2.2
  have hb := mNorm_locD (outB p N J).2.2
  have h' := hs (σ.1, !σ.2)
  obtain ⟨s1, s2⟩ := σ
  unfold mNorm at ha hb
  unfold gn at h'
  simp only [uu, vA, vB, sgnB] at h' him ⊢
  cases s1 <;> cases s2 <;> simp at h' him ⊢ <;> omega

/-- **A bounded run is good**: if the direction factor is a unit in every round and the first
coefficient stays below `B`, the robots never come within `M - B - 2` of a wall, and the corner
node stays empty. -/
theorem good_bounded {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (i0 j0 : Fin p.robots) (hij : i0 ≠ j0) (hall : ∀ k, k = i0 ∨ k = j0)
    (σf : JT col K → Bool × Bool) (c0 : Cfg p N N)
    (hd0 : mNorm (gAx (pos p N N c0 j0) - gAx (pos p N N c0 i0)) = 1) (M B : ℕ)
    (hM : DeepIn N M (pos p N N c0 i0)) (hB : B + 2 ≤ M)
    (hu : ∀ t, gn (uS p N σf (jointOf p N i0 j0 c0) t) = 1)
    (hα : ∀ t, gn (coefS (uS p N σf (jointOf p N i0 j0 c0))
      (vS p N σf (jointOf p N i0 j0 c0)) t).1 ≤ B) : Good p N N c0 := by
  have key : ∀ T, ∀ s, s < T →
      DeepIn N 1 (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 s) i0) ∧
      DeepIn N 1 (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 s) j0) ∧
      gn (coefS (uS p N σf (jointOf p N i0 j0 c0)) (vS p N σf (jointOf p N i0 j0 c0)) s).2 = 1 := by
    intro T
    induction T with
    | zero => intro s hs; omega
    | succ T ih =>
      intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
      · exact ih s hs
      · obtain ⟨h1, h2, -⟩ := pair_sim p N i0 j0 hij hall σf c0 hd0 s ih
        have hβ := coef_unit _ (vS p N σf (jointOf p N i0 j0 c0)) hu s
        obtain ⟨k1, k2⟩ := pos_close _ _ _ _ hd0 _ _ h1 h2
        rw [hβ] at k2
        have := hα s
        exact ⟨deep_near hM (by omega), deep_near hM (by omega), hβ⟩
  have hN : 0 < N := by obtain ⟨_, h, _⟩ := hM; omega
  refine ⟨pairPol p N i0 j0 σf, Or.inr ⟨(⟨0, hN⟩, ⟨0, hN⟩), 0, fun t _ i he => ?_⟩⟩
  obtain ⟨h1, h2, -⟩ := pair_sim p N i0 j0 hij hall σf c0 hd0 t (key t)
  have hβ := coef_unit _ (vS p N σf (jointOf p N i0 j0 c0)) hu t
  obtain ⟨k1, k2⟩ := pos_close _ _ _ _ hd0 _ _ h1 h2
  rw [hβ] at k2
  have := hα t
  rcases hall i with h | h <;> rw [h] at he
  · exact fst_ne_zero_of_near
      (v := pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 t) i0) hM (by omega) (by rw [he])
  · exact fst_ne_zero_of_near
      (v := pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 t) j0) hM (by omega) (by rw [he])

/-- The early rounds: before the first breaking round the robots stay near their start. -/
theorem pair_early {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (i0 j0 : Fin p.robots) (hij : i0 ≠ j0) (hall : ∀ k, k = i0 ∨ k = j0)
    (σf : JT col K → Bool × Bool) (c0 : Cfg p N N)
    (hd0 : mNorm (gAx (pos p N N c0 j0) - gAx (pos p N N c0 i0)) = 1) (M T : ℕ)
    (hM : DeepIn N M (pos p N N c0 i0)) (hT : T + 2 ≤ M)
    (hu : ∀ s, s < T → gn (uS p N σf (jointOf p N i0 j0 c0) s) = 1) :
    ∀ s, s ≤ T →
      DeepIn N 1 (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 s) i0) ∧
      DeepIn N 1 (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 s) j0) ∧
      gn (coefS (uS p N σf (jointOf p N i0 j0 c0)) (vS p N σf (jointOf p N i0 j0 c0)) s).2 = 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    obtain ⟨h1, h2, -⟩ := pair_sim p N i0 j0 hij hall σf c0 hd0 s
      (fun r hr => ih r hr (by omega))
    have hβ := coef_unit_le (uS p N σf (jointOf p N i0 j0 c0))
      (vS p N σf (jointOf p N i0 j0 c0)) s (fun r hr => hu r (by omega))
    have hα := coef_bound_le (uS p N σf (jointOf p N i0 j0 c0))
      (vS p N σf (jointOf p N i0 j0 c0)) (fun t => gn_vA p N _ _) s
      (fun r hr => coef_unit_le _ _ r (fun r' hr' => hu r' (by omega)))
    obtain ⟨k1, k2⟩ := pos_close _ _ _ _ hd0 _ _ h1 h2
    rw [hβ] at k2
    exact ⟨deep_near hM (by omega), deep_near hM (by omega), hβ⟩

theorem gn_uu_le {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (J : JT col K) (σ : Bool × Bool) : gn (uu p N J σ) ≤ 3 := by
  have ha := mNorm_locD (outA p N J).2.2
  have hb := mNorm_locD (outB p N J).2.2
  obtain ⟨s1, s2⟩ := σ
  unfold mNorm at ha hb
  unfold gn uu vA vB sgnB
  cases s1 <;> cases s2 <;> simp <;> omega

/-- **A breaking round is good**: if the direction factor is a unit before round `t` and not a
unit in round `t`, the robots form a tower or are separated off the walls after round `t`. -/
theorem good_break {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (i0 j0 : Fin p.robots) (hij : i0 ≠ j0) (hall : ∀ k, k = i0 ∨ k = j0)
    (σf : JT col K → Bool × Bool) (c0 : Cfg p N N)
    (hd0 : mNorm (gAx (pos p N N c0 j0) - gAx (pos p N N c0 i0)) = 1) (M t : ℕ)
    (hM : DeepIn N M (pos p N N c0 i0)) (ht : t + 6 ≤ M) (hN : 2 * p.robots < N)
    (hu : ∀ s, s < t → gn (uS p N σf (jointOf p N i0 j0 c0) s) = 1)
    (hb : gn (uS p N σf (jointOf p N i0 j0 c0) t) ≠ 1) : Good p N N c0 := by
  have early := pair_early p N i0 j0 hij hall σf c0 hd0 M t hM (by omega) hu
  obtain ⟨h1, h2, -⟩ := pair_sim p N i0 j0 hij hall σf c0 hd0 (t + 1)
    (fun s hs => early s (by omega))
  have hβt := (early t le_rfl).2.2
  have hα := coef_bound_le (uS p N σf (jointOf p N i0 j0 c0))
    (vS p N σf (jointOf p N i0 j0 c0)) (fun t => gn_vA p N _ _) (t + 1)
    (fun r hr => (early r (by omega)).2.2)
  have hβ1 : (coefS (uS p N σf (jointOf p N i0 j0 c0)) (vS p N σf (jointOf p N i0 j0 c0))
      (t + 1)).2 = uS p N σf (jointOf p N i0 j0 c0) t *
        (coefS (uS p N σf (jointOf p N i0 j0 c0)) (vS p N σf (jointOf p N i0 j0 c0)) t).2 := rfl
  have hgn3 : gn (uS p N σf (jointOf p N i0 j0 c0) t) ≤ 3 := gn_uu_le p N _ _
  rw [← gn_mul_unit hβt (z := uS p N σf (jointOf p N i0 j0 c0) t)] at hb hgn3
  rw [← hβ1] at hb hgn3
  obtain ⟨k1, k2⟩ := pos_close _ _ _ _ hd0 _ _ h1 h2
  apply good_of_reach p N N c0 (pairPol p N i0 j0 σf) (t + 1)
  have hdist := congrArg (fun x => x - gAx (pos p N N
    (polConf p N N (pairPol p N i0 j0 σf) c0 (t + 1)) i0)) h2
  simp only [add_sub_cancel_left] at hdist
  have hm := mNorm_pcmul hd0 (coefS (uS p N σf (jointOf p N i0 j0 c0))
    (vS p N σf (jointOf p N i0 j0 c0)) (t + 1)).2
  rw [← hdist] at hm
  have hdi := deep_near hM (by omega : _ + 1 ≤ M) (v := pos p N N
    (polConf p N N (pairPol p N i0 j0 σf) c0 (t + 1)) i0)
  have hdj := deep_near hM (by omega : _ + 1 ≤ M) (v := pos p N N
    (polConf p N N (pairPol p N i0 j0 σf) c0 (t + 1)) j0)
  by_cases h0 : gn (coefS (uS p N σf (jointOf p N i0 j0 c0))
      (vS p N σf (jointOf p N i0 j0 c0)) (t + 1)).2 = 0
  · apply good_of_tower
    refine ⟨i0, j0, hij, ?_⟩
    rw [h0] at hm
    have := mNorm_eq_zero hm
    exact (gAx_injective N N (sub_eq_zero.mp this)).symm
  · obtain ⟨a1, a2, a3, a4⟩ := hdi
    obtain ⟨b1, b2, b3, b4⟩ := hdj
    exact good_sep p N N _ i0 j0 hij hall hN ⟨a1, by omega⟩ ⟨a3, by omega⟩ ⟨b1, by omega⟩
      ⟨b3, by omega⟩ (by omega)

/-- **The glider.**  If every round keeps the pair adjacent, the joint states repeat from `t0` with
period `q`, the factor of a period is `1`, all the motion of a period is on the axis and the drift
`D` of a period is not zero, the pair is a glider along its axis. -/
theorem pair_glider {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (i0 j0 : Fin p.robots) (hij : i0 ≠ j0) (hall : ∀ k, k = i0 ∨ k = j0)
    (σf : JT col K → Bool × Bool) (c0 : Cfg p N N)
    (hd0 : mNorm (gAx (pos p N N c0 j0) - gAx (pos p N N c0 i0)) = 1) (M : ℕ)
    (hM : DeepIn N M (pos p N N c0 i0)) (t0 q : ℕ) (_hq : 0 < q) (htq : t0 + q + 2 ≤ M)
    (hu : ∀ t, gn (uS p N σf (jointOf p N i0 j0 c0) t) = 1)
    (hper : ∀ n r, uS p N σf (jointOf p N i0 j0 c0) (t0 + n * q + r) =
        uS p N σf (jointOf p N i0 j0 c0) (t0 + r) ∧
      vS p N σf (jointOf p N i0 j0 c0) (t0 + n * q + r) =
        vS p N σf (jointOf p N i0 j0 c0) (t0 + r))
    (hJper : ∀ n r, Jt p N (jointOf p N i0 j0 c0) (t0 + n * q + r) =
      Jt p N (jointOf p N i0 j0 c0) (t0 + r))
    (hR : (coefS (fun s => uS p N σf (jointOf p N i0 j0 c0) (t0 + s))
      (fun s => vS p N σf (jointOf p N i0 j0 c0) (t0 + s)) q).2 = 1)
    (hreal : ∀ r, r ≤ q →
      (coefS (fun s => uS p N σf (jointOf p N i0 j0 c0) (t0 + s))
        (fun s => vS p N σf (jointOf p N i0 j0 c0) (t0 + s)) r).1.im = 0 ∧
      (coefS (fun s => uS p N σf (jointOf p N i0 j0 c0) (t0 + s))
        (fun s => vS p N σf (jointOf p N i0 j0 c0) (t0 + s)) r).2.im = 0)
    (hDq : (coefS (fun s => uS p N σf (jointOf p N i0 j0 c0) (t0 + s))
      (fun s => vS p N σf (jointOf p N i0 j0 c0) (t0 + s)) q).1 ≠ 0) :
    ∃ (e : ℤ × ℤ) (k : ℤ), mNorm e = 1 ∧ k ≠ 0 ∧
      (∀ r, r ≤ q → ∀ i j, i ≠ j →
        mNorm (gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 (t0 + r)) j) -
          gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 (t0 + r)) i)) = 1) ∧
      (∀ r, r ≤ q → ∀ i j, ∃ z : ℤ,
        gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 (t0 + r)) i) -
          gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 t0) j) = z • e) ∧
      (∀ n r, r < q →
        (∀ s, t0 ≤ s → s < t0 + n * q + r →
          ∀ i, DeepIn N 1 (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 s) i)) →
        ∀ i,
          gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 (t0 + n * q + r)) i) =
              gAx (pos p N N (polConf p N N (pairPol p N i0 j0 σf) c0 (t0 + r)) i) +
                ((n : ℤ) * k) • e ∧
            (polConf p N N (pairPol p N i0 j0 σf) c0 (t0 + n * q + r) i).1.2 =
              (polConf p N N (pairPol p N i0 j0 σf) c0 (t0 + r) i).1.2 ∧
            (polConf p N N (pairPol p N i0 j0 σf) c0 (t0 + n * q + r) i).2 =
              (polConf p N N (pairPol p N i0 j0 σf) c0 (t0 + r) i).2) := by
  set J0 := jointOf p N i0 j0 c0 with hJ0
  set d0 := gAx (pos p N N c0 j0) - gAx (pos p N N c0 i0) with hd0def
  set cf := coefS (uS p N σf J0) (vS p N σf J0) with hcf
  set sh := coefS (fun s => uS p N σf J0 (t0 + s)) (fun s => vS p N σf J0 (t0 + s)) with hsh
  set π := pairPol p N i0 j0 σf with hπ
  have hv : ∀ t, gn (vS p N σf J0 t) ≤ 1 := fun t => gn_vA p N _ _
  have early := pair_early p N i0 j0 hij hall σf c0 hd0 M (t0 + q) hM htq (fun s _ => hu s)
  have simT : ∀ T, (∀ s, s < T → DeepIn N 1 (pos p N N (polConf p N N π c0 s) i0) ∧
      DeepIn N 1 (pos p N N (polConf p N N π c0 s) j0)) →
      gAx (pos p N N (polConf p N N π c0 T) i0) = gAx (pos p N N c0 i0) + pcmul (cf T).1 d0 ∧
      gAx (pos p N N (polConf p N N π c0 T) j0) =
        gAx (pos p N N (polConf p N N π c0 T) i0) + pcmul (cf T).2 d0 ∧
      jointOf p N i0 j0 (polConf p N N π c0 T) = Jt p N J0 T := fun T h =>
    pair_sim p N i0 j0 hij hall σf c0 hd0 T
      (fun s hs => ⟨(h s hs).1, (h s hs).2, coef_unit _ _ hu s⟩)
  have simE : ∀ r, r ≤ q →
      gAx (pos p N N (polConf p N N π c0 (t0 + r)) i0) =
        gAx (pos p N N c0 i0) + pcmul (cf (t0 + r)).1 d0 ∧
      gAx (pos p N N (polConf p N N π c0 (t0 + r)) j0) =
        gAx (pos p N N (polConf p N N π c0 (t0 + r)) i0) + pcmul (cf (t0 + r)).2 d0 ∧
      jointOf p N i0 j0 (polConf p N N π c0 (t0 + r)) = Jt p N J0 (t0 + r) := fun r hr =>
    simT (t0 + r) (fun s hs => ⟨(early s (by omega)).1, (early s (by omega)).2.1⟩)
  have hshift : ∀ r, cf (t0 + r) = ((cf t0).1 + (sh r).1 * (cf t0).2, (sh r).2 * (cf t0).2) :=
    fun r => coef_shift _ _ t0 r
  have hβ0 : gn (cf t0).2 = 1 := coef_unit _ _ hu t0
  set e := pcmul (cf t0).2 d0 with he
  have hDqim := (hreal q le_rfl).1
  refine ⟨e, (sh q).1.re, by rw [he, mNorm_pcmul hd0]; exact hβ0, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hDq
    ext
    · exact h0
    · exact hDqim
  · intro r hr i j hne
    obtain ⟨-, h2, -⟩ := simE r hr
    have hb : gn (cf (t0 + r)).2 = 1 := coef_unit _ _ hu _
    have key : mNorm (gAx (pos p N N (polConf p N N π c0 (t0 + r)) j0) -
        gAx (pos p N N (polConf p N N π c0 (t0 + r)) i0)) = 1 := by
      rw [h2, add_sub_cancel_left, mNorm_pcmul hd0]; exact hb
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
    · exact absurd rfl hne
    · exact key
    · rw [mNorm_sub_comm]; exact key
    · exact absurd rfl hne
  · intro r hr i j
    obtain ⟨h1r, h2r, -⟩ := simE r hr
    obtain ⟨h10, h20, -⟩ := simE 0 (Nat.zero_le _)
    rw [add_zero] at h10 h20
    set a := (sh r).1.re
    set b := (sh r).2.re
    have hAr : gAx (pos p N N (polConf p N N π c0 (t0 + r)) i0) =
        gAx (pos p N N (polConf p N N π c0 t0) i0) + a • e := by
      rw [h1r, h10, hshift r, pcmul_add, pcmul_mul, pcmul_real (hreal r hr).1]
      abel
    have hBr : gAx (pos p N N (polConf p N N π c0 (t0 + r)) j0) =
        gAx (pos p N N (polConf p N N π c0 t0) i0) + a • e + b • e := by
      rw [h2r, hAr, hshift r, pcmul_mul, pcmul_real (hreal r hr).2]
    have hB0 : gAx (pos p N N (polConf p N N π c0 t0) j0) =
        gAx (pos p N N (polConf p N N π c0 t0) i0) + e := h20
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
    · exact ⟨a, by rw [hAr]; abel⟩
    · exact ⟨a - 1, by rw [hAr, hB0, sub_smul, one_smul]; abel⟩
    · exact ⟨a + b, by rw [hBr, add_smul]; abel⟩
    · exact ⟨a + b - 1, by rw [hBr, hB0, sub_smul, add_smul, one_smul]; abel⟩
  · intro n r hr hdeep
    have hT := simT (t0 + n * q + r) (by
      intro s hs
      by_cases hs' : s ≤ t0 + q
      · exact ⟨(early s hs').1, (early s hs').2.1⟩
      · exact ⟨hdeep s (by omega) hs i0, hdeep s (by omega) hs j0⟩)
    obtain ⟨h1T, h2T, h3T⟩ := hT
    obtain ⟨h1r, h2r, h3r⟩ := simE r hr.le
    have hcn := coef_period_n _ _ t0 q hper n
    rw [hR] at hcn
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      one_mul] at hcn
    have hcT : cf (t0 + n * q + r) =
        ((cf t0).1 + (sh q).1 * (n : ℤ√(-1)) * (cf t0).2 + (sh r).1 * (cf t0).2,
          (sh r).2 * (cf t0).2) := by
      rw [hcf, coef_period _ _ t0 q hper n r, hcn]
    have hG : (cf (t0 + n * q + r)).1 =
        (cf (t0 + r)).1 + (((n : ℤ) * (sh q).1.re : ℤ) : ℤ√(-1)) * (cf t0).2 := by
      rw [hcT, hshift r]
      simp only
      nth_rewrite 1 [real_eq_cast hDqim]
      push_cast
      ring
    have hG2 : (cf (t0 + n * q + r)).2 = (cf (t0 + r)).2 := by
      rw [hcT, hshift r]
    have hAT : gAx (pos p N N (polConf p N N π c0 (t0 + n * q + r)) i0) =
        gAx (pos p N N (polConf p N N π c0 (t0 + r)) i0) + ((n : ℤ) * (sh q).1.re) • e := by
      rw [h1T, h1r, hG, pcmul_add, pcmul_mul, pcmul_intCast]
      abel
    have hBT : gAx (pos p N N (polConf p N N π c0 (t0 + n * q + r)) j0) =
        gAx (pos p N N (polConf p N N π c0 (t0 + r)) j0) + ((n : ℤ) * (sh q).1.re) • e := by
      rw [h2T, h2r, hAT, hG2]
      abel
    have hJ : jointOf p N i0 j0 (polConf p N N π c0 (t0 + n * q + r)) =
        jointOf p N i0 j0 (polConf p N N π c0 (t0 + r)) := by
      rw [h3T, h3r, hJper]
    have s1 : (polConf p N N π c0 (t0 + n * q + r) i0).2 = (polConf p N N π c0 (t0 + r) i0).2 :=
      congrArg (fun x => x.1.1) hJ
    have l1 : (polConf p N N π c0 (t0 + n * q + r) i0).1.2 =
        (polConf p N N π c0 (t0 + r) i0).1.2 := congrArg (fun x => x.1.2) hJ
    have s2 : (polConf p N N π c0 (t0 + n * q + r) j0).2 = (polConf p N N π c0 (t0 + r) j0).2 :=
      congrArg (fun x => x.2.1) hJ
    have l2 : (polConf p N N π c0 (t0 + n * q + r) j0).1.2 =
        (polConf p N N π c0 (t0 + r) j0).1.2 := congrArg (fun x => x.2.2) hJ
    intro i
    rcases hall i with rfl | rfl
    · exact ⟨hAT, l1, s1⟩
    · exact ⟨hBT, l2, s2⟩

/-! ### First repetition and periodic joint states -/

theorem first_repeat {α : Type*} [Fintype α] (f : ℕ → α) :
    ∃ t0 t1, t0 < t1 ∧ t1 ≤ Fintype.card α ∧ f t0 = f t1 ∧
      ∀ a b, a < t1 → b < t1 → f a = f b → a = b := by
  classical
  have hex : ∃ t1, ∃ t0, t0 < t1 ∧ f t0 = f t1 ∧ t1 ≤ Fintype.card α := by
    obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card α + 1) => f i) (by simp)
    have hx := x.isLt
    have hy := y.isLt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
    · exact ⟨y, x, h, he, by omega⟩
    · exact ⟨x, y, h, he.symm, by omega⟩
  obtain ⟨t0, h01, he, hle⟩ := Nat.find_spec hex
  refine ⟨t0, Nat.find hex, h01, hle, he, ?_⟩
  intro a b ha hb hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact Nat.find_min hex hb ⟨a, h, hab, by omega⟩
  · exact Nat.find_min hex ha ⟨b, h, hab.symm, by omega⟩

theorem iter_period {α : Type*} (f : α → α) (x : α) (q : ℕ) (h : f^[q] x = x) (n : ℕ) :
    f^[n * q] x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Function.iterate_add_apply, h, ih]

theorem Jt_period {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (J0 : JT col K) (t0 q : ℕ)
    (h : Jt p N J0 (t0 + q) = Jt p N J0 t0) (n r : ℕ) :
    Jt p N J0 (t0 + n * q + r) = Jt p N J0 (t0 + r) := by
  unfold Jt at h ⊢
  have h' : (phiJ p N)^[q] ((phiJ p N)^[t0] J0) = (phiJ p N)^[t0] J0 := by
    rw [← Function.iterate_add_apply, add_comm]; exact h
  rw [show t0 + n * q + r = r + (n * q + t0) by ring, Function.iterate_add_apply,
    Function.iterate_add_apply, iter_period _ _ _ h', ← Function.iterate_add_apply, add_comm]

/-- **An adjacent pair far from the walls loses or glides** ([Rauch2021Chirality] Lemmas 1-2,
p. 101, made rigorous).  There is `M` (depending on the program only, not on `N`) such that from
every configuration with both robots at least `M` from every wall and within distance `5` of each
other, either the adversary wins (`Good`), or under some policy `π` the pair is, from round
`t0 ≤ M` on, a *glider*: adjacent, on one line of direction `e`, and translated by `k • e`
(`k ≠ 0`) every `q` rounds, with the same lights and states, as long as both robots keep a full
view (every coordinate in `[1, N - 2]`). -/
theorem interior_glider (alg : model_grid_fsync_perpetual.Algo) (h2 : alg.1.team = 2) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ (N : ℕ) (c : Cfg alg.1.program N N),
      (∀ i, DeepIn N M (pos alg.1.program N N c i)) →
      (∃ i j, i ≠ j ∧
        mNorm (gAx (pos alg.1.program N N c j) - gAx (pos alg.1.program N N c i)) ≤ 5) →
      Good alg.1.program N N c ∨
        ∃ (π : ℕ → Cfg alg.1.program N N → Fin alg.1.program.robots → GFrame)
          (t0 q : ℕ) (e : ℤ × ℤ) (k : ℤ),
          0 < q ∧ t0 + q ≤ M ∧ mNorm e = 1 ∧ k ≠ 0 ∧
          (∀ r, r ≤ q → ∀ i j, i ≠ j →
            mNorm (gAx (pos alg.1.program N N (polConf alg.1.program N N π c (t0 + r)) j) -
              gAx (pos alg.1.program N N (polConf alg.1.program N N π c (t0 + r)) i)) = 1) ∧
          (∀ r, r ≤ q → ∀ i j, ∃ z : ℤ,
            gAx (pos alg.1.program N N (polConf alg.1.program N N π c (t0 + r)) i) -
              gAx (pos alg.1.program N N (polConf alg.1.program N N π c t0) j) = z • e) ∧
          (∀ n r, r < q →
            (∀ s, t0 ≤ s → s < t0 + n * q + r →
              ∀ i, DeepIn N 1 (pos alg.1.program N N (polConf alg.1.program N N π c s) i)) →
            ∀ i,
              gAx (pos alg.1.program N N (polConf alg.1.program N N π c (t0 + n * q + r)) i) =
                  gAx (pos alg.1.program N N (polConf alg.1.program N N π c (t0 + r)) i) +
                    ((n : ℤ) * k) • e ∧
                (polConf alg.1.program N N π c (t0 + n * q + r) i).1.2 =
                  (polConf alg.1.program N N π c (t0 + r) i).1.2 ∧
                (polConf alg.1.program N N π c (t0 + n * q + r) i).2 =
                  (polConf alg.1.program N N π c (t0 + r) i).2) := by
  classical
  have hr : alg.1.program.robots = 2 := h2
  let i0 : Fin alg.1.program.robots := ⟨0, by omega⟩
  let j0 : Fin alg.1.program.robots := ⟨1, by omega⟩
  have hij : i0 ≠ j0 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, j0] at this
  have hall : ∀ k, k = i0 ∨ k = j0 := by
    intro k
    obtain ⟨k, hk⟩ := k
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  set m := Fintype.card (JT alg.1.colours alg.1.states) with hm
  refine ⟨5 * m + 6, by omega, ?_⟩
  intro N c hdeep hnear
  set M := 5 * m + 6 with hMdef
  have hM : DeepIn N M (pos alg.1.program N N c i0) := hdeep i0
  have hN : 2 * alg.1.program.robots < N := by obtain ⟨_, h, _⟩ := hM; rw [hr]; omega
  have hd5 : mNorm (gAx (pos alg.1.program N N c j0) - gAx (pos alg.1.program N N c i0)) ≤ 5 := by
    obtain ⟨i, j, hij', h⟩ := hnear
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
    · exact absurd rfl hij'
    · exact h
    · rw [mNorm_sub_comm]; exact h
    · exact absurd rfl hij'
  -- distance 0: a tower
  by_cases hD0 : mNorm (gAx (pos alg.1.program N N c j0) - gAx (pos alg.1.program N N c i0)) = 0
  · left
    apply good_of_tower
    exact ⟨i0, j0, hij, (gAx_injective N N (sub_eq_zero.mp (mNorm_eq_zero hD0))).symm⟩
  -- distance 2 to 5: separated off the walls
  by_cases hD2 : 2 ≤ mNorm (gAx (pos alg.1.program N N c j0) - gAx (pos alg.1.program N N c i0))
  · left
    obtain ⟨a1, a2, a3, a4⟩ := hdeep i0
    obtain ⟨b1, b2, b3, b4⟩ := hdeep j0
    exact good_sep alg.1.program N N c i0 j0 hij hall hN ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hD2
  -- distance 1: the joint states evolve deterministically
  have hd0 : mNorm (gAx (pos alg.1.program N N c j0) - gAx (pos alg.1.program N N c i0)) = 1 := by omega
  set J0 := jointOf alg.1.program N i0 j0 c with hJ0
  obtain ⟨t0, t1, h01, ht1, hrep, hdist⟩ := first_repeat (Jt alg.1.program N J0)
  set q := t1 - t0 with hqdef
  have hq : 0 < q := by omega
  have hJper : ∀ n r, Jt alg.1.program N J0 (t0 + n * q + r) = Jt alg.1.program N J0 (t0 + r) :=
    Jt_period alg.1.program N J0 t0 q (by rw [show t0 + q = t1 by omega]; exact hrep.symm)
  have hJrange : ∀ t, ∃ s, s < t1 ∧ Jt alg.1.program N J0 t = Jt alg.1.program N J0 s := by
    intro t
    by_cases ht : t < t1
    · exact ⟨t, ht, rfl⟩
    · refine ⟨t0 + (t - t0) % q, by have := Nat.mod_lt (t - t0) hq; omega, ?_⟩
      have := hJper ((t - t0) / q) ((t - t0) % q)
      rw [← this]
      congr 1
      have := Nat.div_add_mod (t - t0) q
      rw [mul_comm] at this
      omega
  by_cases hA : ∃ t, t < t1 ∧ ∃ σ, gn (uu alg.1.program N (Jt alg.1.program N J0 t) σ) ≠ 1
  · -- a breaking round before the first repetition
    left
    let σb : JT alg.1.colours alg.1.states → Bool × Bool := fun J =>
      if h : ∃ σ, gn (uu alg.1.program N J σ) ≠ 1 then Classical.choose h else (false, false)
    have hts := Nat.find_spec hA
    apply good_break alg.1.program N i0 j0 hij hall σb c hd0 M (Nat.find hA) hM (by omega) hN
    · intro s hs
      have hn := Nat.find_min hA hs
      have hno : ¬ ∃ σ, gn (uu alg.1.program N (Jt alg.1.program N J0 s) σ) ≠ 1 := fun h => hn ⟨by omega, h⟩
      push Not at hno
      exact hno _
    · show gn (uu alg.1.program N (Jt alg.1.program N J0 (Nat.find hA)) (σb (Jt alg.1.program N J0 (Nat.find hA)))) ≠ 1
      have h := hts.2
      simp only [σb, h, ↓reduceDIte]
      exact Classical.choose_spec h
  push Not at hA
  have hsurv : ∀ t σ, gn (uu alg.1.program N (Jt alg.1.program N J0 t) σ) = 1 := by
    intro t σ
    obtain ⟨s, hs, he⟩ := hJrange t
    rw [he]; exact hA s hs σ
  have huAll : ∀ σf : JT alg.1.colours alg.1.states → Bool × Bool, ∀ t,
      gn (uS alg.1.program N σf J0 t) = 1 := fun σf t => hsurv _ _
  have hvAll : ∀ σf : JT alg.1.colours alg.1.states → Bool × Bool, ∀ t,
      gn (vS alg.1.program N σf J0 t) ≤ 1 := fun σf t => gn_vA alg.1.program N _ _
  have hperAll : ∀ σf : JT alg.1.colours alg.1.states → Bool × Bool, ∀ n r,
      uS alg.1.program N σf J0 (t0 + n * q + r) = uS alg.1.program N σf J0 (t0 + r) ∧
        vS alg.1.program N σf J0 (t0 + n * q + r) = vS alg.1.program N σf J0 (t0 + r) := by
    intro σf n r
    unfold uS vS
    rw [hJper]
    exact ⟨rfl, rfl⟩
  -- a bounded orbit is good
  have bdd : ∀ σf : JT alg.1.colours alg.1.states → Bool × Bool,
      (coefS (fun s => uS alg.1.program N σf J0 (t0 + s)) (fun s => vS alg.1.program N σf J0 (t0 + s)) q).1 *
        (1 + (coefS (fun s => uS alg.1.program N σf J0 (t0 + s)) (fun s => vS alg.1.program N σf J0 (t0 + s)) q).2 +
          (coefS (fun s => uS alg.1.program N σf J0 (t0 + s)) (fun s => vS alg.1.program N σf J0 (t0 + s)) q).2 ^ 2 +
          (coefS (fun s => uS alg.1.program N σf J0 (t0 + s)) (fun s => vS alg.1.program N σf J0 (t0 + s)) q).2 ^ 3) = 0 →
      Good alg.1.program N N c := by
    intro σf hD
    exact good_bounded alg.1.program N i0 j0 hij hall σf c hd0 M (t0 + 4 * q) hM (by omega) (huAll σf)
      (coef_bounded _ _ (huAll σf) (hvAll σf) t0 q hq (hperAll σf) hD)
  let σ0 : JT alg.1.colours alg.1.states → Bool × Bool := fun _ => (false, false)
  have hRunit : ∀ σf : JT alg.1.colours alg.1.states → Bool × Bool,
      gn (coefS (fun s => uS alg.1.program N σf J0 (t0 + s)) (fun s => vS alg.1.program N σf J0 (t0 + s)) q).2 = 1 :=
    fun σf => coef_unit _ _ (fun s => huAll σf (t0 + s)) q
  by_cases hR1 : (coefS (fun s => uS alg.1.program N σ0 J0 (t0 + s)) (fun s => vS alg.1.program N σ0 J0 (t0 + s)) q).2 = 1
  swap
  · -- the period turns the pair: bounded
    left
    apply bdd σ0
    rw [(unit_geom (hRunit σ0) hR1).2, mul_zero]
  by_cases hturn : ∃ r, r < q ∧ (uS alg.1.program N σ0 J0 (t0 + r)).im ≠ 0
  · -- a turn in the period: flip its sides, the period then reverses the pair
    left
    obtain ⟨r, hrq, him⟩ := hturn
    let σ1 : JT alg.1.colours alg.1.states → Bool × Bool := fun J =>
      if J = Jt alg.1.program N J0 (t0 + r) then (true, true) else (false, false)
    apply bdd σ1
    have hprod : (coefS (fun s => uS alg.1.program N σ1 J0 (t0 + s)) (fun s => vS alg.1.program N σ1 J0 (t0 + s)) q).2 =
        -(coefS (fun s => uS alg.1.program N σ0 J0 (t0 + s)) (fun s => vS alg.1.program N σ0 J0 (t0 + s)) q).2 := by
      rw [coef_prod, coef_prod]
      have hmem : r ∈ Finset.range q := Finset.mem_range.mpr hrq
      rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
      have hrest : ∏ s ∈ (Finset.range q).erase r, uS alg.1.program N σ1 J0 (t0 + s) =
          ∏ s ∈ (Finset.range q).erase r, uS alg.1.program N σ0 J0 (t0 + s) := by
        apply Finset.prod_congr rfl
        intro s hs
        have hsr : s ≠ r := Finset.ne_of_mem_erase hs
        have hsq : s < q := Finset.mem_range.mp (Finset.mem_of_mem_erase hs)
        have hne : Jt alg.1.program N J0 (t0 + s) ≠ Jt alg.1.program N J0 (t0 + r) := by
          intro h
          have := hdist _ _ (by omega) (by omega) h
          omega
        unfold uS
        simp only [σ1, σ0, hne, ↓reduceIte]
      have hhere : uS alg.1.program N σ1 J0 (t0 + r) = -uS alg.1.program N σ0 J0 (t0 + r) := by
        unfold uS
        simp only [σ1, σ0, ↓reduceIte]
        exact uu_flip alg.1.program N _ (false, false) (hsurv _ _) him
      rw [hrest, hhere]
      ring
    have hne1 : (coefS (fun s => uS alg.1.program N σ1 J0 (t0 + s)) (fun s => vS alg.1.program N σ1 J0 (t0 + s)) q).2 ≠
        1 := by
      rw [hprod, hR1]
      intro h
      have := congrArg Zsqrtd.re h
      simp at this
    rw [(unit_geom (hRunit σ1) hne1).2, mul_zero]
  push Not at hturn
  -- no turn in the period: everything is on the axis
  have hvreal : ∀ r, r < q → (vS alg.1.program N σ0 J0 (t0 + r)).im = 0 := fun r hr =>
    vA_real alg.1.program N _ (hsurv _) _ (hturn r hr)
  have hreal : ∀ r, r ≤ q →
      (coefS (fun s => uS alg.1.program N σ0 J0 (t0 + s)) (fun s => vS alg.1.program N σ0 J0 (t0 + s)) r).1.im = 0 ∧
      (coefS (fun s => uS alg.1.program N σ0 J0 (t0 + s)) (fun s => vS alg.1.program N σ0 J0 (t0 + s)) r).2.im = 0 := by
    intro r
    induction r with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ r ih =>
      intro hr
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hu0 := hturn r (by omega)
      have hv0 := hvreal r (by omega)
      constructor
      · show ((coefS _ _ r).1 + vS alg.1.program N σ0 J0 (t0 + r) * (coefS _ _ r).2).im = 0
        simp only [Zsqrtd.im_add, Zsqrtd.im_mul, i1, i2, hv0]
        ring
      · show (uS alg.1.program N σ0 J0 (t0 + r) * (coefS _ _ r).2).im = 0
        simp only [Zsqrtd.im_mul, i2, hu0]
        ring
  by_cases hDq : (coefS (fun s => uS alg.1.program N σ0 J0 (t0 + s)) (fun s => vS alg.1.program N σ0 J0 (t0 + s)) q).1 = 0
  · left
    apply bdd σ0
    rw [hDq, zero_mul]
  · right
    obtain ⟨e, k, he, hk, c1, c2, c3⟩ := pair_glider alg.1.program N i0 j0 hij hall σ0 c hd0 M hM t0 q hq
      (by omega) (huAll σ0) (hperAll σ0) hJper hR1 hreal hDq
    exact ⟨pairPol alg.1.program N i0 j0 σ0, t0, q, e, k, hq, by omega, he, hk, c1, c2, c3⟩

end MobilityMatters.Survey.ExplorationLuminous.GridRauchLower
