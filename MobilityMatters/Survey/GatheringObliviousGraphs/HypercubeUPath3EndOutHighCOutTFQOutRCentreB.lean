module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CbPNe
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0ViewEq
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQOutRCentreBX

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre, the star and the next leaf leave, the robot at `flipR y f` moves back to `y` along `f`; cases of the next answer `S`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #2047
(`HypercubeUPath3EndOutHighCOutTFQOutRStayCentre.lean`), split by the answer `S` of the rule at the
view of the robot `R1` at `flipR (flipR y a) g` (frame `1`) in round 4 of the run of three single
robots `R0, R1, R2` on `y, flipR y a, flipR y b`, order `R0, R1, R2`, frames `1` (`hC`, `hT`, `hQ`,
then `hR` for `R0` at `flipR y f`): the occupied nodes are `y`, `flipR (flipR y a) g`, `flipR (flipR y b) h`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, case `R` centre, `S`: the robot at `flipR (flipR y a) g` moves along `b` or `h`, toward the robot at `flipR (flipR y b) h` | `path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sQ` | PROVED |
| Corollary 1 p.8, case `R` centre, `S`: the robot at `flipR (flipR y a) g` moves along a coordinate other than `a, b, g, h` (possibly `f`) | `path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut` | PROVED (the cases `X` stay, back, out by #2289, `HypercubeUPath3EndOutHighCOutTFQOutRCentreBX.lean`) |
| Corollary 1 p.8, case `R` centre, `S` out, and the robot at `flipR (flipR y b) h` then moves toward `flipR (flipR (flipR y a) g) f` (along `a`, `g` or `f`) | `path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xFar` | PROVED (helper) |

**Proof.** The run of the parent (robots `R0, R1, R2` on `y, flipR y a, flipR y b`, order
`R0, R1, R2`, frames `1`: `hC`, `hT`, `hQ`, `hR`) reaches `y, P = [a,g], Q = [b,h]` in round 4
(`[S]` is `y` with the coordinates `S` flipped).  From there both proved cases are lassos of three
rounds that close up to a cube automorphism `p ↦ w ⊕ ((y ⊕ p) ∘ τ⁻¹)` (`cbAff`): such a map sends
a round with frame `π` to a round with frame `τ * π` (`cb_step_aff`), so the run repeats for ever
and robots `1` and `2` never meet (`cb_lasso`).
* `sQ`: `R1` moves to `[a,g,b]` (frame `swap s b`), `R2` sees the view of `hQ` (frame
  `σ = (b h f)`) and moves to `[b,h,f]`, `R0` sees the view of `hR` (frame `σ`) and moves to `[b]`;
  the result is the image of round 4 under `w = [b]`, `τ = σ`.
* `sOut`, `X` toward `P'`: `R1` moves to `P' = [a,g,f]` (frame `swap s f`), `R2` moves to
  `[a,b,h]` (frame `swap x a`), `R0` sees the view of `hR` (frame `τ = (a g f)`) and moves to
  `[a]`; the result is the image of round 4 under `w = [a]`, `τ`.
The other answers `X` of `R2` are proved in #2289 (`HypercubeUPath3EndOutHighCOutTFQOutRCentreBX.lean`).  `hA`, `hE` and `4 ≤ d` are not needed.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQOutRCentreB

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR actId schedId schedId_ok hviewN flipR_flipR)
/-! ## Helpers (shared helpers from `Shared/Helpers07.lean`; the others as in
`HypercubeUPath3EndOutHighCOutTFQOutRCentreA.lean`, under the prefix `cb`) -/

/-- An execution from a recursion, one robot per round in the order `0, 1, …, k - 1`. -/
def cbExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → Fin d → Bool) (u : HRule)
    (pos : ℕ → Fin k → Fin d → Bool) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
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

/-- Two configurations with the same occupied nodes give the same view. -/
theorem cb_view_eq' {d k k' : ℕ} (c : Fin k → Fin d → Bool) (c' : Fin k' → Fin d → Bool)
    (p p' : Fin d → Bool) (π π' : Equiv.Perm (Fin d))
    (h : ∀ z, (∃ r, c r = hframe p π z) ↔ (∃ r, c' r = hframe p' π' z)) :
    hview .none c p π = hview .none c' p' π' :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0ViewEq.view_eq c c' p p' π π' h

/-- The position, in the frame `(p, π)`, of the node `n`. -/
def cbTr {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (n : Fin d → Bool) :
    Fin d → Bool :=
  fun j => xor (p (π j)) (n (π j))

/-- `n` is the node seen as `q` in the frame `(p, π)` exactly when `q` is the position of `n`
 in that frame, as given by `cbTr p π n`. -/
theorem cb_hframe_iff {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (n q : Fin d → Bool) :
    n = hframe p π q ↔ q = cbTr p π n := by
  constructor
  · intro h
    funext j
    have h1 := congrFun h (π j)
    simp only [hframe, Equiv.symm_apply_apply] at h1
    simp only [cbTr]
    revert h1
    cases p (π j) <;> cases q j <;> cases n (π j) <;> simp
  · intro h
    subst h
    funext i
    simp only [hframe, cbTr, Equiv.apply_symm_apply]
    cases p i <;> cases n i <;> simp

/-- Two configurations whose nodes have the same positions in the two frames give the same view. -/
theorem cb_view_eq {d k k' : ℕ} (c : Fin k → Fin d → Bool) (c' : Fin k' → Fin d → Bool)
    (p p' : Fin d → Bool) (π π' : Equiv.Perm (Fin d))
    (h1 : ∀ r, ∃ r', cbTr p π (c r) = cbTr p' π' (c' r'))
    (h2 : ∀ r', ∃ r, cbTr p' π' (c' r') = cbTr p π (c r)) :
    hview .none c p π = hview .none c' p' π' := by
  apply cb_view_eq'
  intro q
  simp only [cb_hframe_iff]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨r', h⟩ := h1 r
    exact ⟨r', hr.trans h⟩
  · rintro ⟨r', hr⟩
    obtain ⟨r, h⟩ := h2 r'
    exact ⟨r, hr.trans h⟩

/-- The origin `p` has the same position in its own frame `(p, π)` as the origin `p'`
 has in its own frame `(p', π')`: both positions are the all-false word. -/
theorem cb_tr_self {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (p' : Fin d → Bool)
    (π' : Equiv.Perm (Fin d)) : cbTr p π p = cbTr p' π' p' := by
  funext j
  simp [cbTr]

/-- Answering `some j` in the frame `(p, π)` moves from `p` by flipping the coordinate
 `π j`, i.e. to `flipR p (π j)`. -/
theorem cb_hdest {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip.hdest_some_xor p π j

/-- Flipping two distinct coordinates `a` and `b` of `y` gives two distinct nodes. -/
theorem cb_flip_ne {d : ℕ} (y : Fin d → Bool) {a b : Fin d} (h : a ≠ b) : flipR y a ≠ flipR y b :=
  fun h' => by have := congrFun h' a; simp [flipR, h] at this

/-- With `a ≠ b` and `g ≠ a`, flipping `y` at `a` and then at `g` does not give `flipR y b`. -/
theorem cb_P_ne {d : ℕ} (y : Fin d → Bool) {a b g : Fin d} (hab : a ≠ b) (hga : g ≠ a) :
    flipR (flipR y a) g ≠ flipR y b := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CbPNe.cb_P_ne y hab hga

/-- With `a ≠ b`, `g ≠ a` and `h ≠ a`, the two double flips
 `flipR (flipR y a) g` and `flipR (flipR y b) h` are distinct nodes. -/
theorem cb_PP_ne {d : ℕ} (y : Fin d → Bool) {a b g h : Fin d} (hab : a ≠ b) (hga : g ≠ a)
    (hha : h ≠ a) : flipR (flipR y a) g ≠ flipR (flipR y b) h := by
  intro hq
  have h1 := congrFun hq a
  have hag : a ≠ g := hga.symm
  have hah : a ≠ h := hha.symm
  revert h1
  cases y a <;> simp [flipR, hab, hag, hah]

/-- The word `p` relative to `y`. -/
def cbMsk {d : ℕ} (y p : Fin d → Bool) : Fin d → Bool := fun l => xor (y l) (p l)

/-- The position of `n` in the frame `(p, π)` is, at coordinate `j`, the xor of the masks
 `cbMsk y p` and `cbMsk y n` at `π j`: both words are measured relative to `y`. -/
theorem cb_tr_msk {d : ℕ} (y p n : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    cbTr p π n = fun j => xor (cbMsk y p (π j)) (cbMsk y n (π j)) := by
  funext j
  simp only [cbTr, cbMsk]
  cases y (π j) <;> cases p (π j) <;> cases n (π j) <;> rfl

/-- The mask of `flipR p i` relative to `y`, at `l`, is the mask of `p` at `l` xor-ed with
 `decide (l = i)`: flipping `p` at `i` changes the mask only at `l = i`. -/
theorem cb_msk_flip {d : ℕ} (y p : Fin d → Bool) (i l : Fin d) :
    cbMsk y (flipR p i) l = xor (cbMsk y p l) (decide (l = i)) := by
  simp only [cbMsk, flipR]
  cases y l <;> cases p l <;> cases decide (l = i) <;> rfl

/-- The mask of `y` relative to itself is `false` at every coordinate `l`. -/
theorem cb_msk_self {d : ℕ} (y : Fin d → Bool) (l : Fin d) : cbMsk y y l = false := by
  simp [cbMsk]

/-! ## Steps, affine maps of the cube and lassos -/

/-- One round: robot `r` with frame `π` acts on `c` and the result is `c'`. -/
def CbStp (u : HRule) {d : ℕ} (c : Fin 3 → Fin d → Bool) (r : Fin 3) (π : Equiv.Perm (Fin d))
    (c' : Fin 3 → Fin d → Bool) : Prop :=
  c' = Function.update c r (hdest (c r) π (u.move d (hview .none c (c r) π)))

/-- The cube automorphism `p ↦ w ⊕ ((v ⊕ p) ∘ τ⁻¹)`. -/
def cbAff {d : ℕ} (v w : Fin d → Bool) (τ : Equiv.Perm (Fin d)) (p : Fin d → Bool) :
    Fin d → Bool :=
  fun i => xor (w i) (cbMsk v p (τ.symm i))

/-- The automorphism applied to every robot. -/
def cbAc {d : ℕ} (v w : Fin d → Bool) (τ : Equiv.Perm (Fin d)) (c : Fin 3 → Fin d → Bool) :
    Fin 3 → Fin d → Bool :=
  fun r => cbAff v w τ (c r)

/-- The cube automorphism `cbAff v w τ` transports `hframe`: applying it to the origin `p`
 and relabelling the frame by `τ * π` gives the image under `cbAff v w τ` of `hframe p π z`. -/
theorem cb_hframe_aff {d : ℕ} (v w : Fin d → Bool) (τ π : Equiv.Perm (Fin d))
    (p z : Fin d → Bool) :
    hframe (cbAff v w τ p) (τ * π) z = cbAff v w τ (hframe p π z) := by
  funext i
  simp only [hframe, cbAff, cbMsk, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  cases w i <;> cases v (τ.symm i) <;> cases p (τ.symm i) <;> cases z (π.symm (τ.symm i)) <;> rfl

/-- The cube automorphism `cbAff v w τ` is injective: distinct nodes have distinct images. -/
theorem cb_aff_inj {d : ℕ} (v w : Fin d → Bool) (τ : Equiv.Perm (Fin d)) :
    Function.Injective (cbAff v w τ) := by
  intro p q hpq
  funext j
  have h1 := congrFun hpq (τ j)
  simp only [cbAff, cbMsk, Equiv.symm_apply_apply] at h1
  revert h1
  cases w (τ j) <;> cases v j <;> cases p j <;> cases q j <;> simp

/-- A cube automorphism preserves views: the view of the image configuration `cbAc v w τ c`
 from `cbAff v w τ p` under the relabelled frame `τ * π` is the view of `c` from `p` under `π`. -/
theorem cb_view_aff {d : ℕ} (v w : Fin d → Bool) (τ π : Equiv.Perm (Fin d))
    (c : Fin 3 → Fin d → Bool) (p : Fin d → Bool) :
    hview .none (cbAc v w τ c) (cbAff v w τ p) (τ * π) = hview .none c p π := by
  apply cb_view_eq'
  intro z
  simp only [cbAc, cb_hframe_aff, (cb_aff_inj v w τ).eq_iff]

theorem cb_hdest_aff {d : ℕ} (v w : Fin d → Bool) (τ π : Equiv.Perm (Fin d))
    (p : Fin d → Bool) (m : Option (Fin d)) :
    hdest (cbAff v w τ p) (τ * π) m = cbAff v w τ (hdest p π m) := by
  cases m with
  | none => rfl
  | some j => exact cb_hframe_aff v w τ π p (unitW j)

/-- An automorphism of the cube maps a round to a round (the frame is relabelled by `τ`). -/
theorem cb_step_aff (u : HRule) {d : ℕ} (v w : Fin d → Bool) (τ : Equiv.Perm (Fin d))
    {c c' : Fin 3 → Fin d → Bool} {r : Fin 3} {π : Equiv.Perm (Fin d)} (hs : CbStp u c r π c') :
    CbStp u (cbAc v w τ c) r (τ * π) (cbAc v w τ c') := by
  unfold CbStp at *
  rw [hs]
  show _ = Function.update (cbAc v w τ c) r (hdest (cbAff v w τ (c r)) (τ * π)
    (u.move d (hview .none (cbAc v w τ c) (cbAff v w τ (c r)) (τ * π))))
  rw [cb_view_aff, cb_hdest_aff]
  funext r'
  by_cases hr : r' = r
  · subst hr; simp [cbAc]
  · simp [cbAc, Function.update_of_ne hr]

theorem cb_step_iter (u : HRule) {d : ℕ} (v w : Fin d → Bool) (τ : Equiv.Perm (Fin d))
    {c c' : Fin 3 → Fin d → Bool} {r : Fin 3} {π : Equiv.Perm (Fin d)} (hs : CbStp u c r π c')
    (n : ℕ) : CbStp u ((cbAc v w τ)^[n] c) r (τ ^ n * π) ((cbAc v w τ)^[n] c') := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, pow_zero, one_mul]
    exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact cb_step_aff u v w τ ih

theorem cb_iter_apply {d : ℕ} (v w : Fin d → Bool) (τ : Equiv.Perm (Fin d))
    (c : Fin 3 → Fin d → Bool) (r : Fin 3) (n : ℕ) :
    ((cbAc v w τ)^[n] c) r = (cbAff v w τ)^[n] (c r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

/-- Positions: four prefix configurations, then a lasso of three rounds up to an automorphism. -/
def cbPos {d : ℕ} (C K : ℕ → Fin 3 → Fin d → Bool) (v w : Fin d → Bool)
    (τ : Equiv.Perm (Fin d)) (t : ℕ) : Fin 3 → Fin d → Bool :=
  if t < 4 then C t else (cbAc v w τ)^[(t - 4) / 3] (K ((t - 4) % 3))

/-- Frames: `1` in the prefix, then the lasso frames relabelled by powers of `τ`. -/
def cbFr {d : ℕ} (P : ℕ → Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin d)) (t : ℕ) :
    Equiv.Perm (Fin d) :=
  if t < 4 then 1 else τ ^ ((t - 4) / 3) * P ((t - 4) % 3)

/-- Four prefix rounds (robots `0, 1, 2, 0`, frames `1`) and a lasso of three rounds (robots
`1, 2, 0`) closing up to a cube automorphism give an execution in which robots `1` and `2` never
meet. -/
theorem cb_lasso (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ 3)
    (C K : ℕ → Fin 3 → Fin d → Bool) (P : ℕ → Equiv.Perm (Fin d)) (v w : Fin d → Bool)
    (τ : Equiv.Perm (Fin d))
    (h0 : CbStp u (C 0) 0 1 (C 1)) (h1 : CbStp u (C 1) 1 1 (C 2)) (h2 : CbStp u (C 2) 2 1 (C 3))
    (h3 : CbStp u (C 3) 0 1 (K 0))
    (k0 : CbStp u (K 0) 1 (P 0) (K 1)) (k1 : CbStp u (K 1) 2 (P 1) (K 2))
    (k2 : CbStp u (K 2) 0 (P 2) (cbAc v w τ (K 0)))
    (hC : ∀ i, i < 4 → C i 1 ≠ C i 2) (hK : ∀ i, i < 3 → K i 1 ≠ K i 2) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, hk, C 0⟩ := by
  have pl : ∀ n i, i < 3 → cbPos C K v w τ (n * 3 + i + 4) = (cbAc v w τ)^[n] (K i) := by
    intro n i hi
    simp only [cbPos, show ¬ (n * 3 + i + 4 < 4) by omega, ↓reduceIte,
      show (n * 3 + i + 4 - 4) / 3 = n by omega, show (n * 3 + i + 4 - 4) % 3 = i by omega]
  have fl : ∀ n i, i < 3 → cbFr P τ (n * 3 + i + 4) = τ ^ n * P i := by
    intro n i hi
    simp only [cbFr, show ¬ (n * 3 + i + 4 < 4) by omega, ↓reduceIte,
      show (n * 3 + i + 4 - 4) / 3 = n by omega, show (n * 3 + i + 4 - 4) % 3 = i by omega]
  have pc : ∀ i, i < 4 → cbPos C K v w τ i = C i := fun i hi => by simp only [cbPos, hi, ↓reduceIte]
  have fc : ∀ i, i < 4 → cbFr P τ i = 1 := fun i hi => by simp only [cbFr, hi, ↓reduceIte]
  have p4 : cbPos C K v w τ 4 = K 0 := by
    simp [cbPos]
  have hstep : ∀ t, CbStp u (cbPos C K v w τ t) (actId 3 hk t) (cbFr P τ t)
      (cbPos C K v w τ (t + 1)) := by
    intro t
    rcases Nat.lt_or_ge t 4 with ht | ht
    · interval_cases t
      · rw [pc 0 (by norm_num), pc 1 (by norm_num), fc 0 (by norm_num),
          show actId 3 hk 0 = 0 from rfl]
        exact h0
      · rw [pc 1 (by norm_num), pc 2 (by norm_num), fc 1 (by norm_num),
          show actId 3 hk 1 = 1 from rfl]
        exact h1
      · rw [pc 2 (by norm_num), pc 3 (by norm_num), fc 2 (by norm_num),
          show actId 3 hk 2 = 2 from rfl]
        exact h2
      · rw [pc 3 (by norm_num), p4, fc 3 (by norm_num), show actId 3 hk 3 = 0 from rfl]
        exact h3
    · obtain ⟨n, i, hi, rfl⟩ : ∃ n i, i < 3 ∧ t = n * 3 + i + 4 :=
        ⟨(t - 4) / 3, (t - 4) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · rw [pl n 0 (by norm_num), show n * 3 + 0 + 4 + 1 = n * 3 + 1 + 4 by omega,
          pl n 1 (by norm_num), fl n 0 (by norm_num),
          show actId 3 hk (n * 3 + 0 + 4) = 1 from
            Fin.ext (show (n * 3 + 0 + 4) % 3 = 1 by omega)]
        exact cb_step_iter u v w τ k0 n
      · rw [pl n 1 (by norm_num), show n * 3 + 1 + 4 + 1 = n * 3 + 2 + 4 by omega,
          pl n 2 (by norm_num), fl n 1 (by norm_num),
          show actId 3 hk (n * 3 + 1 + 4) = 2 from
            Fin.ext (show (n * 3 + 1 + 4) % 3 = 2 by omega)]
        exact cb_step_iter u v w τ k1 n
      · rw [pl n 2 (by norm_num), show n * 3 + 2 + 4 + 1 = (n + 1) * 3 + 0 + 4 by omega,
          pl (n + 1) 0 (by norm_num), Function.iterate_succ_apply, fl n 2 (by norm_num),
          show actId 3 hk (n * 3 + 2 + 4) = 0 from
            Fin.ext (show (n * 3 + 2 + 4) % 3 = 0 by omega)]
        exact cb_step_iter u v w τ k2 n
  have hne : ∀ t, cbPos C K v w τ t 1 ≠ cbPos C K v w τ t 2 := by
    intro t
    rcases Nat.lt_or_ge t 4 with ht | ht
    · rw [pc t ht]; exact hC t ht
    · obtain ⟨n, i, hi, rfl⟩ : ∃ n i, i < 3 ∧ t = n * 3 + i + 4 :=
        ⟨(t - 4) / 3, (t - 4) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
      rw [pl n i hi, cb_iter_apply, cb_iter_apply]
      exact fun he => hK i hi ((cb_aff_inj v w τ).iterate n he)
  intro hs
  exact not_gathers_of_forall (fun t hg => hne t (hg 1 2))
    (hs.2 (cbExec hd hk (C 0) u (cbPos C K v w τ) (fun t _ => cbFr P τ t) (pc 0 (by norm_num))
      hstep))

/-! ## The prefix: rounds 0 to 3 (`hC`, `hT`, `hQ`, `hR`) -/

/-- The configurations of rounds 0 to 3. -/
def cbC {d : ℕ} (y : Fin d → Bool) (a b f g h : Fin d) : ℕ → Fin 3 → Fin d → Bool
  | 0 => ![y, flipR y a, flipR y b]
  | 1 => ![flipR y f, flipR y a, flipR y b]
  | 2 => ![flipR y f, flipR (flipR y a) g, flipR y b]
  | _ => ![flipR y f, flipR (flipR y a) g, flipR (flipR y b) h]

theorem cb_prefix (u : HRule) {d : ℕ} (y : Fin d → Bool) (a b f g h : Fin d) (hab : a ≠ b)
    (hga : g ≠ a) (hha : h ≠ a)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = some h)
    (hR : u.move d (hview .none ![flipR y f, flipR (flipR y a) g, flipR (flipR y b) h] (flipR y f) 1) = some f) :
    CbStp u (cbC y a b f g h 0) 0 1 (cbC y a b f g h 1) ∧
    CbStp u (cbC y a b f g h 1) 1 1 (cbC y a b f g h 2) ∧
    CbStp u (cbC y a b f g h 2) 2 1 (cbC y a b f g h 3) ∧
    CbStp u (cbC y a b f g h 3) 0 1 ![y, flipR (flipR y a) g, flipR (flipR y b) h] ∧
    (∀ i, i < 4 → cbC y a b f g h i 1 ≠ cbC y a b f g h i 2) := by
  have V0 : u.move d (hview .none (cbC y a b f g h 0) y 1) = some f := by
    refine Eq.trans (congrArg (u.move d) ?_) hC
    apply cb_view_eq
    · intro r; fin_cases r
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    · intro r; fin_cases r
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
  have V1 : u.move d (hview .none (cbC y a b f g h 1) (flipR y a) 1) = some g := by
    refine Eq.trans (congrArg (u.move d) ?_) hT
    apply cb_view_eq
    · intro r; fin_cases r
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro r; fin_cases r
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
  have V2 : u.move d (hview .none (cbC y a b f g h 2) (flipR y b) 1) = some h := by
    refine Eq.trans (congrArg (u.move d) ?_) hQ
    apply cb_view_eq
    · intro r; fin_cases r
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro r; fin_cases r
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show _ = Function.update (cbC y a b f g h 0) 0
      (hdest y 1 (u.move d (hview .none (cbC y a b f g h 0) y 1)))
    rw [V0, cb_hdest, Equiv.Perm.one_apply]
    funext r; fin_cases r <;> rfl
  · show _ = Function.update (cbC y a b f g h 1) 1
      (hdest (flipR y a) 1 (u.move d (hview .none (cbC y a b f g h 1) (flipR y a) 1)))
    rw [V1, cb_hdest, Equiv.Perm.one_apply]
    funext r; fin_cases r <;> rfl
  · show _ = Function.update (cbC y a b f g h 2) 2
      (hdest (flipR y b) 1 (u.move d (hview .none (cbC y a b f g h 2) (flipR y b) 1)))
    rw [V2, cb_hdest, Equiv.Perm.one_apply]
    funext r; fin_cases r <;> rfl
  · show _ = Function.update (cbC y a b f g h 3) 0 (hdest (flipR y f) 1
      (u.move d (hview .none ![flipR y f, flipR (flipR y a) g, flipR (flipR y b) h] (flipR y f) 1)))
    rw [hR, cb_hdest, Equiv.Perm.one_apply]
    funext r; fin_cases r
    · exact (flipR_flipR y f).symm
    · rfl
    · rfl
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact cb_flip_ne y hab
    · exact cb_flip_ne y hab
    · exact cb_P_ne y hab hga
    · exact cb_PP_ne y hab hga hha

/-- The lasso configurations: `y, P, Q`; then `P` moves along `s1`; then `Q` moves along `s2`
(`P = flipR (flipR y a) g`, `Q = flipR (flipR y b) h`). -/
def cbK {d : ℕ} (y : Fin d → Bool) (a b g h s1 s2 : Fin d) : ℕ → Fin 3 → Fin d → Bool
  | 0 => ![y, flipR (flipR y a) g, flipR (flipR y b) h]
  | 1 => ![y, flipR (flipR (flipR y a) g) s1, flipR (flipR y b) h]
  | _ => ![y, flipR (flipR (flipR y a) g) s1, flipR (flipR (flipR y b) h) s2]

theorem cb_K_ne {d : ℕ} (y : Fin d → Bool) (a b g h s1 s2 : Fin d) (hab : a ≠ b) (hga : g ≠ a)
    (hha : h ≠ a) (hs1 : s1 ≠ a)
    (h2 : flipR (flipR (flipR y a) g) s1 ≠ flipR (flipR (flipR y b) h) s2) :
    ∀ i, i < 3 → cbK y a b g h s1 s2 i 1 ≠ cbK y a b g h s1 s2 i 2 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact cb_PP_ne y hab hga hha
  · show flipR (flipR (flipR y a) g) s1 ≠ flipR (flipR y b) h
    intro e
    have h1 := congrFun e a
    revert h1
    cases y a <;> simp [flipR, hab, hga.symm, hha.symm, hs1.symm]
  · exact h2

/-! ## Case `S` toward `Q`: a lasso up to `p ↦ flipR y b ⊕ ((y ⊕ p) ∘ σ⁻¹)`, `σ = (b h f)` -/

/-- The 3-cycle `b ↦ h ↦ f ↦ b`. -/
def cbSq {d : ℕ} (b f h : Fin d) : Equiv.Perm (Fin d) := Equiv.swap b f * Equiv.swap b h

theorem cbq_sym {d : ℕ} (y : Fin d → Bool) (a b g h s : Fin d) (hs : s = b ∨ s = h)
    (hab : a ≠ b) (hga : g ≠ a) (hgb : g ≠ b) (hha : h ≠ a) (hhb : h ≠ b) (hhg : h ≠ g) :
    cbTr (flipR (flipR y a) g) (Equiv.swap s b) y = cbTr (flipR (flipR y a) g) 1 y ∧
    cbTr (flipR (flipR y a) g) (Equiv.swap s b) (flipR (flipR y b) h) =
      cbTr (flipR (flipR y a) g) 1 (flipR (flipR y b) h) := by
  have := hab.symm; have := hga.symm; have := hgb.symm; have := hha.symm; have := hhb.symm
  have := hhg.symm
  rcases hs with hs | hs <;> refine ⟨?_, ?_⟩ <;>
  · simp only [cb_tr_msk y]
    funext j
    simp only [cb_msk_flip, cb_msk_self, Bool.false_xor, Equiv.swap_apply_def,
      Equiv.Perm.one_apply]
    by_cases ja : j = a <;> by_cases jb : j = b <;> by_cases jg : j = g <;> by_cases jh : j = h <;>
      simp_all

theorem cbq_k1 {d : ℕ} (y : Fin d → Bool) (a b f g h : Fin d) (hab : a ≠ b) (hfa : f ≠ a)
    (hfb : f ≠ b) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hha : h ≠ a) (hhb : h ≠ b)
    (hhf : h ≠ f) (hhg : h ≠ g) :
    cbTr (flipR (flipR y b) h) (cbSq b f h) y = cbTr (flipR y b) 1 (flipR y f) ∧
    cbTr (flipR (flipR y b) h) (cbSq b f h) (flipR (flipR (flipR y a) g) b) =
      cbTr (flipR y b) 1 (flipR (flipR y a) g) := by
  have := hab.symm; have := hga.symm; have := hgb.symm; have := hha.symm; have := hhb.symm
  have := hhg.symm; have := hfa.symm; have := hfb.symm; have := hgf.symm; have := hhf.symm
  refine ⟨?_, ?_⟩ <;>
  · simp only [cb_tr_msk y]
    funext j
    simp only [cbSq, cb_msk_flip, cb_msk_self, Bool.false_xor, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Equiv.Perm.one_apply]
    by_cases ja : j = a <;> by_cases jb : j = b <;> by_cases jf : j = f <;> by_cases jg : j = g <;>
      by_cases jh : j = h <;> simp_all

theorem cbq_k2 {d : ℕ} (y : Fin d → Bool) (a b f g h : Fin d) (hab : a ≠ b) (hfa : f ≠ a)
    (hfb : f ≠ b) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hha : h ≠ a) (hhb : h ≠ b)
    (hhf : h ≠ f) (hhg : h ≠ g) :
    cbTr y (cbSq b f h) (flipR (flipR (flipR y a) g) b) = cbTr (flipR y f) 1 (flipR (flipR y a) g) ∧
    cbTr y (cbSq b f h) (flipR (flipR (flipR y b) h) f) =
      cbTr (flipR y f) 1 (flipR (flipR y b) h) := by
  have := hab.symm; have := hga.symm; have := hgb.symm; have := hha.symm; have := hhb.symm
  have := hhg.symm; have := hfa.symm; have := hfb.symm; have := hgf.symm; have := hhf.symm
  refine ⟨?_, ?_⟩ <;>
  · simp only [cb_tr_msk y]
    funext j
    simp only [cbSq, cb_msk_flip, cb_msk_self, Bool.false_xor, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Equiv.Perm.one_apply]
    by_cases ja : j = a <;> by_cases jb : j = b <;> by_cases jf : j = f <;> by_cases jg : j = g <;>
      by_cases jh : j = h <;> simp_all

theorem cbq_aff {d : ℕ} (y : Fin d → Bool) (a b f g h : Fin d) (hab : a ≠ b) (hfa : f ≠ a)
    (hfb : f ≠ b) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hha : h ≠ a) (hhb : h ≠ b)
    (hhf : h ≠ f) (hhg : h ≠ g) :
    cbAff y (flipR y b) (cbSq b f h) y = flipR y b ∧
    cbAff y (flipR y b) (cbSq b f h) (flipR (flipR y a) g) = flipR (flipR (flipR y a) g) b ∧
    cbAff y (flipR y b) (cbSq b f h) (flipR (flipR y b) h) = flipR (flipR (flipR y b) h) f := by
  have := hab.symm; have := hga.symm; have := hgb.symm; have := hha.symm; have := hhb.symm
  have := hhg.symm; have := hfa.symm; have := hfb.symm; have := hgf.symm; have := hhf.symm
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext i
    simp only [cbAff, cbSq, cb_msk_flip, cb_msk_self, Bool.false_xor, Equiv.symm_apply_eq,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    simp only [flipR]
    cases y i <;> by_cases ia : i = a <;> by_cases ib : i = b <;> by_cases i_f : i = f <;>
      by_cases ig : i = g <;> by_cases ih : i = h <;> simp_all

/-! ## Case `S` out, `X` toward `P`: a lasso up to `p ↦ flipR y a ⊕ ((y ⊕ p) ∘ τ⁻¹)`, `τ = (a g f)` -/

/-- The 3-cycle `a ↦ g ↦ f ↦ a`. -/
def cbSo {d : ℕ} (a f g : Fin d) : Equiv.Perm (Fin d) := Equiv.swap a f * Equiv.swap a g

theorem cbo_sym4 {d : ℕ} (y : Fin d → Bool) (a b f g h s : Fin d) (hab : a ≠ b) (hfa : f ≠ a)
    (hfb : f ≠ b) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hha : h ≠ a) (hhb : h ≠ b)
    (hhf : h ≠ f) (hhg : h ≠ g) (hsa : s ≠ a) (hsb : s ≠ b) (hsg : s ≠ g) (hsh : s ≠ h) :
    cbTr (flipR (flipR y a) g) (Equiv.swap s f) y = cbTr (flipR (flipR y a) g) 1 y ∧
    cbTr (flipR (flipR y a) g) (Equiv.swap s f) (flipR (flipR y b) h) =
      cbTr (flipR (flipR y a) g) 1 (flipR (flipR y b) h) := by
  have := hab.symm; have := hga.symm; have := hgb.symm; have := hha.symm; have := hhb.symm
  have := hhg.symm; have := hfa.symm; have := hfb.symm; have := hgf.symm; have := hhf.symm
  have := hsa.symm; have := hsb.symm; have := hsg.symm; have := hsh.symm
  refine ⟨?_, ?_⟩ <;>
  · simp only [cb_tr_msk y]
    funext j
    simp only [cb_msk_flip, cb_msk_self, Bool.false_xor, Equiv.swap_apply_def,
      Equiv.Perm.one_apply]
    by_cases js : j = s <;> by_cases jf : j = f <;> by_cases ja : j = a <;> by_cases jb : j = b <;>
      by_cases jg : j = g <;> by_cases jh : j = h <;> simp_all

theorem cbo_sym5 {d : ℕ} (y : Fin d → Bool) (a b f g h x : Fin d) (hx : x = a ∨ x = g ∨ x = f)
    (hab : a ≠ b) (hfa : f ≠ a)
    (hfb : f ≠ b) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hha : h ≠ a) (hhb : h ≠ b)
    (hhf : h ≠ f) (hhg : h ≠ g) :
    cbTr (flipR (flipR y b) h) (Equiv.swap x a) y = cbTr (flipR (flipR y b) h) 1 y ∧
    cbTr (flipR (flipR y b) h) (Equiv.swap x a) (flipR (flipR (flipR y a) g) f) =
      cbTr (flipR (flipR y b) h) 1 (flipR (flipR (flipR y a) g) f) := by
  have := hab.symm; have := hga.symm; have := hgb.symm; have := hha.symm; have := hhb.symm
  have := hhg.symm; have := hfa.symm; have := hfb.symm; have := hgf.symm; have := hhf.symm
  rcases hx with hx | hx | hx <;> refine ⟨?_, ?_⟩ <;>
  · simp only [cb_tr_msk y]
    funext j
    simp only [cb_msk_flip, cb_msk_self, Bool.false_xor, Equiv.swap_apply_def,
      Equiv.Perm.one_apply]
    by_cases ja : j = a <;> by_cases jb : j = b <;> by_cases jf : j = f <;> by_cases jg : j = g <;>
      by_cases jh : j = h <;> simp_all

theorem cbo_k2 {d : ℕ} (y : Fin d → Bool) (a b f g h : Fin d) (hab : a ≠ b) (hfa : f ≠ a)
    (hfb : f ≠ b) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hha : h ≠ a) (hhb : h ≠ b)
    (hhf : h ≠ f) (hhg : h ≠ g) :
    cbTr y (cbSo a f g) (flipR (flipR (flipR y a) g) f) = cbTr (flipR y f) 1 (flipR (flipR y a) g) ∧
    cbTr y (cbSo a f g) (flipR (flipR (flipR y b) h) a) =
      cbTr (flipR y f) 1 (flipR (flipR y b) h) := by
  have := hab.symm; have := hga.symm; have := hgb.symm; have := hha.symm; have := hhb.symm
  have := hhg.symm; have := hfa.symm; have := hfb.symm; have := hgf.symm; have := hhf.symm
  refine ⟨?_, ?_⟩ <;>
  · simp only [cb_tr_msk y]
    funext j
    simp only [cbSo, cb_msk_flip, cb_msk_self, Bool.false_xor, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Equiv.Perm.one_apply]
    by_cases ja : j = a <;> by_cases jb : j = b <;> by_cases jf : j = f <;> by_cases jg : j = g <;>
      by_cases jh : j = h <;> simp_all

theorem cbo_aff {d : ℕ} (y : Fin d → Bool) (a b f g h : Fin d) (hab : a ≠ b) (hfa : f ≠ a)
    (hfb : f ≠ b) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hha : h ≠ a) (hhb : h ≠ b)
    (hhf : h ≠ f) (hhg : h ≠ g) :
    cbAff y (flipR y a) (cbSo a f g) y = flipR y a ∧
    cbAff y (flipR y a) (cbSo a f g) (flipR (flipR y a) g) = flipR (flipR (flipR y a) g) f ∧
    cbAff y (flipR y a) (cbSo a f g) (flipR (flipR y b) h) = flipR (flipR (flipR y b) h) a := by
  have := hab.symm; have := hga.symm; have := hgb.symm; have := hha.symm; have := hhb.symm
  have := hhg.symm; have := hfa.symm; have := hfb.symm; have := hgf.symm; have := hhf.symm
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext i
    simp only [cbAff, cbSo, cb_msk_flip, cb_msk_self, Bool.false_xor, Equiv.symm_apply_eq,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    simp only [flipR]
    cases y i <;> by_cases ia : i = a <;> by_cases ib : i = b <;> by_cases i_f : i = f <;>
      by_cases ig : i = g <;> by_cases ih : i = h <;> simp_all

/-- Case `R` centre; the robot at `flipR (flipR y a) g` moves along `b` or `h`, toward the robot at `flipR (flipR y b) h`. -/
theorem path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sQ (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (h : Fin d) (hha : h ≠ a) (hhb : h ≠ b) (hhf : h ≠ f) (hhg : h ≠ g) (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = some h)
    (hR : u.move d (hview .none ![flipR y f, flipR (flipR y a) g, flipR (flipR y b) h] (flipR y f) 1) = some f)
    (s : Fin d) (hs : s = b ∨ s = h) (hS : u.move d (hview .none ![y, flipR (flipR y a) g, flipR (flipR y b) h] (flipR (flipR y a) g) 1) = some s) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  obtain ⟨p0, p1, p2, p3, pne⟩ := cb_prefix u y a b f g h hab hga hha hC hT hQ hR
  obtain ⟨T0, T2⟩ := cbq_sym y a b g h s hs hab hga hgb hha hhb hhg
  obtain ⟨E0, E1⟩ := cbq_k1 y a b f g h hab hfa hfb hga hgb hgf hha hhb hhf hhg
  obtain ⟨F1, F2⟩ := cbq_k2 y a b f g h hab hfa hfb hga hgb hgf hha hhb hhf hhg
  obtain ⟨A0, A1, A2⟩ := cbq_aff y a b f g h hab hfa hfb hga hgb hgf hha hhb hhf hhg
  have hσh : cbSq b f h h = f := by
    rw [cbSq, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  have hσf : cbSq b f h f = b := by
    rw [cbSq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hfb (Ne.symm hhf),
      Equiv.swap_apply_right]
  have k0 : CbStp u (cbK y a b g h b f 0) 1 (Equiv.swap s b) (cbK y a b g h b f 1) := by
    have hv : hview .none (cbK y a b g h b f 0) (flipR (flipR y a) g) (Equiv.swap s b) =
        hview .none ![y, flipR (flipR y a) g, flipR (flipR y b) h] (flipR (flipR y a) g) 1 := by
      apply cb_view_eq
      · intro r; fin_cases r
        · exact ⟨0, T0⟩
        · exact ⟨1, cb_tr_self _ _ _ _⟩
        · exact ⟨2, T2⟩
      · intro r; fin_cases r
        · exact ⟨0, T0.symm⟩
        · exact ⟨1, cb_tr_self _ _ _ _⟩
        · exact ⟨2, T2.symm⟩
    show _ = Function.update (cbK y a b g h b f 0) 1 (hdest (flipR (flipR y a) g) (Equiv.swap s b)
      (u.move d (hview .none (cbK y a b g h b f 0) (flipR (flipR y a) g) (Equiv.swap s b))))
    rw [hv, hS, cb_hdest, Equiv.swap_apply_left]
    funext r; fin_cases r <;> rfl
  have k1 : CbStp u (cbK y a b g h b f 1) 2 (cbSq b f h) (cbK y a b g h b f 2) := by
    have hv : hview .none (cbK y a b g h b f 1) (flipR (flipR y b) h) (cbSq b f h) =
        hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1 := by
      apply cb_view_eq
      · intro r; fin_cases r
        · exact ⟨2, E0⟩
        · exact ⟨0, E1⟩
        · exact ⟨1, cb_tr_self _ _ _ _⟩
      · intro r; fin_cases r
        · exact ⟨1, E1.symm⟩
        · exact ⟨2, cb_tr_self _ _ _ _⟩
        · exact ⟨0, E0.symm⟩
    show _ = Function.update (cbK y a b g h b f 1) 2 (hdest (flipR (flipR y b) h) (cbSq b f h)
      (u.move d (hview .none (cbK y a b g h b f 1) (flipR (flipR y b) h) (cbSq b f h))))
    rw [hv, hQ, cb_hdest, hσh]
    funext r; fin_cases r <;> rfl
  have k2 : CbStp u (cbK y a b g h b f 2) 0 (cbSq b f h)
      (cbAc y (flipR y b) (cbSq b f h) (cbK y a b g h b f 0)) := by
    have hv : hview .none (cbK y a b g h b f 2) y (cbSq b f h) =
        hview .none ![flipR y f, flipR (flipR y a) g, flipR (flipR y b) h] (flipR y f) 1 := by
      apply cb_view_eq
      · intro r; fin_cases r
        · exact ⟨0, cb_tr_self _ _ _ _⟩
        · exact ⟨1, F1⟩
        · exact ⟨2, F2⟩
      · intro r; fin_cases r
        · exact ⟨0, cb_tr_self _ _ _ _⟩
        · exact ⟨1, F1.symm⟩
        · exact ⟨2, F2.symm⟩
    show _ = Function.update (cbK y a b g h b f 2) 0 (hdest y (cbSq b f h)
      (u.move d (hview .none (cbK y a b g h b f 2) y (cbSq b f h))))
    rw [hv, hR, cb_hdest, hσf]
    funext r; fin_cases r
    · exact A0
    · exact A1
    · exact A2
  have h2 : flipR (flipR (flipR y a) g) b ≠ flipR (flipR (flipR y b) h) f := by
    intro hq
    have h1 := congrFun hq a
    revert h1
    cases y a <;> simp [flipR, hab, hga.symm, hha.symm, hfa.symm]
  refine ⟨3, by norm_num, cbC y a b f g h 0, ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j; fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · exact cb_lasso u hd _ (cbC y a b f g h) (cbK y a b g h b f)
      (fun i => if i = 0 then Equiv.swap s b else cbSq b f h) y (flipR y b) (cbSq b f h)
      p0 p1 p2 p3 k0 k1 k2 pne (cb_K_ne y a b g h b f hab hga hha hab.symm h2)

/-- Case `R` centre, `S` out (the frame takes it along `f`), and the robot at `flipR (flipR y b) h` (frame `1`) moves toward `flipR (flipR (flipR y a) g) f`, along `a`, `g` or `f`. -/
theorem path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xFar (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (h : Fin d) (hha : h ≠ a) (hhb : h ≠ b) (hhf : h ≠ f) (hhg : h ≠ g) (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = some h)
    (hR : u.move d (hview .none ![flipR y f, flipR (flipR y a) g, flipR (flipR y b) h] (flipR y f) 1) = some f)
    (s : Fin d) (hsa : s ≠ a) (hsb : s ≠ b) (hsg : s ≠ g) (hsh : s ≠ h) (hS : u.move d (hview .none ![y, flipR (flipR y a) g, flipR (flipR y b) h] (flipR (flipR y a) g) 1) = some s)
    (x : Fin d) (hx : x = a ∨ x = g ∨ x = f)
    (hX : u.move d (hview .none ![y, flipR (flipR (flipR y a) g) f, flipR (flipR y b) h] (flipR (flipR y b) h) 1) = some x) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  obtain ⟨p0, p1, p2, p3, pne⟩ := cb_prefix u y a b f g h hab hga hha hC hT hQ hR
  obtain ⟨T0, T2⟩ := cbo_sym4 y a b f g h s hab hfa hfb hga hgb hgf hha hhb hhf hhg hsa hsb hsg hsh
  obtain ⟨E0, E1⟩ := cbo_sym5 y a b f g h x hx hab hfa hfb hga hgb hgf hha hhb hhf hhg
  obtain ⟨F1, F2⟩ := cbo_k2 y a b f g h hab hfa hfb hga hgb hgf hha hhb hhf hhg
  obtain ⟨A0, A1, A2⟩ := cbo_aff y a b f g h hab hfa hfb hga hgb hgf hha hhb hhf hhg
  have hτf : cbSo a f g f = a := by
    rw [cbSo, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hfa (Ne.symm hgf),
      Equiv.swap_apply_right]
  have k0 : CbStp u (cbK y a b g h f a 0) 1 (Equiv.swap s f) (cbK y a b g h f a 1) := by
    have hv : hview .none (cbK y a b g h f a 0) (flipR (flipR y a) g) (Equiv.swap s f) =
        hview .none ![y, flipR (flipR y a) g, flipR (flipR y b) h] (flipR (flipR y a) g) 1 := by
      apply cb_view_eq
      · intro r; fin_cases r
        · exact ⟨0, T0⟩
        · exact ⟨1, cb_tr_self _ _ _ _⟩
        · exact ⟨2, T2⟩
      · intro r; fin_cases r
        · exact ⟨0, T0.symm⟩
        · exact ⟨1, cb_tr_self _ _ _ _⟩
        · exact ⟨2, T2.symm⟩
    show _ = Function.update (cbK y a b g h f a 0) 1 (hdest (flipR (flipR y a) g) (Equiv.swap s f)
      (u.move d (hview .none (cbK y a b g h f a 0) (flipR (flipR y a) g) (Equiv.swap s f))))
    rw [hv, hS, cb_hdest, Equiv.swap_apply_left]
    funext r; fin_cases r <;> rfl
  have k1 : CbStp u (cbK y a b g h f a 1) 2 (Equiv.swap x a) (cbK y a b g h f a 2) := by
    have hv : hview .none (cbK y a b g h f a 1) (flipR (flipR y b) h) (Equiv.swap x a) =
        hview .none ![y, flipR (flipR (flipR y a) g) f, flipR (flipR y b) h]
          (flipR (flipR y b) h) 1 := by
      apply cb_view_eq
      · intro r; fin_cases r
        · exact ⟨0, E0⟩
        · exact ⟨1, E1⟩
        · exact ⟨2, cb_tr_self _ _ _ _⟩
      · intro r; fin_cases r
        · exact ⟨0, E0.symm⟩
        · exact ⟨1, E1.symm⟩
        · exact ⟨2, cb_tr_self _ _ _ _⟩
    show _ = Function.update (cbK y a b g h f a 1) 2 (hdest (flipR (flipR y b) h) (Equiv.swap x a)
      (u.move d (hview .none (cbK y a b g h f a 1) (flipR (flipR y b) h) (Equiv.swap x a))))
    rw [hv, hX, cb_hdest, Equiv.swap_apply_left]
    funext r; fin_cases r <;> rfl
  have k2 : CbStp u (cbK y a b g h f a 2) 0 (cbSo a f g)
      (cbAc y (flipR y a) (cbSo a f g) (cbK y a b g h f a 0)) := by
    have hv : hview .none (cbK y a b g h f a 2) y (cbSo a f g) =
        hview .none ![flipR y f, flipR (flipR y a) g, flipR (flipR y b) h] (flipR y f) 1 := by
      apply cb_view_eq
      · intro r; fin_cases r
        · exact ⟨0, cb_tr_self _ _ _ _⟩
        · exact ⟨1, F1⟩
        · exact ⟨2, F2⟩
      · intro r; fin_cases r
        · exact ⟨0, cb_tr_self _ _ _ _⟩
        · exact ⟨1, F1.symm⟩
        · exact ⟨2, F2.symm⟩
    show _ = Function.update (cbK y a b g h f a 2) 0 (hdest y (cbSo a f g)
      (u.move d (hview .none (cbK y a b g h f a 2) y (cbSo a f g))))
    rw [hv, hR, cb_hdest, hτf]
    funext r; fin_cases r
    · exact A0
    · exact A1
    · exact A2
  have h2 : flipR (flipR (flipR y a) g) f ≠ flipR (flipR (flipR y b) h) a := by
    intro hq
    have h1 := congrFun hq g
    revert h1
    cases y g <;> simp [flipR, hga, hgb, hgf, hhg.symm]
  refine ⟨3, by norm_num, cbC y a b f g h 0, ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j; fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · exact cb_lasso u hd _ (cbC y a b f g h) (cbK y a b g h f a)
      (fun i => if i = 0 then Equiv.swap s f else if i = 1 then Equiv.swap x a else cbSo a f g)
      y (flipR y a) (cbSo a f g) p0 p1 p2 p3 k0 k1 k2 pne (cb_K_ne y a b g h f a hab hga hha hfa h2)

/-- Case `R` centre; the robot at `flipR (flipR y a) g` moves along a coordinate other than `a, b, g, h` (possibly `f`). -/
theorem path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (h : Fin d) (hha : h ≠ a) (hhb : h ≠ b) (hhf : h ≠ f) (hhg : h ≠ g) (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = some h)
    (hR : u.move d (hview .none ![flipR y f, flipR (flipR y a) g, flipR (flipR y b) h] (flipR y f) 1) = some f)
    (s : Fin d) (hsa : s ≠ a) (hsb : s ≠ b) (hsg : s ≠ g) (hsh : s ≠ h) (hS : u.move d (hview .none ![y, flipR (flipR y a) g, flipR (flipR y b) h] (flipR (flipR y a) g) 1) = some s) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  cases hX : u.move d (hview .none ![y, flipR (flipR (flipR y a) g) f, flipR (flipR y b) h] (flipR (flipR y b) h) 1) with
  | none =>
    exact MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQOutRCentreBX.path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xStay
      u hd hd4 y a b e hab hea heb hA hE f hfa hfb hC g hga hgb hgf hT h hha hhb hhf hhg hQ hR s hsa hsb hsg hsh hS hX
  | some x =>
    by_cases hx : x = a ∨ x = g ∨ x = f
    · exact path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xFar
        u hd hd4 y a b e hab hea heb hA hE f hfa hfb hC g hga hgb hgf hT h hha hhb hhf hhg hQ hR s hsa hsb hsg hsh hS x hx hX
    by_cases hx2 : x = b ∨ x = h
    · exact MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQOutRCentreBX.path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xBack
        u hd hd4 y a b e hab hea heb hA hE f hfa hfb hC g hga hgb hgf hT h hha hhb hhf hhg hQ hR s hsa hsb hsg hsh hS x hx2 hX
    simp only [not_or] at hx hx2
    exact MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQOutRCentreBX.path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xOut
      u hd hd4 y a b e hab hea heb hA hE f hfa hfb hC g hga hgb hgf hT h hha hhb hhf hhg hQ hR s hsa hsb hsg hsh hS x hx.1 hx2.1 hx.2.2 hx.2.1 hx2.2 hX

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQOutRCentreB
