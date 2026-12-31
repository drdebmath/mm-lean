module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CjExtNonempty
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFgRadialAlphaseq
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FaComm
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FinishSamesectorIff
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFbCwLtIff
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsSeqSurj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FbInterval
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FbSectorTrans
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FinishOrderTransport
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ReadyFinishedWaitingCommon

@[expose] public section

/-!
# Uniform circle formation in ASYNC: shared helper lemmas of the Move to Finish Line argument

Cleanup #6424. The finish-line proofs of Lemma 5.3.10 (`AsyncCirclePhaseFinishSafe`,
`AsyncCirclePhaseFinishHome`, `AsyncCirclePhaseReadyFinish`, `AsyncCirclePhaseReadyRadial`) repeated
the same `fr_*`, `fh_*`, `fa_*`, `fb_*` declarations word for word (as `private` copies, or under a
file-suffixed name). They are collected here. No theorem of the paper is stated in this file.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.10 (helpers only) | `fr_*`, `fh_*`, `fg_*`, `finGoal`, `FinHome`, `PendIn`, `FinishRunInvariant`, `fhPhi` | PROVED (shared helpers, no new statement) |

The `fg_*` declarations are the counterparts of the declarations of `AsyncCircleFinishAngles`,
`AsyncCircleFinishTransport` and `AsyncCircleCautiousEntry` that `AsyncCirclePhaseReadyFinish` and
`AsyncCirclePhaseReadyRadial` use without importing those modules (closure budget); where a shared
proof exists (e.g. `fg_fb_seq_surj` via `dup_fs_seq_surj`) this file applies it.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The facts of the frozen start that the Move to Finish Line argument uses (the #993 proof
used only these components of `LinkAt`); the projections match those of `LinkAt`. -/
def RfStart {n : ℕ} {tg : View .none → P} (_W : WalkerRule)
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) : Prop :=
  FrozenAt r t ∧ (cfgAt r t).card = n ∧ IsValid (cfgAt r t) ∧ True ∧ IsReady (cfgAt r t) ∧ True

/-- Moving every point along its own ray from the common centre keeps the clockwise angle
sequences. -/
theorem fg_radial_alphaSeq {I S : Finset P} {f : P → P} (hc : center S = center I)
    (_hCI : ¬ IsCoRadial I) (hCS : ¬ IsCoRadial S) (h2 : 2 ≤ I.card)
    (himg : I.image f = S) (hinj : Set.InjOn f (I : Set P))
    (hray : ∀ x ∈ I, ∃ t : ℝ, 0 < t ∧ f x - center I = t • (x - center I)) :
    ∀ x ∈ I, alphaSeq S (f x) = alphaSeq I x := dup_fg_radial_alphaSeq hc _hCI hCS h2 himg hinj hray

/-- Radial images with the same centre have the same angle sequences `μ`. -/
theorem fg_ce_mu_eq {S B : Finset P} {h : P → P} (hbij : Set.BijOn h (S : Set P) (B : Set P))
    (hc : center B = center S) (hCS : ¬ IsCoRadial S) (hCB : ¬ IsCoRadial B) (h2 : 2 ≤ S.card)
    (hray : ∀ x ∈ S, ∃ t : ℝ, 0 < t ∧ h x - center S = t • (x - center S)) :
    ∀ x ∈ S, mu B (h x) = mu S x :=
  rfw_mu_eq hbij hc hCS hCB h2 hray

/-- A Valid Ready set with no point strictly inside SED/3 and every internal point on its finish
line is Waiting. -/
theorem fg_ready_finished_waiting {n : ℕ} {W : WalkerRule} {Fs : FinishRule} (hR : RulesOk W Fs n)
    {S : Finset P} (hcard : S.card = n) (hV : IsValid S) (hRd : IsReady S)
    (hno : ∀ x ∈ S, ¬ InInt3 S x) (hfin : ∀ x ∈ intPts S, OnFinishLine Fs S x) :
    IsWaiting S :=
  rfw_ready_finished_waiting hR hcard hV hRd hno hfin

/-- The vector from `c` to `p` as a complex number (the argument of `argAt c p`). -/
noncomputable def fg_fa_z (c p : P) : ℂ := ⟨(p - c).ofLp 0, (p - c).ofLp 1⟩

/-- The vector from `c` to itself is zero: `fa_z c c = 0`. -/
theorem fg_fa_z_self (c : P) : fg_fa_z c c = 0 := by
  apply Complex.ext <;> simp [fg_fa_z]

/-- `fa_z c` sends an affine combination to the corresponding complex combination: if
`p + q = 1`, then `fa_z c (p • x + q • d) = (p : ℂ) * fa_z c x + (q : ℂ) * fa_z c d`.
The hypothesis `hpq` is what makes `p • x + q • d` an affine (rather than general linear)
combination, so the `c`-terms cancel. -/
theorem fg_fa_z_comb (c x d : P) {p q : ℝ} (hpq : p + q = 1) :
    fg_fa_z c (p • x + q • d) = (p : ℂ) * fg_fa_z c x + (q : ℂ) * fg_fa_z c d := by
  apply Complex.ext
  · simp [fg_fa_z]
    linear_combination (c.ofLp 0) * hpq
  · simp [fg_fa_z]
    linear_combination (c.ofLp 1) * hpq

/-- `SameSector c E x y` is symmetric in `x` and `y`: `SameSector c E x y ↔ SameSector c E y x`.
This is the symmetry of the two disjuncts in the definition of `SameSector`. -/
theorem fg_fa_comm {c : P} {E : Finset P} {x y : P} :
    SameSector c E x y ↔ SameSector c E y x :=
  sameSector_comm

/-- Anchored characterisation of `SameSector c E x y` when the anchored angles are ordered.
Given `he : e ∈ E` and `hab : cw c e x ≤ cw c e y`, `SameSector c E x y` holds if and only if
no `z ∈ E` has `cw c e z` in the closed interval `Set.Icc (cw c e x) (cw c e y)`: the
anchored angles of the points of `E` avoid the interval between those of `x` and `y`. -/
theorem fg_fa_iff_le {c e : P} {E : Finset P} (he : e ∈ E) {x y : P}
    (hab : cw c e x ≤ cw c e y) :
    SameSector c E x y ↔ ∀ z ∈ E, cw c e z ∉ Set.Icc (cw c e x) (cw c e y) := by
  exact fsi_iff_le he hab

/-- If `fa_z c y` is a nonzero complex multiple `fa_z c x * Q` of `fa_z c x` (with
`hx : x ≠ c`, so `fa_z c x ≠ 0`, and `hQ : Q ≠ 0`), then the clockwise angle from `x` to `y`
around `c` is the normalisation of `-Complex.arg Q` to `[0, 2π)`, i.e.
`cw c x y = toIcoMod Real.two_pi_pos 0 (-Complex.arg Q)`. -/
theorem fg_fa_cw_of_mul {c x y : P} {Q : ℂ} (hx : x ≠ c) (hQ : Q ≠ 0)
    (h : fg_fa_z c y = fg_fa_z c x * Q) :
    cw c x y = toIcoMod Real.two_pi_pos 0 (-Complex.arg Q) :=
  fot_cw_of_mul hx hQ h

/-- The core step, with the sector read clockwise from `x` to `d`. -/
theorem fg_fa_core {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    {e x d : P} (he : e ∈ extPts S) (hx : x ≠ center S) (hd : d ≠ center S)
    (h1 : ∀ z ∈ extPts S, cw (center S) x d < cw (center S) x z) :
    cw (center S) e x ≤ cw (center S) e d ∧
    (∀ y ∈ segment ℝ x d, y ≠ center S ∧
        cw (center S) e y ∈ Set.Icc (cw (center S) e x) (cw (center S) e d)) ∧
    Set.Icc (cw (center S) e x) (cw (center S) e d) ⊆ (cw (center S) e) '' segment ℝ x d :=
  fot_fa_core hS hr he hx hd h1

/-- Unordered anchored characterisation of `SameSector c E x y`. Given `he : e ∈ E`,
`SameSector c E x y` holds if and only if no `z ∈ E` has `cw c e z` in the closed interval
between `cw c e x` and `cw c e y`, namely
`Set.Icc (min (cw c e x) (cw c e y)) (max (cw c e x) (cw c e y))`. The `min`/`max` form
needs no ordering hypothesis on the two anchored angles. -/
theorem fg_finish_sameSector_iff {c e : P} {E : Finset P} (he : e ∈ E) (x y : P) :
    SameSector c E x y ↔ ∀ z ∈ E,
      cw c e z ∉ Set.Icc (min (cw c e x) (cw c e y)) (max (cw c e x) (cw c e y)) := by
  exact fsi_sameSector_iff he x y

/-- Points on the segment between two points in the same sector stay in that sector, and
their anchored angles fill the interval between the endpoints. Given `hS : S.Nonempty`,
`hr : 0 < radius S`, `he : e ∈ extPts S`, `hx : x ≠ center S`, `hd : d ≠ center S` and
`hsector : SameSector (center S) (extPts S) x d`, every `y ∈ segment ℝ x d` satisfies
`y ≠ center S` and `SameSector (center S) (extPts S) x y`, and the image of
`segment ℝ x d` under `cw (center S) e` is exactly the closed interval
`Set.Icc (min (cw (center S) e x) (cw (center S) e d)) (max (cw (center S) e x) (cw (center S) e d))`. -/
theorem fg_finish_sector_segment {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    {e x d : P} (he : e ∈ extPts S) (hx : x ≠ center S) (hd : d ≠ center S)
    (hsector : SameSector (center S) (extPts S) x d) :
    (∀ y ∈ segment ℝ x d, y ≠ center S ∧ SameSector (center S) (extPts S) x y) ∧
      (cw (center S) e) '' (segment ℝ x d) =
        Set.Icc (min (cw (center S) e x) (cw (center S) e d))
          (max (cw (center S) e x) (cw (center S) e d)) :=
  fot_finish_sector_segment hS hr he hx hd hsector

/-- A real number between `b` and `d` lies between `a` and `b` or between `a` and `d`
(closed intervals in either order): if `z ∈ Set.Icc (min b d) (max b d)`, then
`z ∈ Set.Icc (min a b) (max a b)` or `z ∈ Set.Icc (min a d) (max a d)`. No hypothesis
orders `a`, `b` and `d`. -/
theorem fg_fb_interval {a b d z : ℝ} (h : z ∈ Set.Icc (min b d) (max b d)) :
    z ∈ Set.Icc (min a b) (max a b) ∨ z ∈ Set.Icc (min a d) (max a d) := by
  exact ucf_fb_interval h

/-- `SameSector c E` is transitive from a common first point: given `he : e ∈ E`,
`hxy : SameSector c E x y` and `hxz : SameSector c E x z`, it follows that
`SameSector c E y z`. -/
theorem fg_fb_sector_trans {c e : P} {E : Finset P} (he : e ∈ E) {x y z : P}
    (hxy : SameSector c E x y) (hxz : SameSector c E x z) : SameSector c E y z :=
  ucf_fb_sector_trans he hxy hxz

/-- Two points on the same ray from `c` have the same anchored angle. Given
`h : SameRay ℝ (a - c) (b - c)` (the vectors from `c` are positive real multiples of each
other) and `ha : a ≠ c`, `hb : b ≠ c`, the anchored angles agree: `cw c e a = cw c e b`.
The anchor `e` is arbitrary; only the ray matters. -/
theorem fg_fb_cw_eq_of_sameRay {c e a b : P} (h : SameRay ℝ (a - c) (b - c)) (ha : a ≠ c)
    (hb : b ≠ c) : cw c e a = cw c e b :=
  fot_cw_eq_of_sameRay h ha hb

/-- The clockwise order seen from `y`, read on the angles anchored at `e`. -/
theorem fg_fb_cw_lt_iff {c e y z w : P} :
    cw c y z < cw c y w ↔
      (¬ cw c e z < cw c e y ∧ ¬ cw c e w < cw c e y ∧ cw c e z < cw c e w) ∨
      (cw c e z < cw c e y ∧ cw c e w < cw c e y ∧ cw c e z < cw c e w) ∨
      (¬ cw c e z < cw c e y ∧ cw c e w < cw c e y) := dup_fb_cw_lt_iff (e := e) (y := y) (z := z) (w := w)

/-- A map commuting with the clockwise successor on `A` commutes with whole clockwise
sequences. Given `he : e ∈ A` and `hh : ∀ x ∈ A, h (cwNext A x) = cwNext B (h x)`, for every
`i : ℕ`, `h (cwSeq A e i) = cwSeq B (h e) i`. -/
theorem fg_fb_seq_map {A B : Finset P} {h : P → P} {e : P} (he : e ∈ A)
    (hh : ∀ x ∈ A, h (cwNext A x) = cwNext B (h x)) (i : ℕ) :
    h (cwSeq A e i) = cwSeq B (h e) i :=
  fot_seq_map he hh i

/-- For a non-co-radial set, the clockwise sequence from any starting point enumerates the
set: given `hC : ¬ IsCoRadial A` and `he : e ∈ A`, every `x ∈ A` occurs as `cwSeq A e i`
for some `i`. -/
theorem fg_fb_seq_surj {A : Finset P} (hC : ¬ IsCoRadial A) {e : P} (he : e ∈ A) :
    ∀ x ∈ A, ∃ i, cwSeq A e i = x := dup_fs_seq_surj hC he

/-- Two order isomorphisms onto `B` that agree at one point agree everywhere. -/
theorem fg_fb_corr_eq {A A' B : Finset P} (hC : ¬ IsCoRadial A) {e : P} (he : e ∈ A)
    {g h k : P → P} (hh : IsOrderIso A B h) (hg : IsOrderIso A A' g) (hk : IsOrderIso A' B k)
    (hhe : h e = k (g e)) : ∀ x ∈ A, h x = k (g x) :=
  fot_corr_eq hC he hh hg hk hhe

/-- A main sector cannot cross the boundary line of a closed half-plane through the centre that
contains `E(S)` (the argument of `std_relocation_valid`). -/
theorem fg_fb_side {S : Finset P} (hSn : S.Nonempty) (hr : 0 < radius S) {w : P} (hw0 : w ≠ 0)
    (hE : ∀ e ∈ extPts S, cross w (e - center S) ≤ 0) {x y : P} (hxc : x ≠ center S)
    (hyc : y ≠ center S) (hx : 0 < cross w (x - center S)) (hy : cross w (y - center S) ≤ 0)
    (hsec : SameSector (center S) (extPts S) x y) : False := dup_fb_side hSn hr hw0 hE hxc hyc hx hy hsec

/-- Transport of a Valid and Ready configuration along `g`. Given `hR : RulesOk W Fs n`, `hcard : S.card = n`, `hvalid : IsValid S` and `hready : IsReady S`, with `he : e ∈ extPts S`, `hg : Set.BijOn g (S : Set P) (T : Set P)`, `hext` fixing every point of `extPts S`, `hint` sending each internal point to a point different from `center S`, in `InSED3 S` and in the same sector as the original point (with respect to `center S` and `extPts S`), and `horder` preserving strict clockwise order around `center S` relative to the reference point `e`, the image `T` has the same centre, radius and external points as `S`, is again Valid and Ready, and `g` sends each internal point of `S` to an internal point of `T` with `Fs T (g x) = Fs S x`. -/
theorem fg_finish_order_transport {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    (hR : RulesOk W Fs n) {S T : Finset P} (hcard : S.card = n)
    (hvalid : IsValid S) (hready : IsReady S) {e : P} (he : e ∈ extPts S)
    {g : P → P} (hg : Set.BijOn g (S : Set P) (T : Set P))
    (hext : ∀ x ∈ extPts S, g x = x)
    (hint : ∀ x ∈ intPts S, g x ≠ center S ∧ InSED3 S (g x) ∧
      SameSector (center S) (extPts S) x (g x))
    (horder : ∀ x ∈ S, ∀ y ∈ S,
      cw (center S) e x < cw (center S) e y ↔ cw (center S) e (g x) < cw (center S) e (g y)) :
    center T = center S ∧ radius T = radius S ∧ extPts T = extPts S ∧
      IsValid T ∧ IsReady T ∧ ∀ x ∈ intPts S, g x ∈ intPts T ∧ Fs T (g x) = Fs S x :=
  fot_finish_order_transport hR hcard hvalid hready he hg hext hint horder

/-- The finish target `F'(F(x))` on `SEC/3` of robot `i`, read in the configuration of time `t`. -/
noncomputable def finGoal {n : ℕ} {tg : View .none → P} (Fs : FinishRule)
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) (i : Fin n) : P :=
  antiFoot (cfgAt r t) (Fs (cfgAt r t) (r.posAt t i))

/-- After `s` events every internal robot of the time `t` stands at its finish target. -/
noncomputable def FinHome {n : ℕ} {tg : View .none → P} (Fs : FinishRule)
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t s : ℕ) : Prop :=
  ∀ i, r.posAt t i ∈ intPts (cfgAt r t) → r.posAt s i = finGoal Fs r t i

/-- After `s` events the end of the pending *Move* of robot `i` lies in `A` (no condition on a
waiting robot; the same reading of the phases as `FrozenAt`). -/
noncomputable def PendIn {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (s : ℕ) (i : Fin n) (A : Set P) : Prop :=
  match (r.state s).phase i with
    | .idle => True
    | .looked a cf =>
        (PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state s).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2 ∈ A
    | .moving y => y ∈ A

/-- The states of the event runs of `localAlgo n tg`. -/
noncomputable abbrev FinishRunEventState (n : ℕ) (tg : View .none → P) :=
  MobilityMatters.Assemble.PlaneEvents.EState (PlaneAlgo.system axes_async (localAlgo n tg))
    (planeState axes_async.memory)

/-- The end of the pending trajectory of robot `i` in a state: its position if it waits, the end
of the *Move* computed from its snapshot if it holds one, its target if it moves. -/
noncomputable def fr_pending {n : ℕ} {tg : View .none → P} (s : FinishRunEventState n tg) (i : Fin n) : P :=
  match s.phase i with
  | .idle => (s.conf i).1.1
  | .looked a cf =>
      (PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
        ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute (s.conf i).2
          ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2
  | .moving y => y

/-- The pending trajectory of robot `i` after `t` events. -/
noncomputable def fr_path {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) (i : Fin n) : Set P :=
  segment ℝ (r.posAt t i) (fr_pending (r.state t) i)

/-- **The destination of a *Look*** (model fact): a waiting robot that looks keeps its position,
and the end of the *Move* it will make lies on the segment from its position to a destination
that Algorithm UCF gives it in the current configuration (non-rigid moves stop early). -/
theorem fr_look {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (t : ℕ) (i : Fin n)
    (hi : (r.state t).phase i = .idle) (hev : r.ev t = .look i) :
    r.posAt (t + 1) i = r.posAt t i ∧
      ∃ D ∈ genDest W Fs Cr (cfgAt r t) (r.posAt t i),
        fr_pending (r.state (t + 1)) i ∈ segment ℝ (r.posAt t i) D := by
  have hs : r.state (t + 1) = ⟨(r.state t).conf, Function.update (r.state t).phase i
      (MobilityMatters.Assemble.PlaneEvents.Phase.looked (r.adv t) (r.state t).seen)⟩ := by
    show (r.state t).run _ _ (r.adv t) (r.ev t) = _
    rw [hev]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hi]
  have hp : ∀ v, Function.update (r.state t).phase i v i = v := fun v => Function.update_self _ _ _
  refine ⟨by simp only [PlaneEventRun.posAt, MobilityMatters.Assemble.PlaneEvents.ERun.pos, hs]; rfl, ?_⟩
  set F := (r.adv t).frames i
  refine ⟨F.toGlobal (target ⟨F.toLocal (r.posAt t i), (cfgAt r t).image F.toLocal⟩), ?_, ?_⟩
  · exact hT F _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · rw [hs]
    simp only [fr_pending, hp]
    have := stopPoint_mem_segment (r.posAt t i) (F.toGlobal (target ⟨F.toLocal (r.posAt t i),
      (cfgAt r t).image F.toLocal⟩)) ((r.adv t).travel i) 1
    have e : ∀ {a b : P} {A : Set P}, a = b → b ∈ A → a ∈ A := fun h hb => h ▸ hb
    refine e ?_ this
    show stopPoint _ (((r.adv t).frames i).toGlobal (target ⟨_, (visiblePositions .unlimited
      ((r.adv t).frames i) (fun j => ((r.state t).seen j).1) i).toFinset⟩)) _ _ = _
    erw [ucf_visible_all]
    rfl

/-- Except at a successful Look, an event shrinks a path and keeps its endpoint. -/
theorem fr_advance {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) (k : Fin n)
    (hk : ¬ (r.ev t = .look k ∧ (r.state t).phase k = .idle)) :
    fr_path r (t + 1) k ⊆ fr_path r t k ∧ fr_pending (r.state (t + 1)) k = fr_pending (r.state t) k := by
  let s := r.state t
  let dest (z : FinishRunEventState n tg) := fr_pending z k
  let path (z : FinishRunEventState n tg) := segment (E := P) ℝ (z.conf k).1.1 (dest z)
  let step := s.run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
    (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
    (r.adv t) (r.ev t)
  change path step ⊆ path s ∧ dest step = dest s
  have conf_self (v : _) : Function.update s.conf k v k = v := Function.update_self _ _ _
  have conf_other (i : Fin n) (hki : k ≠ i) (v : _) :
      Function.update s.conf i v k = s.conf k := Function.update_of_ne hki _ _
  have refl : path s ⊆ path s ∧ dest s = dest s := ⟨subset_rfl, rfl⟩
  dsimp only [step]
  cases hev : r.ev t with
  | idle => exact refl
  | look i =>
    by_cases hki : k = i
    · subst i
      cases hphase : s.phase k with
      | idle => exact (hk ⟨hev, hphase⟩).elim
      | looked a cf => simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hphase]; exact ⟨subset_rfl, trivial⟩
      | moving y => simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hphase]; exact ⟨subset_rfl, trivial⟩
    · simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split <;> simp [path, dest, fr_pending, Function.update_of_ne hki]
  | compute i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i a cf ha
      by_cases hki : k = i
      · subst i
        simp [path, dest, fr_pending, ha, conf_self]
        rfl
      · simp [path, dest, fr_pending, conf_other i hki, Function.update_of_ne hki]
    · exact refl
  | progress i q =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hm
      split
      · rename_i hq
        by_cases hki : k = i
        · subst i
          change (q : P) ∈ segment (E := P) ℝ (s.conf k).1.1 y at hq
          refine ⟨?_, by simp [dest, fr_pending, hm]; rfl⟩
          simpa only [path, dest, fr_pending, hm, conf_self] using
            (convex_segment _ _).segment_subset hq (right_mem_segment (E := P) ℝ (s.conf k).1.1 y)
        · simp [path, dest, fr_pending, conf_other i hki]
      · exact refl
    · exact refl
  | arrive i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hm
      by_cases hki : k = i
      · subst i
        have hy := right_mem_segment (E := P) ℝ (s.conf k).1.1 y
        refine ⟨?_, by simp [dest, fr_pending, hm, conf_self]; rfl⟩
        simpa only [path, dest, fr_pending, hm, conf_self, Function.update_self] using
          (convex_segment _ _).segment_subset hy hy
      · simp [path, dest, fr_pending, conf_other i hki, Function.update_of_ne hki]
    · exact refl

/-- The current position of robot `i` after `s` events lies in its pending path `fr_path r s i`, since `fr_path` is the segment from that position to `fr_pending (r.state s) i`. -/
lemma fr_pos_mem {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) (i : Fin n) :
    r.posAt s i ∈ fr_path r s i := left_mem_segment ℝ _ _

/-- For a run `r` after `s` events, assuming `r.posAt s i ∈ A`, robot `i` is pending into `A` (`PendIn r s i A`) exactly when its pending destination `fr_pending (r.state s) i` lies in `A`. In the idle phase both sides hold (the former by definition, the latter by the assumption). -/
lemma fr_pending_iff {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) (i : Fin n)
    {A : Set P} (ha : r.posAt s i ∈ A) :
    PendIn r s i A ↔ fr_pending (r.state s) i ∈ A := by
  unfold PendIn fr_pending
  cases (r.state s).phase i
  · exact iff_of_true trivial ha
  · rfl
  · rfl

/-- After `s` events, the run `r` is frozen (`FrozenAt r s`) exactly when every robot's pending path `fr_path r s i` is the singleton of its current position `r.posAt s i`, i.e. no robot has a pending move. -/
lemma fr_frozen_iff {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) :
    FrozenAt r s ↔ ∀ i, fr_path r s i = {r.posAt s i} := by
  unfold FrozenAt
  apply forall_congr'
  intro i
  have hseg (x y : P) : segment ℝ x y = {x} ↔ y = x := by
    constructor
    · intro h
      have hy := right_mem_segment ℝ x y
      simpa only [h, Set.mem_singleton_iff] using hy
    · rintro rfl
      exact segment_same ℝ _
  rw [fr_path, hseg]
  unfold fr_pending
  cases (r.state s).phase i
  · exact iff_of_true trivial rfl
  · rfl
  · rfl

/-- If `x` and `y` have the same clockwise angle `cw c e ·` around `c` relative to the reference point `e`, then the vectors `x - c` and `y - c` lie on the same ray from `c`. -/
lemma fr_cw_ray {c e x y : P} (h : cw c e x = cw c e y) :
    SameRay ℝ (x - c) (y - c) := by
  apply ucf_sameRay_of_arg
  apply ucf_cw_eq_zero
  rw [ucf_cw_trans c e x y, h, sub_self, ucf_tm_zero]

/-- For `0 < radius S` and `x ≠ center S`, the anti-footprint `antiFoot S x` (the point of `SEC/3` co-radial with `x`) lies on `SEC/3` (`OnSEC3 S`), is different from `center S`, and lies on the same ray from `center S` as `x`. -/
lemma fr_anti {S : Finset P} (hr : 0 < radius S) {x : P} (hx : x ≠ center S) :
    OnSEC3 S (antiFoot S x) ∧ antiFoot S x ≠ center S ∧
      SameRay ℝ (x - center S) (antiFoot S x - center S) := by
  have hd := dist_pos.2 hx
  have hsub : antiFoot S x - center S = (radius S / 3 / dist x (center S)) • (x - center S) := by
    unfold antiFoot
    abel
  have ha : OnSEC3 S (antiFoot S x) := by
    unfold OnSEC3
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']
  refine ⟨ha, ?_, ?_⟩
  · intro h
    rw [OnSEC3, h, dist_self] at ha
    linarith
  · rw [hsub]
    exact SameRay.sameRay_pos_smul_right _ (by positivity)

/-- For `0 < radius S`, two points `x` and `y`, both different from `center S`, on the same ray from `center S` (`SameRay ℝ (x - center S) (y - center S)`) have the same anti-footprint: `antiFoot S x = antiFoot S y`. -/
lemma fr_anti_eq {S : Finset P} (hr : 0 < radius S) {x y : P}
    (hx : x ≠ center S) (hy : y ≠ center S)
    (hs : SameRay ℝ (x - center S) (y - center S)) :
    antiFoot S x = antiFoot S y := by
  obtain ⟨hax, hx', hxray⟩ := fr_anti hr hx
  obtain ⟨hay, _, hyray⟩ := fr_anti hr hy
  have hs' := hxray.symm.trans hs (fun h => (sub_ne_zero.2 hx h).elim)
  have hs'' := hs'.trans hyray (fun h => (sub_ne_zero.2 hy h).elim)
  exact sub_left_inj.mp (hs''.eq_of_norm_eq (by rw [← dist_eq_norm, ← dist_eq_norm, hax, hay]))

/-- For `0 < radius S`, a point `x` already on `SEC/3` (`OnSEC3 S x`) is its own anti-footprint: `antiFoot S x = x`. -/
lemma fr_anti_self {S : Finset P} (hr : 0 < radius S) {x : P} (hx : OnSEC3 S x) :
    antiFoot S x = x := by
  have hρ : 0 < radius S / 3 := by positivity
  unfold antiFoot
  rw [show dist x (center S) = radius S / 3 from hx, div_self hρ.ne', one_smul, add_sub_cancel]

/-- A Ready set `S` (`h : IsReady S`) has at least one internal point: `(intPts S).Nonempty`. -/
lemma fr_int_nonempty {S : Finset P} (h : IsReady S) : (intPts S).Nonempty := by
  classical
  obtain ⟨R, ⟨f, _, rfl⟩, y, hy, heq⟩ := h.2
  have hy' : y ∈ (intPts S).image f := by rw [heq]; simp [analogyClass, hy]
  obtain ⟨x, hx, _⟩ := Finset.mem_image.1 hy'
  exact ⟨x, hx⟩

/-- A nonempty set `S` has at least one external point: `(extPts S).Nonempty`. -/
lemma fr_ext_nonempty {S : Finset P} (h : S.Nonempty) : (extPts S).Nonempty :=
  ext_nonempty_shared h

-- A cospherical set that is outside the Half-disk class has no interior point.

/-- A nonempty, Regular set `S` that is not a Half-disk (`¬ IsHalfDisk S`) has every point on its smallest enclosing circle: `∀ x ∈ S, OnSEC S x`. -/
lemma fr_regular_onSEC {S : Finset P} (hS : S.Nonempty) (hH : ¬ IsHalfDisk S)
    (h : IsRegular S) : ∀ x ∈ S, OnSEC S x := by
  obtain ⟨o, ρ, φ, hρ, hpoly⟩ := h
  have hdist (x : P) (hx : x ∈ S) : dist x o = ρ := by
    rw [hpoly] at hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, polyVertex, WithLp.ofLp_add, Pi.add_apply,
      add_sub_cancel_left, Matrix.cons_val_zero, Matrix.cons_val_one]
    have htrig := Real.sin_sq_add_cos_sq (φ + 2 * Real.pi * j / S.card)
    conv_rhs => rw [← Real.sqrt_sq hρ.le]
    congr 1
    linear_combination ρ ^ 2 * htrig
  set c := center S
  set d := o - c
  have hsed := isSED_center hS
  have hsq (x : P) (hx : x ∈ S) :
      ρ ^ 2 = dist x c ^ 2 - 2 * dot d (x - c) + dot d d := by
    have h1 := ft_dist_sq x c d 1
    have he : c + (1 : ℝ) • d = o := by simp [d]
    rw [he, hdist x hx] at h1
    linarith
  by_cases ho : o = c
  · obtain ⟨e, he⟩ := fr_ext_nonempty hS
    have he' : dist e c = radius S := (fc_ext_mem he).2
    have hρe : ρ = radius S := by rw [← hdist e (fc_ext_mem he).1, ho, he']
    intro x hx
    show dist x c = radius S
    rw [← ho, hdist x hx, hρe]
  · classical
    let v : P := !₂[d.ofLp 1, -d.ofLp 0]
    have hv : v ≠ 0 := by
      intro hzero
      apply ho
      apply sub_eq_zero.mp
      change d = 0
      apply WithLp.ofLp_injective
      funext k
      have h0 := congrArg (fun w : P => w.ofLp 0) hzero
      have h1 := congrArg (fun w : P => w.ofLp 1) hzero
      have h0' : d.ofLp 1 = 0 := by simpa [v] using h0
      have h1' : -d.ofLp 0 = 0 := by simpa [v] using h1
      fin_cases k
      · exact neg_eq_zero.mp h1'
      · exact h0'
    have hK : radius S ^ 2 + dot d d - ρ ^ 2 ≤ 0 := by
      by_contra! hp
      apply ft_move hsed (d := d)
      intro x hx he
      have h1 := hsq x hx
      change dist x c = radius S at he
      rw [he] at h1
      linarith
    exfalso
    apply hH
    refine ⟨v, hv, fun x hx => ?_⟩
    have h1 := hsq x hx
    have h2 := hsed.1 x hx
    have h0 : 0 ≤ dist x c := dist_nonneg
    have h3 : cross v (x - c) = dot d (x - c) := by simp [cross, dot, v]; ring
    rw [h3]
    nlinarith [sq_nonneg (radius S - dist x c)]

/-- For an order isomorphism `hf : IsOrderIso S T f` between non-Co-radial sets `S` and `T` (`¬ IsCoRadial S`, `¬ IsCoRadial T`), with `e ∈ S` and `x, y ∈ S`, strict clockwise order around `center S` relative to `e` is preserved by `f`: `cw (center S) e x < cw (center S) e y` implies `cw (center T) (f e) (f x) < cw (center T) (f e) (f y)`. -/
lemma fr_iso_lt {S T : Finset P} {f : P → P} (hf : IsOrderIso S T f)
    (hS : ¬ IsCoRadial S) (hT : ¬ IsCoRadial T) {e : P} (he : e ∈ S)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    cw (center S) e x < cw (center S) e y →
      cw (center T) (f e) (f x) < cw (center T) (f e) (f y) := by
  classical
  have hcard : T.card = S.card := by
    have heq : S.image f = T := Finset.coe_injective (by rw [Finset.coe_image, hf.1.image_eq])
    rw [← heq, Finset.card_image_of_injOn hf.1.injOn]
  have hcover (z : P) (hz : z ∈ S) : ∃ i < S.card, cwSeq S e i = z := by
    have hinj : Set.InjOn (cwSeq S e) (Finset.range S.card : Set ℕ) := by
      intro i hi j hj hij
      have hi' := fc_seq_rank hS he i (Finset.mem_range.1 hi)
      have hj' := fc_seq_rank hS he j (Finset.mem_range.1 hj)
      rw [hij, hj'] at hi'
      exact hi'.symm
    have hs : (Finset.range S.card).image (cwSeq S e) = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
        exact fc_seq_mem he i
      · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    rw [← hs] at hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨i, Finset.mem_range.1 hi, rfl⟩
  obtain ⟨i, hi, rfl⟩ := hcover x hx
  obtain ⟨j, hj, rfl⟩ := hcover y hy
  intro hlt
  have hij : i < j := by
    rw [← fc_seq_rank hS he i hi, ← fc_seq_rank hS he j hj]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.2
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨hzS, hza⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hzS, hza.trans hlt⟩
    · intro h
      have hm : cwSeq S e i ∈ S.filter (fun z => cw (center S) e z <
          cw (center S) e (cwSeq S e j)) := Finset.mem_filter.2 ⟨fc_seq_mem he _, hlt⟩
      rw [← h] at hm
      exact lt_irrefl _ (Finset.mem_filter.1 hm).2
  rw [fg_fb_seq_map he hf.2, fg_fb_seq_map he hf.2]
  by_contra! hle
  apply (Nat.not_le_of_gt hij)
  rw [← fc_seq_rank hT (hf.1.mapsTo he) j (by rwa [hcard]),
    ← fc_seq_rank hT (hf.1.mapsTo he) i (by rwa [hcard])]
  exact Finset.card_le_card (fun z hz =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2.trans_le hle⟩)

/-- Given `hR : RulesOk W Fs n`, `hcard : S.card = n`, `hV : IsValid S`, `hRd : IsReady S` and `he : e ∈ extPts S`, the finish destinations preserve clockwise order around `center S` anchored at `e`: for `x y ∈ S` with `cw (center S) e x < cw (center S) e y`, the angle of `x` (itself when `x ∈ extPts S`, otherwise `antiFoot S (Fs S x)`) is strictly below that of `y` (itself when `y ∈ extPts S`, otherwise `antiFoot S (Fs S y)`). -/
lemma fr_finish_order {n : ℕ} {W : WalkerRule} {Fs : FinishRule} (hR : RulesOk W Fs n)
    {S : Finset P} (hcard : S.card = n) (hV : IsValid S) (hRd : IsReady S)
    {e : P} (he : e ∈ extPts S) :
    ∀ x ∈ S, ∀ y ∈ S, cw (center S) e x < cw (center S) e y →
      cw (center S) e (if x ∈ extPts S then x else antiFoot S (Fs S x)) <
        cw (center S) e (if y ∈ extPts S then y else antiFoot S (Fs S y)) := by
  classical
  have hS : S.Nonempty := ⟨e, (fc_ext_mem he).1⟩
  have hr := ft_radius_pos hV
  obtain ⟨hc, hsec⟩ := hR.finish_corr S hcard hV hRd
  let T := extPts S ∪ (intPts S).image (Fs S)
  let f := fun x : P => if x ∈ extPts S then x else Fs S x
  have hT : ∀ x ∈ T, OnSEC S x := by
    intro x hx
    rcases Finset.mem_union.1 hx with he' | hi
    · exact (fc_ext_mem he').2
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hi
      exact hsec z hz
  have hcr := ft_center_radius hS (Finset.subset_union_left (s₂ := (intPts S).image (Fs S))) hT
  have hCT : ¬ IsCoRadial T := by
    rintro ⟨x, hx, y, hy, hne, hs⟩
    rw [hcr.1] at hs
    apply hne
    exact sub_left_inj.mp (hs.eq_of_norm_eq (by rw [← dist_eq_norm, ← dist_eq_norm, hT x hx, hT y hy]))
  have hf : IsOrderIso S T f := hc.1
  have hang (x : P) (hx : x ∈ S) :
      cw (center S) e (if x ∈ extPts S then x else antiFoot S (Fs S x)) =
        cw (center S) e (f x) := by
    by_cases hxE : x ∈ extPts S
    · simp [hxE, f]
    simp only [hxE, f, ↓reduceIte]
    have hxI : x ∈ intPts S := Finset.mem_filter.2 ⟨hx, fun h => hxE (Finset.mem_filter.2 ⟨hx, h⟩)⟩
    have hne := fc_sec_ne hr (hsec x hxI)
    have ha := fr_anti hr hne
    exact (fg_fb_cw_eq_of_sameRay ha.2.2 hne ha.2.1).symm
  intro x hx y hy hxy
  rw [hang x hx, hang y hy]
  have h := fr_iso_lt hf hV.2.1 hCT (fc_ext_mem he).1 hx hy hxy
  have hcT : center T = center S := hcr.1
  rw [hcT, show f e = e by simp [f, he]] at h
  exact h

/-- Given `hS : S.Nonempty`, `hr : 0 < radius S`, `he : e ∈ extPts S`, and points `x` and `d` each distinct from `center S`, in `InSED3 S`, and in the same sector `SameSector (center S) (extPts S) a` (for the same `a`), every `y ∈ segment ℝ x d` is likewise distinct from `center S`, in `InSED3 S`, and in that sector, and the clockwise angles `cw (center S) e` of the segment fill exactly the closed interval between `cw (center S) e x` and `cw (center S) e d` (in whichever order). -/
lemma fr_segment {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    {e a x d : P} (he : e ∈ extPts S)
    (hx : x ≠ center S ∧ InSED3 S x ∧ SameSector (center S) (extPts S) a x)
    (hd : d ≠ center S ∧ InSED3 S d ∧ SameSector (center S) (extPts S) a d) :
    (∀ y ∈ segment ℝ x d, y ≠ center S ∧ InSED3 S y ∧ SameSector (center S) (extPts S) a y) ∧
      (cw (center S) e) '' (segment ℝ x d) =
        Set.Icc (min (cw (center S) e x) (cw (center S) e d))
          (max (cw (center S) e x) (cw (center S) e d)) := by
  obtain ⟨hb, himg⟩ := fg_finish_sector_segment hS hr he hx.1 hd.1 (fg_fb_sector_trans he hx.2.2 hd.2.2)
  refine ⟨fun y hy => ⟨(hb y hy).1, ?_, ?_⟩, himg⟩
  · exact (convex_closedBall (center S) (radius S / 3)).segment_subset hx.2.1 hd.2.1 hy
  · exact fg_fb_sector_trans he (fg_fa_comm.1 hx.2.2) (hb y hy).2

/-- Given `he : e ∈ E`, `hx : SameSector c E a x` and `heq : cw c e x = cw c e d`, a point `d` with the same anchored clockwise angle as `x` lies in the same sector: `SameSector c E a d`. The exterior set `E` and the anchor `e` are those of `hx`; no hypothesis on `d` besides `heq` is needed. -/
lemma fr_sector_same_angle {c e a x d : P} {E : Finset P} (he : e ∈ E)
    (hx : SameSector c E a x) (heq : cw c e x = cw c e d) : SameSector c E a d := by
  rw [fg_finish_sameSector_iff he] at hx ⊢
  simpa only [← heq] using hx

/-- Given `hS : S.Nonempty`, `hr : 0 < radius S`, `he : e ∈ extPts S`, and `hx` saying `x` is distinct from `center S`, in `InSED3 S`, and in the sector `SameSector (center S) (extPts S) a x`, every `y ∈ segment ℝ x (antiFoot S x)` is likewise distinct from `center S`, in `InSED3 S`, and in the sector of `x`, has the same anchored angle `cw (center S) e y = cw (center S) e x`, and has the same antipode `antiFoot S y = antiFoot S x`. -/
lemma fr_radial {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    {e a x : P} (he : e ∈ extPts S)
    (hx : x ≠ center S ∧ InSED3 S x ∧ SameSector (center S) (extPts S) a x) :
    ∀ y ∈ segment ℝ x (antiFoot S x),
      (y ≠ center S ∧ InSED3 S y ∧ SameSector (center S) (extPts S) a y) ∧
        cw (center S) e y = cw (center S) e x ∧ antiFoot S y = antiFoot S x := by
  obtain ⟨hb, ha, hs⟩ := fr_anti hr hx.1
  have heq := fg_fb_cw_eq_of_sameRay (e := e) hs hx.1 ha
  obtain ⟨hgeom, himg⟩ := fr_segment hS hr he hx
    ⟨ha, hb.le, fr_sector_same_angle he hx.2.2 heq⟩
  intro y hy
  have hyI : cw (center S) e y ∈ (cw (center S) e) '' segment ℝ x (antiFoot S x) :=
    ⟨y, hy, rfl⟩
  rw [himg, ← heq, min_self, max_self] at hyI
  have hang := le_antisymm hyI.2 hyI.1
  exact ⟨hgeom y hy, hang, fr_anti_eq hr (hgeom y hy).1 hx.1 (fr_cw_ray hang)⟩

/-- The invariant for a finish run from a configuration `S`, anchored at the exterior point `e`, with initial positions `initial`, finish goals `goal`, current positions `pos`, and pending-trajectory sets `path` (indexed by `Fin n`). `exterior` fixes the path of a robot starting in `extPts S` to the singleton of its initial point. `interior` keeps every point of the path of a robot starting in `intPts S` off `center S`, inside `InSED3 S`, and in the sector of its initial point. `bounded` confines such a path to the segment from `pos i` to `goal i` or to the segment from `pos i` to `antiFoot S (pos i)`. `ordered` preserves the clockwise order of initial points in `e`-anchored angles along the paths: if `cw (center S) e (initial i) < cw (center S) e (initial j)`, then every point of `path i` has smaller anchored angle than every point of `path j`. -/
structure FinishRunInvariant {n : ℕ} (S : Finset P) (e : P)
    (initial goal pos : Fin n → P) (path : Fin n → Set P) : Prop where
  exterior : ∀ i, initial i ∈ extPts S → path i = {initial i}
  interior : ∀ i, initial i ∈ intPts S → ∀ x ∈ path i,
    x ≠ center S ∧ InSED3 S x ∧ SameSector (center S) (extPts S) (initial i) x
  bounded : ∀ i, initial i ∈ intPts S →
    path i ⊆ segment ℝ (pos i) (goal i) ∨ path i ⊆ segment ℝ (pos i) (antiFoot S (pos i))
  ordered : ∀ i j, cw (center S) e (initial i) < cw (center S) e (initial j) →
    ∀ x ∈ path i, ∀ y ∈ path j, cw (center S) e x < cw (center S) e y

/-- The position of robot `i` in the event run `r` after `u` events lies in the configuration `cfgAt r u`: membership is by the image defining `cfgAt`, using `i ∈ Finset.univ`. -/
lemma fr_mem {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (u : ℕ) (i : Fin n) :
    r.posAt u i ∈ cfgAt r u := Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- Given `hI : Function.Injective (r.posAt u)`, the configuration `cfgAt r u` has exactly `n` points: it is the image of `Finset.univ : Finset (Fin n)` under `r.posAt u`, and injectivity makes the image have the same cardinality. -/
lemma fr_card {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (u : ℕ) (hI : Function.Injective (r.posAt u)) :
    (cfgAt r u).card = n := by
  simp [cfgAt, Finset.card_image_of_injective _ hI]

/-- Every point `x ∈ S` is exterior or interior: `x ∈ extPts S ∨ x ∈ intPts S`. The two are the complementary filters defining `extPts` and `intPts`, so this is decidability of the membership test. -/
lemma fr_partition {S : Finset P} {x : P} (hx : x ∈ S) :
    x ∈ extPts S ∨ x ∈ intPts S := by
  classical
  simp only [intPts, extPts, Finset.mem_filter, hx, true_and]
  exact em _

/-- Given `hR : RulesOk W Fs n`, injectivity `hIt` and `hIu` of `r.posAt t` and `r.posAt u`, `hV : IsValid (cfgAt r t)`, `hRd : IsReady (cfgAt r t)`, `he : e ∈ extPts (cfgAt r t)`, and `h : FinishRunInvariant (cfgAt r t) e (r.posAt t) (finGoal Fs r t) (r.posAt u) (fr_path r u)` for the finish run from time `t` to time `u`, the geometry is unchanged between the two times: `center`, `radius` and `extPts` agree, `cfgAt r u` is again `IsValid` and `IsReady`, and each robot `i` that starts in `intPts (cfgAt r t)` is still in `intPts (cfgAt r u)` with its finish target preserved, `finishTarget Fs (cfgAt r u) (r.posAt u i) = finGoal Fs r t i`. -/
lemma fr_transport {n : ℕ} {W : WalkerRule} {Fs : FinishRule} (hR : RulesOk W Fs n)
    {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {t u : ℕ} (hIt : Function.Injective (r.posAt t)) (hIu : Function.Injective (r.posAt u))
    (hV : IsValid (cfgAt r t)) (hRd : IsReady (cfgAt r t)) {e : P} (he : e ∈ extPts (cfgAt r t))
    (h : FinishRunInvariant (cfgAt r t) e (r.posAt t) (finGoal Fs r t) (r.posAt u) (fr_path r u)) :
    center (cfgAt r u) = center (cfgAt r t) ∧ radius (cfgAt r u) = radius (cfgAt r t) ∧
      extPts (cfgAt r u) = extPts (cfgAt r t) ∧ IsValid (cfgAt r u) ∧ IsReady (cfgAt r u) ∧
      ∀ i, r.posAt t i ∈ intPts (cfgAt r t) →
        r.posAt u i ∈ intPts (cfgAt r u) ∧
          finishTarget Fs (cfgAt r u) (r.posAt u i) = finGoal Fs r t i := by
  classical
  let S := cfgAt r t
  let T := cfgAt r u
  have hn := hV.1
  rw [fr_card r t hIt] at hn
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let g := r.posAt u ∘ Function.invFun (r.posAt t)
  have hg (i : Fin n) : g (r.posAt t i) = r.posAt u i :=
    congrArg (r.posAt u) (Function.leftInverse_invFun hIt i)
  have hb : Set.BijOn g (S : Set P) (T : Set P) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      rw [hg]
      exact fr_mem r u i
    · intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      rw [hg, hg] at hxy
      rw [hIu hxy]
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact ⟨r.posAt t i, fr_mem r t i, hg i⟩
  have hE : ∀ x ∈ extPts S, g x = x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (fc_ext_mem hx).1
    rw [hg]
    have hp := fr_pos_mem r u i
    rwa [h.exterior i hx] at hp
  have hInt : ∀ x ∈ intPts S, g x ≠ center S ∧ InSED3 S (g x) ∧
      SameSector (center S) (extPts S) x (g x) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (fc_int_mem hx).1
    rw [hg]
    exact h.interior i hx _ (fr_pos_mem r u i)
  have ho : ∀ x ∈ S, ∀ y ∈ S, cw (center S) e x < cw (center S) e y ↔
      cw (center S) e (g x) < cw (center S) e (g y) := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    rw [hg, hg]
    refine ⟨fun hij => h.ordered i j hij _ (fr_pos_mem r u i) _ (fr_pos_mem r u j), ?_⟩
    intro hij
    by_contra! hji
    rcases hji.eq_or_lt with heq | hlt
    · have hpos := fc_theta_inj hV.2.1 (fr_mem r t j) (fr_mem r t i) heq
      rw [hIt hpos] at hij
      exact lt_irrefl _ hij
    · exact (h.ordered j i hlt _ (fr_pos_mem r u j) _ (fr_pos_mem r u i)).not_gt hij
  obtain ⟨hc, hr, hExt, hv, hrd, hf⟩ :=
    fg_finish_order_transport hR (fr_card r t hIt) hV hRd he hb hE hInt ho
  refine ⟨hc, hr, hExt, hv, hrd, fun i hi => ?_⟩
  obtain ⟨hmem, hval⟩ := hf _ hi
  rw [hg] at hmem hval
  refine ⟨hmem, ?_⟩
  unfold finishTarget finGoal antiFoot
  rw [hc, hr, hval]

/-- For a `Valid` and `Ready` configuration `S` (`hv`, `hrd`), the general step `genStep W Fs Cr S x` coincides with the ready step `readyDest W Fs Cr S x` for every point `x`: a Ready set is neither `IsRegular`, nor `IsPreRegular`, nor `IsCentral`, so the extra branches of `genStep` do not fire. -/
lemma fr_genStep {S : Finset P} (hv : IsValid S) (hrd : IsReady S)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) (x : P) :
    genStep W Fs Cr S x = readyDest W Fs Cr S x := by
  classical
  obtain ⟨y, hy⟩ := fr_int_nonempty hrd
  have hS : S.Nonempty := ⟨y, (fc_int_mem hy).1⟩
  have h3 := (hrd.1 y (fc_int_mem hy).1).resolve_left (fc_int_mem hy).2
  have hreg : ¬ IsRegular S := fun h =>
    (fc_int_mem hy).2 (fr_regular_onSEC hS hv.2.2.1 h y (fc_int_mem hy).1)
  have hpre : ¬ IsPreRegular S := fun h => preRegular_not_inSED3 hv.1 h y (fc_int_mem hy).1 h3
  have hcent : ¬ IsCentral S := by
    intro hz
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < S.card by have := hv.1; omega)
    by_cases he : center S = a
    · exact fc_ne_center hv.2.1 ha hb hab he.symm
    · exact fc_ne_center hv.2.1 hz ha he rfl
  simp only [genStep, hreg, hpre, hcent, hv.2.2.1, hv.2.1, hv, hrd, and_self, ite_true, ite_false]

/-- Given `hR : RulesOk W Fs n`, injectivity `hI` of `r.posAt u`, `hv : IsValid (cfgAt r u)`, `hrd : IsReady (cfgAt r u)`, the preservation hypothesis `hf` that robots interior at time `t` are still interior at time `u` with `finishTarget Fs (cfgAt r u) (r.posAt u i) = finGoal Fs r t i`, and `hnh : ¬ FinHome Fs r t u` (some interior robot at time `t` is not yet at its finish goal at time `u`), some activity remains at time `u`: either a point `y ∈ cfgAt r u` lies strictly inside `InInt3 (cfgAt r u)`, or some interior point `y ∈ intPts (cfgAt r u)` is not on its finish line `OnFinishLine Fs (cfgAt r u) y`. -/
lemma fr_active {n : ℕ} {W : WalkerRule} {Fs : FinishRule} (hR : RulesOk W Fs n)
    {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg)) {t u : ℕ}
    (hI : Function.Injective (r.posAt u)) (hv : IsValid (cfgAt r u)) (hrd : IsReady (cfgAt r u))
    (hf : ∀ i, r.posAt t i ∈ intPts (cfgAt r t) →
      r.posAt u i ∈ intPts (cfgAt r u) ∧
        finishTarget Fs (cfgAt r u) (r.posAt u i) = finGoal Fs r t i)
    (hnh : ¬ FinHome Fs r t u) :
    (∃ y ∈ cfgAt r u, InInt3 (cfgAt r u) y) ∨
      (∃ y ∈ intPts (cfgAt r u), ¬ OnFinishLine Fs (cfgAt r u) y) := by
  classical
  by_contra! h
  apply hnh
  intro i hi
  let S := cfgAt r u
  let x := r.posAt u i
  obtain ⟨hx, hfin⟩ := hf i hi
  have hr := ft_radius_pos hv
  have hsec := (hR.finish_corr S (fr_card r u hI) hv hrd).2 x hx
  have h3 : OnSEC3 S x := le_antisymm ((hrd.1 x (fc_int_mem hx).1).resolve_left (fc_int_mem hx).2)
    (le_of_not_gt (h.1 x (fc_int_mem hx).1))
  have hx0 : x ≠ center S := by
    intro he
    rw [OnSEC3, he, dist_self] at h3
    linarith
  rw [← hfin]
  exact (fr_anti_self hr h3).symm.trans
    (fr_anti_eq hr hx0 (fc_sec_ne hr hsec) (h.2 x hx))

/-- A real-number interval fact. Given `hfg : f < g`, `ha : a ∈ Set.Icc (min p f) (max p f)`, `hb : b ∈ Set.Icc (min q g) (max q g)`, `haq : a < q` and `hpb : p < b`, then `a < b`: whichever side of `p` (resp. `q`) each endpoint lies on, the cross bounds `a < q` and `p < b`, or the outer bounds `a ≤ f < g ≤ b`, force the order. -/
lemma fr_intervals {p q f g a b : ℝ} (hfg : f < g)
    (ha : a ∈ Set.Icc (min p f) (max p f)) (hb : b ∈ Set.Icc (min q g) (max q g))
    (haq : a < q) (hpb : p < b) : a < b := by
  by_cases h : a ≤ p
  · exact h.trans_lt hpb
  by_cases h' : q ≤ b
  · exact haq.trans_le h'
  have h₁ : a ≤ f := (le_max_iff.mp ha.2).resolve_left h
  have h₂ : g ≤ b := (min_le_iff.mp hb.1).resolve_left h'
  exact h₁.trans_lt (hfg.trans_le h₂)

/-- In a `Valid` and `Ready` configuration `S` (`hv`, `hrd`), a destination `D` in
`genDest W Fs Cr S x` for `x ∈ S` is one of the ready destinations: either `D = x` (the robot
stays), or `x` is interior (`x ∈ intPts S`) and `D` is its anti-foot `antiFoot S x` (when some
point of `S` lies strictly inside `SED/3`, `InInt3`), or `D = finishTarget Fs S x` and `x`
reaches its finish target (`ReachesFinish Fs S x`). The hypothesis `hact` says the configuration
is not yet finished: some point lies strictly inside `SED/3`, or some interior point is not on
its finish line (`OnFinishLine Fs S`). -/
lemma fr_ready_choice {S : Finset P} (hv : IsValid S) (hrd : IsReady S)
    {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule} {x D : P}
    (hx : x ∈ S)
    (hact : (∃ y ∈ S, InInt3 S y) ∨ ∃ y ∈ intPts S, ¬ OnFinishLine Fs S y)
    (hd : D ∈ genDest W Fs Cr S x) :
    D = x ∨ x ∈ intPts S ∧
      (D = antiFoot S x ∨ D = finishTarget Fs S x ∧ ReachesFinish Fs S x) := by
  classical
  rw [genDest, fr_genStep hv hrd] at hd
  by_cases h3 : ∃ y ∈ S, InInt3 S y
  · by_cases hxi : InInt3 S x
    · right
      have hr := ft_radius_pos hv
      have hxi' : x ∈ intPts S := Finset.mem_filter.2 ⟨hx, fun ho => by
        change dist x (center S) = radius S at ho
        change dist x (center S) < radius S / 3 at hxi
        linarith⟩
      exact ⟨hxi', Or.inl (by simpa [readyDest, h3, hxi, orStay] using hd)⟩
    · left
      simpa [readyDest, h3, hxi, orStay] using hd
  · have hoff := hact.resolve_left h3
    by_cases hreach : x ∈ intPts S ∧ ReachesFinish Fs S x
    · exact Or.inr ⟨hreach.1, Or.inr ⟨by simpa [readyDest, h3, hoff, hreach, orStay] using hd,
        hreach.2⟩⟩
    · exact Or.inl (by simpa [readyDest, h3, hoff, hreach, orStay] using hd)

-- A point already passed along a segment can be dropped from the start of the segment.

/-- Trimming a segment at an intermediate point: if `y` lies on the segment from `p` to `z`
and `q` lies on the segment from `p` to `y`, then `y` also lies on the segment from `q` to `z`.
The segment from `q` to `z` is obtained by reparametrising the segment from `p` to `z` past `q`. -/
lemma fr_trim {p q y z : P} (hy : y ∈ segment ℝ p z) (hq : q ∈ segment ℝ p y) :
    y ∈ segment ℝ q z := by
  obtain ⟨a, b, ha, hb, hab, hy'⟩ := hy
  rcases ha.eq_or_lt with ha0 | ha'
  · have hb1 : b = 1 := by linarith
    rw [← ha0, hb1, zero_smul, one_smul, zero_add] at hy'
    rw [← hy']
    exact right_mem_segment ℝ _ _
  obtain ⟨u, v, hu, hv, huv, hq'⟩ := hq
  have hden : a ≤ u + v * a := by
    nlinarith [mul_nonneg hu (show 0 ≤ 1 - a by linarith)]
  have hpos := ha'.trans_le hden
  let k := a / (u + v * a)
  have hk0 : 0 ≤ k := div_nonneg ha hpos.le
  have hk1 : k ≤ 1 := (div_le_one hpos).2 hden
  have hk : k * (u + v * a) = a := div_mul_cancel₀ _ hpos.ne'
  have hsum : u + v * a + v * b = 1 := by nlinarith
  have hkb : k * (v * b) + (1 - k) = b := by
    have hm := congrArg (fun w : ℝ => k * w) hsum
    nlinarith
  have hq'' : q = (u + v * a) • p + (v * b) • z := by
    rw [← hq', ← hy', smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  refine ⟨k, 1 - k, hk0, sub_nonneg.2 hk1, by ring, ?_⟩
  rw [hq'', smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, hk, hkb, hy']

/-- One event step of the finish run preserves `FinishRunInvariant`: given `hR : RulesOk W Fs n`,
`hT : GenSpec tg W Fs Cr`, injectivity of `r.posAt t` and `r.posAt u` (`hIt`, `hIu`), and
`IsValid`/`IsReady` of `cfgAt r t` (`hV`, `hRd`), with anchor `e ∈ extPts (cfgAt r t)` (`he`) and
the invariant at time `u` (`h`), the invariant holds at time `u + 1` (with `fr_path r (u + 1)`
in place of `fr_path r u`). The hypotheses `hnh : ¬ FinHome Fs r t u` (not every interior robot
of time `t` has reached its finish goal by time `u`), `hgoal` (each interior robot's goal
`finGoal Fs r t i` is off-centre, inside `SED/3`, and in the same sector as the robot) and `hgo`
(the goals preserve the clockwise order around `center (cfgAt r t)` anchored at `e`) supply the
geometry needed for a fresh `Look` at time `u`. -/
theorem fr_step {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) {tg : View .none → P} (hT : GenSpec tg W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {t u : ℕ}
    (hIt : Function.Injective (r.posAt t)) (hIu : Function.Injective (r.posAt u))
    (hV : IsValid (cfgAt r t)) (hRd : IsReady (cfgAt r t))
    {e : P} (he : e ∈ extPts (cfgAt r t))
    (h : FinishRunInvariant (cfgAt r t) e (r.posAt t) (finGoal Fs r t) (r.posAt u) (fr_path r u))
    (hnh : ¬ FinHome Fs r t u)
    (hgoal : ∀ i, r.posAt t i ∈ intPts (cfgAt r t) →
      finGoal Fs r t i ≠ center (cfgAt r t) ∧ InSED3 (cfgAt r t) (finGoal Fs r t i) ∧
      SameSector (center (cfgAt r t)) (extPts (cfgAt r t)) (r.posAt t i) (finGoal Fs r t i))
    (hgo : ∀ i j, cw (center (cfgAt r t)) e (r.posAt t i) < cw (center (cfgAt r t)) e (r.posAt t j) →
      cw (center (cfgAt r t)) e (if r.posAt t i ∈ extPts (cfgAt r t) then r.posAt t i else finGoal Fs r t i) <
      cw (center (cfgAt r t)) e (if r.posAt t j ∈ extPts (cfgAt r t) then r.posAt t j else finGoal Fs r t j)) :
    FinishRunInvariant (cfgAt r t) e (r.posAt t) (finGoal Fs r t) (r.posAt (u + 1)) (fr_path r (u + 1)) := by
  classical
  let S := cfgAt r t
  let U := cfgAt r u
  let a := r.posAt t
  let p := r.posAt u
  let q := r.posAt (u + 1)
  let g := finGoal Fs r t
  let goal (i : Fin n) := if a i ∈ extPts S then a i else g i
  let ang := cw (center S) e
  let old := fr_path r u
  let next := fr_path r (u + 1)
  let fresh (i : Fin n) := r.ev u = .look i ∧ (r.state u).phase i = .idle
  have hp (i : Fin n) : p i ∈ old i := fr_pos_mem r u i
  have hq (i : Fin n) : q i ∈ next i := fr_pos_mem r (u + 1) i
  have hS : S.Nonempty := ⟨e, (fc_ext_mem he).1⟩
  have hr := ft_radius_pos hV
  obtain ⟨hc, hρ, hExt, hv, hrd, hf⟩ := fr_transport hR r hIt hIu hV hRd he h
  have ha := fr_active hR r hIu hv hrd hf hnh
  have hrad (i : Fin n) (hi : a i ∈ intPts S) :=
    fr_radial hS hr he (h.interior i hi (p i) (hp i))
  have hchord (i : Fin n) (hi : a i ∈ intPts S) :=
    fr_segment hS hr he (h.interior i hi (p i) (hp i)) (hgoal i hi)
  have hsub (i : Fin n) (hi : ¬ fresh i) : next i ⊆ old i := (fr_advance r u i hi).1
  have hE (i : Fin n) (hi : a i ∈ extPts S) : p i = a i := by
    have hm := hp i
    change p i ∈ fr_path r u i at hm
    simpa only [h.exterior i hi, Set.mem_singleton_iff] using hm
  have hNE (i : Fin n) (hi : a i ∈ intPts S) : a i ∉ extPts S :=
    fun he' => (fc_int_mem hi).2 (fc_ext_mem he').2
  have hnew (i : Fin n) (hi : fresh i) :
      q i = p i ∧ (next i ⊆ {p i} ∨ a i ∈ intPts S ∧
        (next i ⊆ segment ℝ (p i) (antiFoot S (p i)) ∨
          next i ⊆ segment ℝ (p i) (g i) ∧ ReachesFinish Fs U (p i))) := by
    obtain ⟨hmove, D, hD, hseg⟩ := fr_look hT r u i hi.2 hi.1
    have hseg' : next i ⊆ segment ℝ (p i) D := by
      change segment ℝ (q i) (fr_pending (r.state (u + 1)) i) ⊆ _
      rw [show q i = p i from hmove]
      exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hseg
    refine ⟨hmove, ?_⟩
    rcases fr_ready_choice hv hrd (fr_mem r u i) ha hD with rfl | ⟨hiU, hD'⟩
    · change next i ⊆ segment ℝ (p i) (p i) at hseg'
      exact Or.inl (by simpa only [segment_same] using hseg')
    · have hiS : a i ∈ intPts S := by
        rcases fr_partition (fr_mem r t i) with hiE | hiI
        · exfalso
          apply (fc_int_mem hiU).2
          have hpE : p i ∈ extPts (cfgAt r u) := by rwa [hExt, hE i hiE]
          exact (fc_ext_mem hpE).2
        · exact hiI
      refine Or.inr ⟨hiS, ?_⟩
      rcases hD' with hD' | ⟨hD', hreach⟩
      · left
        have heq : antiFoot U (p i) = antiFoot S (p i) := by unfold antiFoot; rw [hc, hρ]
        rw [hD'] at hseg'
        change next i ⊆ segment ℝ (p i) (antiFoot U (p i)) at hseg'
        rwa [heq] at hseg'
      · exact Or.inr ⟨by simpa only [hD', (hf i hiS).2] using hseg', hreach⟩
  have holdSpan (i : Fin n) (x : P) (hx : x ∈ old i) :
      ang x ∈ Set.Icc (min (ang (p i)) (ang (goal i))) (max (ang (p i)) (ang (goal i))) := by
    rcases fr_partition (fr_mem r t i) with hi | hi
    · change x ∈ fr_path r u i at hx
      have hx' : x = a i := by simpa only [h.exterior i hi, Set.mem_singleton_iff] using hx
      rw [hx', hE i hi]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · have hgi : goal i = g i := ite_eq_right (hNE i hi)
      rcases h.bounded i hi with hlat | hrad'
      · rw [hgi, ← (hchord i hi).2]
        exact ⟨x, hlat hx, rfl⟩
      · have hang : ang x = ang (p i) := (hrad i hi x (hrad' hx)).2.1
        rw [hang]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
  have hreach (i j : Fin n) (hij : i ≠ j) (hi : a i ∈ intPts S)
      (hrch : ReachesFinish Fs U (p i)) :
      ang (p j) ∉ Set.Icc (min (ang (p i)) (ang (g i))) (max (ang (p i)) (ang (g i))) := by
    rw [← (hchord i hi).2]
    rintro ⟨y, hy, heq⟩
    have hy' : y ∈ segment ℝ (p i) (finishTarget Fs U (p i)) := by
      rw [(hf i hi).2]
      exact hy
    have hne : p j ≠ p i := fun hp => hij (hIu hp).symm
    apply hrch y hy' (p j) (fr_mem r u j) hne
    rw [hc]
    exact fr_cw_ray heq
  have hnewSpan (i : Fin n) (hi : fresh i) (x : P) (hx : x ∈ next i) :
      ang x ∈ Set.Icc (min (ang (p i)) (ang (goal i))) (max (ang (p i)) (ang (goal i))) ∧
      ∀ j, (ang (p i) < ang (p j) → ang x < ang (p j)) ∧
        (ang (p j) < ang (p i) → ang (p j) < ang x) := by
    have hsame (hsame : ang x = ang (p i)) :
        ang x ∈ Set.Icc (min (ang (p i)) (ang (goal i))) (max (ang (p i)) (ang (goal i))) ∧
        ∀ j, (ang (p i) < ang (p j) → ang x < ang (p j)) ∧
          (ang (p j) < ang (p i) → ang (p j) < ang x) := by
      rw [hsame]
      exact ⟨⟨min_le_left _ _, le_max_left _ _⟩, fun _ => ⟨id, id⟩⟩
    rcases (hnew i hi).2 with hs | ⟨hiI, hrad' | ⟨hlat, hrch⟩⟩
    · have hx' : x = p i := hs hx
      exact hsame (congrArg ang hx')
    · exact hsame (hrad i hiI x (hrad' hx)).2.1
    · have hxI : ang x ∈ Set.Icc (min (ang (p i)) (ang (g i))) (max (ang (p i)) (ang (g i))) := by
        rw [← (hchord i hiI).2]
        exact ⟨x, hlat hx, rfl⟩
      refine ⟨by simpa only [goal, ite_eq_right (hNE i hiI)] using hxI, fun j => ⟨?_, ?_⟩⟩
      · intro hlt
        have hne : i ≠ j := fun heq => lt_irrefl _ (heq ▸ hlt)
        by_contra! hn
        exact hreach i j hne hiI hrch ⟨(min_le_left _ _).trans hlt.le, hn.trans hxI.2⟩
      · intro hlt
        have hne : i ≠ j := fun heq => lt_irrefl _ (heq ▸ hlt)
        by_contra! hn
        exact hreach i j hne hiI hrch ⟨hxI.1.trans hn, hlt.le.trans (le_max_left _ _)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hs : next i ⊆ {a i} := by
      by_cases hfresh : fresh i
      · rcases (hnew i hfresh).2 with hs | ⟨hI, _⟩
        · simpa only [hE i hi] using hs
        · exact ((hNE i hI) hi).elim
      · have hs' := hsub i hfresh
        change next i ⊆ fr_path r u i at hs'
        rwa [h.exterior i hi] at hs'
    refine Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr ?_)
    have hpos : q i = a i := hs (hq i)
    simpa only [hpos] using hq i
  · intro i hi x hx
    by_cases hfresh : fresh i
    · rcases (hnew i hfresh).2 with hs | ⟨_, hrad' | ⟨hlat, _⟩⟩
      · have hx' : x = p i := hs hx
        rw [hx']
        exact h.interior i hi _ (hp i)
      · exact (hrad i hi x (hrad' hx)).1
      · exact (hchord i hi).1 x (hlat hx)
    · exact h.interior i hi x (hsub i hfresh hx)
  · intro i hi
    by_cases hfresh : fresh i
    · obtain ⟨heq, h'⟩ := hnew i hfresh
      change next i ⊆ segment ℝ (q i) (g i) ∨ next i ⊆ segment ℝ (q i) (antiFoot S (q i))
      rw [heq]
      rcases h' with hs | ⟨_, hr' | ⟨hlat, _⟩⟩
      · exact Or.inl (hs.trans (Set.singleton_subset_iff.mpr (left_mem_segment ℝ _ _)))
      · exact Or.inr hr'
      · exact Or.inl hlat
    · have hshort (d : P) (hb : next i ⊆ segment ℝ (p i) d) :
          next i ⊆ segment ℝ (q i) d := by
        change segment ℝ (q i) (fr_pending (r.state (u + 1)) i) ⊆ _
        have hend := hb (right_mem_segment (E := P) ℝ (q i) (fr_pending (r.state (u + 1)) i))
        have hmove : q i ∈ segment ℝ (p i) (fr_pending (r.state (u + 1)) i) := by
          rw [(fr_advance r u i hfresh).2]
          exact hsub i hfresh (hq i)
        exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (fr_trim hend hmove)
      change next i ⊆ segment ℝ (q i) (g i) ∨ next i ⊆ segment ℝ (q i) (antiFoot S (q i))
      rcases h.bounded i hi with hlat | hrad'
      · exact Or.inl (hshort _ ((hsub i hfresh).trans hlat))
      · right
        have h₁ := hrad' (hsub i hfresh (hq i))
        rw [(hrad i hi (q i) h₁).2.2]
        exact hshort _ ((hsub i hfresh).trans hrad')
  · intro i j hij x hx y hy
    have hpq := h.ordered i j hij _ (hp i) _ (hp j)
    have hne : i ≠ j := fun heq => lt_irrefl _ (heq ▸ hij)
    by_cases hfi : fresh i
    · have hfj : ¬ fresh j := fun hfj =>
        hne (MobilityMatters.Assemble.PlaneEvents.Ev.look.inj (hfi.1.symm.trans hfj.1))
      obtain ⟨hxI, hxlt⟩ := hnewSpan i hfi x hx
      have hy' := hsub j hfj hy
      exact fr_intervals (hgo i j hij) hxI (holdSpan j y hy')
        ((hxlt j).1 hpq) (h.ordered i j hij _ (hp i) y hy')
    · by_cases hfj : fresh j
      · obtain ⟨hyI, hygt⟩ := hnewSpan j hfj y hy
        have hx' := hsub i hfi hx
        exact fr_intervals (hgo i j hij) (holdSpan i x hx') hyI
          (h.ordered i j hij x hx' _ (hp j)) ((hygt i).2 hpq)
      · exact h.ordered i j hij x (hsub i hfi hx) y (hsub j hfj hy)

/-- The invariant of Move to Finish Line (proof of Lemma 5.3.10): at every time `s ≥ t` before
the first time at which all internal robots stand at their finish targets (and at that time). -/
theorem rf_finish_run_safe {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : RfStart W r t) {s : ℕ}
    (hts : t ≤ s) (hnh : ∀ u, t ≤ u → u < s → ¬ FinHome Fs r t u) :
    (cfgAt r s).card = n ∧ IsValid (cfgAt r s) ∧ IsReady (cfgAt r s) ∧
      center (cfgAt r s) = center (cfgAt r t) ∧ radius (cfgAt r s) = radius (cfgAt r t) ∧
      (∀ x, genStep W Fs Cr (cfgAt r s) x = readyDest W Fs Cr (cfgAt r s) x) ∧
      (∀ i, r.posAt t i ∈ extPts (cfgAt r t) →
        r.posAt s i = r.posAt t i ∧ PendIn r s i {r.posAt t i}) ∧
      (∀ i, r.posAt t i ∈ intPts (cfgAt r t) →
        InSED3 (cfgAt r t) (r.posAt s i) ∧ r.posAt s i ≠ center (cfgAt r t) ∧
        r.posAt s i ∈ intPts (cfgAt r s) ∧
        finishTarget Fs (cfgAt r s) (r.posAt s i) = finGoal Fs r t i ∧
        PendIn r s i (segment ℝ (r.posAt s i) (finGoal Fs r t i) ∪
          segment ℝ (r.posAt s i) (antiFoot (cfgAt r t) (r.posAt s i)))) ∧
      (FinHome Fs r t s → FrozenAt r s) := by
  -- The fixed interface includes assumptions used in the later progress argument.
  let _ := And.intro hC (And.intro h0 (And.intro hF hG))
  classical
  obtain ⟨hfreeze, hcard, hv, -, hrd, -⟩ := hL
  let S := cfgAt r t
  have hSn : S.Nonempty := Finset.card_pos.1 (by rw [hcard]; omega)
  obtain ⟨e, he⟩ := fr_ext_nonempty hSn
  have hρ := ft_radius_pos hv
  obtain ⟨hcorr, hsec⟩ := hR.finish_corr S hcard hv hrd
  have hboundary (i : Fin n) (hi : r.posAt t i ∈ intPts S) :
      OnSEC3 S (finGoal Fs r t i) ∧ finGoal Fs r t i ≠ center S ∧
      SameRay ℝ (Fs S (r.posAt t i) - center S) (finGoal Fs r t i - center S) :=
    fr_anti hρ (fc_sec_ne hρ (hsec _ hi))
  have hgoals (i : Fin n) (hi : r.posAt t i ∈ intPts S) :
      finGoal Fs r t i ≠ center S ∧ InSED3 S (finGoal Fs r t i) ∧
      SameSector (center S) (extPts S) (r.posAt t i) (finGoal Fs r t i) := by
    have hb := hboundary i hi
    exact ⟨hb.2.1, hb.1.le, fr_sector_same_angle he (hcorr.2 _ hi)
      (fg_fb_cw_eq_of_sameRay hb.2.2 (fc_sec_ne hρ (hsec _ hi)) hb.2.1)⟩
  have hordered := fr_finish_order hR hcard hv hrd he
  have hbase : FinishRunInvariant S e (r.posAt t) (finGoal Fs r t) (r.posAt t) (fr_path r t) := by
    have hz := (fr_frozen_iff r t).1 hfreeze
    refine ⟨fun i _ => hz i, ?_, ?_, ?_⟩
    · intro i hi x hx
      have hxi : x = r.posAt t i := by simpa only [hz i, Set.mem_singleton_iff] using hx
      subst x
      obtain ⟨hiS, hiN⟩ := fc_int_mem hi
      have hgeom := hgoals i hi
      refine ⟨fc_int_ne hSn hv.2.1 hi, (hrd.1 _ hiS).resolve_left hiN, ?_⟩
      exact fg_fb_sector_trans he (fg_fa_comm.1 hgeom.2.2) (fg_fa_comm.1 hgeom.2.2)
    · intro i hi
      left
      rw [hz i]
      exact Set.singleton_subset_iff.mpr (left_mem_segment ℝ _ _)
    · intro i j hij x hx y hy
      have hxi : x = r.posAt t i := by simpa only [hz i, Set.mem_singleton_iff] using hx
      have hyj : y = r.posAt t j := by simpa only [hz j, Set.mem_singleton_iff] using hy
      simpa only [hxi, hyj] using hij
  have hInv (u : ℕ) (htu : t ≤ u) (hus : u ≤ s) :
      FinishRunInvariant S e (r.posAt t) (finGoal Fs r t) (r.posAt u) (fr_path r u) := by
    induction u with
    | zero =>
      have h : t = 0 := by omega
      simpa only [← h] using hbase
    | succ u ih =>
      by_cases h : t = u + 1
      · simpa only [← h] using hbase
      · have htu' : t ≤ u := by omega
        have hus' : u < s := by omega
        exact fr_step hR hT r (hI t) (hI u) hv hrd he (ih htu' hus'.le) (hnh u htu' hus')
          hgoals (fun i j hij => hordered _ (fr_mem r t i) _ (fr_mem r t j) hij)
  have h := hInv s hts le_rfl
  obtain ⟨hc, hr, _, hv', hrd', hf⟩ := fr_transport hR r (hI t) (hI s) hv hrd he h
  have hext (i : Fin n) (hi : r.posAt t i ∈ extPts S) : r.posAt s i = r.posAt t i := by
    have hm := fr_pos_mem r s i
    simpa only [h.exterior i hi, Set.mem_singleton_iff] using hm
  have hend (i : Fin n) : fr_pending (r.state s) i ∈ fr_path r s i := right_mem_segment ℝ _ _
  refine ⟨fr_card r s (hI s), hv', hrd', hc, hr, fr_genStep hv' hrd' W Fs Cr, ?_, ?_, ?_⟩
  · intro i hi
    have hp : r.posAt s i ∈ ({r.posAt t i} : Set P) := hext i hi
    exact ⟨hext i hi, (fr_pending_iff r s i hp).2 (h.exterior i hi ▸ hend i)⟩
  · intro i hi
    have hp := h.interior i hi _ (fr_pos_mem r s i)
    have hs := hf i hi
    have hm : r.posAt s i ∈ segment ℝ (r.posAt s i) (finGoal Fs r t i) ∪
        segment ℝ (r.posAt s i) (antiFoot S (r.posAt s i)) :=
      Or.inl (left_mem_segment ℝ _ _)
    refine ⟨hp.2.1, hp.1, hs.1, hs.2, (fr_pending_iff r s i hm).2 ?_⟩
    rcases h.bounded i hi with hb | hb
    · exact Or.inl (hb (hend i))
    · exact Or.inr (hb (hend i))
  · intro hhome
    apply (fr_frozen_iff r s).2
    intro i
    rcases fr_partition (fr_mem r t i) with hi | hi
    · rw [h.exterior i hi, hext i hi]
    · have hfin := hhome i hi
      have hanti : antiFoot S (r.posAt s i) = r.posAt s i := by
        rw [hfin]
        exact fr_anti_self hρ (hboundary i hi).1
      apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (fr_pos_mem r s i))
      rcases h.bounded i hi with hb | hb
      · simpa only [← hfin, segment_same] using hb
      · simpa only [hanti, segment_same] using hb

/-- **The destination of a *Look*** (model fact, copied from `AsyncCirclePhaseFinishSafe` with the
stopping point made explicit): a waiting robot that looks keeps its position, and the end of the
*Move* it will make is the non-rigid stopping point (`δ = 1`) towards a destination that Algorithm
UCF gives it in the current configuration. -/
theorem fh_look {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (t : ℕ) (i : Fin n)
    (hi : (r.state t).phase i = .idle) (hev : r.ev t = .look i) :
    r.posAt (t + 1) i = r.posAt t i ∧
      ∃ D ∈ genDest W Fs Cr (cfgAt r t) (r.posAt t i), ∃ τ : ℝ,
        fr_pending (r.state (t + 1)) i = stopPoint (r.posAt t i) D τ 1 := by
  have hs : r.state (t + 1) = ⟨(r.state t).conf, Function.update (r.state t).phase i
      (MobilityMatters.Assemble.PlaneEvents.Phase.looked (r.adv t) (r.state t).seen)⟩ := by
    show (r.state t).run _ _ (r.adv t) (r.ev t) = _
    rw [hev]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hi]
  have hp : ∀ v, Function.update (r.state t).phase i v i = v := fun v => Function.update_self _ _ _
  refine ⟨by simp only [PlaneEventRun.posAt, MobilityMatters.Assemble.PlaneEvents.ERun.pos, hs]; rfl, ?_⟩
  set F := (r.adv t).frames i
  refine ⟨F.toGlobal (target ⟨F.toLocal (r.posAt t i), (cfgAt r t).image F.toLocal⟩), ?_,
    (r.adv t).travel i, ?_⟩
  · exact hT F _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · rw [hs]
    simp only [fr_pending, hp]
    show stopPoint _ (((r.adv t).frames i).toGlobal (target ⟨_, (visiblePositions .unlimited
      ((r.adv t).frames i) (fun j => ((r.state t).seen j).1) i).toFinset⟩)) _ _ = _
    erw [ucf_visible_all]
    rfl

/-- When robot `i` is in phase `.idle` at time `u`, its pending trajectory ends at its
current position: `fr_pending (r.state u) i = r.posAt u i`. The hypothesis `h` is the
idle phase of `i` in the state at `u`. -/
lemma fh_pending_idle {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (u : ℕ) (i : Fin n)
    (h : (r.state u).phase i = .idle) : fr_pending (r.state u) i = r.posAt u i := by
  unfold fr_pending
  rw [h]
  rfl

/-- An idle phase persists across one event that is not a look by the same robot: if
`(r.state u).phase i = .idle` and `r.ev u ≠ .look i`, then `(r.state (u + 1)).phase i = .idle`.
The other events (another robot's look, a compute, progress or arrive) do not change
the idle phase of `i`. -/
lemma fh_idle_next {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (u : ℕ) (i : Fin n)
    (h : (r.state u).phase i = .idle) (hev : r.ev u ≠ .look i) :
    (r.state (u + 1)).phase i = .idle := by
  show ((r.state u).run _ _ (r.adv u) (r.ev u)).phase i = .idle
  cases hE : r.ev u with
  | idle => exact h
  | look j =>
    have hji : i ≠ j := fun e => hev (e ▸ hE)
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · simp [Function.update_of_ne hji, h]
    · exact h
  | compute j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i a cf hj
      by_cases hji : i = j
      · subst hji
        rw [h] at hj
        cases hj
      · simp [Function.update_of_ne hji, h]
    · exact h
  | progress j q =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · split
      · exact h
      · exact h
    · exact h
  | arrive j =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hj
      by_cases hji : i = j
      · subst hji
        rw [h] at hj
        cases hj
      · simp [Function.update_of_ne hji, h]
    · exact h

/-- In a fair run every robot looks (from the waiting phase) after any time. -/
lemma fh_looks_after {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (hF : r.Fair) (i : Fin n) (T : ℕ) :
    ∃ u ≥ T, r.ev u = .look i ∧ (r.state u).phase i = .idle := by
  obtain ⟨b, hb, hev, y, hy⟩ := hF i T
  obtain ⟨b', hb', -, y', hy'⟩ := hF i (b + 1)
  have h1 : (r.state (b + 1)).phase i = .idle := by
    show ((r.state b).run _ _ (r.adv b) (r.ev b)).phase i = .idle
    rw [hev]
    simp [MobilityMatters.Assemble.PlaneEvents.EState.run, hy]
  have hall : ∀ m, (r.state (b + 1 + m)).phase i = .idle ∨
      ∃ u ≥ T, r.ev u = .look i ∧ (r.state u).phase i = .idle := by
    intro m
    induction m with
    | zero => exact Or.inl h1
    | succ m ih =>
      rcases ih with h | h
      · by_cases hl : r.ev (b + 1 + m) = .look i
        · exact Or.inr ⟨b + 1 + m, by omega, hl, h⟩
        · exact Or.inl (fh_idle_next r (b + 1 + m) i h hl)
      · exact Or.inr h
  rcases hall (b' - (b + 1)) with h | h
  · rw [Nat.add_sub_cancel' hb', hy'] at h
    cases h
  · exact h

/-- The stopping point `stopPoint p D τ 1` of a move from `p` towards `D` with
minimum travel `δ = 1` is either the destination `D`, or a point `p + l • (D - p)`
on the segment from `p` to `D` with `0 ≤ l ≤ 1` and `1 ≤ l * dist p D` (so the
robot travels at least `δ = 1`). No hypothesis on `τ` is needed. -/
lemma fh_stop (p D : P) (τ : ℝ) :
    stopPoint p D τ 1 = D ∨ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ 1 ≤ l * dist p D ∧
      stopPoint p D τ 1 = p + l • (D - p) := by
  unfold stopPoint
  split_ifs with h1 h2 h3
  · exact Or.inl rfl
  · exact Or.inr ⟨τ, h2.1, (lt_of_not_ge h1).le, h2.2, rfl⟩
  · have hD : 0 < dist p D := lt_of_lt_of_le h3.1 h3.2
    exact Or.inr ⟨1 / dist p D, by positivity, (div_le_one hD).2 h3.2,
      (one_div_mul_cancel hD.ne').ge, rfl⟩
  · exact Or.inl rfl

/-- A move whose destination is its start: `stopPoint p p τ 1 = p` for every `τ`.
-/
lemma fh_stop_self (p : P) (τ : ℝ) : stopPoint p p τ 1 = p := by
  rcases fh_stop p p τ with h | ⟨l, -, -, -, h⟩
  · exact h
  · rw [h, sub_self, smul_zero, add_zero]

/-- If the destination `D` differs from the start `p`, the stopping point
`stopPoint p D τ 1` is not the start `p`: with `δ = 1` the robot either reaches `D`
or travels a positive fraction of the way towards `D`. -/
lemma fh_stop_ne {p D : P} (τ : ℝ) (h : D ≠ p) : stopPoint p D τ 1 ≠ p := by
  rcases fh_stop p D τ with h' | ⟨l, -, -, hl, h'⟩
  · rw [h']
    exact h
  · rw [h']
    intro he
    have hz : l • (D - p) = 0 := by
      have := congrArg (fun z => z - p) he
      simpa using this
    rcases smul_eq_zero.1 hz with hl0 | hz
    · rw [hl0, zero_mul] at hl
      linarith
    · exact h (sub_eq_zero.1 hz)

/-- The squared Euclidean norm of a point `v` is the sum of the squares of its two
coordinates `v.ofLp 0` and `v.ofLp 1`. -/
lemma fh_norm_sq (v : P) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- The Lagrange identity for `u` and `v`: the squared cross product plus the squared
dot product equals the product of the squared norms. -/
lemma fh_lag (u v : P) : cross u v ^ 2 + dot u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [fh_norm_sq, fh_norm_sq]
  simp only [cross, dot]
  ring

/-- Cauchy–Schwarz, upper bound: `dot u v ≤ ‖u‖ * ‖v‖` for all `u v : P`. -/
lemma fh_cs (u v : P) : dot u v ≤ ‖u‖ * ‖v‖ := by
  by_contra h
  push Not at h
  have h1 := mul_self_lt_mul_self (mul_nonneg (norm_nonneg u) (norm_nonneg v)) h
  have h2 := fh_lag u v
  nlinarith [sq_nonneg (cross u v)]

/-- Cauchy–Schwarz, lower bound: `-(‖u‖ * ‖v‖) ≤ dot u v` for all `u v : P`,
obtained by applying `fh_cs` to `u` and `-v`. -/
lemma fh_cs' (u v : P) : -(‖u‖ * ‖v‖) ≤ dot u v := by
  have h := fh_cs u (-v)
  have e : dot u (-v) = -dot u v := by simp [dot]; ring
  rw [e, norm_neg] at h
  linarith

/-- The dot product of a point with itself is its squared norm: `dot u u = ‖u‖ ^ 2`. -/
lemma fh_dot_self (u : P) : dot u u = ‖u‖ ^ 2 := by
  rw [fh_norm_sq]
  simp only [dot]
  ring

/-- The squared norm of a difference expands in terms of the dot product:
`‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * dot u v + ‖v‖ ^ 2`. -/
lemma fh_norm_sub_sq (u v : P) : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * dot u v + ‖v‖ ^ 2 := by
  rw [fh_norm_sq, fh_norm_sq, fh_norm_sq]
  simp only [dot, WithLp.ofLp_sub, Pi.sub_apply]
  ring

/-- The squared norm of a sum expands in terms of the dot product:
`‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * dot u v + ‖v‖ ^ 2`. -/
lemma fh_norm_add_sq (u v : P) : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * dot u v + ‖v‖ ^ 2 := by
  rw [fh_norm_sq, fh_norm_sq, fh_norm_sq]
  simp only [dot, WithLp.ofLp_add, Pi.add_apply]
  ring

/-- `tan` of half the angle between `V` and `G` (for `‖G‖ = R`), as a ratio of polynomials. -/
noncomputable def fh_h (G V : P) (R : ℝ) : ℝ :=
  |cross G V| / (R * ‖V‖ + dot G V)

/-- The rank of a point `z` for a robot with finish target `g` (centre `c`, `R` the radius of
`SEC/3`). -/
noncomputable def fhPhi (c g : P) (R : ℝ) (z : P) : ℝ :=
  2 * R * (R + 2) * fh_h (g - c) (z - c) R + max (R - dist z c) 0 +
    (if dist z c < R then 1 else 0) + (if z = g then 0 else 1)

lemma fh_h_nonneg {G : P} {R : ℝ} (hG : ‖G‖ = R) (V : P) : 0 ≤ fh_h G V R := by
  unfold fh_h
  apply div_nonneg (abs_nonneg _)
  have := fh_cs' G V
  rw [hG] at this
  linarith

lemma fh_h_smul (G V : P) (R : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    fh_h G (μ • V) R = fh_h G V R := by
  unfold fh_h
  have h1 : cross G (μ • V) = μ * cross G V := by
    simp only [cross, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : dot G (μ • V) = μ * dot G V := by
    simp only [dot, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2, norm_smul, Real.norm_of_nonneg hμ.le, abs_mul, abs_of_pos hμ,
    show R * (μ * ‖V‖) + μ * dot G V = μ * (R * ‖V‖ + dot G V) by ring,
    mul_div_mul_left _ _ hμ.ne']

lemma fh_h_self (G : P) (R : ℝ) : fh_h G G R = 0 := by
  unfold fh_h
  rw [show cross G G = 0 by simp only [cross]; ring, abs_zero, zero_div]

/-- Along the chord from `P` to `G` (both at distance `R` from the centre, not antipodal), `h`
drops by the fraction travelled; a move of length at least `1` lowers it by `1/(2R)`. -/
lemma fh_chord_h {G P : P} {R l : ℝ} (hR : 0 < R) (hG : ‖G‖ = R) (hP : ‖P‖ = R)
    (hden : 0 < R ^ 2 + dot G P) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hd : 1 ≤ l * ‖G - P‖) :
    fh_h G (P + l • (G - P)) R + 1 / (2 * R) ≤ fh_h G P R := by
  set Y := P + l • (G - P) with hY
  have hcr : cross G Y = (1 - l) * cross G P := by
    simp only [hY, cross, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hGG : dot G G = R ^ 2 := by rw [fh_dot_self, hG]
  have hPP : dot P P = R ^ 2 := by rw [fh_dot_self, hP]
  have hdotY : dot G Y = (1 - l) * dot G P + l * R ^ 2 := by
    rw [← hGG]
    simp only [hY, dot, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hPY : dot P Y = (1 - l) * R ^ 2 + l * dot G P := by
    rw [← hPP]
    simp only [hY, dot, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hcs : dot P Y ≤ R * ‖Y‖ := by
    have := fh_cs P Y
    rwa [hP] at this
  have hden' : R ^ 2 + dot G P ≤ R * ‖Y‖ + dot G Y := by
    rw [hdotY]
    rw [hPY] at hcs
    nlinarith
  have hhP : fh_h G P R = |cross G P| / (R ^ 2 + dot G P) := by
    unfold fh_h
    rw [hP, sq]
  have hhY : fh_h G Y R ≤ (1 - l) * (|cross G P| / (R ^ 2 + dot G P)) := by
    unfold fh_h
    rw [hcr, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - l), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg _) hden hden')
      (by linarith)
  have hdist : ‖G - P‖ ^ 2 = 2 * R ^ 2 - 2 * dot G P := by
    rw [fh_norm_sub_sq, hG, hP]
    ring
  have hlag := fh_lag G P
  rw [hG, hP] at hlag
  have hsq : (‖G - P‖ * (R ^ 2 + dot G P)) ^ 2 ≤ (2 * R * |cross G P|) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_abs, hdist]
    nlinarith [mul_nonneg (sq_nonneg (R ^ 2 - dot G P)) hden.le]
  have hlin : ‖G - P‖ * (R ^ 2 + dot G P) ≤ 2 * R * |cross G P| := by
    by_contra h
    push Not at h
    have h' := mul_self_lt_mul_self (by positivity) h
    nlinarith [hsq]
  have hkey : 1 / (2 * R) ≤ l * (|cross G P| / (R ^ 2 + dot G P)) := by
    rw [← mul_div_assoc, le_div_iff₀ hden, div_mul_eq_mul_div, one_mul,
      div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hd) hden.le, mul_nonneg hl0 (sub_nonneg.2 hlin)]
  rw [hhP]
  have e : (1 - l) * (|cross G P| / (R ^ 2 + dot G P)) =
      |cross G P| / (R ^ 2 + dot G P) - l * (|cross G P| / (R ^ 2 + dot G P)) := by ring
  linarith

lemma fhPhi_nonneg {c g : P} {R : ℝ} (hR : 0 < R) (hg : dist g c = R) (z : P) :
    0 ≤ fhPhi c g R z := by
  have hG : ‖g - c‖ = R := by rw [← dist_eq_norm]; exact hg
  unfold fhPhi
  have h1 : 0 ≤ max (R - dist z c) 0 := le_max_right _ _
  have h2 : 0 ≤ (if dist z c < R then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h3 : 0 ≤ (if z = g then (0 : ℝ) else 1) := by split_ifs <;> norm_num
  have h4 : 0 ≤ 2 * R * (R + 2) * fh_h (g - c) (z - c) R :=
    mul_nonneg (by positivity) (fh_h_nonneg hG _)
  linarith

/-- A radial move from the interior of `SED/3` towards `SEC/3` (which stops at `SEC/3` or
travels at least `1`) lowers the rank by at least `1`. -/
lemma fh_radial {c g p y : P} {R : ℝ} (hR : 0 < R) (hg : dist g c = R) (hp0 : p ≠ c)
    (hp : dist p c < R)
    (hy : y = c + (R / dist p c) • (p - c) ∨ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      1 ≤ l * dist p (c + (R / dist p c) • (p - c)) ∧
      y = p + l • (c + (R / dist p c) • (p - c) - p)) :
    fhPhi c g R y + 1 ≤ fhPhi c g R p := by
  set d := dist p c with hdd
  have hd : 0 < d := dist_pos.2 hp0
  have hpg : p ≠ g := by
    rintro rfl
    have : d = R := hdd.trans hg
    linarith
  have hgen : ∀ μ : ℝ, 0 < μ → y - c = μ • (p - c) →
      fh_h (g - c) (y - c) R = fh_h (g - c) (p - c) R ∧ dist y c = μ * d := by
    intro μ hμ hyμ
    refine ⟨by rw [hyμ, fh_h_smul _ _ _ hμ], ?_⟩
    rw [dist_eq_norm, hyμ, norm_smul, Real.norm_of_nonneg hμ.le, ← dist_eq_norm]
  have hif1 : ∀ z : P, (if z = g then (0 : ℝ) else 1) ≤ 1 := fun z => by
    split_ifs <;> norm_num
  have hif2 : ∀ x : ℝ, (if x < R then (1 : ℝ) else 0) ≤ 1 := fun x => by
    split_ifs <;> norm_num
  have hRd : 1 ≤ R / d := by rw [le_div_iff₀ hd]; linarith
  unfold fhPhi
  rw [ite_eq_right hpg, ite_eq_left hp, max_eq_left (by linarith : (0 : ℝ) ≤ R - d)]
  rcases hy with rfl | ⟨l, hl0, hl1, hl, rfl⟩
  · obtain ⟨hh, hdy⟩ := hgen (R / d) (by positivity) (by rw [add_sub_cancel_left])
    rw [hh, hdy, div_mul_cancel₀ R hd.ne', sub_self, max_self, ite_eq_right (lt_irrefl R)]
    linarith [hif1 (c + (R / d) • (p - c))]
  · have hda : dist p (c + (R / d) • (p - c)) = R - d := by
      rw [dist_comm, dist_eq_norm,
        show c + (R / d) • (p - c) - p = (R / d - 1) • (p - c) by module,
        norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R / d - 1), ← dist_eq_norm,
        ← hdd, sub_mul, div_mul_cancel₀ R hd.ne', one_mul]
    rw [hda] at hl
    have hyμ : p + l • (c + (R / d) • (p - c) - p) - c = (1 + l * (R / d - 1)) • (p - c) := by
      module
    have hμ : 0 < 1 + l * (R / d - 1) := by nlinarith
    obtain ⟨hh, hdy⟩ := hgen _ hμ hyμ
    have hμd : (1 + l * (R / d - 1)) * d = d + l * (R - d) := by
      rw [add_mul, one_mul, mul_assoc, sub_mul, div_mul_cancel₀ R hd.ne', one_mul]
    rw [hh, hdy, hμd, max_eq_left (by nlinarith)]
    linarith [hif1 (p + l • (c + (R / d) • (p - c) - p)), hif2 (d + l * (R - d))]

/-- A move along the chord from `p ∈ SEC/3` to the target `g ∈ SEC/3` (not antipodal), which
reaches `g` or travels at least `1`, lowers the rank by at least `1`. -/
lemma fh_chord {c g p y : P} {R : ℝ} (hR : 0 < R) (hg : dist g c = R)
    (hp : dist p c = R) (hpg : p ≠ g) (hden : 0 < R ^ 2 + dot (g - c) (p - c))
    (hy : y = g ∨ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ 1 ≤ l * dist p g ∧ y = p + l • (g - p)) :
    fhPhi c g R y + 1 ≤ fhPhi c g R p := by
  have hG : ‖g - c‖ = R := by rw [← dist_eq_norm]; exact hg
  have hP : ‖p - c‖ = R := by rw [← dist_eq_norm]; exact hp
  have hA : 0 ≤ 2 * R * (R + 2) := by positivity
  have hhP := fh_h_nonneg hG (p - c)
  unfold fhPhi
  rw [ite_eq_right hpg, hp, sub_self, max_self, ite_eq_right (lt_irrefl R)]
  rcases hy with rfl | ⟨l, hl0, hl1, hl, rfl⟩
  · rw [hg, sub_self, max_self, ite_eq_right (lt_irrefl R), ite_eq_left rfl, fh_h_self]
    nlinarith [mul_nonneg hA hhP]
  · have hdist : dist p g = ‖(g - c) - (p - c)‖ := by
      rw [dist_comm, dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hdist] at hl
    have hYc : p + l • (g - p) - c = (p - c) + l • ((g - c) - (p - c)) := by module
    have key := fh_chord_h hR hG hP hden hl0 hl1 hl
    rw [hYc]
    have hm : max (R - dist (p + l • (g - p)) c) 0 ≤ R :=
      max_le (by linarith [dist_nonneg (x := p + l • (g - p)) (y := c)]) hR.le
    have hA' : 2 * R * (R + 2) * (1 / (2 * R)) = R + 2 := by field_simp
    have i1 : (if dist (p + l • (g - p)) c < R then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have i2 : (if p + l • (g - p) = g then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
    have hk := mul_le_mul_of_nonneg_left key hA
    rw [mul_add, hA'] at hk
    linarith

lemma fh_choice {U : Finset P} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {x D : P} (hgs : ∀ y, genStep W Fs Cr U y = readyDest W Fs Cr U y)
    (hact : (∃ y ∈ U, InInt3 U y) ∨ ∃ y ∈ intPts U, ¬ OnFinishLine Fs U y)
    (hd : D ∈ genDest W Fs Cr U x) :
    D = x ∨ (InInt3 U x ∧ D = antiFoot U x) ∨
      (¬ InInt3 U x ∧ x ∈ intPts U ∧ ReachesFinish Fs U x ∧ D = finishTarget Fs U x) := by
  classical
  rw [genDest, hgs] at hd
  by_cases h3 : ∃ y ∈ U, InInt3 U y
  · by_cases hxi : InInt3 U x
    · exact Or.inr (Or.inl ⟨hxi, by simpa [readyDest, h3, hxi, orStay] using hd⟩)
    · exact Or.inl (by simpa [readyDest, h3, hxi, orStay] using hd)
  · have hoff := hact.resolve_left h3
    by_cases hreach : x ∈ intPts U ∧ ReachesFinish Fs U x
    · refine Or.inr (Or.inr ⟨fun hx => h3 ⟨x, (fc_int_mem hreach.1).1, hx⟩, hreach.1, hreach.2,
        by simpa [readyDest, h3, hoff, hreach, orStay] using hd⟩)
    · exact Or.inl (by simpa [readyDest, h3, hoff, hreach, orStay] using hd)

lemma rf_fh_goal {n : ℕ} {W : WalkerRule} {Fs : FinishRule} (hR : RulesOk W Fs n)
    {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg)) {t : ℕ}
    (hL : RfStart W r t) {i : Fin n} (hi : r.posAt t i ∈ intPts (cfgAt r t)) :
    dist (finGoal Fs r t i) (center (cfgAt r t)) = radius (cfgAt r t) / 3 :=
  (fr_anti (ft_radius_pos hL.2.2.1) (fc_sec_ne (ft_radius_pos hL.2.2.1)
    ((hR.finish_corr _ hL.2.1 hL.2.2.1 hL.2.2.2.2.1).2 _ hi))).1

/-- **A *Look* of an internal robot** before every internal robot is home: the new pending end
is its position, or the rank of the pending end drops by at least `1`. -/
theorem rf_fh_look_drop {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : RfStart W r t)
    (hne : ∀ s ≥ t, ¬ FinHome Fs r t s) {u : ℕ} (hu : t ≤ u) {i : Fin n}
    (hi : r.posAt t i ∈ intPts (cfgAt r t)) (hidle : (r.state u).phase i = .idle)
    (hev : r.ev u = .look i) :
    fr_pending (r.state (u + 1)) i = r.posAt u i ∨
      fhPhi (center (cfgAt r t)) (finGoal Fs r t i) (radius (cfgAt r t) / 3)
          (fr_pending (r.state (u + 1)) i) + 1 ≤
        fhPhi (center (cfgAt r t)) (finGoal Fs r t i) (radius (cfgAt r t) / 3) (r.posAt u i) := by
  classical
  obtain ⟨hcard, hv, hrd, hc, hr, hgs, -, hint, -⟩ :=
    rf_finish_run_safe hn hR hC hT r h0 hI hF hG hL hu (fun w hw _ => hne w hw)
  obtain ⟨hsed, hp0, -, hft, -⟩ := hint i hi
  have hact := fr_active hR r (hI u) hv hrd
    (fun j hj => ⟨(hint j hj).2.2.1, (hint j hj).2.2.2.1⟩) (hne u hu)
  obtain ⟨-, D, hD, τ, hpend⟩ := fh_look hT r u i hidle hev
  have hg := rf_fh_goal hR r hL hi
  have hR0 : 0 < radius (cfgAt r t) / 3 := by
    have := ft_radius_pos hL.2.2.1
    positivity
  rw [hpend]
  rcases fh_choice hgs hact hD with hDp | ⟨h3, hDa⟩ | ⟨h3, -, hreach, hDg⟩
  · left
    rw [hDp]
    exact fh_stop_self _ τ
  · right
    have h3' : dist (r.posAt u i) (center (cfgAt r t)) < radius (cfgAt r t) / 3 := by
      have h := h3
      unfold InInt3 at h
      rwa [hc, hr] at h
    have ha : antiFoot (cfgAt r u) (r.posAt u i) = center (cfgAt r t) +
        (radius (cfgAt r t) / 3 / dist (r.posAt u i) (center (cfgAt r t))) •
          (r.posAt u i - center (cfgAt r t)) := by
      unfold antiFoot
      rw [hc, hr]
    rw [hDa, ha]
    exact fh_radial hR0 hg hp0 h3' (fh_stop _ _ τ)
  · rw [hDg, hft]
    by_cases hpg : r.posAt u i = finGoal Fs r t i
    · left
      rw [← hpg]
      exact fh_stop_self _ τ
    · right
      have hpR : dist (r.posAt u i) (center (cfgAt r t)) = radius (cfgAt r t) / 3 := by
        refine le_antisymm hsed (not_lt.1 ?_)
        intro h
        apply h3
        unfold InInt3
        rwa [hc, hr]
      have hden : 0 < (radius (cfgAt r t) / 3) ^ 2 +
          dot (finGoal Fs r t i - center (cfgAt r t)) (r.posAt u i - center (cfgAt r t)) := by
        by_contra hd
        push Not at hd
        have hG' : ‖finGoal Fs r t i - center (cfgAt r t)‖ = radius (cfgAt r t) / 3 := by
          rw [← dist_eq_norm]
          exact hg
        have hP' : ‖r.posAt u i - center (cfgAt r t)‖ = radius (cfgAt r t) / 3 := by
          rw [← dist_eq_norm]
          exact hpR
        have hcs := fh_cs' (finGoal Fs r t i - center (cfgAt r t))
          (r.posAt u i - center (cfgAt r t))
        rw [hG', hP'] at hcs
        have hsum : ‖(finGoal Fs r t i - center (cfgAt r t)) +
            (r.posAt u i - center (cfgAt r t))‖ ^ 2 = 0 := by
          rw [fh_norm_add_sq, hG', hP']
          nlinarith
        have hz : (finGoal Fs r t i - center (cfgAt r t)) +
            (r.posAt u i - center (cfgAt r t)) = 0 :=
          norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsum)
        obtain ⟨z, hz', hzp⟩ := Finset.exists_mem_ne
          (show 1 < (cfgAt r u).card by rw [hcard]; omega) (r.posAt u i)
        apply hreach ((1 / 2 : ℝ) • r.posAt u i + (1 / 2 : ℝ) • finishTarget Fs (cfgAt r u)
          (r.posAt u i)) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩ z hz' hzp
        rw [hft, hc]
        have e : (1 / 2 : ℝ) • r.posAt u i + (1 / 2 : ℝ) • finGoal Fs r t i - center (cfgAt r t) =
            (1 / 2 : ℝ) • ((finGoal Fs r t i - center (cfgAt r t)) +
              (r.posAt u i - center (cfgAt r t))) := by module
        rw [e, hz, smul_zero]
        exact SameRay.zero_left _
      exact fh_chord hR0 hg hpR hpg hden (fh_stop _ _ τ)

/-- Lemma 5.3.10, termination: some time `s ≥ t` has every internal robot of `cfgAt r t` at its
finish target `F'(F(x))`. -/
theorem rf_finish_run_home {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : RfStart W r t) :
    ∃ s ≥ t, FinHome Fs r t s := by
  classical
  by_contra hne'
  have hne : ∀ s ≥ t, ¬ FinHome Fs r t s := fun s hs h => hne' ⟨s, hs, h⟩
  have safe := fun (s : ℕ) (hs : t ≤ s) =>
    rf_finish_run_safe hn hR hC hT r h0 hI hF hG hL hs (fun w hw _ => hne w hw)
  -- every robot makes finitely many non-trivial *Look*s
  have hfin : ∀ i, ∃ T, ∀ u ≥ T, ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle ∧
      fr_pending (r.state (u + 1)) i ≠ r.posAt u i) := by
    intro i
    rcases fr_partition (fr_mem r t i) with hiE | hiI
    · refine ⟨t, fun u hu hnt => hnt.2.2 ?_⟩
      obtain ⟨-, -, -, -, -, -, hext, -, -⟩ := safe (u + 1) (by omega)
      obtain ⟨hpos, hpend⟩ := hext i hiE
      have hm := (fr_pending_iff r (u + 1) i
        (show r.posAt (u + 1) i ∈ ({r.posAt t i} : Set P) from hpos)).1 hpend
      obtain ⟨-, -, -, -, -, -, hext', -, -⟩ := safe u hu
      rw [Set.mem_singleton_iff.1 hm, (hext' i hiE).1]
    · let v : ℕ → ℝ := fun u => fhPhi (center (cfgAt r t)) (finGoal Fs r t i)
        (radius (cfgAt r t) / 3) (fr_pending (r.state u) i)
      have hstep : ∀ u ≥ t, v (u + 1) ≤ v u ∧
          ((r.ev u = .look i ∧ (r.state u).phase i = .idle ∧
            fr_pending (r.state (u + 1)) i ≠ r.posAt u i) → v (u + 1) + 1 ≤ v u) := by
        intro u hu
        by_cases hfr : r.ev u = .look i ∧ (r.state u).phase i = .idle
        · have hpu := fh_pending_idle r u i hfr.2
          rcases rf_fh_look_drop hn hR hC hT r h0 hI hF hG hL hne hu hiI hfr.2 hfr.1 with h | h
          · have e : v (u + 1) = v u := by simp only [v, h, hpu]
            exact ⟨e.le, fun hnt => (hnt.2.2 h).elim⟩
          · have e : v (u + 1) + 1 ≤ v u := by simp only [v, hpu]; exact h
            exact ⟨by linarith, fun _ => e⟩
        · have heq := (fr_advance r u i hfr).2
          have e : v (u + 1) = v u := by simp only [v, heq]
          exact ⟨e.le, fun hnt => (hfr ⟨hnt.1, hnt.2.1⟩).elim⟩
      have hmono : ∀ u ≥ t, ∀ k, v (u + k) ≤ v u := by
        intro u hu k
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact le_trans (hstep (u + k) (by omega)).1 ih
      have hR0 : 0 < radius (cfgAt r t) / 3 := by
        have := ft_radius_pos hL.2.2.1
        positivity
      have hpos : ∀ u, 0 ≤ v u := fun u => fhPhi_nonneg hR0 (rf_fh_goal hR r hL hiI) _
      by_contra hall
      push Not at hall
      have hdrop : ∀ m : ℕ, ∃ u ≥ t, v u + m ≤ v t := by
        intro m
        induction m with
        | zero => exact ⟨t, le_rfl, by simp⟩
        | succ m ih =>
          obtain ⟨u, hu, hvu⟩ := ih
          obtain ⟨u', hu', hnt⟩ := hall u
          have h1 := (hstep u' (by omega)).2 hnt
          have h2 := hmono u hu (u' - u)
          rw [Nat.add_sub_cancel' hu'] at h2
          exact ⟨u' + 1, by omega, by push_cast; linarith⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (v t)
      obtain ⟨u, -, hu⟩ := hdrop m
      linarith [hpos u]
  choose T hTb using hfin
  have hNT : ∀ u ≥ t + ∑ i, T i, ∀ i, ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle ∧
      fr_pending (r.state (u + 1)) i ≠ r.posAt u i) := by
    intro u hu i
    apply hTb i u
    have := Finset.single_le_sum (f := T) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  -- after one more *Look* of each robot, nobody moves any more
  have hstable : ∀ k, ∃ ℓ ≥ t + ∑ i, T i, ∀ u ≥ ℓ,
      fr_pending (r.state u) k = r.posAt u k ∧ r.posAt u k = r.posAt ℓ k := by
    intro k
    obtain ⟨ℓ, hℓ, -, hidle⟩ := fh_looks_after r hF k (t + ∑ i, T i)
    refine ⟨ℓ, hℓ, fun u hu => ?_⟩
    induction u, hu using Nat.le_induction with
    | base => exact ⟨fh_pending_idle r ℓ k hidle, rfl⟩
    | succ u hu ih =>
      obtain ⟨hpe, hpo⟩ := ih
      by_cases hfr : r.ev u = .look k ∧ (r.state u).phase k = .idle
      · obtain ⟨hmove, -⟩ := fh_look hT r u k hfr.2 hfr.1
        have h : fr_pending (r.state (u + 1)) k = r.posAt u k := by
          by_contra h
          exact hNT u (by omega) k ⟨hfr.1, hfr.2, h⟩
        exact ⟨h.trans hmove.symm, hmove.trans hpo⟩
      · obtain ⟨hsub, heq⟩ := fr_advance r u k hfr
        have hm := hsub (fr_pos_mem r (u + 1) k)
        rw [fr_path, hpe, segment_same, Set.mem_singleton_iff] at hm
        exact ⟨by rw [heq, hpe, hm], hm.trans hpo⟩
  choose ℓ hℓ hst using hstable
  set Ts := t + ∑ i, T i + ∑ k, ℓ k with hTs
  have hℓTs : ∀ k, ℓ k ≤ Ts := fun k => by
    have := Finset.single_le_sum (f := ℓ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have hconst : ∀ u ≥ Ts, r.posAt u = r.posAt Ts := by
    intro u hu
    funext k
    exact (hst k u (le_trans (hℓTs k) hu)).2.trans (hst k Ts (hℓTs k)).2.symm
  have hcfg : ∀ u ≥ Ts, cfgAt r u = cfgAt r Ts := by
    intro u hu
    unfold cfgAt
    rw [hconst u hu]
  have htTs : t ≤ Ts := by omega
  obtain ⟨hcardS, hvS, hrdS, hcS, hrS, hgsS, hextS, hintS, -⟩ := safe Ts htTs
  have hr := ft_radius_pos hvS
  have hact := fr_active hR r (hI Ts) hvS hrdS
    (fun j hj => ⟨(hintS j hj).2.2.1, (hintS j hj).2.2.2.1⟩) (hne Ts htTs)
  -- the robot that Procedure Valid and Ready moves
  have key : ∃ j, ∀ D ∈ genDest W Fs Cr (cfgAt r Ts) (r.posAt Ts j), D ≠ r.posAt Ts j := by
    by_cases h3 : ∃ y ∈ cfgAt r Ts, InInt3 (cfgAt r Ts) y
    · obtain ⟨y, hy, hyi⟩ := h3
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      refine ⟨j, fun D hD => ?_⟩
      rw [genDest, hgsS] at hD
      have h3' : ∃ y ∈ cfgAt r Ts, InInt3 (cfgAt r Ts) y := ⟨_, hy, hyi⟩
      have hDa : D = antiFoot (cfgAt r Ts) (r.posAt Ts j) := by
        simpa [readyDest, h3', hyi, orStay] using hD
      have hj0 : r.posAt Ts j ≠ center (cfgAt r Ts) := by
        rcases fr_partition (fr_mem r t j) with hjE | hjI
        · exfalso
          have hpos := (hextS j hjE).1
          have hon := (fc_ext_mem hjE).2
          have hr0 := ft_radius_pos hL.2.2.1
          unfold InInt3 at hyi
          unfold OnSEC at hon
          rw [hpos, hcS, hrS, hon] at hyi
          linarith
        · rw [hcS]
          exact (hintS j hjI).2.1
      intro hDe
      rw [hDa] at hDe
      have h := (fr_anti hr hj0).1
      rw [hDe] at h
      unfold OnSEC3 at h
      unfold InInt3 at hyi
      linarith
    · have hoff := hact.resolve_left h3
      obtain ⟨x, hx, hxoff, hxr⟩ := hR.finish_reach _ hcardS hvS hrdS hoff
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (fc_int_mem hx).1
      refine ⟨j, fun D hD => ?_⟩
      rw [genDest, hgsS] at hD
      have hDf : D = finishTarget Fs (cfgAt r Ts) (r.posAt Ts j) := by
        simpa [readyDest, h3, hoff, hx, hxr, orStay] using hD
      intro hDe
      rw [hDf] at hDe
      apply hxoff
      have hF0 := fc_sec_ne hr ((hR.finish_corr _ hcardS hvS hrdS).2 _ hx)
      have ha := (fr_anti hr hF0).2.2
      unfold finishTarget at hDe
      rw [hDe] at ha
      exact ha.symm
  obtain ⟨j, hj⟩ := key
  obtain ⟨ℓ', hℓ', hev, hidle⟩ := fh_looks_after r hF j Ts
  obtain ⟨-, D, hD, τ, hpend⟩ := fh_look hT r ℓ' j hidle hev
  have hc := hconst ℓ' hℓ'
  rw [hcfg ℓ' hℓ', hc] at hD
  apply hNT ℓ' (by omega) j
  refine ⟨hev, hidle, ?_⟩
  rw [hpend, hc]
  exact fh_stop_ne τ (hj D hD)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
