module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFinishAngles
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFbCwLtIff
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsSeqSurj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FbInterval
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FbSectorTrans
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FinishOrderTransport

@[expose] public section

/-!
# UCF ASYNC (#1002 B): transfer Ready, Valid and finish correspondence

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 | `finish_order_transport` | PROVED |

Proof notes. External points are fixed and internal points stay in `SED/3`, so `SED` is unchanged
(`ft_sed_super`) and so are the external points. Distinct anchored angles (`horder`, `fc_theta_inj`)
exclude co-radial images (`fb_cw_eq_of_sameRay`). A Half-disk line of the image would put the
two boundary rays among the external rays (`ft_antipodal`); a sector cannot cross them
(`fb_side`, the argument of `std_relocation_valid`). Relocation witnesses are transported with
`finish_sameSector_iff` (`fb_sector_trans`). Clockwise order from any point is a function of the
anchored strict order (`fb_cw_lt_iff`), so `g` is an `IsOrderIso`; `RulesOk.finish_stable` gives the
same finish set, and two order isomorphisms that agree at `e` agree everywhere (`fb_corr_eq`,
iterating the successor from `e`, `fb_seq_surj`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- If `z` lies between `b` and `d`, then `z` lies between `a` and `b` or between `a` and `d`. -/
theorem fb_interval {a b d z : ℝ} (h : z ∈ Set.Icc (min b d) (max b d)) :
    z ∈ Set.Icc (min a b) (max a b) ∨ z ∈ Set.Icc (min a d) (max a d) := by
  exact ucf_fb_interval h

/-- `SameSector c E` is transitive through a common point `x`: if `x` shares a sector with `y` and with `z` (anchored at `e ∈ E`), then `y` and `z` share a sector. -/
theorem fb_sector_trans {c e : P} {E : Finset P} (he : e ∈ E) {x y z : P}
    (hxy : SameSector c E x y) (hxz : SameSector c E x z) : SameSector c E y z :=
  ucf_fb_sector_trans he hxy hxz

/-- Two points other than `c` on the same ray from `c` have the same clockwise angle from `e` about `c`. -/
theorem fb_cw_eq_of_sameRay {c e a b : P} (h : SameRay ℝ (a - c) (b - c)) (ha : a ≠ c)
    (hb : b ≠ c) : cw c e a = cw c e b :=
  fot_cw_eq_of_sameRay h ha hb

/-- The clockwise order seen from `y`, read on the angles anchored at `e`. -/
theorem fb_cw_lt_iff {c e y z w : P} :
    cw c y z < cw c y w ↔
      (¬ cw c e z < cw c e y ∧ ¬ cw c e w < cw c e y ∧ cw c e z < cw c e w) ∨
      (cw c e z < cw c e y ∧ cw c e w < cw c e y ∧ cw c e z < cw c e w) ∨
      (¬ cw c e z < cw c e y ∧ cw c e w < cw c e y) := dup_fb_cw_lt_iff (e := e) (y := y) (z := z) (w := w)

/-- If `h` carries the clockwise successor on `A` to the clockwise successor on `B`, then it carries the successor sequence of `A` from `e` to that of `B` from `h e`, term by term. -/
theorem fb_seq_map {A B : Finset P} {h : P → P} {e : P} (he : e ∈ A)
    (hh : ∀ x ∈ A, h (cwNext A x) = cwNext B (h x)) (i : ℕ) :
    h (cwSeq A e i) = cwSeq B (h e) i :=
  fot_seq_map he hh i

/-- If `A` is not co-radial and `e ∈ A`, iterating the clockwise successor from `e` reaches every point of `A`. -/
theorem fb_seq_surj {A : Finset P} (hC : ¬ IsCoRadial A) {e : P} (he : e ∈ A) :
    ∀ x ∈ A, ∃ i, cwSeq A e i = x := dup_fs_seq_surj hC he

/-- Two order isomorphisms onto `B` that agree at one point agree everywhere. -/
theorem fb_corr_eq {A A' B : Finset P} (hC : ¬ IsCoRadial A) {e : P} (he : e ∈ A)
    {g h k : P → P} (hh : IsOrderIso A B h) (hg : IsOrderIso A A' g) (hk : IsOrderIso A' B k)
    (hhe : h e = k (g e)) : ∀ x ∈ A, h x = k (g x) :=
  fot_corr_eq hC he hh hg hk hhe

/-- A main sector cannot cross the boundary line of a closed half-plane through the centre that
contains `E(S)` (the argument of `std_relocation_valid`). -/
theorem fb_side {S : Finset P} (hSn : S.Nonempty) (hr : 0 < radius S) {w : P} (hw0 : w ≠ 0)
    (hE : ∀ e ∈ extPts S, cross w (e - center S) ≤ 0) {x y : P} (hxc : x ≠ center S)
    (hyc : y ≠ center S) (hx : 0 < cross w (x - center S)) (hy : cross w (y - center S) ≤ 0)
    (hsec : SameSector (center S) (extPts S) x y) : False := dup_fb_side hSn hr hw0 hE hxc hyc hx hy hsec

/-- Transport of Ready, Valid and the finish correspondence: if `g` is a bijection `S → T` that fixes the external points, moves each internal point inside `SED/3` within its sector, and preserves the clockwise order anchored at an external point `e`, then `T` has the same centre, radius and external points as `S`, is Valid and Ready, and each internal point `x` goes to an internal point `g x` with `Fs T (g x) = Fs S x`. -/
theorem finish_order_transport {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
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

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
