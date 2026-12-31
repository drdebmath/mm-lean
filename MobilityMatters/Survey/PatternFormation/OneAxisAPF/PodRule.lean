module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.Cert

@[expose] public section

/-!
# Algorithm Pod, serialised: the rule (hub task 1758, split)

The rule of `pod_cert` ([Flocchini2008Arbitrary] §5.3, Algorithm Pod, serialised: one robot
moves per batch).  Notation for a finite set `S` of positions: `xL, xR` its leftmost and
rightmost abscissae (the tangent axes `K⁻, K⁺`), `ax S` the middle axis, `wd S` the width,
`yT, yB` the top and bottom ordinates, `top S` the topmost robots, `mir a` the reflection in the
vertical axis `x = a`.  Classes, checked in this order (`podKind`):

0. `wd S = 0`: all robots on one vertical axis; `LastFix`: the robot of `y`-rank `i` goes to
   `tY F S`, the affine image of the `i`-th smallest ordinate of the pattern that keeps the
   bottom and top robots; one mover (`IsLF`): the highest robot below its target, else the
   lowest robot above its target.
1. `IsMk S u`: a robot `u` of the top row on a tangent axis whose mirror image is not a robot
   (the *marker*).  If `u` is lower than `ystar S u` it rises vertically to it; otherwise the
   robot off `u`'s axis nearest to it (`IsGat`, topmost among ties) moves onto `u`'s axis below
   every robot.
2. `IsQ S u`: `u` is strictly closer to `ax S` than half of every other robot off the axis, and
   the top row of the other robots is mirror-symmetric, off the axis, of at least two robots
   (`Bsym`).  `u` moves to distance `theta` from the axis on its side, at height `ystar S u`.
3. `IsTP S u`: the robot of the top row not on a tangent, off the axis, whose mirror image is not
   a robot, farthest from the axis; it moves to its side's tangent axis at height `ystar S u`.
4. `IsBU S u`: the top row is `Bsym` and the configuration is unbalanced (`lam ≠ rho`); the
   top robot on the majority side farthest from the axis moves to that side's tangent axis at
   height `ystar S u`.
5. otherwise (only start configurations): the symmetry break.  The topmost robot `m` on the
   middle axis moves to the local East: to the `IsQ` target if the others are `Bsym`, else to the
   East tangent at height `ystar S m`.
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace Pod

/-- The point `(x, y)`. -/
noncomputable def pt (x y : ℝ) : P := WithLp.toLp 2 ![x, y]

/-- Leftmost abscissa. -/
noncomputable def xL (S : Finset P) : ℝ := if h : S.Nonempty then S.inf' h (fun p => p 0) else 0
/-- Rightmost abscissa. -/
noncomputable def xR (S : Finset P) : ℝ := if h : S.Nonempty then S.sup' h (fun p => p 0) else 0
/-- Bottom ordinate. -/
noncomputable def yB (S : Finset P) : ℝ := if h : S.Nonempty then S.inf' h (fun p => p 1) else 0
/-- Top ordinate. -/
noncomputable def yT (S : Finset P) : ℝ := if h : S.Nonempty then S.sup' h (fun p => p 1) else 0
/-- The middle vertical axis `Km`. -/
noncomputable def ax (S : Finset P) : ℝ := (xL S + xR S) / 2
/-- The width. -/
noncomputable def wd (S : Finset P) : ℝ := xR S - xL S
/-- The reflection in the vertical axis `x = a`. -/
noncomputable def mir (a : ℝ) (p : P) : P := pt (2 * a - p 0) (p 1)
/-- The topmost robots. -/
noncomputable def top (S : Finset P) : Finset P := S.filter (fun p => p 1 = yT S)
/-- `p` is on a tangent axis. -/
def OnTan (S : Finset P) (p : P) : Prop := p 0 = xL S ∨ p 0 = xR S
/-- The tangent axis on `p`'s side. -/
noncomputable def tanX (S : Finset P) (p : P) : ℝ := if ax S < p 0 then xR S else xL S
/-- The height above every other robot. -/
noncomputable def ystar (S : Finset P) (u : P) : ℝ := yT (S.erase u) + wd S
/-- Half the least distance from the axis `x = a` of a point of `X` off it. -/
noncomputable def theta (a : ℝ) (X : Finset P) : ℝ :=
  if h : (X.filter (fun p => p 0 ≠ a)).Nonempty then
    (X.filter (fun p => p 0 ≠ a)).inf' h (fun p => |p 0 - a|) / 2 else 0
/-- The top row of `X` has at least two robots, none on `x = a`, and is mirror-symmetric. -/
def Bsym (a : ℝ) (X : Finset P) : Prop :=
  2 ≤ (top X).card ∧ ∀ v ∈ top X, v 0 ≠ a ∧ mir a v ∈ X
/-- Robots strictly left of the middle axis. -/
noncomputable def lam (S : Finset P) : ℕ := (S.filter (fun p => p 0 < ax S)).card
/-- Robots strictly right of the middle axis. -/
noncomputable def rho (S : Finset P) : ℕ := (S.filter (fun p => ax S < p 0)).card

/-- The `y`-rank. -/
noncomputable def rk (S : Finset P) (p : P) : ℕ := (S.filter (fun q => q 1 < p 1)).card
/-- The `i`-th smallest ordinate of the pattern. -/
noncomputable def fy (F : Multiset P) (i : ℕ) : ℝ :=
  ((F.map (fun q => q 1)).sort (· ≤ ·)).getD i 0
/-- `FindFinalPositions2`: the target ordinate of `p` on the common axis. -/
noncomputable def tY (F : Multiset P) (S : Finset P) (p : P) : ℝ :=
  yB S + (fy F (rk S p) - fy F 0) * (yT S - yB S) / (fy F (F.card - 1) - fy F 0)

/-- The `LastFix` mover. -/
def IsLF (F : Multiset P) (S : Finset P) (r : P) : Prop :=
  r ∈ S ∧ ((r 1 < tY F S r ∧ ∀ v ∈ S, v 1 < tY F S v → v 1 ≤ r 1) ∨
    ((∀ v ∈ S, tY F S v ≤ v 1) ∧ tY F S r < r 1 ∧ ∀ v ∈ S, tY F S v < v 1 → r 1 ≤ v 1))
/-- The marker. -/
def IsMk (S : Finset P) (u : P) : Prop := u ∈ top S ∧ OnTan S u ∧ mir (ax S) u ∉ S
/-- The next robot to join the marker's axis. -/
def IsGat (S : Finset P) (u r : P) : Prop :=
  r ∈ S ∧ r 0 ≠ u 0 ∧ ∀ v ∈ S, v 0 ≠ u 0 →
    |r 0 - u 0| < |v 0 - u 0| ∨ (|r 0 - u 0| = |v 0 - u 0| ∧ v 1 ≤ r 1)
/-- A robot leaving the middle axis (continuation of the symmetry break). -/
def IsQ (S : Finset P) (u : P) : Prop :=
  u ∈ S ∧ u 0 ≠ ax S ∧ |u 0 - ax S| < theta (ax S) (S.erase u) ∧ Bsym (ax S) (S.erase u)
/-- The identifiable top robot farthest from the middle axis. -/
def IsTP (S : Finset P) (u : P) : Prop :=
  u ∈ top S ∧ ¬ OnTan S u ∧ u 0 ≠ ax S ∧ mir (ax S) u ∉ S ∧
    ∀ v ∈ top S, ¬ OnTan S v → v 0 ≠ ax S → mir (ax S) v ∉ S → |v 0 - ax S| ≤ |u 0 - ax S|
/-- The top robot of the majority side farthest from the middle axis. -/
def IsBU (S : Finset P) (u : P) : Prop :=
  Bsym (ax S) S ∧ lam S ≠ rho S ∧ u ∈ top S ∧ (lam S < rho S ↔ ax S < u 0) ∧
    ∀ v ∈ top S, (ax S < v 0 ↔ ax S < u 0) → |v 0 - ax S| ≤ |u 0 - ax S|
/-- The symmetry-break mover: the topmost robot on the middle axis. -/
def IsBrk (S : Finset P) (m : P) : Prop :=
  m ∈ S ∧ m 0 = ax S ∧ ∀ v ∈ S, v 0 = ax S → v 1 ≤ m 1

/-- The mover and its target (Algorithm Pod, serialised). -/
noncomputable def podMove (F : Multiset P) (S : Finset P) : Option (P × P) :=
  if wd S = 0 then
    if h : ∃ r, IsLF F S r then some (choose h, pt ((choose h) 0) (tY F S (choose h))) else none
  else if h : ∃ u, IsMk S u then
    if (choose h) 1 < ystar S (choose h) then
      some (choose h, pt ((choose h) 0) (ystar S (choose h)))
    else if h2 : ∃ r, IsGat S (choose h) r then
      some (choose h2, pt ((choose h) 0) (2 * yB (S.erase (choose h2)) - (choose h) 1))
    else none
  else if h : ∃ u, IsQ S u then
    some (choose h, pt (if (choose h) 0 < ax S then ax S - theta (ax S) (S.erase (choose h))
      else ax S + theta (ax S) (S.erase (choose h))) (ystar S (choose h)))
  else if h : ∃ u, IsTP S u then
    some (choose h, pt (tanX S (choose h)) (ystar S (choose h)))
  else if h : ∃ u, IsBU S u then
    some (choose h, pt (tanX S (choose h)) (ystar S (choose h)))
  else if h : ∃ m, IsBrk S m then
    some (choose h, if Bsym (ax S) (S.erase (choose h)) then
      pt (ax S + theta (ax S) (S.erase (choose h))) (ystar S (choose h))
      else pt (xR S) (ystar S (choose h)))
  else none

/-- The destination: the mover goes to its target, everybody else stays. -/
noncomputable def podDest (F : Multiset P) (S : Finset P) (p : P) : P :=
  match podMove F S with
  | some ut => if p = ut.1 then ut.2 else p
  | none => p

/-- The similarity `x ↦ s • x + a`. -/
noncomputable def aff (s : ℝ) (a : P) (x : P) : P := s • x + a

/-- Coordinatewise formula for the similarity `aff s a`: coordinate `i` of the scaled point `s • x`, shifted by `a`, is `s * x i + a i`. -/
theorem aff_apply (s : ℝ) (a x : P) (i : Fin 2) : aff s a x i = s * x i + a i := by
  simp [aff]

/-- Extensionality for points of `P`: if `p` and `q` agree in both coordinates (`0` and `1`), they are the same point. -/
theorem P_ext {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simpa

/-- The first coordinate of `pt x y` is `x`. -/
theorem pt_apply0 (x y : ℝ) : pt x y 0 = x := by simp [pt]
/-- The second coordinate of `pt x y` is `y`. -/
theorem pt_apply1 (x y : ℝ) : pt x y 1 = y := by simp [pt]

/-- For a positive scale `s` and a common shift `c`, strict order is preserved: `s * x + c < s * y + c` exactly when `x < y`. -/
theorem sc_lt {s : ℝ} (hs : 0 < s) (x y c : ℝ) : s * x + c < s * y + c ↔ x < y := by
  constructor <;> intro h <;> nlinarith
/-- For a positive scale `s` and a common shift `c`, weak order is preserved: `s * x + c ≤ s * y + c` exactly when `x ≤ y`. -/
theorem sc_le {s : ℝ} (hs : 0 < s) (x y c : ℝ) : s * x + c ≤ s * y + c ↔ x ≤ y := by
  constructor <;> intro h <;> nlinarith
/-- For a positive scale `s` and a common shift `c`, equality is preserved: `s * x + c = s * y + c` exactly when `x = y`. -/
theorem sc_eq {s : ℝ} (hs : 0 < s) (x y c : ℝ) : s * x + c = s * y + c ↔ x = y := by
  constructor
  · intro h; exact mul_left_cancel₀ hs.ne' (by linarith)
  · intro h; rw [h]
/-- For a positive scale `s`, strict order is preserved by scaling alone: `s * x < s * y` exactly when `x < y`. -/
theorem sm_lt {s : ℝ} (hs : 0 < s) (x y : ℝ) : s * x < s * y ↔ x < y := by
  constructor <;> intro h <;> nlinarith
/-- For a positive scale `s`, weak order is preserved by scaling alone: `s * x ≤ s * y` exactly when `x ≤ y`. -/
theorem sm_le {s : ℝ} (hs : 0 < s) (x y : ℝ) : s * x ≤ s * y ↔ x ≤ y := by
  constructor <;> intro h <;> nlinarith
/-- For a positive scale `s`, equality is preserved by scaling alone: `s * x = s * y` exactly when `x = y`. -/
theorem sm_eq {s : ℝ} (hs : 0 < s) (x y : ℝ) : s * x = s * y ↔ x = y := by
  constructor
  · intro h; exact mul_left_cancel₀ hs.ne' h
  · intro h; rw [h]
/-- The common shift `c` cancels in the difference, so for a positive scale `s` the distance between the shifted scaled points is `s` times `|x - y|`. -/
theorem sc_abs {s : ℝ} (hs : 0 < s) (x y c : ℝ) : |s * x + c - (s * y + c)| = s * |x - y| := by
  rw [show s * x + c - (s * y + c) = s * (x - y) by ring, abs_mul, abs_of_pos hs]

/-- For a positive scale `s`, the similarity `aff s a` (scaling by `s` followed by translation by `a`) is injective. -/
theorem aff_inj {s : ℝ} (hs : 0 < s) (a : P) : Function.Injective (aff s a) := by
  intro x y h
  have h0 : aff s a x 0 = aff s a y 0 := by rw [h]
  have h1 : aff s a x 1 = aff s a y 1 := by rw [h]
  rw [aff_apply, aff_apply] at h0 h1
  exact P_ext ((sc_eq hs _ _ _).mp h0) ((sc_eq hs _ _ _).mp h1)

/-- For a positive scale `s`, the similarity `aff s a` is surjective: every point `y` is the image of `s⁻¹ • (y - a)`, so `aff s a` has a preimage for any target. -/
theorem aff_surj {s : ℝ} (hs : 0 < s) (a y : P) : ∃ x, aff s a x = y :=
  ⟨s⁻¹ • (y - a), by simp [aff, smul_smul, hs.ne']⟩

/-- The image of the point `pt x y` under the similarity `aff s a` is the point with coordinates `s * x + a 0` and `s * y + a 1`: the similarity acts coordinatewise. -/
theorem pt_aff (s : ℝ) (a : P) (x y : ℝ) : aff s a (pt x y) = pt (s * x + a 0) (s * y + a 1) :=
  P_ext (by simp only [aff_apply, pt_apply0]) (by simp only [aff_apply, pt_apply1])

/-- Reflection commutes with the similarity `aff s a`: reflecting `aff s a v` in the vertical axis `x = s * c + a 0` gives `aff s a (mir c v)`, the similarity applied to `v` reflected in `x = c`. No positivity hypothesis on `s` is needed. -/
theorem mir_aff (s c : ℝ) (a v : P) : mir (s * c + a 0) (aff s a v) = aff s a (mir c v) :=
  P_ext (by simp only [mir, aff_apply, pt_apply0]; ring) (by simp only [mir, aff_apply, pt_apply1])

/-- For a positive scale `s`, membership in the image of `S` under `aff s a` is membership in `S`: `aff s a x ∈ S.image (aff s a)` exactly when `x ∈ S`, by injectivity of `aff s a` (`aff_inj`). -/
theorem mem_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} {x : P} :
    aff s a x ∈ S.image (aff s a) ↔ x ∈ S := (aff_inj hs a).mem_finset_image

/-- A statement `Q` holds for every point of the image `S.image f` exactly when it holds of `f v` for every `v ∈ S`, for any function `f`. -/
theorem forall_img (S : Finset P) (f : P → P) (Q : P → Prop) :
    (∀ v ∈ S.image f, Q v) ↔ ∀ v ∈ S, Q (f v) := by
  constructor
  · intro h v hv; exact h _ (Finset.mem_image_of_mem f hv)
  · intro h w hw; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw; exact h v hv

/-- Existence transfers along the positive-scale similarity `aff s a`: if `Q (aff s a x)` is equivalent to `R x` for every `x`, then some point satisfies `Q` exactly when some point of the preimage satisfies `R`, using surjectivity of `aff s a` (`aff_surj`). -/
theorem exists_img {s : ℝ} (hs : 0 < s) (a : P) (Q R : P → Prop)
    (h : ∀ x, Q (aff s a x) ↔ R x) : (∃ y, Q y) ↔ ∃ x, R x := by
  constructor
  · rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := aff_surj hs a y; exact ⟨x, (h x).mp hy⟩
  · rintro ⟨x, hx⟩; exact ⟨_, (h x).mpr hx⟩

/-- Mapping `f` over a present option `some x` gives `some (f x)`. This is the definitional unfolding of `Option.map` on `some`. -/
theorem omap (f : P × P → P × P) (x : P × P) : (some x).map f = some (f x) := rfl

/-- Least `i`-th coordinate. -/
noncomputable def lo (i : Fin 2) (S : Finset P) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun p => p i) else 0
/-- Greatest `i`-th coordinate. -/
noncomputable def hi (i : Fin 2) (S : Finset P) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun p => p i) else 0

/-- The least value of `f` on the image `Y.image (aff s a)` is `s * Y.inf' h' f' + c`, provided both `Y` and its image are nonempty and `f` pulls back affinely: `f (aff s a x) = s * f' x + c` for every `x`. The positive scale `s` preserves the order, so the minimiser maps to the minimiser. -/
theorem inf'_img {s : ℝ} (hs : 0 < s) (a : P) (Y : Finset P) (h : (Y.image (aff s a)).Nonempty)
    (h' : Y.Nonempty) (f f' : P → ℝ) (c : ℝ) (hf : ∀ x, f (aff s a x) = s * f' x + c) :
    (Y.image (aff s a)).inf' h f = s * Y.inf' h' f' + c := by
  obtain ⟨q, hq, hqe⟩ := Y.exists_mem_eq_inf' h' f'
  apply le_antisymm
  · rw [hqe, ← hf]; exact Finset.inf'_le _ (Finset.mem_image_of_mem _ hq)
  · apply Finset.le_inf'
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    rw [hf]
    have : Y.inf' h' f' ≤ f' x := Finset.inf'_le f' hx
    nlinarith

/-- The greatest value of `f` on the image `Y.image (aff s a)` is `s * Y.sup' h' f' + c`, provided both `Y` and its image are nonempty and `f` pulls back affinely: `f (aff s a x) = s * f' x + c` for every `x`. The positive scale `s` preserves the order, so the maximiser maps to the maximiser. -/
theorem sup'_img {s : ℝ} (hs : 0 < s) (a : P) (Y : Finset P) (h : (Y.image (aff s a)).Nonempty)
    (h' : Y.Nonempty) (f f' : P → ℝ) (c : ℝ) (hf : ∀ x, f (aff s a x) = s * f' x + c) :
    (Y.image (aff s a)).sup' h f = s * Y.sup' h' f' + c := by
  obtain ⟨q, hq, hqe⟩ := Y.exists_mem_eq_sup' h' f'
  apply le_antisymm
  · apply Finset.sup'_le
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    rw [hf]
    have : f' x ≤ Y.sup' h' f' := Finset.le_sup' f' hx
    nlinarith
  · rw [hqe, ← hf]; exact Finset.le_sup' _ (Finset.mem_image_of_mem _ hq)

/-- For a nonempty `S`, the least `i`-th coordinate `lo i` of the image under the positive-scale similarity `aff s a` is `s * lo i S + a i`: the affine action on coordinate `i` scales the minimum and shifts it by `a i`. -/
theorem lo_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) (i : Fin 2) :
    lo i (S.image (aff s a)) = s * lo i S + a i := by
  unfold lo
  rw [dite_eq_left (hS.image _), dite_eq_left hS]
  exact inf'_img hs a S _ hS (fun p => p i) (fun p => p i) (a i) (fun x => aff_apply s a x i)

/-- For a nonempty `S`, the greatest `i`-th coordinate `hi i` of the image under the positive-scale similarity `aff s a` is `s * hi i S + a i`: the affine action on coordinate `i` scales the maximum and shifts it by `a i`. -/
theorem hi_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) (i : Fin 2) :
    hi i (S.image (aff s a)) = s * hi i S + a i := by
  unfold hi
  rw [dite_eq_left (hS.image _), dite_eq_left hS]
  exact sup'_img hs a S _ hS (fun p => p i) (fun p => p i) (a i) (fun x => aff_apply s a x i)

/-- The least `i`-th coordinate `lo i S` is a lower bound for the `i`-th coordinate of every point `p ∈ S`, by the defining property of `Finset.inf'`. -/
theorem lo_le {S : Finset P} {p : P} (hp : p ∈ S) (i : Fin 2) : lo i S ≤ p i := by
  unfold lo; rw [dite_eq_left ⟨p, hp⟩]; exact Finset.inf'_le _ hp

/-- The greatest `i`-th coordinate `hi i S` is an upper bound for the `i`-th coordinate of every point `p ∈ S`, by the defining property of `Finset.sup'`. -/
theorem le_hi {S : Finset P} {p : P} (hp : p ∈ S) (i : Fin 2) : p i ≤ hi i S := by
  unfold hi; rw [dite_eq_left ⟨p, hp⟩]; exact Finset.le_sup' (fun q => q i) hp

/-- For a nonempty `S`, the least `i`-th coordinate `lo i S` is attained: some point `p ∈ S` has `p i = lo i S`. -/
theorem exists_lo {S : Finset P} (hS : S.Nonempty) (i : Fin 2) : ∃ p ∈ S, p i = lo i S := by
  obtain ⟨q, hq, e⟩ := S.exists_mem_eq_inf' hS (fun p => p i)
  exact ⟨q, hq, by unfold lo; rw [dite_eq_left hS, e]⟩

/-- For a nonempty `S`, the greatest `i`-th coordinate `hi i S` is attained: some point `p ∈ S` has `p i = hi i S`. -/
theorem exists_hi {S : Finset P} (hS : S.Nonempty) (i : Fin 2) : ∃ p ∈ S, p i = hi i S := by
  obtain ⟨q, hq, e⟩ := S.exists_mem_eq_sup' hS (fun p => p i)
  exact ⟨q, hq, by unfold hi; rw [dite_eq_left hS, e]⟩

/-- For a nonempty `S` and a positive scale `s`, the leftmost abscissa of the image under the similarity `aff s a` is `s * xL S + a 0`: the minimum of the first coordinate scales by `s` and shifts by `a 0` (`lo_img` at coordinate `0`). -/
theorem xL_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) :
    xL (S.image (aff s a)) = s * xL S + a 0 := lo_img hs a hS 0
/-- For a nonempty `S` and a positive scale `s`, the rightmost abscissa of the image under the similarity `aff s a` is `s * xR S + a 0`: the maximum of the first coordinate scales by `s` and shifts by `a 0` (`hi_img` at coordinate `0`). -/
theorem xR_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) :
    xR (S.image (aff s a)) = s * xR S + a 0 := hi_img hs a hS 0
/-- For a nonempty `S` and a positive scale `s`, the bottom ordinate of the image under the similarity `aff s a` is `s * yB S + a 1`: the minimum of the second coordinate scales by `s` and shifts by `a 1` (`lo_img` at coordinate `1`). -/
theorem yB_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) :
    yB (S.image (aff s a)) = s * yB S + a 1 := lo_img hs a hS 1
/-- For a nonempty `S` and a positive scale `s`, the top ordinate of the image under the similarity `aff s a` is `s * yT S + a 1`: the maximum of the second coordinate scales by `s` and shifts by `a 1` (`hi_img` at coordinate `1`). -/
theorem yT_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) :
    yT (S.image (aff s a)) = s * yT S + a 1 := hi_img hs a hS 1

/-- For a nonempty `S` and a positive scale `s`, the middle axis of the image under the similarity `aff s a` is `s * ax S + a 0`, since `ax` is the midpoint of `xL` and `xR` and both endpoints transform by `xL_img` and `xR_img`. -/
theorem ax_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) :
    ax (S.image (aff s a)) = s * ax S + a 0 := by
  unfold ax; rw [xL_img hs a hS, xR_img hs a hS]; ring

/-- For a nonempty `S` and a positive scale `s`, the width of the image under the similarity `aff s a` is `s * wd S`: the common shift `a 0` cancels in `xR - xL`, and each endpoint scales by `s` (`xL_img`, `xR_img`). -/
theorem wd_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) :
    wd (S.image (aff s a)) = s * wd S := by
  unfold wd; rw [xL_img hs a hS, xR_img hs a hS]; ring

/-- The empty configuration has width `0`: `xL ∅` and `xR ∅` both take their empty-set default `0`, so their difference is `0`. -/
theorem wd_empty : wd (∅ : Finset P) = 0 := by unfold wd xL xR; simp

/-- If `wd S ≠ 0`, then deleting any single point `c` leaves `S` nonempty: a nonzero width gives distinct leftmost and rightmost points, so at least one of them survives the deletion of `c`. -/
theorem erase_ne {S : Finset P} (hw : wd S ≠ 0) (c : P) : (S.erase c).Nonempty := by
  have hS : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact absurd (by rw [h]; exact wd_empty) hw
    · exact h
  obtain ⟨p, hp, hpe⟩ := exists_lo hS 0
  obtain ⟨q, hq, hqe⟩ := exists_hi hS 0
  have hpq : p ≠ q := by
    intro h; apply hw
    have : hi 0 S - lo 0 S = 0 := by rw [← hpe, ← hqe, h, sub_self]
    exact this
  by_cases hc : c = p
  · exact ⟨q, Finset.mem_erase.mpr ⟨by rw [hc]; exact fun h => hpq h.symm, hq⟩⟩
  · exact ⟨p, Finset.mem_erase.mpr ⟨fun h => hc h.symm, hp⟩⟩

/-- Filtering the image `S.image (aff s a)` by `Q` and filtering `S` by the pullback `R` give sets of the same cardinality, provided `Q (aff s a x) ↔ R x` for every `x`: `aff s a` is injective for a positive scale `s` (`aff_inj`), so `Finset.filter_image` and the image-cardinality formula apply. -/
theorem card_filter_img {s : ℝ} (hs : 0 < s) (a : P) (S : Finset P) (Q R : P → Prop)
    (h : ∀ x, Q (aff s a x) ↔ R x) : ((S.image (aff s a)).filter Q).card = (S.filter R).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (aff_inj hs a)]
  congr 1
  exact Finset.filter_congr (fun x _ => h x)

/-- The topmost robots of the image under the positive-scale similarity `aff s a` are exactly the images of the topmost robots of `X`: a positive scale preserves the order of the second coordinate, so `p 1 = yT X` holds exactly when `(aff s a p) 1 = yT (X.image (aff s a))`. No nonemptiness hypothesis is needed; the empty case is handled separately. -/
theorem top_img {s : ℝ} (hs : 0 < s) (a : P) (X : Finset P) :
    top (X.image (aff s a)) = (top X).image (aff s a) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp only [top, Finset.image_empty]; rfl
  · unfold top
    rw [yT_img hs a hX, Finset.filter_image]
    congr 1
    exact Finset.filter_congr (fun x _ => by rw [aff_apply]; exact sc_eq hs _ _ _)

/-- For a nonempty `S` and a positive scale `s`, a point `aff s a p` lies on a tangent axis of `S.image (aff s a)` exactly when `p` lies on a tangent axis of `S`: `OnTan` compares the first coordinate with `xL` or `xR`, both of which transform as `s * xL S + a 0` and `s * xR S + a 0`, and equality is preserved by `sc_eq`. -/
theorem OnTan_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) (p : P) :
    OnTan (S.image (aff s a)) (aff s a p) ↔ OnTan S p := by
  unfold OnTan; rw [xL_img hs a hS, xR_img hs a hS, aff_apply, sc_eq hs, sc_eq hs]

/-- For a nonempty `S` and a positive scale `s`, the tangent axis on the side of `aff s a p` for `S.image (aff s a)` is `s * tanX S p + a 0`: the branch condition `ax S < p 0` is preserved by the similarity (`ax_img` and `sc_lt`), and each branch value `xL S` or `xR S` transforms by `xL_img` or `xR_img`. -/
theorem tanX_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) (p : P) :
    tanX (S.image (aff s a)) (aff s a p) = s * tanX S p + a 0 := by
  unfold tanX; rw [ax_img hs a hS, xL_img hs a hS, xR_img hs a hS, aff_apply]
  by_cases h : ax S < p 0
  · rw [ite_eq_left ((sc_lt hs _ _ _).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((sc_lt hs _ _ _).mp h')), ite_eq_right h]

/-- For a positive scale `s`, `theta` at the image axis `s * c + a 0` of `X.image (aff s a)` is `s * theta c X`: points off the axis correspond under `aff s a`, the shift `a 0` cancels in `|p 0 - c|`, and the least such distance scales by `s`, so half of it scales by `s`. If no point of `X` is off `c`, both sides are `0`. -/
theorem theta_img {s : ℝ} (hs : 0 < s) (a : P) (X : Finset P) (c : ℝ) :
    theta (s * c + a 0) (X.image (aff s a)) = s * theta c X := by
  unfold theta
  have hf : (X.image (aff s a)).filter (fun p => p 0 ≠ s * c + a 0) =
      (X.filter (fun p => p 0 ≠ c)).image (aff s a) := by
    rw [Finset.filter_image]; congr 1
    exact Finset.filter_congr (fun x _ => by rw [aff_apply, ne_eq, ne_eq, sc_eq hs])
  rw [hf]
  by_cases hY : (X.filter (fun p => p 0 ≠ c)).Nonempty
  · rw [dite_eq_left (hY.image _), dite_eq_left hY,
      inf'_img hs a _ _ hY _ (fun p => |p 0 - c|) 0
        (fun x => by simp only [aff_apply, sc_abs hs, add_zero])]
    ring
  · rw [dite_eq_right (by
        intro h; obtain ⟨y, hy⟩ := h
        obtain ⟨x, hx, -⟩ := Finset.mem_image.mp hy; exact hY ⟨x, hx⟩), dite_eq_right hY, mul_zero]

/-- If `v ∈ X` and `v 0 ≠ c`, then `theta c X ≤ |v 0 - c| / 2`: `v` belongs to the filtered set of points of `X` off `x = c`, so the infimum of `|p 0 - c|` over that set is at most `|v 0 - c|`, and `theta c X` is half of that infimum. -/
theorem theta_le {X : Finset P} {c : ℝ} {v : P} (hv : v ∈ X) (hv0 : v 0 ≠ c) :
    theta c X ≤ |v 0 - c| / 2 := by
  unfold theta
  have hm : v ∈ X.filter (fun p => p 0 ≠ c) := Finset.mem_filter.mpr ⟨hv, hv0⟩
  rw [dite_eq_left ⟨v, hm⟩]
  have : (X.filter (fun p => p 0 ≠ c)).inf' ⟨v, hm⟩ (fun p => |p 0 - c|) ≤ |v 0 - c| :=
    Finset.inf'_le (fun p => |p 0 - c|) hm
  linarith

/-- For a positive scale `s`, `Bsym (s * c + a 0) (X.image (aff s a))` holds exactly when `Bsym c X` holds: the top row transforms by `top_img` with the same cardinality by injectivity of `aff s a`, being off the axis is preserved by `sc_eq`, and mirror symmetry is preserved since `mir_aff` conjugates reflection in `x = c` to reflection in `x = s * c + a 0`. -/
theorem Bsym_img {s : ℝ} (hs : 0 < s) (a : P) (X : Finset P) (c : ℝ) :
    Bsym (s * c + a 0) (X.image (aff s a)) ↔ Bsym c X := by
  unfold Bsym
  rw [top_img hs a X, Finset.card_image_of_injective _ (aff_inj hs a), forall_img]
  simp only [aff_apply, ne_eq, sc_eq hs, mir_aff, mem_img hs a]

/-- For a nonempty `S` and a positive scale `s`, the number of robots strictly left of the middle axis is unchanged by the similarity `aff s a`: `ax (S.image (aff s a)) = s * ax S + a 0` (`ax_img`), and `p 0 < ax S` holds exactly when `(aff s a p) 0 < ax (S.image (aff s a))` (`sc_lt`). -/
theorem lam_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) :
    lam (S.image (aff s a)) = lam S := by
  unfold lam; rw [ax_img hs a hS]
  exact card_filter_img hs a S _ _ (fun x => by rw [aff_apply]; exact sc_lt hs _ _ _)

/-- For a nonempty `S` and a positive scale `s`, the number of robots strictly right of the middle axis is unchanged by the similarity `aff s a`: `ax (S.image (aff s a)) = s * ax S + a 0` (`ax_img`), and `ax S < p 0` holds exactly when `ax (S.image (aff s a)) < (aff s a p) 0` (`sc_lt`). -/
theorem rho_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) :
    rho (S.image (aff s a)) = rho S := by
  unfold rho; rw [ax_img hs a hS]
  exact card_filter_img hs a S _ _ (fun x => by rw [aff_apply]; exact sc_lt hs _ _ _)

/-- For a positive scale `s`, the `y`-rank of `aff s a p` in `S.image (aff s a)` equals the `y`-rank of `p` in `S`: the rank counts points with a smaller second coordinate, and that comparison is preserved by the similarity (`sc_lt` on `aff_apply`). -/
theorem rk_img {s : ℝ} (hs : 0 < s) (a : P) (S : Finset P) (p : P) :
    rk (S.image (aff s a)) (aff s a p) = rk S p := by
  unfold rk
  exact card_filter_img hs a S _ _ (fun x => by rw [aff_apply, aff_apply]; exact sc_lt hs _ _ _)

/-- For a nonempty `S` and a positive scale `s`, the target ordinate of `aff s a p` for the image configuration is `s * tY F S p + a 1`: `tY` is affine in `yB`, `yT` and `rk`, and `rk_img`, `yB_img` and `yT_img` transform those by the same scaling and shift, so the interpolation scales accordingly. -/
theorem tY_img (F : Multiset P) {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty)
    (p : P) : tY F (S.image (aff s a)) (aff s a p) = s * tY F S p + a 1 := by
  unfold tY; rw [rk_img hs a, yB_img hs a hS, yT_img hs a hS]; ring

/-- For `S` nonempty and `(S.erase u)` nonempty, with a positive scale `s`, `ystar (S.image (aff s a)) (aff s a u) = s * ystar S u + a 1`: the erased image is the image of the erased set (injectivity), `yT` transforms by `yT_img` on `S.erase u`, and `wd` transforms by `wd_img` on `S`. -/
theorem ystar_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} {u : P}
    (h1 : (S.erase u).Nonempty) (hS : S.Nonempty) :
    ystar (S.image (aff s a)) (aff s a u) = s * ystar S u + a 1 := by
  unfold ystar
  rw [← Finset.image_erase (aff_inj hs a), yT_img hs a h1, wd_img hs a hS]; ring

/-- For a nonempty `S` and a positive scale `s`, `aff s a r` is a `LastFix` mover for the image configuration exactly when `r` is a `LastFix` mover for `S` with respect to the same pattern `F`: membership and the comparisons against `tY F S` are preserved by `mem_img` and `tY_img` together with `sc_lt` and `sc_le`. -/
theorem IsLF_img (F : Multiset P) {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty)
    (r : P) : IsLF F (S.image (aff s a)) (aff s a r) ↔ IsLF F S r := by
  unfold IsLF
  simp only [mem_img hs a, forall_img, tY_img F hs a hS, aff_apply, sc_lt hs, sc_le hs]

theorem IsMk_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) (u : P) :
    IsMk (S.image (aff s a)) (aff s a u) ↔ IsMk S u := by
  unfold IsMk
  simp only [top_img hs a, mem_img hs a, OnTan_img hs a hS, ax_img hs a hS, mir_aff]

theorem IsGat_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (u r : P) :
    IsGat (S.image (aff s a)) (aff s a u) (aff s a r) ↔ IsGat S u r := by
  unfold IsGat
  simp only [mem_img hs a, forall_img, aff_apply, ne_eq, sc_eq hs, sc_abs hs, sm_lt hs, sm_eq hs,
    sc_le hs]

theorem IsQ_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) (u : P) :
    IsQ (S.image (aff s a)) (aff s a u) ↔ IsQ S u := by
  unfold IsQ
  rw [← Finset.image_erase (aff_inj hs a)]
  simp only [mem_img hs a, ax_img hs a hS, aff_apply, ne_eq, sc_eq hs, sc_abs hs, theta_img hs a,
    sm_lt hs, Bsym_img hs a]

theorem IsTP_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) (u : P) :
    IsTP (S.image (aff s a)) (aff s a u) ↔ IsTP S u := by
  unfold IsTP
  simp only [top_img hs a, mem_img hs a, forall_img, OnTan_img hs a hS, ax_img hs a hS, aff_apply,
    ne_eq, sc_eq hs, mir_aff, sc_abs hs, sm_le hs]

theorem IsBU_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) (u : P) :
    IsBU (S.image (aff s a)) (aff s a u) ↔ IsBU S u := by
  unfold IsBU
  simp only [ax_img hs a hS, Bsym_img hs a, lam_img hs a hS, rho_img hs a hS, top_img hs a,
    mem_img hs a, forall_img, aff_apply, sc_lt hs, sc_abs hs, sm_le hs]

theorem IsBrk_img {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P} (hS : S.Nonempty) (m : P) :
    IsBrk (S.image (aff s a)) (aff s a m) ↔ IsBrk S m := by
  unfold IsBrk
  simp only [mem_img hs a, forall_img, ax_img hs a hS, aff_apply, sc_eq hs, sc_le hs]

theorem IsLF_unique {F : Multiset P} {S : Finset P} (hw : wd S = 0) {r r' : P}
    (h1 : IsLF F S r) (h2 : IsLF F S r') : r = r' := by
  have hx : ∀ p ∈ S, p 0 = xL S := fun p hp => by
    have h1 : xL S ≤ p 0 := lo_le hp 0
    have h2 : p 0 ≤ xR S := le_hi hp 0
    have h3 : xR S - xL S = 0 := hw
    linarith
  have hr : r ∈ S := h1.1
  have hr' : r' ∈ S := h2.1
  have hy : r 1 = r' 1 := by
    rcases h1 with ⟨-, ⟨a1, b1⟩ | ⟨c1, d1, e1⟩⟩ <;> rcases h2 with ⟨-, ⟨a2, b2⟩ | ⟨c2, d2, e2⟩⟩
    · exact le_antisymm (b2 r hr a1) (b1 r' hr' a2)
    · exfalso; linarith [c2 r hr]
    · exfalso; linarith [c1 r' hr']
    · exact le_antisymm (e1 r' hr' d2) (e2 r hr d1)
  exact P_ext (by rw [hx r hr, hx r' hr']) hy

theorem IsMk_unique {S : Finset P} {u v : P} (h1 : IsMk S u) (h2 : IsMk S v) : u = v := by
  obtain ⟨hu, hut, hum⟩ := h1
  obtain ⟨hv, hvt, -⟩ := h2
  have hu' := Finset.mem_filter.mp hu
  have hv' := Finset.mem_filter.mp hv
  have hy : u 1 = v 1 := hu'.2.trans hv'.2.symm
  by_cases hx : u 0 = v 0
  · exact P_ext hx hy
  exfalso
  have key : u 0 + v 0 = xL S + xR S → mir (ax S) u = v := fun h =>
    P_ext (by simp only [mir, pt_apply0, ax]; linarith) (by simp only [mir, pt_apply1]; exact hy)
  rcases (show u 0 = xL S ∨ u 0 = xR S from hut) with h | h <;>
    rcases (show v 0 = xL S ∨ v 0 = xR S from hvt) with h' | h'
  · exact hx (h.trans h'.symm)
  · exact hum (by rw [key (by linarith)]; exact hv'.1)
  · exact hum (by rw [key (by linarith)]; exact hv'.1)
  · exact hx (h.trans h'.symm)

theorem IsGat_unique {S : Finset P} {u r r' : P} (hu : IsMk S u) (h1 : IsGat S u r)
    (h2 : IsGat S u r') : r = r' := by
  obtain ⟨hr, hr0, hrm⟩ := h1
  obtain ⟨hr', hr'0, hr'm⟩ := h2
  have e1 := hrm r' hr' hr'0
  have e2 := hr'm r hr hr0
  have hy : r 1 = r' 1 ∧ |r 0 - u 0| = |r' 0 - u 0| := by
    rcases e1 with e1 | ⟨e1, f1⟩ <;> rcases e2 with e2 | ⟨e2, f2⟩
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact ⟨le_antisymm f2 f1, e1⟩
  have hab := hy.2
  rcases (show u 0 = xL S ∨ u 0 = xR S from hu.2.1) with h | h
  · have h3 : xL S ≤ r 0 := lo_le hr 0
    have h4 : xL S ≤ r' 0 := lo_le hr' 0
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ r 0 - u 0),
      abs_of_nonneg (by linarith : (0:ℝ) ≤ r' 0 - u 0)] at hab
    exact P_ext (by linarith) hy.1
  · have h3 : r 0 ≤ xR S := le_hi hr 0
    have h4 : r' 0 ≤ xR S := le_hi hr' 0
    rw [abs_of_nonpos (by linarith : r 0 - u 0 ≤ 0),
      abs_of_nonpos (by linarith : r' 0 - u 0 ≤ 0)] at hab
    exact P_ext (by linarith) hy.1

theorem IsQ_unique {S : Finset P} {u v : P} (h1 : IsQ S u) (h2 : IsQ S v) : u = v := by
  by_contra hne
  obtain ⟨hu, hu0, hut, -⟩ := h1
  obtain ⟨hv, hv0, hvt, -⟩ := h2
  have t1 := theta_le (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hv⟩) hv0
  have t2 := theta_le (Finset.mem_erase.mpr ⟨hne, hu⟩) hu0
  have := abs_nonneg (u 0 - ax S)
  linarith

theorem IsTP_unique {S : Finset P} {u v : P} (h1 : IsTP S u) (h2 : IsTP S v) : u = v := by
  obtain ⟨hu, hut, hu0, hum, hub⟩ := h1
  obtain ⟨hv, hvt, hv0, hvm, hvb⟩ := h2
  have e1 := hub v hv hvt hv0 hvm
  have e2 := hvb u hu hut hu0 hum
  have hu' := Finset.mem_filter.mp hu
  have hv' := Finset.mem_filter.mp hv
  have hy : u 1 = v 1 := hu'.2.trans hv'.2.symm
  rcases abs_eq_abs.mp (le_antisymm e2 e1) with h | h
  · exact P_ext (by linarith) hy
  · exfalso; apply hvm
    have : mir (ax S) v = u :=
      P_ext (by simp only [mir, pt_apply0]; linarith) (by simp only [mir, pt_apply1]; exact hy.symm)
    rw [this]; exact hu'.1

theorem IsBU_unique {S : Finset P} {u v : P} (h1 : IsBU S u) (h2 : IsBU S v) : u = v := by
  obtain ⟨-, -, hu, hus, hub⟩ := h1
  obtain ⟨-, -, hv, hvs, hvb⟩ := h2
  have hside : ax S < v 0 ↔ ax S < u 0 := hvs.symm.trans hus
  have e1 := hub v hv hside
  have e2 := hvb u hu hside.symm
  have hu' := Finset.mem_filter.mp hu
  have hv' := Finset.mem_filter.mp hv
  have hy : u 1 = v 1 := hu'.2.trans hv'.2.symm
  rcases abs_eq_abs.mp (le_antisymm e2 e1) with h | h
  · exact P_ext (by linarith) hy
  · rcases lt_trichotomy (u 0) (ax S) with h3 | h3 | h3
    · exfalso; linarith [hside.mp (by linarith)]
    · exact P_ext (by linarith) hy
    · exfalso; linarith [hside.mpr h3]

theorem IsBrk_unique {S : Finset P} {m n : P} (h1 : IsBrk S m) (h2 : IsBrk S n) : m = n := by
  obtain ⟨hm, hm0, hmb⟩ := h1
  obtain ⟨hn, hn0, hnb⟩ := h2
  exact P_ext (hm0.trans hn0.symm) (le_antisymm (hnb m hm hm0) (hmb n hn hn0))

theorem podDest_of_none {F : Multiset P} {S : Finset P} (h : podMove F S = none) (p : P) :
    podDest F S p = p := by
  simp only [podDest, h]

theorem podDest_of_some {F : Multiset P} {S : Finset P} {ut : P × P} (h : podMove F S = some ut)
    (p : P) : podDest F S p = if p = ut.1 then ut.2 else p := by
  simp only [podDest, h]

theorem podMove_img (F : Multiset P) {s : ℝ} (hs : 0 < s) (a : P) {S : Finset P}
    (hS : S.Nonempty) :
    podMove F (S.image (aff s a)) = (podMove F S).map (fun ut => (aff s a ut.1, aff s a ut.2)) := by
  have hwi := wd_img hs a hS
  unfold podMove
  by_cases hw : wd S = 0
  · have hw' : wd (S.image (aff s a)) = 0 := by rw [hwi, hw, mul_zero]
    rw [ite_eq_left hw', ite_eq_left hw]
    by_cases h : ∃ r, IsLF F S r
    · have hu := Classical.choose_spec h
      have h' : ∃ r, IsLF F (S.image (aff s a)) r := ⟨_, (IsLF_img F hs a hS _).mpr hu⟩
      have e : choose h' = aff s a (choose h) :=
        IsLF_unique hw' (Classical.choose_spec h') ((IsLF_img F hs a hS _).mpr hu)
      rw [dite_eq_left h', dite_eq_left h, e]
      simp only [omap, pt_aff, tY_img F hs a hS, aff_apply]
    · have h' : ¬ ∃ r, IsLF F (S.image (aff s a)) r := fun hh =>
        h ((exists_img hs a _ _ (fun x => IsLF_img F hs a hS x)).mp hh)
      rw [dite_eq_right h', dite_eq_right h]; rfl
  · have hw' : wd (S.image (aff s a)) ≠ 0 := by rw [hwi]; exact mul_ne_zero hs.ne' hw
    rw [ite_eq_right hw', ite_eq_right hw]
    by_cases h : ∃ u, IsMk S u
    · have hu := Classical.choose_spec h
      have h' : ∃ u, IsMk (S.image (aff s a)) u := ⟨_, (IsMk_img hs a hS _).mpr hu⟩
      have e : choose h' = aff s a (choose h) :=
        IsMk_unique (Classical.choose_spec h') ((IsMk_img hs a hS _).mpr hu)
      rw [dite_eq_left h', dite_eq_left h, e]
      have hy : aff s a (choose h) 1 < ystar (S.image (aff s a)) (aff s a (choose h)) ↔
          choose h 1 < ystar S (choose h) := by
        rw [ystar_img hs a (erase_ne hw _) hS, aff_apply]; exact sc_lt hs _ _ _
      by_cases hc : choose h 1 < ystar S (choose h)
      · rw [ite_eq_left (hy.mpr hc), ite_eq_left hc]
        simp only [omap, pt_aff, ystar_img hs a (erase_ne hw _) hS, aff_apply]
      · rw [ite_eq_right (fun h0 => hc (hy.mp h0)), ite_eq_right hc]
        by_cases h2 : ∃ r, IsGat S (choose h) r
        · have hr := Classical.choose_spec h2
          have h2' : ∃ r, IsGat (S.image (aff s a)) (aff s a (choose h)) r :=
            ⟨_, (IsGat_img hs a _ _).mpr hr⟩
          have e2 : choose h2' = aff s a (choose h2) :=
            IsGat_unique ((IsMk_img hs a hS _).mpr hu) (Classical.choose_spec h2')
              ((IsGat_img hs a _ _).mpr hr)
          rw [dite_eq_left h2', dite_eq_left h2, e2]
          have hne : (S.erase (choose h2)).Nonempty :=
            ⟨choose h, Finset.mem_erase.mpr ⟨fun h0 => hr.2.1 (congrArg (fun z : P => z 0) h0.symm),
              (Finset.mem_filter.mp hu.1).1⟩⟩
          have key : pt (aff s a (choose h) 0)
              (2 * yB ((S.image (aff s a)).erase (aff s a (choose h2))) - aff s a (choose h) 1) =
              aff s a (pt (choose h 0) (2 * yB (S.erase (choose h2)) - choose h 1)) := by
            rw [← Finset.image_erase (aff_inj hs a), yB_img hs a hne, pt_aff, aff_apply, aff_apply]
            congr 1; ring
          simp only [omap]; rw [key]
        · have h2' : ¬ ∃ r, IsGat (S.image (aff s a)) (aff s a (choose h)) r := fun hh =>
            h2 ((exists_img hs a _ _ (fun x => IsGat_img hs a _ x)).mp hh)
          rw [dite_eq_right h2', dite_eq_right h2]; rfl
    · rw [dite_eq_right (fun hh => h ((exists_img hs a _ _ (fun x => IsMk_img hs a hS x)).mp hh)),
        dite_eq_right h]
      by_cases hq : ∃ u, IsQ S u
      · have hu := Classical.choose_spec hq
        have hq' : ∃ u, IsQ (S.image (aff s a)) u := ⟨_, (IsQ_img hs a hS _).mpr hu⟩
        have e : choose hq' = aff s a (choose hq) :=
          IsQ_unique (Classical.choose_spec hq') ((IsQ_img hs a hS _).mpr hu)
        rw [dite_eq_left hq', dite_eq_left hq, e]
        have key : pt (if aff s a (choose hq) 0 < ax (S.image (aff s a)) then
              ax (S.image (aff s a)) -
                theta (ax (S.image (aff s a))) ((S.image (aff s a)).erase (aff s a (choose hq)))
            else ax (S.image (aff s a)) +
                theta (ax (S.image (aff s a))) ((S.image (aff s a)).erase (aff s a (choose hq))))
            (ystar (S.image (aff s a)) (aff s a (choose hq))) =
            aff s a (pt (if choose hq 0 < ax S then ax S - theta (ax S) (S.erase (choose hq))
              else ax S + theta (ax S) (S.erase (choose hq))) (ystar S (choose hq))) := by
          rw [← Finset.image_erase (aff_inj hs a), ax_img hs a hS, theta_img hs a,
            ystar_img hs a (erase_ne hw _) hS, pt_aff, aff_apply]
          by_cases hc : choose hq 0 < ax S
          · rw [ite_eq_left ((sc_lt hs _ _ _).mpr hc), ite_eq_left hc]; congr 1; ring
          · rw [ite_eq_right (fun h0 => hc ((sc_lt hs _ _ _).mp h0)), ite_eq_right hc]; congr 1; ring
        simp only [omap]; rw [key]
      · rw [dite_eq_right (fun hh => hq ((exists_img hs a _ _ (fun x => IsQ_img hs a hS x)).mp hh)),
          dite_eq_right hq]
        by_cases ht : ∃ u, IsTP S u
        · have hu := Classical.choose_spec ht
          have ht' : ∃ u, IsTP (S.image (aff s a)) u := ⟨_, (IsTP_img hs a hS _).mpr hu⟩
          have e : choose ht' = aff s a (choose ht) :=
            IsTP_unique (Classical.choose_spec ht') ((IsTP_img hs a hS _).mpr hu)
          rw [dite_eq_left ht', dite_eq_left ht, e]
          simp only [omap, pt_aff, tanX_img hs a hS, ystar_img hs a (erase_ne hw _) hS]
        · rw [dite_eq_right (fun hh => ht ((exists_img hs a _ _ (fun x => IsTP_img hs a hS x)).mp hh)),
            dite_eq_right ht]
          by_cases hb : ∃ u, IsBU S u
          · have hu := Classical.choose_spec hb
            have hb' : ∃ u, IsBU (S.image (aff s a)) u := ⟨_, (IsBU_img hs a hS _).mpr hu⟩
            have e : choose hb' = aff s a (choose hb) :=
              IsBU_unique (Classical.choose_spec hb') ((IsBU_img hs a hS _).mpr hu)
            rw [dite_eq_left hb', dite_eq_left hb, e]
            simp only [omap, pt_aff, tanX_img hs a hS, ystar_img hs a (erase_ne hw _) hS]
          · rw [dite_eq_right (fun hh => hb ((exists_img hs a _ _ (fun x => IsBU_img hs a hS x)).mp hh)),
              dite_eq_right hb]
            by_cases hm : ∃ m, IsBrk S m
            · have hu := Classical.choose_spec hm
              have hm' : ∃ m, IsBrk (S.image (aff s a)) m := ⟨_, (IsBrk_img hs a hS _).mpr hu⟩
              have e : choose hm' = aff s a (choose hm) :=
                IsBrk_unique (Classical.choose_spec hm') ((IsBrk_img hs a hS _).mpr hu)
              rw [dite_eq_left hm', dite_eq_left hm, e]
              have hB : Bsym (ax (S.image (aff s a))) ((S.image (aff s a)).erase (aff s a (choose hm)))
                  ↔ Bsym (ax S) (S.erase (choose hm)) := by
                rw [← Finset.image_erase (aff_inj hs a), ax_img hs a hS]; exact Bsym_img hs a _ _
              by_cases hc : Bsym (ax S) (S.erase (choose hm))
              · rw [ite_eq_left (hB.mpr hc), ite_eq_left hc]
                have key : pt (ax (S.image (aff s a)) + theta (ax (S.image (aff s a)))
                      ((S.image (aff s a)).erase (aff s a (choose hm))))
                      (ystar (S.image (aff s a)) (aff s a (choose hm))) =
                    aff s a (pt (ax S + theta (ax S) (S.erase (choose hm))) (ystar S (choose hm))) := by
                  rw [← Finset.image_erase (aff_inj hs a), ax_img hs a hS, theta_img hs a,
                    ystar_img hs a (erase_ne hw _) hS, pt_aff]
                  congr 1; ring
                simp only [omap]; rw [key]
              · rw [ite_eq_right (fun h0 => hc (hB.mp h0)), ite_eq_right hc]
                simp only [omap, pt_aff, xR_img hs a hS, ystar_img hs a (erase_ne hw _) hS]
            · rw [dite_eq_right (fun hh => hm ((exists_img hs a _ _ (fun x => IsBrk_img hs a hS x)).mp hh)),
                dite_eq_right hm]
              rfl

/-- **The rule is equivariant** under translations and positive scalings (every class and
every mover is defined by order and distance data; each mover is unique). -/
theorem podDest_equivariant (F : Multiset P) (S : Finset P) (p a : P) (s : ℝ) (hs : 0 < s) :
    podDest F (S.image (fun x => s • x + a)) (s • p + a) = s • podDest F S p + a := by
  change podDest F (S.image (aff s a)) (aff s a p) = aff s a (podDest F S p)
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h0 : ∀ T : Finset P, T = ∅ → podMove F T = none := by
      intro T hT; subst hT; unfold podMove; rw [ite_eq_left wd_empty, dite_eq_right]
      rintro ⟨r, hr, -⟩; simp at hr
    rw [Finset.image_empty, podDest_of_none (h0 _ rfl), podDest_of_none (h0 _ rfl)]
  · cases hm : podMove F S with
    | none =>
      rw [podDest_of_none hm, podDest_of_none (by rw [podMove_img F hs a hS, hm]; rfl)]
    | some ut =>
      rw [podDest_of_some hm, podDest_of_some (ut := (aff s a ut.1, aff s a ut.2))
        (by rw [podMove_img F hs a hS, hm]; rfl)]
      by_cases hp : p = ut.1 <;> simp [hp, (aff_inj hs a).eq_iff]

/-- Algorithm Pod as a one-axis rule. -/
noncomputable def podRule : OneAxisRule := ⟨podDest, podDest_equivariant⟩

/-- The class of a configuration (see the module docstring); `5` is the symmetry break. -/
noncomputable def podKind (S : Finset P) : ℕ :=
  if wd S = 0 then 0 else if ∃ u, IsMk S u then 1 else if ∃ u, IsQ S u then 2
  else if ∃ u, IsTP S u then 3 else if ∃ u, IsBU S u then 4 else 5

/-- The good configurations: distinct positions, not a symmetry break. -/
def podGood {n : ℕ} (c : Fin n → P) : Prop :=
  Function.Injective c ∧ podKind (Finset.univ.image c) ≤ 4

/-- The measure: misplaced robots on the common axis (`< n + 1`); then for the marker phase
`n + 1 +` robots off the marker's axis `+ 1` if the marker still rises (`≤ 2n + 1`); `3n + 3`
before the marker is placed, `3n + 4` while a robot leaves the middle axis. -/
noncomputable def podMeasure (F : Multiset P) {n : ℕ} (c : Fin n → P) : ℕ :=
  if podKind (Finset.univ.image c) = 0 then
    ((Finset.univ.image c).filter (fun p => p 1 ≠ tY F (Finset.univ.image c) p)).card
  else if h : ∃ u, IsMk (Finset.univ.image c) u then
    n + 1 + ((Finset.univ.image c).filter (fun p => p 0 ≠ (choose h) 0)).card +
      (if (choose h) 1 < ystar (Finset.univ.image c) (choose h) then 1 else 0)
  else if podKind (Finset.univ.image c) = 2 then 3 * n + 4 else 3 * n + 3

end Pod

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
