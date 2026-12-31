module

public import MobilityMatters.Survey.Separation.Async.SevenRowsReach

@[expose] public section

/-!
# How often a leader comes back to a good view, for starts on the rows (our revised program, seventh revision)

Hub task 7328, after task 7322.  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189), never about the printed program.  `SevenRowsReach.view_or_over_low` gives a good view of each
leader in every `2 N + 3` epochs of an open start, and so no end.  Here we count the good views.

## Results (even `n`, runs from a frame)

* `view_heads`: in a good view before the rows are reached (no `Close`) the leader is at `(b, Ξ)` or on the ray from there to the signal point of
  a follower `f` of its half, and the followers nearer than `f` are on their rows; it stays, goes to `(b, Ξ)`, goes out at its height, or goes to
  a signal point (`Heads`).  `foll_side`: a follower goes down or stays, or it is near a row that is not its own and stays near it.
* `cross_far`: the ray of a farther follower is steeper.  `Stretch.past_run`: from a good view on the ray of `f` on, the target of the leader is
  never above this ray and the nearer followers are never above their rows, as long as the start is open.
* `Stretch.return_farther`, `Stretch.climb` (item 1): after a good view and then a bad one, the next good view is on the ray of a **strictly
  farther** follower.  So the number of followers that are at least as far falls at each return.
* `Stretch.views_lt`, `views_or_close` (item 2): a leader has fewer than `n / 2` good views with a bad view between any two that follow each
  other, until the start is over or the followers are `Close`.
* `good_stretch` (a part of item 3): within `(2 n - 3) (2 N + 3)` epochs the start is over, or the followers are `Close`, or there are `2 N + 3`
  epochs in a row in which all views of both leaders are good.

What is counted are **returns**.  The number of good *Looks* is not bounded here: a leader that stands at its signal point may look again.

## Why

`cross f p` is an affine function of the place `p`: `0` at `(b, Ξ)` and on the ray of `f`, positive below or outside of the ray.  A bad view sends
the leader down or out, which makes it positive; a good view keeps it `≥ 0`, because only the signal of a nearer follower that is still on `Ξ`
lies above the ray, and the nearer followers are not above their rows any more.  On the ray of `g` it is positive only if `g` is farther than `f`.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| All statements named above | proved here |
| Even `n` and an admitted run (`Even`), `IsFrame` | hypotheses, by name |
| `Full` teams, an `OnRows` start, a follower `5/4` below `Ξ` at the time `s` | hypotheses, by name, of `views_or_close`, `good_stretch` |
| `hH`: at time `0` the heights differ by at most `H`; `hN`: `N` is so large that `N` steps of `δ / α` cover the height stated there; `hE`: the epochs | hypotheses of `good_stretch` |
| `SevenRowsNear.Reads` (only `Ξ` can be read; it follows from `Fixed`), no `Close`, no complete break; `view_heads` also no homecoming | hypotheses of `view_heads`, `foll_side`; `Stretch` contains them |
| `Stretch`: `Reads`, no `Close` and no complete break up to `T`, no homecoming from `s` on | from these hypotheses while the start is open (`stretch_of`) |
| The third case of `good_stretch` ends, so `Over` or `Close` after a stated number of epochs | not proved |
| `SevenRowsNear.rests_from_frame` with a bound counted from the frame | not treated |

A search came first; equality of numbers was tested modulo two primes, signs in floating point.  Idle `OnRows` starts, `n = 6, 8, 12, 34`: all of
about 18900 runs were over after at most 9 epochs, and no leader came back twice.  With a scheduler that steers one leader (idle starts too, but
both leaders placed inside by hand, not shown to be reached) a leader came back up to `15 = n / 2 - 2` times for `n = 34`, always on a strictly
steeper ray; `views_lt` allows no more than this.  The control, the homecomings of #7160, was found.  The theorems do not use the search.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenGoodViews

open Settle (Cells le_mix mix_le)
open SevenReturns (offs_mix offs_end offs_inj offs_out)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd Looking)
open SevenMixed (Snd)
open SevenCalls (Even)
open SevenRowGroups (colOf Fol Far Close Shows fol_iff at_col on_col sig_shift dist_inj shows_gate shows_lead foll_far fol_of sg sg_point
  part_zero offs_base ne_zero)
open SevenCalledBack (duo_of)
open SevenRowsNear (Reads OnRows shown foll_of row_low aims_start)
open SevenRowsReach (fixed_at stays_low no_home view_or_over_low)

/-! ## Rays: who is steeper -/

section rays

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b Ξ β τ : ℝ} {f g : Fin n} {p z : ℝ × ℝ}

/-- The follower `f` is in the half of the base `b`. -/
def Half (e : Fin n ≃ Fin n) (b : ℝ) (f : Fin n) : Prop := Fol e f ∧ Own b (colOf e f)

/-- The distance of the column of `f` from the base `b`. -/
def away (e : Fin n ≃ Fin n) (b : ℝ) (f : Fin n) : ℝ := |colOf e f - b|

/-- On which side of the ray of `f` the point `p` is, seen from `(b, Ξ)`: positive below or outside of the ray, negative above it, `0` on
it. -/
def cross (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (f : Fin n) (p : ℝ × ℝ) : ℝ :=
  (Ξ - p.2) * -offs b (sg e col b Ξ f).1 + offs b p.1 * (Ξ - (sg e col b Ξ f).2)

theorem ray_lt {κ i j k k' : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hκ : k ≤ κ) (hk' : 1 ≤ k') (h : i < j) : theta n κ i k < theta n κ j k' := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have κ0 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have h2 : (k : ℝ) ≤ κ := by exact_mod_cast hκ
  have h3 : (1 : ℝ) ≤ k' := by exact_mod_cast hk'
  unfold theta
  refine mul_lt_mul_of_pos_right ?_ (div_pos Real.pi_pos (mul_pos n0 κ0))
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ j - i - 1) κ0.le]

/-- The signal point of a follower in polar form; its angle grows with the distance `i`. -/
theorem polar (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Half e b f) : ∃ i : ℕ, 1 ≤ i ∧ 2 * i < n ∧ away e b f = i ∧
    offs b (sg e col b Ξ f).1 = -(Real.cos (theta n (palette col).card i (rk (palette col) (col f))) / 3) ∧
    Ξ - (sg e col b Ξ f).2 = Real.sin (theta n (palette col).card i (rk (palette col) (col f))) / 3 := by
  obtain ⟨a, s, ha, ha2, hs, hv⟩ := col_offset hb (on_col f) hf.2 (foll_far hf.1 hb)
  have hb0 := ne_zero hn hodd hb
  obtain ⟨h1, -⟩ := sg_point (col := col) (Ξ := Ξ) hn hodd hb hf.1 hf.2
  obtain ⟨t0, t1⟩ := theta_mem ha ha2 (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))
  have h4 := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  have hsg : sg e col b Ξ f = (b + s * (Real.cos (theta n (palette col).card a (rk (palette col) (col f))) / 3),
      Ξ - Real.sin (theta n (palette col).card a (rk (palette col) (col f))) / 3) := by
    unfold sg; rw [hv, sig_eval n _ b Ξ _ ha hs]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨a, ha, ha2, ?_, ?_, ?_⟩
  · unfold away
    rw [hv, show b + s * (a : ℝ) - b = s * a by ring]
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_pos ha']
    · rw [neg_one_mul, abs_neg, abs_of_pos ha']
  · rw [hsg, offs_end hb0] at h1 ⊢
    simp only at h1 ⊢
    rcases sign_cases hb0 with h | h <;> rcases hs with rfl | rfl <;> rw [h] at h1 ⊢ <;> first | (exfalso; linarith) | ring
  · rw [hsg]; ring

theorem cross_swap : cross e col b Ξ f (sg e col b Ξ g) = -cross e col b Ξ g (sg e col b Ξ f) := by unfold cross; ring

theorem cross_self : cross e col b Ξ f (sg e col b Ξ f) = 0 := by unfold cross; ring

theorem cross_base (hb : b ≠ 0) : cross e col b Ξ f (b, Ξ) = 0 := by unfold cross; rw [offs_base hb]; ring

theorem cross_mix (hb : b ≠ 0) (p z : ℝ × ℝ) (β : ℝ) :
    cross e col b Ξ f (partWay p z β) = cross e col b Ξ f p + β * (cross e col b Ξ f z - cross e col b Ξ f p) := by
  unfold cross; rw [part_fst, part_snd, offs_mix hb]; ring

theorem cross_ray (hb : b ≠ 0) (τ : ℝ) :
    cross e col b Ξ f (partWay (b, Ξ) (sg e col b Ξ g) τ) = τ * cross e col b Ξ f (sg e col b Ξ g) := by
  rw [cross_mix hb, cross_base hb]; ring

/-- **The ray of a farther follower is steeper.** -/
theorem cross_far (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Half e b f) (hg : Half e b g) (h : away e b f < away e b g) :
    0 < cross e col b Ξ f (sg e col b Ξ g) := by
  obtain ⟨i, i1, i2, ei, a1, a2⟩ := polar (col := col) (Ξ := Ξ) hn hodd hb hf
  obtain ⟨j, j1, j2, ej, b1, b2⟩ := polar (col := col) (Ξ := Ξ) hn hodd hb hg
  rw [ei, ej] at h
  have hij : i < j := by exact_mod_cast h
  have kf := rk_pos (mem_palette col f)
  have kg := rk_pos (mem_palette col g)
  have h1 := ray_lt (n := n) (by omega) kf (rk_le (palette col) (col f)) kg hij
  obtain ⟨t0, t1⟩ := theta_mem i1 i2 kf (rk_le (palette col) (col f))
  obtain ⟨t0', t1'⟩ := theta_mem j1 j2 kg (rk_le (palette col) (col g))
  have h2 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h1) (by linarith [Real.pi_pos])
  rw [Real.sin_sub] at h2
  unfold cross
  rw [a1, a2, b1, b2]
  nlinarith

theorem cross_notNear (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Half e b f) (hg : Half e b g)
    (h : ¬ away e b g < away e b f) : 0 ≤ cross e col b Ξ f (sg e col b Ξ g) := by
  rcases eq_or_lt_of_le (not_lt.1 h) with h | h
  · rw [dist_inj hn hodd hb h, cross_self]
  · exact (cross_far hn hodd hb hf hg h).le

theorem far_of_cross (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Half e b f) (hg : Half e b g)
    (h : 0 < cross e col b Ξ f (sg e col b Ξ g)) : away e b f < away e b g := by
  by_contra hno
  have := cross_notNear (col := col) (Ξ := Ξ) hn hodd hb hg hf hno
  rw [cross_swap] at this
  linarith

/-- **A way down or out does not go above a ray.** -/
theorem cross_down (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Half e b f) (hp : p.2 ≤ Ξ) (h0 : 0 ≤ cross e col b Ξ f p)
    (h1 : min (2 / 5) (offs b p.1) ≤ offs b z.1) (h2 : z.2 ≤ p.2) : 0 ≤ cross e col b Ξ f z := by
  obtain ⟨a1, a2, -⟩ := sg_point (col := col) (Ξ := Ξ) hn hodd hb hf.1 hf.2
  unfold cross at h0 ⊢
  rcases le_or_gt 0 (offs b p.1) with h | h
  · have h3 : 0 ≤ offs b z.1 := (le_min (by norm_num) h).trans h1
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg h3 (by linarith))
  · rw [min_eq_right (by linarith)] at h1
    have h3 := mul_le_mul_of_nonneg_right (show Ξ - p.2 ≤ Ξ - z.2 by linarith) (show 0 ≤ -offs b (sg e col b Ξ f).1 by linarith)
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Ξ - (sg e col b Ξ f).2 by linarith)
    linarith

/-- **A real way down or out ends strictly below the ray.** -/
theorem cross_down_lt (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Half e b f) (hp : p.2 ≤ Ξ) (h0 : 0 ≤ cross e col b Ξ f p)
    (h1 : min (2 / 5) (offs b p.1) ≤ offs b z.1) (h2 : z.2 ≤ p.2) (h3 : offs b p.1 ≠ 2 / 5 → z ≠ p) : 0 < cross e col b Ξ f z := by
  have hb0 := ne_zero hn hodd hb
  obtain ⟨a1, a2, -⟩ := sg_point (col := col) (Ξ := Ξ) hn hodd hb hf.1 hf.2
  have a1 : 0 < -offs b (sg e col b Ξ f).1 := by linarith
  have a2 : 0 < Ξ - (sg e col b Ξ f).2 := by linarith
  unfold cross at h0 ⊢
  rcases lt_or_ge 0 (offs b p.1) with h | h
  · have h4 : 0 < offs b z.1 := (lt_min (by norm_num) h).trans_le h1
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) a1.le) (mul_pos h4 a2)
  · have h5 := h3 (by linarith)
    rw [min_eq_right (by linarith)] at h1
    rcases eq_or_lt_of_le h2 with h6 | h6
    · have h7 : offs b p.1 < offs b z.1 := lt_of_le_of_ne h1 fun h7 => h5 (Prod.ext (offs_inj hb0 h7.symm) h6)
      have := mul_lt_mul_of_pos_right h7 a2
      rw [h6]; linarith
    · have h7 := mul_lt_mul_of_pos_right (show Ξ - p.2 < Ξ - z.2 by linarith) a1
      have h8 := mul_le_mul_of_nonneg_right h1 a2.le
      linarith

/-- The nearest follower of a half. -/
theorem exists_nearest (hR : SevenRowGroups.Varied e col) (hn : 5 ≤ n) (hb : Base n b) :
    ∃ f, Half e b f ∧ ∀ g, Half e b g → ¬ away e b g < away e b f := by
  obtain ⟨g₁, -, -, -, h1, -⟩ := hR.two hb ⟨0, by omega⟩
  obtain ⟨f, h2, h3⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Half e b f) (fun f => away e b f)
    ⟨g₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.1.1, h1.2⟩⟩
  exact ⟨f, (Finset.mem_filter.1 h2).2, fun g hg => not_lt.2 (h3 g (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩))⟩

end rays

/-! ## One *Look* while the rows are not reached -/

section looks

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ b Ξ v X : ℝ} {i f g : Fin n}
  {Q S R : GridView m} {s : ℝ × ℝ} {a : Fin m}

/-- A pattern of the final phase with the true colours is `Close`. -/
theorem close_of_pattern (hn : 5 ≤ n) (hc : Cells x e) (hR : ∀ f, Fol e f → (((x f).1, (x f).2 - v), col f) ∈ R)
    (hP : OnePattern n (palette col) R (Ξ - v)) : Close e col Ξ x := by
  have eo : ∀ f, off (palette col) (Ξ - v) (((x f).1, (x f).2 - v), col f) = (x f).2 - rowOf col Ξ f := fun f => by
    unfold off rowOf row; ring
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [← eo]; exact (hP.1.2.1 _ (hR f hf) (foll_of hn hc hf)).1
  · by_contra hne
    obtain ⟨b, hb, hcl, -⟩ := (hP.1.2.1 _ (hR f hf.1) (foll_of hn hc hf.1)).2 (by rw [eo]; exact sub_ne_zero.2 hne)
    obtain ⟨g, hg, hgc, hlt⟩ := hf.2 b hb
    have h1 : |(x f).1 - b| ≤ |(x g).1 - b| := hcl _ (hR g hg) (foll_of hn hc hg) hgc
    rw [at_col hn hc hf.1, at_col hn hc hg] at h1
    exact absurd hlt (not_lt.2 h1)

/-- Places of the final phase in the view of a leader are `Close`. -/
theorem close_of_final (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b i) (hV : Shows col x i v S) (hX : InFinal n (palette col) S (Ξ - v)) :
    Close e col Ξ x := by
  have eo : ∀ f, off (palette col) (Ξ - v) (((x f).1, (x f).2 - v), col f) = (x f).2 - rowOf col Ξ f := fun f => by
    unfold off rowOf row; ring
  have mem : ∀ f, Fol e f → (((x f).1, (x f).2 - v), col f) ∈ S := fun f hf =>
    shown hn hc hV hf fun h => by rw [h] at hf; exact (fol_iff hn hc).1 hf b hl.1 hl.2
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [← eo]; exact (hX.1 _ (mem f hf) (foll_of hn hc hf)).1
  · by_contra hne
    obtain ⟨-, ⟨b₁, -, -, -, -, hb, hcl, -⟩, -⟩ :=
      (hX.1 _ (mem f hf.1) (foll_of hn hc hf.1)).2 (by rw [eo]; exact sub_ne_zero.2 hne)
    obtain ⟨g, hg, hgc, hlt⟩ := hf.2 b₁ hb
    have h1 : |(x f).1 - b₁| ≤ |(x g).1 - b₁| := hcl _ (mem g hg) (foll_of hn hc hg) hgc
    rw [at_col hn hc hf.1, at_col hn hc hg] at h1
    exact absurd hlt (not_lt.2 h1)

/-- **Where a leader is in a good view before the rows are reached**: at `(b, Ξ)`, or on the ray of a follower `f` of its half, and all
followers of the half that are nearer than `f` are on their rows. -/
theorem view_place (hn : 5 ≤ n) (hc : Cells x e) (hA : Reads e col Ξ x) (hK : ¬ Close e col Ξ x) (hl : Leads x b i)
    (hV : Shows col x i v S) (hS : Sound n (palette col) S) : x i = (b, Ξ) ∨ ∃ τ f, (0 < τ ∧ τ ≤ 1) ∧ Half e b f ∧
      x i = partWay (b, Ξ) (sg e col b Ξ f) τ ∧ ∀ g, Half e b g → away e b g < away e b f → (x g).2 = rowOf col Ξ g := by
  obtain ⟨c, hcS, -⟩ := hV.all i
  obtain ⟨X, hX⟩ := id hS.2
  obtain rfl := hA.xi hV hX
  have hX := hX.resolve_right fun h => hK (close_of_final hn hc hl hV h)
  have ni : ∀ {f}, Fol e f → f ≠ i := fun {f} hf h => by rw [h] at hf; exact (fol_iff hn hc).1 hf b hl.1 hl.2
  rcases hX.2.2 b hl.1 _ hcS hl.2 with h | ⟨p, hp, q1, q2, ⟨t, t0, t1, e1, e2⟩, hr⟩
  · have h' : ((x i).1, (x i).2 - v) = (b, Ξ - v) := h
    have h1 : (x i).1 = b := congrArg Prod.fst h'
    refine .inl (Prod.ext h1 ?_)
    have h : (x i).2 - v = Ξ - v := congrArg Prod.snd h'
    show (x i).2 = Ξ
    linarith
  · obtain ⟨f, hf, hcf⟩ := hV.back p hp
    rw [hf] at q1 q2
    have h1 := fol_of hn hc hV hS q1
    have q2 : Own b (x f).1 := q2
    rw [at_col hn hc h1] at q2
    have hsg : sigOf n (palette col) b (Ξ - v) p = ((sg e col b Ξ f).1, (sg e col b Ξ f).2 - v) := by
      unfold sigOf sg
      rw [hcf ((fol_iff hn hc).1 h1) (ni h1), hf, sig_shift]
      simp only
      rw [at_col hn hc h1]
    rw [hsg] at e1 e2
    have hx : x i = partWay (b, Ξ) (sg e col b Ξ f) t := by
      refine Prod.ext ?_ ?_
      · rw [part_fst]
        have e1 : (x i).1 - b = t * ((sg e col b Ξ f).1 - b) := e1
        show (x i).1 = b + t * ((sg e col b Ξ f).1 - b)
        linarith
      · rw [part_snd]
        have e2 : (x i).2 - v - (Ξ - v) = t * ((sg e col b Ξ f).2 - v - (Ξ - v)) := e2
        show (x i).2 = Ξ + t * ((sg e col b Ξ f).2 - Ξ)
        linear_combination e2
    rcases eq_or_lt_of_le t0 with h0 | h0
    · left; rw [hx, ← h0, part_zero]
    refine .inr ⟨t, f, ⟨h0, t1⟩, ⟨h1, q2⟩, hx, fun g hg hlt => ?_⟩
    have h3 : Right (palette col) (Ξ - v) (((x g).1, (x g).2 - v), col g) := hr _ (shown hn hc hV hg.1 (ni hg.1)) (foll_of hn hc hg.1)
      (by show Own b (x g).1; rw [at_col hn hc hg.1]; exact hg.2) (by
        show |(x g).1 - b| < |p.1.1 - b|
        rw [hf]
        show |(x g).1 - b| < |(x f).1 - b|
        rw [at_col hn hc hg.1, at_col hn hc h1]; exact hlt)
    have h3 : (x g).2 - v = row (Ξ - v) (rk (palette col) (col g)) := h3
    unfold rowOf
    unfold row at h3 ⊢
    linarith

/-- Where the leader `i` may go from a good view before the rows are reached: it stays; it goes to `(b, Ξ)`; it goes out at its height; or it
goes to the signal point of a follower `h` of its half, along the ray of `h`, or from `(b, Ξ)` while `h` is still on `Ξ`. -/
def Heads (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (x : Fin n → ℝ × ℝ) (i : Fin n) (d : ℝ × ℝ) : Prop :=
  d = x i ∨ d = (b, Ξ) ∨ (offs b d.1 = 2 / 5 ∧ d.2 = (x i).2) ∨ ∃ h, Half e b h ∧ d = sg e col b Ξ h ∧
    ((x i = (b, Ξ) ∧ (x h).2 = Ξ) ∨ ∃ τ, 0 < τ ∧ x i = partWay (b, Ξ) (sg e col b Ξ h) τ)

/-- The rule SIGNAL. -/
theorem signal_heads (hn : 5 ≤ n) (hc : Cells x e)
    (hV : Shows col x i (x i).2 (insert (((x i).1, 0), a) Q)) (hS : Sound n (palette col) (insert (((x i).1, 0), a) Q))
    (hQ : Sight (lower (x i).2 x) col i Q)
    (hO : SideOK n (palette col) Q b ((x i).1, 0) (Ξ - (x i).2)) (hs : SignalStep σ n (palette col) Q b (x i).1 (Ξ - (x i).2) s) :
    Heads e col b Ξ x i (s.1, s.2 + (x i).2) := by
  have targ : ∀ q ∈ Q, Todo n (palette col) b (Ξ - (x i).2) q → ∃ f, Half e b f ∧ (x f).2 = Ξ ∧
      sigOf n (palette col) b (Ξ - (x i).2) q = ((sg e col b Ξ f).1, (sg e col b Ξ f).2 - (x i).2) := fun q hq hd => by
    have hG := (hO.1 q hq hd.1 hd.2.1).resolve_right hd.2.2
    obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
    have h1 := fol_of hn hc hV hS hd.1
    have q2 : Own b (x f).1 := hd.2.1
    rw [at_col hn hc h1] at q2
    have hG : (x f).2 - (x i).2 = Ξ - (x i).2 := hG
    refine ⟨f, ⟨h1, q2⟩, by linarith, ?_⟩
    unfold sigOf sg
    rw [sig_shift]
    show ((sig n (palette col).card b Ξ (x f).1 (rk (palette col) (col f))).1,
      (sig n (palette col).card b Ξ (x f).1 (rk (palette col) (col f))).2 - (x i).2) = _
    rw [at_col hn hc h1]
  rcases hs with ⟨⟨h1, h2⟩, ⟨-, q, hqQ, hd, -, rfl⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, q, hqQ, hd, ⟨t, t0, e1, e2⟩, rfl⟩ | ⟨-, rfl⟩⟩
  · obtain ⟨f, hf, hx, hsg⟩ := targ q hqQ hd
    refine .inr (.inr (.inr ⟨f, hf, ?_, .inl ⟨Prod.ext h1 (by show (x i).2 = Ξ; linarith), hx⟩⟩))
    rw [hsg]; simp only [sub_add_cancel]
  · exact .inl (by rw [h]; exact Prod.ext rfl (zero_add _))
  · obtain ⟨f, hf, -, hsg⟩ := targ q hqQ hd
    rw [hsg] at e1 e2 ⊢
    simp only [sub_add_cancel] at e1 e2 ⊢
    exact .inr (.inr (.inr ⟨f, hf, rfl, .inr ⟨t, t0, Prod.ext (by rw [part_fst]; show _ = b + _; linarith)
      (by rw [part_snd]; show _ = Ξ + t * ((sg e col b Ξ f).2 - Ξ); linear_combination e2)⟩⟩))
  · exact .inr (.inl (by simp only [sub_add_cancel]))

/-- **One good view of a leader before the rows are reached**: where it is and where it goes. -/
theorem view_heads (hn : 5 ≤ n) (hc : Cells x e) (hA : Reads e col Ξ x) (hK : ¬ Close e col Ξ x) (hb0 : b ≠ 0) (hl : Leads x b i)
    (hW : ¬ ∃ h, WaitX x h) (hH : ¬ ∃ H, HomeX x H) (hG : Snd col x i)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    (x i = (b, Ξ) ∨ ∃ τ f, (0 < τ ∧ τ ≤ 1) ∧ Half e b f ∧ x i = partWay (b, Ξ) (sg e col b Ξ f) τ ∧
      ∀ g, Half e b g → away e b g < away e b f → (x g).2 = rowOf col Ξ g) ∧ Heads e col b Ξ x i (s.1, s.2 + (x i).2) := by
  have hv := view_pts hQ
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 hH'⟩ hH
  · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
  · exact absurd hl.2 (h' b hl.1)
  obtain rfl := wide_unique hn hb₁ hl.1 hw₁ hl.2
  rcases hs with ⟨⟨a, -, hS⟩, hs⟩ | ⟨hno, -⟩
  swap
  · obtain ⟨a, ha, h⟩ := hG
    exact absurd ⟨a, ha, by rw [Length.sight_insert _ hQ rfl]; exact Length.sound_down _ h⟩ hno
  have hV := shows_lead hQ a
  refine ⟨view_place hn hc hA hK hl hV hS, ?_⟩
  have stay : s = ((x i).1, 0) → Heads e col b₁ Ξ x i (s.1, s.2 + (x i).2) := fun h =>
    .inl (by rw [h]; exact Prod.ext rfl (zero_add _))
  have hno : ¬ Outside b₁ (x i).1 := (hS.1 b₁ hl.1 _ (Finset.mem_insert_self _ _) hl.2).2
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb q (Finset.mem_insert_of_mem hq) hw).1
  have ownxi : ∀ {X}, (∀ q ∈ Q, Foll n q.1.1 → Own b₁ q.1.1 → Good (palette col) X q) → X = Ξ - (x i).2 := fun {X} h =>
    hA.own hl.1 (fun h => absurd hl.2 ((fol_iff hn hc).1 h b₁ hl.1)) fun g hgi _ h1 h2 => h _ (hQ.mem hgi) h1 h2
  unfold Three.LeaderStep at hs
  rw [hT] at hs
  rcases hs with ⟨-, h⟩ | ⟨-, ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨-, ⟨-, X, hj, ht⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, X, hX, ht⟩ |
    ⟨-, ⟨-, X, hX, ht⟩ | ⟨-, w, -, hB⟩⟩⟩⟩⟩
  · exact stay h
  · exfalso
    rcases hB with hB | ⟨l, hlQ, b₂, hb₂, -, hw₂, hB⟩
    · exact hno hB
    · exact (hS.1 b₂ hb₂ l (Finset.mem_insert_of_mem hlQ) hw₂).2 hB
  · obtain rfl := ownxi hj.2.1
    exact signal_heads hn hc hV hS hQ hj.2 ht
  · exact stay h
  · exfalso
    obtain rfl := hA.pattern (fun g hgi => hQ.mem hgi) hX.1.1
    exact hK (close_of_pattern hn hc (fun f hf => hQ.mem fun h => by
      rw [h] at hf; exact (fol_iff hn hc).1 hf b₁ hl.1 hl.2) hX.1.1)
  · obtain rfl := ownxi fun q hq hf _ => hX.1 q hq hf
    rcases ht with ⟨hr, ht⟩ | ⟨-, h⟩
    · have hr1 := hr.1
      rw [hT] at hr1
      exact signal_heads hn hc hV hS hQ hr1 ht
    · exact .inr (.inl (by rw [h]; simp only [sub_add_cancel]))
  · rcases hB with ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd h hno
    · rw [h]
      exact .inr (.inr (.inl ⟨offs_out hb0 _, zero_add _⟩))
    · exact absurd (not_not.1 h).1 hno

/-- **A good view does not send a leader above the ray of `f`**, if the followers of the half nearer than `f` are not above their rows. -/
theorem Heads.keeps (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hf : Half e b f) {d : ℝ × ℝ} (h : Heads e col b Ξ x i d)
    (hp : (x i).2 ≤ Ξ) (h0 : 0 ≤ cross e col b Ξ f (x i))
    (hr : ∀ g, Half e b g → away e b g < away e b f → (x g).2 ≤ rowOf col Ξ g) : d.2 ≤ Ξ ∧ 0 ≤ cross e col b Ξ f d := by
  have hb0 := ne_zero hn hodd hb
  rcases h with rfl | rfl | ⟨h1, h2⟩ | ⟨h, hh, rfl, h1⟩
  · exact ⟨hp, h0⟩
  · exact ⟨le_rfl, (cross_base hb0).ge⟩
  · exact ⟨h2.trans_le hp, cross_down hn hodd hb hf hp h0 (by rw [h1]; exact min_le_left _ _) h2.le⟩
  · refine ⟨(sg_point (col := col) (Ξ := Ξ) hn hodd hb hh.1 hh.2).2.1.le, ?_⟩
    rcases h1 with ⟨-, h1⟩ | ⟨τ, t0, h1⟩
    · refine cross_notNear hn hodd hb hf hh fun hlt => ?_
      have h2 := hr h hh hlt
      have := row_low (col := col) (Ξ := Ξ) h
      linarith
    · rw [h1, cross_ray hb0] at h0
      exact nonneg_of_mul_nonneg_right h0 t0

/-- **One *Look* of a follower before the rows are reached**: it goes down or stays, or it is near a row that is not its own and stays near
it. -/
theorem foll_side (hn : 5 ≤ n) (hc : Cells x e) (hA : Reads e col Ξ x) (hK : ¬ Close e col Ξ x) (hi : Fol e i)
    (hW : ¬ ∃ h, WaitX x h) (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    s.2 + (x i).2 ≤ (x i).2 ∨ ∃ k, k ≠ rk (palette col) (col i) ∧ |(x i).2 - row Ξ k| ≤ 1 / 4 ∧ |s.2 + (x i).2 - row Ξ k| ≤ 1 / 4 := by
  have hv := view_pts hQ
  have hu : Inner n (x i).1 := (fol_iff hn hc).1 hi
  have stay : s = ((x i).1, 0) → s.2 + (x i).2 ≤ (x i).2 := fun h => by rw [h]; exact (zero_add _).le
  rcases hs with ⟨-, H, -, ⟨-, h⟩ | ⟨h, -⟩⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h, -⟩⟩⟩
  · exact .inl (stay h)
  · exact absurd hu h
  · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
  swap
  · exact absurd hu h
  rcases hs with ⟨hg, ht⟩ | ⟨-, h⟩
  swap
  · exact .inl (stay h)
  obtain ⟨S, hV, hS⟩ := shows_gate hQ hg
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨c, hcS, -⟩ := hV.all j
    exact (hS.1 b hb _ hcS hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hqQ, hnq, X, k, -, hk0, -, h⟩ | ⟨-, h⟩⟩ |
    ⟨-, ⟨-, h⟩ | ⟨-, ⟨-, c, hcK, X, hRd, hRp⟩ | ⟨-, h⟩⟩⟩
  · left; rw [h]; show row X k + (x i).2 ≤ (x i).2; linarith
  · exact .inl (stay h)
  · exact .inl (stay h)
  · obtain rfl := hA.pattern (fun g hgi => Finset.mem_insert_of_mem (hQ.mem hgi)) hRd.1
    have hci : c ≠ col i := by
      rintro rfl
      refine hK (close_of_pattern hn hc (fun f hf => ?_) hRd.1)
      by_cases hfi : f = i
      · subst hfi; rw [sub_self]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hQ.mem hfi)
    have h1 : |0 - row (Ξ - (x i).2) (rk (palette col) c)| ≤ 1 / 4 := (hRd.1.1.2.1 _ (Finset.mem_insert_self _ _) hu.foll).1
    have hr : row (Ξ - (x i).2) (rk (palette col) c) = row Ξ (rk (palette col) c) - (x i).2 := by unfold row; ring
    have fin := fun (h : |s.2 + (x i).2 - row Ξ (rk (palette col) c)| ≤ 1 / 4) =>
      (⟨rk (palette col) c, fun h' => hci (rk_inj hcK (mem_palette col i) h'), by rw [hr] at h1; convert h1 using 2; ring, h⟩ :
        ∃ k, k ≠ rk (palette col) (col i) ∧ |(x i).2 - row Ξ k| ≤ 1 / 4 ∧ |s.2 + (x i).2 - row Ξ k| ≤ 1 / 4)
    rcases hRp with ⟨-, h⟩ | ⟨-, ⟨-, ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩
    · exact .inl (stay h)
    · refine .inr (fin ?_)
      rw [h, hr, abs_le]
      simp only
      constructor <;> linarith
    · refine .inr (fin ?_)
      rw [h, hr, abs_le]
      simp only
      constructor <;> linarith
    · exact .inl (stay h)
    · refine .inr (fin ?_)
      rw [h, hr, abs_le]
      simp only
      constructor <;> linarith
  · exact .inl (stay h)

/-- The follower `g` with place `p` and target `q` goes down, or both are near one row that is not its own. -/
def Side (col : Fin n → Fin m) (Ξ : ℝ) (g : Fin n) (p q : ℝ) : Prop :=
  q ≤ p ∨ ∃ k, k ≠ rk (palette col) (col g) ∧ |p - row Ξ k| ≤ 1 / 4 ∧ |q - row Ξ k| ≤ 1 / 4

theorem near_mix {β p q c d : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h1 : |p - c| ≤ d) (h2 : |q - c| ≤ d) : |p + β * (q - p) - c| ≤ d := by
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith [le_mix b0 b1 (show c - d ≤ p by linarith) (show c - d ≤ q by linarith)],
    by linarith [mix_le b0 b1 (show p ≤ c + d by linarith) (show q ≤ c + d by linarith)]⟩

/-- A follower that is not above its row has its target there too. -/
theorem Side.low {p q : ℝ} (h : Side col Ξ g p q) (hp : p ≤ rowOf col Ξ g) : q ≤ rowOf col Ξ g := by
  rcases h with h | ⟨k, k1, h1, h2⟩
  · exact h.trans hp
  · have h1 := abs_le.1 h1
    have h2 := abs_le.1 h2
    unfold rowOf at hp ⊢
    unfold row at *
    rcases lt_or_gt_of_ne k1 with h | h
    · have : (k : ℝ) + 1 ≤ rk (palette col) (col g) := by exact_mod_cast h
      linarith
    · have : (rk (palette col) (col g) : ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith

end looks

/-! ## The run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H : ℝ}
  {b : ℝ} {l f : Fin w.1.n} {s t T : ℕ}

/-- **The open stretch**: up to `T` the start is not over and the followers are not `Close`; from `s` on there is no homecoming; `l` is the
leader of `b`. -/
structure Stretch (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ b : ℝ) (l : Fin w.1.n)
    (s T : ℕ) : Prop where
  even : Even r α c e
  rich : SevenRowGroups.Varied e w.1.col
  fix : ∀ t ≤ T, Reads e w.1.col Ξ (placesAt r α c t)
  noWait : ∀ t ≤ T, ¬ ∃ h, WaitX (placesAt r α c t) h
  noClose : ∀ t ≤ T, ¬ Close e w.1.col Ξ (placesAt r α c t)
  noHome : ∀ t, s ≤ t → t ≤ T → ¬ ∃ H, HomeX (placesAt r α c t) H
  lead : ∀ t, Leads (placesAt r α c t) b l

/-- The followers up to `T`, as long as the start is not over and the rows are not reached. -/
theorem side_run (D : Even r α c e) (hA : ∀ t ≤ T, Reads e w.1.col Ξ (placesAt r α c t))
    (hW : ∀ t ≤ T, ¬ ∃ h, WaitX (placesAt r α c t) h) (hK : ∀ t ≤ T, ¬ Close e w.1.col Ξ (placesAt r α c t)) :
    ∀ t ≤ T, ∀ g, Fol e g → Side w.1.col Ξ g (placesAt r α c t g).2 (aimsAt r α c t g).2 := by
  intro t
  induction t with
  | zero => intro _ g _; rw [aims_start D]; exact .inl le_rfl
  | succ t ih =>
    intro ht g hg
    rcases D.event t g with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
    · rw [e1, e2, part_snd]
      rcases ih (by omega) g hg with h | ⟨k, k1, h1, h2⟩
      · exact .inl (le_mix b0 b1 h le_rfl)
      · exact .inr ⟨k, k1, near_mix b0 b1 h1 h2, h2⟩
    · rw [e1, hz, part_snd]
      rcases foll_side D.n5 (D.cells t) (hA t (by omega)) (hK t (by omega)) hg (hW t (by omega)) hQ hd with h | ⟨k, k1, h1, h2⟩
      · exact .inl (mix_le b0 b1 le_rfl h)
      · exact .inr ⟨k, k1, h1, near_mix b0 b1 h1 h2⟩

/-- **The memory of a good view on the ray of `f`**: the target of the leader is not above `Ξ` and not above the ray of `f`, and the followers
of the half that are nearer than `f` are not above their rows. -/
def Past (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ b : ℝ) (l : Fin w.1.n) (f : Fin w.1.n)
    (t : ℕ) : Prop :=
  ((aimsAt r α c t l).2 ≤ Ξ ∧ 0 ≤ cross e w.1.col b Ξ f (aimsAt r α c t l)) ∧
    ∀ g, Half e b g → away e b g < away e b f → (placesAt r α c t g).2 ≤ rowOf w.1.col Ξ g

/-- The leader `l` has a good view at `t`. -/
def GoodLook (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (l : Fin w.1.n) : Prop :=
  r.Looks t l ∧ Snd w.1.col (placesAt r α c t) l

/-- The leader `l` has a bad view at `t`. -/
def BadLook (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (l : Fin w.1.n) : Prop :=
  r.Looks t l ∧ ¬ Snd w.1.col (placesAt r α c t) l

namespace Stretch

variable (O : Stretch r α c e Ξ b l s T)

include O

theorem later {s' T' : ℕ} (h : s ≤ s') (h' : T' ≤ T) : Stretch r α c e Ξ b l s' T' :=
  ⟨O.even, O.rich, fun t ht => O.fix t (ht.trans h'), fun t ht => O.noWait t (ht.trans h'), fun t ht => O.noClose t (ht.trans h'),
    fun t h1 h2 => O.noHome t (h.trans h1) (h2.trans h'), O.lead⟩

theorem base : Base w.1.n b := (O.lead 0).1

/-- Followers that are not above their rows stay so. -/
theorem low_step (ht : t < T) {g : Fin w.1.n} (hg : Fol e g) (h : (placesAt r α c t g).2 ≤ rowOf w.1.col Ξ g) :
    (placesAt r α c (t + 1) g).2 ≤ rowOf w.1.col Ξ g := by
  rcases O.even.event t g with ⟨β, b0, b1, e1, -⟩ | hL
  · rw [e1, part_snd]
    exact mix_le b0 b1 h ((side_run O.even O.fix O.noWait O.noClose t ht.le g hg).low h)
  · rw [hL.1]; exact h

theorem idle (h : ¬ r.Looks t l) : aimsAt r α c (t + 1) l = aimsAt r α c t l := by
  have : aimAt r (t + 1) l = aimAt r t l := by_contra fun h' => h (SevenMixed.looks_of_change O.even.adm h')
  unfold aimsAt shape
  rw [this]

theorem looking (h : r.Looks t l) : Looking r α c t l :=
  (SevenOver.unit_event O.even.pos O.even.adm O.even.n5 O.even.two (O.even.stay t).framed).2.2 l h

/-- **A bad view**: the leader was at its target and goes down or out, to another point. -/
theorem bad_goes (h1 : s ≤ t) (h2 : t < T) (h : BadLook r α c t l) : aimsAt r α c t l = placesAt r α c t l ∧
    min (2 / 5) (offs b (placesAt r α c t l).1) ≤ offs b (aimsAt r α c (t + 1) l).1 ∧
    (aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c t l).2 ∧
    (offs b (placesAt r α c t l).1 ≠ 2 / 5 → aimsAt r α c (t + 1) l ≠ placesAt r α c t l) := by
  have hx := (O.even.stay t).framed.inj O.even.n5
  obtain ⟨z, hz⟩ := (run_event O.even.adm (fun a b e => hx (congrArg (fun q : P => q 0) e))).2 l h.1
  obtain ⟨a1, a2, a3, a4⟩ := SevenReturns.look_goes O.even.pos O.even.n5 O.even.two (O.even.stay t) (O.lead t) (O.even.ne0 O.base) hz
    fun h' => (SevenMixed.Duo.sees_iff.1 h').elim (O.noHome t h1 h2.le) h.2
  exact ⟨a1, a2, a3, a4 fun h' => O.noWait t h2.le (SevenMixed.wait_x.1 h')⟩

/-- **A good view**: where the leader is and where it goes. -/
theorem good_goes (h1 : s ≤ t) (h2 : t < T) (h : GoodLook r α c t l) : aimsAt r α c t l = placesAt r α c t l ∧
    (placesAt r α c t l = (b, Ξ) ∨ ∃ τ f, (0 < τ ∧ τ ≤ 1) ∧ Half e b f ∧ placesAt r α c t l = partWay (b, Ξ) (sg e w.1.col b Ξ f) τ ∧
      ∀ g, Half e b g → away e b g < away e b f → (placesAt r α c t g).2 = rowOf w.1.col Ξ g) ∧
    ∃ β d, 0 ≤ β ∧ β ≤ 1 ∧ aimsAt r α c (t + 1) l = partWay (placesAt r α c t l) d β ∧ Heads e w.1.col b Ξ (placesAt r α c t) l d := by
  obtain ⟨-, e2, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩ := O.looking h.1
  obtain ⟨a1, a2⟩ := view_heads O.even.n5 (O.even.cells t) (O.fix t h2.le) (O.noClose t h2.le) (O.even.ne0 O.base) (O.lead t)
    (O.noWait t h2.le) (O.noHome t h1 h2.le) h.2 hQ hd
  exact ⟨e2, a1, β, _, b0, b1, hz, a2⟩

/-- A good view keeps the memory of the ray of `f`. -/
theorem keep (h1 : s ≤ t) (h2 : t < T) (h : GoodLook r α c t l) (hf : Half e b f)
    (hp : (placesAt r α c t l).2 ≤ Ξ) (h0 : 0 ≤ cross e w.1.col b Ξ f (placesAt r α c t l))
    (hr : ∀ g, Half e b g → away e b g < away e b f → (placesAt r α c t g).2 ≤ rowOf w.1.col Ξ g) : Past r α c e Ξ b l f (t + 1) := by
  obtain ⟨-, -, β, d, b0, b1, hz, hd⟩ := O.good_goes h1 h2 h
  obtain ⟨d1, d2⟩ := hd.keeps O.even.n5 O.even.even O.base hf hp h0 hr
  refine ⟨?_, fun g hg hlt => O.low_step h2 hg.1 (hr g hg hlt)⟩
  rw [hz, cross_mix (O.even.ne0 O.base), part_snd]
  exact ⟨mix_le b0 b1 hp d1, le_mix b0 b1 h0 d2⟩

/-- After a bad view the target is strictly below the ray of `f`. -/
theorem bad_step (h1 : s ≤ t) (h2 : t < T) (hf : Half e b f) (h : BadLook r α c t l) (hP : Past r α c e Ξ b l f t) :
    Past r α c e Ξ b l f (t + 1) ∧ 0 < cross e w.1.col b Ξ f (aimsAt r α c (t + 1) l) := by
  obtain ⟨a1, a2, a3, a4⟩ := O.bad_goes h1 h2 h
  obtain ⟨⟨p1, p2⟩, p3⟩ := hP
  rw [a1] at p1 p2
  have h3 := cross_down_lt O.even.n5 O.even.even O.base hf p1 p2 a2 a3 a4
  exact ⟨⟨⟨a3.trans p1, h3.le⟩, fun g hg hlt => O.low_step h2 hg.1 (p3 g hg hlt)⟩, h3⟩

theorem past_step (h1 : s ≤ t) (h2 : t < T) (hf : Half e b f) (hP : Past r α c e Ξ b l f t) : Past r α c e Ξ b l f (t + 1) := by
  by_cases hk : r.Looks t l
  · by_cases hG : Snd w.1.col (placesAt r α c t) l
    · obtain ⟨⟨p1, p2⟩, p3⟩ := hP
      rw [(O.good_goes h1 h2 ⟨hk, hG⟩).1] at p1 p2
      exact O.keep h1 h2 ⟨hk, hG⟩ hf p1 p2 p3
    · exact (O.bad_step h1 h2 hf ⟨hk, hG⟩ hP).1
  · refine ⟨?_, fun g hg hlt => O.low_step h2 hg.1 (hP.2 g hg hlt)⟩
    rw [O.idle hk]; exact hP.1

theorem past_run (hf : Half e b f) (h1 : s ≤ t) (hP : Past r α c e Ξ b l f t) {u : ℕ} (hu : t ≤ u) : u ≤ T → Past r α c e Ξ b l f u := by
  induction u, hu using Nat.le_induction with
  | base => exact fun _ => hP
  | succ u hu ih => exact fun h => O.past_step (by omega) (by omega) hf (ih (by omega))

/-- **Every good view starts a memory**: on the ray of a follower, or at `(b, Ξ)` with the nearest follower. -/
theorem good_starts (h1 : s ≤ t) (h2 : t < T) (h : GoodLook r α c t l) : ∃ f, Half e b f ∧ Past r α c e Ξ b l f (t + 1) ∧
    (placesAt r α c t l = (b, Ξ) ∨ ∃ τ, 0 < τ ∧ placesAt r α c t l = partWay (b, Ξ) (sg e w.1.col b Ξ f) τ) := by
  have hb0 := O.even.ne0 O.base
  rcases (O.good_goes h1 h2 h).2.1 with h3 | ⟨τ, f, ⟨t0, -⟩, hf, h3, h4⟩
  · obtain ⟨f, hf, hn⟩ := exists_nearest O.rich O.even.n5 O.base
    exact ⟨f, hf, O.keep h1 h2 h hf (by rw [h3]) (by rw [h3, cross_base hb0]) fun g hg hlt => absurd hlt (hn g hg), .inl h3⟩
  · refine ⟨f, hf, O.keep h1 h2 h hf ?_ (by rw [h3, cross_ray hb0, cross_self, mul_zero]) fun g hg hlt => (h4 g hg hlt).le, .inr ⟨τ, t0, h3⟩⟩
    have := (sg_point (col := w.1.col) (Ξ := Ξ) O.even.n5 O.even.even O.base hf.1 hf.2).2.1
    rw [h3, part_snd]
    show Ξ + τ * ((sg e w.1.col b Ξ f).2 - Ξ) ≤ Ξ
    nlinarith

/-- **The return is on the ray of a farther follower.**  If the target is strictly below the ray of `f`, then the next good view of the leader is
on the ray of a follower that is farther from the base than `f`. -/
theorem return_farther (h1 : s ≤ t) (h2 : t < T) (h : GoodLook r α c t l) (hf : Half e b f)
    (h0 : 0 < cross e w.1.col b Ξ f (aimsAt r α c t l)) : ∃ g, Half e b g ∧ away e b f < away e b g ∧ Past r α c e Ξ b l g (t + 1) ∧
      ∃ τ, 0 < τ ∧ placesAt r α c t l = partWay (b, Ξ) (sg e w.1.col b Ξ g) τ := by
  have hb0 := O.even.ne0 O.base
  obtain ⟨g, hg, hP, h3⟩ := O.good_starts h1 h2 h
  rw [(O.good_goes h1 h2 h).1] at h0
  rcases h3 with h3 | ⟨τ, t0, h3⟩
  · rw [h3, cross_base hb0] at h0; exact absurd h0 (lt_irrefl _)
  · refine ⟨g, hg, far_of_cross (col := w.1.col) (Ξ := Ξ) O.even.n5 O.even.even O.base hf hg ?_, hP, τ, t0, h3⟩
    rw [h3, cross_ray hb0] at h0
    exact (mul_pos_iff_of_pos_left t0).1 h0

/-- **From a good view over a bad one to a good one**: the followers of the ray get farther away. -/
theorem climb {a v u : ℕ} (ha : s ≤ a) (hav : a ≤ v) (hvu : v < u) (hu : u < T) (hf : Half e b f) (hP : Past r α c e Ξ b l f a)
    (hv : BadLook r α c v l) (hg : GoodLook r α c u l) : ∃ g, Half e b g ∧ away e b f < away e b g ∧ Past r α c e Ξ b l g (u + 1) := by
  have h1 := O.bad_step (by omega) (by omega) hf hv (O.past_run hf ha hP hav (by omega))
  have key : ∀ t, v + 1 ≤ t → t ≤ u → (Past r α c e Ξ b l f t ∧ 0 < cross e w.1.col b Ξ f (aimsAt r α c t l)) ∨
      ∃ g, Half e b g ∧ away e b f < away e b g ∧ Past r α c e Ξ b l g t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl h1
    | succ t ht ih =>
      intro htu
      rcases ih (by omega) with ⟨h2, h3⟩ | ⟨g, h2, h3, h4⟩
      · by_cases hk : r.Looks t l
        · by_cases hG : Snd w.1.col (placesAt r α c t) l
          · obtain ⟨g, a1, a2, a3, -⟩ := O.return_farther (by omega) (by omega) ⟨hk, hG⟩ hf h3
            exact .inr ⟨g, a1, a2, a3⟩
          · exact .inl (O.bad_step (by omega) (by omega) hf ⟨hk, hG⟩ h2)
        · refine .inl ⟨O.past_step (by omega) (by omega) hf h2, ?_⟩
          rw [O.idle hk]; exact h3
      · exact .inr ⟨g, h2, h3, O.past_step (by omega) (by omega) h2 h4⟩
  rcases key u (by omega) le_rfl with ⟨-, h3⟩ | ⟨g, h2, h3, h4⟩
  · obtain ⟨g, a1, a2, a3, -⟩ := O.return_farther (by omega) hu hg hf h3
    exact ⟨g, a1, a2, a3⟩
  · exact ⟨g, h2, h3, O.past_step (by omega) hu h2 h4⟩

/-- **The bound**: a leader has fewer than `n / 2` good views with a bad view between any two that follow each other. -/
theorem views_lt {k : ℕ} {u v : ℕ → ℕ} (hu : ∀ i < k, s ≤ u i ∧ u i < T ∧ GoodLook r α c (u i) l)
    (hv : ∀ i, i + 1 < k → u i < v i ∧ v i < u (i + 1) ∧ BadLook r α c (v i) l) : 2 * k < w.1.n := by
  have hn := O.even.n5
  have key : ∀ j < k, ∃ f, Half e b f ∧ (j : ℝ) + 1 ≤ away e b f ∧ Past r α c e Ξ b l f (u j + 1) := fun j => by
    induction j with
    | zero =>
      intro h
      obtain ⟨a1, a2, a3⟩ := hu 0 h
      obtain ⟨f, hf, hP, -⟩ := O.good_starts a1 a2 a3
      obtain ⟨i, i1, -, ei, -⟩ := polar (col := w.1.col) (Ξ := Ξ) hn O.even.even O.base hf
      exact ⟨f, hf, by rw [ei]; have : (1 : ℝ) ≤ i := by exact_mod_cast i1
                       push_cast; linarith, hP⟩
    | succ j ih =>
      intro h
      obtain ⟨f, hf, h1, hP⟩ := ih (by omega)
      obtain ⟨v1, v2, v3⟩ := hv j h
      obtain ⟨g, hg, h2, h3⟩ := O.climb (by have := (hu j (by omega)).1; omega) (by omega) v2 (hu (j + 1) h).2.1 hf hP v3 (hu (j + 1) h).2.2
      refine ⟨g, hg, ?_, h3⟩
      obtain ⟨i, -, -, ei, -⟩ := polar (col := w.1.col) (Ξ := Ξ) hn O.even.even O.base hf
      obtain ⟨i', -, -, ei', -⟩ := polar (col := w.1.col) (Ξ := Ξ) hn O.even.even O.base hg
      rw [ei] at h1 h2
      rw [ei'] at h2 ⊢
      have h1 : j + 1 ≤ i := by exact_mod_cast h1
      have h2 : i < i' := by exact_mod_cast h2
      exact_mod_cast (by omega : j + 1 + 1 ≤ i')
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  obtain ⟨f, hf, h1, -⟩ := key (k - 1) (by omega)
  obtain ⟨i, -, i2, ei, -⟩ := polar (col := w.1.col) (Ξ := Ξ) hn O.even.even O.base hf
  rw [ei] at h1
  have h1 : k - 1 + 1 ≤ i := by exact_mod_cast h1
  omega

/-- **Blocks with a bad view**: cut the stretch at `τ 0 ≤ τ 1 ≤ …`; if `l` has a good view in each block, then at most `n - 2` blocks have a bad
view of `l`. -/
theorem bad_blocks {M : ℕ} {τ : ℕ → ℕ} (h0 : s ≤ τ 0) (hτ : ∀ j < M, τ j ≤ τ (j + 1)) (hM : τ M ≤ T)
    (hg : ∀ j < M, ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ GoodLook r α c t l) {S : Finset ℕ}
    (hS : ∀ j ∈ S, j < M ∧ ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ BadLook r α c t l) : S.card + 2 ≤ w.1.n := by
  by_contra hno
  have hn := O.even.n5
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 O.even.even
  have mono : ∀ i j, i ≤ j → j ≤ M → τ i ≤ τ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (hτ j (by omega))
  set q : ℕ → ℕ := fun i => if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 0 with hq
  have qS : ∀ i < S.card, q i ∈ S := fun i h => by
    simp only [hq]; rw [dite_eq_left h]; exact Finset.orderEmbOfFin_mem _ _ _
  have qlt : ∀ i j, i < j → j < S.card → q i < q j := fun i j hij h => by
    simp only [hq]; rw [dite_eq_left h, dite_eq_left (hij.trans h)]
    exact (S.orderEmbOfFin rfl).strictMono hij
  choose! u hu using hg
  choose! v hv using fun j hj => (hS j hj).2
  have := O.views_lt (k := k) (u := fun i => u (q (2 * i))) (v := fun i => v (q (2 * i + 1))) (fun i hi => by
    have h1 := (hS _ (qS (2 * i) (by omega))).1
    obtain ⟨a1, a2, a3⟩ := hu _ h1
    have h2 := mono 0 _ (Nat.zero_le _) h1.le
    have h3 := mono (q (2 * i) + 1) M h1 le_rfl
    exact ⟨by omega, by omega, a3⟩) fun i hi => by
    have h1 := (hS _ (qS (2 * i) (by omega))).1
    have h2 := (hS _ (qS (2 * i + 1) (by omega))).1
    have h3 := (hS _ (qS (2 * (i + 1)) (by omega))).1
    obtain ⟨a1, a2, -⟩ := hu _ h1
    obtain ⟨b1, b2, b3⟩ := hv _ (qS (2 * i + 1) (by omega))
    obtain ⟨c1, c2, -⟩ := hu _ h3
    have h4 := mono (q (2 * i) + 1) (q (2 * i + 1)) (qlt _ _ (by omega) (by omega)) h2.le
    have h5 := mono (q (2 * i + 1) + 1) (q (2 * (i + 1))) (qlt _ _ (by omega) (by omega)) h3.le
    exact ⟨by omega, by omega, b3⟩
  omega

end Stretch

/-- The stretch of a start on the rows once a follower is low. -/
theorem stretch_of (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hOv : ∀ t ≤ T, ¬ Over r α c t)
    (hK : ∀ t ≤ T, ¬ Close e w.1.col Ξ (placesAt r α c t))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c s f).2 ≤ Ξ - 5 / 4) (hl : Leads (placesAt r α c s) b l) : Stretch r α c e Ξ b l s T :=
  ⟨D, hF.rich, fun t ht => (fixed_at D hFr hF hOv h0 ht).reads D.n5 (D.cells t), fun _ => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv, hK,
    fun _ => no_home D hFr hF hOv h0 hlow, fun t => D.lead t hl⟩

/-- **Item (2): the number of good views.**  From an `OnRows` start with a follower `5/4` below `Ξ` at the time `s`: if a leader has `k` good
views after `s` with a bad view between any two that follow each other, and `n ≤ 2 k`, then the start is over or the followers are `Close` at some
time up to `T`. -/
theorem views_or_close (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hlow : ∃ f, Fol e f ∧ (placesAt r α c s f).2 ≤ Ξ - 5 / 4)
    (hl : Leads (placesAt r α c s) b l) {k : ℕ} {u v : ℕ → ℕ} (hu : ∀ i < k, s ≤ u i ∧ u i < T ∧ GoodLook r α c (u i) l)
    (hv : ∀ i, i + 1 < k → u i < v i ∧ v i < u (i + 1) ∧ BadLook r α c (v i) l) (hk : w.1.n ≤ 2 * k) :
    (∃ t ≤ T, Over r α c t) ∨ ∃ t ≤ T, Close e w.1.col Ξ (placesAt r α c t) := by
  by_contra hno
  obtain ⟨h1, h2⟩ := not_or.1 hno
  have := (stretch_of D hFr hF h0 (fun t h h' => h1 ⟨t, h, h'⟩) (fun t h h' => h2 ⟨t, h, h'⟩) hlow hl).views_lt hu hv
  omega

/-- `M` blocks of `B` epochs. -/
theorem blocks {B : ℕ} : ∀ (M : ℕ) {s T : ℕ}, r.EpochsBetween (M * B) s T →
    ∃ τ : ℕ → ℕ, τ 0 = s ∧ (∀ j < M, r.EpochsBetween B (τ j) (τ (j + 1))) ∧ τ M ≤ T
  | 0, s, T, h => ⟨fun _ => s, rfl, fun _ h => absurd h (Nat.not_lt_zero _), by
      have := epochs_le h; exact this⟩
  | M + 1, s, T, h => by
    rw [show (M + 1) * B = B + M * B by ring] at h
    obtain ⟨m, h1, h2⟩ := epochs_add B h
    obtain ⟨τ, t0, t1, t2⟩ := blocks M h2
    refine ⟨fun j => Nat.casesOn j s τ, rfl, fun j hj => ?_, t2⟩
    cases j with
    | zero => show r.EpochsBetween B s (τ 0); rw [t0]; exact h1
    | succ j => exact t1 j (by omega)

/-- **Item (3), a part.**  From an `OnRows` start with a follower `5/4` below `Ξ` at the time `s`: within `(2 n - 3) (2 N + 3)` epochs the start is
over, or the followers are `Close`, or there are `2 N + 3` epochs in a row in which **all** views of both leaders are good. -/
theorem good_stretch (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) {N : ℕ} (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hlow : ∃ f, Fol e f ∧ (placesAt r α c s f).2 ≤ Ξ - 5 / 4)
    (hE : r.EpochsBetween ((2 * w.1.n - 3) * (N + (N + 2) + 1)) s T) :
    (∃ t ≤ T, Over r α c t) ∨ (∃ t ≤ T, Close e w.1.col Ξ (placesAt r α c t)) ∨
      ∃ s' T', s ≤ s' ∧ T' ≤ T ∧ r.EpochsBetween (N + (N + 2) + 1) s' T' ∧
        ∀ t, s' ≤ t → t < T' → ∀ b l, Leads (placesAt r α c t) b l → r.Looks t l → Snd w.1.col (placesAt r α c t) l := by
  by_contra hno
  obtain ⟨h1, hno⟩ := not_or.1 hno
  obtain ⟨h2, h3⟩ := not_or.1 hno
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => h1 ⟨t, h, h'⟩
  obtain ⟨τ, t0, t1, t2⟩ := blocks _ hE
  have step : ∀ j < 2 * w.1.n - 3, τ j ≤ τ (j + 1) := fun j hj => epochs_le (t1 j hj)
  have mono : ∀ i j, i ≤ j → j ≤ 2 * w.1.n - 3 → τ i ≤ τ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (step j (by omega))
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells s)
  obtain ⟨b', l', DD⟩ := duo_of D hl
  have count : ∀ {b l}, Leads (placesAt r α c s) b l →
      ((Finset.range (2 * w.1.n - 3)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ BadLook r α c t l).card + 2 ≤ w.1.n := fun {b l} hl => by
    refine (stretch_of D hFr hF h0 hOv (fun t h h' => h2 ⟨t, h, h'⟩) hlow hl).bad_blocks (M := 2 * w.1.n - 3) (τ := τ) t0.ge step t2
      (fun j hj => ?_) fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩
    have hs : s ≤ τ j := t0.ge.trans (mono 0 j (Nat.zero_le _) hj.le)
    have hT : τ (j + 1) ≤ T := (mono (j + 1) _ hj le_rfl).trans t2
    obtain ⟨f, hf, hlo⟩ := id hlow
    rcases view_or_over_low D hFr hF h0 hH hN ⟨f, hf, stays_low D hFr hF hOv h0 hf hlo hs ((step j hj).trans hT)⟩ (t1 j hj)
      (D.lead _ hl) with ⟨t, h, h'⟩ | ⟨t, a1, a2, a3, a4, -⟩
    · exact absurd h' (hOv t (h.trans hT))
    · exact ⟨t, a1, a2, a3, a4⟩
  have c1 := count hl
  have c2 := count (DD.lead s)
  have hsub : Finset.range (2 * w.1.n - 3) ⊆
      ((Finset.range (2 * w.1.n - 3)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ BadLook r α c t l) ∪
      ((Finset.range (2 * w.1.n - 3)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ BadLook r α c t l') := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    by_contra hcon
    rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hcon
    refine h3 ⟨τ j, τ (j + 1), t0.ge.trans (mono 0 j (Nat.zero_le _) hj'.le), (mono (j + 1) _ hj' le_rfl).trans t2, t1 j hj',
      fun t a1 a2 β i hi hk => ?_⟩
    by_contra hS
    rcases DD.third hi with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hcon.2 ⟨hj, t, a1, a2, hk, hS⟩
    · exact hcon.1 ⟨hj, t, a1, a2, hk, hS⟩
  have h4 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at h4
  have := D.n5
  omega

end runs

end SevenGoodViews

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
