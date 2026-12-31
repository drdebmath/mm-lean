module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightCore
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiSED
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiJob
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightSqueezeFamily

@[expose] public section

/-!
# Companion completion with a larger least residual

Flocchini2017Uniform (arXiv), §4.2.1 pp. 33–34 and Lemma 5.2.21 pp. 48–49.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.21 | `d8_squeeze` | PROVED (from `d8q_family`, subtask #2147, with endpoints #2299) |

Proof of `d8_squeeze` from `d8q_family` (the one-parameter family of companion completions,
AsyncPreRegularCoverDoubleBiEightSqueezeFamily.lean). A mover already at its endpoint would give
`L ≤ 0`, against a completion residual `< L` (`hoff`). The family puts the movers on two sides with
one residual level each; the levels differ (`hnflat`). Let `m < M'` be the two levels (`m < L`
because some residual is below `L`), `B = min L ((m + M') / 2)` and `t = (B - m) / (M' - m) ∈
[0, 1/2]`. Then `f = F t` has residual `B` on the low side and `m + M' - B ∈ [B, M']` on the high
side: flat when `B = (m + M')/2`, otherwise `B = L` is the least residual. Residuals `≤ L ≤
dist (a i) (E i)` (low side) and `≤ M' = dist (b i) (E i) ≤ dist (a i) (E i)` (high side,
`d8q_seg_le`) put `f i` on `[a i, E i]`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A point `y` of the closed segment `[x, z]` is no farther from the endpoint `z` than `x` is:
`dist y z ≤ dist x z`. In `d8_squeeze` this is applied to `hseg` (`b i ∈ [a i, E i]`) to get
`dist (b i) (E i) ≤ dist (a i) (E i)`, which bounds the high-side residual `m + M' - B ≤ M'` by
`dist (a i) (E i)` so that `f i` stays on the trajectory `[a i, E i]`. -/
theorem d8q_seg_le {x y z : P} (h : y ∈ segment ℝ x z) : dist y z ≤ dist x z := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := h
  have e : s • x + t • z - z = s • (x - z) := by
    rw [show t = 1 - s by linarith]; module
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, ← dist_eq_norm]
  have := dist_nonneg (x := x) (y := z)
  nlinarith

/-- Two different booleans `x ≠ y` exhaust `Bool`: every `z` equals `x` or `y`. In `d8_squeeze`
it sorts each mover by its `side` into the side of `i1` or the side of `j1`, the two residual
levels of the companion family `d8q_family`. -/
theorem d8q_bool {x y : Bool} (h : x ≠ y) (z : Bool) : z = x ∨ z = y := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- Lemma 5.2.21 (n = 8, companion case), Flocchini2017Uniform pp. 48–49. Let `b` be a
Pre-regular companion completion of the cautious job of the class-2 set `a` (`hjob`, `h2`).
Companion means `¬ d8_nc` (`hnc`): `d8_nc` asks for a marked supporting polygon of `b` with at
most one still robot (non-mover) on each marked edge, so its negation says that every marked
supporting polygon of `b` has a marked edge holding two distinct still robots. Non-movers fixed, each mover `i` on its trajectory `[a i, E i]`, with endpoint
`E i = d8_end` (`hE`). If its residuals `dist (b i) (E i)` are not all equal (`hnflat`), every
mover starts at least `L` from its endpoint (`hL`) and some residual is below `L` (`hlt`), then
there are a level `B ≤ L` strictly between the least and the largest residual of `b` and another
such completion `f` (Pre-regular, injective, same fixed robots, movers on `[a i, E i]`) whose
residuals are at most `max B (dist (b i) (E i))`, attain `B`, and are either all equal to `B`
(flat) or all at least `B = L` (least residual `L`). The proof slides `b` along the family
`d8q_family`; see the module docstring. -/
theorem d8_squeeze {a b : Fin 8 → P} (ha : Function.Injective a)
    {movers : Finset (Fin 8)} {dir : Bool} {E : Fin 8 → P}
    (hjob : cautiousJob stdWalker stdFinish (Finset.univ.image a) = some (dir, movers.image a))
    (h2 : ucfClass (Finset.univ.image a) = 2)
    (hE : ∀ i ∈ movers, E i = d8_end (Finset.univ.image a) dir (a i))
    (hpre : IsPreRegular (Finset.univ.image b)) (hb : Function.Injective b)
    (hfix : ∀ i ∉ movers, b i = a i)
    (hseg : ∀ i ∈ movers, b i ∈ segment ℝ (a i) (E i))
    (hnc : ¬ d8_nc (Finset.univ.image a) (movers.image a) (Finset.univ.image b))
    (hnflat : ∃ i ∈ movers, ∃ j ∈ movers, dist (b i) (E i) ≠ dist (b j) (E j))
    {L : ℝ} (hL : ∀ i ∈ movers, L ≤ dist (a i) (E i))
    (hlt : ∃ i ∈ movers, dist (b i) (E i) < L) :
    ∃ B : ℝ, ∃ f : Fin 8 → P,
      B ≤ L ∧ (∃ i ∈ movers, dist (b i) (E i) < B) ∧
      (∃ i ∈ movers, B < dist (b i) (E i)) ∧
      IsPreRegular (Finset.univ.image f) ∧ Function.Injective f ∧
      (∀ i ∉ movers, f i = a i) ∧
      (∀ i ∈ movers, f i ∈ segment ℝ (a i) (E i)) ∧
      (∀ i ∈ movers, dist (f i) (E i) ≤ max B (dist (b i) (E i))) ∧
      (∃ i ∈ movers, dist (f i) (E i) = B) ∧
      ((∀ i ∈ movers, dist (f i) (E i) = B) ∨
        (B = L ∧ ∀ i ∈ movers, B ≤ dist (f i) (E i))) := by
  obtain ⟨i0, hi0, hq0⟩ := hlt
  -- an outward mover already at its endpoint would force `L ≤ 0`
  have hoff : ∀ i ∈ movers, a i ≠ E i := by
    intro i hi he
    have h1 := hL i hi
    rw [he, dist_self] at h1
    have := dist_nonneg (x := b i0) (y := E i0)
    linarith
  obtain ⟨side, F, hF0, hsame, hres, hgood⟩ :=
    d8q_family ha hjob h2 hE hpre hb hfix hseg hnc hoff
  -- the two residual levels
  obtain ⟨i1, hi1, j1, hj1, hne⟩ := hnflat
  have hside1 : side i1 ≠ side j1 := fun h => hne (hsame i1 hi1 j1 hj1 h)
  have hlvl : ∀ i ∈ movers, (side i = side i1 ∧ dist (b i) (E i) = dist (b i1) (E i1)) ∨
      (side i = side j1 ∧ dist (b i) (E i) = dist (b j1) (E j1)) := by
    intro i hi
    rcases d8q_bool hside1 (side i) with h | h
    · exact Or.inl ⟨h, hsame i hi i1 hi1 h⟩
    · exact Or.inr ⟨h, hsame i hi j1 hj1 h⟩
  obtain ⟨lo, hlo, hi, hhi, hsd, hlh, hloL, hcls⟩ : ∃ lo ∈ movers, ∃ hi ∈ movers,
      side lo ≠ side hi ∧ dist (b lo) (E lo) < dist (b hi) (E hi) ∧ dist (b lo) (E lo) < L ∧
      ∀ i ∈ movers, (side i = side lo ∧ dist (b i) (E i) = dist (b lo) (E lo)) ∨
        (side i = side hi ∧ dist (b i) (E i) = dist (b hi) (E hi)) := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨i1, hi1, j1, hj1, hside1, h, ?_, hlvl⟩
      rcases hlvl i0 hi0 with ⟨-, e⟩ | ⟨-, e⟩ <;> linarith
    · refine ⟨j1, hj1, i1, hi1, fun e => hside1 e.symm, h, ?_, fun i hi => (hlvl i hi).symm⟩
      rcases hlvl i0 hi0 with ⟨-, e⟩ | ⟨-, e⟩ <;> linarith
  set m := dist (b lo) (E lo) with hm
  set M' := dist (b hi) (E hi) with hM'
  set B := min L ((m + M') / 2) with hB
  have hBL : B ≤ L := min_le_left _ _
  have hBh : B ≤ (m + M') / 2 := min_le_right _ _
  have hmB : m < B := lt_min hloL (by linarith)
  have hd : 0 < M' - m := by linarith
  set t := (B - m) / (M' - m) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hd]; linarith
  have htm : t * (M' - m) = B - m := by rw [ht]; field_simp
  obtain ⟨hP, hI, hfx, hsg⟩ := hgood t ht0 ht1
  -- residuals of the adjusted completion
  have hval : ∀ i ∈ movers, (side i = side lo ∧ dist (F t i) (E i) = B) ∨
      (side i = side hi ∧ dist (F t i) (E i) = m + M' - B ∧ dist (b i) (E i) = M') := by
    intro i hi'
    rcases hcls i hi' with ⟨hs, e⟩ | ⟨hs, e⟩
    · refine Or.inl ⟨hs, ?_⟩
      rw [hres i hi' hi hhi (hs.trans_ne hsd) t ht0 ht1, e]
      linarith
    · refine Or.inr ⟨hs, ?_, e⟩
      rw [hres i hi' lo hlo (fun h => hsd (h.symm.trans hs)) t ht0 ht1, e]
      linarith
  have hupper : ∀ i ∈ movers, dist (F t i) (E i) ≤ max B (dist (b i) (E i)) := by
    intro i hi'
    rcases hval i hi' with ⟨-, e⟩ | ⟨-, e, e'⟩
    · rw [e]; exact le_max_left _ _
    · rw [e, e']; exact le_max_of_le_right (by linarith)
  refine ⟨B, F t, hBL, ⟨lo, hlo, hmB⟩, ⟨hi, hhi, by linarith⟩, hP, hI, hfx, ?_, hupper,
    ⟨lo, hlo, ?_⟩, ?_⟩
  · intro i hi'
    apply hsg i hi'
    have hbi := d8q_seg_le (hseg i hi')
    rcases hval i hi' with ⟨-, e⟩ | ⟨-, e, e'⟩
    · rw [e]; exact hBL.trans (hL i hi')
    · rw [e]; linarith
  · rcases hval lo hlo with ⟨-, e⟩ | ⟨h, -⟩
    · exact e
    · exact absurd h hsd
  · rcases eq_or_lt_of_le hBh with h | h
    · left
      intro i hi'
      rcases hval i hi' with ⟨-, e⟩ | ⟨-, e, -⟩
      · exact e
      · rw [e]; linarith
    · right
      have hBL' : B = L := by
        rcases min_choice L ((m + M') / 2) with e | e
        · exact e
        · exact absurd e h.ne
      refine ⟨hBL', fun i hi' => ?_⟩
      rcases hval i hi' with ⟨-, e⟩ | ⟨-, e, -⟩
      · rw [e]
      · rw [e]; linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
