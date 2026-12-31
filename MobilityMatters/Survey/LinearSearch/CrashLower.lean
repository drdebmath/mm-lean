module

public import MobilityMatters.Techniques.LineSearch.CrashCover
public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Techniques.Search.Star
public import MobilityMatters.Survey.LinearSearch.RaysLower
public import MobilityMatters.Survey.LinearSearch.CrashLine

@[expose] public section

/-!
# `k` robots on a line, one crash fault: the lower bound [Kupavskii2018Lower]

With `k` robots of which one may crash (a crashed robot is silent), the target at `x` is
found only once two distinct robots have reached it.  [Kupavskii2018Lower, Theorem 1]:
the competitive ratio is at least `2ρ^ρ/(ρ−1)^{ρ−1} + 1`, `ρ = 2(f+1)/k`; the generated
statement asks it for `k = 2` (`9`) and `k = 3` (`(8/3)·4^{1/3} + 1`).  With the proportional
schedules of `CrashLine.lean` this is the optimality of the variant.

1. **The common trajectories.**  A reference instance has a far target and no fault.  In the
   instance of a target `x` and a faulty set `F`, every robot follows the reference run until
   a robot outside `F` reaches `x` (`CommOkF .crash`: the news come only from robots that have
   not crashed).  So some robot outside `F` reaches `x` on the reference run within `T|x|`
   (`follow_team`), and every point is reached by two distinct reference robots
   (`F = ∅`, then `F = {that robot}`).
2. **`k = 2`.**  Reference robot `0` reaches every point within `T|x|`: the bound `9` of one
   robot on the line, `RaysLower.pure_rays` with `m = 2`.
3. **`k = 3`** (Kupavskii–Welzl, `s = 1`).  For every `y`, some robot reaches both `y` and `−y`
   within `T y` (pigeonhole).  For one robot and one `y`: the cover time `T(y)` (the later of
   the first visits of `±y`), its side `σ`, the depth `c(y)` reached on the other side by then,
   and the load `ℓ(y) = (T(y) − y)/2`.  Then `ℓ(y) ≤ μ y` (`μ = (T−1)/2`), `y ≤ c(y) ≤ ℓ(y)`,
   and `ℓ(y) + c(z) ≤ ℓ(z)` when `c(y) < z` (`load_step`).  Along the frontier
   `a_{n+1} = (1+η) c(a_n)` the potential `∏_r (ε + load_r) / c(a_n)^3` is bounded by
   `(ε+μ)^3` and grows by `(256/27)/ν^3 > 1` per step (`potential_core`): the robots'
   strategies are never normalised.
-/

namespace MobilityMatters.Survey.LinearSearch.CrashLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Search
open MobilityMatters.Survey.LinearSearch

noncomputable section

/-! ## The instances of the model -/

/-- The instance with the shape of `w` whose target is `x` and whose faulty robots are `F`. -/
def crashInst (w : SearchInstance) (x : ℝ) (F : Finset ℕ) : SearchInstance :=
  { w with hidden := !₂[x, 0], exits := {!₂[x, 0]}, faulty := F }

/-- Moving the hidden target to `(x, 0)` with `1 ≤ |x|` and the faulty set to `F` with `F.card ≤ 1` keeps an instance well formed in `Models.parts_line_crash`; the other components come from `hw`.  Used by `reach_on_ref`, `nine_le_T_two` and `T3_le_T_three`. -/
lemma crashInst_wellFormed {w : SearchInstance} (hw : WellFormed Models.parts_line_crash w)
    {x : ℝ} (hx : 1 ≤ |x|) {F : Finset ℕ} (hF : F.card ≤ 1) :
    WellFormed Models.parts_line_crash (crashInst w x F) := by
  obtain ⟨h1, -, h3, h4, h5, -, h7, h8⟩ := hw
  obtain ⟨-, -, hdom, hstart, -⟩ := h3
  refine ⟨h1, ?_, ⟨?_, ?_, hdom, hstart, Finset.mem_singleton_self _⟩, h4, h5, hF, h7, h8⟩
  · show ({!₂[x, 0]} : Finset _).card = 1
    simp
  · show (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0
    simp
  · show 1 ≤ |(!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) 0|
    simpa using hx

/-- Two instances `crashInst w x F` and `crashInst w x' F'` have the same shape up to faults: they differ only in the target and the faulty set.  Used in `reach_on_ref` to apply the communication property `hcomm` between the instance of the target `x` and the reference instance. -/
lemma crashInst_shape (w : SearchInstance) (x x' : ℝ) (F F' : Finset ℕ) :
    SameShapeUpToFaults (crashInst w x F) (crashInst w x' F') := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [crashInst]

/-- **The reference run** of an algorithm of the crash model: the instance of the shape of
`w₀` whose target is `H` and with no faulty robot. -/
def refInst (w : SearchInstance) (H : ℝ) : SearchInstance := crashInst w H ∅

/-- **Every point is reached on the reference run by a robot outside any faulty set of
size `≤ 1`**, within the ratio `R ≥ T`, when the reference target is beyond `R G`. -/
theorem reach_on_ref (alg : Models.model_line_crash.Algo)
    (hsol : ∀ w : Models.model_line_crash.World, Models.model_line_crash.admits alg w →
      Models.model_line_crash.Solves alg w)
    (w₀ : Models.model_line_crash.World) (hw₀ : Models.model_line_crash.admits alg w₀)
    {R G : ℝ} (hR : alg.1.T ≤ R) (hR0 : 0 ≤ R) (hG : 1 ≤ G) :
    ∀ x : ℝ, 1 ≤ |x| → |x| ≤ G → ∀ F : Finset ℕ, F.card ≤ 1 →
      ∃ i : Fin alg.1.k, i.val ∉ F ∧ ∃ e, 0 ≤ e ∧ e ≤ R * |x| ∧
        alg.1.γ (refInst w₀.1 (R * G + 1)) alg.1.coins i e = !₂[x, 0] := by
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := alg.2
  have hwf₀ : WellFormed Models.parts_line_crash w₀.1 := w₀.2
  have hstart₀ : w₀.1.start = 0 := hwf₀.2.2.1.2.2.2.1
  set H := R * G + 1 with hH
  have hRG : 0 ≤ R * G := mul_nonneg hR0 (by linarith)
  have hH1 : 1 ≤ |H| := by rw [abs_of_pos (by linarith)]; linarith
  have hwref : WellFormed Models.parts_line_crash (refInst w₀.1 H) :=
    crashInst_wellFormed hwf₀ hH1 (by simp)
  intro x hx hxG F hF
  have hw : WellFormed Models.parts_line_crash (crashInst w₀.1 x F) :=
    crashInst_wellFormed hwf₀ hx hF
  have hs := hsol ⟨crashInst w₀.1 x F, hw⟩ hw₀
  change withinOf Models.parts_line_crash
    (taskStrategyOf Models.parts_line_crash alg.1 (crashInst w₀.1 x F))
    (crashInst w₀.1 x F) at hs
  obtain ⟨i, t, hiF, ht0, htT, hγ⟩ := hs
  have hT : (taskStrategyOf Models.parts_line_crash alg.1 (crashInst w₀.1 x F)).T =
      alg.1.T := rfl
  have hdist : dist (crashInst w₀.1 x F).start (crashInst w₀.1 x F).hidden = |x| := by
    show dist w₀.1.start !₂[x, 0] = |x|
    rw [hstart₀, dist_zero_line]
  rw [hT, hdist] at htT
  have htR : t ≤ R * |x| := htT.trans (mul_le_mul_of_nonneg_right hR (abs_nonneg x))
  have htH : t < H := by
    have : R * |x| ≤ R * G := mul_le_mul_of_nonneg_left hxG hR0
    linarith
  have hlipW : ∀ w, WellFormed Models.parts_line_crash w → ∀ (j : Fin alg.1.k) s u, 0 ≤ s →
      s ≤ u → dist (alg.1.γ w alg.1.coins j s) (alg.1.γ w alg.1.coins j u) ≤ u - s := by
    intro w hw' j s u hs hsu
    have := hspeed w hw' j s u hs hsu
    linarith
  have hx0 : (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h
    simp at this
    rw [this, abs_zero] at hx
    linarith
  have hagree : ∀ s, 0 ≤ s → ∀ j : Fin alg.1.k,
      alg.1.γ (crashInst w₀.1 x F) alg.1.coins j s ≠ alg.1.γ (refInst w₀.1 H) alg.1.coins j s →
      ∃ j' s', 0 ≤ s' ∧ s' ≤ s ∧
        ((j'.val ∉ F ∧ alg.1.γ (crashInst w₀.1 x F) alg.1.coins j' s' = !₂[x, 0]) ∨
          alg.1.γ (refInst w₀.1 H) alg.1.coins j' s' = !₂[H, 0]) := by
    intro s _ j hne
    obtain ⟨j', u, -, hus, hnews⟩ := hcomm _ _ hw hwref (crashInst_shape w₀.1 x H F ∅)
      alg.1.coins j s hne
    rcases hnews with ⟨-, hj', s', hs'0, hs'u, hs'⟩ | ⟨-, -, s', hs'0, hs'u, hs'⟩
    · exact ⟨j', s', hs'0, by linarith, Or.inl ⟨hj', hs'⟩⟩
    · exact ⟨j', s', hs'0, by linarith, Or.inr hs'⟩
  obtain ⟨i', hi', e, he0, het, hge⟩ := follow_team (nf := fun j => j.val ∉ F)
    (hlipW _ hw) (hlipW _ hwref)
    (fun j => by rw [hstart _ hw alg.1.coins j]; exact hstart₀)
    (fun j => by rw [hstart _ hwref alg.1.coins j]; exact hstart₀)
    hx0 (P' := !₂[H, 0])
    (by rw [dist_zero_line, abs_of_pos (by linarith)]) ht0 htH ⟨i, hiF, hγ⟩ hagree
  exact ⟨i', hi', e, he0, het.trans htR, hge⟩

/-! ## The two team sizes -/

/-- `RaysLower.galK 2 = 4`, from `RaysLower.rayRatio_eq_galK` and `CrashLine.rayRatio_two`.  Used in `nine_le_T_two` to turn `R < 1 + 2 * galK 2` into `R < 9`. -/
lemma galK_two : RaysLower.galK 2 = 4 := by
  have h := RaysLower.rayRatio_eq_galK (m := 2) le_rfl
  rw [CrashLine.rayRatio_two] at h
  linarith

/-- **Two robots, one crash: `T ≥ 9`.**  Both robots must reach every point; reference robot
`0` alone is a strategy of one robot on the line (the two rays of `RaysLower` with `m = 2`). -/
theorem nine_le_T_two (alg : Models.model_line_crash.Algo)
    (hsol : ∀ w : Models.model_line_crash.World, Models.model_line_crash.admits alg w →
      Models.model_line_crash.Solves alg w)
    (w₀ : Models.model_line_crash.World) (hw₀ : Models.model_line_crash.admits alg w₀)
    (hk : alg.1.k = 2) : 9 ≤ alg.1.T := by
  by_contra hlt
  push Not at hlt
  set R := max alg.1.T 3 with hR_def
  have hR9 : R < 1 + 2 * RaysLower.galK 2 := by
    rw [galK_two]; exact max_lt (by linarith) (by norm_num)
  obtain ⟨G, hG1, hpure⟩ := RaysLower.pure_rays (m := 2) le_rfl (le_max_right _ _) hR9
  have hR0 : 0 ≤ R := le_trans (by norm_num) (le_max_right _ _)
  have hreach := reach_on_ref alg hsol w₀ hw₀ (le_max_left _ _) hR0 hG1
  obtain ⟨hk', hstart, hspeed, hdomain, -, -, -, -⟩ := alg.2
  have hwf₀ : WellFormed Models.parts_line_crash w₀.1 := w₀.2
  have hstart₀ : w₀.1.start = 0 := hwf₀.2.2.1.2.2.2.1
  have hdom₀ : w₀.1.domain = lineAxis := hwf₀.2.2.1.2.2.1
  set H := R * G + 1 with hH
  have hH1 : 1 ≤ |H| := by
    rw [abs_of_pos (by nlinarith)]; nlinarith
  have hwref : WellFormed Models.parts_line_crash (refInst w₀.1 H) :=
    crashInst_wellFormed hwf₀ hH1 (by simp)
  let j0 : Fin alg.1.k := ⟨0, by omega⟩
  apply hpure (fun t => alg.1.γ (refInst w₀.1 H) alg.1.coins j0 t)
  · show alg.1.γ (refInst w₀.1 H) alg.1.coins j0 0 = 0
    rw [hstart _ hwref alg.1.coins j0]; exact hstart₀
  · intro s t hs hst
    have := hspeed _ hwref j0 s t hs hst
    linarith
  · intro t ht
    have hmem := hdomain _ hwref alg.1.coins j0 t ht
    have hline : alg.1.γ (refInst w₀.1 H) alg.1.coins j0 t ∈ lineAxis := by
      have hd : (refInst w₀.1 H).domain = lineAxis := hdom₀
      rwa [hd] at hmem
    rw [linePoint_eq hline, CrashLine.linePoint_eq_ray]
    exact ⟨_, _, rfl, abs_nonneg _⟩
  · intro i hi D hD1 hDG
    set x : ℝ := if i = 0 then D else -D with hx_def
    have hxabs : |x| = D := by
      rw [hx_def]; split_ifs
      · exact abs_of_pos (by linarith)
      · rw [abs_neg]; exact abs_of_pos (by linarith)
    have hpt : (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) = rayPoint 2 i D := by
      rw [CrashLine.linePoint_eq_ray, hxabs]
      congr 1
      rw [hx_def]
      interval_cases i
      · simp; linarith
      · simp; linarith
    obtain ⟨a, -, e, he0, heR, hae⟩ := hreach x (by rw [hxabs]; exact hD1) (by rw [hxabs]; exact hDG)
      ∅ (by simp)
    obtain ⟨b, hb, e', he'0, he'R, hbe⟩ := hreach x (by rw [hxabs]; exact hD1)
      (by rw [hxabs]; exact hDG) {a.val} (by simp)
    have hab : b.val ≠ a.val := by simpa using hb
    rw [hxabs] at heR he'R
    have ha2 : a.val < 2 := by have := a.isLt; omega
    have hb2 : b.val < 2 := by have := b.isLt; omega
    rcases Nat.lt_or_ge a.val 1 with h | h
    · have : a = j0 := Fin.ext (by show a.val = 0; omega)
      refine ⟨e, he0, heR, ?_⟩
      rw [← this, hae, hpt]
    · have : b = j0 := Fin.ext (by show b.val = 0; omega)
      refine ⟨e', he'0, he'R, ?_⟩
      rw [← this, hbe, hpt]

/-- **Three robots, one crash: `T ≥ (8/3)·4^{1/3} + 1`** [Kupavskii2018Lower].  Every point
is reached by two of the three reference robots, so for every `y` one robot reaches both
`y` and `−y` within `T y` (pigeonhole), and `pure_three` applies. -/
theorem T3_le_T_three (alg : Models.model_line_crash.Algo)
    (hsol : ∀ w : Models.model_line_crash.World, Models.model_line_crash.admits alg w →
      Models.model_line_crash.Solves alg w)
    (w₀ : Models.model_line_crash.World) (hw₀ : Models.model_line_crash.admits alg w₀)
    (hk : alg.1.k = 3) : CrashLine.T3 ≤ alg.1.T := by
  by_contra hlt
  push Not at hlt
  set lam := max alg.1.T 3 with hlam_def
  have hT3 : 3 < CrashLine.T3 := by
    have := CrashLine.q3_gt_one; unfold CrashLine.T3; linarith
  obtain ⟨G, hG1, hpure⟩ := pure_three (le_max_right _ _) (max_lt hlt hT3)
  have hl0 : 0 ≤ lam := le_trans (by norm_num) (le_max_right _ _)
  have hreach := reach_on_ref alg hsol w₀ hw₀ (le_max_left _ _) hl0 hG1
  obtain ⟨-, hstart, hspeed, -, -, -, -, -⟩ := alg.2
  have hwf₀ : WellFormed Models.parts_line_crash w₀.1 := w₀.2
  have hstart₀ : w₀.1.start = 0 := hwf₀.2.2.1.2.2.2.1
  set H := lam * G + 1 with hH
  have hH1 : 1 ≤ |H| := by
    rw [abs_of_pos (by nlinarith)]; nlinarith
  have hwref : WellFormed Models.parts_line_crash (refInst w₀.1 H) :=
    crashInst_wellFormed hwf₀ hH1 (by simp)
  let p : ℕ → ℝ → ℝ := fun r t =>
    if h : r < alg.1.k then (alg.1.γ (refInst w₀.1 H) alg.1.coins ⟨r, h⟩ t) 0 else 0
  have hp : ∀ (j : Fin alg.1.k) t, p j.val t = (alg.1.γ (refInst w₀.1 H) alg.1.coins j t) 0 := by
    intro j t; simp [p, j.isLt]
  apply hpure p
  · intro r
    by_cases h : r < alg.1.k
    · show (if h : r < alg.1.k then _ else _) = _
      rw [dite_eq_left h, hstart _ hwref alg.1.coins ⟨r, h⟩, show (refInst w₀.1 H).start = 0
        from hstart₀]
      rfl
    · show (if h : r < alg.1.k then _ else _) = _
      rw [dite_eq_right h]
  · intro r s t hs hst
    by_cases h : r < alg.1.k
    · rw [hp ⟨r, h⟩ t, hp ⟨r, h⟩ s]
      have h1 := Proofs.coord_dist_le (alg.1.γ (refInst w₀.1 H) alg.1.coins ⟨r, h⟩ t)
        (alg.1.γ (refInst w₀.1 H) alg.1.coins ⟨r, h⟩ s)
      have h2 := hspeed _ hwref ⟨r, h⟩ s t hs hst
      rw [Real.dist_eq, dist_comm] at h1
      linarith
    · show |(if h : r < alg.1.k then _ else _) - (if h : r < alg.1.k then _ else _)| ≤ _
      rw [dite_eq_right h, dite_eq_right h]
      simp; linarith
  · intro y hy1 hyG
    have hy0 : 0 < y := by linarith
    have habs : |y| = y := abs_of_pos hy0
    have habs' : |-y| = y := by rw [abs_neg, habs]
    obtain ⟨a, -, e₁, he₁, he₁R, ha⟩ := hreach y (by rw [habs]; exact hy1) (by rw [habs]; exact hyG)
      ∅ (by simp)
    obtain ⟨b, hb, e₂, he₂, he₂R, hb'⟩ := hreach y (by rw [habs]; exact hy1)
      (by rw [habs]; exact hyG) {a.val} (by simp)
    obtain ⟨c, -, e₃, he₃, he₃R, hc⟩ := hreach (-y) (by rw [habs']; exact hy1)
      (by rw [habs']; exact hyG) ∅ (by simp)
    obtain ⟨d, hd, e₄, he₄, he₄R, hd'⟩ := hreach (-y) (by rw [habs']; exact hy1)
      (by rw [habs']; exact hyG) {c.val} (by simp)
    rw [habs] at he₁R he₂R
    rw [habs'] at he₃R he₄R
    have hab : b.val ≠ a.val := by simpa using hb
    have hcd : d.val ≠ c.val := by simpa using hd
    have hcoord : ∀ (j : Fin alg.1.k) (e x : ℝ),
        alg.1.γ (refInst w₀.1 H) alg.1.coins j e = !₂[x, 0] → p j.val e = x := by
      intro j e x h
      rw [hp j e, h]
      simp
    have ha3 : a.val < 3 := by have := a.isLt; omega
    have hb3 : b.val < 3 := by have := b.isLt; omega
    have hc3 : c.val < 3 := by have := c.isLt; omega
    have hd3 : d.val < 3 := by have := d.isLt; omega
    have hpig : a.val = c.val ∨ a.val = d.val ∨ b.val = c.val ∨ b.val = d.val := by omega
    rcases hpig with h | h | h | h
    · refine ⟨a.val, ha3, ⟨e₁, he₁, he₁R, hcoord a e₁ y ha⟩, ⟨e₃, he₃, he₃R, ?_⟩⟩
      rw [h]; exact hcoord c e₃ (-y) hc
    · refine ⟨a.val, ha3, ⟨e₁, he₁, he₁R, hcoord a e₁ y ha⟩, ⟨e₄, he₄, he₄R, ?_⟩⟩
      rw [h]; exact hcoord d e₄ (-y) hd'
    · refine ⟨b.val, hb3, ⟨e₂, he₂, he₂R, hcoord b e₂ y hb'⟩, ⟨e₃, he₃, he₃R, ?_⟩⟩
      rw [h]; exact hcoord c e₃ (-y) hc
    · refine ⟨b.val, hb3, ⟨e₂, he₂, he₂R, hcoord b e₂ y hb'⟩, ⟨e₄, he₄, he₄R, ?_⟩⟩
      rw [h]; exact hcoord d e₄ (-y) hd'

/-! ## The rows -/

/-- **[Kupavskii2018Lower, Theorem 1] at `f = 1`, `k ∈ {2, 3}`**: every strategy of `k`
robots that finds the target (with one crash) in every instance it admits claims a ratio of
at least `2ρ^ρ/(ρ−1)^{ρ−1} + 1`, `ρ = 4/k`: `9` for two robots, `(8/3)·4^{1/3} + 1` for
three.  The bound is attained at every instance (the claimed ratio is the constant `T`). -/
theorem obligation_lb_Kupavskii2018Lower_line_crash_0 :
    Claims.linear_search.obligation_lb_Kupavskii2018Lower_line_crash_0
      Models.model_line_crash rfl := by
  apply RNeedsAt.of_attained
  intro alg hsol w₀ hw₀ hD
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hteam : Models.model_line_crash.team w₀ = w₀.1.k := rfl
  have hcost : Models.model_line_crash.cost alg w₀ = alg.1.T := by
    show alg.1.dist.expect
        (fun _ => measureOf Models.parts_line_crash alg.1 w₀.1) = _
    have hmeasure : measureOf Models.parts_line_crash alg.1 w₀.1 = alg.1.T :=
      rfl
    rw [hmeasure, SearchDistribution.expect_const]
  have hkk : alg.1.k = w₀.1.k := hw₀.symm
  have hrange : 2 ≤ w₀.1.k ∧ w₀.1.k < 4 := by
    obtain ⟨h1, h2⟩ := hD
    rw [hteam] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [hcost]
  simp only [hteam]
  rcases (show w₀.1.k = 2 ∨ w₀.1.k = 3 by omega) with h2 | h3
  · rw [h2, CrashLine.bound_two]
    exact nine_le_T_two alg hsol w₀ hw₀ (by rw [hkk, h2])
  · rw [h3, CrashLine.bound_three]
    exact T3_le_T_three alg hsol w₀ hw₀ (by rw [hkk, h3])

/-- **The optimality of the variant "`k` robots on a line, one crash"** for `k ∈ {2, 3}`: the
proportional schedules of `CrashLine.lean` and the lower bound. -/
theorem obligation_optimal_time_line_crash :
    Claims.linear_search.obligation_optimal_time_line_crash Models.model_line_crash rfl :=
  ⟨CrashLine.obligation_Czyzowicz2019FaultyLine_line_crash_0,
    obligation_lb_Kupavskii2018Lower_line_crash_0⟩

end

end MobilityMatters.Survey.LinearSearch.CrashLower
