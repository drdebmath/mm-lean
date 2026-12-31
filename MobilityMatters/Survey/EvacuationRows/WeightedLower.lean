module

public import MobilityMatters.Survey.EvacuationRows.LineRows
public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Hits
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LineWeightedWireless

@[expose] public section

/-!
# Weighted evacuation of two robots on the line: every algorithm needs `1 + √(2W/(1+W))`

[Georgiou2023WeightedLine] Theorem 3.6 (wireless; it holds face-to-face, since a face-to-face
algorithm is a wireless one).  The cost of an algorithm is `(t₁ + W t₂)/(1 + W)`, where the
light robot `0` stays at the exit from `t₁` and the heavy robot `1` from `t₂`, against
`T · |x|`.  The proof here reorganises the source's Lemmas 3.4–3.5:

* `ref` is the motion before any discovery: the run of an exit beyond the distance `t` at the
  time `t` (`ref_eq`: two runs agree until a discovery, the generated `CommOk`);
* (observation, `observe`) if no robot of `ref` has been at `z` by `τ`, then in the run of `z`
  the robots are at `ref τ` at the time `τ` (`unvisited`, by the first discovery and
  continuity), so `(1+W)τ + |z - r₀| + W|z - r₁| ≤ T|z|(1+W)`;
* (the heavy robot, `heavy_bound`) with the exits `±(t + ε)`: `W(t ± r₁(t)) ≤ D t`,
  `D = (T-1)(1+W)`, so the heavy robot stays within `σ⁺ t`, `σ = D/W - 1`;
* (the sum, at a time `τ`) exits beyond everything visited on both sides cancel the
  positions: `2τ ≤ (T-1)(Z + Z')`; with the light robot's extents `la, ra` (it visited both
  by `τ`, so `2 min + max ≤ τ`), `Z + Z' ≤ τ + B`, `B ≤ 1 + σ⁺τ`;
* hence `2 ≤ (T-1)(1+σ⁺)`, which is `T ≥ 1 + √(2W/(1+W))`.

The rows: `lb_Georgiou2023WeightedLine_line_weighted_wireless_0` and `…_f2f_0` (the generated
`RNeedsAt` per weight, attained); solvers in the same models: the stopped doubling plan
(`LineRows.stoppedDoublingWireless`, `…F2F`).

**The legacy upper row (one algorithm for every weight) is false**
(`not_legacy_Georgiou2023WeightedLine_line_weighted_wireless_0`); since 12 Nov 2026 the row is
generated one weight at a time and is proved (`Georgiou2023WeightedLine_line_weighted_wireless_0`,
`optimal_time_line_weighted_wireless`).  The legacy reading:
it asks one algorithm whose measure, the constant `T`, is at most `1 + √(2W/(1+W))` for every
weight `W`, hence `T ≤ 2` (`W = 1`), and that solves the weight-`2` instances, which needs
`T ≥ 1 + √(4/3) > 2`.  The survey's bound is per weight (`w` known, the algorithm depends on
it): `weighted_wireless_rclaim_per_weight` proves it in that reading.
-/

namespace MobilityMatters.Survey.EvacuationRows.WeightedLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationRows.LinePlan
open MobilityMatters.Survey.EvacuationRows.LineRows

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## Real-analysis helpers -/

/-- A bound that holds up to `c ε` for every small `ε > 0` holds. -/
theorem le_of_eps {a b c : ℝ} (h : ∀ ε, 0 < ε → ε ≤ 1 → a ≤ b + c * ε) : a ≤ b := by
  by_contra hab
  push_neg at hab
  rcases le_or_gt c 0 with hc | hc
  · have := h 1 one_pos le_rfl
    nlinarith
  · set ε := min 1 ((a - b) / (2 * c)) with hεdef
    have hε : 0 < ε := lt_min one_pos (div_pos (by linarith) (by linarith))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ (a - b) / (2 * c) := min_le_right _ _
    have h1 := h ε hε hε1
    rw [le_div_iff₀ (by linarith)] at hε2
    nlinarith

/-- The first time some robot is at `p`. -/
theorem first_hit {k : ℕ} {γ : Fin k → ℝ → E} {p : E} (hspeed : ∀ i, SpeedBounded 1 (γ i))
    (hne : ∃ j t, 0 ≤ t ∧ γ j t = p) :
    ∃ F : ℝ, 0 ≤ F ∧ (∃ j, γ j F = p) ∧ ∀ j t, 0 ≤ t → γ j t = p → F ≤ t := by
  classical
  choose! f hf0 hfp hfmin using
    fun i (h : ∃ t, 0 ≤ t ∧ γ i t = p) =>
      MobilityMatters.Survey.EvacuationDisk.WirelessLower.hit_spec (hspeed i) h
  let S := Finset.univ.filter (fun j : Fin k => ∃ t, 0 ≤ t ∧ γ j t = p)
  obtain ⟨j₀, hj₀⟩ := hne
  have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  obtain ⟨i₀, hi₀S, hi₀min⟩ := S.exists_min_image f hS
  have hi₀ := (Finset.mem_filter.mp hi₀S).2
  refine ⟨f i₀, hf0 i₀ hi₀, ⟨i₀, hfp i₀ hi₀⟩, fun j t ht0 ht => ?_⟩
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht0, ht⟩
  exact (hi₀min j hjS).trans (hfmin j ⟨t, ht0, ht⟩ t ht0 ht)

/-- Two unit-speed motions that agree before `F > 0` agree at `F`. -/
theorem cont_eq {f g : ℝ → E} (hf : SpeedBounded 1 f) (hg : SpeedBounded 1 g) {F : ℝ}
    (hF : 0 < F) (h : ∀ v, 0 ≤ v → v < F → f v = g v) : f F = g F := by
  have hd : dist (f F) (g F) ≤ 0 := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    set v := max 0 (F - ε / 4) with hv
    have hv0 : 0 ≤ v := le_max_left _ _
    have hvF : v < F := max_lt hF (by linarith)
    have hFv : F - v ≤ ε / 4 := by have := le_max_right 0 (F - ε / 4); linarith
    have h1 := hf v F hv0 hvF.le
    have h2 := hg v F hv0 hvF.le
    have e := h v hv0 hvF
    have e1 : dist (f F) (f v) = dist (f v) (f F) := dist_comm _ _
    have e2 : dist (f v) (g F) = dist (g v) (g F) := by rw [e]
    linarith [dist_triangle (f F) (f v) (g F)]
  exact dist_le_zero.mp hd

/-- The distance from the origin to the point `!₂[x, 0]` on the line is `|x|`. -/
theorem dist_zero_line (x : ℝ) : dist (0 : E) (!₂[x, 0]) = |x| := by
  rw [zero_eq_linePoint, dist_line, zero_sub, abs_neg]

/-! ## The instances -/

/-- The instance of weight `W` whose exit is `(x, 0)`. -/
noncomputable def inst (W x : ℝ) : SearchInstance :=
  { instanceOf .line .one 2 with hidden := !₂[x, 0], exits := {!₂[x, 0]}, weight := W }

/-- The instances are well formed (stated over the parts of the composed engine since task 90: the
unit speeds meet the speed profile, and a weight at least `1` the weight condition, which the
reference engine gave for every axes record; checked equivalent in
`Assemble/Search/RestateCheckCleanup.lean`). -/
theorem inst_wf {P : Parts} (hline : P.domain = Family.Domain.Line.meaning)
    (hex : P.exits = Family.Exits.One.meaning) (hrob : P.robots = Family.Robots.Two.meaning)
    (hsp : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) (fun _ => 1))
    (hwt : ∀ w : SearchInstance, 1 ≤ w.weight → P.goal.weightOk w)
    {W x : ℝ} (hW : 1 ≤ W) (hx : 1 ≤ |x|) :
    WellFormed P (inst W x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hsp, hwt _ hW⟩
  · rw [hrob]; rfl
  · rw [hex]; show ({!₂[x, 0]} : Finset E).card = 1; simp
  · rw [hline]
    exact ⟨rfl, hx, rfl, rfl, Finset.mem_singleton_self _⟩
  · show (0 : ℕ) < 2; norm_num
  · show (0 : ℕ) < 2; norm_num
  · show (∅ : Finset ℕ).card ≤ _; simp

/-- The weight-`W` instances with exits `(x, 0)` and `(x', 0)` have the same shape. -/
theorem inst_shape (W x x' : ℝ) : SameShape (inst W x) (inst W x') := by
  simp [SameShape, inst]

/-! ## What the lower bound reads of an algorithm -/

/-- The facts the adversary reads, on the instances of weight `W`. -/
structure Hyp (A : SearchStrategy) (W : ℝ) : Prop where
  k2 : A.k = 2
  start : ∀ x, 1 ≤ |x| → ∀ i, A.γ (inst W x) A.coins i 0 = 0
  speed : ∀ x, 1 ≤ |x| → ∀ i, SpeedBounded 1 (A.γ (inst W x) A.coins i)
  line : ∀ x, 1 ≤ |x| → ∀ i t, 0 ≤ t → (A.γ (inst W x) A.coins i t) 1 = 0
  agree : ∀ x x', 1 ≤ |x| → 1 ≤ |x'| → ∀ i s,
    A.γ (inst W x) A.coins i s ≠ A.γ (inst W x') A.coins i s →
    ∃ j u, 0 ≤ u ∧ u ≤ s ∧ (Found A (inst W x) j u ∨ Found A (inst W x') j u)
  solve : ∀ x, 1 ≤ |x| →
    Family.Evacuation.Goal.Weighted.meaning.within Model.Algorithm.Deterministic.meaning A (inst W x)

/-- The facts, from admissibility in a fault-free line variant of two robots. -/
theorem hyp_of {P : Parts} (hline : P.domain = Family.Domain.Line.meaning)
    (hex : P.exits = Family.Exits.One.meaning) (hrob : P.robots = Family.Robots.Two.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning)
    (hsp : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) (fun _ => 1))
    (hwt : ∀ w : SearchInstance, 1 ≤ w.weight → P.goal.weightOk w)
    (hstart : P.goal.startOk = Goal.commonStart)
    {A : SearchStrategy} (hA : Admissible P A) {W : ℝ}
    (hW : 1 ≤ W)
    (hsol : ∀ x, 1 ≤ |x| →
      Family.Evacuation.Goal.Weighted.meaning.within Model.Algorithm.Deterministic.meaning A
        (inst W x)) :
    Hyp A W := by
  have wf : ∀ x, 1 ≤ |x| → WellFormed P (inst W x) :=
    fun x hx => inst_wf hline hex hrob hsp hwt hW hx
  refine ⟨?_, ?_, ?_, ?_, ?_, hsol⟩
  · have := hA.1; rw [hrob] at this; exact this
  · intro x hx i
    have := hA.2.1 _ (wf x hx)
    rw [hstart] at this
    exact this A.coins i
  · intro x hx i
    have := hA.2.2.1 _ (wf x hx)
    rw [hspeeds] at this
    exact this i
  · intro x hx i t ht
    have := hA.2.2.2.1 _ (wf x hx) A.coins i t ht
    have hd := domainOk_line hline (wf x hx)
    rw [hd.2.2.1] at this
    exact this
  · intro x x' hx hx' i s hne
    exact CommOk.found_of_none hfaults (hA.2.2.2.2.1 _ _ (wf x hx) (wf x' hx'))
      (inst_shape W x x') A.coins i s hne

/-! ## The adversary -/

/-- For `t ≥ 0`, `t + 1` is nonnegative, so its absolute value is `t + 1` itself. -/
theorem abs_succ {t : ℝ} (ht : 0 ≤ t) : |t + 1| = t + 1 := abs_of_nonneg (by linarith)

section Adversary

variable {A : SearchStrategy} {W : ℝ} (h : Hyp A W)
include h

/-- Robot `i`, starting at the origin and moving at unit speed, is within distance `t` of the origin at time `t ≥ 0` in the run of the instance `inst W x`, for `1 ≤ |x|`. -/
theorem norm_le {x : ℝ} (hx : 1 ≤ |x|) (i : Fin A.k) {t : ℝ} (ht : 0 ≤ t) :
    dist (0 : E) (A.γ (inst W x) A.coins i t) ≤ t := by
  have := h.speed x hx i 0 t le_rfl ht
  rw [h.start x hx i] at this
  linarith

/-- Robot `j` cannot be at the exit `!₂[X, 0]` at a time `u < |X|`: reaching it would require distance `|X| > u`, beyond the unit-speed bound from the origin. -/
theorem not_at_far {X : ℝ} (hX : 1 ≤ |X|) (j : Fin A.k) {u : ℝ} (hu : 0 ≤ u) (huX : u < |X|) :
    A.γ (inst W X) A.coins j u ≠ !₂[X, 0] := by
  intro he
  have := norm_le h hX j hu
  rw [he, dist_zero_line] at this
  linarith

/-- Two runs agree at `s` when the first has no discovery by `s` and the second's exit is
beyond `s`. -/
theorem far_agree {x X : ℝ} (hx : 1 ≤ |x|) (hX : 1 ≤ |X|) {s : ℝ} (hsX : s < |X|)
    (hno : ∀ j u, 0 ≤ u → u ≤ s → A.γ (inst W x) A.coins j u ≠ !₂[x, 0]) (i : Fin A.k) :
    A.γ (inst W x) A.coins i s = A.γ (inst W X) A.coins i s := by
  by_contra hne
  obtain ⟨j, u, hu0, hus, hf | hf⟩ := h.agree x X hx hX i s hne
  · obtain ⟨s', hs'0, hs'u, hs'⟩ := hf
    exact hno j s' hs'0 (hs'u.trans hus) hs'
  · obtain ⟨s', hs'0, hs'u, hs'⟩ := hf
    exact not_at_far h hX j hs'0 (by linarith) hs'

/-- **The motion before any discovery**: at the time `t`, the run of the exit `t + 1`. -/
noncomputable def ref (_h : Hyp A W) (i : Fin A.k) (t : ℝ) : E :=
  A.γ (inst W (t + 1)) A.coins i t

/-- Before time `t < |X|`, no robot of the run of `inst W X` (with `1 ≤ |X|`) has discovered the exit, so robot `i` is at time `t` where the reference motion `ref h i` puts it. -/
theorem ref_eq {X : ℝ} (hX : 1 ≤ |X|) {t : ℝ} (ht : 0 ≤ t) (htX : t < |X|) (i : Fin A.k) :
    A.γ (inst W X) A.coins i t = ref h i t := by
  have h1 : 1 ≤ |t + 1| := by rw [abs_succ ht]; linarith
  exact far_agree h hX h1 (by rw [abs_succ ht]; linarith)
    (fun j u hu0 hut => not_at_far h hX j hu0 (by linarith)) i

/-- The reference motion `ref h i` of robot `i` is unit-speed bounded: it agrees with the run of `inst W (t + 1)` on each interval `[s, t]`. -/
theorem ref_speed (i : Fin A.k) : SpeedBounded 1 (ref h i) := by
  intro s t hs hst
  have h1 : 1 ≤ |t + 1| := by rw [abs_succ (hs.trans hst)]; linarith
  rw [← ref_eq h h1 hs (by rw [abs_succ (hs.trans hst)]; linarith) i]
  exact h.speed _ h1 i s t hs hst

/-- For `t ≥ 0`, the reference position `ref h i t` lies on the line: it is the point `!₂[(ref h i t) 0, 0]` with the same first coordinate. -/
theorem ref_line (i : Fin A.k) {t : ℝ} (ht : 0 ≤ t) : ref h i t = !₂[(ref h i t) 0, 0] := by
  have h1 : 1 ≤ |t + 1| := by rw [abs_succ ht]; linarith
  exact linePoint_eq (h.line _ h1 i t ht)

/-- The scalar reference motion. -/
noncomputable def rf (i : Fin A.k) (t : ℝ) : ℝ := (ref h i t) 0

/-- The scalar reference coordinate `rf h i t` (the first coordinate of `ref h i t`) satisfies `|rf h i t| ≤ t` for `t ≥ 0`, by the unit-speed bound and the line property. -/
theorem rf_bound (i : Fin A.k) {t : ℝ} (ht : 0 ≤ t) : |rf h i t| ≤ t := by
  have h1 : 1 ≤ |t + 1| := by rw [abs_succ ht]; linarith
  have := norm_le h h1 i ht
  change dist (0 : E) (ref h i t) ≤ t at this
  rw [ref_line h i ht, dist_zero_line] at this
  exact this

/-- The scalar reference motion `rf h i` is `1`-Lipschitz on `s ≤ t` with `0 ≤ s`: `|rf h i t - rf h i s| ≤ t - s`, from `ref_speed` and the line property. -/
theorem rf_lip (i : Fin A.k) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |rf h i t - rf h i s| ≤ t - s := by
  have := ref_speed h i s t hs hst
  rw [ref_line h i hs, ref_line h i (hs.trans hst), dist_line, abs_sub_comm] at this
  simpa [rf] using this

/-- **No discovery of an exit the reference motion has not visited.**  In the run of `z`, if
`ref` has not been at `z` by `τ`, the robots are at `ref` at the time `τ`. -/
theorem unvisited {τ z : ℝ} (hτ : 0 ≤ τ) (hz : 1 ≤ |z|)
    (hu : ∀ j u, 0 ≤ u → u ≤ τ → rf h j u ≠ z) (i : Fin A.k) :
    A.γ (inst W z) A.coins i τ = ref h i τ := by
  have hno : ∀ j u, 0 ≤ u → u ≤ τ → A.γ (inst W z) A.coins j u ≠ !₂[z, 0] := by
    by_contra hc
    push_neg at hc
    obtain ⟨j, u, hu0, huτ, hju⟩ := hc
    obtain ⟨F, hF0, ⟨j', hj'⟩, hFmin⟩ := first_hit (h.speed z hz) ⟨j, u, hu0, hju⟩
    have hFu : F ≤ u := hFmin j u hu0 hju
    have hFpos : 0 < F := by
      rcases hF0.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        rw [← heq, h.start z hz j'] at hj'
        have := dist_zero_line z
        rw [← hj', dist_self] at this
        linarith
    have hbefore : ∀ v, 0 ≤ v → v < F →
        A.γ (inst W z) A.coins j' v = ref h j' v := by
      intro v hv hvF
      have h1 : 1 ≤ |v + 1| := by rw [abs_succ hv]; linarith
      exact far_agree h hz h1 (by rw [abs_succ hv]; linarith)
        (fun j u hu0 huv hjz => absurd (hFmin j u hu0 hjz) (by linarith)) j'
    have hcont := cont_eq (h.speed z hz j') (ref_speed h j') hFpos hbefore
    rw [hj', ref_line h j' hF0] at hcont
    have : rf h j' F = z := by
      have := congrArg (fun p : E => p 0) hcont
      simpa [rf] using this.symm
    exact hu j' F hF0 (hFu.trans huτ) this
  have h1 : 1 ≤ |τ + 1| := by rw [abs_succ hτ]; linarith
  exact far_agree h hz h1 (by rw [abs_succ hτ]; linarith) hno i

/-- The light robot `0` and the heavy robot `1`. -/
def light : Fin A.k := ⟨0, by rw [h.k2]; norm_num⟩
/-- The heavy robot: robot index `1`, which exists because `h.k2` gives `A.k = 2`. -/
def heavy : Fin A.k := ⟨1, by rw [h.k2]; norm_num⟩

/-- With `h.k2 : A.k = 2`, every robot `j` is either the light robot `light h` (index `0`) or the heavy robot `heavy h` (index `1`). -/
theorem robot_cases (j : Fin A.k) : j = light h ∨ j = heavy h := by
  have := j.isLt
  have hk := h.k2
  rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext h1)

/-- **The observation** ([Georgiou2023WeightedLine] Observation 3.3). -/
theorem observe (hW : 1 ≤ W) {τ z : ℝ} (hτ : 0 ≤ τ) (hz : 1 ≤ |z|)
    (hu : ∀ j u, 0 ≤ u → u ≤ τ → rf h j u ≠ z) :
    (1 + W) * τ + |z - rf h (light h) τ| + W * |z - rf h (heavy h) τ| ≤
      A.T * |z| * (1 + W) := by
  obtain ⟨a, b, t₁, t₂, ha, hb, ht₁, ht₂, ⟨e₁, he₁, hs₁⟩, ⟨e₂, he₂, hs₂⟩, hwt⟩ :=
    h.solve z hz hW
  have he₁' : e₁ = !₂[z, 0] := Finset.mem_singleton.mp he₁
  have he₂' : e₂ = !₂[z, 0] := Finset.mem_singleton.mp he₂
  have hal : a = light h := Fin.ext ha
  have hbh : b = heavy h := Fin.ext hb
  -- every robot reaches the exit for good only after `τ + |z - ref τ|`
  have arrive : ∀ (c : Fin A.k) (t : ℝ), 0 ≤ t →
      (∀ s, t ≤ s → A.γ (inst W z) A.coins c s = !₂[z, 0]) → τ + |z - rf h c τ| ≤ t := by
    intro c t _ hst
    have hγ := unvisited h hτ hz hu c
    have hne : rf h c τ ≠ z := hu c τ hτ le_rfl
    by_cases htτ : t ≤ τ
    · exfalso
      have := hst τ htτ
      rw [hγ, ref_line h c hτ] at this
      have := congrArg (fun p : E => p 0) this
      exact hne (by simpa [rf] using this)
    · have hsp := h.speed z hz c τ t hτ (le_of_lt (not_le.mp htτ))
      rw [hγ, hst t le_rfl, ref_line h c hτ, dist_line] at hsp
      have : |z - rf h c τ| = |(ref h c τ) 0 - z| := by rw [abs_sub_comm]; rfl
      linarith
  have h₁ := arrive a t₁ ht₁ (fun s hs => (hs₁ s hs).trans he₁')
  have h₂ := arrive b t₂ ht₂ (fun s hs => (hs₂ s hs).trans he₂')
  rw [hal] at h₁
  rw [hbh] at h₂
  have hd : dist (inst W z).start (inst W z).hidden = |z| := dist_zero_line z
  change weightedTime W t₁ t₂ ≤ A.T * dist (inst W z).start (inst W z).hidden at hwt
  rw [hd, weightedTime, div_le_iff₀ (by linarith)] at hwt
  nlinarith

/-- **The heavy robot stays near the origin** ([Georgiou2023WeightedLine] Lemma 3.4):
`W(t ± r₁(t)) ≤ (T-1)(1+W) t` for `t ≥ 1`. -/
theorem heavy_bound (hW : 1 ≤ W) {t : ℝ} (ht : 1 ≤ t) :
    W * (t + rf h (heavy h) t) ≤ (A.T - 1) * (1 + W) * t ∧
      W * (t - rf h (heavy h) t) ≤ (A.T - 1) * (1 + W) * t := by
  have ht0 : 0 ≤ t := by linarith
  have hb0 := abs_le.mp (rf_bound h (light h) ht0)
  have hb1 := abs_le.mp (rf_bound h (heavy h) ht0)
  have unv : ∀ ε, 0 < ε → ∀ z, |z| = t + ε → ∀ j u, 0 ≤ u → u ≤ t → rf h j u ≠ z := by
    intro ε hε z hz j u hu0 hut he
    have := rf_bound h j hu0
    rw [he, hz] at this
    linarith
  constructor
  · apply le_of_eps (c := (A.T - 1) * (1 + W))
    intro ε hε _
    have hz : |-(t + ε)| = t + ε := by rw [abs_neg, abs_of_pos (by linarith)]
    have := observe h hW ht0 (by rw [hz]; linarith) (unv ε hε _ hz)
    rw [hz, show -(t + ε) - rf h (light h) t = -(t + ε + rf h (light h) t) by ring,
      show -(t + ε) - rf h (heavy h) t = -(t + ε + rf h (heavy h) t) by ring, abs_neg, abs_neg,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at this
    nlinarith
  · apply le_of_eps (c := (A.T - 1) * (1 + W))
    intro ε hε _
    have hz : |t + ε| = t + ε := abs_of_pos (by linarith)
    have := observe h hW ht0 (by rw [hz]; linarith) (unv ε hε _ hz)
    rw [hz, abs_of_nonneg (show 0 ≤ t + ε - rf h (light h) t by linarith),
      abs_of_nonneg (show 0 ≤ t + ε - rf h (heavy h) t by linarith)] at this
    nlinarith

/-- **The sum at the time `τ`** : with exits `Z` and `-Z'` beyond every visited point,
`2τ ≤ (T - 1)(Z + Z')`. -/
theorem sum_bound (hW : 1 ≤ W) {τ Z Z' : ℝ} (hτ : 0 ≤ τ) (hZ : 1 ≤ Z) (hZ' : 1 ≤ Z')
    (hr : ∀ j u, 0 ≤ u → u ≤ τ → rf h j u < Z) (hl : ∀ j u, 0 ≤ u → u ≤ τ → -Z' < rf h j u) :
    2 * τ ≤ (A.T - 1) * (Z + Z') := by
  have hZa : |Z| = Z := abs_of_pos (by linarith)
  have hZb : |-Z'| = Z' := by rw [abs_neg, abs_of_pos (by linarith)]
  have o1 := observe h hW hτ (by rw [hZa]; exact hZ)
    (fun j u hu0 huτ he => by have := hr j u hu0 huτ; linarith)
  have o2 := observe h hW hτ (by rw [hZb]; exact hZ')
    (fun j u hu0 huτ he => by have := hl j u hu0 huτ; linarith)
  have r0 := hr (light h) τ hτ le_rfl
  have r1 := hr (heavy h) τ hτ le_rfl
  have l0 := hl (light h) τ hτ le_rfl
  have l1 := hl (heavy h) τ hτ le_rfl
  rw [hZa, abs_of_pos (by linarith), abs_of_pos (show 0 < Z - rf h (heavy h) τ by linarith)]
    at o1
  rw [hZb, show -Z' - rf h (light h) τ = -(Z' + rf h (light h) τ) by ring,
    show -Z' - rf h (heavy h) τ = -(Z' + rf h (heavy h) τ) by ring, abs_neg, abs_neg,
    abs_of_pos (by linarith), abs_of_pos (show 0 < Z' + rf h (heavy h) τ by linarith)] at o2
  nlinarith

/-- **[Georgiou2023WeightedLine] Theorem 3.6**: `T ≥ 1 + √(2W/(1+W))`. -/
theorem lower (hW : 1 ≤ W) : 1 + Real.sqrt (2 * W / (1 + W)) ≤ A.T := by
  have hW0 : 0 < W := by linarith
  set c := A.T - 1 with hcdef
  set σ := c * (1 + W) / W - 1 with hσdef
  set σp := max σ 0 with hσp
  have hσp0 : 0 ≤ σp := le_max_right _ _
  -- the heavy robot's extent
  have heavyExt : ∀ τ, 1 ≤ τ → ∀ u, 0 ≤ u → u ≤ τ →
      |rf h (heavy h) u| ≤ min τ (max 1 (σp * τ)) := by
    intro τ hτ u hu0 huτ
    have hb := rf_bound h (heavy h) hu0
    refine le_min (hb.trans huτ) ?_
    rcases le_or_gt u 1 with hu1 | hu1
    · exact (hb.trans hu1).trans (le_max_left _ _)
    · obtain ⟨h1, h2⟩ := heavy_bound h hW hu1.le
      rw [← hcdef] at h1 h2
      have : |rf h (heavy h) u| ≤ σ * u := by
        rw [abs_le]
        have e' : σ * u * W = c * (1 + W) * u - W * u := by
          rw [hσdef]; field_simp
        constructor <;> nlinarith
      refine this.trans (le_trans ?_ (le_max_right _ _))
      calc σ * u ≤ σp * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu0
        _ ≤ σp * τ := mul_le_mul_of_nonneg_left huτ hσp0
  -- the bound at every time `τ ≥ 1`
  have key : ∀ τ, 1 ≤ τ → 0 ≤ c ∧ 2 * τ ≤ c * (τ + 1 + σp * τ) := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := by linarith
    set B := min τ (max 1 (σp * τ)) with hB
    have hB1 : 1 ≤ B := le_min hτ (le_max_left _ _)
    have hBτ : B ≤ τ := min_le_left _ _
    have hB' : B ≤ 1 + σp * τ := (min_le_right _ _).trans
      (max_le (by nlinarith) (by linarith))
    -- the light robot's extents
    have hcont : ContinuousOn (rf h (light h)) (Set.Icc 0 τ) := by
      have : LipschitzOnWith 1 (rf h (light h)) (Set.Icc 0 τ) := by
        apply LipschitzOnWith.of_dist_le_mul
        intro p hp q hq
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
        rcases le_total q p with hqp | hpq
        · rw [abs_of_nonneg (by linarith : 0 ≤ p - q)]; exact rf_lip h _ hq.1 hqp
        · rw [abs_sub_comm, abs_sub_comm p q, abs_of_nonneg (by linarith : 0 ≤ q - p)]
          exact rf_lip h _ hp.1 hpq
      exact this.continuousOn
    have hne : (Set.Icc (0 : ℝ) τ).Nonempty := ⟨0, le_rfl, hτ0⟩
    obtain ⟨s2, hs2, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
    obtain ⟨s1, hs1, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
    set ra := rf h (light h) s2 with hra
    set la := -rf h (light h) s1 with hla
    have h00 : rf h (light h) 0 = 0 := by
      have := rf_bound h (light h) (le_refl (0 : ℝ))
      exact abs_nonpos_iff.mp this
    have hra0 : 0 ≤ ra := by
      have h0' : rf h (light h) 0 ≤ ra := hmax ⟨le_rfl, hτ0⟩
      rw [h00] at h0'; exact h0'
    have hla0 : 0 ≤ la := by
      have h0' : rf h (light h) s1 ≤ rf h (light h) 0 := hmin ⟨le_rfl, hτ0⟩
      rw [h00] at h0'; simp only [hla]; linarith
    have hrab := abs_le.mp (rf_bound h (light h) hs2.1)
    have hlab := abs_le.mp (rf_bound h (light h) hs1.1)
    have hext : la + ra + min la ra ≤ τ := by
      rcases le_total s1 s2 with h12 | h21
      · have := rf_lip h (light h) hs1.1 h12
        rw [abs_le] at this
        have : 2 * la + ra ≤ τ := by linarith [hs2.2]
        have := min_le_left la ra
        linarith
      · have := rf_lip h (light h) hs2.1 h21
        rw [abs_le] at this
        have : 2 * ra + la ≤ τ := by linarith [hs1.2]
        have := min_le_right la ra
        linarith
    have hsum : max ra B + max la B ≤ τ + B := by
      rcases le_total ra B with h1 | h1 <;> rcases le_total la B with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2]; linarith
      · rw [max_eq_right h1, max_eq_left h2]
        have : la ≤ τ := by linarith [min_le_left la ra, min_le_right la ra, le_min hla0 hra0]
        linarith
      · rw [max_eq_left h1, max_eq_right h2]
        have : ra ≤ τ := by linarith [min_le_left la ra, min_le_right la ra, le_min hla0 hra0]
        linarith
      · rw [max_eq_left h1, max_eq_left h2]
        linarith [le_min hla0 hra0]
    -- the exits beyond everything visited
    have hmain : 2 * τ ≤ c * (max ra B + max la B) := by
      apply le_of_eps (c := 2 * c)
      intro ε hε _
      have := sum_bound h hW hτ0 (Z := max ra B + ε) (Z' := max la B + ε)
        (by linarith [le_max_right ra B]) (by linarith [le_max_right la B])
        (fun j u hu0 huτ => by
          rcases robot_cases h j with rfl | rfl
          · have h' : rf h (light h) u ≤ ra := hmax ⟨hu0, huτ⟩
            linarith [le_max_left ra B]
          · have := abs_le.mp (heavyExt τ hτ u hu0 huτ)
            linarith [le_max_right ra B])
        (fun j u hu0 huτ => by
          rcases robot_cases h j with rfl | rfl
          · have h' : rf h (light h) s1 ≤ rf h (light h) u := hmin ⟨hu0, huτ⟩
            have : -la ≤ rf h (light h) u := by simp only [hla, neg_neg]; exact h'
            linarith [le_max_left la B]
          · have := abs_le.mp (heavyExt τ hτ u hu0 huτ)
            linarith [le_max_right la B])
      linarith
    have hc0 : 0 ≤ c := by
      by_contra hneg
      push_neg at hneg
      have : 0 < max ra B + max la B := by linarith [le_max_right ra B, le_max_right la B]
      nlinarith
    refine ⟨hc0, ?_⟩
    calc 2 * τ ≤ c * (max ra B + max la B) := hmain
      _ ≤ c * (τ + B) := mul_le_mul_of_nonneg_left hsum hc0
      _ ≤ c * (τ + 1 + σp * τ) := mul_le_mul_of_nonneg_left (by linarith) hc0
  have hc0 := (key 1 le_rfl).1
  -- the limit `τ → ∞`
  have hlim : 2 ≤ c * (1 + σp) := by
    by_contra hlt
    push_neg at hlt
    set δ := 2 - c * (1 + σp) with hδ
    have hδ0 : 0 < δ := by linarith
    set τ := max 1 ((c + 1) / δ) with hτ
    have hτ1 : 1 ≤ τ := le_max_left _ _
    have hτδ : c + 1 ≤ δ * τ := by
      have := le_max_right 1 ((c + 1) / δ)
      rw [div_le_iff₀ hδ0] at this
      linarith
    have := (key τ hτ1).2
    nlinarith
  -- the algebra
  have hg := Real.mul_self_sqrt (show 0 ≤ 2 * W / (1 + W) by positivity)
  have hg0 := Real.sqrt_nonneg (2 * W / (1 + W))
  set g := Real.sqrt (2 * W / (1 + W)) with hgdef
  have hgW : g * g * (1 + W) = 2 * W := by rw [hg]; field_simp
  suffices hcg : g ≤ c by linarith
  by_contra hcg
  push_neg at hcg
  have h1W : 0 < 1 + W := by linarith
  rcases le_total 0 σ with hσ0 | hσ0
  · rw [show σp = σ from max_eq_left hσ0] at hlim
    have e : c * (1 + σ) * W = c * c * (1 + W) := by rw [hσdef]; field_simp; ring
    have hcc : c * c < g * g := mul_self_lt_mul_self hc0 hcg
    have a1 := mul_lt_mul_of_pos_right hcc h1W
    have a2 := mul_le_mul_of_nonneg_right hlim hW0.le
    nlinarith
  · rw [show σp = 0 from max_eq_right hσ0] at hlim
    have hg2 : g * g < 2 := by nlinarith
    have hc2 : 2 ≤ c := by linarith
    have : (2 : ℝ) * 2 ≤ c * c := mul_self_le_mul_self (by norm_num) hc2
    have hcc : c * c < g * g := mul_self_lt_mul_self hc0 hcg
    linarith

end Adversary

/-! ## The rows -/

/-- The facts of the lower bound for an algorithm of a weighted line model that solves every
admitted instance. -/
theorem wireless_hyp (A : Models.model_line_weighted_wireless.Algo)
    (hsol : ∀ w, Models.model_line_weighted_wireless.admits A w →
      Models.model_line_weighted_wireless.Solves A w) {W : ℝ} (hW : 1 ≤ W) : Hyp A.1 W := by
  have hk : A.1.k = 2 := A.2.1
  refine hyp_of (P := Models.parts_line_weighted_wireless) rfl rfl rfl rfl rfl trivial
    (fun w h => (Family.Evacuation.Goal.Weighted.weightOk_iff w).2 h) rfl A.2 hW ?_
  intro x hx
  exact hsol ⟨inst W x, inst_wf (P := Models.parts_line_weighted_wireless) rfl rfl rfl trivial
    (fun w h => (Family.Evacuation.Goal.Weighted.weightOk_iff w).2 h) hW hx⟩ hk.symm

theorem f2f_hyp (A : Models.model_line_weighted_f2f.Algo)
    (hsol : ∀ w, Models.model_line_weighted_f2f.admits A w →
      Models.model_line_weighted_f2f.Solves A w) {W : ℝ} (hW : 1 ≤ W) : Hyp A.1 W := by
  have hk : A.1.k = 2 := A.2.1
  refine hyp_of (P := Models.parts_line_weighted_f2f) rfl rfl rfl rfl rfl trivial
    (fun w h => (Family.Evacuation.Goal.Weighted.weightOk_iff w).2 h) rfl A.2 hW ?_
  intro x hx
  exact hsol ⟨inst W x, inst_wf (P := Models.parts_line_weighted_f2f) rfl rfl rfl trivial
    (fun w h => (Family.Evacuation.Goal.Weighted.weightOk_iff w).2 h) hW hx⟩ hk.symm

/-- **`obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0`**
([Georgiou2023WeightedLine] Theorem 3.6), over the generated model: for every weight, the
bound `1 + √(2w/(1+w))` (attained on the instance itself). -/
theorem lb_Georgiou2023WeightedLine_line_weighted_wireless_0 :
    Claims.evacuation.obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0
      Models.model_line_weighted_wireless Models.model_line_weighted_wireless_assumptions := by
  intro A hsol w₀ hadm _ ε hε
  refine ⟨w₀, hadm, rfl, ?_⟩
  have hW : 1 ≤ w₀.1.weight := weight_ge (P := Models.parts_line_weighted_wireless) rfl w₀.2
  have hT := lower (wireless_hyp A hsol hW) hW
  change _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  change 1 + Real.sqrt (2 * w₀.1.weight / (1 + w₀.1.weight)) - ε ≤ A.1.T
  linarith

/-- **`obligation_lb_Georgiou2023WeightedLine_line_weighted_f2f_0`** (the wireless bound; it
holds face-to-face), over the generated model. -/
theorem lb_Georgiou2023WeightedLine_line_weighted_f2f_0 :
    Claims.evacuation.obligation_lb_Georgiou2023WeightedLine_line_weighted_f2f_0
      Models.model_line_weighted_f2f Models.model_line_weighted_f2f_assumptions := by
  intro A hsol w₀ hadm _ ε hε
  refine ⟨w₀, hadm, rfl, ?_⟩
  have hW : 1 ≤ w₀.1.weight := weight_ge (P := Models.parts_line_weighted_f2f) rfl w₀.2
  have hT := lower (f2f_hyp A hsol hW) hW
  change _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  change 1 + Real.sqrt (2 * w₀.1.weight / (1 + w₀.1.weight)) - ε ≤ A.1.T
  linarith

/-- **Non-vacuity** of both lower bounds: the stopped doubling plan solves every instance of
both models, and the idle algorithm (cost `0`) is admitted. -/
theorem weighted_nonvacuous :
    (∀ w, Models.model_line_weighted_wireless.admits stoppedDoublingWireless w ∧
      Models.model_line_weighted_wireless.Solves stoppedDoublingWireless w) ∧
    (∀ w, Models.model_line_weighted_f2f.admits stoppedDoublingF2F w ∧
      Models.model_line_weighted_f2f.Solves stoppedDoublingF2F w) ∧
    (∃ A : Models.model_line_weighted_wireless.Algo, ∀ w,
      Models.model_line_weighted_wireless.admits A w ∧
        Models.model_line_weighted_wireless.cost A w = 0) ∧
    (∃ A : Models.model_line_weighted_f2f.Algo, ∀ w,
      Models.model_line_weighted_f2f.admits A w ∧ Models.model_line_weighted_f2f.cost A w = 0) :=
  ⟨fun w => ⟨w.2.1, stoppedDoublingWireless_solves w⟩,
    fun w => ⟨w.2.1, stoppedDoublingF2F_solves w⟩,
    ⟨⟨idleStrategy 2, idleStrategy_admissible Models.parts_line_weighted_wireless
        (show (2 : ℕ) = 2 from rfl) rfl (Or.inl rfl) line_startIn (Or.inl rfl)
        Model.Algorithm.Deterministic.admitsCoinFree⟩, fun w =>
      ⟨w.2.1, by
        change (idleStrategy 2).dist.expect (fun _ => (idleStrategy 2).T) = 0
        rw [SearchDistribution.expect_const]; rfl⟩⟩,
    ⟨⟨idleStrategy 2, idleStrategy_admissible Models.parts_line_weighted_f2f
        (show (2 : ℕ) = 2 from rfl) rfl (Or.inl rfl) line_startIn (Or.inl rfl)
        Model.Algorithm.Deterministic.admitsCoinFree⟩, fun w =>
      ⟨w.2.1, by
        change (idleStrategy 2).dist.expect (fun _ => (idleStrategy 2).T) = 0
        rw [SearchDistribution.expect_const]; rfl⟩⟩⟩

/-! ## The generated upper row is false: the measure does not depend on the weight -/

/-- The row `obligation_Georgiou2023WeightedLine_line_weighted_wireless_0` **as it was generated
before 12 Nov 2026**: one algorithm for every weight.  The fix queue (12 Nov 2026) emits the row
one weight at a time (`∀ W ≥ 1, RClaimAt … (weight = W) …`); this is the legacy statement. -/
def legacy_obligation_Georgiou2023WeightedLine_line_weighted_wireless_0 : Prop :=
  RClaimAt Models.model_line_weighted_wireless (Bound.finite) (Bound.finite) (Bound.finite)
    (fun _ => True) (fun w => (1 : ℝ) + Real.sqrt ((((2 : ℝ) *
      (Models.model_line_weighted_wireless.realParam .weight w)) /
      ((1 : ℝ) + (Models.model_line_weighted_wireless.realParam .weight w)))))

/-- The optimality row of `line-weighted-wireless` as generated before 12 Nov 2026. -/
def legacy_obligation_optimal_time_line_weighted_wireless : Prop :=
  legacy_obligation_Georgiou2023WeightedLine_line_weighted_wireless_0 ∧
    Claims.evacuation.obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0
      Models.model_line_weighted_wireless Models.model_line_weighted_wireless_assumptions

/-- **The legacy `obligation_Georgiou2023WeightedLine_line_weighted_wireless_0` is false**:
its algorithm would have the constant measure `T ≤ 1 + √(2·1/(1+1)) = 2` (an instance of
weight `1`) and solve the instances of weight `2`, which needs `T ≥ 1 + √(4/3) > 2`. -/
theorem not_legacy_Georgiou2023WeightedLine_line_weighted_wireless_0 :
    ¬ legacy_obligation_Georgiou2023WeightedLine_line_weighted_wireless_0 := by
  rintro ⟨A, -, -, -, -, hall⟩
  have hk : A.1.k = 2 := A.2.1
  have hx : (1 : ℝ) ≤ |2| := by norm_num
  have w1 : WellFormed Models.parts_line_weighted_wireless (inst 1 2) :=
    inst_wf rfl rfl rfl trivial (fun w h => (Family.Evacuation.Goal.Weighted.weightOk_iff w).2 h) le_rfl hx
  have hT := (hall ⟨inst 1 2, w1⟩ hk.symm trivial).2
  change A.1.dist.expect (fun _ => A.1.T) ≤ 1 + Real.sqrt (2 * 1 / (1 + 1)) at hT
  rw [SearchDistribution.expect_const, show (2 : ℝ) * 1 / (1 + 1) = 1 by norm_num,
    Real.sqrt_one] at hT
  have hsol : ∀ x, 1 ≤ |x| → Family.Evacuation.Goal.Weighted.meaning.within
      Model.Algorithm.Deterministic.meaning A.1 (inst 2 x) :=
    fun x hx => (hall ⟨inst 2 x, inst_wf (P := Models.parts_line_weighted_wireless) rfl rfl rfl
      trivial (fun w h => (Family.Evacuation.Goal.Weighted.weightOk_iff w).2 h) (by norm_num) hx⟩ hk.symm trivial).1
  have hyp := hyp_of (P := Models.parts_line_weighted_wireless) rfl rfl rfl rfl rfl trivial
    (fun w h => (Family.Evacuation.Goal.Weighted.weightOk_iff w).2 h) rfl A.2 (by norm_num) hsol
  have hlow := lower hyp (by norm_num)
  have hs : 1 < Real.sqrt (2 * 2 / (1 + 2)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- The legacy optimality row of `line-weighted-wireless` contains the false upper half. -/
theorem not_legacy_optimal_time_line_weighted_wireless :
    ¬ legacy_obligation_optimal_time_line_weighted_wireless :=
  fun h => not_legacy_Georgiou2023WeightedLine_line_weighted_wireless_0 h.1

/-- **The survey's upper bound in its own reading, one weight at a time** (the fix of the
generated row: the bound for the instances of one weight `W₀`, the algorithm depending on
`W₀`). -/
theorem weighted_wireless_rclaim_per_weight (W₀ : ℝ) (hW : 1 ≤ W₀) :
    RClaimAt Models.model_line_weighted_wireless Bound.finite Bound.finite Bound.finite
      (fun w => Models.model_line_weighted_wireless.realParam .weight w = W₀)
      (fun w => (1 : ℝ) + Real.sqrt ((((2 : ℝ) * (Models.model_line_weighted_wireless.realParam
        .weight w)) / ((1 : ℝ) + (Models.model_line_weighted_wireless.realParam .weight w))))) := by
  obtain ⟨A, -, hcost, ⟨w, hw, hwW⟩, hsol⟩ := weighted_wireless_per_weight W₀ hW
  refine ⟨A, trivial, trivial, trivial, ⟨w, hw, hwW⟩, fun v hv hvW => ⟨hsol v hv hvW, ?_⟩⟩
  rw [hcost]
  change 1 + Real.sqrt (2 * W₀ / (1 + W₀)) ≤ 1 + Real.sqrt (2 * v.1.weight / (1 + v.1.weight))
  have : v.1.weight = W₀ := hvW
  rw [this]

/-- **Row `obligation_Georgiou2023WeightedLine_line_weighted_wireless_0`**, exactly as generated
since 12 Nov 2026 (one weight at a time): [Georgiou2023WeightedLine, Theorems 3.1, 3.2]. -/
theorem Georgiou2023WeightedLine_line_weighted_wireless_0 :
    Claims.evacuation.obligation_Georgiou2023WeightedLine_line_weighted_wireless_0
      Models.model_line_weighted_wireless Models.model_line_weighted_wireless_assumptions :=
  fun W hW => weighted_wireless_rclaim_per_weight W hW

/-- **Row `obligation_optimal_time_line_weighted_wireless`**, exactly as generated since 12 Nov
2026: the upper bound one weight at a time, and the lower bound for each weight
([Georgiou2023WeightedLine, Theorems 3.1, 3.2, 3.6]). -/
theorem optimal_time_line_weighted_wireless :
    Claims.evacuation.obligation_optimal_time_line_weighted_wireless
      Models.model_line_weighted_wireless Models.model_line_weighted_wireless_assumptions :=
  ⟨Georgiou2023WeightedLine_line_weighted_wireless_0,
    lb_Georgiou2023WeightedLine_line_weighted_wireless_0⟩

#print axioms Georgiou2023WeightedLine_line_weighted_wireless_0
#print axioms optimal_time_line_weighted_wireless
#print axioms lb_Georgiou2023WeightedLine_line_weighted_wireless_0
#print axioms lb_Georgiou2023WeightedLine_line_weighted_f2f_0
#print axioms weighted_nonvacuous
#print axioms not_legacy_Georgiou2023WeightedLine_line_weighted_wireless_0
#print axioms not_legacy_optimal_time_line_weighted_wireless
#print axioms weighted_wireless_rclaim_per_weight

end MobilityMatters.Survey.EvacuationRows.WeightedLower
