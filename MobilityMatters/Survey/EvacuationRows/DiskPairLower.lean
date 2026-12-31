module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.DiskFaultLower
public import MobilityMatters.Survey.EvacuationRows.TwoExits
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskManyWireless

@[expose] public section

/-!
# `k` robots need `3 + π/k` to evacuate the disk

[Czyzowicz2014Evacuating] Theorem 11 (with Lemma 6 at `x = π/k`): whatever the communication,
some exit is found only after `1 + π/k`, at the antipode of a point found no earlier, so the
robot that found that point still has to cross the diameter `2`.

**The grid argument** (`antipodal_grid_bound`).  Take `2N` equally spaced exits, in `N`
antipodal pairs.  Let `F(l)` be the first time a robot is at the exit `l` in the run of the
exit `l`, `m(l)` the smaller of the two first times of the pair of `l`, and `g(l)` the point
of the pair that attains it.  For the pair `l*` with the **largest** `m`, the run of `g(l*)`
agrees with the run of every `g(l)` up to `m(l) ≤ m(l*)` (the found clause of the causality
condition), so in that single run one point of every pair is reached by `m(l*)`: `N` points
`d = 2 sin(π/2N)` apart, so `N·d ≤ k(m(l*) - 1 + d)` (`EvacuationDisk.counting_bound`).  In the
run of the other point `o` of the pair `l*` (found no earlier), the finder of `g(l*)` is at
`g(l*)` at the time `m(l*)` and must still reach `o = -g(l*)`: `m(l*) + 2 ≤ T`.  With
`N → ∞`, `T ≥ 3 + π/k` (`lower_of_pairs`).

Rows: `obligation_lb_Czyzowicz2014Evacuating_disk_many_wireless_0` (fault-free) and
`obligation_lb_Czyzowicz2014Evacuating_disk_byzantine_wireless_1` (the instances with no faulty
robot of the team: the faulty index is outside the team, so every message is a discovery).
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskPairLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows.TwoExits
open MobilityMatters.Survey.EvacuationRows.DiskFaultLower

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The runs indexed by the exit, in which every robot reaches the exit by `T`. -/
structure AllFamily (k : ℕ) (run : E → Fin k → ℝ → E) (T : ℝ) : Prop where
  start : ∀ p ∈ S1, ∀ i, run p i 0 = 0
  speed : ∀ p ∈ S1, ∀ i, SpeedBounded 1 (run p i)
  agree : ∀ p q, p ∈ S1 → q ∈ S1 → ∀ s, 0 ≤ s →
    (∀ j u, 0 ≤ u → u ≤ s → run p j u ≠ p) →
    (∀ j u, 0 ≤ u → u ≤ s → run q j u ≠ q) → ∀ i, run p i s = run q i s
  reach : ∀ p ∈ S1, ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ run p i t = p

/-- **The finite core**: with `N ≥ 2` antipodal pairs, some `m ≥ 1` has `m + 2 ≤ T` and
`N·d ≤ k(m - 1 + d)`, `d = 2 sin(π/2N)`. -/
theorem antipodal_grid_bound {k : ℕ} (hk : 1 ≤ k) {run : E → Fin k → ℝ → E} {T : ℝ}
    (h : AllFamily k run T) {N : ℕ} (hN : 2 ≤ N) :
    ∃ m : ℝ, 1 ≤ m ∧ m + 2 ≤ T ∧
      (N : ℝ) * (2 * Real.sin (Real.pi / (2 * N : ℕ))) ≤
        (k : ℝ) * (m - 1 + 2 * Real.sin (Real.pi / (2 * N : ℕ))) := by
  classical
  let pt : ℕ → E := gridPt (2 * N)
  have hpt : ∀ l, pt l ∈ S1 := fun l => gridPt_mem _ l
  have hex : ∀ l, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run (pt l) i F = pt l) ∧
      ∀ i t, 0 ≤ t → run (pt l) i t = pt l → F ≤ t := fun l =>
    team_hit_spec (by omega) (h.speed _ (hpt l))
      (fun i => by obtain ⟨t, ht0, -, ht⟩ := h.reach _ (hpt l) i; exact ⟨t, ht0, ht⟩)
  choose F hF0 hFhit hFmin using hex
  have hF1 : ∀ l, 1 ≤ F l := by
    intro l
    obtain ⟨i, hi⟩ := hFhit l
    exact one_le_of_hit (h.start _ (hpt l) i) (h.speed _ (hpt l) i) (hpt l) (hF0 l) hi
  -- runs agree up to the earlier first discovery
  have agree_at : ∀ a b, F a ≤ F b → ∀ i, run (pt a) i (F a) = run (pt b) i (F a) := by
    intro a b hle i
    apply agree_at_limit (h.speed _ (hpt a) i) (h.speed _ (hpt b) i) (by linarith [hF1 a])
    intro s hs0 hsF
    apply h.agree _ _ (hpt a) (hpt b) s hs0
    · intro j u hu0 hus hu
      have := hFmin a j u hu0 hu
      linarith
    · intro j u hu0 hus hu
      have := hFmin b j u hu0 hu
      linarith
  -- the point of each pair found first, and the other one
  let g : ℕ → ℕ := fun l => if F l ≤ F (l + N) then l else l + N
  let o : ℕ → ℕ := fun l => if F l ≤ F (l + N) then l + N else l
  have hgo : ∀ l, F (g l) ≤ F (o l) := by
    intro l; simp only [g, o]; split_ifs with h' <;> [exact h'; linarith]
  have hanti : ∀ l, pt (o l) = -pt (g l) := by
    intro l
    simp only [g, o]
    split_ifs
    · exact gridPt_add_half N l (by omega)
    · show gridPt (2 * N) l = -gridPt (2 * N) (l + N)
      rw [gridPt_add_half N l (by omega), neg_neg]
  -- the pair whose first discovery is last
  obtain ⟨ls, hls, hmax⟩ := Finset.exists_max_image (Finset.range N) (fun l => F (g l))
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  set m := F (g ls)
  let R := run (pt (g ls))
  have hvis : ∀ l, l < N → ∃ i, R i (F (g l)) = pt (g l) := by
    intro l hl
    obtain ⟨i, hi⟩ := hFhit (g l)
    refine ⟨i, ?_⟩
    show run (pt (g ls)) i (F (g l)) = pt (g l)
    rw [← agree_at (g l) (g ls) (hmax l (Finset.mem_range.mpr hl)) i, hi]
  -- the deadline: the finder of `g ls` must cross to `o ls`
  have hT : m + 2 ≤ T := by
    obtain ⟨j, hj⟩ := hFhit (g ls)
    have hjo : run (pt (o ls)) j m = pt (g ls) := by
      rw [← agree_at (g ls) (o ls) (hgo ls) j]; exact hj
    obtain ⟨t, ht0, htT, ht⟩ := h.reach _ (hpt (o ls)) j
    have htF : F (o ls) ≤ t := hFmin (o ls) j t ht0 ht
    have hmt : m ≤ t := (hgo ls).trans htF
    have hsp := h.speed _ (hpt (o ls)) j m t (hF0 _) hmt
    rw [hjo, ht, hanti, one_mul, dist_neg_of_mem_S1 (hpt _)] at hsp
    linarith
  -- counting in the run `R`
  set d : ℝ := 2 * Real.sin (Real.pi / (2 * N : ℕ)) with hd
  have h2N : 2 ≤ 2 * N := by omega
  have hMpos : (0 : ℝ) < (2 * N : ℕ) := by exact_mod_cast (by omega : 0 < 2 * N)
  have hdpos : 0 < d := by
    have : Real.pi / ((2 * N : ℕ) : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hMpos]
      have : (2 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast h2N
      nlinarith [Real.pi_pos]
    have := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hMpos) this
    rw [hd]; linarith
  have hglt : ∀ l, l < N → g l < 2 * N := by
    intro l hl; simp only [g]; split_ifs <;> omega
  have hginj : ∀ l, l < N → ∀ l', l' < N → g l = g l' → l = l' := by
    intro l hl l' hl' he
    simp only [g] at he
    split_ifs at he <;> omega
  let toExit : ℕ → Exit := fun l => ⟨pt (g l), hpt (g l)⟩
  let P : Finset Exit := (Finset.range N).image toExit
  have hinj : Set.InjOn toExit (Finset.range N) := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    by_contra hne
    have hgne : g a ≠ g b := fun he => hne (hginj a ha' b hb' he)
    have hs := gridPt_sep h2N (hglt a ha') (hglt b hb') hgne
    have : pt (g a) = pt (g b) := congrArg Exit.pos hab
    change gridPt (2 * N) (g a) = gridPt (2 * N) (g b) at this
    rw [this, dist_self] at hs
    linarith
  have hPcard : P.card = N := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hb := counting_bound hk R (h.start _ (hpt _)) (h.speed _ (hpt _)) P
    ⟨toExit 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩ d hdpos
    (by
      intro e₁ he₁ e₂ he₂ hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      have hab : g a ≠ g b := fun he => hne (by rw [hginj a ha' b hb' he])
      exact gridPt_sep h2N (hglt a ha') (hglt b hb') hab)
    m (hF1 _)
    (by
      intro e he
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨i, hi⟩ := hvis l (Finset.mem_range.mp hl)
      exact ⟨i, F (g l), hF0 _, hmax l hl, hi⟩)
  rw [hPcard] at hb
  exact ⟨m, hF1 _, hT, hb⟩

/-- **The limit**: `3 + π/k ≤ T`. -/
theorem lower_of_pairs {k : ℕ} (hk : 1 ≤ k) {T : ℝ}
    (h : ∀ N : ℕ, 2 ≤ N → ∃ m : ℝ, 1 ≤ m ∧ m + 2 ≤ T ∧
      (N : ℝ) * (2 * Real.sin (Real.pi / (2 * N : ℕ))) ≤
        (k : ℝ) * (m - 1 + 2 * Real.sin (Real.pi / (2 * N : ℕ)))) :
    3 + Real.pi / k ≤ T := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  by_contra hlt
  push Not at hlt
  set ε := 3 + Real.pi / k - T with hε
  have hεpos : 0 < ε := by linarith
  let N : ℕ := max 4 ⌈6 / ε⌉₊
  have hN4 : (4 : ℝ) ≤ N := by
    have : 4 ≤ N := le_max_left _ _
    exact_mod_cast this
  have hNε : 6 ≤ (N : ℝ) * ε := by
    have h1 : 6 / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rwa [div_le_iff₀ hεpos] at h1
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨m, hm1, hmT, hb⟩ := h N (by exact_mod_cast (show (2 : ℝ) ≤ N by linarith))
  have hcast : ((2 * N : ℕ) : ℝ) = 2 * N := by push_cast; ring
  rw [hcast] at hb
  set x := Real.pi / (2 * (N : ℝ)) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_iff₀ (by positivity)]; linarith
  have hsin_lo := Real.sin_gt_sub_cube hx0
  have hsin_hi := Real.sin_le hx0.le
  have hNx : (N : ℝ) * x = Real.pi / 2 := by rw [hx]; field_simp
  -- `N · 2 sin x ≥ π - π x²/6`
  have hlo : Real.pi - Real.pi * x ^ 2 / 6 ≤ (N : ℝ) * (2 * Real.sin x) := by
    have e : (N : ℝ) * (2 * (x - x ^ 3 / 6)) = Real.pi - Real.pi * x ^ 2 / 6 := by
      rw [show (N : ℝ) * (2 * (x - x ^ 3 / 6)) = 2 * ((N : ℝ) * x) - ((N : ℝ) * x) * x ^ 2 / 3
        by ring, hNx]; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left (by linarith) hNpos.le
  -- `k(T - 3) ≥ k(m - 1)`, and `k ε ≤ π x²/6 + 2 k x`
  have hkε : (k : ℝ) * ε ≤ Real.pi * x ^ 2 / 6 + 2 * k * x := by
    have hkT : (k : ℝ) * (T - 3) = Real.pi - k * ε := by rw [hε]; field_simp; ring
    have h2 : (k : ℝ) * (2 * Real.sin x) ≤ 2 * k * x := by nlinarith
    have hm : (k : ℝ) * (m - 1) ≤ (k : ℝ) * (T - 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  -- multiply by `N`: `k N ε ≤ π² x/12 + kπ ≤ 1 + 4k < 6k`
  have hfin : (k : ℝ) * ((N : ℝ) * ε) ≤ Real.pi * (Real.pi / 2) * x / 6 + 2 * k * (Real.pi / 2) := by
    have := mul_le_mul_of_nonneg_left hkε hNpos.le
    have e : (N : ℝ) * (Real.pi * x ^ 2 / 6 + 2 * k * x) =
        Real.pi * ((N : ℝ) * x) * x / 6 + 2 * k * ((N : ℝ) * x) := by ring
    rw [e, hNx] at this
    nlinarith
  have : (k : ℝ) * 6 ≤ (k : ℝ) * ((N : ℝ) * ε) := mul_le_mul_of_nonneg_left hNε (by positivity)
  have hpix : Real.pi * (Real.pi / 2) * x / 6 ≤ 2 := by
    have : Real.pi * Real.pi ≤ 16 := by nlinarith
    nlinarith
  nlinarith

/-- **The lower bound of a family**: `3 + π/k ≤ T`. -/
theorem all_lower {k : ℕ} (hk : 1 ≤ k) {run : E → Fin k → ℝ → E} {T : ℝ}
    (h : AllFamily k run T) : 3 + Real.pi / k ≤ T :=
  lower_of_pairs hk fun _ hN => antipodal_grid_bound hk h hN

/-! ## The generated models -/

/-- The fault-free instance with the exit `p`. -/
noncomputable def oInst (k : ℕ) (p : E) : SearchInstance :=
  { instanceOf .disk .one k with hidden := p, exits := {p} }

theorem oInst_wf {k : ℕ} (hk : 1 ≤ k) {p : E} (hp : p ∈ S1) :
    WellFormed Models.parts_disk_many_wireless (oInst k p) := by
  refine ⟨hk, ?_, ⟨hp, rfl, rfl, Finset.mem_singleton_self _⟩, hk, hk, ?_,
    (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩), fun h => nomatch h⟩
  · show ({p} : Finset E).card = 1; simp
  · show (∅ : Finset ℕ).card ≤ 0; simp

/-- **`disk-many-wireless`: every solving algorithm has deadline at least `3 + π/k`.** -/
theorem many_wireless_deadline (A : Models.model_disk_many_wireless.Algo)
    (hsol : ∀ w, Models.model_disk_many_wireless.admits A w →
      Models.model_disk_many_wireless.Solves A w) :
    3 + Real.pi / A.1.k ≤ A.1.T := by
  have hadmOld : Admissible Models.parts_disk_many_wireless A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadmOld
  have hk1 : 1 ≤ A.1.k := hk
  refine all_lower hk1 (run := fun p => A.1.γ (oInst A.1.k p) A.1.coins) ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i
    exact hstart _ (oInst_wf hk1 hp) _ i
  · intro p hp i
    exact hspeed _ (oInst_wf hk1 hp) i
  · intro p q hp hq s hs0 hnp hnq i
    by_contra hne
    have hshape : SameShape (oInst A.1.k p) (oInst A.1.k q) := by simp [SameShape, oInst]
    obtain ⟨j, u, hu0, hus, hf⟩ :=
      CommOk.found_of_none (P := Models.parts_disk_many_wireless) rfl
        (hcomm _ _ (oInst_wf hk1 hp) (oInst_wf hk1 hq)) hshape A.1.coins i s hne
    rcases hf with ⟨u', hu'0, hu'u, hu'⟩ | ⟨u', hu'0, hu'u, hu'⟩
    · exact hnp j u' hu'0 (hu'u.trans hus) hu'
    · exact hnq j u' hu'0 (hu'u.trans hus) hu'
  · intro p hp i
    have hS : ∀ i : Fin A.1.k, i.val ∉ (oInst A.1.k p).faulty → ∃ t, 0 ≤ t ∧ t ≤ A.1.T ∧
        ∃ e ∈ (oInst A.1.k p).exits, A.1.γ (oInst A.1.k p) A.1.coins i t = e :=
      hsol ⟨oInst A.1.k p, oInst_wf hk1 hp⟩ rfl
    obtain ⟨t, ht0, htT, e, he, het⟩ := hS i (by simp [oInst, instanceOf])
    exact ⟨t, ht0, htT, het.trans (Finset.mem_singleton.mp he)⟩

/-- **`disk-byzantine-wireless`: every solving algorithm has deadline at least `3 + π/k`**
(the instances whose faulty index is outside the team). -/
theorem byzantine_wireless_deadline (A : Models.model_disk_byzantine_wireless.Algo)
    (hsol : ∀ w, Models.model_disk_byzantine_wireless.admits A w →
      Models.model_disk_byzantine_wireless.Solves A w) :
    3 + Real.pi / A.1.k ≤ A.1.T := by
  have hadmOld : Admissible Models.parts_disk_byzantine_wireless A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadmOld
  have hk1 : 1 ≤ A.1.k := hk
  have hwf : ∀ p ∈ S1, WellFormed Models.parts_disk_byzantine_wireless (fInst A.1.k p A.1.k) :=
    fun p hp => fInst_wf rfl rfl rfl rfl hk1 hp _
      (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h)
  refine all_lower hk1 (run := fun p => A.1.γ (fInst A.1.k p A.1.k) A.1.coins) ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i
    exact hstart _ (hwf p hp) _ i
  · intro p hp i
    exact hspeed _ (hwf p hp) i
  · intro p q hp hq s hs0 hnp hnq i
    by_contra hne
    obtain ⟨j, u, hu0, hus, hnews⟩ :=
      hcomm _ _ (hwf p hp) (hwf q hq) (fInst_shape _ _ _ _ _) A.1.coins i s hne
    rcases news_found (Or.inr rfl) hu0 hnews with ⟨-, u', hu'0, hu'u, hu'⟩ | ⟨-, u', hu'0, hu'u, hu'⟩
    · exact hnp j u' hu'0 (hu'u.trans hus) hu'
    · exact hnq j u' hu'0 (hu'u.trans hus) hu'
  · intro p hp i
    have hS : ∀ i : Fin A.1.k, i.val ∉ (fInst A.1.k p A.1.k).faulty → ∃ t, 0 ≤ t ∧
        t ≤ A.1.T ∧ ∃ e ∈ (fInst A.1.k p A.1.k).exits,
          A.1.γ (fInst A.1.k p A.1.k) A.1.coins i t = e :=
      hsol ⟨fInst A.1.k p A.1.k, hwf p hp⟩ rfl
    obtain ⟨t, ht0, htT, e, he, het⟩ := hS i (by
      simp only [fInst, Finset.mem_singleton]; exact Nat.ne_of_lt i.isLt)
    exact ⟨t, ht0, htT, het.trans (Finset.mem_singleton.mp he)⟩

/-- **`obligation_lb_Czyzowicz2014Evacuating_disk_many_wireless_0`** ([Czyzowicz2014Evacuating]
Theorem 11): every team `k` needs `3 + π/k` (attained: the instance itself). -/
theorem lb_Czyzowicz2014Evacuating_disk_many_wireless_0 :
    Claims.evacuation.obligation_lb_Czyzowicz2014Evacuating_disk_many_wireless_0
      Models.model_disk_many_wireless Models.model_disk_many_wireless_assumptions := by
  intro A hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hk0 : w₀.1.k = A.1.k := hw₀
  have hT := many_wireless_deadline A hsol
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  show 3 + Real.pi / ((w₀.1.k : ℕ) : ℝ) - ε ≤ A.1.T
  rw [hk0]
  linarith

/-- **`obligation_lb_Czyzowicz2014Evacuating_disk_byzantine_wireless_1`**: every team `k`
needs `3 + π/k`, already without a faulty robot (attained: the instance itself). -/
theorem lb_Czyzowicz2014Evacuating_disk_byzantine_wireless_1 :
    Claims.evacuation.obligation_lb_Czyzowicz2014Evacuating_disk_byzantine_wireless_1
      Models.model_disk_byzantine_wireless Models.model_disk_byzantine_wireless_assumptions := by
  intro A hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hk0 : w₀.1.k = A.1.k := hw₀
  have hT := byzantine_wireless_deadline A hsol
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  show 3 + Real.pi / ((w₀.1.k : ℕ) : ℝ) - ε ≤ A.1.T
  rw [hk0]
  linarith

end MobilityMatters.Survey.EvacuationRows.DiskPairLower
